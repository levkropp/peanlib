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
v n3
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
* 9 3
= 2 20
imp 21 5
all 22
imp 23 5
imp 24 13
imp 13 24
imp 26 5
imp 25 27
imp 28 5
imp 19 29
all 30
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
= 59 536
imp 797 89
all 798
imp 799 89
imp 368 800
imp 800 368
hyp
* 17 51
spec 53 17 803
= 59 158
imp 806 89
all 807
imp 808 89
imp 368 776
imp 249 810
all 811
imp 812 89
imp 772 813
imp 814 89
imp 815 89
imp 97 816
imp 817 89
= 55 122
imp 819 89
all 820
imp 821 89
imp 372 776
imp 368 823
all 824
imp 825 89
imp 822 826
imp 827 89
imp 828 89
imp 772 829
imp 830 89
= 59 156
imp 832 89
all 833
imp 834 89
= 59 594
imp 836 89
all 837
imp 838 89
* 137 51
= 59 840
imp 841 89
all 842
imp 843 89
imp 839 844
imp 835 845
imp 831 846
= 55 137
imp 848 89
all 849
imp 850 89
imp 507 776
imp 372 852
all 853
imp 854 89
imp 851 855
imp 856 89
imp 857 89
imp 822 858
imp 859 89
= 59 804
imp 861 89
all 862
imp 863 89
imp 748 864
imp 753 865
imp 860 866
all 867
imp 729 372
imp 507 869
all 870
imp 871 89
imp 720 872
imp 873 89
imp 874 89
imp 724 875
imp 876 89
imp 743 753
imp 748 878
imp 877 879
all 880
all 881
spec 760 1 803
spec 759 5 883
spec 882 51 884
spec 868 17 885
spec 847 1 886
imp 368 765
imp 249 888
all 889
spec 787 1 803
spec 786 5 891
mp 890 892 803
mp 818 887 893
* 1 17
= 895 70
spec 807 17 803
= 1 158
* 1 122
= 316 899
spec 66 17 803
spec 900 1 901
refl 70
law 903
subst 898 70 895 902 904
mp 896 897 905
intro 906
mp 809 894 907
mp 800 908 803
subst 429 804 17 805 909
intro 910
mp 802 803 911
= 70 137
imp 913 89
all 914
imp 915 89
= 70 467
imp 917 89
all 918
imp 919 89
imp 916 920
spec 795 1 803
spec 794 17 922
spec 921 5 923
mp 368 924 803
intro 925
mp 801 912 926
intro 927
intro 928
gen 929
gen 930
gen 931
intro 932
= 469 536
imp 934 89
all 935
imp 936 89
* 122 64
= 938 69
spec 935 64 803
* 5 17
* 137 941
= 942 1
* 316 5
* 467 17
= 945 895
refl 944
law 947
subst 946 316 17 803 948
= 1 945
* 467 1
* 137 59
= 951 952
* 434 1
* 433 59
= 954 955
all 956
spec 86 122 803
spec 957 1 958
spec 953 5 959
subst 950 944 938 960 948
subst 943 944 69 949 961
mp 939 940 962
intro 963
mp 937 803 964
intro 965
gen 966
mp 397 803 967
intro 968
dne 969
intro 970
gen 971
gen 972
gen 973
mp 796 933 974
intro 975
spec 97 5 803
mp 772 803 977
spec 97 1 803
mp 97 803 979
spec 763 1 803
spec 762 51 981
imp 372 888
spec 983 1 803
mp 368 984 803
mp 249 985 803
mp 765 982 986
intro 987
intro 988
gen 989
mp 779 980 990
intro 991
mp 782 978 992
intro 993
intro 994
gen 995
gen 996
mp 788 976 997
intro 998
spec 92 5 803
subst 406 5 1 803 1000
intro 1001
gen 1002
gen 1003
mp 764 999 1004
intro 1005
imp 334 89
* 122 725
= 59 1008
imp 1009 89
all 1010
imp 1011 89
* 122 433
= 59 1013
imp 1014 89
all 1015
imp 1016 89
v n7
* 137 1018
= 59 1019
imp 1020 89
all 1021
imp 1022 89
* 137 725
= 59 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 249
imp 1023 1029
all 1030
imp 1031 89
imp 1017 1032
imp 1033 89
imp 1034 89
imp 1012 1035
imp 1036 89
imp 1037 89
all 1038
v n8
* 433 1040
= 59 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 373
all 1046
imp 1047 89
imp 249 1048
imp 1049 89
imp 1050 89
imp 1023 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
* 5 122
* 5 137
spec 695 1058 803
spec 1056 1057 1059
* 122 137
= 70 1061
imp 1062 89
all 1063
imp 1064 89
= 316 1013
imp 1066 89
all 1067
imp 1068 89
= 316 1008
imp 1070 89
all 1071
imp 1072 89
mp 1034 803 803
intro 1074
intro 1075
mp 1036 803 1076
intro 1077
dne 1078
mp 1031 803 803
intro 1080
intro 1081
mp 1033 1079 1082
intro 1083
dne 1084
spec 1030 17 1085
= 739 739
spec 1071 433 803
refl 739
law 1089
mp 1087 1088 1090
intro 1091
mp 1073 1086 1092
= 744 744
spec 1067 137 803
refl 744
law 1096
mp 1094 1095 1097
intro 1098
mp 1069 1093 1099
* 137 433
= 316 1101
imp 1102 89
all 1103
imp 1104 89
= 70 1101
imp 1106 89
all 1107
imp 1108 89
= 469 5
imp 1110 89
all 1111
imp 1112 89
imp 406 1113
imp 494 1114
= 436 17
imp 1116 89
all 1117
imp 1118 89
= 436 5
imp 1120 89
all 1121
imp 1122 89
imp 429 1123
imp 1119 1124
all 1125
spec 700 17 803
spec 1126 5 1127
spec 1115 1061 1128
= 316 1024
imp 1130 89
all 1131
imp 1132 89
= 316 1019
imp 1134 89
all 1135
imp 1136 89
* 433 1018
= 59 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 368
imp 1045 1143
= 70 1024
imp 1145 89
all 1146
imp 1147 89
all 1144
imp 1149 89
imp 1148 1150
= 70 1019
imp 1152 89
all 1153
imp 1154 89
imp 1151 89
imp 1156 89
imp 1155 1157
mp 1156 803 803
intro 1159
intro 1160
mp 1158 803 1161
intro 1162
dne 1163
mp 1149 803 803
intro 1165
intro 1166
mp 1151 1164 1167
intro 1168
dne 1169
spec 1144 17 1170
mp 1137 1171 803
mp 1133 1172 803
mp 398 1129 1173
* 433 725
= 59 1175
imp 1176 89
all 1177
imp 1178 89
* 433 17
* 1180 1
= 1181 434
imp 1182 89
all 1183
imp 1184 89
imp 429 1185
* 725 17
* 1187 1
* 725 5
= 1188 1189
imp 1190 89
all 1191
imp 1192 89
imp 429 1193
all 1194
spec 709 122 803
spec 1195 1 1196
spec 1186 137 1197
= 59 1018
imp 1199 89
all 1200
imp 1201 89
= 59 1040
imp 1203 89
all 1204
imp 1205 89
imp 1202 729
imp 1206 1207
= 436 725
imp 1209 89
all 1210
imp 1211 89
all 1208
imp 1213 89
imp 1212 1214
= 436 1018
imp 1216 89
all 1217
imp 1218 89
imp 1215 89
imp 1220 89
imp 1219 1221
mp 1220 803 803
intro 1223
intro 1224
mp 1222 803 1225
intro 1226
dne 1227
mp 1213 803 803
intro 1229
intro 1230
mp 1215 1228 1231
intro 1232
dne 1233
spec 1208 1 1234
= 951 1019
imp 1236 89
all 1237
imp 1238 89
imp 647 89
= 137 0
imp 1241 89
imp 1185 429
imp 1242 1243
= 433 0
imp 1245 89
imp 1193 429
imp 1246 1247
all 1248
spec 715 122 803
spec 1249 1 1250
spec 1244 725 1251
mp 1240 1252 803
= 1 467
refl 316
law 1255
subst 1254 316 5 803 1256
mp 1155 803 803
intro 1258
intro 1259
mp 1158 803 1260
intro 1261
dne 1262
subst 1045 5 316 1257 1263
mp 1239 1253 1264
mp 1202 1235 1265
= 951 1024
imp 1267 89
all 1268
imp 1269 89
spec 1244 433 1251
mp 1240 1271 803
mp 1148 803 803
intro 1273
intro 1274
mp 1151 1164 1275
intro 1276
dne 1277
subst 1142 5 316 1257 1278
mp 1270 1272 1279
mp 729 1266 1280
mp 507 1198 1281
subst 1179 316 5 803 1282
mp 1109 1174 1283
mp 1105 803 1284
intro 1285
gen 1286
mp 405 1100 1287
intro 1288
dne 1289
mp 1065 803 1290
intro 1291
gen 1292
mp 1039 1060 1293
intro 1294
dne 1295
mp 753 803 1296
intro 1297
= 1 749
= 899 0
refl 5
law 1301
subst 335 5 0 803 1302
spec 49 17 803
subst 1300 0 5 1303 1304
refl 941
law 1306
subst 1299 941 0 1305 1307
spec 102 1 803
subst 429 0 941 1308 1309
mp 753 803 1310
intro 1311
mp 1007 1298 1312
intro 1313
dne 1314
intro 1315
intro 1316
intro 1317
gen 1318
gen 1319
gen 1320
gen 1321
gen 1322
mp 761 1006 1323
intro 1324
spec 396 1 803
= 137 203
imp 1327 89
all 1328
spec 208 122 803
mp 1240 1330 803
= 158 17
* 158 203
= 1333 230
* 156 203
* 122 203
= 1335 1336
= 156 122
imp 1337 1338
* 433 122
* 1340 203
= 1341 231
= 1340 5
imp 1342 1343
all 1344
spec 239 158 803
spec 1345 17 1346
spec 1339 1 1347
* 156 1
= 1349 316
* 156 433
= 1351 1
* 594 5
* 433 137
* 1354 17
= 1355 1
* 1 433
= 436 1357
spec 66 137 803
spec 1358 17 1359
subst 1356 156 744 1360 803
* 5 1061
= 1 1355
* 1061 5
* 1101 17
= 1365 1
* 122 1058
* 137 739
= 1368 1
* 1057 137
* 744 1
* 17 469
= 1371 1372
* 158 1
* 122 59
= 1374 1375
all 1376
spec 86 5 803
spec 1377 122 1378
spec 1373 137 1379
* 158 137
= 1351 1357
* 1 137
= 469 1383
spec 66 122 803
spec 1384 5 1385
refl 1381
law 1387
subst 1382 158 1057 1386 1388
= 1 1351
* 137 70
= 1349 1391
spec 957 5 958
spec 1392 137 1393
subst 1390 1381 1367 1394 1388
subst 1369 1381 1370 1389 1395
subst 1369 1370 1362 1380 1396
* 122 467
* 137 1180
= 1399 469
spec 1358 5 1359
refl 1398
law 1402
subst 1400 467 1058 1401 1403
* 1101 1
* 137 436
= 1405 1406
spec 957 137 958
spec 1407 5 1408
subst 1366 1398 1367 1404 1409
subst 1366 1367 1362 1397 1410
= 1355 895
spec 1358 122 1359
refl 1353
law 1414
subst 1412 594 1061 1413 1415
subst 1356 1364 1362 1411 1416
subst 1363 1353 1362 1417 1415
subst 1352 1370 1362 1380 1389
subst 1352 1362 1353 1418 1419
subst 1352 1353 744 1361 1420
subst 1350 137 203 803 1421
mp 1334 1348 1422
mp 1332 803 1423
intro 1424
gen 1425
mp 1329 1331 1426
intro 1427
dne 1428
mp 426 1326 1429
intro 1430
mp 398 803 1431
intro 1432
gen 1433
mp 705 803 1434
intro 1435
dne 1436
intro 1437
intro 1438
gen 1439
gen 1440
gen 1441
mp 716 1325 1442
intro 1443
* 594 1
= 1445 156
imp 1446 89
all 1447
imp 1448 89
spec 1447 1 803
= 1353 1
* 122 70
* 137 158
= 1453 469
refl 1452
law 1455
subst 1454 70 5 803 1456
* 1 749
= 1 1453
= 1453 1
* 122 895
* 137 1057
= 1462 1
* 1 536
* 5 594
= 1465 59
spec 1384 17 1385
refl 1464
law 1468
subst 1466 536 749 1467 1469
* 899 17
* 1058 1
* 5 469
= 1472 1473
spec 86 1 803
spec 85 122 1475
spec 1474 17 1476
* 316 17
* 467 122
= 1479 899
spec 1384 1 1385
refl 1478
law 1482
subst 1480 316 899 1481 1483
= 1 1479
spec 953 17 959
subst 1485 1478 1461 1486 1483
subst 1463 1478 1471 1484 1487
subst 1463 1471 1464 1477 1488
subst 1463 1464 1458 1470 1489
subst 1454 70 895 902 1456
subst 1460 1461 1458 1490 1491
subst 1459 1452 1458 1492 1456
* 749 1
= 1364 1
* 17 899
= 1367 1
* 895 122
* 1057 1
* 5 316
= 1499 1500
spec 85 17 1475
spec 1501 122 1502
* 70 122
= 1381 1383
refl 1504
law 1506
subst 1505 70 895 902 1507
= 1 1381
all 953
spec 86 17 803
spec 1510 1 1511
spec 1376 122 1512
subst 1509 1504 1496 1513 1507
subst 1497 1504 1498 1508 1514
subst 1497 1498 1458 1503 1515
* 17 316
= 1398 316
refl 1517
law 1519
subst 1518 316 899 1481 1520
* 1061 1
* 122 469
= 1522 1523
spec 1510 122 1511
spec 1524 1 1525
subst 1495 1517 1496 1521 1526
subst 1495 1496 1458 1516 1527
= 1353 64
refl 702
law 1530
subst 1529 536 749 1467 1531
subst 1451 1494 1458 1528 1532
subst 1451 1458 1452 1493 1533
subst 1451 1452 158 1457 1534
mp 703 1450 1535
intro 1536
mp 1449 803 1537
intro 1538
gen 1539
mp 428 803 1540
intro 1541
dne 1542
intro 1543
gen 1544
gen 1545
gen 1546
mp 710 1444 1547
intro 1548
= 469 17
imp 1550 89
all 1551
imp 1552 89
= 436 122
imp 1554 89
all 1555
imp 1556 89
= 952 17
spec 1555 59 803
* 433 69
= 1560 1
* 1180 5
= 1562 1
= 1562 64
refl 951
law 1565
subst 1564 467 122 803 1566
subst 1563 316 17 803 1567
= 1 1562
* 433 70
= 1181 1570
* 1189 1
* 725 59
= 1572 1573
all 1574
spec 86 137 803
spec 1575 5 1576
spec 1571 1 1577
subst 1569 951 952 1578 1566
subst 1561 951 17 1568 1579
mp 1558 1559 1580
intro 1581
mp 1557 803 1582
intro 1583
gen 1584
mp 397 803 1585
intro 1586
dne 1587
mp 1553 803 1588
intro 1589
gen 1590
mp 397 803 1591
intro 1592
dne 1593
intro 1594
intro 1595
gen 1596
gen 1597
gen 1598
mp 701 1549 1599
intro 1600
= 25 17
imp 1602 89
all 1603
imp 1604 89
= 123 122
imp 1606 89
all 1607
imp 1608 89
imp 507 373
all 1610
imp 1611 89
imp 249 1612
imp 1613 89
imp 1614 89
imp 372 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1609 1620
= 25 137
imp 1622 89
all 1623
imp 1624 89
imp 1625 690
all 1626
spec 693 5 803
spec 1627 5 1628
spec 1621 1 1629
spec 107 5 803
mp 1605 1630 1631
gen 1632
gen 1633
mp 696 1601 1634
intro 1635
= 25 272
imp 1637 89
all 1638
imp 1639 89
imp 1640 690
all 1641
all 1642
imp 693 1643
all 1644
= 25 0
imp 1646 89
all 1647
imp 1648 89
imp 1649 690
all 1650
all 1651
ind 693
imp 368 250
all 1654
imp 1655 89
imp 92 1656
imp 1657 89
imp 1658 89
imp 249 1659
imp 1660 89
spec 688 1 803
= 70 17
imp 1663 89
all 1664
imp 1665 89
imp 368 368
imp 249 1667
all 1668
imp 1669 89
imp 1666 1670
imp 1671 89
imp 1672 89
imp 429 1673
imp 1674 89
spec 244 5 803
mp 1649 1676 803
subst 335 5 0 1677 1302
spec 258 1 803
subst 1675 0 5 1678 1679
mp 1661 1662 1680
intro 1681
intro 1682
gen 1683
gen 1684
mp 1652 1653 1685
= 1 5
imp 309 1687
= 317 17
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 294 1693
imp 1694 89
imp 315 1695
imp 1696 89
imp 1688 1697
imp 1698 89
imp 1699 89
all 1700
spec 360 1 803
spec 359 5 1702
imp 677 89
all 1704
imp 1705 89
imp 524 89
all 1707
= 8 137
imp 1709 89
all 1710
imp 1711 89
= 25 433
imp 1713 89
all 1714
imp 1715 89
imp 1716 690
= 25 725
imp 1718 89
all 1719
imp 1720 89
imp 1721 690
all 1722
spec 1723 1 803
spec 1717 17 1724
= 7 567
imp 1726 89
all 1727
imp 1728 89
spec 363 1 803
spec 362 122 1730
= 123 567
imp 1732 89
all 1733
imp 1734 89
= 138 5
imp 1736 89
all 1737
imp 1738 89
imp 1739 196
imp 657 1740
= 589 17
imp 1742 89
all 1743
imp 1744 89
= 589 5
imp 1746 89
all 1747
imp 1748 89
imp 118 1749
imp 1745 1750
all 1751
spec 135 203 803
spec 1752 17 1753
spec 1741 272 1754
mp 1696 803 803
intro 1756
intro 1757
mp 1698 803 1758
intro 1759
dne 1760
= 0 17
imp 1762 89
= 2 122
imp 1764 89
all 1765
imp 1766 89
= 0 1
imp 1768 89
imp 1769 264
imp 112 1770
spec 220 0 803
spec 1771 17 1772
spec 112 17 803
mp 1767 1773 1774
refl 0
law 1776
subst 201 0 17 803 1777
mp 309 803 1778
intro 1779
mp 1763 1775 1780
mp 315 1761 1781
mp 294 803 803
intro 1783
intro 1784
mp 1694 1782 1785
intro 1786
dne 1787
mp 294 1755 1788
mp 1735 1789 803
mp 1729 1731 1790
mp 1712 1725 1791
imp 729 508
all 1793
imp 1794 89
imp 372 1795
imp 1796 89
imp 1797 89
imp 507 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
spec 1801 1 803
= 17 122
imp 1241 1805
= 260 433
imp 1807 89
all 1808
imp 1809 89
+ 436 122
= 1811 137
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 593 1816
imp 1817 89
imp 1810 1818
imp 1819 89
imp 1806 1820
imp 1821 89
imp 729 249
imp 372 1823
all 1824
imp 1825 89
imp 507 1826
imp 1827 89
imp 1828 89
imp 368 1829
imp 1830 89
imp 1831 1800
imp 1822 1832
= 5 137
imp 1245 1834
= 260 725
imp 1836 89
all 1837
imp 1838 89
= 179 725
imp 1840 89
all 1841
imp 1842 89
* 725 1
+ 1844 17
= 1845 433
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
imp 1839 1852
imp 1853 89
imp 1835 1854
imp 1855 89
imp 1202 249
imp 368 1857
all 1858
imp 1859 89
imp 729 1860
imp 1861 89
imp 1862 89
imp 249 1863
imp 1864 89
imp 1202 1823
all 1866
imp 1867 89
imp 507 1868
imp 1869 89
imp 1870 89
imp 729 1871
imp 1872 89
imp 1865 1873
imp 1856 1874
all 1875
= 725 0
imp 1877 648
= 260 1018
imp 1879 89
all 1880
imp 1881 89
= 179 1018
imp 1883 89
all 1884
imp 1885 89
* 1018 1
+ 1887 17
= 1888 122
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1886 1893
imp 1894 89
imp 1882 1895
imp 1896 89
imp 1878 1897
imp 1898 89
imp 1206 249
imp 368 1900
all 1901
imp 1902 89
imp 1202 1903
imp 1904 89
imp 1905 89
imp 249 1906
imp 1907 89
imp 1206 382
all 1909
imp 1910 89
imp 368 1911
imp 1912 89
imp 1913 89
imp 1202 1914
imp 1915 89
imp 1908 1916
imp 1899 1917
all 1918
all 1919
spec 682 122 803
spec 1920 17 1921
spec 1876 5 1922
spec 1833 1 1923
mp 669 1924 803
mp 524 1925 803
mp 677 1804 1926
intro 1927
mp 1803 803 1928
intro 1929
gen 1930
mp 1708 1792 1931
intro 1932
dne 1933
mp 1706 803 1934
intro 1935
gen 1936
mp 1701 1703 1937
intro 1938
dne 1939
mp 690 803 1940
intro 1941
subst 1675 0 5 1303 1679
mp 1661 1662 1943
intro 1944
mp 690 803 1945
intro 1946
mp 1007 1942 1947
intro 1948
dne 1949
intro 1950
gen 1951
gen 1952
intro 1953
gen 1954
mp 1645 1686 1955
mp 694 1636 1956
intro 1957
imp 507 1823
all 1959
imp 1960 89
imp 507 1961
imp 1962 89
imp 1963 89
imp 372 1964
imp 1965 89
imp 1966 1800
imp 729 373
all 1968
imp 1969 89
imp 249 1970
imp 1971 89
imp 1972 89
imp 507 1973
imp 1974 89
imp 368 1823
all 1976
imp 1977 89
imp 507 1978
imp 1979 89
imp 1980 89
imp 249 1981
imp 1982 89
imp 1975 1983
all 1984
spec 393 17 803
spec 1985 122 1986
spec 1967 1 1987
+ 137 436
= 445 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
+ 137 1189
+ 433 1844
= 1997 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 1831 1966
imp 2005 2006
* 1018 5
+ 433 2008
+ 122 1887
= 2009 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 507 1857
all 2018
imp 2019 89
imp 729 2020
imp 2021 89
imp 2022 89
imp 372 2023
imp 2024 89
imp 2025 1865
imp 2017 2026
all 2027
* 1040 5
+ 137 2029
* 1040 1
+ 122 2031
= 2030 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 372 1900
all 2040
imp 2041 89
imp 1202 2042
imp 2043 89
imp 2044 89
imp 368 2045
imp 2046 89
imp 2047 1908
imp 2039 2048
all 2049
all 2050
spec 529 122 803
spec 2051 5 2052
spec 2028 17 2053
spec 2007 1 2054
imp 1241 310
+ 436 5
= 2057 137
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 603 2062
imp 2063 89
imp 1810 2064
imp 2065 89
imp 2056 2066
imp 2067 89
+ 17 1189
= 2069 1998
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2068 2076
= 1 137
imp 334 2078
= 345 433
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 344 2084
imp 2085 89
imp 340 2086
imp 2087 89
imp 2079 2088
imp 2089 89
+ 725 316
= 417 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2090 2098
all 2099
spec 645 17 803
spec 2100 122 2101
spec 2077 5 2102
mp 669 2103 803
mp 1996 2055 2104
mp 524 2105 803
mp 516 1988 2106
intro 2107
intro 2108
gen 2109
gen 2110
gen 2111
gen 2112
mp 683 1958 2113
intro 2114
imp 309 201
+ 158 1
= 2117 137
imp 2118 89
imp 535 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 315 2124
imp 2125 89
imp 2116 2126
imp 2127 89
imp 2128 89
all 2129
= 295 433
imp 2131 89
imp 294 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 340 2137
imp 2138 89
imp 554 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
spec 562 17 803
spec 2144 5 2145
+ 433 469
= 468 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
spec 2152 1 803
+ 5 70
* 17 0
+ 122 2157
= 2156 2158
spec 637 0 803
= 417 1
+ 158 17
= 2162 1
* 122 0
+ 137 2164
= 1 2165
= 2165 1
+ 122 0
add0 122
law 2169
= 2165 138
mul0 17
law 2172
refl 2158
law 2174
subst 2171 2157 0 2173 2175
subst 2167 2168 122 2170 2176
subst 2166 2158 122 2177 2175
= 5 122
imp 309 2179
= 179 122
imp 2181 89
all 2182
imp 2183 89
+ 316 17
= 2185 137
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 315 2192
imp 2193 89
imp 2180 2194
imp 2195 89
imp 647 334
= 157 433
imp 2198 89
imp 603 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 653 2204
imp 2205 89
imp 2197 2206
imp 2207 89
imp 647 2078
+ 469 5
= 2210 433
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 535 2215
imp 2216 89
imp 653 2217
imp 2218 89
imp 2209 2219
imp 2220 89
imp 2221 2118
imp 2208 2222
imp 1241 334
= 7 725
imp 2225 89
all 2226
imp 2227 89
+ 1180 1
= 2229 725
imp 2230 89
imp 2228 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 1810 2236
imp 2237 89
imp 2224 2238
imp 2239 89
= 1 433
imp 1241 2241
= 2057 725
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
imp 603 2247
imp 2248 89
imp 1810 2249
imp 2250 89
imp 2242 2251
imp 2252 89
imp 2253 605
imp 2240 2254
all 2255
= 537 1018
imp 2257 89
imp 535 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 315 2263
imp 2264 89
imp 531 2265
imp 2266 89
= 1 725
imp 309 2268
= 317 1018
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 294 2274
imp 2275 89
imp 315 2276
imp 2277 89
imp 2269 2278
imp 2279 89
= 295 725
imp 2280 2281
imp 2267 2282
all 2283
all 2284
spec 633 122 803
spec 2285 17 2286
spec 2256 1 2287
spec 2223 5 2288
mp 2128 2289 803
mp 2196 2290 803
subst 2163 122 2158 2178 2291
+ 895 5
= 1 2162
= 2162 42
refl 345
law 2296
subst 2295 70 895 902 2297
subst 2294 345 2293 2298 2297
+ 5 895
= 25 42
spec 15 5 803
spec 2301 895 2302
= 417 25
refl 2156
law 2305
subst 2304 70 895 902 2306
subst 2161 2300 2293 2303 2307
subst 2161 2293 345 2299 2308
subst 2161 345 2158 2292 2309
mp 2159 2160 2310
intro 2311
mp 639 2155 2312
intro 2313
mp 2154 803 2314
intro 2315
gen 2316
mp 2130 2146 2317
intro 2318
dne 2319
intro 2320
gen 2321
gen 2322
gen 2323
mp 646 2115 2324
intro 2325
imp 647 309
+ 594 1
= 2328 433
imp 2329 89
imp 603 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 653 2335
imp 2336 89
imp 2327 2337
imp 2338 89
imp 2221 541
imp 2339 2340
imp 653 2341
imp 2253 608
imp 2240 2343
imp 1810 2344
all 2345
imp 2281 89
imp 294 2347
imp 2348 89
imp 2280 2349
imp 2267 2350
imp 315 2351
all 2352
all 2353
spec 627 122 803
spec 2354 17 2355
spec 2346 5 2356
spec 2342 1 2357
mp 315 2358 1781
mp 548 2359 803
mp 328 2360 803
mp 296 803 803
intro 2362
intro 2363
mp 298 2361 2364
intro 2365
dne 2366
mp 296 803 2367
intro 2368
+ 536 5
= 2370 1
mp 311 803 803
intro 2372
intro 2373
mp 327 803 2374
intro 2375
dne 2376
mp 309 2377 803
spec 3 1 803
= 2370 13
= 536 1
* 0 5
spec 49 5 803
= 536 895
refl 69
law 2385
subst 2384 17 0 803 2386
subst 2381 2382 0 2383 2387
refl 295
law 2389
subst 2380 69 0 2388 2390
subst 2371 2 1 2379 2391
subst 2371 1 122 2378 2392
mp 296 803 2393
intro 2394
mp 711 2369 2395
intro 2396
dne 2397
intro 2398
intro 2399
gen 2400
gen 2401
gen 2402
gen 2403
mp 634 2326 2404
intro 2405
mp 545 803 803
intro 2407
intro 2408
mp 547 803 2409
intro 2410
dne 2411
mp 315 2412 803
= 2370 137
imp 2414 89
imp 657 2415
imp 2416 89
= 658 433
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 657 2422
imp 2423 89
imp 593 2419
imp 2425 89
+ 1354 1
= 2427 725
imp 2428 89
imp 2228 2429
imp 2430 89
= 122 1
imp 648 89
imp 2432 2433
= 179 433
imp 2435 89
all 2436
imp 2437 89
+ 594 5
= 2439 433
imp 2440 89
imp 2438 2441
imp 2442 89
= 589 725
imp 2444 89
all 2445
imp 2446 89
+ 1354 17
= 2448 725
imp 2449 89
imp 2447 2450
imp 2451 89
+ 434 1
= 2453 725
imp 2454 89
imp 2228 2455
imp 2456 89
= 137 5
imp 2458 611
imp 2459 89
imp 2457 2460
imp 2452 2461
= 568 1018
imp 2463 89
all 2464
imp 2465 89
* 725 433
+ 2467 122
= 2468 1018
imp 2469 89
imp 2466 2470
imp 2471 89
= 7 1018
imp 2473 89
all 2474
imp 2475 89
+ 1189 1
= 2477 1018
imp 2478 89
imp 2476 2479
imp 2480 89
= 433 5
imp 2432 89
imp 2482 2483
imp 2484 89
imp 2481 2485
imp 2472 2486
all 2487
= 589 1040
imp 2489 89
all 2490
imp 2491 89
* 1018 725
+ 2493 17
= 2494 1040
imp 2495 89
imp 2492 2496
imp 2497 89
= 7 1040
imp 2499 89
all 2500
imp 2501 89
+ 2008 1
= 2503 1040
imp 2504 89
imp 2502 2505
imp 2506 89
= 725 5
imp 2508 611
imp 2509 89
imp 2507 2510
imp 2498 2511
all 2512
all 2513
v n9
= 589 2515
imp 2516 89
all 2517
imp 2518 89
* 1040 122
+ 2520 17
= 2521 2515
imp 2522 89
imp 2519 2523
imp 2524 89
= 7 2515
imp 2526 89
all 2527
imp 2528 89
+ 2029 1
= 2530 2515
imp 2531 89
imp 2529 2532
imp 2533 89
imp 2534 613
imp 2525 2535
all 2536
all 2537
all 2538
v n10
= 595 2540
imp 2541 89
imp 593 2542
imp 2543 89
= 604 2540
imp 2545 89
imp 603 2546
imp 2547 89
imp 2548 613
imp 2544 2549
all 2550
all 2551
all 2552
all 2553
spec 620 433 803
spec 2554 137 2555
spec 2539 122 2556
spec 2514 5 2557
spec 2488 1 2558
spec 2462 17 2559
mp 2443 2560 803
mp 2426 2561 803
mp 648 803 803
intro 2563
intro 2564
mp 2434 2562 2565
intro 2566
dne 2567
subst 2431 5 17 2568 803
intro 2569
mp 593 803 803
mp 2418 2571 803
intro 2572
mp 2426 2570 2573
mp 599 803 2574
intro 2575
gen 2576
mp 2420 803 2577
intro 2578
dne 2579
intro 2580
mp 2421 803 803
intro 2582
intro 2583
mp 2423 803 2584
intro 2585
dne 2586
mp 2421 2581 2587
intro 2588
mp 657 803 803
intro 2590
intro 2591
mp 2423 803 2592
intro 2593
dne 2594
mp 657 2589 2595
intro 2596
imp 647 1834
imp 653 2424
imp 2599 89
imp 2598 2600
mp 2599 803 803
intro 2602
intro 2603
mp 2601 803 2604
intro 2605
dne 2606
mp 653 2607 803
mp 2424 2597 2608
intro 2609
mp 538 803 803
intro 2611
intro 2612
mp 540 803 2613
intro 2614
dne 2615
mp 538 2610 2616
intro 2617
mp 535 803 803
intro 2619
intro 2620
mp 540 803 2621
intro 2622
dne 2623
mp 535 2618 2624
intro 2625
mp 541 2626 803
mp 2417 803 2627
intro 2628
gen 2629
mp 543 2413 2630
intro 2631
dne 2632
intro 2633
intro 2634
intro 2635
gen 2636
gen 2637
gen 2638
gen 2639
mp 628 2406 2640
intro 2641
= 433 203
imp 2643 89
all 2644
spec 265 137 803
= 260 272
imp 2647 89
all 2648
imp 2649 89
= 260 567
imp 2651 89
all 2652
imp 2653 89
= 568 5
imp 2655 89
all 2656
imp 2657 89
imp 2658 264
imp 2654 2659
imp 118 264
imp 340 2661
all 2662
spec 135 51 803
spec 2663 178 2664
spec 2660 137 2665
imp 112 270
spec 185 0 803
spec 2667 17 2668
mp 1767 2669 1774
mp 2650 2666 2670
intro 2571
intro 2672
mp 598 803 2673
intro 2674
dne 2675
mp 593 2671 2676
mp 1810 2646 2677
= 137 17
imp 609 89
imp 2679 2680
imp 2681 89
= 568 6
imp 2683 89
all 2684
imp 2685 89
* 203 137
+ 2687 122
= 2688 725
imp 2689 89
imp 2686 2690
imp 2691 89
* 203 17
+ 2693 5
= 2694 725
imp 2695 89
imp 183 2696
imp 2697 89
= 123 433
imp 2699 89
all 2700
imp 2701 89
+ 433 1
= 2703 122
imp 2704 89
all 2705
imp 2706 89
+ 725 1
= 2708 5
imp 2709 89
all 2710
imp 2711 89
= 8 725
imp 2713 89
all 2714
imp 2715 89
= 433 1
imp 2716 2717
imp 2712 2718
spec 224 137 803
spec 2719 17 2720
= 589 178
imp 2722 89
all 2723
imp 2724 89
* 6 122
+ 2726 17
= 2727 1018
+ 58 137
= 2729 1018
imp 2730 1712
imp 2728 2731
imp 2725 2732
= 568 272
imp 2734 89
all 2735
imp 2736 89
* 178 5
+ 2738 122
= 2739 1040
* 178 1
+ 2741 433
= 2742 1040
imp 2743 214
imp 2740 2744
imp 2737 2745
all 2746
+ 569 1
= 2748 567
imp 2749 89
all 2750
imp 2751 89
* 272 5
+ 2753 137
= 2754 2515
+ 277 17
= 2756 2515
imp 2757 214
imp 2755 2758
imp 2752 2759
all 2760
all 2761
= 575 2540
= 578 2540
imp 2764 214
imp 2763 2765
imp 573 2766
all 2767
all 2768
all 2769
v n11
= 575 2771
= 578 2771
imp 2773 214
imp 2772 2774
imp 573 2775
all 2776
all 2777
all 2778
all 2779
spec 587 725 803
spec 2780 1 2781
spec 2770 5 2782
spec 2762 122 2783
spec 2747 17 2784
spec 2733 137 2785
mp 183 2786 803
mp 2695 2787 803
mp 2689 2788 803
mp 2707 2721 2789
= 2748 178
imp 2791 89
all 2792
imp 2793 89
* 6 433
+ 2795 137
= 2796 1018
+ 58 17
= 2798 1018
imp 2799 2716
imp 2797 2800
imp 2794 2801
s 725
+ 2803 1
= 2804 272
imp 2805 89
all 2806
imp 2807 89
+ 2738 433
= 2809 1040
+ 2741 122
= 2811 1040
imp 2812 214
imp 2810 2813
imp 2808 2814
all 2815
s 1018
+ 2817 1
= 2818 567
imp 2819 89
all 2820
imp 2821 89
+ 2753 725
= 2823 2515
imp 2824 2758
imp 2822 2825
all 2826
all 2827
spec 2770 122 2782
spec 2828 5 2829
spec 2816 137 2830
spec 2802 17 2831
mp 2686 2832 803
mp 2689 2833 803
mp 2695 2834 803
mp 2702 2790 2835
mp 2679 803 2836
+ 2687 5
= 2688 2838
+ 1 137
= 2840 42
imp 2841 2679
+ 1 433
= 2843 13
imp 2844 2482
all 2845
spec 46 122 803
spec 2846 5 2847
spec 2842 2687 2848
= 2796 1
= 1018 1
= 2727 2798
refl 137
law 2853
subst 2241 137 17 2836 2854
refl 2694
law 2856
subst 2852 17 137 2855 2857
= 1 2727
subst 2859 2694 725 803 2857
subst 2851 2694 2838 2858 2860
subst 2850 725 2838 2861 803
mp 2839 2849 2862
mp 609 2837 2863
intro 2864
intro 2865
mp 2695 803 803
intro 2867
intro 2868
mp 2697 803 2869
intro 2870
dne 2871
mp 2695 2866 2872
intro 2873
mp 183 803 803
intro 2875
intro 2876
mp 2697 803 2877
intro 2878
dne 2879
mp 183 2874 2880
intro 2881
+ 899 17
= 2883 1018
imp 2884 89
imp 1749 2885
imp 2886 89
subst 2887 433 203 803 803
mp 2698 2882 2888
intro 2889
mp 2689 803 803
intro 2891
intro 2892
mp 2691 803 2893
intro 2894
dne 2895
mp 2689 2890 2896
intro 2897
mp 2686 803 803
intro 2899
intro 2900
mp 2691 803 2901
intro 2902
dne 2903
mp 2686 2898 2904
intro 2905
= 2748 5
imp 2907 89
all 2908
imp 2909 89
+ 1357 137
= 2911 1018
imp 2912 89
imp 2910 2913
imp 2914 89
subst 2915 433 203 803 803
mp 2692 2906 2916
mp 2682 803 2917
intro 2918
gen 2919
mp 2645 2678 2920
intro 2921
dne 2922
intro 2923
intro 2924
gen 2925
gen 2926
gen 2927
gen 2928
gen 2929
gen 2930
mp 621 2642 2931
intro 2932
* 569 17
+ 2934 137
s 2935
+ 2936 1
= 2937 2935
imp 2938 89
all 2939
imp 2940 89
spec 191 575 803
* 569 5
+ 2943 122
+ 2944 1
= 2945 2935
imp 2946 89
all 2947
imp 2948 89
= 2937 2944
imp 2950 89
all 2951
imp 2952 89
* 2803 122
+ 2954 433
s 2955
+ 2956 1
* 2803 17
+ 2958 137
= 2957 2959
imp 2960 89
all 2961
imp 2962 89
+ 2959 1
= 2964 5
imp 2965 89
all 2966
imp 2967 89
= 2957 5
imp 2969 89
all 2970
imp 2971 89
imp 2968 2972
imp 2963 2973
* 2817 137
+ 2975 725
s 2976
+ 2977 1
= 2978 17
imp 2979 89
all 2980
imp 2981 89
= 2978 5
imp 2983 89
all 2984
imp 2985 89
imp 118 2986
imp 2982 2987
all 2988
s 575
spec 135 2990 803
spec 2989 578 2991
spec 2974 575 2992
+ 2934 569
+ 2994 1
= 2995 2944
imp 2996 89
all 2997
imp 2998 89
= 2937 2994
imp 3000 89
all 3001
imp 3002 89
+ 2954 2803
= 2957 3004
imp 3005 89
all 3006
imp 3007 89
+ 3004 1
= 3009 5
imp 3010 89
all 3011
imp 3012 89
imp 3013 2972
imp 3008 3014
+ 574 567
spec 2989 3016 2991
spec 3015 578 3017
+ 2934 567
+ 3019 1
= 3020 2994
imp 3021 89
all 3022
imp 3023 89
= 2937 3019
imp 3025 89
all 3026
imp 3027 89
+ 2954 569
= 2957 3029
imp 3030 89
all 3031
imp 3032 89
+ 3029 1
= 3034 5
imp 3035 89
all 3036
imp 3037 89
imp 3038 2972
imp 3033 3039
+ 574 272
spec 2989 3041 2991
spec 3040 3016 3042
= 2990 3041
= 2936 1
imp 3045 2972
spec 120 2990 803
spec 3046 3041 3047
= 1 3019
addS 574 122
law 3050
refl 3041
law 3052
subst 3049 3041 2990 3051 3053
mp 3044 3048 3054
mp 3028 3043 3055
+ 2934 1
= 3057 2934
imp 3058 89
all 3059
imp 3060 89
+ 2954 1
= 3062 2954
imp 3063 89
all 3064
imp 3065 89
+ 2954 5
= 3034 3067
imp 3068 89
all 3069
imp 3070 89
imp 2910 3071
imp 3066 3072
+ 2975 1
= 3074 2975
imp 3075 89
all 3076
imp 3077 89
+ 2975 17
+ 3079 1
+ 2975 5
= 3080 3081
imp 3082 89
all 3083
imp 3084 89
imp 118 3085
imp 3078 3086
all 3087
s 1040
* 3089 433
+ 3090 1
= 3091 122
imp 3092 89
all 3093
imp 3094 89
+ 3090 17
+ 3096 1
= 3097 145
imp 3098 89
all 3099
imp 3100 89
imp 118 3101
imp 3095 3102
all 3103
all 3104
spec 154 574 803
spec 3105 574 3106
spec 3088 272 3107
spec 3073 567 3108
spec 107 574 803
mp 3061 3109 3110
mp 573 3111 803
mp 3024 3056 3112
mp 3003 3018 3113
+ 2943 1
= 3115 2944
imp 3116 89
all 3117
imp 3118 89
= 2995 2943
imp 3120 89
all 3121
imp 3122 89
= 3009 2958
imp 3124 89
all 3125
imp 3126 89
+ 2958 1
= 3128 5
imp 3129 89
all 3130
imp 3131 89
imp 3132 3013
imp 3127 3133
+ 2975 2817
+ 3135 1
= 3136 17
imp 3137 89
all 3138
imp 3139 89
= 3136 5
imp 3141 89
all 3142
imp 3143 89
imp 118 3144
imp 3140 3145
all 3146
spec 135 3016 803
spec 3147 577 3148
spec 3134 578 3149
* 569 178
+ 3151 1
= 3152 2943
imp 3153 89
all 3154
imp 3155 89
= 2995 3151
imp 3157 89
all 3158
imp 3159 89
* 2803 272
= 3009 3161
imp 3162 89
all 3163
imp 3164 89
+ 3161 1
= 3166 5
imp 3167 89
all 3168
imp 3169 89
imp 3170 3013
imp 3165 3171
* 567 6
spec 3147 3173 3148
spec 3172 577 3174
= 3016 3173
= 2994 1
imp 3177 3013
spec 120 3016 803
spec 3178 3173 3179
= 1 3151
mulS 567 5
law 3182
refl 3173
law 3184
subst 3181 3173 3016 3183 3185
mp 3176 3180 3186
mp 3160 3175 3187
= 2748 569
imp 3189 89
all 3190
imp 3191 89
= 2804 2803
imp 3193 89
all 3194
imp 3195 89
* 2803 5
= 3166 3197
imp 3198 89
all 3199
imp 3200 89
imp 1749 3201
imp 3196 3202
= 2818 2817
imp 3204 89
all 3205
imp 3206 89
* 2817 17
+ 3208 1
* 2817 5
= 3209 3210
imp 3211 89
all 3212
imp 3213 89
imp 118 3214
imp 3207 3215
all 3216
+ 3089 1
= 3218 122
imp 3219 89
all 3220
imp 3221 89
* 3089 17
+ 3223 1
= 3224 158
imp 3225 89
all 3226
imp 3227 89
imp 118 3228
imp 3222 3229
all 3230
all 3231
spec 167 567 803
spec 3232 567 3233
spec 3217 6 3234
spec 3203 1 3235
spec 107 567 803
mp 3192 3236 3237
mp 196 3238 803
mp 3156 3188 3239
mp 3123 3150 3240
= 578 578
spec 3117 17 803
refl 578
law 3244
mp 3242 3243 3245
intro 3246
mp 3119 3241 3247
mp 2999 3114 3248
mp 2953 2993 3249
= 578 575
= 2944 1
imp 3252 2968
spec 120 578 803
spec 3253 575 3254
= 1 2935
refl 575
law 3257
subst 3256 575 433 803 3258
subst 3252 433 575 3259 803
mp 3251 3255 3260
mp 2949 3250 3261
mp 2941 2942 3262
intro 3263
imp 214 89
spec 565 1 803
spec 564 5 3266
mp 3265 3267 803
mp 196 3264 3268
intro 3269
dne 3270
intro 3271
intro 3272
intro 3273
gen 3274
gen 3275
gen 3276
gen 3277
gen 3278
gen 3279
mp 588 2933 3280
intro 3281
imp 1687 89
spec 220 1 803
spec 219 5 3284
imp 131 89
= 8 122
imp 3287 89
all 3288
imp 3289 89
imp 3286 3290
spec 216 5 803
spec 3291 1 3292
mp 210 3293 803
mp 214 3285 3294
imp 610 131
spec 120 5 803
spec 3296 1 3297
refl 1
law 3299
subst 1687 1 5 803 3300
mp 114 3298 3301
mp 118 803 3302
intro 3303
mp 3283 3295 3304
intro 3305
gen 3306
gen 3307
mp 566 3282 3308
intro 3309
= 295 137
imp 3311 89
imp 294 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 264 3320
spec 307 5 803
spec 3321 1 3322
spec 1771 1 1772
spec 112 1 803
mp 112 3324 3325
subst 201 0 1 803 1777
mp 201 803 3327
intro 3328
mp 1769 3326 3329
mp 264 3323 3330
imp 2130 89
imp 647 201
imp 608 89
all 3334
imp 3335 89
imp 653 3336
imp 3337 89
imp 3333 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
spec 3341 5 803
imp 541 2339
imp 608 2240
all 3346
imp 2349 2267
all 3348
all 3349
spec 552 122 803
spec 3350 17 3351
spec 3347 5 3352
spec 3345 1 3353
mp 299 3354 803
mp 548 3344 3355
intro 3356
mp 3343 803 3357
intro 3358
gen 3359
mp 301 803 3360
intro 3361
dne 3362
mp 3332 803 3363
intro 3364
gen 3365
mp 304 3331 3366
intro 3367
dne 3368
mp 561 803 3369
intro 3370
= 0 0
imp 201 3372
* 5 0
+ 3374 1
= 3375 17
imp 3376 89
imp 344 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 264 3382
imp 3383 89
imp 3373 3384
imp 3385 89
spec 559 0 803
intro 1777
mp 3373 803 3388
imp 264 1769
spec 199 0 803
spec 3390 1 3391
mp 264 3392 803
subst 1687 1 0 803 3300
mp 1768 3393 3394
intro 3395
dne 3396
intro 3397
mp 3383 3389 3398
intro 3399
mp 3386 3387 3400
intro 3401
mp 561 803 3402
intro 3403
mp 202 3371 3404
intro 3405
dne 3406
gen 3407
gen 3408
mp 563 3310 3409
intro 3410
spec 3390 17 3391
= 260 178
imp 3413 89
all 3414
imp 3415 89
imp 196 264
imp 3416 3417
spec 2663 203 2664
spec 3418 17 3419
spec 2667 1 2668
mp 112 3421 3325
mp 270 3420 3422
mp 298 803 1785
intro 3424
dne 3425
mp 294 3423 3426
mp 315 3412 3427
refl 17
law 3429
subst 310 17 0 803 3430
mp 1762 3428 3431
intro 3432
dne 3433
intro 3434
mp 531 803 3435
spec 542 1 803
mp 299 3437 803
intro 3438
intro 3439
mp 545 3436 3440
intro 3441
intro 3442
gen 3443
gen 3444
gen 3445
gen 3446
mp 553 3411 3447
intro 3448
+ 122 69
+ 0 70
= 3450 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
spec 431 1 803
spec 430 5 3459
+ 137 69
= 3461 3451
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
+ 137 70
= 3450 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
+ 137 158
+ 433 316
= 3477 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
+ 433 158
+ 17 316
= 3486 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 3477 3487
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3494 3501
imp 3485 3502
+ 433 467
= 3504 479
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 3504 470
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 477 3518
imp 3511 3519
all 3520
spec 465 1 803
spec 464 5 3522
spec 3521 17 3523
spec 3503 0 3524
+ 122 70
= 3461 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
= 417 3478
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3494 3540
spec 489 1 803
spec 488 17 3542
spec 3541 5 3543
= 70 433
imp 3545 89
all 3546
imp 3547 89
+ 433 1189
+ 17 1844
= 3549 3550
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 3494
imp 3548 3558
= 316 725
imp 3560 89
all 3561
imp 3562 89
+ 122 2008
+ 17 1887
= 3564 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 477
imp 3563 3573
all 3574
spec 499 1 803
spec 498 122 3576
spec 3575 17 3577
spec 3559 5 3578
mp 513 803 803
intro 3580
intro 3581
mp 515 803 3582
intro 3583
dne 3584
mp 372 803 803
intro 3586
intro 3587
mp 512 3585 3588
intro 3589
dne 3590
mp 372 3579 3591
mp 444 3592 803
mp 3533 3544 3593
mp 3476 3525 3594
spec 502 1 803
spec 501 17 3596
mp 368 803 803
intro 3598
intro 3599
mp 515 803 3600
intro 3601
dne 3602
mp 368 3597 3603
mp 3468 3595 3604
mp 3458 3460 3605
mp 249 803 3606
mp 372 803 3591
imp 729 368
imp 507 3609
all 3610
imp 3611 89
imp 3548 3612
imp 3613 89
imp 3614 89
imp 916 3615
mp 3614 803 803
intro 3617
intro 3618
mp 3616 803 3619
intro 3620
dne 3621
mp 3611 803 803
intro 3623
intro 3624
mp 3613 3622 3625
intro 3626
dne 3627
spec 3610 1 3628
+ 433 69
= 3630 3451
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
spec 430 122 3459
= 3630 3469
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
+ 725 158
= 3646 3478
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
= 3646 3487
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3494 3660
imp 3653 3661
+ 1018 467
= 3663 479
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 3663 470
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 477 3677
imp 3670 3678
all 3679
spec 464 122 3522
spec 3680 17 3681
spec 3662 0 3682
+ 433 70
= 3461 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
spec 3541 122 3543
= 70 725
imp 3693 89
all 3694
imp 3695 89
= 2009 3565
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 3494
imp 3696 3704
= 316 1018
imp 3706 89
all 3707
imp 3708 89
+ 122 2029
+ 17 2031
= 3710 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 477
imp 3709 3719
all 3720
spec 498 137 3576
spec 3721 17 3722
spec 3705 122 3723
mp 507 3724 803
+ 137 1844
= 3549 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
+ 725 2008
= 3734 3565
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
+ 17 2008
+ 725 1887
= 3742 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3741 3750
+ 17 2029
= 3752 2032
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3718 3759
all 3760
spec 489 137 803
spec 3761 122 3762
spec 3751 17 3763
mp 3733 3764 803
mp 2005 3725 3765
mp 3691 3692 3766
mp 3645 3683 3767
mp 368 3597 803
mp 3468 3768 3769
mp 3637 3638 3770
mp 372 3629 3771
mp 507 3772 803
intro 3773
intro 3774
gen 3775
mp 518 3608 3776
intro 3777
mp 521 3607 3778
intro 3779
intro 3780
intro 3781
gen 3782
gen 3783
gen 3784
gen 3785
mp 530 3449 3786
intro 3787
+ 0 469
= 468 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
+ 17 2164
= 3797 418
imp 3798 89
all 3799
imp 3800 89
spec 3794 0 803
+ 5 2157
= 3803 3451
spec 3799 1 803
= 3797 1
= 158 1
+ 0 158
= 1 3808
= 3808 1
+ 0 895
spec 3 895 803
= 3808 2
refl 3451
law 3814
subst 3813 70 895 902 3815
subst 3810 3811 895 3812 3816
subst 3809 3451 895 3817 3815
subst 3807 895 3451 3818 902
subst 898 70 5 803 904
subst 610 70 3451 3819 3820
+ 5 0
add0 5
law 3823
= 3797 25
refl 3803
law 3826
subst 3825 2157 0 2173 3827
subst 3806 3822 5 3824 3828
subst 3806 5 3451 3821 3829
mp 3804 3805 3830
intro 3831
mp 3801 3802 3832
intro 3833
mp 3796 803 3834
intro 3835
gen 3836
mp 428 803 3837
intro 3838
dne 3839
intro 3840
gen 3841
gen 3842
mp 503 3788 3843
intro 3844
+ 122 1844
= 1997 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
+ 137 1887
= 2009 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
+ 725 2029
+ 433 2031
= 3862 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
* 1018 536
+ 433 3871
= 3872 3854
imp 3873 89
all 3874
imp 3875 89
spec 3868 69 803
* 725 69
+ 137 3878
* 725 70
+ 122 3880
= 3879 3881
spec 3874 70 803
= 3872 1
* 1187 5
+ 137 3885
* 1018 122
* 3887 17
+ 433 3888
= 3889 1
+ 433 1187
= 3891 1
= 1997 1
+ 122 1188
* 3887 5
+ 137 3895
= 3896 1
* 17 725
* 1 3898
+ 3899 122
* 1018 158
+ 137 3901
= 1 3902
= 3902 1
+ 122 3899
= 138 2840
spec 15 122 803
spec 3906 3899 3907
= 3902 138
= 3901 1
* 725 895
* 1018 1057
= 3912 1
* 1 1187
* 5 3887
= 3915 59
* 1 1018
= 1887 3917
spec 66 725 803
spec 3918 17 3919
refl 3914
law 3921
subst 3916 1187 3898 3920 3922
* 1 725
* 3924 17
* 5 1018
* 3926 1
* 5 1887
= 3927 3928
spec 85 725 1475
spec 3929 17 3930
* 1844 17
* 2008 122
= 3933 899
spec 3918 1 3919
refl 3932
law 3936
subst 3934 1844 3924 3935 3937
= 1 3933
* 2008 1
* 1018 59
= 3940 3941
* 2029 1
* 1040 59
= 3943 3944
all 3945
spec 86 725 803
spec 3946 1 3947
spec 3942 17 3948
subst 3939 3932 3911 3949 3937
subst 3913 3932 3925 3938 3950
subst 3913 3925 3914 3931 3951
subst 3913 3914 3899 3923 3952
= 3901 1887
refl 3880
law 3955
subst 3954 70 895 902 3956
subst 3910 3911 3899 3953 3957
refl 3881
law 3959
subst 3909 3880 3899 3958 3960
subst 3904 3905 3900 3908 3961
subst 3903 3881 3900 3962 3960
= 3896 138
= 3895 1
* 3898 1
* 122 1018
* 3967 5
= 3968 1
* 17 3924
* 122 3926
= 3971 1
* 895 725
spec 1501 725 1502
* 70 725
* 158 1018
= 3976 3917
refl 3975
law 3978
subst 3977 70 895 902 3979
= 1 3976
spec 1376 725 1512
subst 3981 3975 3970 3982 3979
subst 3972 3975 3973 3980 3983
subst 3972 3973 3899 3974 3984
* 17 1844
* 122 2008
= 3987 316
refl 3986
law 3989
subst 3988 1844 3924 3935 3990
* 3967 1
* 122 1887
= 3992 3993
spec 1510 725 1511
spec 3994 1 3995
subst 3969 3986 3970 3991 3996
subst 3969 3970 3899 3985 3997
= 3895 64
refl 1188
law 4000
subst 3999 1187 3898 3920 4001
subst 3965 3966 3899 3998 4002
refl 3894
law 4004
subst 3964 1188 3899 4003 4005
subst 3897 3905 3900 3908 4006
subst 3897 3900 3881 3963 4007
+ 137 64
= 1997 4009
= 1 3887
refl 1187
law 4012
subst 4011 1187 433 803 4013
refl 437
law 4015
subst 4010 433 1187 4014 4016
subst 3893 3894 3881 4008 4017
subst 3892 437 3881 4018 803
+ 433 895
= 3889 4020
refl 3886
law 4022
subst 4021 1187 433 803 4023
subst 3890 435 3881 4019 4024
* 5 3898
+ 4026 137
= 1 3889
+ 137 4026
= 2703 2843
spec 15 137 803
spec 4030 4026 4031
= 3889 2703
= 3888 1
* 3898 5
* 3967 17
= 4036 1
* 5 725
* 17 4038
* 17 1018
* 122 4040
= 4041 1
* 941 725
= 1494 1517
spec 1377 17 1378
spec 4044 725 4045
* 69 725
* 536 1018
= 4048 3917
spec 900 5 901
refl 4047
law 4051
subst 4049 69 941 4050 4052
= 1 4048
= 702 1452
spec 1510 5 1511
spec 4055 725 4056
subst 4054 4047 4039 4057 4052
subst 4042 4047 4043 4053 4058
subst 4042 4043 4026 4046 4059
* 17 1189
* 1018 17
* 122 4062
= 4063 316
spec 3918 5 3919
refl 4061
law 4066
subst 4064 1189 4038 4065 4067
spec 3994 5 3995
subst 4037 4061 4039 4068 4069
subst 4037 4039 4026 4060 4070
= 3888 895
refl 3885
law 4073
subst 4072 1187 3898 3920 4074
subst 4034 4035 4026 4071 4075
subst 4033 3885 4026 4076 4023
subst 3890 4029 4027 4032 4077
subst 4028 3886 4027 4078 4023
= 3872 2703
= 3871 1
* 725 941
* 1018 749
= 4083 1
* 5 1187
* 17 3887
= 4086 70
refl 4085
law 4088
subst 4087 1187 3898 3920 4089
* 4038 17
* 4040 1
* 17 1887
= 4092 4093
spec 1377 725 1378
spec 4094 17 4095
* 1189 17
* 4062 122
= 4098 899
refl 4097
law 4100
subst 4099 1189 4038 4065 4101
= 1 4098
* 4062 1
* 1018 70
= 4104 4105
spec 3946 5 3947
spec 4106 17 4107
subst 4103 4097 4082 4108 4101
subst 4084 4097 4091 4102 4109
subst 4084 4091 4085 4096 4110
subst 4084 4085 4026 4090 4111
= 3871 1887
refl 3878
law 4114
subst 4113 69 941 4050 4115
subst 4081 4082 4026 4112 4116
refl 3879
law 4118
subst 4080 3878 4026 4117 4119
subst 3884 4029 4027 4032 4120
subst 3884 4027 3886 4079 4121
subst 3884 3886 3881 4025 4122
mp 3882 3883 4123
intro 4124
mp 3876 3877 4125
intro 4126
mp 3870 803 4127
intro 4128
gen 4129
mp 440 803 4130
intro 4131
dne 4132
mp 3861 803 4133
intro 4134
gen 4135
mp 443 803 4136
intro 4137
dne 4138
mp 3853 803 4139
intro 4140
gen 4141
mp 493 803 4142
intro 4143
dne 4144
intro 4145
intro 4146
gen 4147
gen 4148
gen 4149
gen 4150
mp 500 3845 4151
intro 4152
spec 2003 1 803
= 470 468
spec 1991 5 803
+ 137 1180
= 1 4157
refl 468
law 4159
subst 4158 468 470 803 4160
mp 4155 4156 4161
intro 4162
mp 1993 4154 4163
intro 4164
mp 2005 803 4165
intro 4166
gen 4167
mp 473 803 4168
intro 4169
dne 4170
mp 1996 803 4171
intro 4172
gen 4173
mp 476 803 4174
intro 4175
dne 4176
intro 4177
gen 4178
gen 4179
gen 4180
mp 490 4153 4181
intro 4182
= 3549 3846
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
= 3734 3854
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
+ 1018 2029
= 4198 3863
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
* 2515 5
+ 1040 4206
* 2515 1
+ 725 4208
= 4207 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
* 1040 143
+ 1018 4217
= 4218 3863
imp 4219 89
all 4220
imp 4221 89
spec 4214 145 803
* 1018 145
+ 725 4224
* 1018 25
+ 137 4226
= 4225 4227
spec 4220 25 803
= 4218 1
+ 725 3887
+ 4231 2008
* 1040 137
+ 1018 4233
* 1040 17
+ 4234 4235
= 4236 1
+ 433 4062
+ 4238 2008
+ 725 2520
+ 4240 4235
= 4241 1
+ 2009 4062
+ 725 4235
+ 4244 2520
= 4245 1
+ 3854 4062
+ 433 2029
+ 4248 2520
= 4249 1
+ 4040 137
+ 3917 4251
* 1040 145
+ 433 4253
= 1 4254
= 4254 1
+ 3917 4040
+ 137 4257
* 5 1040
* 122 1040
+ 4259 4260
+ 433 4261
= 4262 1
+ 137 4040
+ 3917 4264
+ 433 4260
+ 4259 4266
+ 4259 1
= 4267 4268
spec 4030 4040 4031
refl 4265
law 4271
subst 4269 4264 4251 4270 4272
+ 433 4268
+ 4259 2703
= 4274 4275
+ 725 8
+ 5 2708
= 4277 4278
all 4279
spec 34 137 803
spec 4280 3917 4281
spec 4276 4040 4282
subst 4263 4265 4252 4273 4283
= 4254 2703
= 4253 1
* 1018 42
+ 5 122
* 1040 4288
= 4289 1
+ 1887 4062
+ 2029 2520
= 4292 1
+ 3917 4062
+ 4259 2520
= 4295 4268
* 1 1040
= 2031 4297
spec 66 1018 803
spec 4298 17 4299
refl 4294
law 4301
subst 4296 4062 4040 4300 4302
+ 1 2520
= 4292 4304
spec 4298 1 4299
refl 4291
law 4307
subst 4305 1887 3917 4306 4308
subst 4293 4294 4257 4303 4309
* 1040 8
+ 2029 2031
= 4311 4312
* 2515 8
+ 4206 4208
= 4314 4315
all 4316
spec 74 1018 803
spec 4317 1 4318
spec 4313 17 4319
subst 4290 4291 4257 4310 4320
= 4253 2031
+ 1 122
= 123 4323
spec 15 17 803
spec 4324 1 4325
refl 4226
law 4327
subst 4322 25 42 4326 4328
subst 4286 4287 4257 4321 4329
refl 4227
law 4331
subst 4285 4226 4257 4330 4332
subst 4256 4258 4252 4284 4333
subst 4255 4227 4252 4334 4332
+ 3917 137
+ 4336 4040
+ 4259 433
+ 4338 4260
= 4339 1
+ 4338 1
= 4341 4275
* 17 2515
+ 4343 5
+ 4344 1
+ 4343 8
= 4345 4346
all 4347
spec 23 3917 803
spec 4348 137 4349
spec 4342 4040 4350
subst 4340 4265 4252 4273 4351
+ 4336 4062
+ 4338 2520
= 4354 4341
refl 4353
law 4356
subst 4355 4062 4040 4300 4357
= 4249 4304
= 4248 1
+ 137 3917
spec 4030 3917 4031
= 4248 2703
refl 3854
law 4364
subst 4363 1887 3917 4306 4365
subst 4360 4361 4336 4362 4366
refl 4247
law 4368
subst 4359 3854 4336 4367 4369
subst 4250 4353 4337 4358 4370
subst 4250 4337 4252 4352 4371
subst 4250 4252 4227 4335 4372
= 4245 4304
refl 4243
law 4375
subst 4374 2009 3854 803 4376
subst 4246 4247 4227 4373 4377
+ 4040 433
+ 3926 4379
= 1 4245
+ 3926 433
+ 4382 4040
* 17 1040
+ 4384 725
+ 4385 4260
= 4386 1
+ 433 4040
+ 3926 4388
+ 725 4260
+ 4384 4390
+ 4384 1
= 4391 4392
+ 1 725
= 2708 4394
spec 15 433 803
spec 4395 4040 4396
refl 4389
law 4398
subst 4393 4388 4379 4397 4399
+ 4385 1
+ 4384 2708
= 4401 4402
* 122 2515
+ 4404 5
+ 4405 1
+ 4404 8
= 4406 4407
all 4408
spec 23 3926 803
spec 4409 433 4410
spec 4403 4040 4411
subst 4387 4389 4380 4400 4412
+ 4382 4062
+ 4385 2520
= 4415 4401
refl 4414
law 4417
subst 4416 4062 4040 4300 4418
= 4244 1
+ 433 3926
spec 4395 3926 4396
= 4244 2708
spec 4298 5 4299
refl 2009
law 4425
subst 4423 2008 3926 4424 4426
subst 4420 4421 4382 4422 4427
subst 4374 2009 4382 4428 4376
subst 4246 4414 4383 4419 4429
subst 4246 4383 4380 4413 4430
subst 4381 4243 4380 4431 4376
+ 4379 3926
+ 4260 725
+ 4434 4384
= 4435 1
+ 4040 4382
+ 4260 4392
+ 4260 1
+ 4384 4439
= 4438 4440
* 137 2515
+ 4442 8
+ 4442 1
+ 5 4444
= 4443 4445
all 4446
spec 34 4040 803
spec 4447 3926 4448
spec 4441 433 4449
+ 4040 4421
+ 725 4384
+ 4260 4452
= 4453 4439
refl 4451
law 4455
subst 4454 4421 4382 4422 4456
+ 4434 1
+ 4260 2708
= 4458 4459
+ 4442 5
+ 4461 1
= 4462 4443
all 4463
spec 23 4040 803
spec 4464 433 4465
spec 4460 3926 4466
subst 4436 4451 4437 4457 4467
subst 4436 4437 4380 4450 4468
+ 4379 2008
+ 4434 4235
= 4471 4458
refl 4470
law 4473
subst 4472 2008 3926 4424 4474
+ 1 4235
= 4241 4476
= 4240 1
= 4240 2708
refl 4238
law 4480
subst 4479 4062 4040 4300 4481
subst 4478 4388 4379 4397 4482
refl 4239
law 4484
subst 4477 4238 4379 4483 4485
subst 4242 4470 4433 4475 4486
subst 4242 4433 4380 4469 4487
subst 4242 4380 4243 4432 4488
subst 4242 4243 4227 4378 4489
= 4236 4476
refl 4232
law 4492
subst 4491 4231 4238 803 4493
subst 4237 4239 4227 4490 4494
+ 3967 725
+ 3926 4496
= 1 4236
+ 4496 3926
* 137 1040
+ 4500 1018
+ 4501 4384
= 4502 1
+ 3926 725
+ 3967 4504
+ 4500 4392
+ 4500 1
+ 4384 4507
= 4506 4508
* 433 2515
+ 4510 8
+ 4510 1
+ 5 4512
= 4511 4513
all 4514
spec 34 3967 803
spec 4515 3926 4516
spec 4509 725 4517
+ 725 3926
+ 3967 4519
+ 1018 4384
+ 4500 4521
= 4522 4507
+ 1018 1
+ 1 1018
= 4524 4525
spec 15 725 803
spec 4526 3926 4527
refl 4520
law 4529
subst 4523 4519 4504 4528 4530
+ 4501 1
+ 4500 4524
= 4532 4533
+ 4510 5
+ 4535 1
= 4536 4511
all 4537
spec 23 3967 803
spec 4538 725 4539
spec 4534 3926 4540
subst 4503 4520 4505 4531 4541
subst 4503 4505 4497 4518 4542
+ 4496 2008
+ 4501 4235
= 4545 4532
refl 4544
law 4547
subst 4546 2008 3926 4424 4548
= 4234 1
+ 725 3967
spec 4526 3967 4527
= 4234 4524
spec 4298 122 4299
refl 4231
law 4555
subst 4553 3887 3967 4554 4556
subst 4550 4551 4496 4552 4557
subst 4491 4231 4496 4558 4493
subst 4237 4544 4499 4549 4559
subst 4237 4499 4497 4543 4560
subst 4498 4232 4497 4561 4493
+ 3926 3967
+ 725 4563
+ 4384 4500
+ 1018 4565
= 4566 1
+ 3926 4551
+ 1018 4500
+ 4384 4569
= 4570 4392
refl 4568
law 4572
subst 4571 4551 4496 4552 4573
+ 1018 4392
+ 4384 4524
= 4575 4576
+ 1040 8
+ 1040 1
+ 5 4579
= 4578 4580
all 4581
spec 34 725 803
spec 4582 3926 4583
spec 4577 3967 4584
subst 4567 4568 4497 4574 4585
= 4218 4524
= 4217 1
* 1018 4288
+ 17 137
* 1040 4590
= 4591 1
+ 2008 3887
+ 4235 4233
= 4594 1
+ 3926 3887
+ 4384 4233
= 4597 4392
refl 4596
law 4599
subst 4598 3887 3967 4554 4600
+ 1 4233
= 4594 4602
refl 4593
law 4604
subst 4603 2008 3926 4424 4605
subst 4595 4596 4563 4601 4606
* 1040 25
+ 4235 2031
= 4608 4609
spec 4317 5 4318
spec 4610 122 4611
subst 4592 4593 4563 4607 4612
= 4217 2031
spec 3906 5 3907
refl 4224
law 4616
subst 4614 145 4288 4615 4617
subst 4588 4589 4563 4613 4618
refl 4225
law 4620
subst 4587 4224 4563 4619 4621
subst 4230 4564 4497 4586 4622
subst 4230 4497 4232 4562 4623
subst 4230 4232 4227 4495 4624
mp 4228 4229 4625
intro 4626
mp 4222 4223 4627
intro 4628
mp 4216 803 4629
intro 4630
gen 4631
mp 3857 803 4632
intro 4633
dne 4634
mp 4205 803 4635
intro 4636
gen 4637
mp 3860 803 4638
intro 4639
dne 4640
mp 4197 803 4641
intro 4642
gen 4643
mp 440 803 4644
intro 4645
dne 4646
mp 4190 803 4647
intro 4648
gen 4649
mp 443 803 4650
intro 4651
dne 4652
intro 4653
intro 4654
gen 4655
gen 4656
gen 4657
gen 4658
mp 466 4183 4659
intro 4660
+ 122 156
= 469 4662
imp 4663 89
all 4664
imp 4665 89
= 469 156
imp 4667 89
all 4668
imp 4669 89
+ 137 5
= 436 4671
imp 4672 89
all 4673
imp 4674 89
= 436 137
imp 4676 89
all 4677
imp 4678 89
imp 4675 4679
imp 1123 4680
= 1844 5
imp 4682 89
all 4683
imp 4684 89
= 1844 18
imp 4686 89
all 4687
imp 4688 89
= 1844 17
imp 4690 89
all 4691
imp 4692 89
imp 4689 4693
imp 4685 4694
all 4695
spec 415 122 803
spec 4696 17 4697
spec 4681 158 4698
= 158 158
spec 4668 5 803
refl 158
law 4702
mp 4700 4701 4703
intro 4704
mp 4670 4699 4705
= 316 417
spec 4664 1 803
= 467 1
= 1 4662
refl 417
law 4711
subst 4710 417 418 803 4712
+ 0 467
= 1 4714
= 4714 1
+ 0 899
spec 3 899 803
= 4714 2
refl 418
law 4720
subst 4719 316 899 1481 4721
subst 4716 4717 899 4718 4722
subst 4715 418 899 4723 4721
subst 4709 899 418 4724 1481
subst 4709 418 417 4713 4725
mp 4707 4708 4726
intro 4727
mp 4666 4706 4728
mp 494 803 4729
intro 4730
gen 4731
mp 421 803 4732
intro 4733
dne 4734
mp 398 803 4735
intro 4736
gen 4737
mp 424 803 4738
intro 4739
dne 4740
intro 4741
gen 4742
gen 4743
mp 432 4661 4744
intro 4745
+ 5 17
= 316 4747
imp 4748 89
all 4749
imp 4750 89
= 469 18
imp 4752 89
all 4753
imp 4754 89
imp 4755 1113
imp 1553 4756
= 436 18
imp 4758 89
all 4759
imp 4760 89
imp 4761 1123
imp 1119 4762
all 4763
spec 410 17 803
spec 4764 1 4765
spec 4757 5 4766
mp 406 4767 803
spec 2301 1 2302
subst 1113 8 13 4769 803
mp 4751 4768 4770
intro 4771
intro 4772
gen 4773
gen 4774
gen 4775
mp 416 4746 4776
intro 4777
+ 122 17
= 469 4779
imp 4780 89
all 4781
+ 137 122
+ 4783 1
= 4784 137
imp 4785 89
all 4786
imp 4787 89
spec 102 137 803
subst 4685 0 17 3431 4789
intro 4790
= 123 0
imp 4792 89
all 4793
imp 4794 89
spec 244 17 803
+ 122 137
+ 4797 1
+ 0 137
= 4798 4799
imp 4800 89
all 4801
imp 4802 89
+ 4671 1
+ 0 5
= 4804 4805
imp 4806 89
all 4807
imp 4808 89
= 138 0
imp 4810 89
all 4811
imp 4812 89
imp 4809 4813
+ 433 5
+ 4815 1
= 4816 18
imp 4817 89
all 4818
imp 4819 89
= 2703 17
imp 4821 89
all 4822
imp 4823 89
imp 4820 4824
all 4825
spec 176 17 803
spec 4826 0 4827
spec 4814 122 4828
= 4784 4799
imp 4830 89
all 4831
imp 4832 89
= 4798 4783
imp 4834 89
all 4835
imp 4836 89
+ 137 433
+ 4838 1
+ 433 137
= 4839 4840
imp 4841 89
all 4842
imp 4843 89
+ 4840 1
= 4845 5
imp 4846 89
all 4847
imp 4848 89
= 4839 5
imp 4850 89
all 4851
imp 4852 89
imp 4849 4853
imp 4844 4854
+ 0 122
+ 433 725
+ 4857 1
= 4858 17
imp 4859 89
all 4860
imp 4861 89
= 4858 5
imp 4863 89
all 4864
imp 4865 89
imp 118 4866
imp 4862 4867
all 4868
+ 17 122
spec 135 4870 803
spec 4869 4779 4871
spec 4855 4856 4872
= 4870 4779
= 4797 1
imp 4875 4853
spec 120 4870 803
spec 4876 4779 4877
= 1 4783
spec 3906 17 3907
refl 4779
law 4881
subst 4879 4779 4870 4880 4882
mp 4874 4878 4883
mp 4837 4873 4884
= 138 4799
imp 4886 89
all 4887
imp 4888 89
= 4845 433
imp 4890 89
all 4891
imp 4892 89
= 2703 5
imp 4894 89
all 4895
imp 4896 89
imp 4897 4849
imp 4893 4898
+ 725 433
+ 4900 1
= 4901 17
imp 4902 89
all 4903
imp 4904 89
= 4901 5
imp 4906 89
all 4907
imp 4908 89
imp 118 4909
imp 4905 4910
all 4911
spec 135 4779 803
spec 4912 122 4913
spec 4899 4856 4914
mp 4788 4915 803
= 122 4856
= 137 1
imp 4918 4897
spec 120 122 803
spec 4919 4856 4920
= 1 4799
spec 3 122 803
refl 4856
law 4924
subst 4922 4856 122 4923 4925
mp 4917 4921 4926
mp 4889 4916 4927
mp 4833 4885 4928
mp 4803 4829 4929
mp 4795 4796 4930
mp 309 4791 4931
intro 4932
= 2453 137
imp 4934 89
all 4935
imp 4936 89
= 4784 434
imp 4938 89
all 4939
imp 4940 89
= 4845 1187
imp 4942 89
all 4943
imp 4944 89
+ 1187 1
= 4946 5
imp 4947 89
all 4948
imp 4949 89
imp 4950 4849
imp 4945 4951
spec 4912 469 4913
spec 4952 122 4953
= 4779 469
= 4783 1
imp 4956 4849
spec 120 4779 803
spec 4957 469 4958
= 1 434
refl 469
law 4961
subst 4960 469 4779 803 4962
mp 4955 4959 4963
mp 4941 4954 4964
= 2229 137
imp 4966 89
all 4967
imp 4968 89
= 2453 1180
imp 4970 89
all 4971
imp 4972 89
* 725 122
= 4946 4974
imp 4975 89
all 4976
imp 4977 89
+ 4974 1
= 4979 5
imp 4980 89
all 4981
imp 4982 89
imp 4983 4950
imp 4978 4984
+ 3887 1
= 4986 17
imp 4987 89
all 4988
imp 4989 89
= 4986 5
imp 4991 89
all 4992
imp 4993 89
imp 118 4994
imp 4990 4995
all 4996
spec 135 469 803
spec 4997 467 4998
spec 4985 122 4999
= 2703 433
imp 5001 89
all 5002
imp 5003 89
= 2708 725
imp 5005 89
all 5006
imp 5007 89
= 4946 1189
imp 5009 89
all 5010
imp 5011 89
imp 118 5012
imp 5008 5013
= 4524 1018
imp 5015 89
all 5016
imp 5017 89
+ 4062 1
= 5019 2008
imp 5020 89
all 5021
imp 5022 89
imp 118 5023
imp 5018 5024
all 5025
= 4579 122
imp 5027 89
all 5028
imp 5029 89
+ 4235 1
= 5031 158
imp 5032 89
all 5033
imp 5034 89
imp 118 5035
imp 5030 5036
all 5037
all 5038
spec 167 137 803
spec 5039 137 5040
spec 5026 1 5041
spec 5014 5 5042
spec 107 137 803
mp 5004 5043 5044
mp 214 5045 3294
mp 4973 5000 5046
= 467 122
= 1180 1
imp 5049 4983
spec 120 467 803
spec 5050 122 5051
mp 5048 5052 803
mp 4969 5047 5053
mp 4937 4965 5054
mp 4788 4933 5055
mp 1557 803 5056
intro 5057
= 1844 137
imp 5059 89
all 5060
imp 5061 89
spec 5060 1 803
= 1989 4783
+ 1 1189
= 5065 2840
= 1189 137
imp 5066 5067
+ 1 4062
= 5069 13
= 4062 5
imp 5070 5071
all 5072
spec 46 436 803
spec 5073 122 5074
spec 5068 137 5075
= 3549 1
+ 1180 436
+ 4974 1189
= 5079 1
* 433 25
* 725 145
= 5082 1
= 5082 1844
refl 5081
law 5085
subst 5084 25 5 803 5086
subst 5083 434 4783 803 5087
= 1 5082
* 725 123
+ 4974 1844
= 5090 5091
* 1018 8
+ 2008 1887
= 5093 5094
all 5095
spec 74 433 803
spec 5096 17 5097
spec 5092 1 5098
subst 5089 5081 5078 5099 5086
subst 5080 5081 4783 5088 5100
= 3549 5065
= 1 4974
refl 1180
law 5104
subst 5103 1180 137 803 5105
refl 1989
law 5107
subst 5102 137 1180 5106 5108
subst 5077 5078 4783 5101 5109
mp 5064 5076 5110
mp 1554 5063 5111
intro 5112
mp 5062 803 5113
intro 5114
gen 5115
mp 117 803 5116
intro 5117
dne 5118
mp 1557 803 5119
intro 5120
mp 210 5058 5121
intro 5122
dne 5123
mp 1557 803 5124
intro 5125
gen 5126
mp 4782 803 5127
intro 5128
dne 5129
mp 1553 803 5130
intro 5131
gen 5132
mp 397 803 5133
intro 5134
dne 5135
intro 5136
intro 5137
gen 5138
gen 5139
gen 5140
mp 411 4778 5141
intro 5142
mp 378 803 803
intro 5144
intro 5145
mp 380 803 5146
intro 5147
dne 5148
mp 249 803 803
intro 5150
intro 5151
mp 377 5149 5152
intro 5153
dne 5154
mp 249 803 5155
mp 380 803 3600
intro 5157
dne 5158
mp 368 803 5159
imp 372 368
imp 507 5161
= 70 122
imp 5163 89
all 5164
imp 5165 89
all 5162
imp 5167 89
imp 5166 5168
imp 5169 89
imp 5170 89
imp 916 5171
mp 5170 803 803
intro 5173
intro 5174
mp 5172 803 5175
intro 5176
dne 5177
mp 5167 803 803
intro 5179
intro 5180
mp 5169 5178 5181
intro 5182
dne 5183
spec 5162 1 5184
mp 372 5185 803
mp 368 5186 803
intro 5187
intro 5188
gen 5189
mp 384 5160 5190
intro 5191
mp 387 5156 5192
intro 5193
intro 5194
gen 5195
gen 5196
gen 5197
mp 394 5143 5198
intro 5199
+ 17 51
+ 5201 1
+ 5 51
= 5202 5203
imp 5204 89
all 5205
imp 5206 89
= 4804 18
imp 5208 89
all 5209
imp 5210 89
= 138 17
imp 5212 89
all 5213
imp 5214 89
imp 5211 5215
all 5216
spec 176 5 803
spec 5217 1 5218
spec 174 51 5219
= 179 5203
imp 5221 89
all 5222
imp 5223 89
= 5202 178
imp 5225 89
all 5226
imp 5227 89
+ 122 51
+ 5229 1
= 5230 272
imp 5231 89
all 5232
imp 5233 89
= 5230 5
imp 5235 89
all 5236
imp 5237 89
imp 1749 5238
imp 5234 5239
+ 1 51
+ 137 51
+ 5242 1
= 5243 17
imp 5244 89
all 5245
imp 5246 89
= 5243 5
imp 5248 89
all 5249
imp 5250 89
imp 118 5251
imp 5247 5252
all 5253
spec 135 5203 803
spec 5254 6 5255
spec 5240 5241 5256
= 5203 6
= 5201 1
imp 5259 5238
spec 120 5203 803
spec 5260 6 5261
+ 51 5
= 1 178
= 178 1
spec 2301 51 2302
= 1 5201
s 3822
+ 17 0
s 5269
= 5270 203
refl 5268
law 5272
subst 5271 3822 5 3824 5273
addS 5 0
law 5275
subst 5259 5268 6 5274 5276
refl 5203
law 5278
subst 5267 5203 6 5277 5279
subst 5265 5203 5263 5266 5280
refl 6
law 5282
subst 5264 6 5263 5281 5283
subst 5259 5263 6 5284 5266
mp 5258 5262 5285
mp 5228 5257 5286
= 7 5203
imp 5288 89
all 5289
imp 5290 89
imp 196 1749
imp 2725 5292
= 568 17
imp 5294 89
all 5295
imp 5296 89
imp 118 2658
imp 5297 5298
all 5299
spec 135 6 803
spec 5300 203 5301
spec 5293 5241 5302
mp 183 5303 803
= 203 5241
= 6 1
imp 5306 196
spec 120 203 803
spec 5307 5241 5308
= 1 5203
spec 15 1 803
spec 14 51 5311
refl 5241
law 5313
subst 5310 5241 260 5312 5314
= 5203 1
+ 1 0
s 5317
= 5268 203
add0 1
law 5320
refl 5318
law 5322
subst 5319 5317 1 5321 5323
addS 1 0
law 5325
subst 5316 5318 203 5324 5326
subst 5310 5241 203 5327 5314
subst 5306 5241 260 5312 5328
subst 5306 260 5241 5315 5329
mp 5305 5309 5330
mp 5291 5304 5331
mp 5224 5287 5332
mp 5207 5220 5333
intro 5334
gen 5335
gen 5336
mp 364 5200 5337
intro 5338
imp 328 89
all 5340
imp 5341 89
imp 2221 89
all 5343
imp 5344 89
spec 5343 1 803
imp 541 2221
imp 608 2253
all 5348
imp 2349 2280
all 5350
all 5351
spec 332 122 803
spec 5352 17 5353
spec 5349 5 5354
spec 5347 1 5355
mp 299 5356 803
mp 328 5346 5357
intro 5358
mp 5345 803 5359
intro 5360
gen 5361
mp 301 803 5362
intro 5363
dne 5364
mp 5342 803 5365
intro 5366
gen 5367
mp 304 3331 5368
intro 5369
dne 5370
mp 359 803 5371
intro 5372
= 5 5
imp 201 5374
+ 59 17
= 5376 17
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 196 5381
imp 5382 89
imp 264 5383
imp 5384 89
imp 5375 5385
imp 5386 89
spec 357 5 803
intro 1302
mp 5375 803 5389
mp 5384 5390 3398
intro 5391
mp 5387 5388 5392
intro 5393
mp 359 803 5394
intro 5395
mp 202 5373 5396
intro 5397
dne 5398
gen 5399
gen 5400
mp 361 5339 5401
intro 5402
mp 311 803 3435
mp 294 803 3426
spec 319 5 803
mp 298 803 2364
intro 5407
dne 5408
mp 296 5406 5409
intro 5410
mp 321 5405 5411
intro 5412
intro 5413
mp 325 5404 5414
intro 5415
intro 5416
gen 5417
gen 5418
gen 5419
gen 5420
mp 333 5403 5421
intro 5422
spec 265 1 803
mp 264 5424 803
imp 2124 89
all 5426
imp 5427 89
imp 2137 89
all 5429
imp 5430 89
subst 335 5 203 803 1302
= 7 178
imp 5433 89
all 5434
imp 5435 89
+ 2741 5
= 5437 137
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 5436 5442
imp 5443 89
imp 5444 89
all 5445
spec 289 1 803
spec 288 17 5447
+ 2753 1
= 5449 433
imp 5450 89
imp 1729 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
= 7 569
imp 5460 89
all 5461
imp 5462 89
+ 574 1
= 5464 725
imp 5465 89
imp 5463 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
spec 5472 1 803
= 179 272
imp 5476 89
all 5477
imp 5478 89
imp 5479 5439
imp 5480 89
spec 5454 5 803
mp 5479 803 803
mp 5438 5483 803
intro 5484
mp 5481 5482 5485
intro 5486
mp 5456 5475 5487
intro 5488
mp 5474 803 5489
intro 5490
gen 5491
mp 5440 803 5492
intro 5493
dne 5494
intro 5495
mp 5441 803 803
intro 5497
intro 5498
mp 5443 803 5499
intro 5500
dne 5501
mp 5441 5496 5502
intro 5503
mp 5436 803 803
intro 5505
intro 5506
mp 5443 803 5507
intro 5508
dne 5509
mp 5436 5504 5510
intro 5511
mp 5444 5512 803
mp 5459 803 5513
intro 5514
gen 5515
mp 5446 5448 5516
intro 5517
dne 5518
subst 5431 203 5 5432 5519
mp 5428 803 5520
intro 5521
gen 5522
mp 206 5425 5523
intro 5524
dne 5525
intro 5526
gen 5527
gen 5528
mp 308 5423 5529
intro 5530
= 278 178
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 276 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 288 5541
all 5542
= 5437 0
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5436 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
ind 288
+ 58 0
= 5555 0
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 270 5560
imp 5561 89
spec 5551 0 803
spec 270 1 803
mp 270 803 5564
* 203 0
+ 5566 0
= 5567 0
spec 5557 0 803
* 6 0
+ 5570 0
= 5571 1
mul0 203
law 5573
add0 5566
law 5575
subst 5572 5566 0 5574 5576
mp 5568 5569 5577
intro 5578
mp 5559 5565 5579
intro 5580
mp 5562 5563 5581
intro 5582
mp 5553 5554 5583
+ 577 5
= 5585 272
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 1729 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
mp 282 803 803
intro 5596
intro 5597
mp 284 803 5598
intro 5599
dne 5600
* 569 1
+ 5602 5
= 5603 567
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5463 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
= 6 272
imp 5614 89
s 178
+ 5616 1
= 5617 567
imp 5618 89
all 5619
imp 5620 89
+ 577 178
= 5622 272
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
spec 5611 6 803
= 179 567
imp 5631 89
all 5632
imp 5633 89
imp 5265 89
s 272
+ 5636 1
= 5637 5
imp 5638 89
all 5639
imp 5640 89
imp 5635 5641
imp 1749 5642
spec 220 6 803
spec 5643 272 5644
mp 5634 5645 803
mp 5615 5646 803
mp 5621 803 5647
+ 277 6
= 5649 178
spec 5624 1 803
+ 574 178
= 5652 1
s 278
+ 574 17
s 5655
= 5656 203
refl 5654
law 5658
subst 5657 278 17 803 5659
addS 277 5
law 5661
subst 5653 5654 178 5660 5662
mp 5650 5651 5663
intro 5664
mp 5626 5648 5665
intro 5666
mp 5629 5630 5667
intro 5668
mp 5613 803 5669
intro 5670
+ 577 0
= 5672 272
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 2654 5677
imp 5678 89
spec 5611 0 803
spec 270 122 803
mp 2654 803 5681
* 272 203
+ 5683 0
= 5684 178
spec 5674 203 803
+ 3173 0
= 5687 1
+ 277 272
= 3016 1
+ 64 1
+ 64 178
= 5691 5692
= 1 567
subst 5264 6 272 803 5283
refl 272
law 5696
subst 5694 272 6 5695 5697
+ 58 6
refl 5699
law 5700
subst 5693 6 272 5698 5701
subst 5690 5649 178 5663 5702
mulS 272 1
law 5704
add0 5683
law 5706
subst 5688 5683 5689 5705 5707
subst 5688 5689 178 5703 5708
mp 5685 5686 5709
intro 5710
mp 5676 5682 5711
intro 5712
mp 5679 5680 5713
intro 5714
mp 5613 803 5715
intro 5716
mp 5615 5671 5717
intro 5718
dne 5719
mp 5613 803 5720
intro 5721
gen 5722
mp 281 5601 5723
intro 5724
dne 5725
intro 5726
mp 276 803 803
intro 5728
intro 5729
mp 284 803 5730
intro 5731
dne 5732
mp 276 5727 5733
mp 5595 803 5734
intro 5735
gen 5736
mp 287 803 5737
intro 5738
dne 5739
intro 5740
gen 5741
mp 5543 5584 5742
gen 5743
mp 290 5531 5744
intro 5745
gen 3422
mp 271 5746 5747
intro 5748
spec 208 1 803
mp 202 5750 3396
intro 5751
gen 5752
mp 266 5749 5753
intro 5754
mp 102 803 1309
spec 92 1 803
mp 92 803 5757
intro 803
intro 5759
gen 5760
mp 252 5758 5761
intro 5762
mp 255 5756 5763
intro 5764
gen 5765
mp 259 5755 5766
intro 5767
spec 224 1 803
spec 223 0 5769
mp 243 5770 803
mp 112 5771 3325
intro 5772
gen 5773
mp 245 5768 5774
intro 5775
imp 127 89
= 231 230
= 123 137
imp 5779 89
all 5780
imp 5781 89
= 230 1336
imp 5783 1805
imp 5782 5784
= 1336 231
imp 5786 609
imp 5215 5787
all 5788
spec 236 5 803
spec 5789 17 5790
spec 5785 1 5791
imp 1739 89
imp 5793 1712
spec 216 17 803
spec 5794 5 5795
mp 5777 5796 803
mp 687 5792 5797
* 122 6
= 1 5799
refl 230
law 5801
subst 5800 230 231 803 5802
mp 5778 5798 5803
subst 335 5 17 5804 1302
mp 37 803 5805
intro 5806
= 1336 230
= 122 17
imp 5808 5809
imp 142 5810
* 137 203
= 5812 231
imp 5813 2458
imp 4824 5814
all 5815
spec 236 17 803
spec 5816 5 5817
spec 5811 1 5818
mp 127 5819 803
mp 232 5820 803
mp 37 803 5821
intro 5822
mp 5777 5807 5823
intro 5824
dne 5825
intro 5826
gen 5827
gen 5828
gen 5829
mp 240 5776 5830
intro 5831
* 1 6
= 5833 0
= 137 138
+ 137 0
= 1 5836
refl 2168
law 5838
subst 5837 2168 122 2170 5839
subst 5835 0 1 3394 5840
subst 4918 123 17 803 5841
intro 5842
= 5691 0
+ 941 1
= 5845 0
imp 5846 201
spec 228 64 803
spec 5847 1 5848
+ 941 5
= 5850 1
* 5 178
= 1 5852
mulS 1 5
law 5854
refl 5833
law 5856
subst 5853 5833 5691 5855 5857
subst 5851 5833 0 803 5858
mp 5844 5849 5859
mp 201 5843 5860
intro 5861
+ 5799 5833
+ 5799 0
= 5863 5864
+ 1 5852
= 5866 5317
= 5852 0
imp 5867 5868
* 17 272
+ 1 5870
= 5871 13
= 5870 5
imp 5872 5873
all 5874
spec 46 5833 803
spec 5875 0 5876
spec 5869 5799 5877
* 137 178
+ 5879 5852
= 5880 1
* 123 6
* 4671 178
= 5883 1
* 17 6
* 122 178
= 5886 1
+ 5879 0
= 1 5888
add0 5799
law 5890
refl 5864
law 5892
subst 5889 5864 5799 5891 5893
= 1 5879
refl 5799
law 5896
subst 5895 5799 5885 803 5897
subst 5887 5799 5864 5894 5898
* 1 178
= 5883 5900
refl 5882
law 5902
subst 5901 123 17 803 5903
subst 5884 5885 5864 5899 5904
+ 1057 122
+ 64 5906
+ 1 5907
= 1 5883
* 4323 5263
+ 5 137
+ 51 17
* 5911 5912
= 5913 1
+ 1 64
+ 5915 5906
+ 5 941
+ 5917 1
+ 5 5845
= 5918 5919
spec 23 1 803
spec 22 64 5921
spec 5920 5906 5922
* 1 5263
* 122 5263
+ 5924 5925
* 5 5912
* 137 5912
+ 5927 5928
= 5929 1
+ 5915 5925
+ 5917 5928
= 5932 5918
= 5928 1
+ 122 1057
spec 3906 1057 3907
* 122 51
+ 5937 158
+ 840 156
= 5939 1
+ 122 158
+ 137 156
= 5942 138
refl 5941
law 5944
subst 5943 158 1057 1386 5945
+ 1 156
= 5939 5947
spec 53 122 803
refl 5938
law 5950
subst 5948 5937 122 5949 5951
subst 5940 5941 5935 5946 5952
* 137 260
+ 840 469
= 5954 5955
* 433 8
+ 434 436
= 5957 5958
all 5959
spec 74 122 803
spec 5960 51 5961
spec 5956 5 5962
subst 5934 5938 5935 5953 5963
subst 5934 5935 5906 5936 5964
refl 5931
law 5966
subst 5933 5925 5906 5965 5967
+ 1 5928
= 5929 5969
= 5927 1
+ 52 64
* 5 51
+ 5973 941
+ 1 941
= 5974 5975
spec 53 1 803
refl 5972
law 5978
subst 5976 52 1 5977 5979
* 5 260
+ 5973 59
= 5981 5982
spec 74 1 803
spec 73 51 5984
spec 5983 5 5985
subst 5971 5972 5915 5980 5986
refl 5926
law 5988
subst 5970 5924 5915 5987 5989
subst 5930 5931 5916 5968 5990
* 5911 1
+ 59 469
= 5992 5993
spec 80 1 803
spec 79 122 5995
spec 5994 5263 5996
subst 5914 5926 5916 5991 5997
subst 5914 5916 5908 5923 5998
* 4323 6
* 5911 178
= 6001 5992
refl 6000
law 6003
subst 6002 6 5263 5281 6004
spec 3906 1 3907
subst 5901 123 4323 6006 5903
subst 5884 6000 5910 6005 6007
subst 5884 5910 5908 5999 6008
subst 5909 5882 5908 6009 5903
+ 5906 5915
+ 744 137
+ 6012 5917
= 6013 1
+ 64 122
+ 1 6015
+ 1057 6016
+ 941 137
+ 5 6018
+ 744 6019
= 6020 1
+ 1057 6015
+ 1 6022
+ 744 6018
+ 5 6024
= 6025 8
+ 744 5845
+ 744 1
+ 941 6028
= 6027 6029
+ 1013 8
+ 1013 1
+ 5 6032
= 6031 6033
all 6034
spec 34 1057 803
spec 6035 64 6036
spec 6030 122 6037
refl 6023
law 6039
subst 6026 6022 5907 6038 6040
+ 744 8
+ 5 6028
= 6042 6043
spec 6035 1 6036
spec 6044 6015 6045
subst 6021 6023 5908 6041 6046
+ 122 5915
+ 1057 6048
+ 137 5917
+ 744 6050
= 6051 6028
= 6050 1
+ 122 64
+ 1 6054
+ 137 941
+ 5 6056
= 6057 8
spec 3906 64 3907
refl 6055
law 6060
subst 6058 6054 6015 6059 6061
+ 137 8
+ 5 138
= 6063 6064
+ 433 8
+ 5 2703
= 6066 6067
all 6068
spec 34 122 803
spec 6069 1 6070
spec 6065 64 6071
subst 6053 6055 6016 6062 6072
refl 6049
law 6074
subst 6052 6048 6016 6073 6075
+ 6012 1
+ 744 138
= 6077 6078
+ 1013 5
+ 6080 1
= 6081 6031
all 6082
spec 23 1057 803
spec 6083 122 6084
spec 6079 5915 6085
subst 6014 6049 6017 6076 6086
subst 6014 6017 5908 6047 6087
+ 5906 5833
+ 6012 5852
= 6090 6077
= 5852 1
= 5852 59
subst 6093 6 5263 5281 5857
subst 6092 5924 5915 5987 6094
refl 6089
law 6096
subst 6091 5833 5915 6095 6097
= 5880 5866
= 5879 1
= 5879 469
subst 6101 6 5263 5281 5897
subst 6100 5925 5906 5965 6102
refl 5863
law 6104
subst 6099 5799 5906 6103 6105
subst 5881 6089 6011 6098 6106
subst 5881 6011 5908 6088 6107
subst 5881 5908 5882 6010 6108
subst 5881 5882 5864 5905 6109
mp 5865 5878 6110
mp 5834 5862 6111
mp 5809 803 6112
intro 6113
gen 6114
mp 126 803 6115
intro 6116
dne 6117
intro 6118
intro 6119
gen 6120
gen 6121
gen 6122
mp 237 5832 6123
intro 6124
+ 5 203
= 6126 0
= 203 0
imp 6127 6128
imp 227 6129
all 6130
= 5317 0
imp 6132 3372
ind 227
mp 6133 6134 3388
= 9 0
nz 8
law 6137
s 18
= 6139 1
+ 17 6
= 1 6141
addS 5 1
law 6143
refl 6126
law 6145
subst 6142 6126 9 6144 6146
subst 6140 6126 0 803 6147
mp 6136 6138 6148
intro 6149
dne 6150
intro 6151
intro 6152
gen 6153
mp 6131 6135 6154
gen 6155
mp 229 6125 6156
intro 6157
= 179 17
imp 6159 89
all 6160
imp 6161 89
spec 191 5 803
spec 5300 1 5301
spec 1751 5 6164
imp 611 1749
imp 131 6166
spec 220 5 803
spec 6167 1 6168
mp 118 6169 803
mp 197 6170 803
mp 196 6165 6171
mp 214 6172 803
mp 6162 6163 6173
intro 6174
dne 6175
intro 6176
intro 6177
gen 6178
gen 6179
mp 225 6158 6180
intro 6181
mp 202 5750 803
= 568 122
imp 6184 89
all 6185
imp 6186 89
spec 6185 1 803
+ 567 5
= 6189 1
= 1 143
refl 145
law 6192
subst 6191 145 17 803 6193
subst 310 17 145 6194 3430
= 6189 138
+ 51 4323
+ 122 203
+ 137 6
= 1 6199
= 6199 1
+ 122 260
+ 137 5263
= 6203 1
+ 51 123
+ 51 4671
= 6206 260
refl 6205
law 6208
subst 6207 123 4323 6006 6209
+ 137 260
+ 51 138
= 6211 6212
spec 6069 51 6070
spec 6213 1 6214
subst 6204 6205 6197 6210 6215
= 6199 138
refl 6198
law 6218
subst 6217 203 260 5329 6219
subst 6201 6202 6197 6216 6220
subst 6200 6198 6197 6221 6219
+ 51 122
+ 6223 1
+ 51 137
+ 6225 5
= 6226 1
+ 6225 1
= 6228 6212
+ 5263 1
+ 51 8
= 6230 6231
all 6232
spec 23 51 803
spec 6233 122 6234
spec 6229 1 6235
subst 6227 6205 6197 6210 6236
= 6189 13
= 567 1
spec 3906 51 3907
= 1 5242
= 5242 1
s 2168
s 5836
= 6244 203
refl 6243
law 6246
subst 6245 2168 122 2170 6247
addS 122 0
law 6249
subst 6242 6243 272 6248 6250
refl 5229
law 6252
subst 6241 5229 272 6251 6253
subst 6239 5229 6223 6240 6254
refl 589
law 6256
subst 6238 272 6223 6255 6257
subst 6190 6224 6197 6237 6258
subst 6190 6197 6198 6222 6259
subst 6196 203 5 5432 6260
subst 6190 145 17 6195 6261
mp 1742 6188 6262
intro 6263
mp 6187 803 6264
intro 6265
gen 6266
mp 206 6183 6267
intro 6268
dne 6269
mp 1745 803 6270
intro 6271
= 122 123
= 1 2168
add0 17
law 6275
refl 5269
law 6277
subst 6274 5269 17 6276 6278
subst 6273 0 1 3394 6279
subst 2432 25 5 803 6280
mp 37 803 6281
intro 6282
dne 6283
mp 1745 803 6284
intro 6285
mp 202 6272 6286
intro 6287
dne 6288
mp 1745 803 6289
intro 6290
gen 6291
mp 117 803 6292
intro 6293
dne 6294
intro 6295
intro 6296
gen 6297
gen 6298
mp 221 6182 6299
intro 6300
imp 196 89
= 8 178
imp 6303 89
all 6304
imp 6305 89
imp 6302 6306
all 6307
imp 216 6308
all 6309
imp 112 89
imp 6311 243
all 6312
ind 216
mp 112 803 3325
intro 6315
dne 6316
intro 6317
gen 6318
mp 6313 6314 6319
= 8 567
imp 6321 89
all 6322
imp 6323 89
spec 185 1 803
spec 184 17 6325
spec 5794 1 803
imp 1739 2686
spec 185 17 803
spec 6328 1 6329
mp 131 6330 803
subst 2658 203 5 5432 6331
mp 1745 803 6332
intro 6333
mp 3286 6327 6334
mp 3290 6326 6335
subst 6324 203 5 5432 6336
mp 1640 803 6337
intro 6338
gen 6339
mp 206 6183 6340
intro 6341
dne 6342
mp 6306 803 6343
intro 6344
= 8 272
imp 6346 89
all 6347
imp 6348 89
spec 112 6 803
subst 6349 0 1 3394 6350
mp 6306 803 6351
intro 6352
mp 202 6345 6353
intro 6354
dne 6355
intro 6356
gen 6357
intro 6358
gen 6359
mp 6310 6320 6360
mp 217 6301 6361
intro 6362
imp 6128 89
= 6 203
imp 6365 89
all 6366
imp 6367 89
imp 6364 6368
imp 208 6369
all 6370
imp 3372 89
= 0 203
imp 6373 89
all 6374
imp 6375 89
imp 6372 6376
ind 208
mp 3372 803 1777
intro 6379
dne 6380
intro 6381
mp 6377 6378 6382
= 203 203
spec 6366 1 803
refl 203
law 6386
mp 6384 6385 6387
intro 6388
intro 6389
intro 6390
gen 6391
mp 6371 6383 6392
mp 209 6363 6393
intro 6394
mp 196 6165 803
spec 120 1 803
spec 119 5 6397
subst 335 5 1 803 1302
mp 1687 6398 6399
mp 214 6396 6400
mp 6162 6163 6401
intro 6402
intro 6403
gen 6404
gen 6405
mp 200 6395 6406
intro 6407
nz 1
law 6409
= 6126 3822
+ 1 6
= 6412 5317
= 6 0
imp 6413 6414
+ 1 178
= 6416 13
= 178 5
imp 6417 6418
all 6419
spec 46 203 803
spec 6420 0 6421
spec 6415 5 6422
= 6141 1
+ 178 5
= 6425 1
= 1 5269
refl 3822
law 6428
subst 6427 3822 5 3824 6429
subst 6426 5 3822 6430 803
+ 51 13
= 1 6425
+ 5912 5
= 6434 1
+ 51 18
= 6436 260
refl 6231
law 6438
subst 6437 8 13 4769 6439
+ 5912 1
+ 51 25
= 6441 6442
spec 6233 5 6234
spec 6443 1 6444
subst 6435 6231 6432 6440 6445
= 6425 13
refl 7
law 6448
subst 6447 6 5263 5281 6449
subst 6426 6230 6432 6446 6450
subst 6433 7 6432 6451 6449
+ 5 260
+ 17 5263
= 6454 1
+ 17 260
= 6456 6442
+ 122 8
+ 5 123
= 6458 6459
all 6460
spec 34 5 803
spec 6461 51 6462
spec 6457 1 6463
subst 6455 6231 6432 6440 6464
= 6141 25
subst 6466 203 260 5329 6146
subst 6424 6453 6432 6465 6467
subst 6424 6432 7 6452 6468
subst 6424 7 3822 6431 6469
mp 6411 6423 6470
mp 6128 6410 6471
mp 89 803 6472
intro 6473
gen 6474
mp 189 803 6475
intro 6476
dne 6477
intro 6478
gen 6479
mp 192 6408 6480
intro 6481
spec 2723 1 803
+ 272 5
= 6484 203
= 1 145
refl 25
law 6487
subst 6486 25 5 803 6488
subst 335 5 25 6489 1302
= 6484 1
+ 51 42
s 25
s 145
= 1 6494
= 6494 1
+ 42 51
+ 4288 51
= 6498 1
+ 1 5912
= 6453 6231
spec 34 1 803
spec 33 51 6502
spec 6501 17 6503
+ 1 5201
+ 5 5229
= 6506 8
spec 4324 51 4325
refl 6505
law 6509
subst 6507 5201 5912 6508 6510
+ 4288 1
= 6512 6459
spec 22 17 5921
spec 6513 51 6514
subst 6499 6505 6500 6511 6515
subst 6499 6500 6492 6504 6516
s 42
= 1 6498
+ 42 0
s 6520
+ 4288 0
s 6522
= 6523 203
add0 42
law 6525
refl 6521
law 6527
subst 6524 6520 42 6526 6528
addS 42 0
law 6530
subst 6499 6521 6518 6529 6531
refl 6497
law 6533
subst 6519 6497 6518 6532 6534
= 6494 203
refl 6493
law 6537
subst 6536 25 42 4326 6538
subst 6496 6518 6497 6535 6539
subst 6496 6497 6492 6517 6540
subst 6495 6493 6492 6541 6538
+ 6223 5
= 6543 1
+ 51 145
= 6545 260
refl 6442
law 6547
subst 6546 25 42 4326 6548
= 6224 6205
spec 6233 17 6234
spec 6550 1 6551
subst 6544 6442 6492 6549 6552
= 6484 13
= 272 1
= 1 5229
= 5229 1
= 6243 203
refl 5270
law 6559
subst 6558 5269 17 6276 6560
addS 17 0
law 6562
subst 6557 5270 178 6561 6563
refl 5201
law 6565
subst 6556 5201 178 6564 6566
subst 6555 5201 5912 6508 6567
refl 179
law 6569
subst 6554 178 5912 6568 6570
subst 6491 6441 6492 6553 6571
subst 6491 6492 6493 6542 6572
subst 6485 25 5 6490 6573
mp 180 6483 6574
intro 6575
mp 2725 803 6576
intro 6577
gen 6578
mp 117 803 6579
intro 6580
dne 6581
intro 6582
gen 6583
gen 6584
mp 186 6482 6585
intro 6586
spec 140 1 803
+ 123 5
= 6589 18
= 4804 123
= 4671 122
imp 6591 6592
+ 433 17
+ 6594 1
= 6595 8
= 6594 5
imp 6596 6597
all 6598
spec 40 123 803
spec 6599 17 6600
spec 6593 5 6601
+ 4671 17
= 6603 1
+ 1 4288
+ 143 5
= 1 6606
= 6606 1
+ 4590 5
= 6609 1
+ 5 4323
spec 6461 1 6462
spec 32 122 6612
+ 17 4671
= 6614 25
refl 6459
law 6616
subst 6615 123 4323 6006 6617
+ 4590 1
+ 17 138
= 6619 6620
= 169 6458
all 6622
spec 23 5 803
spec 6623 122 6624
spec 6621 1 6625
subst 6610 6459 6611 6618 6626
subst 6610 6611 6605 6613 6627
= 6606 13
refl 169
law 6630
subst 6629 145 4288 4615 6631
subst 6608 6512 6605 6628 6632
subst 6607 169 6605 6633 6631
+ 4323 5
+ 5911 17
= 6636 1
+ 1 145
+ 5 143
= 6639 8
refl 6638
law 6641
subst 6640 145 4288 4615 6642
+ 5911 1
= 6644 6064
spec 22 122 5921
spec 6645 5 6646
subst 6637 6638 6605 6643 6647
= 6603 42
refl 6589
law 6650
subst 6649 123 4323 6006 6651
subst 6604 6635 6605 6648 6652
subst 6604 6605 169 6634 6653
subst 6604 169 18 803 6654
mp 6590 6602 6655
mp 124 6588 6656
intro 6657
mp 142 803 6658
intro 6659
gen 6660
mp 172 803 6661
intro 6662
dne 6663
intro 6664
gen 6665
gen 6666
gen 6667
mp 177 6587 6668
intro 6669
+ 1340 1
= 6671 156
imp 6672 89
all 6673
imp 6674 89
* 725 137
+ 6676 1
= 6677 1340
imp 6678 89
all 6679
imp 6680 89
+ 1057 469
+ 1340 6682
= 6683 156
spec 6679 6682 803
+ 744 64
+ 6676 6686
= 6687 899
+ 725 17
= 1 6689
refl 4815
law 6691
subst 6690 4815 137 803 6692
subst 2241 137 4815 6693 2854
* 6689 5
+ 744 6695
+ 6676 6696
* 6689 1
= 6697 6698
= 1 4671
refl 123
law 6701
subst 6700 123 17 803 6702
subst 310 17 123 6703 3430
= 6697 1
+ 1057 1013
+ 1357 6706
+ 64 6707
* 4815 123
* 6689 4671
= 1 6710
= 6710 1
+ 5 433
* 6713 4323
+ 17 725
* 6715 5911
= 6716 1
+ 64 1057
+ 1357 1013
+ 6718 6719
+ 941 744
+ 4038 1024
+ 6721 6722
= 6723 1
+ 1057 6719
+ 64 6725
+ 744 6722
+ 941 6727
= 6728 5845
+ 4038 1
+ 744 6730
+ 4038 6028
= 6731 6732
spec 6035 1357 6036
spec 6733 1013 6734
refl 6726
law 6736
subst 6729 6725 6707 6735 6737
+ 6721 1
= 6739 6029
+ 749 5
+ 6741 1
+ 749 8
= 6742 6743
all 6744
spec 23 64 803
spec 6745 1057 6746
spec 6740 6719 6747
subst 6724 6726 6708 6738 6748
* 5 4323
* 433 4323
+ 6750 6751
* 17 5911
* 725 5911
+ 6753 6754
= 6755 1
+ 6718 6751
+ 6721 6754
= 6758 6739
= 6754 1
+ 436 1340
+ 1189 6676
= 6762 1
+ 1357 1340
+ 4038 6676
= 6765 6730
= 1844 3924
spec 66 433 803
spec 6767 122 6768
refl 6764
law 6770
subst 6766 1340 1013 6769 6771
+ 1 6676
= 6762 6773
spec 6767 1 6768
refl 6761
law 6776
subst 6774 436 1357 6775 6777
subst 6763 6764 6719 6772 6778
* 725 8
+ 1189 1844
= 6780 6781
spec 5096 1 5097
spec 6782 122 6783
subst 6760 6761 6719 6779 6784
refl 6757
law 6786
subst 6759 6751 6719 6785 6787
+ 1 6754
= 6755 6789
= 6753 1
+ 59 1057
+ 69 744
+ 1 744
= 6793 6794
= 70 895
spec 66 5 803
spec 6796 1 6797
refl 6792
law 6799
subst 6795 59 64 6798 6800
* 122 8
+ 158 316
= 6802 6803
all 6804
spec 74 5 803
spec 6805 1 6806
spec 72 122 6807
subst 6791 6792 6718 6801 6808
refl 6752
law 6810
subst 6790 6750 6718 6809 6811
subst 6756 6757 6720 6788 6812
* 6715 1
+ 70 1844
= 6814 6815
* 145 1
+ 316 59
= 6817 6818
all 6819
spec 80 5 803
spec 6820 433 6821
spec 6816 4323 6822
subst 6717 6752 6720 6813 6823
subst 6717 6720 6708 6749 6824
* 6713 123
* 6715 4671
= 6827 6814
refl 6826
law 6829
subst 6828 123 4323 6006 6830
* 1 4671
= 6710 6832
spec 4395 5 4396
refl 6709
law 6835
subst 6833 4815 6713 6834 6836
subst 6712 6826 6714 6831 6837
subst 6712 6714 6708 6825 6838
subst 6711 6709 6708 6839 6836
+ 1357 1057
+ 64 6841
+ 1013 6842
+ 4038 744
+ 941 6844
+ 1024 6845
= 6846 1
+ 1013 6841
+ 64 6848
+ 1024 6844
+ 941 6850
= 6851 5845
= 6850 1
+ 1013 1057
+ 1357 6854
+ 1024 744
+ 4038 6856
= 6857 6730
+ 1024 1
+ 1 1024
= 6859 6860
spec 15 1013 803
spec 6861 1057 6862
refl 6855
law 6864
subst 6858 6854 6706 6863 6865
+ 1024 6730
+ 4038 6859
= 6867 6868
+ 1138 8
+ 1138 1
+ 5 6871
= 6870 6872
all 6873
spec 34 1013 803
spec 6874 1357 6875
spec 6869 1057 6876
subst 6853 6855 6707 6866 6877
refl 6849
law 6879
subst 6852 6848 6707 6878 6880
+ 1024 5845
+ 941 6859
= 6882 6883
spec 6874 64 6875
spec 6884 6841 6885
subst 6847 6849 6708 6881 6886
* 4815 1
+ 1057 6888
+ 1013 6889
+ 1024 6696
= 6891 6859
= 6696 1
+ 64 1357
+ 1057 6894
+ 941 4038
+ 744 6896
= 6897 1
+ 1057 1357
+ 64 6899
+ 744 4038
+ 941 6901
= 6902 5845
= 6028 6794
spec 15 1057 803
spec 6904 1357 6905
refl 6900
law 6907
subst 6903 6899 6841 6906 6908
spec 6030 1357 6037
subst 6898 6900 6842 6909 6910
= 6696 6028
= 6695 1
* 6713 1
* 6715 5
= 6915 1
+ 59 436
+ 69 1189
= 6918 1
+ 64 436
+ 941 1189
= 6921 5845
refl 6920
law 6923
subst 6922 436 1357 6775 6924
= 6918 5065
refl 6917
law 6927
subst 6926 59 64 6798 6928
subst 6919 6920 6894 6925 6929
spec 6816 1 6822
subst 6916 6917 6894 6930 6931
= 6695 64
refl 6888
law 6934
subst 6933 4815 6713 6834 6935
subst 6913 6914 6894 6932 6936
refl 6889
law 6938
subst 6912 6888 6894 6937 6939
subst 6893 6895 6842 6911 6940
refl 6890
law 6942
subst 6892 6889 6842 6941 6943
+ 1 6696
= 6697 6945
+ 1340 6889
refl 6947
law 6948
subst 6946 1340 1013 6769 6949
subst 6705 6890 6843 6944 6950
subst 6705 6843 6708 6887 6951
subst 6705 6708 6709 6840 6952
subst 6699 123 17 6704 6953
subst 6688 4815 137 6694 6954
mp 6684 6685 6955
intro 6956
mp 6681 803 6957
intro 6958
gen 6959
mp 126 803 6960
intro 6961
dne 6962
mp 6675 803 6963
intro 6964
gen 6965
mp 141 803 6966
intro 6967
dne 6968
intro 6969
intro 6970
gen 6971
gen 6972
gen 6973
gen 6974
mp 168 6670 6975
intro 6976
+ 433 122
+ 6978 1
= 6979 143
imp 6980 89
all 6981
imp 6982 89
+ 725 137
+ 6984 1
= 6985 6978
imp 6986 89
all 6987
imp 6988 89
+ 6978 8
= 6990 143
spec 6987 8 803
+ 6984 18
= 6993 4323
+ 6689 1
= 6993 6995
= 6993 1
+ 122 433
+ 5 6998
+ 1 6999
+ 4815 123
+ 6689 4671
= 1 7002
= 7002 1
+ 6713 4323
+ 6715 5911
= 7006 1
+ 1 6998
+ 5 7008
spec 32 6998 6612
+ 433 4323
+ 5 7011
+ 725 5911
+ 17 7013
= 7014 25
= 7013 1
+ 1 6978
+ 5 6984
= 7018 8
spec 4395 122 4396
refl 7017
law 7021
subst 7019 6978 6998 7020 7022
+ 1018 8
+ 5 4524
= 7024 7025
all 7026
spec 34 433 803
spec 7027 1 7028
spec 4279 122 7029
subst 7016 7017 7008 7023 7030
refl 7012
law 7032
subst 7015 7011 7008 7031 7033
+ 6715 1
+ 17 2708
= 7035 7036
spec 6623 433 6624
spec 7037 4323 7038
subst 7007 7012 7009 7034 7039
subst 7007 7009 7000 7010 7040
+ 6713 123
+ 6715 4671
= 7043 7035
refl 7042
law 7045
subst 7044 123 4323 6006 7046
+ 1 4671
= 7002 7048
refl 7001
law 7050
subst 7049 4815 6713 6834 7051
subst 7004 7042 7005 7047 7052
subst 7004 7005 7000 7041 7053
subst 7003 7001 7000 7054 7051
+ 6998 13
+ 137 725
+ 7057 4747
= 7058 1
+ 1 6713
+ 122 7060
+ 5 6715
+ 137 7062
= 7063 1
+ 122 6713
+ 1 7065
+ 137 6715
+ 5 7067
= 7068 8
+ 137 25
= 7070 6620
spec 6069 5 6070
spec 7071 433 7072
refl 7066
law 7074
subst 7069 7065 6999 7073 7075
spec 6065 6713 6071
subst 7064 7066 7000 7076 7077
+ 433 13
+ 122 7079
+ 725 4747
+ 137 7081
= 7082 138
= 7081 1
+ 1 4815
+ 5 6689
= 7086 8
refl 7085
law 7088
subst 7087 4815 6713 6834 7089
spec 4279 5 7029
subst 7084 7085 7060 7090 7091
refl 7080
law 7093
subst 7083 7079 7060 7092 7094
+ 7057 1
+ 137 2708
= 7096 7097
= 4816 6066
all 7099
spec 23 122 803
spec 7100 433 7101
spec 7098 13 7102
subst 7059 7080 7061 7095 7103
subst 7059 7061 7000 7078 7104
+ 6998 8
+ 7057 18
= 7107 7096
refl 7106
law 7109
subst 7108 8 13 4769 7110
+ 1 18
= 6993 7112
refl 6990
law 7114
subst 7113 6978 6998 7020 7115
subst 6997 7106 7056 7111 7116
subst 6997 7056 7000 7105 7117
subst 6997 7000 7001 7055 7118
subst 6996 123 17 6704 7119
subst 6994 4815 137 6694 7120
mp 6991 6992 7121
intro 7122
mp 6989 803 7123
intro 7124
gen 7125
mp 126 803 7126
intro 7127
dne 7128
mp 6983 803 7129
intro 7130
gen 7131
mp 141 803 7132
intro 7133
dne 7134
intro 7135
intro 7136
gen 7137
gen 7138
gen 7139
gen 7140
mp 155 6977 7141
intro 7142
= 6063 17
spec 2705 8 803
+ 433 18
= 7146 1
= 7146 13
= 1 6594
refl 4671
law 7150
subst 7149 4671 122 803 7151
refl 122
law 7153
subst 2078 122 4671 7152 7154
+ 1 5911
+ 6594 5
= 1 7157
= 7157 1
+ 17 433
+ 7160 5
= 7161 1
+ 5 2840
spec 32 137 6612
+ 17 4815
= 7165 25
spec 4030 1 4031
refl 6064
law 7168
subst 7166 138 2840 7167 7169
+ 7160 1
+ 17 2703
= 7171 7172
spec 6623 137 6624
spec 7173 1 7174
subst 7162 6064 7163 7170 7175
subst 7162 7163 7156 7164 7176
= 7157 13
spec 4030 5 4031
refl 4804
law 7180
subst 7178 4671 5911 7179 7181
subst 7159 6644 7156 7177 7182
subst 7158 4804 7156 7183 7181
+ 137 13
+ 433 4747
= 7186 1
+ 5 6594
= 7188 8
refl 7048
law 7190
subst 7189 4671 5911 7179 7191
spec 4280 1 4281
spec 6068 5 7193
subst 7187 7048 7156 7192 7194
= 7146 2703
refl 6063
law 7197
subst 7196 8 13 4769 7198
subst 7147 7185 7156 7195 7199
subst 7147 7156 4804 7184 7200
subst 7148 4671 122 7155 7201
subst 7147 123 17 6704 7202
mp 7144 7145 7203
intro 7204
mp 2707 803 7205
intro 7206
gen 7207
mp 126 803 7208
intro 7209
dne 7210
mp 5215 803 7211
intro 7212
gen 7213
mp 126 803 7214
intro 7215
dne 7216
intro 7217
intro 7218
gen 7219
gen 7220
gen 7221
mp 136 7143 7222
intro 7223
= 3822 1
spec 116 0 803
= 5269 1
subst 7227 5 1 803 3824
mp 7225 7226 7228
intro 7229
intro 7230
gen 7231
gen 7232
mp 121 7224 7233
intro 7234
spec 110 1 803
mp 3 7236 2379
intro 7237
gen 7238
mp 113 7235 7239
intro 7240
= 5317 1
spec 105 0 803
mp 7242 7243 5321
intro 7244
gen 7245
mp 108 7241 7246
intro 7247
* 1 0
= 7249 0
spec 100 0 803
mul0 1
law 7252
mp 7250 7251 7253
intro 7254
gen 7255
mp 103 7248 7256
intro 7257
spec 95 1 803
spec 56 1 803
mp 56 7259 7260
intro 7261
gen 7262
mp 98 7258 7263
intro 7264
spec 90 51 803
mp 53 7266 5977
intro 7267
gen 7268
mp 93 7265 7269
intro 7270
* 69 203
* 17 231
= 7272 7273
imp 84 7274
all 7275
* 59 0
* 5 7249
= 7277 7278
ind 84
* 69 0
= 7281 1
= 2157 70
= 1 3374
refl 7249
law 7285
subst 7284 7249 0 7253 7286
refl 3374
law 7288
subst 7283 0 7249 7287 7289
= 1 2157
mul0 5
law 7292
subst 7291 3374 0 7293 7289
subst 1768 3374 7278 7290 7294
mul0 59
law 7296
subst 7282 0 7278 7295 7297
mp 7279 7280 7298
* 536 6
= 7300 1
+ 82 69
* 536 5
+ 7303 536
= 7304 1
+ 83 69
* 122 69
+ 7307 536
= 7308 1
+ 59 5
* 17 7310
+ 69 17
* 122 7312
= 7313 316
= 1 5885
mulS 5 1
law 7316
refl 231
law 7318
subst 7315 231 7310 7317 7319
refl 7311
law 7321
subst 7314 7310 231 7320 7322
= 1 7313
* 122 295
+ 7307 316
= 7325 7326
* 137 8
+ 467 469
= 7328 7329
all 7330
spec 74 17 803
spec 7331 59 7332
spec 7327 5 7333
subst 7324 7311 7306 7334 7322
subst 7309 7311 7273 7323 7335
+ 1 536
= 7304 7337
refl 7302
law 7339
subst 7338 82 83 803 7340
subst 7305 7306 7273 7336 7341
mulS 69 1
law 7343
subst 7301 7302 7273 7342 7344
intro 7345
gen 7346
mp 7276 7299 7347
gen 7348
gen 7349
mp 87 7271 7350
intro 7351
* 4779 5
= 7353 1
* 1 18
* 5 4779
= 7356 1
+ 895 64
+ 1057 941
= 7359 1
+ 70 64
+ 158 941
= 7362 2117
spec 66 1 803
spec 65 5 7364
refl 7361
law 7366
subst 7363 64 59 7365 7367
= 7359 5975
spec 65 17 7364
refl 7358
law 7371
subst 7369 895 70 7370 7372
subst 7360 7361 77 7368 7373
* 5 123
+ 1057 59
= 7375 7376
spec 73 17 5984
spec 7377 5 7378
subst 7357 7358 77 7374 7379
* 4779 1
* 1 4779
= 7381 7382
spec 66 18 803
spec 7383 1 7384
subst 7354 7355 77 7380 7385
gen 7386
gen 7387
gen 7388
mp 81 7352 7389
intro 7390
* 17 6126
+ 69 230
= 7392 7393
imp 72 7394
all 7395
* 5 5317
+ 59 3374
= 7397 7398
ind 72
* 17 3822
= 7401 1
= 69 1
+ 59 0
+ 69 0
= 7405 295
refl 7404
law 7407
subst 7406 0 3374 7294 7408
= 1 7405
add0 59
law 7411
subst 7410 7404 59 7412 7408
subst 7403 7404 7398 7409 7413
= 7401 70
refl 7397
law 7416
subst 7415 5317 1 5321 7417
subst 7402 59 7398 7414 7418
mp 7399 7400 7419
* 122 6141
= 7421 1
* 17 9
* 122 6139
= 7424 1
+ 68 17
* 122 18
+ 7427 122
= 7428 1
+ 71 17
+ 536 158
+ 7431 122
= 7432 1
+ 70 17
+ 69 7434
+ 158 122
+ 536 7436
= 7437 537
mulS 17 1
law 7439
subst 5800 230 7434 7440 5802
refl 7435
law 7442
subst 7438 7434 230 7441 7443
+ 7431 1
+ 536 2117
= 7445 7446
+ 2439 1
+ 594 8
= 7448 7449
all 7450
spec 23 69 803
spec 7451 70 7452
spec 7447 17 7453
subst 7433 7435 7393 7444 7454
= 7428 4323
refl 7426
law 7457
subst 7456 68 71 803 7458
subst 7429 7430 7393 7455 7459
mulS 17 8
law 7461
subst 7425 7426 7393 7460 7462
= 7421 316
refl 7392
law 7465
subst 7464 6126 9 6144 7466
subst 7422 7423 7393 7463 7467
intro 7468
gen 7469
mp 7396 7420 7470
gen 7471
gen 7472
mp 75 7391 7473
intro 7474
* 203 5
= 231 7476
imp 65 7477
all 7478
= 7249 48
ind 65
= 3374 1
= 1 2382
spec 49 1 803
refl 48
law 7485
subst 7483 48 0 7484 7486
subst 7482 0 48 7487 7253
mp 7480 7481 7488
= 5885 1
= 7312 1
+ 64 5
* 6 17
= 1 7493
spec 62 1 803
spec 61 5 7495
refl 7476
law 7497
subst 7494 7476 7492 7496 7498
= 7312 42
refl 7310
law 7501
subst 7500 59 64 803 7502
subst 7491 7492 7476 7499 7503
subst 7490 7310 7476 7504 7317
intro 7505
gen 7506
mp 7479 7489 7507
gen 7508
mp 67 7475 7509
intro 7510
* 6 203
+ 231 203
= 7512 7513
imp 61 7514
all 7515
+ 7249 0
= 5566 7517
ind 61
= 5570 1
+ 3374 0
= 1 7521
add0 7249
law 7523
refl 7517
law 7525
subst 7522 7517 7249 7524 7526
subst 1768 7249 7517 7527 7287
subst 7520 0 7517 7528 5574
mp 7518 7519 7529
* 178 6
= 7531 1
+ 2738 178
= 7533 1
+ 60 6
+ 69 5
+ 7536 178
= 7537 1
+ 60 5
s 7539
+ 7536 17
s 7541
= 7542 1
+ 7310 1
s 7544
+ 7312 5
s 7546
= 7547 1
+ 7310 203
+ 7312 6
= 7550 6412
refl 7549
law 7552
subst 7551 7310 231 7320 7553
= 1 7550
addS 7310 1
law 7556
subst 7555 7549 7545 7557 7553
subst 7548 7549 7513 7554 7558
= 7542 203
+ 7536 1
+ 295 5
= 7561 7562
+ 2370 1
+ 537 5
= 7564 7565
all 7566
spec 29 59 803
spec 7567 1 7568
spec 7563 5 7569
refl 7540
law 7571
subst 7560 7539 7544 7570 7572
subst 7543 7545 7513 7559 7573
addS 60 5
law 7575
subst 7538 7540 7513 7574 7576
= 7533 6416
subst 7578 58 60 803 5701
subst 7534 7535 7513 7577 7579
mulS 6 1
law 7581
subst 7532 5699 7513 7580 7582
intro 7583
gen 7584
mp 7516 7530 7585
gen 7586
mp 63 7511 7587
intro 7588
* 51 203
= 7590 203
imp 56 7591
all 7592
* 51 0
= 7594 0
ind 56
mul0 51
law 7597
mp 7595 7596 7598
* 51 6
= 7600 1
+ 55 51
* 51 5
+ 7603 51
= 7604 1
+ 55 0
s 7606
+ 7603 0
s 7608
= 7609 1
s 55
s 7603
= 7612 203
refl 7611
law 7614
subst 7613 55 1 803 7615
= 7609 203
add0 55
law 7618
refl 7607
law 7620
subst 7617 7606 55 7619 7621
subst 7610 7611 203 7616 7622
addS 55 0
law 7624
subst 7605 7607 203 7623 7625
mulS 51 1
law 7627
subst 7601 7602 203 7626 7628
intro 7629
gen 7630
mp 7593 7599 7631
mp 57 7589 7632
intro 7633
= 5973 1
+ 7249 1
+ 3374 5
= 7637 1
= 7637 13
refl 7636
law 7640
subst 7639 7249 0 7253 7641
subst 7638 2 1 2379 7642
mulS 1 0
law 7644
subst 7635 7636 1 7643 7645
gen 7646
mp 54 7634 7647
intro 7648
* 0 203
= 7650 0
imp 49 7651
all 7652
* 0 0
= 7654 0
ind 49
mul0 0
law 7657
mp 7655 7656 7658
* 0 6
= 7660 1
+ 48 0
+ 2382 0
= 7663 1
add0 48
law 7665
subst 7664 48 0 803 7666
mulS 0 1
law 7668
subst 7661 7662 0 7667 7669
intro 7670
gen 7671
mp 7653 7659 7672
mp 50 7649 7673
intro 7674
= 123 25
imp 7676 5809
= 138 8
imp 7678 2458
all 7679
spec 40 17 803
spec 7680 5 7681
spec 7677 1 7682
= 145 1
= 4288 1
spec 14 5 5311
subst 7685 13 8 7686 803
subst 7684 42 8 7687 4326
mp 36 7683 7688
intro 7689
gen 7690
gen 7691
gen 7692
mp 47 7675 7693
intro 7694
+ 17 203
= 7696 6126
imp 7697 37
imp 38 7698
all 7699
= 3822 5317
imp 7701 114
ind 38
subst 7227 5317 1 5321 803
subst 610 3822 1 7704 6430
intro 7705
mp 7702 7703 7706
= 6493 9
inj 25 8
law 7709
+ 122 6
= 7711 1
subst 7712 6126 9 6144 803
= 1 7711
addS 17 1
law 7715
refl 7696
law 7717
subst 7714 7696 6493 7716 7718
subst 6496 7696 9 7713 7719
mp 7708 7710 7720
mp 36 803 7721
intro 7722
intro 7723
gen 7724
mp 7700 7707 7725
gen 7726
gen 7727
mp 41 7695 7728
intro 7729
+ 122 18
= 7731 1
+ 4779 5
= 7733 1
+ 4747 1
+ 4870 1
+ 17 123
= 7736 7737
spec 6623 17 6624
spec 7738 1 7739
= 7733 13
spec 4324 5 4325
refl 19
law 7743
subst 7741 18 4747 7742 7744
subst 7734 7735 31 7740 7745
= 1 7733
+ 4779 1
+ 122 25
= 7748 7749
= 4804 6063
all 7751
spec 23 17 803
spec 7752 5 7753
spec 7750 1 7754
subst 7747 19 20 7755 7744
subst 7732 19 31 7746 7756
gen 7757
gen 7758
gen 7759
mp 35 7730 7760
intro 7761
+ 17 13
+ 145 17
= 1 7764
spec 7752 1 7753
spec 6622 5 7766
refl 26
law 7768
subst 7765 26 7763 7767 7769
= 7731 123
refl 20
law 7772
subst 7771 8 13 4769 7773
subst 7732 7763 26 7770 7774
subst 7734 20 26 7775 7755
gen 7776
gen 7777
gen 7778
mp 30 7762 7779
intro 7780
+ 18 203
+ 17 6126
= 7782 7783
imp 21 7784
all 7785
+ 8 0
+ 5 5317
= 7787 7788
ind 21
+ 18 0
= 7791 1
= 18 25
= 1 3822
refl 5317
law 7795
subst 7794 5317 1 5321 7796
refl 8
law 7798
subst 7793 1 5317 7797 7799
add0 8
law 7801
subst 7792 8 7788 7800 7802
mp 7789 7790 7803
+ 4779 6
= 7805 1
s 19
s 7733
= 7808 1
s 20
s 7731
= 7811 1
+ 17 9
+ 122 6139
= 7814 123
refl 7813
law 7816
subst 7815 9 6126 6147 7817
= 1 7814
addS 17 8
law 7820
subst 7819 7813 7810 7821 7817
subst 7812 7813 7783 7818 7822
= 7808 203
refl 7807
law 7825
subst 7824 19 20 803 7826
subst 7809 7810 7783 7823 7827
addS 18 1
law 7829
subst 7806 7807 7783 7828 7830
intro 7831
gen 7832
mp 7786 7804 7833
gen 7834
gen 7835
mp 24 7781 7836
intro 7837
+ 203 5
= 6126 7839
imp 14 7840
all 7841
= 5317 2
ind 14
= 1 4805
refl 2
law 7846
subst 7845 2 1 2379 7847
subst 7225 1 2 7848 5321
mp 7843 7844 7849
s 13
+ 6 17
= 1 7852
spec 11 1 803
spec 10 5 7854
refl 7839
law 7856
subst 7853 7839 7851 7855 7857
= 6139 203
refl 9
law 7860
subst 7859 8 13 803 7861
subst 6140 7851 7839 7858 7862
subst 6424 9 7839 7863 6144
intro 7864
gen 7865
mp 7842 7850 7866
gen 7867
mp 16 7838 7868
intro 7869
+ 6 203
s 6126
= 7871 7872
imp 10 7873
all 7874
+ 203 0
= 7876 5318
ind 10
+ 6 0
= 7879 1
subst 6365 1 5317 7797 6387
add0 203
law 7882
subst 7880 203 5318 7881 7883
mp 7877 7878 7884
+ 178 6
= 7886 1
s 7
s 6425
= 7889 1
s 9
s 6139
= 7892 203
refl 7891
law 7894
subst 7893 9 6126 6147 7895
= 7889 203
refl 7888
law 7898
subst 7897 7 9 803 7899
subst 7890 7891 7872 7896 7900
addS 6 1
law 7902
subst 7887 7888 7872 7901 7903
intro 7904
gen 7905
mp 7875 7885 7906
gen 7907
mp 12 7870 7908
intro 7909
+ 0 203
= 7911 203
imp 3 7912
all 7913
+ 0 0
= 7915 0
ind 3
add0 0
law 7918
mp 7916 7917 7919
+ 0 6
= 7921 1
s 2
s 4805
= 7924 203
refl 7923
law 7926
subst 7925 2 1 803 7927
addS 0 1
law 7929
subst 7922 7923 203 7928 7930
intro 7931
gen 7932
mp 7914 7920 7933
mp 4 7910 7934"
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
noncomputable def part5 := take Peanis.Theory.pa part4.rest 11
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 11 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False)) → ((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (∃ n3 : Nat, ((n2 * n3) = n0))) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) → (∃ n3 : Nat, ((n2 * n3) = (n0 * n1))))))))) :=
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
