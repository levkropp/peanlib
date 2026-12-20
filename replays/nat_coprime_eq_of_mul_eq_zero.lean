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
= 2 14
= 0 14
imp 16 5
imp 21 22
imp 23 5
imp 24 5
= 0 15
= 1 14
imp 27 5
imp 26 28
imp 29 5
imp 25 30
imp 20 31
imp 19 32
all 33
all 34"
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
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
s 17
+ 152 1
= 153 5
imp 154 89
all 155
imp 156 89
imp 104 89
imp 157 158
all 159
all 160
= 1 0
imp 162 89
s 1
= 5 164
imp 165 89
all 166
imp 167 89
imp 163 168
all 169
imp 158 157
imp 108 171
all 172
all 173
+ 51 1
= 175 17
imp 176 89
all 177
imp 178 89
= 175 5
imp 180 89
all 181
imp 182 89
= 175 69
imp 184 89
all 185
imp 186 89
imp 183 187
imp 179 188
all 189
all 190
= 5 0
imp 192 89
= 5 51
imp 194 163
imp 195 89
hyp
= 0 59
= 0 1
imp 199 89
imp 183 200
spec 160 0 197
spec 201 59 202
= 175 112
imp 204 89
all 205
imp 206 89
= 175 135
imp 208 89
all 209
imp 210 89
imp 183 211
imp 207 212
spec 190 5 197
spec 213 1 214
= 0 5
imp 216 89
= 2 17
imp 218 89
all 219
imp 220 89
imp 200 183
imp 102 222
spec 173 0 197
spec 223 5 224
spec 102 5 197
mp 221 225 226
refl 0
law 228
subst 162 0 5 197 229
mp 192 197 230
intro 231
mp 217 227 232
mp 179 215 233
spec 223 1 224
spec 102 1 197
mp 102 235 236
subst 162 0 1 197 229
mp 162 197 238
intro 239
mp 200 237 240
mp 183 234 241
mp 187 203 242
= 1 69
refl 59
law 245
subst 244 59 0 197 246
mp 198 243 247
intro 248
dne 249
mp 196 197 250
intro 251
= 70 5
imp 253 89
all 254
imp 255 89
= 70 17
imp 257 89
all 258
imp 259 89
= 59 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
= 1 51
imp 268 269
imp 264 270
spec 271 5 197
spec 92 5 197
mp 260 272 273
* 112 1
= 275 5
imp 276 89
all 277
imp 278 89
= 1 5
refl 1
law 281
subst 280 1 0 197 282
spec 97 5 197
subst 279 0 1 283 284
mp 256 274 285
mp 194 197 286
mp 162 287 197
intro 288
mp 196 197 289
intro 290
mp 163 252 291
intro 292
dne 293
mp 196 197 294
intro 295
imp 269 89
imp 192 297
imp 298 89
mp 192 197 197
spec 271 1 197
= 1 17
refl 5
law 303
subst 302 5 0 197 304
spec 97 1 197
subst 256 0 5 305 306
mp 268 301 307
spec 92 1 197
mp 92 308 309
mp 269 300 310
intro 311
mp 299 197 312
intro 313
dne 314
mp 196 197 315
intro 316
mp 193 296 317
intro 318
dne 319
intro 320
intro 321
intro 322
gen 323
gen 324
intro 325
* 51 51
+ 327 1
= 328 69
imp 329 89
all 330
imp 331 89
= 175 327
imp 333 89
all 334
imp 335 89
= 328 5
imp 337 89
all 338
imp 339 89
imp 340 183
imp 336 341
imp 108 183
imp 179 343
all 344
spec 125 51 197
spec 345 327 346
spec 342 59 347
= 51 327
= 51 1
imp 350 183
spec 110 51 197
spec 351 327 352
= 1 327
spec 56 51 197
refl 327
law 356
subst 354 327 51 355 357
mp 349 353 358
mp 336 348 359
= 328 135
imp 361 89
all 362
imp 363 89
imp 183 364
imp 207 365
= 175 127
imp 367 89
all 368
imp 369 89
* 51 17
+ 371 1
* 127 5
= 372 373
imp 374 89
all 375
imp 376 89
imp 108 377
imp 370 378
all 379
= 372 135
imp 381 89
all 382
imp 383 89
imp 108 384
imp 207 385
all 386
all 387
spec 144 51 197
spec 388 5 389
spec 380 51 390
spec 366 1 391
mp 179 392 197
mp 183 393 197
mp 332 360 394
intro 395
intro 396
gen 397
gen 398
mp 191 326 399
intro 400
s 112
+ 402 1
= 403 17
imp 404 89
all 405
imp 406 89
spec 169 1 197
mp 163 408 197
s 127
+ 410 1
= 411 112
imp 412 89
all 413
imp 414 89
spec 413 1 197
+ 410 5
= 417 1
+ 112 5
= 1 112
+ 127 17
= 1 421
refl 419
law 423
subst 422 419 17 197 424
refl 17
law 426
subst 420 17 419 425 427
= 417 128
subst 302 5 164 197 304
+ 1 112
+ 51 431
+ 112 164
+ 127 6
= 1 434
= 434 1
+ 112 175
+ 51 5
+ 127 438
= 439 1
+ 51 113
+ 127 5
+ 51 442
= 443 175
+ 1 127
= 128 445
spec 15 112 197
spec 446 1 447
refl 441
law 449
subst 444 113 431 448 450
+ 127 175
+ 51 128
= 452 453
v n5
+ 455 8
+ 455 1
+ 5 457
= 456 458
all 459
spec 34 112 197
spec 460 51 461
spec 454 1 462
subst 440 441 432 451 463
= 434 128
= 6 1
+ 1 51
spec 15 1 197
spec 14 51 468
+ 5 51
= 1 470
= 470 1
+ 1 0
s 473
+ 5 0
s 475
= 476 164
add0 1
law 478
refl 474
law 480
subst 477 473 1 479 481
addS 1 0
law 483
subst 472 474 164 482 484
refl 467
law 486
subst 471 467 164 485 487
subst 466 467 175 469 488
refl 433
law 490
subst 465 164 175 489 491
subst 436 437 432 464 492
subst 435 433 432 493 491
+ 51 112
+ 495 1
+ 51 127
+ 497 5
= 498 1
+ 497 1
= 500 453
+ 438 1
+ 51 8
= 502 503
all 504
spec 23 51 197
spec 505 112 506
spec 501 1 507
subst 499 441 432 451 508
= 417 13
= 410 1
+ 112 51
spec 446 51 447
+ 127 51
= 1 514
= 514 1
+ 112 0
s 517
+ 127 0
s 519
= 520 164
add0 112
law 522
refl 518
law 524
subst 521 517 112 523 525
addS 112 0
law 527
subst 516 518 402 526 528
refl 512
law 530
subst 515 512 402 529 531
subst 511 512 495 513 532
refl 403
law 534
subst 510 402 495 533 535
subst 418 496 432 509 536
subst 418 432 433 494 537
subst 429 164 5 430 538
subst 418 419 17 428 539
mp 404 416 540
intro 541
mp 415 197 542
intro 543
gen 544
mp 167 409 545
intro 546
dne 547
mp 407 197 548
intro 549
= 112 1
= 112 113
= 1 517
+ 17 0
add0 17
law 555
refl 554
law 557
subst 553 554 17 556 558
subst 552 0 1 283 559
subst 551 25 5 197 560
mp 37 197 561
intro 562
dne 563
mp 407 197 564
intro 565
mp 163 550 566
intro 567
dne 568
mp 407 197 569
intro 570
gen 571
mp 107 197 572
intro 573
dne 574
intro 575
intro 576
gen 577
gen 578
mp 174 401 579
intro 580
= 164 0
imp 582 89
= 6 164
imp 584 89
all 585
imp 586 89
imp 583 587
imp 169 588
all 589
= 0 0
imp 591 89
= 0 164
imp 593 89
all 594
imp 595 89
imp 592 596
ind 169
mp 591 197 229
intro 599
dne 600
intro 601
mp 597 598 602
= 164 164
spec 585 1 197
refl 164
law 606
mp 604 605 607
intro 608
intro 609
intro 610
gen 611
mp 590 603 612
mp 170 581 613
intro 614
= 153 17
imp 616 89
all 617
imp 618 89
spec 150 5 197
= 8 17
imp 621 89
all 622
imp 623 89
= 403 5
imp 625 89
all 626
imp 627 89
imp 108 628
imp 407 629
= 411 17
imp 631 89
all 632
imp 633 89
= 411 5
imp 635 89
all 636
imp 637 89
imp 108 638
imp 634 639
all 640
spec 125 6 197
spec 641 1 642
spec 630 5 643
mp 157 644 197
spec 110 1 197
spec 109 5 646
subst 302 5 1 197 304
mp 280 647 648
mp 624 645 649
mp 619 620 650
intro 651
intro 652
gen 653
gen 654
mp 161 615 655
intro 656
nz 1
law 658
+ 5 164
= 660 475
+ 1 6
= 662 473
= 6 0
imp 663 664
+ 1 152
= 666 13
= 152 5
imp 667 668
all 669
spec 46 164 197
spec 670 0 671
spec 665 5 672
+ 17 6
= 674 1
+ 152 5
= 676 1
= 1 554
add0 5
law 679
refl 475
law 681
subst 678 475 5 680 682
subst 677 5 475 683 197
+ 51 13
= 1 676
+ 51 17
+ 687 5
= 688 1
+ 51 18
= 690 175
= 25 42
spec 15 5 197
spec 692 1 693
refl 503
law 695
subst 691 8 13 694 696
+ 687 1
+ 51 25
= 698 699
spec 505 5 506
spec 700 1 701
subst 689 503 685 697 702
= 676 13
= 152 1
spec 692 51 693
+ 17 51
= 1 707
= 707 1
s 554
= 710 164
refl 476
law 712
subst 711 475 5 680 713
addS 5 0
law 715
subst 709 476 6 714 716
refl 470
law 718
subst 708 470 6 717 719
subst 705 470 438 706 720
refl 7
law 722
subst 704 6 438 721 723
subst 677 502 685 703 724
subst 686 7 685 725 723
+ 5 175
+ 17 438
= 728 1
+ 17 175
= 730 699
+ 112 8
+ 5 113
= 732 733
all 734
spec 34 5 197
spec 735 51 736
spec 731 1 737
subst 729 503 685 697 738
= 674 25
refl 660
law 741
subst 740 164 175 489 742
subst 675 727 685 739 743
subst 675 685 7 726 744
subst 675 7 475 684 745
mp 661 673 746
mp 582 659 747
mp 89 197 748
intro 749
gen 750
mp 148 197 751
intro 752
dne 753
intro 754
gen 755
mp 151 657 756
intro 757
* 455 112
+ 759 1
= 760 133
imp 761 89
all 762
imp 763 89
v n6
* 765 127
+ 766 1
= 767 759
imp 768 89
all 769
imp 770 89
* 5 112
* 127 1
+ 772 773
+ 759 774
= 775 133
spec 769 774 197
* 17 127
+ 778 64
+ 766 779
* 1 112
= 780 781
+ 455 5
= 1 455
+ 765 17
= 1 785
refl 783
law 787
subst 786 783 127 197 788
refl 127
law 790
subst 784 127 783 789 791
* 785 5
+ 778 793
+ 766 794
* 785 1
= 795 796
= 1 442
refl 113
law 799
subst 798 113 17 197 800
subst 420 17 113 801 427
= 795 1
* 1 455
* 112 455
+ 772 805
+ 804 806
+ 64 807
* 783 113
* 785 442
= 1 810
= 810 1
+ 5 455
* 813 431
+ 17 765
+ 5 127
* 815 816
= 817 1
+ 64 772
+ 804 805
+ 819 820
* 5 17
+ 822 778
* 5 765
* 127 765
+ 824 825
+ 823 826
= 827 1
+ 772 820
+ 64 829
+ 778 826
+ 822 831
+ 822 1
= 832 833
+ 824 1
+ 778 835
+ 778 1
+ 824 837
= 836 838
+ 805 8
+ 805 1
+ 5 841
= 840 842
all 843
spec 34 772 197
spec 844 804 845
spec 839 805 846
refl 830
law 848
subst 834 829 807 847 849
+ 823 1
+ 822 837
= 851 852
* 17 112
+ 854 5
+ 855 1
+ 854 8
= 856 857
all 858
spec 23 64 197
spec 859 772 860
spec 853 820 861
subst 828 830 808 850 862
* 5 431
* 455 431
+ 864 865
* 17 816
* 765 816
+ 867 868
= 869 1
+ 819 865
+ 823 868
= 872 851
= 868 1
* 455 1
+ 875 759
* 765 5
+ 877 766
= 878 1
+ 804 759
+ 824 766
= 881 835
* 765 1
* 1 765
= 883 884
spec 66 455 197
spec 885 112 886
refl 880
law 888
subst 882 759 805 887 889
+ 1 766
= 878 891
spec 885 1 886
refl 876
law 894
subst 892 875 804 893 895
subst 879 880 820 890 896
* 765 8
+ 877 883
= 898 899
v n7
* 901 8
* 901 5
* 901 1
+ 903 904
= 902 905
all 906
spec 74 455 197
spec 907 1 908
spec 900 112 909
subst 874 876 820 897 910
refl 871
law 912
subst 873 865 820 911 913
+ 1 868
= 869 915
= 867 1
+ 59 772
+ 69 778
+ 1 778
= 919 920
* 1 17
= 70 922
spec 66 5 197
spec 923 1 924
refl 918
law 926
subst 921 59 64 925 927
* 112 8
+ 135 275
= 929 930
all 931
spec 74 5 197
spec 932 1 933
spec 72 112 934
subst 917 918 819 928 935
refl 866
law 937
subst 916 864 819 936 938
subst 870 871 821 914 939
* 815 1
+ 70 883
= 941 942
* 419 1
+ 275 59
= 944 945
all 946
spec 80 5 197
spec 947 455 948
spec 943 431 949
subst 818 866 821 940 950
subst 818 821 808 863 951
* 813 113
* 815 442
= 954 941
refl 953
law 956
subst 955 113 431 448 957
* 1 442
= 810 959
+ 765 1
+ 1 765
= 961 962
spec 15 455 197
spec 963 5 964
refl 809
law 966
subst 960 783 813 965 967
subst 812 953 814 958 968
subst 812 814 808 952 969
subst 811 809 808 970 967
+ 804 772
+ 64 972
+ 805 973
+ 824 778
+ 822 975
+ 825 976
= 977 1
+ 805 972
+ 64 979
+ 825 975
+ 822 981
= 982 833
= 981 1
+ 805 772
+ 804 985
+ 825 778
+ 824 987
= 988 835
+ 825 1
+ 1 825
= 990 991
spec 15 805 197
spec 992 772 993
refl 986
law 995
subst 989 985 806 994 996
+ 825 835
+ 824 990
= 998 999
* 455 901
+ 1001 8
+ 1001 1
+ 5 1003
= 1002 1004
all 1005
spec 34 805 197
spec 1006 804 1007
spec 1000 772 1008
subst 984 986 807 997 1009
refl 980
law 1011
subst 983 979 807 1010 1012
+ 825 833
+ 822 990
= 1014 1015
spec 1006 64 1007
spec 1016 972 1017
subst 978 980 808 1013 1018
* 783 1
+ 772 1020
+ 805 1021
+ 825 794
= 1023 990
= 794 1
+ 64 804
+ 772 1026
+ 822 824
+ 778 1028
= 1029 1
+ 772 804
+ 64 1031
+ 778 824
+ 822 1033
= 1034 833
= 837 920
spec 15 772 197
spec 1036 804 1037
refl 1032
law 1039
subst 1035 1031 972 1038 1040
+ 778 833
= 1042 852
spec 844 64 845
spec 1043 804 1044
subst 1030 1032 973 1041 1045
= 794 837
= 793 1
* 813 1
* 815 5
= 1050 1
+ 59 875
+ 69 877
= 1053 1
+ 64 875
+ 822 877
= 1056 833
refl 1055
law 1058
subst 1057 875 804 893 1059
+ 1 877
= 1053 1061
refl 1052
law 1063
subst 1062 59 64 925 1064
subst 1054 1055 1026 1060 1065
spec 943 1 949
subst 1051 1052 1026 1066 1067
= 793 64
refl 1020
law 1070
subst 1069 783 813 965 1071
subst 1048 1049 1026 1068 1072
refl 1021
law 1074
subst 1047 1020 1026 1073 1075
subst 1025 1027 973 1046 1076
refl 1022
law 1078
subst 1024 1021 973 1077 1079
+ 1 794
= 795 1081
+ 759 1021
refl 1083
law 1084
subst 1082 759 805 887 1085
subst 803 1022 974 1080 1086
subst 803 974 808 1019 1087
subst 803 808 809 971 1088
subst 797 113 17 802 1089
subst 782 783 127 792 1090
mp 776 777 1091
intro 1092
mp 771 197 1093
intro 1094
gen 1095
mp 116 197 1096
intro 1097
dne 1098
mp 764 197 1099
intro 1100
gen 1101
mp 131 197 1102
intro 1103
dne 1104
intro 1105
intro 1106
gen 1107
gen 1108
gen 1109
gen 1110
mp 145 758 1111
intro 1112
= 128 17
imp 1114 89
all 1115
imp 1116 89
= 457 112
imp 1118 89
all 1119
imp 1120 89
+ 127 8
= 1122 17
spec 1119 8 197
+ 455 18
= 1125 1
= 1125 13
= 1 127
+ 455 17
= 1 1129
refl 442
law 1131
subst 1130 442 112 197 1132
refl 112
law 1134
subst 1128 112 442 1133 1135
+ 1 816
+ 442 1
+ 1129 5
= 1 1139
= 1139 1
+ 816 1
+ 17 455
+ 1143 5
= 1144 1
+ 5 445
spec 735 1 736
spec 32 127 1147
+ 5 128
+ 17 783
= 1150 25
+ 1 455
= 457 1152
spec 15 127 197
spec 1153 1 1154
refl 1149
law 1156
subst 1151 128 445 1155 1157
+ 1143 1
+ 17 457
= 1159 1160
+ 419 1
= 1162 732
all 1163
spec 23 5 197
spec 1164 127 1165
spec 1161 1 1166
subst 1145 1149 1146 1158 1167
subst 1145 1146 1137 1148 1168
= 1139 13
spec 1153 5 1154
refl 1138
law 1172
subst 1170 442 816 1171 1173
subst 1141 1142 1137 1169 1174
subst 1140 1138 1137 1175 1173
+ 127 13
+ 5 17
+ 455 1178
= 1179 1
+ 1 442
+ 5 1129
= 1182 8
refl 1181
law 1184
subst 1183 442 816 1171 1185
+ 765 8
+ 5 961
= 1187 1188
all 1189
spec 34 127 197
spec 1190 1 1191
spec 459 5 1192
subst 1180 1181 1137 1186 1193
= 1125 457
refl 1122
law 1196
subst 1195 8 13 694 1197
subst 1126 1177 1137 1194 1198
subst 1126 1137 1138 1176 1199
subst 1127 442 112 1136 1200
subst 1126 113 17 802 1201
mp 1123 1124 1202
intro 1203
mp 1121 197 1204
intro 1205
gen 1206
mp 116 197 1207
intro 1208
dne 1209
mp 1117 197 1210
intro 1211
gen 1212
mp 116 197 1213
intro 1214
dne 1215
intro 1216
intro 1217
gen 1218
gen 1219
gen 1220
mp 126 1113 1221
intro 1222
= 475 1
spec 106 0 197
= 554 1
subst 1226 5 1 197 680
mp 1224 1225 1227
intro 1228
intro 1229
gen 1230
gen 1231
mp 111 1223 1232
intro 1233
spec 100 1 197
spec 3 1 197
mp 3 1235 1236
intro 1237
gen 1238
mp 103 1234 1239
intro 1240
* 1 0
= 1242 0
spec 95 0 197
mul0 1
law 1245
mp 1243 1244 1246
intro 1247
gen 1248
mp 98 1241 1249
intro 1250
spec 90 51 197
spec 53 1 197
mp 53 1252 1253
intro 1254
gen 1255
mp 93 1251 1256
intro 1257
* 69 164
* 5 164
* 17 1260
= 1259 1261
imp 84 1262
all 1263
* 59 0
* 5 1242
= 1265 1266
ind 84
* 69 0
= 1269 1
* 5 0
* 17 0
= 1272 70
= 1 1271
refl 1242
law 1275
subst 1274 1242 0 1246 1276
refl 1271
law 1278
subst 1273 0 1242 1277 1279
= 1 1272
mul0 5
law 1282
subst 1281 1271 0 1283 1279
subst 199 1271 1266 1280 1284
mul0 59
law 1286
subst 1270 0 1266 1285 1287
mp 1267 1268 1288
* 112 17
* 1290 6
= 1291 1
+ 82 69
* 1290 5
+ 1294 1290
= 1295 1
+ 83 69
* 112 69
+ 1298 1290
= 1299 1
+ 59 5
* 17 1301
+ 69 17
* 112 1303
= 1304 275
* 17 6
= 1 1306
mulS 5 1
law 1308
refl 1260
law 1310
subst 1307 1260 1301 1309 1311
refl 1302
law 1313
subst 1305 1301 1260 1312 1314
= 1 1304
+ 69 1
* 112 1317
+ 1298 275
= 1318 1319
* 127 8
+ 373 773
= 1321 1322
all 1323
spec 74 17 197
spec 1324 59 1325
spec 1320 5 1326
subst 1316 1302 1297 1327 1314
subst 1300 1302 1261 1315 1328
+ 1 1290
= 1295 1330
refl 1293
law 1332
subst 1331 82 83 197 1333
subst 1296 1297 1261 1329 1334
mulS 69 1
law 1336
subst 1292 1293 1261 1335 1337
intro 1338
gen 1339
mp 1264 1289 1340
gen 1341
gen 1342
mp 87 1258 1343
intro 1344
+ 112 17
* 1346 5
= 1347 1
* 1 18
* 5 1346
= 1350 1
+ 922 64
+ 772 822
= 1353 1
+ 70 64
+ 135 822
+ 135 1
= 1356 1357
spec 66 1 197
spec 65 5 1359
refl 1355
law 1361
subst 1358 64 59 1360 1362
+ 1 822
= 1353 1364
spec 65 17 1359
refl 1352
law 1367
subst 1365 922 70 1366 1368
subst 1354 1355 77 1363 1369
* 5 113
+ 772 59
= 1371 1372
spec 74 1 197
spec 73 17 1374
spec 1373 5 1375
subst 1351 1352 77 1370 1376
* 1346 1
* 1 1346
= 1378 1379
spec 66 18 197
spec 1380 1 1381
subst 1348 1349 77 1377 1382
gen 1383
gen 1384
gen 1385
mp 81 1345 1386
intro 1387
* 17 660
* 17 164
+ 69 1390
= 1389 1391
imp 72 1392
all 1393
* 5 473
+ 59 1271
= 1395 1396
ind 72
* 17 475
= 1399 1
= 69 1
+ 59 0
+ 69 0
= 1403 1317
refl 1402
law 1405
subst 1404 0 1271 1284 1406
= 1 1403
add0 59
law 1409
subst 1408 1402 59 1410 1406
subst 1401 1402 1396 1407 1411
= 1399 70
refl 1395
law 1414
subst 1413 473 1 479 1415
subst 1400 59 1396 1412 1416
mp 1397 1398 1417
* 112 674
= 1419 1
* 17 9
s 18
* 112 1422
= 1423 1
+ 68 17
* 112 18
+ 1426 112
= 1427 1
+ 71 17
+ 1290 135
+ 1430 112
= 1431 1
+ 70 17
+ 69 1433
+ 135 112
+ 1290 1435
+ 1290 1
= 1436 1437
* 112 6
= 1 1439
mulS 17 1
law 1441
refl 1390
law 1443
subst 1440 1390 1433 1442 1444
refl 1434
law 1446
subst 1438 1433 1390 1445 1447
+ 1430 1
+ 1290 1357
= 1449 1450
* 127 112
+ 1452 5
+ 1453 1
+ 1452 8
= 1454 1455
all 1456
spec 23 69 197
spec 1457 70 1458
spec 1451 17 1459
subst 1432 1434 1391 1448 1460
= 1427 431
refl 1425
law 1463
subst 1462 68 71 197 1464
subst 1428 1429 1391 1461 1465
mulS 17 8
law 1467
subst 1424 1425 1391 1466 1468
= 1419 275
addS 5 1
law 1471
refl 1389
law 1473
subst 1470 660 9 1472 1474
subst 1420 1421 1391 1469 1475
intro 1476
gen 1477
mp 1394 1418 1478
gen 1479
gen 1480
mp 75 1388 1481
intro 1482
* 164 5
= 1260 1484
imp 65 1485
all 1486
= 1242 48
ind 65
= 1271 1
* 0 5
= 1 1491
spec 49 1 197
refl 48
law 1494
subst 1492 48 0 1493 1495
subst 1490 0 48 1496 1246
mp 1488 1489 1497
= 1306 1
= 1303 1
+ 64 5
* 6 17
= 1 1502
spec 62 1 197
spec 61 5 1504
refl 1484
law 1506
subst 1503 1484 1501 1505 1507
= 1303 42
refl 1301
law 1510
subst 1509 59 64 197 1511
subst 1500 1501 1484 1508 1512
subst 1499 1301 1484 1513 1309
intro 1514
gen 1515
mp 1487 1498 1516
gen 1517
mp 67 1483 1518
intro 1519
* 6 164
+ 1260 164
= 1521 1522
imp 61 1523
all 1524
* 164 0
+ 1242 0
= 1526 1527
ind 61
* 6 0
= 1530 1
+ 1271 0
= 1 1532
add0 1242
law 1534
refl 1527
law 1536
subst 1533 1527 1242 1535 1537
subst 199 1242 1527 1538 1277
mul0 164
law 1540
subst 1531 0 1527 1539 1541
mp 1528 1529 1542
* 152 6
= 1544 1
+ 58 6
* 152 5
+ 1547 152
= 1548 1
+ 60 6
+ 69 5
+ 1551 152
= 1552 1
+ 60 5
s 1554
+ 1551 17
s 1556
= 1557 1
+ 1301 1
s 1559
+ 1303 5
s 1561
= 1562 1
+ 1301 164
+ 1303 6
= 1565 662
refl 1564
law 1567
subst 1566 1301 1260 1312 1568
= 1 1565
addS 1301 1
law 1571
subst 1570 1564 1560 1572 1568
subst 1563 1564 1522 1569 1573
= 1557 164
+ 1551 1
+ 1317 5
= 1576 1577
+ 1290 5
+ 1579 1
+ 1437 5
= 1580 1581
all 1582
spec 29 59 197
spec 1583 1 1584
spec 1578 5 1585
refl 1555
law 1587
subst 1575 1554 1559 1586 1588
subst 1558 1560 1522 1574 1589
addS 60 5
law 1591
subst 1553 1555 1522 1590 1592
= 1548 666
refl 1546
law 1595
subst 1594 58 60 197 1596
subst 1549 1550 1522 1593 1597
mulS 6 1
law 1599
subst 1545 1546 1522 1598 1600
intro 1601
gen 1602
mp 1525 1543 1603
gen 1604
mp 63 1520 1605
intro 1606
* 51 164
= 1608 164
imp 56 1609
all 1610
* 51 0
= 1612 0
ind 56
mul0 51
law 1615
mp 1613 1614 1616
* 51 6
= 1618 1
+ 55 51
* 51 5
+ 1621 51
= 1622 1
+ 55 0
s 1624
+ 1621 0
s 1626
= 1627 1
s 55
s 1621
= 1630 164
refl 1629
law 1632
subst 1631 55 1 197 1633
= 1627 164
add0 55
law 1636
refl 1625
law 1638
subst 1635 1624 55 1637 1639
subst 1628 1629 164 1634 1640
addS 55 0
law 1642
subst 1623 1625 164 1641 1643
mulS 51 1
law 1645
subst 1619 1620 164 1644 1646
intro 1647
gen 1648
mp 1611 1617 1649
mp 57 1607 1650
intro 1651
* 5 51
= 1653 1
+ 1242 1
+ 1271 5
= 1656 1
= 1656 13
refl 1655
law 1659
subst 1658 1242 0 1246 1660
subst 1657 2 1 1236 1661
mulS 1 0
law 1663
subst 1654 1655 1 1662 1664
gen 1665
mp 54 1652 1666
intro 1667
* 0 164
= 1669 0
imp 49 1670
all 1671
* 0 0
= 1673 0
ind 49
mul0 0
law 1676
mp 1674 1675 1677
* 0 6
= 1679 1
+ 48 0
+ 1491 0
= 1682 1
add0 48
law 1684
subst 1683 48 0 197 1685
mulS 0 1
law 1687
subst 1680 1681 0 1686 1688
intro 1689
gen 1690
mp 1672 1678 1691
mp 50 1668 1692
intro 1693
= 113 25
= 112 17
imp 1695 1696
= 128 8
= 127 5
imp 1698 1699
all 1700
spec 40 17 197
spec 1701 5 1702
spec 1697 1 1703
= 419 1
+ 5 112
= 1706 1
spec 14 5 468
subst 1707 13 8 1708 197
= 113 431
spec 15 17 197
spec 1710 1 1711
subst 1705 42 8 1709 1712
mp 36 1704 1713
intro 1714
gen 1715
gen 1716
gen 1717
mp 47 1694 1718
intro 1719
+ 17 164
= 1721 660
imp 1722 37
imp 38 1723
all 1724
= 475 473
imp 1726 104
ind 38
= 17 1
subst 1226 473 1 479 197
subst 1729 475 1 1730 683
intro 1731
mp 1727 1728 1732
s 25
= 1734 9
inj 25 8
law 1736
s 419
= 1738 1
+ 112 6
= 1740 1
subst 1741 660 9 1472 197
= 1 1740
addS 17 1
law 1744
refl 1721
law 1746
subst 1743 1721 1734 1745 1747
subst 1739 1721 9 1742 1748
mp 1735 1737 1749
mp 36 197 1750
intro 1751
intro 1752
gen 1753
mp 1725 1733 1754
gen 1755
gen 1756
mp 41 1720 1757
intro 1758
+ 112 18
= 1760 1
+ 1346 5
= 1762 1
+ 1178 1
+ 17 112
+ 1765 1
+ 17 113
= 1766 1767
spec 1164 17 1165
spec 1768 1 1769
= 1762 13
spec 1710 5 1711
refl 19
law 1773
subst 1771 18 1178 1772 1774
subst 1763 1764 31 1770 1775
= 1 1762
+ 1346 1
+ 112 25
= 1778 1779
= 1138 1122
all 1781
spec 23 17 197
spec 1782 5 1783
spec 1780 1 1784
subst 1777 19 20 1785 1774
subst 1761 19 31 1776 1786
gen 1787
gen 1788
gen 1789
mp 35 1759 1790
intro 1791
+ 17 13
+ 419 17
= 1 1794
spec 1782 1 1783
spec 1163 5 1796
refl 26
law 1798
subst 1795 26 1793 1797 1799
= 1760 113
refl 20
law 1802
subst 1801 8 13 694 1803
subst 1761 1793 26 1800 1804
subst 1763 20 26 1805 1785
gen 1806
gen 1807
gen 1808
mp 30 1792 1809
intro 1810
+ 18 164
+ 17 660
= 1812 1813
imp 21 1814
all 1815
+ 8 0
+ 5 473
= 1817 1818
ind 21
+ 18 0
= 1821 1
= 18 25
= 1 475
refl 473
law 1825
subst 1824 473 1 479 1826
refl 8
law 1828
subst 1823 1 473 1827 1829
add0 8
law 1831
subst 1822 8 1818 1830 1832
mp 1819 1820 1833
+ 1346 6
= 1835 1
s 19
s 1762
= 1838 1
s 20
s 1760
= 1841 1
+ 17 9
+ 112 1422
= 1844 113
= 1 674
subst 1846 660 9 1472 742
refl 1843
law 1848
subst 1845 9 660 1847 1849
= 1 1844
addS 17 8
law 1852
subst 1851 1843 1840 1853 1849
subst 1842 1843 1813 1850 1854
= 1838 164
refl 1837
law 1857
subst 1856 19 20 197 1858
subst 1839 1840 1813 1855 1859
addS 18 1
law 1861
subst 1836 1837 1813 1860 1862
intro 1863
gen 1864
mp 1816 1834 1865
gen 1866
gen 1867
mp 24 1811 1868
intro 1869
+ 164 5
= 660 1871
imp 14 1872
all 1873
= 473 2
ind 14
+ 0 5
= 1 1877
refl 2
law 1879
subst 1878 2 1 1236 1880
subst 1224 1 2 1881 479
mp 1875 1876 1882
= 1422 1
s 13
+ 6 17
= 1 1886
spec 11 1 197
spec 10 5 1888
refl 1871
law 1890
subst 1887 1871 1885 1889 1891
= 1422 164
refl 9
law 1894
subst 1893 8 13 197 1895
subst 1884 1885 1871 1892 1896
subst 675 9 1871 1897 1472
intro 1898
gen 1899
mp 1874 1883 1900
gen 1901
mp 16 1870 1902
intro 1903
+ 6 164
s 660
= 1905 1906
imp 10 1907
all 1908
+ 164 0
= 1910 474
ind 10
+ 6 0
= 1913 1
subst 584 1 473 1827 607
add0 164
law 1916
subst 1914 164 474 1915 1917
mp 1911 1912 1918
+ 152 6
= 1920 1
s 7
s 676
= 1923 1
s 9
s 1422
= 1926 164
refl 1925
law 1928
subst 1927 9 660 1847 1929
= 1923 164
refl 1922
law 1932
subst 1931 7 9 197 1933
subst 1924 1925 1906 1930 1934
addS 6 1
law 1936
subst 1921 1922 1906 1935 1937
intro 1938
gen 1939
mp 1909 1919 1940
gen 1941
mp 12 1904 1942
intro 1943
+ 0 164
= 1945 164
imp 3 1946
all 1947
+ 0 0
= 1949 0
ind 3
add0 0
law 1952
mp 1950 1951 1953
+ 0 6
= 1955 1
s 2
s 1877
= 1958 164
refl 1957
law 1960
subst 1959 2 1 197 1961
addS 0 1
law 1963
subst 1956 1957 164 1962 1964
intro 1965
gen 1966
mp 1948 1954 1967
mp 4 1944 1968"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (((n0 * n1) = 0) → (((((n0 = 0) → ((n1 = (Nat.succ 0)) → False)) → False) → False) → (((n0 = (Nat.succ 0)) → ((n1 = 0) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (((n0 * n1) = 0) → ((((n0 = 0) ∧ (n1 = (Nat.succ 0))) → False) → ((n0 = (Nat.succ 0)) ∧ (n1 = 0))))))) :=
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
