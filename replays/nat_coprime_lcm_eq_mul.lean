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
* 3 1
= 20 0
imp 21 5
all 22
imp 23 5
* 9 1
= 25 0
imp 26 5
all 27
imp 28 5
v n4
* 30 1
= 31 0
imp 32 5
all 33
imp 34 5
imp 24 29
imp 35 36
all 37
imp 38 5
imp 29 39
imp 40 5
imp 41 5
imp 24 42
imp 43 5
* 9 0
= 1 45
imp 44 46
all 47
imp 19 48
all 49
all 50"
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
+ 51 1
= 241 5
imp 242 89
all 243
imp 244 89
= 25 69
imp 246 89
all 247
imp 248 89
imp 245 249
all 250
all 251
= 70 5
imp 253 89
all 254
imp 255 89
imp 202 118
imp 256 257
all 258
all 259
= 48 5
imp 261 89
all 262
imp 263 89
imp 264 201
all 265
= 59 17
imp 267 89
all 268
imp 269 89
imp 270 114
imp 256 271
all 272
all 273
* 137 1
= 275 17
imp 276 89
all 277
imp 278 89
* 122 1
= 280 17
imp 281 89
all 282
imp 283 89
v n5
* 285 1
= 286 5
imp 287 89
all 288
imp 289 89
= 275 5
imp 291 89
all 292
imp 293 89
= 280 5
imp 295 89
all 296
imp 297 89
imp 294 298
imp 290 299
all 300
imp 301 89
imp 284 302
imp 303 89
imp 304 89
imp 279 305
imp 306 89
imp 294 256
imp 290 308
all 309
imp 310 89
imp 298 311
imp 312 89
imp 313 89
imp 294 314
imp 315 89
imp 316 114
imp 307 317
all 318
all 319
all 320
all 321
imp 245 207
all 323
= 7 17
imp 325 89
all 326
imp 327 89
imp 210 328
all 329
all 330
s 137
+ 332 1
s 285
= 333 334
imp 335 89
all 336
imp 337 89
* 332 5
+ 339 122
= 340 285
* 332 1
+ 342 17
= 343 285
imp 344 214
imp 341 345
imp 338 346
all 347
all 348
all 349
all 350
all 351
all 352
s 122
+ 354 1
= 355 285
imp 356 89
all 357
imp 358 89
* 137 122
+ 360 17
= 361 285
imp 362 89
imp 359 363
imp 364 89
= 7 285
imp 366 89
all 367
imp 368 89
* 137 5
+ 370 1
= 371 285
imp 372 89
imp 369 373
imp 374 89
= 122 5
= 17 1
imp 377 89
imp 376 378
imp 379 89
imp 375 380
imp 365 381
all 382
all 383
all 384
all 385
all 386
all 387
= 17 0
= 5 0
imp 389 390
= 241 122
imp 392 89
all 393
imp 394 89
= 7 137
imp 396 89
all 397
imp 398 89
* 122 17
+ 400 1
= 401 137
imp 402 89
imp 399 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 395 408
imp 409 89
imp 391 410
imp 411 89
imp 389 201
+ 158 1
= 414 137
imp 415 89
imp 399 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 395 421
imp 422 89
imp 413 423
imp 424 89
imp 425 114
imp 412 426
all 427
all 428
all 429
all 430
= 7 122
imp 432 89
all 433
imp 434 89
+ 69 1
= 436 122
imp 437 89
imp 435 438
imp 439 89
imp 440 412
all 441
all 442
all 443
all 444
= 414 17
imp 446 89
imp 399 447
imp 448 89
imp 449 89
all 450
imp 451 89
imp 395 452
imp 453 89
imp 413 454
imp 455 89
imp 456 253
imp 284 457
all 458
all 459
all 460
= 280 69
imp 462 89
all 463
imp 464 89
imp 284 465
all 466
all 467
all 468
imp 226 89
all 470
imp 471 89
imp 472 201
all 473
imp 270 270
imp 102 475
all 476
imp 477 89
imp 92 478
imp 479 89
imp 480 89
imp 102 481
imp 482 89
all 483
= 241 6
imp 485 89
all 486
imp 487 89
all 488
= 7 354
imp 490 89
all 491
imp 492 89
* 354 1
+ 494 5
= 495 17
imp 496 89
all 497
imp 498 89
imp 499 89
imp 493 500
imp 501 89
imp 502 89
all 503
imp 504 89
all 505
all 506
imp 440 89
all 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 245 513
all 514
all 515
= 1 122
imp 389 517
+ 280 5
= 519 137
imp 520 89
all 521
imp 522 89
imp 523 89
imp 435 524
imp 525 89
imp 395 526
imp 527 89
imp 518 528
imp 529 89
imp 440 530
all 531
all 532
all 533
all 534
= 1 17
imp 390 536
= 241 17
imp 538 89
all 539
imp 540 89
+ 70 5
= 542 122
imp 543 89
all 544
imp 545 89
imp 546 89
imp 328 547
imp 548 89
imp 541 549
imp 550 89
imp 537 551
imp 552 89
imp 553 89
all 554
imp 555 89
all 556
all 557
imp 183 118
all 559
all 560
= 59 122
imp 562 89
all 563
imp 564 89
= 59 137
imp 566 89
all 567
imp 568 89
imp 565 270
imp 569 570
all 571
imp 572 89
imp 270 573
imp 574 89
imp 575 89
imp 565 576
imp 577 89
imp 569 270
imp 565 579
all 580
imp 581 89
imp 565 582
imp 583 89
imp 584 89
imp 270 585
imp 586 89
imp 578 587
all 588
all 589
all 590
= 280 18
imp 592 89
all 593
imp 594 89
imp 595 298
imp 284 596
all 597
all 598
all 599
imp 595 284
imp 298 601
all 602
all 603
all 604
+ 17 158
+ 0 280
= 606 607
imp 608 89
all 609
imp 610 89
imp 611 89
all 612
imp 613 89
imp 614 256
all 615
all 616
* 285 5
+ 137 618
+ 122 286
= 619 620
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
+ 122 618
+ 17 286
= 628 629
imp 630 89
all 631
imp 632 89
imp 633 89
all 634
imp 635 89
= 619 629
imp 637 89
all 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 636 643
imp 627 644
all 645
all 646
all 647
all 648
+ 122 370
+ 17 275
= 650 651
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
+ 17 370
+ 122 275
= 659 660
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 658 667
all 668
all 669
all 670
= 275 122
imp 672 89
all 673
imp 674 89
imp 658 636
imp 675 676
all 677
all 678
all 679
all 680
imp 256 614
all 682
all 683
= 59 285
imp 685 89
all 686
imp 687 89
imp 688 270
imp 569 689
all 690
imp 691 89
imp 569 692
imp 693 89
imp 694 89
imp 565 695
imp 696 89
imp 565 689
all 698
imp 699 89
imp 569 700
imp 701 89
imp 702 89
imp 270 703
imp 704 89
imp 697 705
imp 627 706
all 707
all 708
all 709
all 710
imp 390 201
imp 541 510
imp 713 89
imp 712 714
imp 715 89
imp 716 89
all 717
imp 718 89
all 719
all 720
imp 530 440
imp 412 722
imp 395 723
all 724
all 725
all 726
all 727
imp 530 437
imp 412 729
all 730
all 731
all 732
all 733
+ 137 280
= 606 735
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
imp 553 742
all 743
all 744
all 745
= 122 0
= 5 17
imp 747 748
= 241 137
imp 750 89
all 751
imp 752 89
= 179 137
imp 754 89
all 755
imp 756 89
+ 275 17
= 758 122
imp 759 89
all 760
imp 761 89
imp 762 89
imp 757 763
imp 764 89
imp 753 765
imp 766 89
imp 749 767
imp 768 89
imp 688 579
all 770
imp 771 89
imp 565 772
imp 773 89
imp 774 89
imp 569 775
imp 776 89
imp 705 777
imp 769 778
all 779
all 780
all 781
all 782
= 25 122
imp 784 89
all 785
imp 786 89
imp 578 89
all 788
imp 789 89
imp 787 790
all 791
all 792
all 793
all 790
all 795
imp 256 298
imp 284 797
all 798
all 799
all 800
* 400 1
= 802 158
imp 803 89
all 804
imp 805 89
imp 256 806
all 807
all 808
all 809
imp 389 89
imp 806 256
imp 811 812
all 813
all 814
all 815
= 280 285
imp 817 89
all 818
imp 819 89
= 280 137
imp 821 89
all 822
imp 823 89
v n6
= 59 825
imp 826 89
all 827
imp 828 89
imp 688 569
imp 829 830
all 831
imp 832 89
imp 824 833
imp 834 89
imp 835 89
imp 820 836
imp 837 89
* 17 285
= 59 839
imp 840 89
all 841
imp 842 89
* 17 137
= 59 844
imp 845 89
all 846
imp 847 89
* 17 122
= 59 849
imp 850 89
all 851
imp 852 89
imp 848 853
imp 843 854
imp 838 855
all 856
all 857
all 858
all 859
all 860
= 0 0
imp 862 201
= 241 0
imp 864 89
all 865
imp 866 89
= 7 0
imp 868 89
all 869
imp 870 89
* 0 5
+ 872 1
= 873 17
imp 874 89
imp 871 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 867 880
imp 881 89
imp 863 882
imp 883 89
imp 884 201
all 885
all 886
= 70 137
imp 888 89
all 889
imp 890 89
= 70 122
imp 892 89
all 893
imp 894 89
imp 569 565
imp 688 896
all 897
imp 898 89
imp 895 899
imp 900 89
imp 901 89
imp 891 902
imp 903 89
= 436 360
imp 905 89
imp 435 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 541 911
imp 912 89
imp 712 913
imp 914 89
imp 915 316
imp 904 916
all 917
all 918
all 919
all 920
imp 114 256
all 922
all 923
= 1 51
imp 270 925
imp 565 926
all 927
= 55 17
imp 929 89
all 930
imp 931 89
= 59 51
imp 933 89
all 934
imp 935 89
imp 270 936
imp 565 937
all 938
imp 939 89
imp 97 940
imp 941 89
imp 942 89
imp 932 943
imp 944 89
imp 928 945
all 946
all 947
= 70 69
imp 949 89
all 950
imp 951 89
= 59 69
imp 953 89
all 954
imp 955 89
= 802 5
imp 957 89
all 958
imp 959 89
imp 256 960
imp 298 961
all 962
imp 963 89
imp 956 964
imp 965 89
imp 966 89
imp 952 967
imp 968 89
imp 928 969
all 970
all 971
= 280 400
imp 973 89
all 974
imp 975 89
= 70 400
imp 977 89
all 978
imp 979 89
* 360 1
= 981 5
imp 982 89
all 983
imp 984 89
imp 298 985
imp 294 986
all 987
imp 988 89
imp 980 989
imp 990 89
imp 991 89
imp 976 992
imp 993 89
imp 298 256
imp 294 995
all 996
imp 997 89
imp 256 998
imp 999 89
imp 1000 89
imp 298 1001
imp 1002 89
= 286 17
imp 1004 89
all 1005
imp 1006 89
* 825 1
= 1008 5
imp 1009 89
all 1010
imp 1011 89
imp 290 298
imp 1012 1013
all 1014
imp 1015 89
imp 279 1016
imp 1017 89
imp 1018 89
imp 1007 1019
imp 1020 89
imp 290 256
imp 1012 1022
all 1023
imp 1024 89
imp 294 1025
imp 1026 89
imp 1027 89
imp 290 1028
imp 1029 89
imp 1030 114
imp 1021 1031
all 1032
= 1008 17
imp 1034 89
all 1035
imp 1036 89
v n7
* 1038 1
= 1039 5
imp 1040 89
all 1041
imp 1042 89
imp 1043 299
all 1044
imp 1045 89
imp 284 1046
imp 1047 89
imp 1048 89
imp 1037 1049
imp 1050 89
imp 1043 308
all 1052
imp 1053 89
imp 298 1054
imp 1055 89
imp 1056 89
imp 1012 1057
imp 1058 89
imp 1059 114
imp 1051 1060
all 1061
all 1062
hyp
spec 321 17 1064
spec 1063 5 1065
spec 1033 1 1066
spec 318 69 1067
mp 1003 1068 1064
imp 565 925
imp 569 1070
all 1071
imp 688 926
all 1073
= 275 370
imp 1075 89
all 1076
imp 1077 89
= 59 370
imp 1079 89
all 1080
imp 1081 89
* 285 17
* 1083 1
= 1084 5
imp 1085 89
all 1086
imp 1087 89
imp 256 1088
imp 290 1089
all 1090
imp 1091 89
imp 1082 1092
imp 1093 89
imp 1094 89
imp 1078 1095
imp 1096 89
imp 1074 1097
spec 971 17 1064
spec 1098 5 1099
mp 1072 1100 1064
mp 994 1069 1101
intro 1102
gen 1103
intro 1104
gen 1105
gen 1106
intro 1107
= 51 0
imp 1109 99
= 241 51
imp 1111 89
all 1112
imp 1113 89
= 7 51
imp 1115 89
all 1116
imp 1117 89
* 51 69
+ 1119 1
= 1120 69
imp 1121 89
imp 1118 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1114 1127
imp 1128 89
imp 1110 1129
imp 1130 89
= 55 122
imp 1132 89
all 1133
imp 1134 89
imp 565 936
imp 569 1136
all 1137
imp 1138 89
imp 932 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1109 201
* 51 5
+ 1146 1
= 1147 400
imp 1148 89
imp 1118 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
imp 1155 89
imp 1145 1156
imp 1157 89
imp 1158 1003
imp 1144 1159
= 70 285
imp 1161 89
all 1162
imp 1163 89
imp 829 896
all 1165
imp 1166 89
imp 895 1167
imp 1168 89
imp 1169 89
imp 1164 1170
imp 1171 89
* 285 122
= 436 1173
imp 1174 89
imp 435 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 541 1180
imp 1181 89
imp 712 1182
imp 1183 89
imp 1012 308
all 1185
imp 1186 89
imp 298 1187
imp 1188 89
imp 1189 89
imp 290 1190
imp 1191 89
imp 1184 1192
imp 1172 1193
all 1194
all 1195
spec 920 5 1064
spec 1196 1 1197
spec 918 51 1198
spec 1160 59 1199
imp 569 926
all 1201
imp 569 937
all 1203
imp 1204 89
imp 97 1205
imp 1206 89
imp 1207 89
imp 1135 1208
imp 1209 89
imp 1202 1210
spec 947 5 1064
spec 1211 1 1212
mp 928 1213 1064
mp 945 1200 1214
* 51 59
+ 1216 0
= 1217 59
imp 1218 89
imp 1114 1219
imp 1220 89
= 69 0
imp 1109 1222
* 51 400
+ 1224 1
= 1225 400
imp 1226 89
imp 1118 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1114 1232
imp 1233 89
imp 1223 1234
imp 1235 89
imp 1124 1236
imp 1109 390
* 51 17
+ 1239 1
= 1240 360
imp 1241 89
imp 1118 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1114 1247
imp 1248 89
imp 1238 1249
imp 1250 89
imp 1151 1251
all 1252
* 285 137
= 401 1254
imp 1255 89
imp 399 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 395 1261
imp 1262 89
imp 391 1263
imp 1264 89
imp 908 1265
all 1266
all 1267
spec 444 59 1064
spec 1268 51 1269
spec 1253 59 1270
spec 1237 0 1271
spec 488 0 1064
mp 1114 1064 1273
+ 1119 0
= 1275 1
= 1 69
* 1 17
= 70 1278
spec 66 5 1064
spec 1279 1 1280
refl 59
law 1282
subst 1277 59 64 1281 1283
+ 64 0
add0 64
law 1286
+ 1 0
= 1275 1288
= 1119 1
* 51 64
spec 56 64 1064
= 1119 55
refl 1216
law 1294
subst 1293 59 64 1281 1295
subst 1290 1291 64 1292 1296
refl 1217
law 1298
subst 1289 1216 64 1297 1299
subst 1276 1285 64 1287 1300
subst 1276 64 59 1284 1301
mp 1218 1274 1302
intro 1303
mp 1221 1272 1304
mp 1131 1215 1305
intro 1306
gen 1307
gen 1308
mp 972 1108 1309
intro 1310
spec 97 5 1064
mp 932 1064 1312
spec 97 1 1064
mp 97 1064 1314
spec 923 1 1064
spec 922 51 1316
spec 1071 1 1064
mp 565 1318 1064
mp 270 1319 1064
mp 925 1317 1320
intro 1321
intro 1322
gen 1323
mp 939 1315 1324
intro 1325
mp 942 1313 1326
intro 1327
intro 1328
gen 1329
gen 1330
mp 948 1311 1331
intro 1332
spec 92 5 1064
subst 298 5 1 1064 1334
intro 1335
gen 1336
gen 1337
mp 924 1333 1338
intro 1339
imp 390 89
mp 901 1064 1064
intro 1342
intro 1343
mp 903 1064 1344
intro 1345
dne 1346
mp 895 1064 1064
intro 1348
intro 1349
mp 900 1347 1350
intro 1351
dne 1352
spec 1005 1 1064
= 122 203
imp 1355 89
all 1356
spec 208 17 1064
mp 811 1358 1064
= 618 17
* 618 203
= 1361 230
* 825 17
* 1363 203
* 122 203
= 1364 1365
= 1363 122
imp 1366 1367
* 1038 122
* 1369 203
= 1370 231
= 1369 5
imp 1371 1372
all 1373
spec 239 618 1064
spec 1374 17 1375
spec 1368 1 1376
* 1363 1
= 1378 280
* 1363 137
= 1380 1
* 285 158
* 825 156
= 1383 1
* 825 285
= 1385 1
* 1 137
= 275 1387
spec 66 122 1064
spec 1388 17 1389
= 1 360
imp 747 389
+ 360 1
= 1393 1385
imp 1394 89
imp 369 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 753 1400
imp 1401 89
imp 1392 1402
imp 1403 89
= 275 1385
imp 1405 89
all 1406
imp 1407 89
* 1038 825
= 286 1409
imp 1410 89
all 1411
imp 1412 89
= 137 0
imp 1414 201
= 241 285
imp 1416 89
all 1417
imp 1418 89
= 7 825
imp 1420 89
all 1421
imp 1422 89
+ 618 1
= 1424 1409
imp 1425 89
imp 1423 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1419 1431
imp 1432 89
imp 1415 1433
imp 1434 89
imp 1435 1405
imp 1413 1436
= 285 0
imp 1438 201
= 241 825
imp 1440 89
all 1441
imp 1442 89
= 7 1038
imp 1444 89
all 1445
imp 1446 89
* 825 5
+ 1448 1
= 1449 17
imp 1450 89
imp 1447 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1443 1456
imp 1457 89
imp 1439 1458
imp 1459 89
imp 1460 287
imp 1037 1461
all 1462
spec 460 122 1064
spec 1463 1254 1464
spec 1437 17 1465
= 275 825
imp 1467 89
all 1468
imp 1469 89
= 286 1038
imp 1471 89
all 1472
imp 1473 89
* 1038 5
= 286 1475
imp 1476 89
all 1477
imp 1478 89
imp 1474 1479
= 1008 69
imp 1481 89
all 1482
imp 1483 89
imp 1037 1484
all 1485
spec 468 122 1064
spec 1486 285 1487
spec 1480 137 1488
= 275 285
imp 1490 89
all 1491
imp 1492 89
= 59 1038
imp 1494 89
all 1495
imp 1496 89
imp 829 688
imp 1497 1498
all 1499
imp 1500 89
imp 1493 1501
imp 1502 89
imp 1503 89
imp 1470 1504
mp 1470 1064 1064
intro 1506
intro 1507
mp 1505 1064 1508
intro 1509
dne 1510
mp 1470 1489 1511
mp 1408 1466 1512
mp 1404 1513 1064
refl 400
law 1515
subst 1391 400 1254 1514 1516
subst 1386 400 849 1390 1517
= 1383 1008
refl 1382
law 1520
subst 1519 158 137 1064 1521
subst 1384 1254 849 1518 1522
* 122 285
* 5 1524
= 1 1383
* 5 122
* 285 1527
* 825 844
= 1529 1
* 5 1173
* 825 137
* 17 1532
= 1533 70
* 1 825
= 1008 1535
spec 66 285 1064
spec 1536 122 1537
refl 1531
law 1539
subst 1534 1173 1524 1538 1540
* 5 285
* 1542 122
* 17 825
* 1544 1
* 17 1008
= 1545 1546
* 158 1
* 122 59
= 1548 1549
all 1550
spec 86 5 1064
spec 1551 285 1552
spec 1547 122 1553
* 618 122
= 1380 1387
spec 1536 5 1537
refl 1555
law 1558
subst 1556 618 1542 1557 1559
= 1 1380
* 825 70
= 1378 1562
* 1475 1
* 1038 59
= 1564 1565
all 1566
spec 86 285 1064
spec 1567 5 1568
spec 1563 122 1569
subst 1561 1555 1528 1570 1559
subst 1530 1555 1543 1560 1571
subst 1530 1543 1531 1554 1572
subst 1530 1531 1525 1541 1573
spec 1388 5 1389
subst 1519 158 1527 1575 1521
subst 1384 1528 1525 1574 1576
subst 1526 1382 1525 1577 1521
* 1544 137
= 1579 1
subst 1580 1531 1525 1541 1554
subst 1381 1543 1525 1581 1560
subst 1381 1525 1382 1578 1582
subst 1381 1382 849 1523 1583
subst 1379 122 203 1064 1584
mp 1362 1377 1585
mp 1360 1064 1586
intro 1587
gen 1588
mp 1357 1359 1589
intro 1590
dne 1591
mp 291 1354 1592
intro 1593
mp 1007 1064 1594
intro 1595
gen 1596
mp 894 1353 1597
intro 1598
dne 1599
mp 294 1064 1600
mp 891 1064 1064
intro 1602
intro 1603
mp 903 1064 1604
intro 1605
dne 1606
spec 277 1 1064
= 370 17
* 370 203
= 1610 230
* 1083 203
= 1612 1365
= 1083 122
imp 1613 1614
* 825 122
* 1616 203
= 1617 231
= 1616 5
imp 1618 1619
all 1620
spec 239 370 1064
spec 1621 17 1622
spec 1615 1 1623
= 1084 280
* 1083 137
= 1626 1
* 158 137
* 156 285
= 1629 1
* 1 285
= 1629 1631
refl 1628
law 1633
subst 1632 158 285 1064 1634
subst 1630 1254 849 1518 1635
* 122 137
* 5 1637
= 1 1629
* 1527 137
* 844 1
* 17 275
= 1641 1642
spec 1551 122 1552
spec 1643 137 1644
subst 1632 158 1527 1575 1634
subst 1630 1640 1638 1645 1646
subst 1639 1628 1638 1647 1634
* 5 137
* 1649 122
* 839 137
= 1651 1
* 5 360
* 17 1254
= 1654 70
= 286 1631
spec 66 137 1064
spec 1656 122 1657
refl 1653
law 1659
subst 1655 360 1637 1658 1660
* 839 1
* 17 286
= 1662 1663
spec 1551 137 1552
spec 1664 122 1665
subst 1652 1653 1638 1661 1666
= 1626 1387
spec 1656 5 1657
* 370 122
refl 1670
law 1671
subst 1668 370 1649 1669 1672
subst 1627 1650 1638 1667 1673
subst 1627 1638 1628 1648 1674
subst 1627 1628 849 1636 1675
subst 1625 122 203 1064 1676
mp 1611 1624 1677
mp 1609 1064 1678
intro 1679
gen 1680
mp 1357 1359 1681
intro 1682
dne 1683
mp 295 1608 1684
intro 1685
mp 279 1064 1686
intro 1687
gen 1688
mp 890 1607 1689
intro 1690
dne 1691
mp 298 1064 1692
= 286 1649
imp 1694 89
all 1695
= 286 1542
imp 1697 89
all 1698
imp 1699 89
* 5 825
= 286 1701
imp 1702 89
all 1703
imp 1704 89
imp 1505 89
= 286 825
imp 1707 89
all 1708
imp 1709 89
v n8
= 59 1711
imp 1712 89
all 1713
imp 1714 89
imp 1497 829
imp 1715 1716
all 1717
imp 1718 89
imp 1710 1719
imp 1720 89
imp 1721 89
imp 1474 1722
imp 1723 89
* 17 1038
= 59 1725
imp 1726 89
all 1727
imp 1728 89
= 59 1544
imp 1730 89
all 1731
imp 1732 89
imp 1733 843
imp 1729 1734
imp 1724 1735
= 1008 1711
imp 1737 89
all 1738
imp 1739 89
= 1008 1038
imp 1741 89
all 1742
imp 1743 89
v n9
= 59 1745
imp 1746 89
all 1747
imp 1748 89
imp 1715 1497
imp 1749 1750
all 1751
imp 1752 89
imp 1744 1753
imp 1754 89
imp 1755 89
imp 1740 1756
imp 1757 89
* 17 1711
= 59 1759
imp 1760 89
all 1761
imp 1762 89
imp 1729 1733
imp 1763 1764
imp 1758 1765
all 1766
= 280 1745
imp 1768 89
all 1769
imp 1770 89
= 280 1711
imp 1772 89
all 1773
imp 1774 89
v n10
= 59 1776
imp 1777 89
all 1778
imp 1779 89
imp 1749 569
imp 1780 1781
all 1782
imp 1783 89
imp 1775 1784
imp 1785 89
imp 1786 89
imp 1771 1787
imp 1788 89
* 17 1745
= 59 1790
imp 1791 89
all 1792
imp 1793 89
imp 1763 853
imp 1794 1795
imp 1789 1796
all 1797
all 1798
= 280 1776
imp 1800 89
all 1801
imp 1802 89
v n11
= 59 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 830
all 1809
imp 1810 89
imp 824 1811
imp 1812 89
imp 1813 89
imp 1803 1814
imp 1815 89
* 17 1776
= 59 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 854
imp 1816 1822
all 1823
all 1824
all 1825
spec 860 285 1064
spec 1826 137 1827
spec 1799 122 1828
spec 1767 1 1829
spec 1736 137 1830
mp 1706 1831 1064
spec 1536 1 1537
= 1 1448
refl 286
law 1835
subst 1834 286 5 1064 1836
subst 377 286 1631 1833 1837
subst 1012 5 1631 1838 1064
mp 1705 1832 1839
spec 1698 1 1064
spec 1656 1 1657
mp 1388 1841 1842
intro 1843
mp 1700 1840 1844
spec 673 1 1064
= 285 203
imp 1847 89
all 1848
imp 1414 89
spec 208 137 1064
mp 1850 1851 1064
= 370 122
= 1610 1365
* 137 203
= 1612 1855
= 1083 137
imp 1856 1857
spec 1621 122 1622
spec 1858 1 1859
= 1084 275
* 1083 825
= 1862 1
* 1254 5
* 1385 17
= 1865 1
* 1409 5
* 1711 1038
* 1868 17
= 1869 1
* 1038 1448
* 1038 17
* 1711 1872
= 1873 1
* 1038 839
* 122 825
* 1711 1876
= 1877 1
* 1872 285
* 1711 122
* 1880 825
= 1881 1535
refl 1879
law 1883
subst 1882 1872 122 1064 1884
* 285 1038
* 17 1886
= 1 1881
= 1881 1
* 1725 285
* 122 1711
* 1891 825
= 1892 1
* 1038 285
* 17 1894
* 1711 825
* 122 1896
= 1897 280
* 1711 1
* 1 1711
= 1899 1900
spec 66 1038 1064
spec 1901 285 1902
refl 1895
law 1904
subst 1898 1894 1886 1903 1905
* 1891 1
* 122 1899
= 1907 1908
* 370 1
* 137 59
= 1910 1911
all 1912
spec 86 17 1064
spec 1913 1038 1914
spec 1909 285 1915
subst 1893 1895 1887 1906 1916
spec 1901 17 1902
subst 1882 1872 1725 1918 1884
subst 1889 1890 1887 1917 1919
subst 1888 1879 1887 1920 1884
* 1880 1
* 1711 280
= 1922 1923
* 1745 5
* 1925 1
* 1745 59
= 1926 1927
all 1928
spec 86 1038 1064
spec 1929 17 1930
spec 1924 285 1931
subst 1888 1879 1875 1932 1884
subst 1878 1879 1890 1919 1933
subst 1878 1890 1895 1916 1934
subst 1878 1895 1887 1906 1935
subst 1878 1887 1879 1921 1936
subst 1878 1879 1524 1885 1937
= 1873 1899
refl 1871
law 1940
subst 1939 1448 839 1064 1941
subst 1874 1875 1524 1938 1942
* 825 1038
* 5 1944
= 1 1873
* 1038 1701
* 1711 1725
= 1948 1
* 5 1409
* 17 1868
= 1951 70
spec 1901 825 1902
refl 1950
law 1954
subst 1952 1409 1944 1953 1955
* 5 1038
* 1957 825
* 1759 1
* 17 1899
= 1959 1960
spec 1551 1038 1552
spec 1961 825 1962
* 1475 825
* 1711 17
* 1965 1038
* 1 1038
= 1966 1967
spec 1901 5 1902
refl 1964
law 1970
subst 1968 1475 1957 1969 1971
= 1 1966
* 1965 1
* 1711 70
= 1974 1975
spec 1929 5 1930
spec 1976 825 1977
subst 1973 1964 1947 1978 1971
subst 1949 1964 1958 1972 1979
subst 1949 1958 1950 1963 1980
subst 1949 1950 1945 1956 1981
= 1039 1967
spec 66 825 1064
spec 1983 5 1984
subst 1939 1448 1701 1985 1941
subst 1874 1947 1945 1982 1986
subst 1946 1871 1945 1987 1941
* 1944 5
* 1038 1711
* 1990 17
= 1991 1
* 825 1957
* 1038 1759
= 1994 1
* 1701 1038
* 1725 1
* 17 1039
= 1997 1998
spec 1551 825 1552
spec 1999 1038 2000
* 1448 1038
* 1872 1711
= 2003 1900
refl 2002
law 2005
subst 2004 1448 1701 1985 2006
= 1 2003
* 1872 1
* 1038 70
= 2009 2010
* 1711 5
* 2012 1
* 1711 59
= 2013 2014
all 2015
spec 86 825 1064
spec 2016 5 2017
spec 2011 1038 2018
subst 2008 2002 1993 2019 2006
subst 1995 2002 1996 2007 2020
subst 1995 1996 1945 2001 2021
* 825 1475
* 1038 1965
= 2024 1039
refl 2023
law 2026
subst 2025 1475 1957 1969 2027
* 1990 1
* 1038 1899
= 2029 2030
spec 2016 1038 2017
spec 2031 5 2032
subst 1992 2023 1993 2028 2033
subst 1992 1993 1945 2022 2034
= 1869 1278
refl 1867
law 2037
subst 2036 1409 1944 1953 2038
subst 1870 1989 1945 2035 2039
subst 1870 1945 1871 1988 2040
subst 1870 1871 1524 1943 2041
= 1865 1278
imp 1438 1414
+ 1385 1
= 2045 1868
imp 2046 89
imp 1447 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1443 2052
imp 2053 89
imp 2044 2054
imp 2055 89
= 1008 1868
imp 2057 89
all 2058
imp 2059 89
* 1745 1711
= 1039 2061
imp 2062 89
all 2063
imp 2064 89
= 825 0
imp 2066 201
= 241 1038
imp 2068 89
all 2069
imp 2070 89
= 7 1711
imp 2072 89
all 2073
imp 2074 89
+ 1475 1
= 2076 2061
imp 2077 89
imp 2075 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2071 2083
imp 2084 89
imp 2067 2085
imp 2086 89
imp 2087 2057
imp 2065 2088
= 1899 17
imp 2090 89
all 2091
imp 2092 89
= 1038 0
imp 2094 201
= 241 1711
imp 2096 89
all 2097
imp 2098 89
= 7 1745
imp 2100 89
all 2101
imp 2102 89
+ 2012 1
= 2104 17
imp 2105 89
imp 2103 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2099 2111
imp 2112 89
imp 2095 2113
imp 2114 89
imp 2115 1040
imp 2093 2116
all 2117
spec 460 285 1064
spec 2118 1409 2119
spec 2089 137 2120
= 1039 1745
imp 2122 89
all 2123
imp 2124 89
= 1039 1925
imp 2126 89
all 2127
imp 2128 89
imp 2125 2129
= 1899 69
imp 2131 89
all 2132
imp 2133 89
imp 2093 2134
all 2135
spec 468 285 1064
spec 2136 1038 2137
spec 2130 825 2138
mp 1740 1064 1064
intro 2140
intro 2141
mp 1757 1064 2142
intro 2143
dne 2144
mp 1740 2139 2145
mp 2060 2121 2146
mp 2056 2147 1064
refl 1864
law 2149
subst 2043 1254 1409 2148 2150
subst 1866 1867 1524 2042 2151
* 137 285
* 5 2153
= 1 1865
* 2153 5
* 285 825
* 2157 17
= 2158 1
* 137 1542
* 285 1544
= 2161 1
* 1649 285
spec 1664 285 1665
* 370 285
= 1862 1535
refl 2165
law 2167
subst 2166 370 1649 1669 2168
= 1 1862
* 285 70
= 1084 2171
* 1448 1
* 825 59
= 2173 2174
all 2175
spec 86 137 1064
spec 2176 5 2177
spec 2172 285 2178
subst 2170 2165 2160 2179 2168
subst 2162 2165 2163 2169 2180
subst 2162 2163 2154 2164 2181
* 137 618
* 285 1363
= 2184 286
refl 2183
law 2186
subst 2185 618 1542 1557 2187
* 2157 1
* 285 1008
= 2189 2190
spec 2176 285 2177
spec 2191 5 2192
subst 2159 2183 2160 2188 2193
subst 2159 2160 2154 2182 2194
spec 1536 137 1537
subst 2043 1254 2153 2196 2150
subst 1866 2156 2154 2195 2197
subst 2155 1864 2154 2198 2150
subst 1863 2163 2154 2164 2169
subst 1863 2154 1864 2199 2200
subst 1863 1864 1524 2152 2201
subst 1861 285 203 1064 2202
mp 1854 1860 2203
mp 1853 1064 2204
intro 2205
gen 2206
mp 1849 1852 2207
intro 2208
dne 2209
mp 281 1846 2210
intro 2211
mp 675 1064 2212
intro 2213
gen 2214
mp 1696 1845 2215
intro 2216
dne 2217
mp 284 1064 2218
intro 2219
gen 2220
mp 289 1064 2221
intro 2222
dne 2223
intro 2224
intro 2225
gen 2226
mp 310 1693 2227
intro 2228
mp 313 1601 2229
intro 2230
mp 316 1064 2231
intro 2232
= 1 5
= 873 360
imp 2235 89
imp 871 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 867 2241
imp 2242 89
imp 863 2243
imp 2244 89
= 873 1254
imp 2246 89
imp 871 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 867 2252
imp 2253 89
imp 863 2254
imp 2255 89
imp 2256 201
spec 886 400 1064
spec 2257 1 2258
imp 201 390
* 5 17
+ 2261 1
= 2262 1254
imp 2263 89
imp 328 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 245 2269
imp 2270 89
imp 2260 2271
imp 2272 89
subst 2273 5 0 1064 1064
mp 2245 2259 2274
refl 1
law 2276
subst 2234 1 0 2275 2277
= 280 0
imp 2279 89
all 2280
imp 2281 89
imp 294 264
imp 290 2283
all 2284
imp 2285 89
imp 2282 2286
imp 2287 89
= 275 0
imp 2289 89
all 2290
imp 2291 89
spec 102 122 1064
mp 2292 1064 2293
spec 102 17 1064
mp 2282 1064 2295
imp 1012 294
imp 1470 2297
imp 256 290
imp 1007 2299
all 2300
spec 800 17 1064
spec 2301 137 2302
spec 2298 1 2303
mp 820 1064 1064
intro 2305
intro 2306
mp 837 1064 2307
intro 2308
dne 2309
mp 820 2304 2310
mp 290 2311 1064
subst 270 17 0 1064 2312
intro 2313
intro 2314
gen 2315
mp 2285 2296 2316
intro 2317
mp 2288 2294 2318
intro 2319
subst 1030 0 1 2278 2320
mp 316 1064 2321
intro 2322
mp 1341 2233 2323
intro 2324
dne 2325
intro 2326
intro 2327
gen 2328
gen 2329
gen 2330
gen 2331
mp 921 1340 2332
intro 2333
mp 863 1064 1064
intro 2335
intro 2336
mp 883 1064 2337
intro 2338
dne 2339
refl 0
law 2341
mp 862 2340 2342
intro 2343
gen 2344
gen 2345
mp 887 2334 2346
intro 2347
= 59 1876
imp 2349 89
all 2350
imp 2351 89
= 59 1524
imp 2353 89
all 2354
imp 2355 89
* 137 1038
= 59 2357
imp 2358 89
all 2359
imp 2360 89
* 137 825
= 59 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 270
imp 2361 2367
all 2368
imp 2369 89
imp 2356 2370
imp 2371 89
imp 2372 89
imp 2352 2373
imp 2374 89
imp 2375 89
all 2376
* 285 1711
= 59 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 570
all 2383
imp 2384 89
imp 270 2385
imp 2386 89
imp 2387 89
imp 2361 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
spec 795 1649 1064
spec 2393 1527 2394
= 70 1637
imp 2396 89
all 2397
imp 2398 89
= 280 1524
imp 2400 89
all 2401
imp 2402 89
= 280 1876
imp 2404 89
all 2405
imp 2406 89
mp 2372 1064 1064
intro 2408
intro 2409
mp 2374 1064 2410
intro 2411
dne 2412
mp 2369 1064 1064
intro 2414
intro 2415
mp 2371 2413 2416
intro 2417
dne 2418
spec 2368 17 2419
= 839 839
spec 2405 285 1064
refl 839
law 2423
mp 2421 2422 2424
intro 2425
mp 2407 2420 2426
= 844 844
spec 2401 137 1064
refl 844
law 2430
mp 2428 2429 2431
intro 2432
mp 2403 2427 2433
= 280 2153
imp 2435 89
all 2436
imp 2437 89
= 70 2153
imp 2439 89
all 2440
imp 2441 89
imp 298 294
imp 675 2443
spec 2301 5 2302
spec 2444 1637 2445
= 280 2362
imp 2447 89
all 2448
imp 2449 89
= 280 2357
imp 2451 89
all 2452
imp 2453 89
= 59 1886
imp 2455 89
all 2456
imp 2457 89
imp 2458 565
imp 2382 2459
= 70 2362
imp 2461 89
all 2462
imp 2463 89
all 2460
imp 2465 89
imp 2464 2466
= 70 2357
imp 2468 89
all 2469
imp 2470 89
imp 2467 89
imp 2472 89
imp 2471 2473
mp 2472 1064 1064
intro 2475
intro 2476
mp 2474 1064 2477
intro 2478
dne 2479
mp 2465 1064 1064
intro 2481
intro 2482
mp 2467 2480 2483
intro 2484
dne 2485
spec 2460 17 2486
mp 2454 2487 1064
mp 2450 2488 1064
mp 284 2446 2489
= 59 2157
imp 2491 89
all 2492
imp 2493 89
= 1084 618
imp 2495 89
all 2496
imp 2497 89
imp 256 2498
= 1378 1448
imp 2500 89
all 2501
imp 2502 89
imp 256 2503
all 2504
spec 809 122 1064
spec 2505 1 2506
spec 2499 137 2507
mp 1721 1064 1064
intro 2509
intro 2510
mp 1723 1064 2511
intro 2512
dne 2513
mp 1718 1064 1064
intro 2515
intro 2516
mp 1720 2514 2517
intro 2518
dne 2519
spec 1717 1 2520
= 1910 2357
imp 2522 89
all 2523
imp 2524 89
imp 747 89
imp 2498 256
imp 1850 2527
imp 1438 89
imp 2503 256
imp 2529 2530
all 2531
spec 815 122 1064
spec 2532 1 2533
spec 2528 825 2534
mp 2526 2535 1064
= 1 370
refl 280
law 2538
subst 2537 280 5 1064 2539
mp 2471 1064 1064
intro 2541
intro 2542
mp 2474 1064 2543
intro 2544
dne 2545
subst 2382 5 280 2540 2546
mp 2525 2536 2547
mp 1497 2521 2548
= 1910 2362
imp 2550 89
all 2551
imp 2552 89
spec 2528 285 2534
mp 2526 2554 1064
mp 2464 1064 1064
intro 2556
intro 2557
mp 2467 2480 2558
intro 2559
dne 2560
subst 2458 5 280 2540 2561
mp 2553 2555 2562
mp 829 2549 2563
mp 688 2508 2564
subst 2494 280 5 1064 2565
mp 2442 2490 2566
mp 2438 1064 2567
intro 2568
gen 2569
mp 297 2434 2570
intro 2571
dne 2572
mp 2399 1064 2573
intro 2574
gen 2575
mp 2377 2395 2576
intro 2577
dne 2578
mp 853 1064 2579
intro 2580
= 1 849
* 1 122
= 2583 0
refl 5
law 2585
subst 536 5 0 1064 2586
spec 49 17 1064
subst 2584 0 5 2587 2588
refl 2261
law 2590
subst 2582 2261 0 2589 2591
spec 102 1 1064
subst 256 0 2261 2592 2593
mp 853 1064 2594
intro 2595
mp 1341 2581 2596
intro 2597
dne 2598
intro 2599
intro 2600
intro 2601
gen 2602
gen 2603
gen 2604
gen 2605
gen 2606
mp 861 2348 2607
intro 2608
spec 282 1 1064
= 137 203
imp 2611 89
all 2612
spec 208 122 1064
mp 2526 2614 1064
= 158 17
* 158 203
= 2617 230
* 156 203
= 2619 1365
= 156 122
imp 2620 2621
* 1173 203
= 2623 231
= 1173 5
imp 2624 2625
all 2626
spec 239 158 1064
spec 2627 17 2628
spec 2622 1 2629
* 156 1
= 2631 280
* 360 5
* 1254 17
= 2634 1
spec 1656 17 1657
subst 2635 156 844 2636 1064
= 1 2634
* 1637 5
* 2153 17
= 2640 1
* 122 1649
* 137 839
= 2643 1
* 137 70
= 2631 2645
* 618 1
* 285 59
= 2647 2648
all 2649
spec 86 122 1064
spec 2650 5 2651
spec 2646 137 2652
subst 1639 1628 2642 2653 1634
subst 2644 1628 1640 1646 2654
subst 2644 1640 1638 1645 2655
* 122 370
* 137 1083
= 2658 275
refl 2657
law 2660
subst 2659 370 1649 1669 2661
* 2153 1
* 137 286
= 2663 2664
spec 2650 137 2651
spec 2665 5 2666
subst 2641 2657 2642 2662 2667
subst 2641 2642 1638 2656 2668
= 2634 1278
refl 2633
law 2671
subst 2670 360 1637 1658 2672
subst 2635 2639 1638 2669 2673
subst 2638 2633 1638 2674 2672
subst 1630 1638 2633 2675 1647
subst 1630 2633 844 2637 2676
subst 2632 137 203 1064 2677
mp 2618 2630 2678
mp 2616 1064 2679
intro 2680
gen 2681
mp 2613 2615 2682
intro 2683
dne 2684
mp 253 2610 2685
intro 2686
mp 284 1064 2687
intro 2688
gen 2689
mp 805 1064 2690
intro 2691
dne 2692
intro 2693
intro 2694
gen 2695
gen 2696
gen 2697
mp 816 2609 2698
intro 2699
= 981 156
imp 2701 89
all 2702
imp 2703 89
spec 2702 1 1064
= 2633 1
* 122 70
* 137 158
= 2708 275
refl 2707
law 2710
subst 2709 70 5 1064 2711
* 1 849
= 1 2708
= 2708 1
* 122 1278
* 137 1527
= 2717 1
* 1 400
= 1653 59
refl 2719
law 2721
subst 2720 400 849 1390 2722
* 2583 17
* 1649 1
* 5 275
= 2725 2726
spec 86 1 1064
spec 85 122 2728
spec 2727 17 2729
* 280 17
= 1670 2583
spec 1388 1 1389
refl 2731
law 2734
subst 2732 280 2583 2733 2735
= 1 1670
spec 2650 1 2651
spec 1912 17 2738
subst 2737 2731 2716 2739 2735
subst 2718 2731 2724 2736 2740
subst 2718 2724 2719 2730 2741
subst 2718 2719 2713 2723 2742
= 280 2583
spec 66 17 1064
spec 2744 1 2745
subst 2709 70 1278 2746 2711
subst 2715 2716 2713 2743 2747
subst 2714 2707 2713 2748 2711
* 849 1
= 2639 1
* 17 2583
= 2642 1
* 1278 122
* 1527 1
* 5 280
= 2755 2756
spec 85 17 2728
spec 2757 122 2758
* 70 122
= 1628 1387
refl 2760
law 2762
subst 2761 70 1278 2746 2763
= 1 1628
spec 1913 1 1914
spec 1550 122 2766
subst 2765 2760 2752 2767 2763
subst 2753 2760 2754 2764 2768
subst 2753 2754 2713 2759 2769
* 17 280
= 2657 280
refl 2771
law 2773
subst 2772 280 2583 2733 2774
* 1637 1
* 122 275
= 2776 2777
spec 1913 122 1914
spec 2778 1 2779
subst 2751 2771 2752 2775 2780
subst 2751 2752 2713 2770 2781
= 2633 64
refl 802
law 2784
subst 2783 400 849 1390 2785
subst 2706 2750 2713 2782 2786
subst 2706 2713 2707 2749 2787
subst 2706 2707 158 2712 2788
mp 803 2705 2789
intro 2790
mp 2704 1064 2791
intro 2792
gen 2793
mp 255 1064 2794
intro 2795
dne 2796
intro 2797
gen 2798
gen 2799
gen 2800
mp 810 2700 2801
intro 2802
= 286 122
imp 2804 89
all 2805
imp 2806 89
= 1911 17
spec 2805 59 1064
* 285 69
= 2810 1
* 1083 5
= 2812 1
= 2812 64
refl 1910
law 2815
subst 2814 370 122 1064 2816
subst 2813 280 17 1064 2817
= 1 2812
spec 2172 1 2178
subst 2819 1910 1911 2820 2816
subst 2811 1910 17 2818 2821
mp 2808 2809 2822
intro 2823
mp 2807 1064 2824
intro 2825
gen 2826
mp 283 1064 2827
intro 2828
dne 2829
mp 279 1064 2830
intro 2831
gen 2832
mp 283 1064 2833
intro 2834
dne 2835
intro 2836
intro 2837
gen 2838
gen 2839
gen 2840
mp 801 2803 2841
intro 2842
= 25 17
imp 2844 89
all 2845
imp 2846 89
= 123 122
imp 2848 89
all 2849
imp 2850 89
imp 688 570
all 2852
imp 2853 89
imp 270 2854
imp 2855 89
imp 2856 89
imp 569 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2851 2862
= 25 137
imp 2864 89
all 2865
imp 2866 89
imp 2867 790
all 2868
spec 793 5 1064
spec 2869 5 2870
spec 2863 1 2871
spec 107 5 1064
mp 2847 2872 2873
gen 2874
gen 2875
mp 796 2843 2876
intro 2877
= 25 354
imp 2879 89
all 2880
imp 2881 89
imp 2882 790
all 2883
all 2884
imp 793 2885
all 2886
= 25 0
imp 2888 89
all 2889
imp 2890 89
imp 2891 790
all 2892
all 2893
ind 793
imp 565 475
all 2896
imp 2897 89
imp 92 2898
imp 2899 89
imp 2900 89
imp 270 2901
imp 2902 89
spec 788 1 1064
= 70 17
imp 2905 89
all 2906
imp 2907 89
imp 565 565
imp 270 2909
all 2910
imp 2911 89
imp 2908 2912
imp 2913 89
imp 2914 89
imp 256 2915
imp 2916 89
spec 473 5 1064
mp 2891 2918 1064
subst 536 5 0 2919 2586
spec 483 1 1064
subst 2917 0 5 2920 2921
mp 2903 2904 2922
intro 2923
intro 2924
gen 2925
gen 2926
mp 2894 2895 2927
imp 389 2234
= 519 17
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 435 2934
imp 2935 89
imp 395 2936
imp 2937 89
imp 2929 2938
imp 2939 89
imp 2940 89
all 2941
spec 557 1 1064
spec 556 5 2943
imp 777 89
all 2945
imp 2946 89
imp 705 89
all 2948
= 8 137
imp 2950 89
all 2951
imp 2952 89
= 25 285
imp 2954 89
all 2955
imp 2956 89
imp 2957 790
= 25 825
imp 2959 89
all 2960
imp 2961 89
imp 2962 790
all 2963
spec 2964 1 1064
spec 2958 17 2965
= 7 332
imp 2967 89
all 2968
imp 2969 89
spec 560 1 1064
spec 559 122 2971
= 123 332
imp 2973 89
all 2974
imp 2975 89
= 138 5
imp 2977 89
all 2978
imp 2979 89
imp 2980 196
imp 757 2981
= 355 17
imp 2983 89
all 2984
imp 2985 89
= 355 5
imp 2987 89
all 2988
imp 2989 89
imp 118 2990
imp 2986 2991
all 2992
spec 135 203 1064
spec 2993 17 2994
spec 2982 354 2995
mp 2937 1064 1064
intro 2997
intro 2998
mp 2939 1064 2999
intro 3000
dne 3001
= 0 17
imp 3003 89
= 2 122
imp 3005 89
all 3006
imp 3007 89
= 0 1
imp 3009 89
imp 3010 245
imp 112 3011
spec 220 0 1064
spec 3012 17 3013
spec 112 17 1064
mp 3008 3014 3015
subst 201 0 17 1064 2342
mp 389 1064 3017
intro 3018
mp 3004 3016 3019
mp 395 3002 3020
mp 435 1064 1064
intro 3022
intro 3023
mp 2935 3021 3024
intro 3025
dne 3026
mp 435 2996 3027
mp 2976 3028 1064
mp 2970 2972 3029
mp 2953 2966 3030
imp 829 689
all 3032
imp 3033 89
imp 569 3034
imp 3035 89
imp 3036 89
imp 688 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
spec 3040 1 1064
= 17 122
imp 1414 3044
+ 286 122
= 3046 137
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 359 3051
imp 3052 89
imp 1419 3053
imp 3054 89
imp 3045 3055
imp 3056 89
imp 829 270
imp 569 3058
all 3059
imp 3060 89
imp 688 3061
imp 3062 89
imp 3063 89
imp 565 3064
imp 3065 89
imp 3066 3039
imp 3057 3067
= 5 137
imp 1438 3069
= 179 825
imp 3071 89
all 3072
imp 3073 89
+ 1008 17
= 3075 285
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3074 3080
imp 3081 89
imp 1443 3082
imp 3083 89
imp 3070 3084
imp 3085 89
imp 1497 270
imp 565 3087
all 3088
imp 3089 89
imp 829 3090
imp 3091 89
imp 3092 89
imp 270 3093
imp 3094 89
imp 1497 3058
all 3096
imp 3097 89
imp 688 3098
imp 3099 89
imp 3100 89
imp 829 3101
imp 3102 89
imp 3095 3103
imp 3086 3104
all 3105
imp 2066 748
= 179 1038
imp 3108 89
all 3109
imp 3110 89
+ 1039 17
= 3112 122
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3111 3117
imp 3118 89
imp 2071 3119
imp 3120 89
imp 3107 3121
imp 3122 89
imp 1715 270
imp 565 3124
all 3125
imp 3126 89
imp 1497 3127
imp 3128 89
imp 3129 89
imp 270 3130
imp 3131 89
imp 1715 579
all 3133
imp 3134 89
imp 565 3135
imp 3136 89
imp 3137 89
imp 1497 3138
imp 3139 89
imp 3132 3140
imp 3123 3141
all 3142
all 3143
spec 782 122 1064
spec 3144 17 3145
spec 3106 5 3146
spec 3068 1 3147
mp 769 3148 1064
mp 705 3149 1064
mp 777 3043 3150
intro 3151
mp 3042 1064 3152
intro 3153
gen 3154
mp 2949 3031 3155
intro 3156
dne 3157
mp 2947 1064 3158
intro 3159
gen 3160
mp 2942 2944 3161
intro 3162
dne 3163
mp 790 1064 3164
intro 3165
subst 2917 0 5 2587 2921
mp 2903 2904 3167
intro 3168
mp 790 1064 3169
intro 3170
mp 1341 3166 3171
intro 3172
dne 3173
intro 3174
gen 3175
gen 3176
intro 3177
gen 3178
mp 2887 2928 3179
mp 794 2878 3180
intro 3181
imp 688 3058
all 3183
imp 3184 89
imp 688 3185
imp 3186 89
imp 3187 89
imp 569 3188
imp 3189 89
imp 3190 3039
imp 829 570
all 3192
imp 3193 89
imp 270 3194
imp 3195 89
imp 3196 89
imp 688 3197
imp 3198 89
imp 565 3058
all 3200
imp 3201 89
imp 688 3202
imp 3203 89
imp 3204 89
imp 270 3205
imp 3206 89
imp 3199 3207
all 3208
spec 590 17 1064
spec 3209 122 3210
spec 3191 1 3211
+ 137 286
= 628 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
+ 137 1448
+ 285 1008
= 3221 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3066 3190
imp 3229 3230
+ 285 1475
+ 122 1039
= 3232 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 688 3087
all 3241
imp 3242 89
imp 829 3243
imp 3244 89
imp 3245 89
imp 569 3246
imp 3247 89
imp 3248 3095
imp 3240 3249
all 3250
+ 137 2012
+ 122 1899
= 3252 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 569 3124
all 3261
imp 3262 89
imp 1497 3263
imp 3264 89
imp 3265 89
imp 565 3266
imp 3267 89
imp 3268 3132
imp 3260 3269
all 3270
all 3271
spec 710 122 1064
spec 3272 5 3273
spec 3251 17 3274
spec 3231 1 3275
imp 1414 517
+ 286 5
= 3278 137
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 369 3283
imp 3284 89
imp 1419 3285
imp 3286 89
imp 3277 3287
imp 3288 89
+ 17 1448
= 3290 3222
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3289 3297
= 1 137
imp 390 3299
= 542 285
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 328 3305
imp 3306 89
imp 541 3307
imp 3308 89
imp 3300 3309
imp 3310 89
+ 825 280
= 606 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3311 3319
all 3320
spec 745 17 1064
spec 3321 122 3322
spec 3298 5 3323
mp 769 3324 1064
mp 3220 3276 3325
mp 705 3326 1064
mp 697 3212 3327
intro 3328
intro 3329
gen 3330
gen 3331
gen 3332
gen 3333
mp 783 3182 3334
intro 3335
imp 425 89
all 3337
= 436 285
imp 3339 89
imp 435 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 541 3345
imp 3346 89
imp 712 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
spec 720 17 1064
spec 3352 5 3353
+ 285 275
= 650 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
spec 3360 1 1064
+ 5 70
* 17 0
+ 122 3365
= 3364 3366
spec 737 0 1064
= 606 1
+ 158 17
= 3370 1
* 122 0
+ 137 3372
= 1 3373
= 3373 1
+ 122 0
add0 122
law 3377
= 3373 138
mul0 17
law 3380
refl 3366
law 3382
subst 3379 3365 0 3381 3383
subst 3375 3376 122 3378 3384
subst 3374 3366 122 3385 3383
= 5 122
imp 389 3387
= 179 122
imp 3389 89
all 3390
imp 3391 89
+ 280 17
= 3393 137
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3392 3398
imp 3399 89
imp 395 3400
imp 3401 89
imp 3388 3402
imp 3403 89
imp 747 390
= 157 285
imp 3406 89
imp 369 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 753 3412
imp 3413 89
imp 3405 3414
imp 3415 89
imp 747 3299
+ 275 5
= 3418 285
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 399 3423
imp 3424 89
imp 753 3425
imp 3426 89
imp 3417 3427
imp 3428 89
imp 3429 415
imp 3416 3430
imp 1414 390
+ 1083 1
= 3433 825
imp 3434 89
imp 1423 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 1419 3440
imp 3441 89
imp 3432 3442
imp 3443 89
= 1 285
imp 1414 3445
= 3278 825
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 369 3451
imp 3452 89
imp 1419 3453
imp 3454 89
imp 3446 3455
imp 3456 89
imp 3457 372
imp 3444 3458
all 3459
= 401 1038
imp 3461 89
imp 399 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 395 3467
imp 3468 89
imp 391 3469
imp 3470 89
= 1 825
imp 389 3472
= 519 1038
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 435 3478
imp 3479 89
imp 395 3480
imp 3481 89
imp 3473 3482
imp 3483 89
= 436 825
imp 3484 3485
imp 3471 3486
all 3487
all 3488
spec 733 122 1064
spec 3489 17 3490
spec 3460 1 3491
spec 3431 5 3492
mp 425 3493 1064
mp 3404 3494 1064
subst 3371 122 3366 3386 3495
+ 1278 5
= 1 3370
= 3370 42
refl 542
law 3500
subst 3499 70 1278 2746 3501
subst 3498 542 3497 3502 3501
+ 5 1278
= 25 42
spec 15 5 1064
spec 3505 1278 3506
= 606 25
refl 3364
law 3509
subst 3508 70 1278 2746 3510
subst 3369 3504 3497 3507 3511
subst 3369 3497 542 3503 3512
subst 3369 542 3366 3496 3513
mp 3367 3368 3514
intro 3515
mp 739 3363 3516
intro 3517
mp 3362 1064 3518
intro 3519
gen 3520
mp 3338 3354 3521
intro 3522
dne 3523
intro 3524
gen 3525
gen 3526
gen 3527
mp 746 3336 3528
intro 3529
= 1393 285
imp 3531 89
imp 369 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 753 3537
imp 3538 89
imp 1392 3539
imp 3540 89
imp 3429 405
imp 3541 3542
imp 753 3543
imp 3457 375
imp 3444 3545
imp 1419 3546
all 3547
imp 3485 89
imp 435 3549
imp 3550 89
imp 3484 3551
imp 3471 3552
imp 395 3553
all 3554
all 3555
spec 727 122 1064
spec 3556 17 3557
spec 3548 5 3558
spec 3544 1 3559
mp 395 3560 3020
mp 412 3561 1064
mp 530 3562 1064
mp 437 1064 1064
intro 3564
intro 3565
mp 439 3563 3566
intro 3567
dne 3568
mp 437 1064 3569
intro 3570
+ 400 5
= 3572 1
mp 518 1064 1064
intro 3574
intro 3575
mp 529 1064 3576
intro 3577
dne 3578
mp 389 3579 1064
spec 3 1 1064
= 3572 13
= 400 1
spec 49 5 1064
= 400 1278
refl 69
law 3586
subst 3585 17 0 1064 3587
subst 3583 872 0 3584 3588
refl 436
law 3590
subst 3582 69 0 3589 3591
subst 3573 2 1 3581 3592
subst 3573 1 122 3580 3593
mp 437 1064 3594
intro 3595
mp 811 3571 3596
intro 3597
dne 3598
intro 3599
intro 3600
gen 3601
gen 3602
gen 3603
gen 3604
mp 734 3530 3605
intro 3606
mp 409 1064 1064
intro 3608
intro 3609
mp 411 1064 3610
intro 3611
dne 3612
mp 395 3613 1064
= 3572 137
imp 3615 89
imp 757 3616
imp 3617 89
= 758 285
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 757 3623
imp 3624 89
imp 359 3620
imp 3626 89
+ 1254 1
= 3628 825
imp 3629 89
imp 1423 3630
imp 3631 89
= 122 1
imp 748 89
imp 3633 3634
= 179 285
imp 3636 89
all 3637
imp 3638 89
+ 360 5
= 3640 285
imp 3641 89
imp 3639 3642
imp 3643 89
= 355 825
imp 3645 89
all 3646
imp 3647 89
+ 1254 17
= 3649 825
imp 3650 89
imp 3648 3651
imp 3652 89
= 1424 825
imp 3654 89
imp 1423 3655
imp 3656 89
= 137 5
imp 3658 378
imp 3659 89
imp 3657 3660
imp 3653 3661
= 333 1038
imp 3663 89
all 3664
imp 3665 89
+ 1385 122
= 3667 1038
imp 3668 89
imp 3666 3669
imp 3670 89
= 1449 1038
imp 3672 89
imp 1447 3673
imp 3674 89
= 285 5
imp 3633 89
imp 3676 3677
imp 3678 89
imp 3675 3679
imp 3671 3680
all 3681
= 355 1711
imp 3683 89
all 3684
imp 3685 89
+ 1409 17
= 3687 1711
imp 3688 89
imp 3686 3689
imp 3690 89
= 2076 1711
imp 3692 89
imp 2075 3693
imp 3694 89
= 825 5
imp 3696 378
imp 3697 89
imp 3695 3698
imp 3691 3699
all 3700
all 3701
= 355 1745
imp 3703 89
all 3704
imp 3705 89
+ 1880 17
= 3707 1745
imp 3708 89
imp 3706 3709
imp 3710 89
= 2104 1745
imp 3712 89
imp 2103 3713
imp 3714 89
imp 3715 380
imp 3711 3716
all 3717
all 3718
all 3719
= 361 1776
imp 3721 89
imp 359 3722
imp 3723 89
= 371 1776
imp 3725 89
imp 369 3726
imp 3727 89
imp 3728 380
imp 3724 3729
all 3730
all 3731
all 3732
all 3733
spec 387 285 1064
spec 3734 137 3735
spec 3720 122 3736
spec 3702 5 3737
spec 3682 1 3738
spec 3662 17 3739
mp 3644 3740 1064
mp 3627 3741 1064
mp 748 1064 1064
intro 3743
intro 3744
mp 3635 3742 3745
intro 3746
dne 3747
subst 3632 5 17 3748 1064
intro 3749
mp 359 1064 1064
mp 3619 3751 1064
intro 3752
mp 3627 3750 3753
mp 365 1064 3754
intro 3755
gen 3756
mp 3621 1064 3757
intro 3758
dne 3759
intro 3760
mp 3622 1064 1064
intro 3762
intro 3763
mp 3624 1064 3764
intro 3765
dne 3766
mp 3622 3761 3767
intro 3768
mp 757 1064 1064
intro 3770
intro 3771
mp 3624 1064 3772
intro 3773
dne 3774
mp 757 3769 3775
intro 3776
imp 747 3069
imp 753 3625
imp 3779 89
imp 3778 3780
mp 3779 1064 1064
intro 3782
intro 3783
mp 3781 1064 3784
intro 3785
dne 3786
mp 753 3787 1064
mp 3625 3777 3788
intro 3789
mp 402 1064 1064
intro 3791
intro 3792
mp 404 1064 3793
intro 3794
dne 3795
mp 402 3790 3796
intro 3797
mp 399 1064 1064
intro 3799
intro 3800
mp 404 1064 3801
intro 3802
dne 3803
mp 399 3798 3804
intro 3805
mp 405 3806 1064
mp 3618 1064 3807
intro 3808
gen 3809
mp 407 3614 3810
intro 3811
dne 3812
intro 3813
intro 3814
intro 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 728 3607 3820
intro 3821
= 436 137
imp 3823 89
imp 435 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 245 3832
spec 515 5 1064
spec 3833 1 3834
spec 3012 1 3013
spec 112 1 1064
mp 112 3836 3837
subst 201 0 1 1064 2342
mp 201 1064 3839
intro 3840
mp 3010 3838 3841
mp 245 3835 3842
imp 3338 89
imp 747 201
imp 375 89
all 3846
imp 3847 89
imp 753 3848
imp 3849 89
imp 3845 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
spec 3853 5 1064
imp 405 3541
imp 375 3444
all 3858
imp 3551 3471
all 3860
all 3861
spec 444 122 1064
spec 3862 17 3863
spec 3859 5 3864
spec 3857 1 3865
mp 440 3866 1064
mp 412 3856 3867
intro 3868
mp 3855 1064 3869
intro 3870
gen 3871
mp 509 1064 3872
intro 3873
dne 3874
mp 3844 1064 3875
intro 3876
gen 3877
mp 512 3843 3878
intro 3879
dne 3880
mp 719 1064 3881
intro 3882
imp 201 862
* 5 0
+ 3885 1
= 3886 17
imp 3887 89
imp 328 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 245 3893
imp 3894 89
imp 3884 3895
imp 3896 89
spec 717 0 1064
intro 2342
mp 3884 1064 3899
imp 245 3010
spec 199 0 1064
spec 3901 1 3902
mp 245 3903 1064
subst 2234 1 0 1064 2277
mp 3009 3904 3905
intro 3906
dne 3907
intro 3908
mp 3894 3900 3909
intro 3910
mp 3897 3898 3911
intro 3912
mp 719 1064 3913
intro 3914
mp 202 3883 3915
intro 3916
dne 3917
gen 3918
gen 3919
mp 721 3822 3920
intro 3921
+ 122 69
+ 0 70
= 3923 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
spec 616 1 1064
spec 615 5 3932
+ 137 69
= 3934 3924
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
+ 137 70
= 3923 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
+ 137 158
+ 285 280
= 3950 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
+ 285 158
+ 17 280
= 3959 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
= 3950 3960
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3967 3974
imp 3958 3975
+ 285 370
= 3977 660
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
= 3977 651
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 658 3991
imp 3984 3992
all 3993
spec 648 1 1064
spec 647 5 3995
spec 3994 17 3996
spec 3976 0 3997
+ 122 70
= 3934 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
= 606 3951
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3967 4013
spec 670 1 1064
spec 669 17 4015
spec 4014 5 4016
+ 285 1448
+ 17 1008
= 4018 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 3967
imp 1164 4027
= 280 825
imp 4029 89
all 4030
imp 4031 89
+ 122 1475
+ 17 1039
= 4033 4034
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 658
imp 4032 4042
all 4043
spec 680 1 1064
spec 679 122 4045
spec 4044 17 4046
spec 4028 5 4047
mp 694 1064 1064
intro 4049
intro 4050
mp 696 1064 4051
intro 4052
dne 4053
mp 569 1064 1064
intro 4055
intro 4056
mp 693 4054 4057
intro 4058
dne 4059
mp 569 4048 4060
mp 627 4061 1064
mp 4006 4017 4062
mp 3949 3998 4063
spec 683 1 1064
spec 682 17 4065
mp 565 1064 1064
intro 4067
intro 4068
mp 696 1064 4069
intro 4070
dne 4071
mp 565 4066 4072
mp 3941 4064 4073
mp 3931 3933 4074
mp 270 1064 4075
mp 569 1064 4060
imp 829 565
imp 688 4078
all 4079
imp 4080 89
imp 1164 4081
imp 4082 89
imp 4083 89
imp 891 4084
mp 4083 1064 1064
intro 4086
intro 4087
mp 4085 1064 4088
intro 4089
dne 4090
mp 4080 1064 1064
intro 4092
intro 4093
mp 4082 4091 4094
intro 4095
dne 4096
spec 4079 1 4097
+ 285 69
= 4099 3924
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
spec 615 122 3932
= 4099 3942
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
+ 825 158
= 4115 3951
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
= 4115 3960
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 3967 4129
imp 4122 4130
+ 1038 370
= 4132 660
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
= 4132 651
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 658 4146
imp 4139 4147
all 4148
spec 647 122 3995
spec 4149 17 4150
spec 4131 0 4151
+ 285 70
= 3934 4153
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
spec 4014 122 4016
= 70 825
imp 4162 89
all 4163
imp 4164 89
= 3232 4034
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 3967
imp 4165 4173
= 280 1038
imp 4175 89
all 4176
imp 4177 89
+ 122 2012
+ 17 1899
= 4179 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 658
imp 4178 4188
all 4189
spec 679 137 4045
spec 4190 17 4191
spec 4174 122 4192
mp 688 4193 1064
+ 137 1008
= 4018 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
+ 825 1475
= 4203 4034
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
+ 17 1475
+ 825 1039
= 4211 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4210 4219
+ 17 2012
= 4221 3253
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4187 4228
all 4229
spec 670 137 1064
spec 4230 122 4231
spec 4220 17 4232
mp 4202 4233 1064
mp 3229 4194 4234
mp 4160 4161 4235
mp 4114 4152 4236
mp 565 4066 1064
mp 3941 4237 4238
mp 4106 4107 4239
mp 569 4098 4240
mp 688 4241 1064
intro 4242
intro 4243
gen 4244
mp 699 4077 4245
intro 4246
mp 702 4076 4247
intro 4248
intro 4249
intro 4250
gen 4251
gen 4252
gen 4253
gen 4254
mp 711 3922 4255
intro 4256
+ 0 275
= 650 4258
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
+ 17 3372
= 4266 607
imp 4267 89
all 4268
imp 4269 89
spec 4263 0 1064
+ 5 3365
= 4272 3924
spec 4268 1 1064
= 4266 1
= 158 1
+ 0 158
= 1 4277
= 4277 1
+ 0 1278
spec 3 1278 1064
= 4277 2
refl 3924
law 4283
subst 4282 70 1278 2746 4284
subst 4279 4280 1278 4281 4285
subst 4278 3924 1278 4286 4284
subst 4276 1278 3924 4287 2746
= 1 158
refl 70
law 4290
subst 4289 70 5 1064 4291
subst 377 70 3924 4288 4292
+ 5 0
add0 5
law 4295
= 4266 25
refl 4272
law 4298
subst 4297 3365 0 3381 4299
subst 4275 4294 5 4296 4300
subst 4275 5 3924 4293 4301
mp 4273 4274 4302
intro 4303
mp 4270 4271 4304
intro 4305
mp 4265 1064 4306
intro 4307
gen 4308
mp 255 1064 4309
intro 4310
dne 4311
intro 4312
gen 4313
gen 4314
mp 684 4257 4315
intro 4316
+ 122 1008
= 3221 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
+ 137 1039
= 3232 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
+ 825 2012
+ 285 1899
= 4334 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
* 1038 400
+ 285 4343
= 4344 4326
imp 4345 89
all 4346
imp 4347 89
spec 4340 69 1064
* 825 69
+ 137 4350
+ 122 1562
= 4351 4352
spec 4346 70 1064
= 4344 1
* 1363 5
+ 137 4356
* 1369 17
+ 285 4358
= 4359 1
+ 285 1363
= 4361 1
= 3221 1
+ 122 1378
* 1369 5
+ 137 4365
= 4366 1
* 1 1544
+ 4368 122
* 1038 158
+ 137 4370
= 1 4371
= 4371 1
+ 122 4368
+ 1 137
= 138 4375
spec 15 122 1064
spec 4376 4368 4377
= 4371 138
= 4370 1
* 825 1278
* 1038 1527
= 4382 1
* 1 1363
* 5 1369
= 4385 59
spec 1983 17 1984
refl 4384
law 4388
subst 4386 1363 1544 4387 4389
* 1535 17
* 1957 1
* 5 1039
= 4392 4393
spec 85 825 2728
spec 4394 17 4395
* 1008 17
* 1475 122
= 4398 2583
spec 1983 1 1984
refl 4397
law 4401
subst 4399 1008 1535 4400 4402
= 1 4398
spec 2016 1 2017
spec 1566 17 4405
subst 4404 4397 4381 4406 4402
subst 4383 4397 4391 4403 4407
subst 4383 4391 4384 4396 4408
subst 4383 4384 4368 4390 4409
= 4370 1039
refl 1562
law 4412
subst 4411 70 1278 2746 4413
subst 4380 4381 4368 4410 4414
refl 4352
law 4416
subst 4379 1562 4368 4415 4417
subst 4373 4374 4369 4378 4418
subst 4372 4352 4369 4419 4417
= 4366 138
= 4365 1
* 122 1038
* 4423 5
= 4424 1
* 17 1535
* 122 1957
= 4427 1
* 1278 825
spec 2757 825 2758
* 70 825
* 158 1038
= 4432 1967
refl 4431
law 4434
subst 4433 70 1278 2746 4435
= 1 4432
spec 1550 825 2766
subst 4437 4431 4426 4438 4435
subst 4428 4431 4429 4436 4439
subst 4428 4429 4368 4430 4440
* 122 1475
= 4442 280
refl 1546
law 4444
subst 4443 1008 1535 4400 4445
* 4423 1
* 122 1039
= 4447 4448
spec 1913 825 1914
spec 4449 1 4450
subst 4425 1546 4426 4446 4451
subst 4425 4426 4368 4441 4452
= 4365 64
refl 1378
law 4455
subst 4454 1363 1544 4387 4456
subst 4422 1545 4368 4453 4457
refl 4364
law 4459
subst 4421 1378 4368 4458 4460
subst 4367 4374 4369 4378 4461
subst 4367 4369 4352 4420 4462
+ 137 64
= 3221 4464
= 1 1369
refl 1363
law 4467
subst 4466 1363 285 1064 4468
refl 620
law 4470
subst 4465 285 1363 4469 4471
subst 4363 4364 4352 4463 4472
subst 4362 620 4352 4473 1064
+ 285 1278
= 4359 4475
refl 4357
law 4477
subst 4476 1363 285 1064 4478
subst 4360 619 4352 4474 4479
* 5 1544
+ 4481 137
= 1 4359
+ 137 4481
+ 285 1
+ 1 285
= 4485 4486
spec 15 137 1064
spec 4487 4481 4488
= 4359 4485
= 4358 1
* 1544 5
* 4423 17
= 4493 1
* 17 1701
* 122 1725
= 4496 1
* 2261 825
= 2750 2771
spec 1551 17 1552
spec 4499 825 4500
* 69 825
* 400 1038
= 4503 1967
spec 2744 5 2745
refl 4502
law 4506
subst 4504 69 2261 4505 4507
= 1 4503
= 802 2707
spec 1913 5 1914
spec 4510 825 4511
subst 4509 4502 4495 4512 4507
subst 4497 4502 4498 4508 4513
subst 4497 4498 4481 4501 4514
* 17 1448
* 122 1872
= 4517 280
refl 4516
law 4519
subst 4518 1448 1701 1985 4520
spec 4449 5 4450
subst 4494 4516 4495 4521 4522
subst 4494 4495 4481 4515 4523
= 4358 1278
refl 4356
law 4526
subst 4525 1363 1544 4387 4527
subst 4491 4492 4481 4524 4528
subst 4490 4356 4481 4529 4478
subst 4360 4484 4482 4489 4530
subst 4483 4357 4482 4531 4478
= 4344 4485
= 4343 1
* 825 2261
* 1038 849
= 4536 1
* 5 1363
* 17 1369
= 4539 70
refl 4538
law 4541
subst 4540 1363 1544 4387 4542
* 1701 17
spec 1999 17 2000
* 1448 17
* 1872 122
= 4547 2583
refl 4546
law 4549
subst 4548 1448 1701 1985 4550
= 1 4547
spec 2011 17 2018
subst 4552 4546 4535 4553 4550
subst 4537 4546 4544 4551 4554
subst 4537 4544 4538 4545 4555
subst 4537 4538 4481 4543 4556
= 4343 1039
refl 4350
law 4559
subst 4558 69 2261 4505 4560
subst 4534 4535 4481 4557 4561
refl 4351
law 4563
subst 4533 4350 4481 4562 4564
subst 4355 4484 4482 4489 4565
subst 4355 4482 4357 4532 4566
subst 4355 4357 4352 4480 4567
mp 4353 4354 4568
intro 4569
mp 4348 4349 4570
intro 4571
mp 4342 1064 4572
intro 4573
gen 4574
mp 623 1064 4575
intro 4576
dne 4577
mp 4333 1064 4578
intro 4579
gen 4580
mp 626 1064 4581
intro 4582
dne 4583
mp 4325 1064 4584
intro 4585
gen 4586
mp 674 1064 4587
intro 4588
dne 4589
intro 4590
intro 4591
gen 4592
gen 4593
gen 4594
gen 4595
mp 681 4317 4596
intro 4597
spec 3227 1 1064
= 651 650
spec 3215 5 1064
+ 137 1083
= 1 4602
refl 650
law 4604
subst 4603 650 651 1064 4605
mp 4600 4601 4606
intro 4607
mp 3217 4599 4608
intro 4609
mp 3229 1064 4610
intro 4611
gen 4612
mp 654 1064 4613
intro 4614
dne 4615
mp 3220 1064 4616
intro 4617
gen 4618
mp 657 1064 4619
intro 4620
dne 4621
intro 4622
gen 4623
gen 4624
gen 4625
mp 671 4598 4626
intro 4627
= 4018 4318
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
= 4203 4326
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
+ 1038 2012
= 4643 4335
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
+ 1711 1925
* 1745 1
+ 825 4652
= 4651 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
* 1711 143
+ 1038 4661
= 4662 4335
imp 4663 89
all 4664
imp 4665 89
spec 4658 145 1064
* 1038 145
+ 825 4668
* 1038 25
+ 137 4670
= 4669 4671
spec 4664 25 1064
= 4662 1
+ 825 1369
+ 4675 1475
* 1711 137
+ 1038 4677
+ 4678 1965
= 4679 1
+ 285 1872
+ 4681 1475
+ 825 1880
+ 4683 1965
= 4684 1
+ 3232 1872
+ 825 1965
+ 4687 1880
= 4688 1
+ 4326 1872
+ 285 2012
+ 4691 1880
= 4692 1
+ 1725 137
+ 1967 4694
* 1711 145
+ 285 4696
= 1 4697
= 4697 1
+ 1967 1725
+ 137 4700
* 5 1711
+ 4702 1891
+ 285 4703
= 4704 1
+ 137 1725
+ 1967 4706
+ 285 1891
+ 4702 4708
+ 4702 1
= 4709 4710
spec 4487 1725 4488
refl 4707
law 4713
subst 4711 4706 4694 4712 4714
+ 285 4710
+ 4702 4485
= 4716 4717
+ 825 8
+ 825 1
+ 5 4720
= 4719 4721
all 4722
spec 34 137 1064
spec 4723 1967 4724
spec 4718 1725 4725
subst 4705 4707 4695 4715 4726
= 4697 4485
= 4696 1
* 1038 42
+ 5 122
* 1711 4731
= 4732 1
+ 1039 1872
+ 2012 1880
= 4735 1
+ 1967 1872
+ 4702 1880
= 4738 4710
refl 4737
law 4740
subst 4739 1872 1725 1918 4741
+ 1 1880
= 4735 4743
spec 1901 1 1902
refl 4734
law 4746
subst 4744 1039 1967 4745 4747
subst 4736 4737 4700 4742 4748
* 1711 8
+ 2012 1899
= 4750 4751
* 1745 8
+ 1925 4652
= 4753 4754
all 4755
spec 74 1038 1064
spec 4756 1 4757
spec 4752 17 4758
subst 4733 4734 4700 4749 4759
= 4696 1899
+ 1 122
= 123 4762
spec 15 17 1064
spec 4763 1 4764
refl 4670
law 4766
subst 4761 25 42 4765 4767
subst 4729 4730 4700 4760 4768
refl 4671
law 4770
subst 4728 4670 4700 4769 4771
subst 4699 4701 4695 4727 4772
subst 4698 4671 4695 4773 4771
+ 1967 137
+ 4775 1725
+ 4702 285
+ 4777 1891
= 4778 1
+ 4777 1
= 4780 4717
+ 1790 5
+ 4782 1
+ 1790 8
= 4783 4784
all 4785
spec 23 1967 1064
spec 4786 137 4787
spec 4781 1725 4788
subst 4779 4707 4695 4715 4789
+ 4775 1872
+ 4777 1880
= 4792 4780
refl 4791
law 4794
subst 4793 1872 1725 1918 4795
= 4692 4743
= 4691 1
+ 137 1967
spec 4487 1967 4488
= 4691 4485
refl 4326
law 4802
subst 4801 1039 1967 4745 4803
subst 4798 4799 4775 4800 4804
refl 4690
law 4806
subst 4797 4326 4775 4805 4807
subst 4693 4791 4776 4796 4808
subst 4693 4776 4695 4790 4809
subst 4693 4695 4671 4774 4810
= 4688 4743
refl 4686
law 4813
subst 4812 3232 4326 1064 4814
subst 4689 4690 4671 4811 4815
+ 1725 285
+ 1957 4817
= 1 4688
+ 1957 285
+ 4820 1725
+ 1759 825
+ 4822 1891
= 4823 1
+ 285 1725
+ 1957 4825
+ 825 1891
+ 1759 4827
+ 1759 1
= 4828 4829
+ 1 825
= 4720 4831
spec 15 285 1064
spec 4832 1725 4833
refl 4826
law 4835
subst 4830 4825 4817 4834 4836
+ 4822 1
+ 1759 4720
= 4838 4839
* 122 1745
+ 4841 5
+ 4842 1
+ 4841 8
= 4843 4844
all 4845
spec 23 1957 1064
spec 4846 285 4847
spec 4840 1725 4848
subst 4824 4826 4818 4837 4849
+ 4820 1872
+ 4822 1880
= 4852 4838
refl 4851
law 4854
subst 4853 1872 1725 1918 4855
= 4687 1
+ 285 1957
spec 4832 1957 4833
= 4687 4720
refl 3232
law 4861
subst 4860 1475 1957 1969 4862
subst 4857 4858 4820 4859 4863
subst 4812 3232 4820 4864 4814
subst 4689 4851 4821 4856 4865
subst 4689 4821 4818 4850 4866
subst 4819 4686 4818 4867 4814
+ 4817 1957
+ 1891 825
+ 4870 1759
= 4871 1
+ 1725 4820
+ 1891 4829
+ 1891 1
+ 1759 4875
= 4874 4876
* 137 1745
+ 4878 8
+ 4878 1
+ 5 4880
= 4879 4881
all 4882
spec 34 1725 1064
spec 4883 1957 4884
spec 4877 285 4885
+ 1725 4858
+ 825 1759
+ 1891 4888
= 4889 4875
refl 4887
law 4891
subst 4890 4858 4820 4859 4892
+ 4870 1
+ 1891 4720
= 4894 4895
+ 4878 5
+ 4897 1
= 4898 4879
all 4899
spec 23 1725 1064
spec 4900 285 4901
spec 4896 1957 4902
subst 4872 4887 4873 4893 4903
subst 4872 4873 4818 4886 4904
+ 4817 1475
+ 4870 1965
= 4907 4894
refl 4906
law 4909
subst 4908 1475 1957 1969 4910
+ 1 1965
= 4684 4912
= 4683 1
= 4683 4720
refl 4681
law 4916
subst 4915 1872 1725 1918 4917
subst 4914 4825 4817 4834 4918
refl 4682
law 4920
subst 4913 4681 4817 4919 4921
subst 4685 4906 4869 4911 4922
subst 4685 4869 4818 4905 4923
subst 4685 4818 4686 4868 4924
subst 4685 4686 4671 4816 4925
= 4679 4912
refl 4676
law 4928
subst 4927 4675 4681 1064 4929
subst 4680 4682 4671 4926 4930
+ 4423 825
+ 1957 4932
= 1 4679
+ 4932 1957
* 137 1711
+ 4936 1038
+ 4937 1759
= 4938 1
+ 1957 825
+ 4423 4940
+ 4936 4829
+ 4936 1
+ 1759 4943
= 4942 4944
* 285 1745
+ 4946 8
+ 4946 1
+ 5 4948
= 4947 4949
all 4950
spec 34 4423 1064
spec 4951 1957 4952
spec 4945 825 4953
+ 825 1957
+ 4423 4955
+ 1038 1759
+ 4936 4957
= 4958 4943
+ 1038 1
+ 1 1038
= 4960 4961
spec 15 825 1064
spec 4962 1957 4963
refl 4956
law 4965
subst 4959 4955 4940 4964 4966
+ 4937 1
+ 4936 4960
= 4968 4969
+ 4946 5
+ 4971 1
= 4972 4947
all 4973
spec 23 4423 1064
spec 4974 825 4975
spec 4970 1957 4976
subst 4939 4956 4941 4967 4977
subst 4939 4941 4933 4954 4978
+ 4932 1475
+ 4937 1965
= 4981 4968
refl 4980
law 4983
subst 4982 1475 1957 1969 4984
= 4678 1
+ 825 4423
spec 4962 4423 4963
= 4678 4960
spec 1901 122 1902
refl 4675
law 4991
subst 4989 1369 4423 4990 4992
subst 4986 4987 4932 4988 4993
subst 4927 4675 4932 4994 4929
subst 4680 4980 4935 4985 4995
subst 4680 4935 4933 4979 4996
subst 4934 4676 4933 4997 4929
+ 1957 4423
+ 825 4999
+ 1759 4936
+ 1038 5001
= 5002 1
+ 1957 4987
+ 1038 4936
+ 1759 5005
= 5006 4829
refl 5004
law 5008
subst 5007 4987 4932 4988 5009
+ 1038 4829
+ 1759 4960
= 5011 5012
+ 1711 8
+ 1711 1
+ 5 5015
= 5014 5016
all 5017
spec 34 825 1064
spec 5018 1957 5019
spec 5013 4423 5020
subst 5003 5004 4933 5010 5021
= 4662 4960
= 4661 1
* 1038 4731
+ 17 137
* 1711 5026
= 5027 1
+ 1475 1369
+ 1965 4677
= 5030 1
+ 1957 1369
+ 1759 4677
= 5033 4829
refl 5032
law 5035
subst 5034 1369 4423 4990 5036
+ 1 4677
= 5030 5038
refl 5029
law 5040
subst 5039 1475 1957 1969 5041
subst 5031 5032 4999 5037 5042
* 1711 25
+ 1965 1899
= 5044 5045
spec 4756 5 4757
spec 5046 122 5047
subst 5028 5029 4999 5043 5048
= 4661 1899
spec 4376 5 4377
refl 4668
law 5052
subst 5050 145 4731 5051 5053
subst 5024 5025 4999 5049 5054
refl 4669
law 5056
subst 5023 4668 4999 5055 5057
subst 4674 5000 4933 5022 5058
subst 4674 4933 4676 4998 5059
subst 4674 4676 4671 4931 5060
mp 4672 4673 5061
intro 5062
mp 4666 4667 5063
intro 5064
mp 4660 1064 5065
intro 5066
gen 5067
mp 4329 1064 5068
intro 5069
dne 5070
mp 4650 1064 5071
intro 5072
gen 5073
mp 4332 1064 5074
intro 5075
dne 5076
mp 4642 1064 5077
intro 5078
gen 5079
mp 623 1064 5080
intro 5081
dne 5082
mp 4635 1064 5083
intro 5084
gen 5085
mp 626 1064 5086
intro 5087
dne 5088
intro 5089
intro 5090
gen 5091
gen 5092
gen 5093
gen 5094
mp 649 4628 5095
intro 5096
+ 122 156
= 275 5098
imp 5099 89
all 5100
imp 5101 89
= 275 156
imp 5103 89
all 5104
imp 5105 89
+ 137 5
= 286 5107
imp 5108 89
all 5109
imp 5110 89
= 286 137
imp 5112 89
all 5113
imp 5114 89
imp 5111 5115
imp 290 5116
= 1008 18
imp 5118 89
all 5119
imp 5120 89
imp 5121 1037
imp 1012 5122
all 5123
spec 604 122 1064
spec 5124 17 5125
spec 5117 158 5126
= 158 158
spec 5104 5 1064
refl 158
law 5130
mp 5128 5129 5131
intro 5132
mp 5106 5127 5133
= 280 606
spec 5100 1 1064
= 370 1
= 1 5098
refl 606
law 5139
subst 5138 606 607 1064 5140
+ 0 370
= 1 5142
= 5142 1
+ 0 2583
spec 3 2583 1064
= 5142 2
refl 607
law 5148
subst 5147 280 2583 2733 5149
subst 5144 5145 2583 5146 5150
subst 5143 607 2583 5151 5149
subst 5137 2583 607 5152 2733
subst 5137 607 606 5141 5153
mp 5135 5136 5154
intro 5155
mp 5102 5134 5156
mp 675 1064 5157
intro 5158
gen 5159
mp 610 1064 5160
intro 5161
dne 5162
mp 284 1064 5163
intro 5164
gen 5165
mp 613 1064 5166
intro 5167
dne 5168
intro 5169
gen 5170
gen 5171
mp 617 5097 5172
intro 5173
+ 5 17
= 280 5175
imp 5176 89
all 5177
imp 5178 89
= 275 18
imp 5180 89
all 5181
imp 5182 89
imp 5183 294
imp 279 5184
= 286 18
imp 5186 89
all 5187
imp 5188 89
imp 5189 290
imp 1007 5190
all 5191
spec 599 17 1064
spec 5192 1 5193
spec 5185 5 5194
mp 298 5195 1064
spec 3505 1 3506
subst 294 8 13 5197 1064
mp 5179 5196 5198
intro 5199
intro 5200
gen 5201
gen 5202
gen 5203
mp 605 5174 5204
intro 5205
+ 122 17
= 275 5207
imp 5208 89
all 5209
+ 137 122
+ 5211 1
= 5212 137
imp 5213 89
all 5214
imp 5215 89
refl 17
law 5217
subst 517 17 0 1064 5218
spec 102 137 1064
subst 1012 0 17 5219 5220
intro 5221
= 123 0
imp 5223 89
all 5224
imp 5225 89
spec 473 17 1064
+ 122 137
+ 5228 1
+ 0 137
= 5229 5230
imp 5231 89
all 5232
imp 5233 89
+ 5107 1
+ 0 5
= 5235 5236
imp 5237 89
all 5238
imp 5239 89
= 138 0
imp 5241 89
all 5242
imp 5243 89
imp 5240 5244
+ 285 5
+ 5246 1
= 5247 18
imp 5248 89
all 5249
imp 5250 89
= 4485 17
imp 5252 89
all 5253
imp 5254 89
imp 5251 5255
all 5256
spec 176 17 1064
spec 5257 0 5258
spec 5245 122 5259
= 5212 5230
imp 5261 89
all 5262
imp 5263 89
= 5229 5211
imp 5265 89
all 5266
imp 5267 89
+ 137 285
+ 5269 1
+ 285 137
= 5270 5271
imp 5272 89
all 5273
imp 5274 89
+ 5271 1
= 5276 5
imp 5277 89
all 5278
imp 5279 89
= 5270 5
imp 5281 89
all 5282
imp 5283 89
imp 5280 5284
imp 5275 5285
+ 0 122
+ 285 825
+ 5288 1
= 5289 17
imp 5290 89
all 5291
imp 5292 89
= 5289 5
imp 5294 89
all 5295
imp 5296 89
imp 118 5297
imp 5293 5298
all 5299
+ 17 122
spec 135 5301 1064
spec 5300 5207 5302
spec 5286 5287 5303
= 5301 5207
= 5228 1
imp 5306 5284
spec 120 5301 1064
spec 5307 5207 5308
= 1 5211
spec 4376 17 4377
refl 5207
law 5312
subst 5310 5207 5301 5311 5313
mp 5305 5309 5314
mp 5268 5304 5315
= 138 5230
imp 5317 89
all 5318
imp 5319 89
= 5276 285
imp 5321 89
all 5322
imp 5323 89
= 4485 5
imp 5325 89
all 5326
imp 5327 89
imp 5328 5280
imp 5324 5329
+ 825 285
+ 5331 1
= 5332 17
imp 5333 89
all 5334
imp 5335 89
= 5332 5
imp 5337 89
all 5338
imp 5339 89
imp 118 5340
imp 5336 5341
all 5342
spec 135 5207 1064
spec 5343 122 5344
spec 5330 5287 5345
mp 5216 5346 1064
= 122 5287
= 137 1
imp 5349 5328
spec 120 122 1064
spec 5350 5287 5351
= 1 5230
spec 3 122 1064
refl 5287
law 5355
subst 5353 5287 122 5354 5356
mp 5348 5352 5357
mp 5320 5347 5358
mp 5264 5316 5359
mp 5234 5260 5360
mp 5226 5227 5361
mp 389 5222 5362
intro 5363
= 1424 137
imp 5365 89
all 5366
imp 5367 89
= 5212 618
imp 5369 89
all 5370
imp 5371 89
= 5276 1363
imp 5373 89
all 5374
imp 5375 89
+ 1363 1
= 5377 5
imp 5378 89
all 5379
imp 5380 89
imp 5381 5280
imp 5376 5382
spec 5343 275 5344
spec 5383 122 5384
= 5207 275
= 5211 1
imp 5387 5280
spec 120 5207 1064
spec 5388 275 5389
= 1 618
refl 275
law 5392
subst 5391 275 5207 1064 5393
mp 5386 5390 5394
mp 5372 5385 5395
= 3433 137
imp 5397 89
all 5398
imp 5399 89
= 1424 1083
imp 5401 89
all 5402
imp 5403 89
= 5377 1616
imp 5405 89
all 5406
imp 5407 89
+ 1616 1
= 5409 5
imp 5410 89
all 5411
imp 5412 89
imp 5413 5381
imp 5408 5414
+ 1369 1
= 5416 17
imp 5417 89
all 5418
imp 5419 89
= 5416 5
imp 5421 89
all 5422
imp 5423 89
imp 118 5424
imp 5420 5425
all 5426
spec 135 275 1064
spec 5427 370 5428
spec 5415 122 5429
= 4485 285
imp 5431 89
all 5432
imp 5433 89
= 4720 825
imp 5435 89
all 5436
imp 5437 89
= 5377 1448
imp 5439 89
all 5440
imp 5441 89
imp 118 5442
imp 5438 5443
= 4960 1038
imp 5445 89
all 5446
imp 5447 89
+ 1872 1
= 5449 1475
imp 5450 89
all 5451
imp 5452 89
imp 118 5453
imp 5448 5454
all 5455
= 5015 122
imp 5457 89
all 5458
imp 5459 89
+ 1965 1
= 5461 158
imp 5462 89
all 5463
imp 5464 89
imp 118 5465
imp 5460 5466
all 5467
all 5468
spec 167 137 1064
spec 5469 137 5470
spec 5456 1 5471
spec 5444 5 5472
spec 107 137 1064
mp 5434 5473 5474
imp 131 89
= 8 122
imp 5477 89
all 5478
imp 5479 89
imp 5476 5480
spec 216 5 1064
spec 5481 1 5482
mp 210 5483 1064
mp 214 5475 5484
mp 5404 5430 5485
= 1083 1
imp 5487 5413
spec 120 370 1064
spec 5488 122 5489
mp 1853 5490 1064
mp 5400 5486 5491
mp 5368 5396 5492
mp 5216 5364 5493
mp 2807 1064 5494
intro 5495
= 1008 137
imp 5497 89
all 5498
imp 5499 89
spec 5498 1 1064
= 3213 5211
+ 1 1448
= 5503 4375
= 1448 137
imp 5504 5505
+ 1 1872
= 5507 13
= 1872 5
imp 5508 5509
all 5510
spec 46 286 1064
spec 5511 122 5512
spec 5506 137 5513
= 4018 1
+ 1083 286
+ 1616 1448
= 5517 1
* 285 25
* 825 145
= 5520 1
= 5520 1008
refl 5519
law 5523
subst 5522 25 5 1064 5524
subst 5521 618 5211 1064 5525
= 1 5520
* 825 123
+ 1616 1008
= 5528 5529
* 1038 8
+ 1475 1039
= 5531 5532
all 5533
spec 74 285 1064
spec 5534 17 5535
spec 5530 1 5536
subst 5527 5519 5516 5537 5524
subst 5518 5519 5211 5526 5538
= 4018 5503
= 1 1616
refl 1083
law 5542
subst 5541 1083 137 1064 5543
refl 3213
law 5545
subst 5540 137 1083 5544 5546
subst 5515 5516 5211 5539 5547
mp 5502 5514 5548
mp 2804 5501 5549
intro 5550
mp 5500 1064 5551
intro 5552
gen 5553
mp 117 1064 5554
intro 5555
dne 5556
mp 2807 1064 5557
intro 5558
mp 210 5496 5559
intro 5560
dne 5561
mp 2807 1064 5562
intro 5563
gen 5564
mp 5210 1064 5565
intro 5566
dne 5567
mp 279 1064 5568
intro 5569
gen 5570
mp 283 1064 5571
intro 5572
dne 5573
intro 5574
intro 5575
gen 5576
gen 5577
gen 5578
mp 600 5206 5579
intro 5580
mp 575 1064 1064
intro 5582
intro 5583
mp 577 1064 5584
intro 5585
dne 5586
mp 270 1064 1064
intro 5588
intro 5589
mp 574 5587 5590
intro 5591
dne 5592
mp 270 1064 5593
mp 577 1064 4069
intro 5595
dne 5596
mp 565 1064 5597
mp 898 1064 1064
intro 5599
intro 5600
mp 900 1347 5601
intro 5602
dne 5603
spec 897 1 5604
mp 569 5605 1064
mp 565 5606 1064
intro 5607
intro 5608
gen 5609
mp 581 5598 5610
intro 5611
mp 584 5594 5612
intro 5613
intro 5614
gen 5615
gen 5616
gen 5617
mp 591 5581 5618
intro 5619
+ 17 51
+ 5621 1
+ 5 51
= 5622 5623
imp 5624 89
all 5625
imp 5626 89
= 5235 18
imp 5628 89
all 5629
imp 5630 89
= 138 17
imp 5632 89
all 5633
imp 5634 89
imp 5631 5635
all 5636
spec 176 5 1064
spec 5637 1 5638
spec 174 51 5639
= 179 5623
imp 5641 89
all 5642
imp 5643 89
= 5622 178
imp 5645 89
all 5646
imp 5647 89
+ 122 51
+ 5649 1
= 5650 354
imp 5651 89
all 5652
imp 5653 89
= 5650 5
imp 5655 89
all 5656
imp 5657 89
imp 2990 5658
imp 5654 5659
+ 1 51
+ 137 51
+ 5662 1
= 5663 17
imp 5664 89
all 5665
imp 5666 89
= 5663 5
imp 5668 89
all 5669
imp 5670 89
imp 118 5671
imp 5667 5672
all 5673
spec 135 5623 1064
spec 5674 6 5675
spec 5660 5661 5676
= 5623 6
= 5621 1
imp 5679 5658
spec 120 5623 1064
spec 5680 6 5681
+ 51 5
= 1 178
= 178 1
spec 3505 51 3506
= 1 5621
s 4294
+ 17 0
s 5689
= 5690 203
refl 5688
law 5692
subst 5691 4294 5 4296 5693
addS 5 0
law 5695
subst 5679 5688 6 5694 5696
refl 5623
law 5698
subst 5687 5623 6 5697 5699
subst 5685 5623 5683 5686 5700
refl 6
law 5702
subst 5684 6 5683 5701 5703
subst 5679 5683 6 5704 5686
mp 5678 5682 5705
mp 5648 5677 5706
= 7 5623
imp 5708 89
all 5709
imp 5710 89
= 355 178
imp 5712 89
all 5713
imp 5714 89
imp 196 2990
imp 5715 5716
= 333 17
imp 5718 89
all 5719
imp 5720 89
= 333 5
imp 5722 89
all 5723
imp 5724 89
imp 118 5725
imp 5721 5726
all 5727
spec 135 6 1064
spec 5728 203 5729
spec 5717 5661 5730
mp 183 5731 1064
= 203 5661
= 6 1
imp 5734 196
spec 120 203 1064
spec 5735 5661 5736
= 1 5623
spec 15 1 1064
spec 14 51 5739
refl 5661
law 5741
subst 5738 5661 241 5740 5742
= 5623 1
s 1288
= 5688 203
add0 1
law 5747
refl 5745
law 5749
subst 5746 1288 1 5748 5750
addS 1 0
law 5752
subst 5744 5745 203 5751 5753
subst 5738 5661 203 5754 5742
subst 5734 5661 241 5740 5755
subst 5734 241 5661 5743 5756
mp 5733 5737 5757
mp 5711 5732 5758
mp 5644 5707 5759
mp 5627 5640 5760
intro 5761
gen 5762
gen 5763
mp 561 5620 5764
intro 5765
imp 530 89
all 5767
imp 5768 89
imp 3429 89
all 5770
imp 5771 89
spec 5770 1 1064
imp 405 3429
imp 375 3457
all 5775
imp 3551 3484
all 5777
all 5778
spec 534 122 1064
spec 5779 17 5780
spec 5776 5 5781
spec 5774 1 5782
mp 440 5783 1064
mp 530 5773 5784
intro 5785
mp 5772 1064 5786
intro 5787
gen 5788
mp 509 1064 5789
intro 5790
dne 5791
mp 5769 1064 5792
intro 5793
gen 5794
mp 512 3843 5795
intro 5796
dne 5797
mp 556 1064 5798
intro 5799
= 5 5
imp 201 5801
+ 59 17
= 5803 17
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 196 5808
imp 5809 89
imp 245 5810
imp 5811 89
imp 5802 5812
imp 5813 89
spec 554 5 1064
intro 2586
mp 5802 1064 5816
mp 5811 5817 3909
intro 5818
mp 5814 5815 5819
intro 5820
mp 556 1064 5821
intro 5822
mp 202 5800 5823
intro 5824
dne 5825
gen 5826
gen 5827
mp 558 5766 5828
intro 5829
spec 3901 17 3902
= 241 178
imp 5832 89
all 5833
imp 5834 89
imp 196 245
imp 5835 5836
imp 118 245
imp 541 5838
all 5839
spec 135 51 1064
spec 5840 203 5841
spec 5837 17 5842
imp 112 488
spec 185 0 1064
spec 5844 1 5845
mp 112 5846 3837
mp 488 5843 5847
mp 439 1064 3024
intro 5849
dne 5850
mp 435 5848 5851
mp 395 5831 5852
mp 3003 5853 5219
intro 5854
dne 5855
intro 5856
mp 518 1064 5857
mp 435 1064 5851
spec 521 5 1064
mp 439 1064 3566
intro 5861
dne 5862
mp 437 5860 5863
intro 5864
mp 523 5859 5865
intro 5866
intro 5867
mp 527 5858 5868
intro 5869
intro 5870
gen 5871
gen 5872
gen 5873
gen 5874
mp 535 5830 5875
intro 5876
spec 323 1 1064
mp 245 5878 1064
imp 421 89
all 5880
imp 5881 89
imp 3345 89
all 5883
imp 5884 89
subst 536 5 203 1064 2586
= 7 178
imp 5887 89
all 5888
imp 5889 89
* 178 1
+ 5891 5
= 5892 137
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
imp 5899 89
all 5900
spec 506 1 1064
spec 505 17 5902
* 354 5
+ 5904 1
= 5905 285
imp 5906 89
imp 2970 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
= 7 334
imp 5916 89
all 5917
imp 5918 89
+ 339 1
= 5920 825
imp 5921 89
imp 5919 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
spec 5928 1 1064
= 179 354
imp 5932 89
all 5933
imp 5934 89
imp 5935 5894
imp 5936 89
spec 5910 5 1064
mp 5935 1064 1064
mp 5893 5939 1064
intro 5940
mp 5937 5938 5941
intro 5942
mp 5912 5931 5943
intro 5944
mp 5930 1064 5945
intro 5946
gen 5947
mp 5895 1064 5948
intro 5949
dne 5950
intro 5951
mp 5896 1064 1064
intro 5953
intro 5954
mp 5898 1064 5955
intro 5956
dne 5957
mp 5896 5952 5958
intro 5959
mp 5890 1064 1064
intro 5961
intro 5962
mp 5898 1064 5963
intro 5964
dne 5965
mp 5890 5960 5966
intro 5967
mp 5899 5968 1064
mp 5915 1064 5969
intro 5970
gen 5971
mp 5901 5903 5972
intro 5973
dne 5974
subst 5885 203 5 5886 5975
mp 5882 1064 5976
intro 5977
gen 5978
mp 206 5879 5979
intro 5980
dne 5981
intro 5982
gen 5983
gen 5984
mp 516 5877 5985
intro 5986
= 495 178
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 493 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 505 5997
all 5998
= 5892 0
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5890 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
ind 505
+ 58 0
= 6011 0
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 488 6016
imp 6017 89
spec 6007 0 1064
spec 488 1 1064
mp 488 1064 6020
* 203 0
+ 6022 0
= 6023 0
spec 6013 0 1064
* 6 0
+ 6026 0
= 6027 1
mul0 203
law 6029
add0 6022
law 6031
subst 6028 6022 0 6030 6032
mp 6024 6025 6033
intro 6034
mp 6015 6021 6035
intro 6036
mp 6018 6019 6037
intro 6038
mp 6009 6010 6039
+ 342 5
= 6041 354
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 2970 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
mp 499 1064 1064
intro 6052
intro 6053
mp 501 1064 6054
intro 6055
dne 6056
* 334 1
+ 6058 5
= 6059 332
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 5919 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
= 6 354
imp 6070 89
s 178
+ 6072 1
= 6073 332
imp 6074 89
all 6075
imp 6076 89
+ 342 178
= 6078 354
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
spec 6067 6 1064
= 179 332
imp 6087 89
all 6088
imp 6089 89
imp 5685 89
s 354
+ 6092 1
= 6093 5
imp 6094 89
all 6095
imp 6096 89
imp 6091 6097
imp 2990 6098
spec 220 6 1064
spec 6099 354 6100
mp 6090 6101 1064
mp 6071 6102 1064
mp 6077 1064 6103
+ 494 6
= 6105 178
spec 6080 1 1064
+ 339 178
= 6108 1
s 495
+ 339 17
s 6111
= 6112 203
refl 6110
law 6114
subst 6113 495 17 1064 6115
addS 494 5
law 6117
subst 6109 6110 178 6116 6118
mp 6106 6107 6119
intro 6120
mp 6082 6104 6121
intro 6122
mp 6085 6086 6123
intro 6124
mp 6069 1064 6125
intro 6126
= 241 332
imp 6128 89
all 6129
imp 6130 89
+ 342 0
= 6132 354
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
imp 6131 6137
imp 6138 89
spec 6067 0 1064
spec 488 122 1064
mp 6131 1064 6141
* 354 203
+ 6143 0
= 6144 178
spec 6134 203 1064
* 332 6
+ 6147 0
= 6148 1
+ 494 354
+ 339 332
= 6151 1
+ 64 1
+ 64 178
= 6153 6154
= 1 332
subst 5684 6 354 1064 5703
refl 354
law 6158
subst 6156 354 6 6157 6159
+ 58 6
refl 6161
law 6162
subst 6155 6 354 6160 6163
subst 6152 6105 178 6119 6164
mulS 354 1
law 6166
add0 6143
law 6168
subst 6149 6143 6150 6167 6169
subst 6149 6150 178 6165 6170
mp 6145 6146 6171
intro 6172
mp 6136 6142 6173
intro 6174
mp 6139 6140 6175
intro 6176
mp 6069 1064 6177
intro 6178
mp 6071 6127 6179
intro 6180
dne 6181
mp 6069 1064 6182
intro 6183
gen 6184
mp 498 6057 6185
intro 6186
dne 6187
intro 6188
mp 493 1064 1064
intro 6190
intro 6191
mp 501 1064 6192
intro 6193
dne 6194
mp 493 6189 6195
mp 6051 1064 6196
intro 6197
gen 6198
mp 504 1064 6199
intro 6200
dne 6201
intro 6202
gen 6203
mp 5999 6040 6204
gen 6205
mp 507 5987 6206
intro 6207
gen 5847
mp 489 6208 6209
intro 6210
mp 102 1064 2593
spec 92 1 1064
mp 92 1064 6213
intro 1064
intro 6215
gen 6216
mp 477 6214 6217
intro 6218
mp 480 6212 6219
intro 6220
gen 6221
mp 484 6211 6222
intro 6223
spec 224 1 1064
spec 223 0 6225
mp 472 6226 1064
mp 112 6227 3837
intro 6228
gen 6229
mp 474 6224 6230
intro 6231
= 275 400
imp 6233 89
all 6234
imp 6235 89
* 122 64
= 6237 69
spec 6234 64 1064
* 137 2261
= 6240 1
* 280 5
* 370 17
= 6243 1278
refl 6242
law 6245
subst 6244 280 17 1064 6246
= 1 6243
spec 1912 5 2738
subst 6248 6242 6237 6249 6246
subst 6241 6242 69 6247 6250
mp 6238 6239 6251
intro 6252
mp 6236 1064 6253
intro 6254
gen 6255
mp 283 1064 6256
intro 6257
dne 6258
intro 6259
gen 6260
gen 6261
gen 6262
mp 469 6232 6263
intro 6264
= 156 1
= 156 275
= 371 122
imp 6268 89
imp 369 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 753 6274
imp 6275 89
imp 3845 6276
imp 6277 89
= 157 122
imp 6279 89
imp 369 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 753 6285
imp 6286 89
imp 3405 6287
imp 6288 89
imp 1414 389
+ 1173 1
= 6291 137
imp 6292 89
imp 1423 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 1419 6298
imp 6299 89
imp 6290 6300
imp 6301 89
imp 1423 5366
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 1419 6307
imp 6308 89
imp 1415 6309
imp 6310 89
imp 6311 377
imp 6302 6312
imp 1438 390
= 5377 285
imp 6315 89
imp 1447 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 1443 6321
imp 6322 89
imp 6314 6323
imp 6324 89
= 1449 285
imp 6326 89
imp 1447 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 1443 6332
imp 6333 89
imp 1439 6334
imp 6335 89
imp 6336 114
imp 6325 6337
all 6338
= 401 825
imp 6340 89
imp 399 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 395 6346
imp 6347 89
imp 391 6348
imp 6349 89
= 414 825
imp 6351 89
imp 399 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 395 6357
imp 6358 89
imp 413 6359
imp 6360 89
imp 6361 114
imp 6350 6362
all 6363
all 6364
spec 430 17 1064
spec 6365 122 6366
spec 6339 5 6367
spec 6313 1 6368
mp 6289 6369 1064
+ 280 0
= 6371 17
imp 6372 89
imp 753 6373
imp 6374 89
imp 1423 5398
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 1419 6380
imp 6381 89
imp 3432 6382
imp 6383 89
imp 6271 6384
imp 6304 6325
all 6386
imp 3342 6350
all 6388
all 6389
spec 444 17 1064
spec 6390 122 6391
spec 6387 1 6392
spec 6385 0 6393
= 0 122
imp 6395 89
= 2 137
imp 6397 89
all 6398
imp 6399 89
spec 3012 122 3013
spec 112 122 1064
mp 6400 6401 6402
subst 201 0 122 1064 2342
mp 747 1064 6404
intro 6405
mp 6396 6403 6406
mp 753 1064 6407
+ 370 0
= 6409 1
subst 2537 280 2583 2733 2539
+ 2583 0
add0 2583
law 6413
= 6409 1288
refl 6371
law 6416
subst 6415 280 2583 2733 6417
subst 6410 6412 2583 6414 6418
subst 6410 2583 280 6411 6419
subst 6410 280 17 1064 6420
mp 6372 6408 6421
intro 6422
mp 6375 6394 6423
mp 6278 6370 6424
subst 6267 5 1 6425 5131
subst 6266 280 17 1064 6426
mp 2616 1064 6427
intro 6428
* 0 17
= 6430 1
= 872 1
= 872 64
refl 122
law 6434
subst 3299 122 0 1064 6435
refl 48
law 6437
subst 6433 0 122 6436 6438
subst 6432 280 17 1064 6439
= 1 872
spec 49 1 1064
subst 6441 48 0 6442 6438
subst 6431 0 48 6443 3584
subst 6431 48 17 6440 6444
= 156 1278
subst 6446 122 0 1064 5131
subst 6266 872 17 6445 6447
mp 2616 1064 6448
intro 6449
mp 2526 6429 6450
intro 6451
dne 6452
mp 2616 1064 6453
intro 6454
gen 6455
mp 283 1064 6456
intro 6457
dne 6458
intro 6459
intro 6460
gen 6461
gen 6462
gen 6463
mp 461 6265 6464
intro 6465
mp 391 1064 5857
spec 406 1 1064
mp 440 6468 1064
intro 6469
intro 6470
mp 409 6467 6471
intro 6472
intro 6473
gen 6474
gen 6475
gen 6476
gen 6477
mp 445 6466 6478
intro 6479
mp 395 3613 3020
mp 3413 1064 1064
intro 6482
intro 6483
mp 3415 1064 6484
intro 6485
dne 6486
mp 753 6487 6407
= 122 17
imp 6489 197
= 6291 825
imp 6491 89
imp 1423 6492
imp 6493 89
= 137 122
imp 6495 378
imp 6496 89
imp 6494 6497
imp 3653 6498
spec 3682 17 3738
spec 6499 1 6500
mp 3644 6501 1064
mp 3409 6502 1064
mp 6489 1064 1064
intro 6504
intro 6505
mp 6490 6503 6506
intro 6507
dne 6508
intro 6509
mp 3406 1064 1064
intro 6511
intro 6512
mp 3408 1064 6513
intro 6514
dne 6515
mp 3406 6510 6516
intro 6517
mp 369 1064 1064
intro 6519
intro 6520
mp 3408 1064 6521
intro 6522
dne 6523
mp 369 6518 6524
intro 6525
mp 3409 6526 1064
mp 6489 1064 6527
intro 6528
gen 6529
mp 3411 6488 6530
intro 6531
dne 6532
intro 6533
mp 402 6534 3796
intro 6535
mp 399 6536 3804
intro 6537
mp 405 6538 1064
mp 37 1064 6539
intro 6540
gen 6541
mp 407 6481 6542
intro 6543
dne 6544
mp 114 1064 6545
intro 6546
mp 413 1064 1064
intro 6548
intro 6549
mp 424 1064 6550
intro 6551
dne 6552
mp 389 6553 1064
subst 2234 1 0 6554 2277
mp 391 1064 1064
intro 6556
intro 6557
mp 411 1064 6558
intro 6559
dne 6560
mp 389 6561 1064
subst 377 0 1 6555 6562
mp 114 1064 6563
intro 6564
mp 811 6547 6565
intro 6566
dne 6567
intro 6568
intro 6569
gen 6570
gen 6571
gen 6572
gen 6573
mp 431 6480 6574
intro 6575
spec 323 137 1064
= 241 354
imp 6578 89
all 6579
imp 6580 89
imp 5725 245
imp 6131 6582
spec 5840 178 5841
spec 6583 137 6584
spec 5844 17 5845
mp 3008 6586 3015
mp 6581 6585 6587
intro 3751
intro 6589
mp 364 1064 6590
intro 6591
dne 6592
mp 359 6588 6593
mp 1419 6577 6594
= 137 17
imp 376 89
imp 6596 6597
imp 6598 89
= 333 6
imp 6600 89
all 6601
imp 6602 89
* 203 137
+ 6604 122
= 6605 825
imp 6606 89
imp 6603 6607
imp 6608 89
* 203 17
+ 6610 5
= 6611 825
imp 6612 89
imp 183 6613
imp 6614 89
= 123 285
imp 6616 89
all 6617
imp 6618 89
= 4485 122
imp 6620 89
all 6621
imp 6622 89
= 4720 5
imp 6624 89
all 6625
imp 6626 89
= 8 825
imp 6628 89
all 6629
imp 6630 89
= 285 1
imp 6631 6632
imp 6627 6633
spec 224 137 1064
spec 6634 17 6635
* 6 122
+ 6637 17
= 6638 1038
+ 58 137
= 6640 1038
imp 6641 2953
imp 6639 6642
imp 5715 6643
= 333 354
imp 6645 89
all 6646
imp 6647 89
* 178 5
+ 6649 122
= 6650 1711
+ 5891 285
= 6652 1711
imp 6653 214
imp 6651 6654
imp 6648 6655
all 6656
+ 334 1
= 6658 332
imp 6659 89
all 6660
imp 6661 89
+ 5904 137
= 6663 1745
+ 494 17
= 6665 1745
imp 6666 214
imp 6664 6667
imp 6662 6668
all 6669
all 6670
= 340 1776
= 343 1776
imp 6673 214
imp 6672 6674
imp 338 6675
all 6676
all 6677
all 6678
= 340 1804
= 343 1804
imp 6681 214
imp 6680 6682
imp 338 6683
all 6684
all 6685
all 6686
all 6687
spec 352 825 1064
spec 6688 1 6689
spec 6679 5 6690
spec 6671 122 6691
spec 6657 17 6692
spec 6644 137 6693
mp 183 6694 1064
mp 6612 6695 1064
mp 6606 6696 1064
mp 6623 6636 6697
= 6658 178
imp 6699 89
all 6700
imp 6701 89
* 6 285
+ 6703 137
= 6704 1038
+ 58 17
= 6706 1038
imp 6707 6631
imp 6705 6708
imp 6702 6709
s 825
+ 6711 1
= 6712 354
imp 6713 89
all 6714
imp 6715 89
+ 6649 285
= 6717 1711
+ 5891 122
= 6719 1711
imp 6720 214
imp 6718 6721
imp 6716 6722
all 6723
s 1038
+ 6725 1
= 6726 332
imp 6727 89
all 6728
imp 6729 89
+ 5904 825
= 6731 1745
imp 6732 6667
imp 6730 6733
all 6734
all 6735
spec 6679 122 6690
spec 6736 5 6737
spec 6724 137 6738
spec 6710 17 6739
mp 6603 6740 1064
mp 6606 6741 1064
mp 6612 6742 1064
mp 6619 6698 6743
mp 6596 1064 6744
+ 6604 5
= 6605 6746
= 4375 42
imp 6748 6596
= 4486 13
imp 6750 3676
all 6751
spec 46 122 1064
spec 6752 5 6753
spec 6749 6604 6754
= 6704 1
= 1038 1
= 6638 6706
refl 137
law 6759
subst 3445 137 17 6744 6760
refl 6611
law 6762
subst 6758 17 137 6761 6763
= 1 6638
subst 6765 6611 825 1064 6763
subst 6757 6611 6746 6764 6766
subst 6756 825 6746 6767 1064
mp 6747 6755 6768
mp 376 6745 6769
intro 6770
intro 6771
mp 6612 1064 1064
intro 6773
intro 6774
mp 6614 1064 6775
intro 6776
dne 6777
mp 6612 6772 6778
intro 6779
mp 183 1064 1064
intro 6781
intro 6782
mp 6614 1064 6783
intro 6784
dne 6785
mp 183 6780 6786
intro 6787
+ 2583 17
= 6789 1038
imp 6790 89
imp 2990 6791
imp 6792 89
subst 6793 285 203 1064 1064
mp 6615 6788 6794
intro 6795
mp 6606 1064 1064
intro 6797
intro 6798
mp 6608 1064 6799
intro 6800
dne 6801
mp 6606 6796 6802
intro 6803
mp 6603 1064 1064
intro 6805
intro 6806
mp 6608 1064 6807
intro 6808
dne 6809
mp 6603 6804 6810
intro 6811
= 6658 5
imp 6813 89
all 6814
imp 6815 89
+ 1631 137
= 6817 1038
imp 6818 89
imp 6816 6819
imp 6820 89
subst 6821 285 203 1064 1064
mp 6609 6812 6822
mp 6599 1064 6823
intro 6824
gen 6825
mp 1849 6595 6826
intro 6827
dne 6828
intro 6829
intro 6830
gen 6831
gen 6832
gen 6833
gen 6834
gen 6835
gen 6836
mp 388 6576 6837
intro 6838
* 334 17
+ 6840 137
s 6841
+ 6842 1
= 6843 6841
imp 6844 89
all 6845
imp 6846 89
spec 191 340 1064
* 334 5
+ 6849 122
+ 6850 1
= 6851 6841
imp 6852 89
all 6853
imp 6854 89
= 6843 6850
imp 6856 89
all 6857
imp 6858 89
* 6711 122
+ 6860 285
s 6861
+ 6862 1
* 6711 17
+ 6864 137
= 6863 6865
imp 6866 89
all 6867
imp 6868 89
+ 6865 1
= 6870 5
imp 6871 89
all 6872
imp 6873 89
= 6863 5
imp 6875 89
all 6876
imp 6877 89
imp 6874 6878
imp 6869 6879
* 6725 137
+ 6881 825
s 6882
+ 6883 1
= 6884 17
imp 6885 89
all 6886
imp 6887 89
= 6884 5
imp 6889 89
all 6890
imp 6891 89
imp 118 6892
imp 6888 6893
all 6894
s 340
spec 135 6896 1064
spec 6895 343 6897
spec 6880 340 6898
+ 6840 334
+ 6900 1
= 6901 6850
imp 6902 89
all 6903
imp 6904 89
= 6843 6900
imp 6906 89
all 6907
imp 6908 89
+ 6860 6711
= 6863 6910
imp 6911 89
all 6912
imp 6913 89
+ 6910 1
= 6915 5
imp 6916 89
all 6917
imp 6918 89
imp 6919 6878
imp 6914 6920
spec 6895 6151 6897
spec 6921 343 6922
+ 6840 332
+ 6924 1
= 6925 6900
imp 6926 89
all 6927
imp 6928 89
= 6843 6924
imp 6930 89
all 6931
imp 6932 89
+ 6860 334
= 6863 6934
imp 6935 89
all 6936
imp 6937 89
+ 6934 1
= 6939 5
imp 6940 89
all 6941
imp 6942 89
imp 6943 6878
imp 6938 6944
+ 339 354
spec 6895 6946 6897
spec 6945 6151 6947
= 6896 6946
= 6842 1
imp 6950 6878
spec 120 6896 1064
spec 6951 6946 6952
= 1 6924
addS 339 122
law 6955
refl 6946
law 6957
subst 6954 6946 6896 6956 6958
mp 6949 6953 6959
mp 6933 6948 6960
+ 6840 1
= 6962 6840
imp 6963 89
all 6964
imp 6965 89
+ 6860 1
= 6967 6860
imp 6968 89
all 6969
imp 6970 89
+ 6860 5
= 6939 6972
imp 6973 89
all 6974
imp 6975 89
imp 6816 6976
imp 6971 6977
+ 6881 1
= 6979 6881
imp 6980 89
all 6981
imp 6982 89
+ 6881 17
+ 6984 1
+ 6881 5
= 6985 6986
imp 6987 89
all 6988
imp 6989 89
imp 118 6990
imp 6983 6991
all 6992
s 1711
* 6994 285
+ 6995 1
= 6996 122
imp 6997 89
all 6998
imp 6999 89
+ 6995 17
+ 7001 1
= 7002 145
imp 7003 89
all 7004
imp 7005 89
imp 118 7006
imp 7000 7007
all 7008
all 7009
spec 154 339 1064
spec 7010 339 7011
spec 6993 354 7012
spec 6978 332 7013
spec 107 339 1064
mp 6966 7014 7015
mp 338 7016 1064
mp 6929 6961 7017
mp 6909 6923 7018
+ 6849 1
= 7020 6850
imp 7021 89
all 7022
imp 7023 89
= 6901 6849
imp 7025 89
all 7026
imp 7027 89
= 6915 6864
imp 7029 89
all 7030
imp 7031 89
+ 6864 1
= 7033 5
imp 7034 89
all 7035
imp 7036 89
imp 7037 6919
imp 7032 7038
+ 6881 6725
+ 7040 1
= 7041 17
imp 7042 89
all 7043
imp 7044 89
= 7041 5
imp 7046 89
all 7047
imp 7048 89
imp 118 7049
imp 7045 7050
all 7051
spec 135 6151 1064
spec 7052 342 7053
spec 7039 343 7054
* 334 178
+ 7056 1
= 7057 6849
imp 7058 89
all 7059
imp 7060 89
= 6901 7056
imp 7062 89
all 7063
imp 7064 89
* 6711 354
= 6915 7066
imp 7067 89
all 7068
imp 7069 89
+ 7066 1
= 7071 5
imp 7072 89
all 7073
imp 7074 89
imp 7075 6919
imp 7070 7076
spec 7052 6147 7053
spec 7077 342 7078
= 6151 6147
= 6900 1
imp 7081 6919
spec 120 6151 1064
spec 7082 6147 7083
= 1 7056
mulS 332 5
law 7086
refl 6147
law 7088
subst 7085 6147 6151 7087 7089
mp 7080 7084 7090
mp 7065 7079 7091
= 6658 334
imp 7093 89
all 7094
imp 7095 89
= 6712 6711
imp 7097 89
all 7098
imp 7099 89
* 6711 5
= 7071 7101
imp 7102 89
all 7103
imp 7104 89
imp 2990 7105
imp 7100 7106
= 6726 6725
imp 7108 89
all 7109
imp 7110 89
* 6725 17
+ 7112 1
* 6725 5
= 7113 7114
imp 7115 89
all 7116
imp 7117 89
imp 118 7118
imp 7111 7119
all 7120
+ 6994 1
= 7122 122
imp 7123 89
all 7124
imp 7125 89
* 6994 17
+ 7127 1
= 7128 158
imp 7129 89
all 7130
imp 7131 89
imp 118 7132
imp 7126 7133
all 7134
all 7135
spec 167 332 1064
spec 7136 332 7137
spec 7121 6 7138
spec 7107 1 7139
spec 107 332 1064
mp 7096 7140 7141
mp 196 7142 1064
mp 7061 7092 7143
mp 7028 7055 7144
= 343 343
spec 7022 17 1064
refl 343
law 7148
mp 7146 7147 7149
intro 7150
mp 7024 7145 7151
mp 6905 7019 7152
mp 6859 6899 7153
= 343 340
= 6850 1
imp 7156 6874
spec 120 343 1064
spec 7157 340 7158
= 1 6841
refl 340
law 7161
subst 7160 340 285 1064 7162
subst 7156 285 340 7163 1064
mp 7155 7159 7164
mp 6855 7154 7165
mp 6847 6848 7166
intro 7167
imp 214 89
spec 330 1 1064
spec 329 5 7170
mp 7169 7171 1064
mp 196 7168 7172
intro 7173
dne 7174
intro 7175
intro 7176
intro 7177
gen 7178
gen 7179
gen 7180
gen 7181
gen 7182
gen 7183
mp 353 6839 7184
intro 7185
imp 2234 89
spec 220 1 1064
spec 219 5 7188
mp 214 7189 5484
imp 377 131
spec 120 5 1064
spec 7191 1 7192
subst 2234 1 5 1064 2277
mp 114 7193 7194
mp 118 1064 7195
intro 7196
mp 7187 7190 7197
intro 7198
gen 7199
gen 7200
mp 331 7186 7201
intro 7202
spec 208 1 1064
mp 202 7204 3907
intro 7205
gen 7206
mp 324 7203 7207
intro 7208
imp 565 377
imp 298 7210
spec 273 5 1064
spec 7211 1 7212
mp 304 1064 1064
intro 7214
intro 7215
mp 306 1064 7216
intro 7217
dne 7218
mp 301 1064 1064
intro 7220
intro 7221
mp 303 7219 7222
intro 7223
dne 7224
spec 300 1 7225
mp 294 1064 1064
intro 7227
intro 7228
mp 315 1064 7229
intro 7230
dne 7231
mp 294 7226 7232
mp 313 1064 1064
intro 7234
intro 7235
mp 315 1064 7236
intro 7237
dne 7238
mp 298 1064 1064
intro 7240
intro 7241
mp 312 7239 7242
intro 7243
dne 7244
mp 298 7233 7245
mp 256 7213 7246
mp 310 1064 1064
intro 7248
intro 7249
mp 312 7239 7250
intro 7251
dne 7252
spec 309 5 7253
mp 279 1064 1064
intro 7255
intro 7256
mp 306 1064 7257
intro 7258
dne 7259
mp 279 7254 7260
mp 284 1064 1064
intro 7262
intro 7263
mp 303 7219 7264
intro 7265
dne 7266
mp 284 7261 7267
mp 270 7247 7268
intro 7269
intro 7270
gen 7271
gen 7272
gen 7273
gen 7274
mp 322 7209 7275
intro 7276
imp 5480 377
imp 131 7278
spec 224 5 1064
spec 7279 1 7280
imp 202 131
imp 298 7282
spec 259 5 1064
spec 7283 1 7284
mp 256 7285 1064
mp 202 7286 1064
mp 118 7281 7287
spec 259 1 1064
spec 258 5 7289
mp 270 7290 1064
mp 1341 7291 1064
mp 214 7288 7292
mp 114 1064 7293
intro 7294
subst 114 0 5 2587 1064
intro 7296
= 48 17
imp 7298 89
all 7299
imp 7300 89
spec 265 5 1064
subst 565 1 0 1064 1064
mp 7301 7302 7303
mp 390 7297 7304
subst 2234 1 5 7305 2277
mp 114 1064 7306
intro 7307
mp 202 7295 7308
intro 7309
dne 7310
mp 114 1064 7311
intro 7312
subst 377 0 1 3905 1064
intro 7314
spec 265 1 1064
subst 270 5 0 1064 1064
mp 264 7316 7317
mp 201 7315 7318
mp 114 1064 7319
intro 7320
mp 1341 7313 7321
intro 7322
dne 7323
intro 7324
intro 7325
gen 7326
gen 7327
mp 274 7277 7328
intro 7329
subst 6441 48 5 1064 6438
subst 377 48 0 6442 7331
mp 390 1064 7332
intro 7333
gen 7334
mp 263 1064 7335
intro 7336
dne 7337
intro 7338
gen 7339
mp 266 7330 7340
intro 7341
all 447
imp 7343 89
= 123 158
imp 7345 89
all 7346
imp 7347 89
= 138 156
imp 7349 89
all 7350
imp 7351 89
= 157 5
imp 7353 89
all 7354
imp 7355 89
imp 7356 2980
imp 7352 7357
imp 118 5328
imp 5255 7359
all 7360
spec 135 17 1064
spec 7361 70 7362
spec 7358 5 7363
= 138 370
imp 7365 89
all 7366
imp 7367 89
imp 245 7368
spec 251 17 1064
spec 7369 1 7370
mp 245 7371 3842
mp 7348 7364 7372
imp 4276 7356
spec 120 70 1064
spec 7374 5 7375
mp 253 7376 1064
mp 7344 7373 7377
intro 7378
= 158 280
subst 7380 1 0 1064 4291
subst 4276 3365 0 3381 7381
subst 377 70 0 7382 4292
mp 390 1064 7383
intro 7384
mp 202 7379 7385
mp 127 1064 7386
intro 7387
gen 7388
mp 255 1064 7389
intro 7390
dne 7391
intro 7392
intro 7393
gen 7394
gen 7395
mp 260 7342 7396
intro 7397
* 17 51
+ 7399 1
= 7400 69
imp 7401 89
all 7402
imp 7403 89
= 25 7399
imp 7405 89
all 7406
imp 7407 89
* 122 51
= 123 7409
imp 7410 89
all 7411
imp 7412 89
+ 7409 1
= 7414 5
imp 7415 89
all 7416
imp 7417 89
imp 7418 131
imp 7413 7419
imp 118 2980
imp 5635 7421
all 7422
* 5 51
spec 135 5 1064
spec 7423 7424 7425
spec 7420 59 7426
= 5 7424
spec 7191 7424 7192
= 1 7399
spec 53 5 1064
refl 7424
law 7432
subst 7430 7424 5 7431 7433
mp 7428 7429 7434
mp 7408 7427 7435
= 7414 158
imp 7437 89
all 7438
imp 7439 89
imp 245 7440
imp 2851 7441
= 138 137
imp 7443 89
all 7444
imp 7445 89
= 157 370
imp 7447 89
all 7448
imp 7449 89
imp 118 7450
imp 7446 7451
all 7452
= 3433 158
imp 7454 89
all 7455
imp 7456 89
imp 118 7457
imp 6623 7458
all 7459
all 7460
spec 167 5 1064
spec 7461 5 7462
spec 7453 51 7463
spec 7442 1 7464
mp 2847 7465 2873
mp 245 7466 1064
mp 7404 7436 7467
intro 7468
gen 7469
gen 7470
mp 252 7398 7471
intro 7472
imp 127 89
= 231 230
= 123 137
imp 7476 89
all 7477
imp 7478 89
= 230 1365
imp 7480 3044
imp 7479 7481
= 1365 231
imp 7483 376
imp 5635 7484
all 7485
spec 236 5 1064
spec 7486 17 7487
spec 7482 1 7488
imp 2980 89
imp 7490 2953
spec 216 17 1064
spec 7491 5 7492
mp 7474 7493 1064
mp 787 7489 7494
* 122 6
= 1 7496
refl 230
law 7498
subst 7497 230 231 1064 7499
mp 7475 7495 7500
subst 536 5 17 7501 2586
mp 37 1064 7502
intro 7503
= 1365 230
imp 7505 6489
imp 142 7506
= 1855 231
imp 7508 3658
imp 5255 7509
all 7510
spec 236 17 1064
spec 7511 5 7512
spec 7507 1 7513
mp 127 7514 1064
mp 232 7515 1064
mp 37 1064 7516
intro 7517
mp 7474 7504 7518
intro 7519
dne 7520
intro 7521
gen 7522
gen 7523
gen 7524
mp 240 7473 7525
intro 7526
* 1 6
= 7528 0
= 137 138
+ 137 0
= 1 7531
refl 3376
law 7533
subst 7532 3376 122 3378 7534
subst 7530 0 1 3905 7535
subst 5349 123 17 1064 7536
intro 7537
= 6153 0
= 2262 0
imp 7540 201
spec 228 64 1064
spec 7541 1 7542
+ 2261 5
= 7544 1
* 5 178
= 1 7546
mulS 1 5
law 7548
refl 7528
law 7550
subst 7547 7528 6153 7549 7551
subst 7545 7528 0 1064 7552
mp 7539 7543 7553
mp 201 7538 7554
intro 7555
+ 7496 7528
+ 7496 0
= 7557 7558
+ 1 7546
= 7560 1288
= 7546 0
imp 7561 7562
* 17 354
+ 1 7564
= 7565 13
= 7564 5
imp 7566 7567
all 7568
spec 46 7528 1064
spec 7569 0 7570
spec 7563 7496 7571
* 137 178
+ 7573 7546
= 7574 1
* 123 6
* 5107 178
= 7577 1
* 17 6
* 122 178
= 7580 1
+ 7573 0
= 1 7582
add0 7496
law 7584
refl 7558
law 7586
subst 7583 7558 7496 7585 7587
= 1 7573
refl 7496
law 7590
subst 7589 7496 7579 1064 7591
subst 7581 7496 7558 7588 7592
* 1 178
= 7577 7594
refl 7576
law 7596
subst 7595 123 17 1064 7597
subst 7578 7579 7558 7593 7598
+ 1527 122
+ 64 7600
+ 1 7601
= 1 7577
* 4762 5683
+ 5 137
+ 51 17
* 7605 7606
= 7607 1
+ 1 64
+ 7609 7600
+ 5 2261
+ 7611 1
+ 5 2262
= 7612 7613
spec 23 1 1064
spec 22 64 7615
spec 7614 7600 7616
* 1 5683
* 122 5683
+ 7618 7619
* 5 7606
* 137 7606
+ 7621 7622
= 7623 1
+ 7609 7619
+ 7611 7622
= 7626 7612
= 7622 1
+ 122 1527
spec 4376 1527 4377
+ 7409 158
* 137 51
+ 7632 156
= 7633 1
+ 122 158
+ 137 156
= 7636 138
refl 7635
law 7638
subst 7637 158 1527 1575 7639
+ 1 156
= 7633 7641
spec 53 122 1064
refl 7631
law 7644
subst 7642 7409 122 7643 7645
subst 7634 7635 7629 7640 7646
* 137 241
+ 7632 275
= 7648 7649
* 285 8
+ 618 286
= 7651 7652
all 7653
spec 74 122 1064
spec 7654 51 7655
spec 7650 5 7656
subst 7628 7631 7629 7647 7657
subst 7628 7629 7600 7630 7658
refl 7625
law 7660
subst 7627 7619 7600 7659 7661
+ 1 7622
= 7623 7663
= 7621 1
+ 52 64
+ 7424 2261
+ 1 2261
= 7667 7668
spec 53 1 1064
refl 7666
law 7671
subst 7669 52 1 7670 7672
* 5 241
+ 7424 59
= 7674 7675
spec 74 1 1064
spec 73 51 7677
spec 7676 5 7678
subst 7665 7666 7609 7673 7679
refl 7620
law 7681
subst 7664 7618 7609 7680 7682
subst 7624 7625 7610 7662 7683
* 7605 1
+ 59 275
= 7685 7686
spec 80 1 1064
spec 79 122 7688
spec 7687 5683 7689
subst 7608 7620 7610 7684 7690
subst 7608 7610 7602 7617 7691
* 4762 6
* 7605 178
= 7694 7685
refl 7693
law 7696
subst 7695 6 5683 5701 7697
spec 4376 1 4377
subst 7595 123 4762 7699 7597
subst 7578 7693 7604 7698 7700
subst 7578 7604 7602 7692 7701
subst 7603 7576 7602 7702 7597
+ 7600 7609
+ 844 137
+ 7705 7611
= 7706 1
+ 64 122
+ 1 7708
+ 1527 7709
+ 2261 137
+ 5 7711
+ 844 7712
= 7713 1
+ 1527 7708
+ 1 7715
+ 844 7711
+ 5 7717
= 7718 8
+ 844 2262
+ 844 1
+ 2261 7721
= 7720 7722
+ 1524 8
+ 1524 1
+ 5 7725
= 7724 7726
all 7727
spec 34 1527 1064
spec 7728 64 7729
spec 7723 122 7730
refl 7716
law 7732
subst 7719 7715 7601 7731 7733
+ 844 8
+ 5 7721
= 7735 7736
spec 7728 1 7729
spec 7737 7708 7738
subst 7714 7716 7602 7734 7739
+ 122 7609
+ 1527 7741
+ 137 7611
+ 844 7743
= 7744 7721
= 7743 1
+ 122 64
+ 1 7747
+ 137 2261
+ 5 7749
= 7750 8
spec 4376 64 4377
refl 7748
law 7753
subst 7751 7747 7708 7752 7754
+ 137 8
+ 5 138
= 7756 7757
+ 285 8
+ 5 4485
= 7759 7760
all 7761
spec 34 122 1064
spec 7762 1 7763
spec 7758 64 7764
subst 7746 7748 7709 7755 7765
refl 7742
law 7767
subst 7745 7741 7709 7766 7768
+ 7705 1
+ 844 138
= 7770 7771
+ 1524 5
+ 7773 1
= 7774 7724
all 7775
spec 23 1527 1064
spec 7776 122 7777
spec 7772 7609 7778
subst 7707 7742 7710 7769 7779
subst 7707 7710 7602 7740 7780
+ 7600 7528
+ 7705 7546
= 7783 7770
= 7546 1
= 7546 59
subst 7786 6 5683 5701 7551
subst 7785 7618 7609 7680 7787
refl 7782
law 7789
subst 7784 7528 7609 7788 7790
= 7574 7560
= 7573 1
= 7573 275
subst 7794 6 5683 5701 7591
subst 7793 7619 7600 7659 7795
refl 7557
law 7797
subst 7792 7496 7600 7796 7798
subst 7575 7782 7704 7791 7799
subst 7575 7704 7602 7781 7800
subst 7575 7602 7576 7703 7801
subst 7575 7576 7558 7599 7802
mp 7559 7572 7803
mp 7529 7556 7804
mp 6489 1064 7805
intro 7806
gen 7807
mp 126 1064 7808
intro 7809
dne 7810
intro 7811
intro 7812
gen 7813
gen 7814
gen 7815
mp 237 7527 7816
intro 7817
+ 5 203
= 7819 0
= 203 0
imp 7820 7821
imp 227 7822
all 7823
= 1288 0
imp 7825 862
ind 227
mp 7826 7827 3899
= 9 0
nz 8
law 7830
s 18
= 7832 1
+ 17 6
= 1 7834
addS 5 1
law 7836
refl 7819
law 7838
subst 7835 7819 9 7837 7839
subst 7833 7819 0 1064 7840
mp 7829 7831 7841
intro 7842
dne 7843
intro 7844
intro 7845
gen 7846
mp 7824 7828 7847
gen 7848
mp 229 7818 7849
intro 7850
= 179 17
imp 7852 89
all 7853
imp 7854 89
spec 191 5 1064
spec 5728 1 5729
spec 2992 5 7857
imp 378 2990
imp 131 7859
spec 220 5 1064
spec 7860 1 7861
mp 118 7862 1064
mp 197 7863 1064
mp 196 7858 7864
mp 214 7865 1064
mp 7855 7856 7866
intro 7867
dne 7868
intro 7869
intro 7870
gen 7871
gen 7872
mp 225 7851 7873
intro 7874
mp 202 7204 1064
= 333 122
imp 7877 89
all 7878
imp 7879 89
spec 7878 1 1064
+ 332 5
= 7882 1
= 1 143
refl 145
law 7885
subst 7884 145 17 1064 7886
subst 517 17 145 7887 5218
= 7882 138
+ 51 4762
+ 122 203
+ 137 6
= 1 7892
= 7892 1
+ 122 241
+ 137 5683
= 7896 1
+ 51 123
+ 51 5107
= 7899 241
refl 7898
law 7901
subst 7900 123 4762 7699 7902
+ 137 241
+ 51 138
= 7904 7905
spec 7762 51 7763
spec 7906 1 7907
subst 7897 7898 7890 7903 7908
= 7892 138
refl 7891
law 7911
subst 7910 203 241 5756 7912
subst 7894 7895 7890 7909 7913
subst 7893 7891 7890 7914 7912
+ 51 122
+ 7916 1
+ 51 137
+ 7918 5
= 7919 1
+ 7918 1
= 7921 7905
+ 5683 1
+ 51 8
= 7923 7924
all 7925
spec 23 51 1064
spec 7926 122 7927
spec 7922 1 7928
subst 7920 7898 7890 7903 7929
= 7882 13
= 332 1
spec 4376 51 4377
= 1 5662
= 5662 1
s 3376
s 7531
= 7937 203
refl 7936
law 7939
subst 7938 3376 122 3378 7940
addS 122 0
law 7942
subst 7935 7936 354 7941 7943
refl 5649
law 7945
subst 7934 5649 354 7944 7946
subst 7932 5649 7916 7933 7947
refl 355
law 7949
subst 7931 354 7916 7948 7950
subst 7883 7917 7890 7930 7951
subst 7883 7890 7891 7915 7952
subst 7889 203 5 5886 7953
subst 7883 145 17 7888 7954
mp 2983 7881 7955
intro 7956
mp 7880 1064 7957
intro 7958
gen 7959
mp 206 7876 7960
intro 7961
dne 7962
mp 2986 1064 7963
intro 7964
= 122 123
= 1 3376
add0 17
law 7968
refl 5689
law 7970
subst 7967 5689 17 7969 7971
subst 7966 0 1 3905 7972
subst 3633 25 5 1064 7973
mp 37 1064 7974
intro 7975
dne 7976
mp 2986 1064 7977
intro 7978
mp 202 7965 7979
intro 7980
dne 7981
mp 2986 1064 7982
intro 7983
gen 7984
mp 117 1064 7985
intro 7986
dne 7987
intro 7988
intro 7989
gen 7990
gen 7991
mp 221 7875 7992
intro 7993
imp 196 89
= 8 178
imp 7996 89
all 7997
imp 7998 89
imp 7995 7999
all 8000
imp 216 8001
all 8002
imp 112 89
imp 8004 472
all 8005
ind 216
mp 112 1064 3837
intro 8008
dne 8009
intro 8010
gen 8011
mp 8006 8007 8012
= 8 332
imp 8014 89
all 8015
imp 8016 89
spec 185 1 1064
spec 184 17 8018
spec 7491 1 1064
imp 2980 6603
spec 185 17 1064
spec 8021 1 8022
mp 131 8023 1064
subst 5725 203 5 5886 8024
mp 2986 1064 8025
intro 8026
mp 5476 8020 8027
mp 5480 8019 8028
subst 8017 203 5 5886 8029
mp 2882 1064 8030
intro 8031
gen 8032
mp 206 7876 8033
intro 8034
dne 8035
mp 7999 1064 8036
intro 8037
= 8 354
imp 8039 89
all 8040
imp 8041 89
spec 112 6 1064
subst 8042 0 1 3905 8043
mp 7999 1064 8044
intro 8045
mp 202 8038 8046
intro 8047
dne 8048
intro 8049
gen 8050
intro 8051
gen 8052
mp 8003 8013 8053
mp 217 7994 8054
intro 8055
imp 7821 89
= 6 203
imp 8058 89
all 8059
imp 8060 89
imp 8057 8061
imp 208 8062
all 8063
imp 862 89
= 0 203
imp 8066 89
all 8067
imp 8068 89
imp 8065 8069
ind 208
mp 862 1064 2342
intro 8072
dne 8073
intro 8074
mp 8070 8071 8075
= 203 203
spec 8059 1 1064
refl 203
law 8079
mp 8077 8078 8080
intro 8081
intro 8082
intro 8083
gen 8084
mp 8064 8076 8085
mp 209 8056 8086
intro 8087
mp 196 7858 1064
spec 120 1 1064
spec 119 5 8090
subst 536 5 1 1064 2586
mp 2234 8091 8092
mp 214 8089 8093
mp 7855 7856 8094
intro 8095
intro 8096
gen 8097
gen 8098
mp 200 8088 8099
intro 8100
nz 1
law 8102
= 7819 4294
+ 1 6
= 8105 1288
= 6 0
imp 8106 8107
+ 1 178
= 8109 13
= 178 5
imp 8110 8111
all 8112
spec 46 203 1064
spec 8113 0 8114
spec 8108 5 8115
= 7834 1
+ 178 5
= 8118 1
= 1 5689
refl 4294
law 8121
subst 8120 4294 5 4296 8122
subst 8119 5 4294 8123 1064
+ 51 13
= 1 8118
+ 7606 5
= 8127 1
+ 51 18
= 8129 241
refl 7924
law 8131
subst 8130 8 13 5197 8132
+ 7606 1
+ 51 25
= 8134 8135
spec 7926 5 7927
spec 8136 1 8137
subst 8128 7924 8125 8133 8138
= 8118 13
refl 7
law 8141
subst 8140 6 5683 5701 8142
subst 8119 7923 8125 8139 8143
subst 8126 7 8125 8144 8142
+ 5 241
+ 17 5683
= 8147 1
+ 17 241
= 8149 8135
+ 122 8
+ 5 123
= 8151 8152
all 8153
spec 34 5 1064
spec 8154 51 8155
spec 8150 1 8156
subst 8148 7924 8125 8133 8157
= 7834 25
subst 8159 203 241 5756 7839
subst 8117 8146 8125 8158 8160
subst 8117 8125 7 8145 8161
subst 8117 7 4294 8124 8162
mp 8104 8116 8163
mp 7821 8103 8164
mp 89 1064 8165
intro 8166
gen 8167
mp 189 1064 8168
intro 8169
dne 8170
intro 8171
gen 8172
mp 192 8101 8173
intro 8174
spec 5713 1 1064
+ 354 5
= 8177 203
= 1 145
refl 25
law 8180
subst 8179 25 5 1064 8181
subst 536 5 25 8182 2586
= 8177 1
+ 51 42
s 25
s 145
= 1 8187
= 8187 1
+ 42 51
+ 4731 51
= 8191 1
+ 1 7606
= 8146 7924
spec 34 1 1064
spec 33 51 8195
spec 8194 17 8196
+ 1 5621
+ 5 5649
= 8199 8
spec 4763 51 4764
refl 8198
law 8202
subst 8200 5621 7606 8201 8203
+ 4731 1
= 8205 8152
spec 22 17 7615
spec 8206 51 8207
subst 8192 8198 8193 8204 8208
subst 8192 8193 8185 8197 8209
s 42
= 1 8191
+ 42 0
s 8213
+ 4731 0
s 8215
= 8216 203
add0 42
law 8218
refl 8214
law 8220
subst 8217 8213 42 8219 8221
addS 42 0
law 8223
subst 8192 8214 8211 8222 8224
refl 8190
law 8226
subst 8212 8190 8211 8225 8227
= 8187 203
refl 8186
law 8230
subst 8229 25 42 4765 8231
subst 8189 8211 8190 8228 8232
subst 8189 8190 8185 8210 8233
subst 8188 8186 8185 8234 8231
+ 7916 5
= 8236 1
+ 51 145
= 8238 241
refl 8135
law 8240
subst 8239 25 42 4765 8241
= 7917 7898
spec 7926 17 7927
spec 8243 1 8244
subst 8237 8135 8185 8242 8245
= 8177 13
= 354 1
= 1 5649
= 5649 1
= 7936 203
refl 5690
law 8252
subst 8251 5689 17 7969 8253
addS 17 0
law 8255
subst 8250 5690 178 8254 8256
refl 5621
law 8258
subst 8249 5621 178 8257 8259
subst 8248 5621 7606 8201 8260
refl 179
law 8262
subst 8247 178 7606 8261 8263
subst 8184 8134 8185 8246 8264
subst 8184 8185 8186 8235 8265
subst 8178 25 5 8183 8266
mp 180 8176 8267
intro 8268
mp 5715 1064 8269
intro 8270
gen 8271
mp 117 1064 8272
intro 8273
dne 8274
intro 8275
gen 8276
gen 8277
mp 186 8175 8278
intro 8279
spec 140 1 1064
+ 123 5
= 8282 18
= 5235 123
= 5107 122
imp 8284 8285
+ 285 17
+ 8287 1
= 8288 8
= 8287 5
imp 8289 8290
all 8291
spec 40 123 1064
spec 8292 17 8293
spec 8286 5 8294
+ 5107 17
= 8296 1
+ 1 4731
+ 143 5
= 1 8299
= 8299 1
+ 5026 5
= 8302 1
+ 5 4762
spec 8154 1 8155
spec 32 122 8305
+ 17 5107
= 8307 25
refl 8152
law 8309
subst 8308 123 4762 7699 8310
+ 5026 1
+ 17 138
= 8312 8313
= 169 8151
all 8315
spec 23 5 1064
spec 8316 122 8317
spec 8314 1 8318
subst 8303 8152 8304 8311 8319
subst 8303 8304 8298 8306 8320
= 8299 13
refl 169
law 8323
subst 8322 145 4731 5051 8324
subst 8301 8205 8298 8321 8325
subst 8300 169 8298 8326 8324
+ 4762 5
+ 7605 17
= 8329 1
+ 1 145
+ 5 143
= 8332 8
refl 8331
law 8334
subst 8333 145 4731 5051 8335
+ 7605 1
= 8337 7757
spec 22 122 7615
spec 8338 5 8339
subst 8330 8331 8298 8336 8340
= 8296 42
refl 8282
law 8343
subst 8342 123 4762 7699 8344
subst 8297 8328 8298 8341 8345
subst 8297 8298 169 8327 8346
subst 8297 169 18 1064 8347
mp 8283 8295 8348
mp 124 8281 8349
intro 8350
mp 142 1064 8351
intro 8352
gen 8353
mp 172 1064 8354
intro 8355
dne 8356
intro 8357
gen 8358
gen 8359
gen 8360
mp 177 8280 8361
intro 8362
= 6291 156
imp 8364 89
all 8365
imp 8366 89
+ 1532 1
= 8368 1173
imp 8369 89
all 8370
imp 8371 89
+ 1527 275
+ 1173 8373
= 8374 156
spec 8370 8373 1064
+ 844 64
+ 1532 8377
= 8378 2583
+ 825 17
= 1 8380
refl 5246
law 8382
subst 8381 5246 137 1064 8383
subst 3445 137 5246 8384 6760
* 8380 5
+ 844 8386
+ 1532 8387
* 8380 1
= 8388 8389
= 1 5107
refl 123
law 8392
subst 8391 123 17 1064 8393
subst 517 17 123 8394 5218
= 8388 1
+ 1527 1524
+ 1631 8397
+ 64 8398
* 5246 123
* 8380 5107
= 1 8401
= 8401 1
+ 5 285
* 8404 4762
+ 17 825
* 8406 7605
= 8407 1
+ 64 1527
+ 1631 1524
+ 8409 8410
+ 2261 844
+ 1701 2362
+ 8412 8413
= 8414 1
+ 1527 8410
+ 64 8416
+ 844 8413
+ 2261 8418
= 8419 2262
+ 1701 1
+ 844 8421
+ 1701 7721
= 8422 8423
spec 7728 1631 7729
spec 8424 1524 8425
refl 8417
law 8427
subst 8420 8416 8398 8426 8428
+ 8412 1
= 8430 7722
+ 849 5
+ 8432 1
+ 849 8
= 8433 8434
all 8435
spec 23 64 1064
spec 8436 1527 8437
spec 8431 8410 8438
subst 8415 8417 8399 8429 8439
* 5 4762
* 285 4762
+ 8441 8442
* 17 7605
* 825 7605
+ 8444 8445
= 8446 1
+ 8409 8442
+ 8412 8445
= 8449 8430
= 8445 1
+ 286 1173
+ 1448 1532
= 8453 1
+ 1631 1173
+ 1701 1532
= 8456 8421
refl 8455
law 8458
subst 8457 1173 1524 1538 8459
+ 1 1532
= 8453 8461
refl 8452
law 8463
subst 8462 286 1631 1833 8464
subst 8454 8455 8410 8460 8465
* 825 8
+ 1448 1008
= 8467 8468
spec 5534 1 5535
spec 8469 122 8470
subst 8451 8452 8410 8466 8471
refl 8448
law 8473
subst 8450 8442 8410 8472 8474
+ 1 8445
= 8446 8476
= 8444 1
+ 59 1527
+ 69 844
+ 1 844
= 8480 8481
refl 8479
law 8483
subst 8482 59 64 1281 8484
* 122 8
+ 158 280
= 8486 8487
all 8488
spec 74 5 1064
spec 8489 1 8490
spec 72 122 8491
subst 8478 8479 8409 8485 8492
refl 8443
law 8494
subst 8477 8441 8409 8493 8495
subst 8447 8448 8411 8475 8496
* 8406 1
+ 70 1008
= 8498 8499
* 145 1
+ 280 59
= 8501 8502
all 8503
spec 80 5 1064
spec 8504 285 8505
spec 8500 4762 8506
subst 8408 8443 8411 8497 8507
subst 8408 8411 8399 8440 8508
* 8404 123
* 8406 5107
= 8511 8498
refl 8510
law 8513
subst 8512 123 4762 7699 8514
* 1 5107
= 8401 8516
spec 4832 5 4833
refl 8400
law 8519
subst 8517 5246 8404 8518 8520
subst 8403 8510 8405 8515 8521
subst 8403 8405 8399 8509 8522
subst 8402 8400 8399 8523 8520
+ 1631 1527
+ 64 8525
+ 1524 8526
+ 1701 844
+ 2261 8528
+ 2362 8529
= 8530 1
+ 1524 8525
+ 64 8532
+ 2362 8528
+ 2261 8534
= 8535 2262
= 8534 1
+ 1524 1527
+ 1631 8538
+ 2362 844
+ 1701 8540
= 8541 8421
+ 2362 1
+ 1 2362
= 8543 8544
spec 15 1524 1064
spec 8545 1527 8546
refl 8539
law 8548
subst 8542 8538 8397 8547 8549
+ 2362 8421
+ 1701 8543
= 8551 8552
+ 1886 8
+ 1886 1
+ 5 8555
= 8554 8556
all 8557
spec 34 1524 1064
spec 8558 1631 8559
spec 8553 1527 8560
subst 8537 8539 8398 8550 8561
refl 8533
law 8563
subst 8536 8532 8398 8562 8564
+ 2362 2262
+ 2261 8543
= 8566 8567
spec 8558 64 8559
spec 8568 8525 8569
subst 8531 8533 8399 8565 8570
* 5246 1
+ 1527 8572
+ 1524 8573
+ 2362 8387
= 8575 8543
= 8387 1
+ 64 1631
+ 1527 8578
+ 2261 1701
+ 844 8580
= 8581 1
+ 1527 1631
+ 64 8583
+ 844 1701
+ 2261 8585
= 8586 2262
= 7721 8481
spec 15 1527 1064
spec 8588 1631 8589
refl 8584
law 8591
subst 8587 8583 8525 8590 8592
spec 7723 1631 7730
subst 8582 8584 8526 8593 8594
= 8387 7721
= 8386 1
* 8404 1
* 8406 5
= 8599 1
+ 59 286
+ 69 1448
= 8602 1
+ 64 286
+ 2261 1448
= 8605 2262
refl 8604
law 8607
subst 8606 286 1631 1833 8608
= 8602 5503
refl 8601
law 8611
subst 8610 59 64 1281 8612
subst 8603 8604 8578 8609 8613
spec 8500 1 8506
subst 8600 8601 8578 8614 8615
= 8386 64
refl 8572
law 8618
subst 8617 5246 8404 8518 8619
subst 8597 8598 8578 8616 8620
refl 8573
law 8622
subst 8596 8572 8578 8621 8623
subst 8577 8579 8526 8595 8624
refl 8574
law 8626
subst 8576 8573 8526 8625 8627
+ 1 8387
= 8388 8629
+ 1173 8573
refl 8631
law 8632
subst 8630 1173 1524 1538 8633
subst 8396 8574 8527 8628 8634
subst 8396 8527 8399 8571 8635
subst 8396 8399 8400 8524 8636
subst 8390 123 17 8395 8637
subst 8379 5246 137 8385 8638
mp 8375 8376 8639
intro 8640
mp 8372 1064 8641
intro 8642
gen 8643
mp 126 1064 8644
intro 8645
dne 8646
mp 8367 1064 8647
intro 8648
gen 8649
mp 141 1064 8650
intro 8651
dne 8652
intro 8653
intro 8654
gen 8655
gen 8656
gen 8657
gen 8658
mp 168 8363 8659
intro 8660
+ 285 122
+ 8662 1
= 8663 143
imp 8664 89
all 8665
imp 8666 89
+ 825 137
+ 8668 1
= 8669 8662
imp 8670 89
all 8671
imp 8672 89
+ 8662 8
= 8674 143
spec 8671 8 1064
+ 8668 18
= 8677 4762
+ 8380 1
= 8677 8679
= 8677 1
+ 122 285
+ 5 8682
+ 1 8683
+ 5246 123
+ 8380 5107
= 1 8686
= 8686 1
+ 8404 4762
+ 8406 7605
= 8690 1
+ 1 8682
+ 5 8692
spec 32 8682 8305
+ 285 4762
+ 5 8695
+ 825 7605
+ 17 8697
= 8698 25
= 8697 1
+ 1 8662
+ 5 8668
= 8702 8
spec 4832 122 4833
refl 8701
law 8705
subst 8703 8662 8682 8704 8706
+ 1038 8
+ 5 4960
= 8708 8709
all 8710
spec 34 285 1064
spec 8711 1 8712
spec 4722 122 8713
subst 8700 8701 8692 8707 8714
refl 8696
law 8716
subst 8699 8695 8692 8715 8717
+ 8406 1
+ 17 4720
= 8719 8720
spec 8316 285 8317
spec 8721 4762 8722
subst 8691 8696 8693 8718 8723
subst 8691 8693 8684 8694 8724
+ 8404 123
+ 8406 5107
= 8727 8719
refl 8726
law 8729
subst 8728 123 4762 7699 8730
+ 1 5107
= 8686 8732
refl 8685
law 8734
subst 8733 5246 8404 8518 8735
subst 8688 8726 8689 8731 8736
subst 8688 8689 8684 8725 8737
subst 8687 8685 8684 8738 8735
+ 8682 13
+ 137 825
+ 8741 5175
= 8742 1
+ 1 8404
+ 122 8744
+ 5 8406
+ 137 8746
= 8747 1
+ 122 8404
+ 1 8749
+ 137 8406
+ 5 8751
= 8752 8
+ 137 25
= 8754 8313
spec 7762 5 7763
spec 8755 285 8756
refl 8750
law 8758
subst 8753 8749 8683 8757 8759
spec 7758 8404 7764
subst 8748 8750 8684 8760 8761
+ 285 13
+ 122 8763
+ 825 5175
+ 137 8765
= 8766 138
= 8765 1
+ 1 5246
+ 5 8380
= 8770 8
refl 8769
law 8772
subst 8771 5246 8404 8518 8773
spec 4722 5 8713
subst 8768 8769 8744 8774 8775
refl 8764
law 8777
subst 8767 8763 8744 8776 8778
+ 8741 1
+ 137 4720
= 8780 8781
= 5247 7759
all 8783
spec 23 122 1064
spec 8784 285 8785
spec 8782 13 8786
subst 8743 8764 8745 8779 8787
subst 8743 8745 8684 8762 8788
+ 8682 8
+ 8741 18
= 8791 8780
refl 8790
law 8793
subst 8792 8 13 5197 8794
+ 1 18
= 8677 8796
refl 8674
law 8798
subst 8797 8662 8682 8704 8799
subst 8681 8790 8740 8795 8800
subst 8681 8740 8684 8789 8801
subst 8681 8684 8685 8739 8802
subst 8680 123 17 8395 8803
subst 8678 5246 137 8385 8804
mp 8675 8676 8805
intro 8806
mp 8673 1064 8807
intro 8808
gen 8809
mp 126 1064 8810
intro 8811
dne 8812
mp 8667 1064 8813
intro 8814
gen 8815
mp 141 1064 8816
intro 8817
dne 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
gen 8824
mp 155 8661 8825
intro 8826
= 7756 17
spec 6621 8 1064
+ 285 18
= 8830 1
= 8830 13
= 1 8287
refl 5107
law 8834
subst 8833 5107 122 1064 8835
subst 3299 122 5107 8836 6435
+ 1 7605
+ 8287 5
= 1 8839
= 8839 1
+ 17 285
+ 8842 5
= 8843 1
+ 5 4375
spec 32 137 8305
+ 17 5246
= 8847 25
spec 4487 1 4488
refl 7757
law 8850
subst 8848 138 4375 8849 8851
+ 8842 1
+ 17 4485
= 8853 8854
spec 8316 137 8317
spec 8855 1 8856
subst 8844 7757 8845 8852 8857
subst 8844 8845 8838 8846 8858
= 8839 13
spec 4487 5 4488
refl 5235
law 8862
subst 8860 5107 7605 8861 8863
subst 8841 8337 8838 8859 8864
subst 8840 5235 8838 8865 8863
+ 137 13
+ 285 5175
= 8868 1
+ 5 8287
= 8870 8
refl 8732
law 8872
subst 8871 5107 7605 8861 8873
spec 4723 1 4724
spec 7761 5 8875
subst 8869 8732 8838 8874 8876
= 8830 4485
refl 7756
law 8879
subst 8878 8 13 5197 8880
subst 8831 8867 8838 8877 8881
subst 8831 8838 5235 8866 8882
subst 8832 5107 122 8837 8883
subst 8831 123 17 8395 8884
mp 8828 8829 8885
intro 8886
mp 6623 1064 8887
intro 8888
gen 8889
mp 126 1064 8890
intro 8891
dne 8892
mp 5635 1064 8893
intro 8894
gen 8895
mp 126 1064 8896
intro 8897
dne 8898
intro 8899
intro 8900
gen 8901
gen 8902
gen 8903
mp 136 8827 8904
intro 8905
= 4294 1
spec 116 0 1064
= 5689 1
subst 8909 5 1 1064 4296
mp 8907 8908 8910
intro 8911
intro 8912
gen 8913
gen 8914
mp 121 8906 8915
intro 8916
spec 110 1 1064
mp 3 8918 3581
intro 8919
gen 8920
mp 113 8917 8921
intro 8922
= 1288 1
spec 105 0 1064
mp 8924 8925 5748
intro 8926
gen 8927
mp 108 8923 8928
intro 8929
* 1 0
= 8931 0
spec 100 0 1064
mul0 1
law 8934
mp 8932 8933 8935
intro 8936
gen 8937
mp 103 8930 8938
intro 8939
spec 95 1 1064
spec 56 1 1064
mp 56 8941 8942
intro 8943
gen 8944
mp 98 8940 8945
intro 8946
spec 90 51 1064
mp 53 8948 7670
intro 8949
gen 8950
mp 93 8947 8951
intro 8952
* 69 203
* 17 231
= 8954 8955
imp 84 8956
all 8957
* 59 0
* 5 8931
= 8959 8960
ind 84
* 69 0
= 8963 1
= 3365 70
= 1 3885
refl 8931
law 8967
subst 8966 8931 0 8935 8968
refl 3885
law 8970
subst 8965 0 8931 8969 8971
= 1 3365
mul0 5
law 8974
subst 8973 3885 0 8975 8971
subst 3009 3885 8960 8972 8976
mul0 59
law 8978
subst 8964 0 8960 8977 8979
mp 8961 8962 8980
* 400 6
= 8982 1
+ 82 69
* 400 5
+ 8985 400
= 8986 1
+ 83 69
* 122 69
+ 8989 400
= 8990 1
+ 59 5
* 17 8992
+ 69 17
* 122 8994
= 8995 280
= 1 7579
mulS 5 1
law 8998
refl 231
law 9000
subst 8997 231 8992 8999 9001
refl 8993
law 9003
subst 8996 8992 231 9002 9004
= 1 8995
* 122 436
+ 8989 280
= 9007 9008
* 137 8
+ 370 275
= 9010 9011
all 9012
spec 74 17 1064
spec 9013 59 9014
spec 9009 5 9015
subst 9006 8993 8988 9016 9004
subst 8991 8993 8955 9005 9017
+ 1 400
= 8986 9019
refl 8984
law 9021
subst 9020 82 83 1064 9022
subst 8987 8988 8955 9018 9023
mulS 69 1
law 9025
subst 8983 8984 8955 9024 9026
intro 9027
gen 9028
mp 8958 8981 9029
gen 9030
gen 9031
mp 87 8953 9032
intro 9033
* 5207 5
= 9035 1
* 1 18
* 5 5207
= 9038 1
+ 1278 64
+ 1527 2261
= 9041 1
+ 70 64
+ 158 2261
= 9044 414
spec 66 1 1064
spec 65 5 9046
refl 9043
law 9048
subst 9045 64 59 9047 9049
= 9041 7668
spec 65 17 9046
refl 9040
law 9053
subst 9051 1278 70 9052 9054
subst 9042 9043 77 9050 9055
* 5 123
+ 1527 59
= 9057 9058
spec 73 17 7677
spec 9059 5 9060
subst 9039 9040 77 9056 9061
* 5207 1
* 1 5207
= 9063 9064
spec 66 18 1064
spec 9065 1 9066
subst 9036 9037 77 9062 9067
gen 9068
gen 9069
gen 9070
mp 81 9034 9071
intro 9072
* 17 7819
+ 69 230
= 9074 9075
imp 72 9076
all 9077
* 5 1288
+ 59 3885
= 9079 9080
ind 72
* 17 4294
= 9083 1
= 69 1
+ 59 0
+ 69 0
= 9087 436
refl 9086
law 9089
subst 9088 0 3885 8976 9090
= 1 9087
add0 59
law 9093
subst 9092 9086 59 9094 9090
subst 9085 9086 9080 9091 9095
= 9083 70
refl 9079
law 9098
subst 9097 1288 1 5748 9099
subst 9084 59 9080 9096 9100
mp 9081 9082 9101
* 122 7834
= 9103 1
* 17 9
* 122 7832
= 9106 1
+ 68 17
* 122 18
+ 9109 122
= 9110 1
+ 71 17
+ 400 158
+ 9113 122
= 9114 1
+ 70 17
+ 69 9116
+ 158 122
+ 400 9118
= 9119 401
mulS 17 1
law 9121
subst 7497 230 9116 9122 7499
refl 9117
law 9124
subst 9120 9116 230 9123 9125
+ 9113 1
+ 400 414
= 9127 9128
+ 3640 1
+ 360 8
= 9130 9131
all 9132
spec 23 69 1064
spec 9133 70 9134
spec 9129 17 9135
subst 9115 9117 9075 9126 9136
= 9110 4762
refl 9108
law 9139
subst 9138 68 71 1064 9140
subst 9111 9112 9075 9137 9141
mulS 17 8
law 9143
subst 9107 9108 9075 9142 9144
= 9103 280
refl 9074
law 9147
subst 9146 7819 9 7837 9148
subst 9104 9105 9075 9145 9149
intro 9150
gen 9151
mp 9078 9102 9152
gen 9153
gen 9154
mp 75 9073 9155
intro 9156
* 203 5
= 231 9158
imp 65 9159
all 9160
= 8931 48
ind 65
= 3885 1
subst 9164 0 48 6443 8935
mp 9162 9163 9165
= 7579 1
= 8994 1
+ 64 5
* 6 17
= 1 9170
spec 62 1 1064
spec 61 5 9172
refl 9158
law 9174
subst 9171 9158 9169 9173 9175
= 8994 42
refl 8992
law 9178
subst 9177 59 64 1064 9179
subst 9168 9169 9158 9176 9180
subst 9167 8992 9158 9181 8999
intro 9182
gen 9183
mp 9161 9166 9184
gen 9185
mp 67 9157 9186
intro 9187
* 6 203
+ 231 203
= 9189 9190
imp 61 9191
all 9192
+ 8931 0
= 6022 9194
ind 61
= 6026 1
+ 3885 0
= 1 9198
add0 8931
law 9200
refl 9194
law 9202
subst 9199 9194 8931 9201 9203
subst 3009 8931 9194 9204 8969
subst 9197 0 9194 9205 6030
mp 9195 9196 9206
* 178 6
= 9208 1
+ 6649 178
= 9210 1
+ 60 6
+ 69 5
+ 9213 178
= 9214 1
+ 60 5
s 9216
+ 9213 17
s 9218
= 9219 1
+ 8992 1
s 9221
+ 8994 5
s 9223
= 9224 1
+ 8992 203
+ 8994 6
= 9227 8105
refl 9226
law 9229
subst 9228 8992 231 9002 9230
= 1 9227
addS 8992 1
law 9233
subst 9232 9226 9222 9234 9230
subst 9225 9226 9190 9231 9235
= 9219 203
+ 9213 1
+ 436 5
= 9238 9239
+ 3572 1
+ 401 5
= 9241 9242
all 9243
spec 29 59 1064
spec 9244 1 9245
spec 9240 5 9246
refl 9217
law 9248
subst 9237 9216 9221 9247 9249
subst 9220 9222 9190 9236 9250
addS 60 5
law 9252
subst 9215 9217 9190 9251 9253
= 9210 8109
subst 9255 58 60 1064 6163
subst 9211 9212 9190 9254 9256
mulS 6 1
law 9258
subst 9209 6161 9190 9257 9259
intro 9260
gen 9261
mp 9193 9207 9262
gen 9263
mp 63 9188 9264
intro 9265
* 51 203
= 9267 203
imp 56 9268
all 9269
* 51 0
= 9271 0
ind 56
mul0 51
law 9274
mp 9272 9273 9275
* 51 6
= 9277 1
+ 55 51
+ 1146 51
= 9280 1
+ 55 0
s 9282
+ 1146 0
s 9284
= 9285 1
s 55
s 1146
= 9288 203
refl 9287
law 9290
subst 9289 55 1 1064 9291
= 9285 203
add0 55
law 9294
refl 9283
law 9296
subst 9293 9282 55 9295 9297
subst 9286 9287 203 9292 9298
addS 55 0
law 9300
subst 9281 9283 203 9299 9301
mulS 51 1
law 9303
subst 9278 9279 203 9302 9304
intro 9305
gen 9306
mp 9270 9276 9307
mp 57 9266 9308
intro 9309
= 7424 1
+ 8931 1
+ 3885 5
= 9313 1
= 9313 13
refl 9312
law 9316
subst 9315 8931 0 8935 9317
subst 9314 2 1 3581 9318
mulS 1 0
law 9320
subst 9311 9312 1 9319 9321
gen 9322
mp 54 9310 9323
intro 9324
* 0 203
= 9326 0
imp 49 9327
all 9328
* 0 0
= 9330 0
ind 49
mul0 0
law 9333
mp 9331 9332 9334
* 0 6
= 9336 1
+ 48 0
+ 872 0
= 9339 1
add0 48
law 9341
subst 9340 48 0 1064 9342
mulS 0 1
law 9344
subst 9337 9338 0 9343 9345
intro 9346
gen 9347
mp 9329 9335 9348
mp 50 9325 9349
intro 9350
= 123 25
imp 9352 6489
= 138 8
imp 9354 3658
all 9355
spec 40 17 1064
spec 9356 5 9357
spec 9353 1 9358
= 145 1
= 4731 1
spec 14 5 5739
subst 9361 13 8 9362 1064
subst 9360 42 8 9363 4765
mp 36 9359 9364
intro 9365
gen 9366
gen 9367
gen 9368
mp 47 9351 9369
intro 9370
+ 17 203
= 9372 7819
imp 9373 37
imp 38 9374
all 9375
= 4294 1288
imp 9377 114
ind 38
subst 8909 1288 1 5748 1064
subst 377 4294 1 9380 8123
intro 9381
mp 9378 9379 9382
= 8186 9
inj 25 8
law 9385
+ 122 6
= 9387 1
subst 9388 7819 9 7837 1064
= 1 9387
addS 17 1
law 9391
refl 9372
law 9393
subst 9390 9372 8186 9392 9394
subst 8189 9372 9 9389 9395
mp 9384 9386 9396
mp 36 1064 9397
intro 9398
intro 9399
gen 9400
mp 9376 9383 9401
gen 9402
gen 9403
mp 41 9371 9404
intro 9405
+ 122 18
= 9407 1
+ 5207 5
= 9409 1
+ 5175 1
+ 5301 1
+ 17 123
= 9412 9413
spec 8316 17 8317
spec 9414 1 9415
= 9409 13
spec 4763 5 4764
refl 19
law 9419
subst 9417 18 5175 9418 9420
subst 9410 9411 31 9416 9421
= 1 9409
+ 5207 1
+ 122 25
= 9424 9425
= 5235 7756
all 9427
spec 23 17 1064
spec 9428 5 9429
spec 9426 1 9430
subst 9423 19 20 9431 9420
subst 9408 19 31 9422 9432
gen 9433
gen 9434
gen 9435
mp 35 9406 9436
intro 9437
+ 17 13
+ 145 17
= 1 9440
spec 9428 1 9429
spec 8315 5 9442
refl 26
law 9444
subst 9441 26 9439 9443 9445
= 9407 123
refl 20
law 9448
subst 9447 8 13 5197 9449
subst 9408 9439 26 9446 9450
subst 9410 20 26 9451 9431
gen 9452
gen 9453
gen 9454
mp 30 9438 9455
intro 9456
+ 18 203
+ 17 7819
= 9458 9459
imp 21 9460
all 9461
+ 8 0
+ 5 1288
= 9463 9464
ind 21
+ 18 0
= 9467 1
= 18 25
= 1 4294
refl 1288
law 9471
subst 9470 1288 1 5748 9472
refl 8
law 9474
subst 9469 1 1288 9473 9475
add0 8
law 9477
subst 9468 8 9464 9476 9478
mp 9465 9466 9479
+ 5207 6
= 9481 1
s 19
s 9409
= 9484 1
s 20
s 9407
= 9487 1
+ 17 9
+ 122 7832
= 9490 123
refl 9489
law 9492
subst 9491 9 7819 7840 9493
= 1 9490
addS 17 8
law 9496
subst 9495 9489 9486 9497 9493
subst 9488 9489 9459 9494 9498
= 9484 203
refl 9483
law 9501
subst 9500 19 20 1064 9502
subst 9485 9486 9459 9499 9503
addS 18 1
law 9505
subst 9482 9483 9459 9504 9506
intro 9507
gen 9508
mp 9462 9480 9509
gen 9510
gen 9511
mp 24 9457 9512
intro 9513
+ 203 5
= 7819 9515
imp 14 9516
all 9517
= 1288 2
ind 14
= 1 5236
refl 2
law 9522
subst 9521 2 1 3581 9523
subst 8907 1 2 9524 5748
mp 9519 9520 9525
s 13
+ 6 17
= 1 9528
spec 11 1 1064
spec 10 5 9530
refl 9515
law 9532
subst 9529 9515 9527 9531 9533
= 7832 203
refl 9
law 9536
subst 9535 8 13 1064 9537
subst 7833 9527 9515 9534 9538
subst 8117 9 9515 9539 7837
intro 9540
gen 9541
mp 9518 9526 9542
gen 9543
mp 16 9514 9544
intro 9545
+ 6 203
s 7819
= 9547 9548
imp 10 9549
all 9550
+ 203 0
= 9552 5745
ind 10
+ 6 0
= 9555 1
subst 8058 1 1288 9473 8080
add0 203
law 9558
subst 9556 203 5745 9557 9559
mp 9553 9554 9560
+ 178 6
= 9562 1
s 7
s 8118
= 9565 1
s 9
s 7832
= 9568 203
refl 9567
law 9570
subst 9569 9 7819 7840 9571
= 9565 203
refl 9564
law 9574
subst 9573 7 9 1064 9575
subst 9566 9567 9548 9572 9576
addS 6 1
law 9578
subst 9563 9564 9548 9577 9579
intro 9580
gen 9581
mp 9551 9561 9582
gen 9583
mp 12 9546 9584
intro 9585
+ 0 203
= 9587 203
imp 3 9588
all 9589
+ 0 0
= 9591 0
ind 3
add0 0
law 9594
mp 9592 9593 9595
+ 0 6
= 9597 1
s 2
s 5236
= 9600 203
refl 9599
law 9602
subst 9601 2 1 1064 9603
addS 0 1
law 9605
subst 9598 9599 203 9604 9606
intro 9607
gen 9608
mp 9590 9596 9609
mp 4 9586 9610"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 7
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 7 result6
    (link Peanis.Theory.pa target part6.rest 4 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = (n0 * n1))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∃ n3 : Nat, ((n0 * n3) = n2)) ∧ ((∃ n3 : Nat, ((n1 * n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 * n4) = n3)) → ((∃ n4 : Nat, ((n1 * n4) = n3)) → (∃ n4 : Nat, ((n2 * n4) = n3))))))) → (n2 = (n0 * n1))))))) :=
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
