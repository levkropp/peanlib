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
v n5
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
= 0 14
imp 20 5
= 1 14
imp 22 5
v n3
* 0 24
v n2
* 1 26
+ 25 27
* 24 26
= 28 29
imp 30 5
imp 23 31
imp 21 32
imp 19 33
all 34
all 35
all 36
all 37"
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
s 137
+ 241 1
= 242 122
imp 243 89
all 244
imp 245 89
s 143
+ 247 1
= 248 145
imp 249 89
all 250
imp 251 89
imp 118 252
imp 246 253
all 254
all 255
all 256
all 257
+ 51 1
= 259 17
imp 260 89
all 261
imp 262 89
= 259 5
imp 264 89
all 265
imp 266 89
= 259 69
imp 268 89
all 269
imp 270 89
imp 267 271
imp 263 272
all 273
all 274
= 25 69
imp 276 89
all 277
imp 278 89
imp 267 279
all 280
all 281
= 70 5
imp 283 89
all 284
imp 285 89
imp 202 118
imp 286 287
all 288
all 289
imp 226 89
all 291
imp 292 89
imp 293 201
all 294
= 59 17
imp 296 89
all 297
imp 298 89
imp 299 299
imp 102 300
all 301
imp 302 89
imp 92 303
imp 304 89
imp 305 89
imp 102 306
imp 307 89
all 308
imp 267 207
all 310
= 259 6
imp 312 89
all 313
imp 314 89
all 315
s 122
= 7 317
imp 318 89
all 319
imp 320 89
* 317 1
+ 322 5
= 323 17
imp 324 89
all 325
imp 326 89
imp 327 89
imp 321 328
imp 329 89
imp 330 89
all 331
imp 332 89
all 333
all 334
= 7 122
imp 336 89
all 337
imp 338 89
+ 69 1
= 340 122
imp 341 89
imp 339 342
imp 343 89
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 267 350
all 351
all 352
= 17 0
= 1 122
imp 354 355
= 259 122
imp 357 89
all 358
imp 359 89
* 122 1
+ 361 5
= 362 137
imp 363 89
all 364
imp 365 89
imp 366 89
imp 339 367
imp 368 89
imp 360 369
imp 370 89
imp 356 371
imp 372 89
imp 344 373
all 374
all 375
all 376
all 377
= 5 0
= 1 17
imp 379 380
= 7 17
imp 382 89
all 383
imp 384 89
+ 70 5
= 386 122
imp 387 89
all 388
imp 389 89
imp 390 89
imp 385 391
imp 392 89
imp 263 393
imp 394 89
imp 381 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
imp 183 118
all 403
all 404
= 59 122
imp 406 89
all 407
imp 408 89
= 59 137
imp 410 89
all 411
imp 412 89
imp 409 299
imp 413 414
all 415
imp 416 89
imp 299 417
imp 418 89
imp 419 89
imp 409 420
imp 421 89
imp 413 299
imp 409 423
all 424
imp 425 89
imp 409 426
imp 427 89
imp 428 89
imp 299 429
imp 430 89
imp 422 431
all 432
all 433
all 434
= 361 17
imp 436 89
all 437
imp 438 89
= 361 18
imp 440 89
all 441
imp 442 89
= 361 5
imp 444 89
all 445
imp 446 89
imp 443 447
imp 439 448
all 449
all 450
all 451
imp 443 439
imp 447 453
all 454
all 455
all 456
+ 17 158
+ 0 361
= 458 459
imp 460 89
all 461
imp 462 89
imp 463 89
all 464
imp 465 89
imp 466 286
all 467
all 468
v n5
* 470 5
+ 137 471
* 470 1
+ 122 473
= 472 474
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
+ 122 471
+ 17 473
= 482 483
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
= 472 483
imp 491 89
all 492
imp 493 89
imp 494 89
all 495
imp 496 89
imp 490 497
imp 481 498
all 499
all 500
all 501
all 502
* 137 5
+ 122 504
* 137 1
+ 17 506
= 505 507
imp 508 89
all 509
imp 510 89
imp 511 89
all 512
imp 513 89
+ 17 504
+ 122 506
= 515 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 514 523
all 524
all 525
all 526
= 506 122
imp 528 89
all 529
imp 530 89
imp 514 490
imp 531 532
all 533
all 534
all 535
all 536
imp 286 466
all 538
all 539
= 59 470
imp 541 89
all 542
imp 543 89
imp 544 299
imp 413 545
all 546
imp 547 89
imp 413 548
imp 549 89
imp 550 89
imp 409 551
imp 552 89
imp 409 545
all 554
imp 555 89
imp 413 556
imp 557 89
imp 558 89
imp 299 559
imp 560 89
imp 553 561
imp 481 562
all 563
all 564
all 565
all 566
imp 354 379
= 7 137
imp 569 89
all 570
imp 571 89
* 122 17
+ 573 1
= 574 137
imp 575 89
imp 572 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 360 581
imp 582 89
imp 568 583
imp 584 89
imp 344 585
all 586
all 587
all 588
all 589
imp 379 201
imp 263 347
imp 592 89
imp 591 593
imp 594 89
imp 595 89
all 596
imp 597 89
all 598
all 599
imp 210 385
all 601
all 602
s 470
= 242 604
imp 605 89
all 606
imp 607 89
* 241 5
+ 609 122
= 610 470
* 241 1
+ 612 17
= 613 470
imp 614 214
imp 611 615
imp 608 616
all 617
all 618
all 619
all 620
all 621
all 622
+ 317 1
= 624 470
imp 625 89
all 626
imp 627 89
* 137 122
+ 629 17
= 630 470
imp 631 89
imp 628 632
imp 633 89
= 7 470
imp 635 89
all 636
imp 637 89
+ 504 1
= 639 470
imp 640 89
imp 638 641
imp 642 89
= 122 5
= 17 1
imp 645 89
imp 644 646
imp 647 89
imp 643 648
imp 634 649
all 650
all 651
all 652
all 653
all 654
all 655
imp 373 344
imp 585 657
imp 360 658
all 659
all 660
all 661
all 662
imp 373 341
imp 585 664
all 665
all 666
all 667
all 668
+ 137 361
= 458 670
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 397 677
all 678
all 679
all 680
= 122 0
= 5 17
imp 682 683
= 259 137
imp 685 89
all 686
imp 687 89
= 179 137
imp 689 89
all 690
imp 691 89
+ 506 17
= 693 122
imp 694 89
all 695
imp 696 89
imp 697 89
imp 692 698
imp 699 89
imp 688 700
imp 701 89
imp 684 702
imp 703 89
imp 544 423
all 705
imp 706 89
imp 409 707
imp 708 89
imp 709 89
imp 413 710
imp 711 89
imp 561 712
imp 704 713
all 714
all 715
all 716
all 717
= 25 122
imp 719 89
all 720
imp 721 89
imp 422 89
all 723
imp 724 89
imp 722 725
all 726
all 727
all 728
all 725
all 730
imp 286 447
imp 439 732
all 733
all 734
all 735
* 573 1
= 737 158
imp 738 89
all 739
imp 740 89
imp 286 741
all 742
all 743
all 744
imp 354 89
imp 741 286
imp 746 747
all 748
all 749
all 750
= 361 470
imp 752 89
all 753
imp 754 89
= 361 137
imp 756 89
all 757
imp 758 89
v n6
= 59 760
imp 761 89
all 762
imp 763 89
imp 544 413
imp 764 765
all 766
imp 767 89
imp 759 768
imp 769 89
imp 770 89
imp 755 771
imp 772 89
* 17 470
= 59 774
imp 775 89
all 776
imp 777 89
* 17 137
= 59 779
imp 780 89
all 781
imp 782 89
* 17 122
= 59 784
imp 785 89
all 786
imp 787 89
imp 783 788
imp 778 789
imp 773 790
all 791
all 792
all 793
all 794
all 795
imp 114 286
all 797
all 798
= 1 51
imp 299 800
imp 409 801
all 802
= 55 17
imp 804 89
all 805
imp 806 89
= 59 51
imp 808 89
all 809
imp 810 89
imp 299 811
imp 409 812
all 813
imp 814 89
imp 97 815
imp 816 89
imp 817 89
imp 807 818
imp 819 89
imp 803 820
all 821
all 822
= 361 69
imp 824 89
all 825
imp 826 89
imp 439 827
all 828
all 829
all 830
imp 409 800
imp 299 832
all 833
= 59 573
imp 835 89
all 836
imp 837 89
imp 838 409
imp 409 838
imp 840 89
imp 839 841
imp 842 89
imp 834 843
all 844
all 845
all 846
imp 682 89
hyp
* 5 122
* 1 17
+ 850 851
= 573 852
s 629
+ 854 1
+ 779 850
= 855 856
imp 857 89
all 858
imp 859 89
* 470 137
s 861
+ 862 1
= 863 5
imp 864 89
all 865
imp 866 89
= 629 1
imp 868 89
imp 867 869
spec 199 573 849
spec 870 852 871
* 122 470
+ 873 779
= 7 874
imp 875 89
all 876
imp 877 89
+ 0 573
+ 0 629
= 880 1
= 1 629
* 1 137
= 506 883
spec 66 122 849
spec 884 17 885
refl 573
law 887
subst 882 573 784 886 888
+ 0 784
spec 3 784 849
= 880 2
refl 879
law 893
subst 892 573 784 886 894
subst 881 890 784 891 895
subst 881 784 573 889 896
+ 629 1
= 898 850
imp 899 89
all 900
imp 901 89
= 259 779
imp 903 89
all 904
imp 905 89
= 259 873
imp 907 89
all 908
imp 909 89
+ 861 1
= 911 5
imp 912 89
all 913
imp 914 89
+ 0 861
s 916
+ 917 1
+ 873 5
= 918 919
imp 920 89
all 921
imp 922 89
imp 915 923
imp 910 924
* 137 760
= 259 926
imp 927 89
all 928
imp 929 89
+ 0 17
s 931
+ 932 1
+ 926 5
= 933 934
imp 935 89
all 936
imp 937 89
imp 118 938
imp 930 939
all 940
= 933 145
imp 942 89
all 943
imp 944 89
imp 118 945
imp 360 946
all 947
all 948
spec 257 0 849
spec 949 850 950
spec 941 573 951
spec 925 851 952
= 259 158
imp 954 89
all 955
imp 956 89
imp 267 957
imp 360 958
spec 274 5 849
spec 959 122 960
= 0 5
imp 962 89
= 2 17
imp 964 89
all 965
imp 966 89
= 0 1
imp 968 89
imp 969 267
imp 112 970
spec 220 0 849
spec 971 5 972
spec 112 5 849
mp 967 973 974
refl 0
law 976
subst 201 0 5 849 977
mp 379 849 978
intro 979
mp 963 975 980
mp 263 961 981
= 0 122
imp 983 89
= 2 137
imp 985 89
all 986
imp 987 89
spec 971 122 972
spec 112 122 849
mp 988 989 990
subst 201 0 122 849 977
mp 682 849 992
intro 993
mp 984 991 994
mp 688 982 995
mp 906 953 996
= 123 122
imp 998 89
all 999
imp 1000 89
= 138 5
imp 1002 89
all 1003
imp 1004 89
+ 470 1
= 1006 17
imp 1007 89
all 1008
imp 1009 89
= 911 69
imp 1011 89
all 1012
imp 1013 89
imp 1005 1014
imp 1010 1015
+ 760 1
= 1017 122
imp 1018 89
all 1019
imp 1020 89
* 760 17
+ 1022 1
= 1023 158
imp 1024 89
all 1025
imp 1026 89
imp 118 1027
imp 1021 1028
all 1029
v n7
+ 1031 1
= 1032 122
imp 1033 89
all 1034
imp 1035 89
* 1031 17
+ 1037 1
= 1038 158
imp 1039 89
all 1040
imp 1041 89
imp 118 1042
imp 1036 1043
all 1044
all 1045
spec 167 122 849
spec 1046 1 1047
spec 1030 17 1048
spec 1016 17 1049
= 506 5
imp 1051 89
all 1052
imp 1053 89
= 473 5
imp 1055 89
all 1056
imp 1057 89
= 1006 5
imp 1059 89
all 1060
imp 1061 89
imp 202 1062
imp 1058 1063
spec 289 122 849
spec 1064 1 1065
= 506 850
imp 1067 89
all 1068
imp 1069 89
imp 1070 1054
imp 1054 1070
imp 1072 89
imp 1071 1073
imp 413 800
imp 544 1075
all 1076
imp 544 800
imp 299 1078
all 1079
imp 783 299
imp 299 783
imp 1082 89
imp 1081 1083
imp 1084 89
imp 1080 1085
spec 846 1 849
spec 845 17 1087
spec 1086 122 1088
mp 1077 1089 849
mp 1071 849 849
intro 1091
intro 1092
mp 1074 1090 1093
intro 1094
dne 1095
= 506 856
imp 1097 89
all 1098
imp 1099 89
= 506 779
imp 1101 89
all 1102
imp 1103 89
= 473 873
imp 1105 89
all 1106
imp 1107 89
= 473 919
imp 1109 89
all 1110
imp 1111 89
imp 1112 1058
imp 1108 1113
* 760 1
= 1115 17
imp 1116 89
all 1117
imp 1118 89
= 1115 18
imp 1120 89
all 1121
imp 1122 89
= 1115 5
imp 1124 89
all 1125
imp 1126 89
imp 1123 1127
imp 1119 1128
all 1129
spec 451 122 849
spec 1130 850 1131
spec 1114 851 1132
= 158 850
spec 1102 5 849
spec 884 5 885
mp 1134 1135 1136
intro 1137
mp 1104 1133 1138
= 1 856
refl 852
law 1141
subst 1140 852 573 849 1142
= 573 573
= 506 629
imp 1145 89
spec 1146 17 849
mp 1144 1147 888
intro 1148
subst 1058 573 852 1143 1149
mp 1100 1139 1150
mp 1070 1096 1151
mp 1054 1066 1152
mp 202 1153 849
mp 1005 1050 1154
spec 107 17 849
mp 1001 1155 1156
mp 902 997 1157
subst 878 879 573 897 1158
mp 860 872 1159
mp 853 1160 1143
mp 89 849 1161
intro 1162
* 5 0
+ 1164 52
* 17 0
* 5 51
+ 1166 1167
= 1168 1
+ 1164 851
+ 1166 850
= 1171 1
= 856 1
* 1 122
= 1174 0
= 1 137
refl 122
law 1177
subst 1176 122 0 849 1178
spec 49 17 849
subst 1175 0 122 1179 1180
subst 1173 573 0 1181 849
+ 70 850
= 1171 1183
refl 1170
law 1185
subst 1184 0 122 1179 1186
subst 1172 852 0 1182 1187
+ 1166 59
= 1168 1189
= 361 122
imp 1191 89
all 1192
imp 1193 89
spec 1076 17 849
spec 102 17 849
subst 1054 0 122 1179 1196
mp 759 1195 1197
spec 92 17 849
mp 1194 1198 1199
refl 17
law 1201
subst 355 17 51 1200 1202
refl 1165
law 1204
subst 1190 51 17 1203 1205
subst 1169 1170 0 1188 1206
= 1 1168
spec 3 1 849
+ 0 52
+ 0 1167
= 1211 2
spec 53 1 849
refl 1210
law 1214
subst 1212 52 1 1213 1215
+ 1 1167
= 1168 1217
mul0 5
law 1219
subst 1218 1164 0 1220 1205
subst 1169 1210 2 1216 1221
subst 1169 2 1 1209 1222
subst 1208 1165 1 1223 1205
subst 114 1165 0 1207 1224
mp 201 849 1225
mp 89 849 1226
intro 1227
mp 848 1163 1228
intro 1229
dne 1230
intro 1231
intro 1232
intro 1233
intro 1234
gen 1235
gen 1236
gen 1237
gen 1238
intro 1239
* 17 51
spec 53 17 849
= 59 158
imp 1243 89
all 1244
imp 1245 89
imp 409 811
imp 299 1247
all 1248
imp 1249 89
imp 807 1250
imp 1251 89
imp 1252 89
imp 97 1253
imp 1254 89
= 55 122
imp 1256 89
all 1257
imp 1258 89
imp 413 811
imp 409 1260
all 1261
imp 1262 89
imp 1259 1263
imp 1264 89
imp 1265 89
imp 807 1266
imp 1267 89
= 59 156
imp 1269 89
all 1270
imp 1271 89
= 59 629
imp 1273 89
all 1274
imp 1275 89
* 137 51
= 59 1277
imp 1278 89
all 1279
imp 1280 89
imp 1276 1281
imp 1272 1282
imp 1268 1283
= 55 137
imp 1285 89
all 1286
imp 1287 89
imp 544 811
imp 413 1289
all 1290
imp 1291 89
imp 1288 1292
imp 1293 89
imp 1294 89
imp 1259 1295
imp 1296 89
= 59 1241
imp 1298 89
all 1299
imp 1300 89
imp 783 1301
imp 788 1302
imp 1297 1303
all 1304
imp 764 413
imp 544 1306
all 1307
imp 1308 89
imp 755 1309
imp 1310 89
imp 1311 89
imp 759 1312
imp 1313 89
imp 778 788
imp 783 1315
imp 1314 1316
all 1317
all 1318
spec 795 1 849
spec 794 5 1320
spec 1319 51 1321
spec 1305 17 1322
spec 1284 1 1323
spec 822 1 849
spec 821 5 1325
mp 834 1326 849
mp 1255 1324 1327
= 851 70
spec 1244 17 849
= 1 158
= 361 1174
spec 66 17 849
spec 1332 1 1333
refl 70
law 1335
subst 1331 70 851 1334 1336
mp 1329 1330 1337
intro 1338
mp 1246 1328 1339
mp 838 1340 849
subst 286 1241 17 1242 1341
intro 1342
mp 839 849 1343
= 70 137
imp 1345 89
all 1346
imp 1347 89
= 70 504
imp 1349 89
all 1350
imp 1351 89
imp 1348 1352
spec 830 1 849
spec 829 17 1354
spec 1353 5 1355
mp 409 1356 849
intro 1357
mp 840 1344 1358
intro 1359
intro 1360
gen 1361
gen 1362
gen 1363
mp 847 1240 1364
intro 1365
= 506 573
imp 1367 89
all 1368
imp 1369 89
* 122 64
= 1371 69
spec 1368 64 849
* 5 17
* 137 1374
= 1375 1
* 361 5
* 504 17
= 1378 851
refl 1377
law 1380
subst 1379 361 17 849 1381
= 1 1378
* 504 1
* 137 59
= 1384 1385
* 471 1
* 470 59
= 1387 1388
all 1389
spec 86 122 849
spec 1390 1 1391
spec 1386 5 1392
subst 1383 1377 1371 1393 1381
subst 1376 1377 69 1382 1394
mp 1372 1373 1395
intro 1396
mp 1370 849 1397
intro 1398
gen 1399
mp 438 849 1400
intro 1401
dne 1402
intro 1403
gen 1404
gen 1405
gen 1406
mp 831 1366 1407
intro 1408
spec 97 5 849
mp 807 849 1410
spec 97 1 849
mp 97 849 1412
spec 798 1 849
spec 797 51 1414
imp 413 832
spec 1416 1 849
mp 409 1417 849
mp 299 1418 849
mp 800 1415 1419
intro 1420
intro 1421
gen 1422
mp 814 1413 1423
intro 1424
mp 817 1411 1425
intro 1426
intro 1427
gen 1428
gen 1429
mp 823 1409 1430
intro 1431
spec 92 5 849
subst 447 5 1 849 1433
intro 1434
gen 1435
gen 1436
mp 799 1432 1437
intro 1438
imp 379 89
* 122 760
= 59 1441
imp 1442 89
all 1443
imp 1444 89
= 59 873
imp 1446 89
all 1447
imp 1448 89
* 137 1031
= 59 1450
imp 1451 89
all 1452
imp 1453 89
= 59 926
imp 1455 89
all 1456
imp 1457 89
imp 1458 299
imp 1454 1459
all 1460
imp 1461 89
imp 1449 1462
imp 1463 89
imp 1464 89
imp 1445 1465
imp 1466 89
imp 1467 89
all 1468
v n8
* 470 1470
= 59 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 414
all 1476
imp 1477 89
imp 299 1478
imp 1479 89
imp 1480 89
imp 1454 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
* 5 137
spec 730 1487 849
spec 1486 850 1488
* 122 137
= 70 1490
imp 1491 89
all 1492
imp 1493 89
= 361 873
imp 1495 89
all 1496
imp 1497 89
= 361 1441
imp 1499 89
all 1500
imp 1501 89
mp 1464 849 849
intro 1503
intro 1504
mp 1466 849 1505
intro 1506
dne 1507
mp 1461 849 849
intro 1509
intro 1510
mp 1463 1508 1511
intro 1512
dne 1513
spec 1460 17 1514
= 774 774
spec 1500 470 849
refl 774
law 1518
mp 1516 1517 1519
intro 1520
mp 1502 1515 1521
= 779 779
spec 1496 137 849
refl 779
law 1525
mp 1523 1524 1526
intro 1527
mp 1498 1522 1528
* 137 470
= 361 1530
imp 1531 89
all 1532
imp 1533 89
= 70 1530
imp 1535 89
all 1536
imp 1537 89
imp 447 1054
imp 531 1539
= 473 17
imp 1541 89
all 1542
imp 1543 89
imp 286 1058
imp 1544 1545
all 1546
spec 735 17 849
spec 1547 5 1548
spec 1540 1490 1549
= 361 926
imp 1551 89
all 1552
imp 1553 89
= 361 1450
imp 1555 89
all 1556
imp 1557 89
* 470 1031
= 59 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 409
imp 1475 1564
= 70 926
imp 1566 89
all 1567
imp 1568 89
all 1565
imp 1570 89
imp 1569 1571
= 70 1450
imp 1573 89
all 1574
imp 1575 89
imp 1572 89
imp 1577 89
imp 1576 1578
mp 1577 849 849
intro 1580
intro 1581
mp 1579 849 1582
intro 1583
dne 1584
mp 1570 849 849
intro 1586
intro 1587
mp 1572 1585 1588
intro 1589
dne 1590
spec 1565 17 1591
mp 1558 1592 849
mp 1554 1593 849
mp 439 1550 1594
* 470 760
= 59 1596
imp 1597 89
all 1598
imp 1599 89
* 470 17
* 1601 1
= 1602 471
imp 1603 89
all 1604
imp 1605 89
imp 286 1606
* 1022 1
* 760 5
= 1608 1609
imp 1610 89
all 1611
imp 1612 89
imp 286 1613
all 1614
spec 744 122 849
spec 1615 1 1616
spec 1607 137 1617
= 59 1031
imp 1619 89
all 1620
imp 1621 89
= 59 1470
imp 1623 89
all 1624
imp 1625 89
imp 1622 764
imp 1626 1627
= 473 760
imp 1629 89
all 1630
imp 1631 89
all 1628
imp 1633 89
imp 1632 1634
= 473 1031
imp 1636 89
all 1637
imp 1638 89
imp 1635 89
imp 1640 89
imp 1639 1641
mp 1640 849 849
intro 1643
intro 1644
mp 1642 849 1645
intro 1646
dne 1647
mp 1633 849 849
intro 1649
intro 1650
mp 1635 1648 1651
intro 1652
dne 1653
spec 1628 1 1654
= 1384 1450
imp 1656 89
all 1657
imp 1658 89
= 137 0
imp 1660 89
imp 1606 286
imp 1661 1662
= 470 0
imp 1664 89
imp 1613 286
imp 1665 1666
all 1667
spec 750 122 849
spec 1668 1 1669
spec 1663 760 1670
mp 848 1671 849
= 1 504
refl 361
law 1674
subst 1673 361 5 849 1675
mp 1576 849 849
intro 1677
intro 1678
mp 1579 849 1679
intro 1680
dne 1681
subst 1475 5 361 1676 1682
mp 1659 1672 1683
mp 1622 1655 1684
= 1384 926
imp 1686 89
all 1687
imp 1688 89
spec 1663 470 1670
mp 848 1690 849
mp 1569 849 849
intro 1692
intro 1693
mp 1572 1585 1694
intro 1695
dne 1696
subst 1563 5 361 1676 1697
mp 1689 1691 1698
mp 764 1685 1699
mp 544 1618 1700
subst 1600 361 5 849 1701
mp 1538 1595 1702
mp 1534 849 1703
intro 1704
gen 1705
mp 446 1529 1706
intro 1707
dne 1708
mp 1494 849 1709
intro 1710
gen 1711
mp 1469 1489 1712
intro 1713
dne 1714
mp 788 849 1715
intro 1716
= 1 784
refl 5
law 1719
subst 380 5 0 849 1720
subst 1175 0 5 1721 1180
refl 1374
law 1723
subst 1718 1374 0 1722 1724
spec 102 1 849
subst 286 0 1374 1725 1726
mp 788 849 1727
intro 1728
mp 1440 1717 1729
intro 1730
dne 1731
intro 1732
intro 1733
intro 1734
gen 1735
gen 1736
gen 1737
gen 1738
gen 1739
mp 796 1439 1740
intro 1741
spec 437 1 849
= 137 203
imp 1744 89
all 1745
spec 208 122 849
mp 848 1747 849
= 158 17
* 158 203
= 1750 230
* 156 203
* 122 203
= 1752 1753
= 156 122
imp 1754 1755
* 470 122
* 1757 203
= 1758 231
= 1757 5
imp 1759 1760
all 1761
spec 239 158 849
spec 1762 17 1763
spec 1756 1 1764
* 156 1
= 1766 361
* 156 470
= 1768 1
* 629 5
* 861 17
= 1771 1
* 1 470
= 473 1773
spec 66 137 849
spec 1774 17 1775
subst 1772 156 779 1776 849
* 5 1490
= 1 1771
* 1490 5
* 1530 17
= 1781 1
* 122 1487
* 137 774
= 1784 1
* 850 137
* 779 1
* 17 506
= 1787 1788
* 158 1
* 122 59
= 1790 1791
all 1792
spec 86 5 849
spec 1793 122 1794
spec 1789 137 1795
* 158 137
= 1768 1773
refl 1797
law 1799
subst 1798 158 850 1136 1800
= 1 1768
* 137 70
= 1766 1803
spec 1390 5 1391
spec 1804 137 1805
subst 1802 1797 1783 1806 1800
subst 1785 1797 1786 1801 1807
subst 1785 1786 1778 1796 1808
* 122 504
* 137 1601
= 1811 506
spec 1774 5 1775
refl 1810
law 1814
subst 1812 504 1487 1813 1815
* 1530 1
* 137 473
= 1817 1818
spec 1390 137 1391
spec 1819 5 1820
subst 1782 1810 1783 1816 1821
subst 1782 1783 1778 1809 1822
= 1771 851
spec 1774 122 1775
refl 1770
law 1826
subst 1824 629 1490 1825 1827
subst 1772 1780 1778 1823 1828
subst 1779 1770 1778 1829 1827
subst 1769 1786 1778 1796 1801
subst 1769 1778 1770 1830 1831
subst 1769 1770 779 1777 1832
subst 1767 137 203 849 1833
mp 1751 1765 1834
mp 1749 849 1835
intro 1836
gen 1837
mp 1746 1748 1838
intro 1839
dne 1840
mp 283 1743 1841
intro 1842
mp 439 849 1843
intro 1844
gen 1845
mp 740 849 1846
intro 1847
dne 1848
intro 1849
intro 1850
gen 1851
gen 1852
gen 1853
mp 751 1742 1854
intro 1855
* 629 1
= 1857 156
imp 1858 89
all 1859
imp 1860 89
spec 1859 1 849
= 1770 1
* 122 70
* 137 158
= 1865 506
refl 1864
law 1867
subst 1866 70 5 849 1868
* 1 784
= 1 1865
= 1865 1
* 122 851
* 137 850
= 1874 1
* 1 573
* 5 629
= 1877 59
refl 1876
law 1879
subst 1878 573 784 886 1880
* 1174 17
* 1487 1
* 5 506
= 1883 1884
spec 86 1 849
spec 85 122 1886
spec 1885 17 1887
* 361 17
* 504 122
= 1890 1174
spec 884 1 885
refl 1889
law 1893
subst 1891 361 1174 1892 1894
= 1 1890
spec 1386 17 1392
subst 1896 1889 1873 1897 1894
subst 1875 1889 1882 1895 1898
subst 1875 1882 1876 1888 1899
subst 1875 1876 1870 1881 1900
subst 1866 70 851 1334 1868
subst 1872 1873 1870 1901 1902
subst 1871 1864 1870 1903 1868
* 784 1
= 1780 1
* 17 1174
= 1783 1
* 851 122
* 850 1
* 5 361
= 1910 1911
spec 85 17 1886
spec 1912 122 1913
* 70 122
= 1797 883
refl 1915
law 1917
subst 1916 70 851 1334 1918
= 1 1797
all 1386
spec 86 17 849
spec 1921 1 1922
spec 1792 122 1923
subst 1920 1915 1907 1924 1918
subst 1908 1915 1909 1919 1925
subst 1908 1909 1870 1914 1926
* 17 361
= 1810 361
refl 1928
law 1930
subst 1929 361 1174 1892 1931
* 1490 1
* 122 506
= 1933 1934
spec 1921 122 1922
spec 1935 1 1936
subst 1906 1928 1907 1932 1937
subst 1906 1907 1870 1927 1938
= 1770 64
refl 737
law 1941
subst 1940 573 784 886 1942
subst 1863 1905 1870 1939 1943
subst 1863 1870 1864 1904 1944
subst 1863 1864 158 1869 1945
mp 738 1862 1946
intro 1947
mp 1861 849 1948
intro 1949
gen 1950
mp 285 849 1951
intro 1952
dne 1953
intro 1954
gen 1955
gen 1956
gen 1957
mp 745 1856 1958
intro 1959
= 506 17
imp 1961 89
all 1962
imp 1963 89
= 473 122
imp 1965 89
all 1966
imp 1967 89
= 1385 17
spec 1966 59 849
* 470 69
= 1971 1
* 1601 5
= 1973 1
= 1973 64
refl 1384
law 1976
subst 1975 504 122 849 1977
subst 1974 361 17 849 1978
= 1 1973
* 470 70
= 1602 1981
* 1609 1
* 760 59
= 1983 1984
all 1985
spec 86 137 849
spec 1986 5 1987
spec 1982 1 1988
subst 1980 1384 1385 1989 1977
subst 1972 1384 17 1979 1990
mp 1969 1970 1991
intro 1992
mp 1968 849 1993
intro 1994
gen 1995
mp 438 849 1996
intro 1997
dne 1998
mp 1964 849 1999
intro 2000
gen 2001
mp 438 849 2002
intro 2003
dne 2004
intro 2005
intro 2006
gen 2007
gen 2008
gen 2009
mp 736 1960 2010
intro 2011
= 25 17
imp 2013 89
all 2014
imp 2015 89
imp 544 414
all 2017
imp 2018 89
imp 299 2019
imp 2020 89
imp 2021 89
imp 413 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1001 2027
= 25 137
imp 2029 89
all 2030
imp 2031 89
imp 2032 725
all 2033
spec 728 5 849
spec 2034 5 2035
spec 2028 1 2036
spec 107 5 849
mp 2016 2037 2038
gen 2039
gen 2040
mp 731 2012 2041
intro 2042
= 25 317
imp 2044 89
all 2045
imp 2046 89
imp 2047 725
all 2048
all 2049
imp 728 2050
all 2051
= 25 0
imp 2053 89
all 2054
imp 2055 89
imp 2056 725
all 2057
all 2058
ind 728
imp 409 300
all 2061
imp 2062 89
imp 92 2063
imp 2064 89
imp 2065 89
imp 299 2066
imp 2067 89
spec 723 1 849
= 70 17
imp 2070 89
all 2071
imp 2072 89
imp 409 409
imp 299 2074
all 2075
imp 2076 89
imp 2073 2077
imp 2078 89
imp 2079 89
imp 286 2080
imp 2081 89
spec 294 5 849
mp 2056 2083 849
subst 380 5 0 2084 1720
spec 308 1 849
subst 2082 0 5 2085 2086
mp 2068 2069 2087
intro 2088
intro 2089
gen 2090
gen 2091
mp 2059 2060 2092
= 1 5
imp 354 2094
= 362 17
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 339 2100
imp 2101 89
imp 360 2102
imp 2103 89
imp 2095 2104
imp 2105 89
imp 2106 89
all 2107
spec 401 1 849
spec 400 5 2109
imp 712 89
all 2111
imp 2112 89
imp 561 89
all 2114
= 8 137
imp 2116 89
all 2117
imp 2118 89
= 25 470
imp 2120 89
all 2121
imp 2122 89
imp 2123 725
= 25 760
imp 2125 89
all 2126
imp 2127 89
imp 2128 725
all 2129
spec 2130 1 849
spec 2124 17 2131
= 7 241
imp 2133 89
all 2134
imp 2135 89
spec 404 1 849
spec 403 122 2137
= 123 241
imp 2139 89
all 2140
imp 2141 89
imp 1005 196
imp 692 2143
= 624 17
imp 2145 89
all 2146
imp 2147 89
= 624 5
imp 2149 89
all 2150
imp 2151 89
imp 118 2152
imp 2148 2153
all 2154
spec 135 203 849
spec 2155 17 2156
spec 2144 317 2157
mp 2103 849 849
intro 2159
intro 2160
mp 2105 849 2161
intro 2162
dne 2163
= 0 17
imp 2165 89
= 2 122
imp 2167 89
all 2168
imp 2169 89
spec 971 17 972
spec 112 17 849
mp 2170 2171 2172
subst 201 0 17 849 977
mp 354 849 2174
intro 2175
mp 2166 2173 2176
mp 360 2164 2177
mp 339 849 849
intro 2179
intro 2180
mp 2101 2178 2181
intro 2182
dne 2183
mp 339 2158 2184
mp 2142 2185 849
mp 2136 2138 2186
mp 2119 2132 2187
imp 764 545
all 2189
imp 2190 89
imp 413 2191
imp 2192 89
imp 2193 89
imp 544 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
spec 2197 1 849
= 17 122
imp 1660 2201
= 259 470
imp 2203 89
all 2204
imp 2205 89
+ 473 122
= 2207 137
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 628 2212
imp 2213 89
imp 2206 2214
imp 2215 89
imp 2202 2216
imp 2217 89
imp 764 299
imp 413 2219
all 2220
imp 2221 89
imp 544 2222
imp 2223 89
imp 2224 89
imp 409 2225
imp 2226 89
imp 2227 2196
imp 2218 2228
= 5 137
imp 1664 2230
= 259 760
imp 2232 89
all 2233
imp 2234 89
= 179 760
imp 2236 89
all 2237
imp 2238 89
+ 1115 17
= 2240 470
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
imp 2239 2245
imp 2246 89
imp 2235 2247
imp 2248 89
imp 2231 2249
imp 2250 89
imp 1622 299
imp 409 2252
all 2253
imp 2254 89
imp 764 2255
imp 2256 89
imp 2257 89
imp 299 2258
imp 2259 89
imp 1622 2219
all 2261
imp 2262 89
imp 544 2263
imp 2264 89
imp 2265 89
imp 764 2266
imp 2267 89
imp 2260 2268
imp 2251 2269
all 2270
= 760 0
imp 2272 683
= 259 1031
imp 2274 89
all 2275
imp 2276 89
= 179 1031
imp 2278 89
all 2279
imp 2280 89
* 1031 1
+ 2282 17
= 2283 122
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 2277 2290
imp 2291 89
imp 2273 2292
imp 2293 89
imp 1626 299
imp 409 2295
all 2296
imp 2297 89
imp 1622 2298
imp 2299 89
imp 2300 89
imp 299 2301
imp 2302 89
imp 1626 423
all 2304
imp 2305 89
imp 409 2306
imp 2307 89
imp 2308 89
imp 1622 2309
imp 2310 89
imp 2303 2311
imp 2294 2312
all 2313
all 2314
spec 717 122 849
spec 2315 17 2316
spec 2271 5 2317
spec 2229 1 2318
mp 704 2319 849
mp 561 2320 849
mp 712 2200 2321
intro 2322
mp 2199 849 2323
intro 2324
gen 2325
mp 2115 2188 2326
intro 2327
dne 2328
mp 2113 849 2329
intro 2330
gen 2331
mp 2108 2110 2332
intro 2333
dne 2334
mp 725 849 2335
intro 2336
subst 2082 0 5 1721 2086
mp 2068 2069 2338
intro 2339
mp 725 849 2340
intro 2341
mp 1440 2337 2342
intro 2343
dne 2344
intro 2345
gen 2346
gen 2347
intro 2348
gen 2349
mp 2052 2093 2350
mp 729 2043 2351
intro 2352
imp 544 2219
all 2354
imp 2355 89
imp 544 2356
imp 2357 89
imp 2358 89
imp 413 2359
imp 2360 89
imp 2361 2196
imp 764 414
all 2363
imp 2364 89
imp 299 2365
imp 2366 89
imp 2367 89
imp 544 2368
imp 2369 89
imp 409 2219
all 2371
imp 2372 89
imp 544 2373
imp 2374 89
imp 2375 89
imp 299 2376
imp 2377 89
imp 2370 2378
all 2379
spec 434 17 849
spec 2380 122 2381
spec 2362 1 2382
+ 137 473
= 482 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
+ 137 1609
+ 470 1115
= 2392 2393
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2227 2361
imp 2400 2401
* 1031 5
+ 470 2403
+ 122 2282
= 2404 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 544 2252
all 2413
imp 2414 89
imp 764 2415
imp 2416 89
imp 2417 89
imp 413 2418
imp 2419 89
imp 2420 2260
imp 2412 2421
all 2422
* 1470 5
+ 137 2424
* 1470 1
+ 122 2426
= 2425 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 413 2295
all 2435
imp 2436 89
imp 1622 2437
imp 2438 89
imp 2439 89
imp 409 2440
imp 2441 89
imp 2442 2303
imp 2434 2443
all 2444
all 2445
spec 566 122 849
spec 2446 5 2447
spec 2423 17 2448
spec 2402 1 2449
imp 1660 355
+ 473 5
= 2452 137
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 638 2457
imp 2458 89
imp 2206 2459
imp 2460 89
imp 2451 2461
imp 2462 89
+ 17 1609
= 2464 2393
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2463 2471
imp 379 1176
= 386 470
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 385 2478
imp 2479 89
imp 263 2480
imp 2481 89
imp 2473 2482
imp 2483 89
+ 760 361
= 458 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2484 2492
all 2493
spec 680 17 849
spec 2494 122 2495
spec 2472 5 2496
mp 704 2497 849
mp 2391 2450 2498
mp 561 2499 849
mp 553 2383 2500
intro 2501
intro 2502
gen 2503
gen 2504
gen 2505
gen 2506
mp 718 2353 2507
intro 2508
imp 354 201
+ 158 1
= 2511 137
imp 2512 89
imp 572 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 360 2518
imp 2519 89
imp 2510 2520
imp 2521 89
imp 2522 89
all 2523
= 340 470
imp 2525 89
imp 339 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 263 2531
imp 2532 89
imp 591 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
spec 599 17 849
spec 2538 5 2539
+ 470 506
= 505 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
spec 2546 1 849
+ 5 70
+ 122 1166
= 2550 2551
spec 672 0 849
= 458 1
+ 158 17
= 2555 1
* 122 0
+ 137 2557
= 1 2558
= 2558 1
+ 122 0
add0 122
law 2562
= 2558 138
mul0 17
law 2565
refl 2551
law 2567
subst 2564 1166 0 2566 2568
subst 2560 2561 122 2563 2569
subst 2559 2551 122 2570 2568
= 5 122
imp 354 2572
= 179 122
imp 2574 89
all 2575
imp 2576 89
+ 361 17
= 2578 137
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 360 2585
imp 2586 89
imp 2573 2587
imp 2588 89
imp 682 379
= 157 470
imp 2591 89
imp 638 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 688 2597
imp 2598 89
imp 2590 2599
imp 2600 89
imp 682 1176
+ 506 5
= 2603 470
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 572 2608
imp 2609 89
imp 688 2610
imp 2611 89
imp 2602 2612
imp 2613 89
imp 2614 2512
imp 2601 2615
imp 1660 379
= 7 760
imp 2618 89
all 2619
imp 2620 89
+ 1601 1
= 2622 760
imp 2623 89
imp 2621 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2206 2629
imp 2630 89
imp 2617 2631
imp 2632 89
= 1 470
imp 1660 2634
= 2452 760
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 638 2640
imp 2641 89
imp 2206 2642
imp 2643 89
imp 2635 2644
imp 2645 89
imp 2646 640
imp 2633 2647
all 2648
= 574 1031
imp 2650 89
imp 572 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 360 2656
imp 2657 89
imp 568 2658
imp 2659 89
= 1 760
imp 354 2661
= 362 1031
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 339 2667
imp 2668 89
imp 360 2669
imp 2670 89
imp 2662 2671
imp 2672 89
= 340 760
imp 2673 2674
imp 2660 2675
all 2676
all 2677
spec 668 122 849
spec 2678 17 2679
spec 2649 1 2680
spec 2616 5 2681
mp 2522 2682 849
mp 2589 2683 849
subst 2556 122 2551 2571 2684
+ 851 5
= 1 2555
= 2555 42
refl 386
law 2689
subst 2688 70 851 1334 2690
subst 2687 386 2686 2691 2690
+ 5 851
= 25 42
spec 15 5 849
spec 2694 851 2695
= 458 25
refl 2550
law 2698
subst 2697 70 851 1334 2699
subst 2554 2693 2686 2696 2700
subst 2554 2686 386 2692 2701
subst 2554 386 2551 2685 2702
mp 2552 2553 2703
intro 2704
mp 674 2549 2705
intro 2706
mp 2548 849 2707
intro 2708
gen 2709
mp 2524 2540 2710
intro 2711
dne 2712
intro 2713
gen 2714
gen 2715
gen 2716
mp 681 2509 2717
intro 2718
imp 682 354
= 898 470
imp 2721 89
imp 638 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 688 2727
imp 2728 89
imp 2720 2729
imp 2730 89
imp 2614 578
imp 2731 2732
imp 688 2733
imp 2646 643
imp 2633 2735
imp 2206 2736
all 2737
imp 2674 89
imp 339 2739
imp 2740 89
imp 2673 2741
imp 2660 2742
imp 360 2743
all 2744
all 2745
spec 662 122 849
spec 2746 17 2747
spec 2738 5 2748
spec 2734 1 2749
mp 360 2750 2177
mp 585 2751 849
mp 373 2752 849
mp 341 849 849
intro 2754
intro 2755
mp 343 2753 2756
intro 2757
dne 2758
mp 341 849 2759
intro 2760
+ 573 5
= 2762 1
mp 356 849 849
intro 2764
intro 2765
mp 372 849 2766
intro 2767
dne 2768
mp 354 2769 849
= 2762 13
= 573 1
* 0 5
spec 49 5 849
= 573 851
refl 69
law 2776
subst 2775 17 0 849 2777
subst 2772 2773 0 2774 2778
refl 340
law 2780
subst 2771 69 0 2779 2781
subst 2763 2 1 1209 2782
subst 2763 1 122 2770 2783
mp 341 849 2784
intro 2785
mp 746 2761 2786
intro 2787
dne 2788
intro 2789
intro 2790
gen 2791
gen 2792
gen 2793
gen 2794
mp 669 2719 2795
intro 2796
mp 582 849 849
intro 2798
intro 2799
mp 584 849 2800
intro 2801
dne 2802
mp 360 2803 849
= 2762 137
imp 2805 89
imp 692 2806
imp 2807 89
= 693 470
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 692 2813
imp 2814 89
imp 628 2810
imp 2816 89
= 911 760
imp 2818 89
imp 2621 2819
imp 2820 89
= 122 1
imp 683 89
imp 2822 2823
= 179 470
imp 2825 89
all 2826
imp 2827 89
+ 629 5
= 2829 470
imp 2830 89
imp 2828 2831
imp 2832 89
= 624 760
imp 2834 89
all 2835
imp 2836 89
+ 861 17
= 2838 760
imp 2839 89
imp 2837 2840
imp 2841 89
+ 471 1
= 2843 760
imp 2844 89
imp 2621 2845
imp 2846 89
= 137 5
imp 2848 646
imp 2849 89
imp 2847 2850
imp 2842 2851
= 242 1031
imp 2853 89
all 2854
imp 2855 89
* 760 470
+ 2857 122
= 2858 1031
imp 2859 89
imp 2856 2860
imp 2861 89
= 7 1031
imp 2863 89
all 2864
imp 2865 89
+ 1609 1
= 2867 1031
imp 2868 89
imp 2866 2869
imp 2870 89
= 470 5
imp 2822 89
imp 2872 2873
imp 2874 89
imp 2871 2875
imp 2862 2876
all 2877
= 624 1470
imp 2879 89
all 2880
imp 2881 89
* 1031 760
+ 2883 17
= 2884 1470
imp 2885 89
imp 2882 2886
imp 2887 89
= 7 1470
imp 2889 89
all 2890
imp 2891 89
+ 2403 1
= 2893 1470
imp 2894 89
imp 2892 2895
imp 2896 89
= 760 5
imp 2898 646
imp 2899 89
imp 2897 2900
imp 2888 2901
all 2902
all 2903
v n9
= 624 2905
imp 2906 89
all 2907
imp 2908 89
* 1470 122
+ 2910 17
= 2911 2905
imp 2912 89
imp 2909 2913
imp 2914 89
= 7 2905
imp 2916 89
all 2917
imp 2918 89
+ 2424 1
= 2920 2905
imp 2921 89
imp 2919 2922
imp 2923 89
imp 2924 648
imp 2915 2925
all 2926
all 2927
all 2928
v n10
= 630 2930
imp 2931 89
imp 628 2932
imp 2933 89
= 639 2930
imp 2935 89
imp 638 2936
imp 2937 89
imp 2938 648
imp 2934 2939
all 2940
all 2941
all 2942
all 2943
spec 655 470 849
spec 2944 137 2945
spec 2929 122 2946
spec 2904 5 2947
spec 2878 1 2948
spec 2852 17 2949
mp 2833 2950 849
mp 2817 2951 849
mp 683 849 849
intro 2953
intro 2954
mp 2824 2952 2955
intro 2956
dne 2957
subst 2821 5 17 2958 849
intro 2959
mp 628 849 849
mp 2809 2961 849
intro 2962
mp 2817 2960 2963
mp 634 849 2964
intro 2965
gen 2966
mp 2811 849 2967
intro 2968
dne 2969
intro 2970
mp 2812 849 849
intro 2972
intro 2973
mp 2814 849 2974
intro 2975
dne 2976
mp 2812 2971 2977
intro 2978
mp 692 849 849
intro 2980
intro 2981
mp 2814 849 2982
intro 2983
dne 2984
mp 692 2979 2985
intro 2986
imp 682 2230
imp 688 2815
imp 2989 89
imp 2988 2990
mp 2989 849 849
intro 2992
intro 2993
mp 2991 849 2994
intro 2995
dne 2996
mp 688 2997 849
mp 2815 2987 2998
intro 2999
mp 575 849 849
intro 3001
intro 3002
mp 577 849 3003
intro 3004
dne 3005
mp 575 3000 3006
intro 3007
mp 572 849 849
intro 3009
intro 3010
mp 577 849 3011
intro 3012
dne 3013
mp 572 3008 3014
intro 3015
mp 578 3016 849
mp 2808 849 3017
intro 3018
gen 3019
mp 580 2804 3020
intro 3021
dne 3022
intro 3023
intro 3024
intro 3025
gen 3026
gen 3027
gen 3028
gen 3029
mp 663 2797 3030
intro 3031
= 470 203
imp 3033 89
all 3034
spec 310 137 849
= 259 317
imp 3037 89
all 3038
imp 3039 89
= 259 241
imp 3041 89
all 3042
imp 3043 89
= 242 5
imp 3045 89
all 3046
imp 3047 89
imp 3048 267
imp 3044 3049
imp 118 267
imp 263 3051
all 3052
spec 135 51 849
spec 3053 178 3054
spec 3050 137 3055
imp 112 315
spec 185 0 849
spec 3057 17 3058
mp 2170 3059 2172
mp 3040 3056 3060
intro 2961
intro 3062
mp 633 849 3063
intro 3064
dne 3065
mp 628 3061 3066
mp 2206 3036 3067
= 137 17
imp 644 89
imp 3069 3070
imp 3071 89
= 242 6
imp 3073 89
all 3074
imp 3075 89
* 203 137
+ 3077 122
= 3078 760
imp 3079 89
imp 3076 3080
imp 3081 89
* 203 17
+ 3083 5
= 3084 760
imp 3085 89
imp 183 3086
imp 3087 89
= 123 470
imp 3089 89
all 3090
imp 3091 89
= 1006 122
imp 3093 89
all 3094
imp 3095 89
= 1017 5
imp 3097 89
all 3098
imp 3099 89
= 8 760
imp 3101 89
all 3102
imp 3103 89
= 470 1
imp 3104 3105
imp 3100 3106
spec 224 137 849
spec 3107 17 3108
= 624 178
imp 3110 89
all 3111
imp 3112 89
* 6 122
+ 3114 17
= 3115 1031
+ 58 137
= 3117 1031
imp 3118 2119
imp 3116 3119
imp 3113 3120
= 242 317
imp 3122 89
all 3123
imp 3124 89
* 178 5
+ 3126 122
= 3127 1470
* 178 1
+ 3129 470
= 3130 1470
imp 3131 214
imp 3128 3132
imp 3125 3133
all 3134
+ 604 1
= 3136 241
imp 3137 89
all 3138
imp 3139 89
* 317 5
+ 3141 137
= 3142 2905
+ 322 17
= 3144 2905
imp 3145 214
imp 3143 3146
imp 3140 3147
all 3148
all 3149
= 610 2930
= 613 2930
imp 3152 214
imp 3151 3153
imp 608 3154
all 3155
all 3156
all 3157
v n11
= 610 3159
= 613 3159
imp 3161 214
imp 3160 3162
imp 608 3163
all 3164
all 3165
all 3166
all 3167
spec 622 760 849
spec 3168 1 3169
spec 3158 5 3170
spec 3150 122 3171
spec 3135 17 3172
spec 3121 137 3173
mp 183 3174 849
mp 3085 3175 849
mp 3079 3176 849
mp 3096 3109 3177
= 3136 178
imp 3179 89
all 3180
imp 3181 89
* 6 470
+ 3183 137
= 3184 1031
+ 58 17
= 3186 1031
imp 3187 3104
imp 3185 3188
imp 3182 3189
s 760
+ 3191 1
= 3192 317
imp 3193 89
all 3194
imp 3195 89
+ 3126 470
= 3197 1470
+ 3129 122
= 3199 1470
imp 3200 214
imp 3198 3201
imp 3196 3202
all 3203
s 1031
+ 3205 1
= 3206 241
imp 3207 89
all 3208
imp 3209 89
+ 3141 760
= 3211 2905
imp 3212 3146
imp 3210 3213
all 3214
all 3215
spec 3158 122 3170
spec 3216 5 3217
spec 3204 137 3218
spec 3190 17 3219
mp 3076 3220 849
mp 3079 3221 849
mp 3085 3222 849
mp 3092 3178 3223
mp 3069 849 3224
+ 3077 5
= 3078 3226
+ 1 137
= 3228 42
imp 3229 3069
+ 1 470
= 3231 13
imp 3232 2872
all 3233
spec 46 122 849
spec 3234 5 3235
spec 3230 3077 3236
= 3184 1
= 1031 1
= 3115 3186
refl 137
law 3241
subst 2634 137 17 3224 3242
refl 3084
law 3244
subst 3240 17 137 3243 3245
= 1 3115
subst 3247 3084 760 849 3245
subst 3239 3084 3226 3246 3248
subst 3238 760 3226 3249 849
mp 3227 3237 3250
mp 644 3225 3251
intro 3252
intro 3253
mp 3085 849 849
intro 3255
intro 3256
mp 3087 849 3257
intro 3258
dne 3259
mp 3085 3254 3260
intro 3261
mp 183 849 849
intro 3263
intro 3264
mp 3087 849 3265
intro 3266
dne 3267
mp 183 3262 3268
intro 3269
+ 1174 17
= 3271 1031
imp 3272 89
imp 2152 3273
imp 3274 89
subst 3275 470 203 849 849
mp 3088 3270 3276
intro 3277
mp 3079 849 849
intro 3279
intro 3280
mp 3081 849 3281
intro 3282
dne 3283
mp 3079 3278 3284
intro 3285
mp 3076 849 849
intro 3287
intro 3288
mp 3081 849 3289
intro 3290
dne 3291
mp 3076 3286 3292
intro 3293
= 3136 5
imp 3295 89
all 3296
imp 3297 89
+ 1773 137
= 3299 1031
imp 3300 89
imp 3298 3301
imp 3302 89
subst 3303 470 203 849 849
mp 3082 3294 3304
mp 3072 849 3305
intro 3306
gen 3307
mp 3035 3068 3308
intro 3309
dne 3310
intro 3311
intro 3312
gen 3313
gen 3314
gen 3315
gen 3316
gen 3317
gen 3318
mp 656 3032 3319
intro 3320
* 604 17
+ 3322 137
s 3323
+ 3324 1
= 3325 3323
imp 3326 89
all 3327
imp 3328 89
spec 191 610 849
* 604 5
+ 3331 122
+ 3332 1
= 3333 3323
imp 3334 89
all 3335
imp 3336 89
= 3325 3332
imp 3338 89
all 3339
imp 3340 89
* 3191 122
+ 3342 470
s 3343
+ 3344 1
* 3191 17
+ 3346 137
= 3345 3347
imp 3348 89
all 3349
imp 3350 89
+ 3347 1
= 3352 5
imp 3353 89
all 3354
imp 3355 89
= 3345 5
imp 3357 89
all 3358
imp 3359 89
imp 3356 3360
imp 3351 3361
* 3205 137
+ 3363 760
s 3364
+ 3365 1
= 3366 17
imp 3367 89
all 3368
imp 3369 89
= 3366 5
imp 3371 89
all 3372
imp 3373 89
imp 118 3374
imp 3370 3375
all 3376
s 610
spec 135 3378 849
spec 3377 613 3379
spec 3362 610 3380
+ 3322 604
+ 3382 1
= 3383 3332
imp 3384 89
all 3385
imp 3386 89
= 3325 3382
imp 3388 89
all 3389
imp 3390 89
+ 3342 3191
= 3345 3392
imp 3393 89
all 3394
imp 3395 89
+ 3392 1
= 3397 5
imp 3398 89
all 3399
imp 3400 89
imp 3401 3360
imp 3396 3402
+ 609 241
spec 3377 3404 3379
spec 3403 613 3405
+ 3322 241
+ 3407 1
= 3408 3382
imp 3409 89
all 3410
imp 3411 89
= 3325 3407
imp 3413 89
all 3414
imp 3415 89
+ 3342 604
= 3345 3417
imp 3418 89
all 3419
imp 3420 89
+ 3417 1
= 3422 5
imp 3423 89
all 3424
imp 3425 89
imp 3426 3360
imp 3421 3427
+ 609 317
spec 3377 3429 3379
spec 3428 3404 3430
= 3378 3429
= 3324 1
imp 3433 3360
spec 120 3378 849
spec 3434 3429 3435
= 1 3407
addS 609 122
law 3438
refl 3429
law 3440
subst 3437 3429 3378 3439 3441
mp 3432 3436 3442
mp 3416 3431 3443
+ 3322 1
= 3445 3322
imp 3446 89
all 3447
imp 3448 89
+ 3342 1
= 3450 3342
imp 3451 89
all 3452
imp 3453 89
+ 3342 5
= 3422 3455
imp 3456 89
all 3457
imp 3458 89
imp 3298 3459
imp 3454 3460
+ 3363 1
= 3462 3363
imp 3463 89
all 3464
imp 3465 89
+ 3363 17
+ 3467 1
+ 3363 5
= 3468 3469
imp 3470 89
all 3471
imp 3472 89
imp 118 3473
imp 3466 3474
all 3475
s 1470
* 3477 470
+ 3478 1
= 3479 122
imp 3480 89
all 3481
imp 3482 89
+ 3478 17
+ 3484 1
= 3485 145
imp 3486 89
all 3487
imp 3488 89
imp 118 3489
imp 3483 3490
all 3491
all 3492
spec 154 609 849
spec 3493 609 3494
spec 3476 317 3495
spec 3461 241 3496
spec 107 609 849
mp 3449 3497 3498
mp 608 3499 849
mp 3412 3444 3500
mp 3391 3406 3501
+ 3331 1
= 3503 3332
imp 3504 89
all 3505
imp 3506 89
= 3383 3331
imp 3508 89
all 3509
imp 3510 89
= 3397 3346
imp 3512 89
all 3513
imp 3514 89
+ 3346 1
= 3516 5
imp 3517 89
all 3518
imp 3519 89
imp 3520 3401
imp 3515 3521
+ 3363 3205
+ 3523 1
= 3524 17
imp 3525 89
all 3526
imp 3527 89
= 3524 5
imp 3529 89
all 3530
imp 3531 89
imp 118 3532
imp 3528 3533
all 3534
spec 135 3404 849
spec 3535 612 3536
spec 3522 613 3537
* 604 178
+ 3539 1
= 3540 3331
imp 3541 89
all 3542
imp 3543 89
= 3383 3539
imp 3545 89
all 3546
imp 3547 89
* 3191 317
= 3397 3549
imp 3550 89
all 3551
imp 3552 89
+ 3549 1
= 3554 5
imp 3555 89
all 3556
imp 3557 89
imp 3558 3401
imp 3553 3559
* 241 6
spec 3535 3561 3536
spec 3560 612 3562
= 3404 3561
= 3382 1
imp 3565 3401
spec 120 3404 849
spec 3566 3561 3567
= 1 3539
mulS 241 5
law 3570
refl 3561
law 3572
subst 3569 3561 3404 3571 3573
mp 3564 3568 3574
mp 3548 3563 3575
= 3136 604
imp 3577 89
all 3578
imp 3579 89
= 3192 3191
imp 3581 89
all 3582
imp 3583 89
* 3191 5
= 3554 3585
imp 3586 89
all 3587
imp 3588 89
imp 2152 3589
imp 3584 3590
= 3206 3205
imp 3592 89
all 3593
imp 3594 89
* 3205 17
+ 3596 1
* 3205 5
= 3597 3598
imp 3599 89
all 3600
imp 3601 89
imp 118 3602
imp 3595 3603
all 3604
+ 3477 1
= 3606 122
imp 3607 89
all 3608
imp 3609 89
* 3477 17
+ 3611 1
= 3612 158
imp 3613 89
all 3614
imp 3615 89
imp 118 3616
imp 3610 3617
all 3618
all 3619
spec 167 241 849
spec 3620 241 3621
spec 3605 6 3622
spec 3591 1 3623
spec 107 241 849
mp 3580 3624 3625
mp 196 3626 849
mp 3544 3576 3627
mp 3511 3538 3628
= 613 613
spec 3505 17 849
refl 613
law 3632
mp 3630 3631 3633
intro 3634
mp 3507 3629 3635
mp 3387 3502 3636
mp 3341 3381 3637
= 613 610
= 3332 1
imp 3640 3356
spec 120 613 849
spec 3641 610 3642
= 1 3323
refl 610
law 3645
subst 3644 610 470 849 3646
subst 3640 470 610 3647 849
mp 3639 3643 3648
mp 3337 3638 3649
mp 3329 3330 3650
intro 3651
imp 214 89
spec 602 1 849
spec 601 5 3654
mp 3653 3655 849
mp 196 3652 3656
intro 3657
dne 3658
intro 3659
intro 3660
intro 3661
gen 3662
gen 3663
gen 3664
gen 3665
gen 3666
gen 3667
mp 623 3321 3668
intro 3669
imp 2094 89
spec 220 1 849
spec 219 5 3672
imp 131 89
= 8 122
imp 3675 89
all 3676
imp 3677 89
imp 3674 3678
spec 216 5 849
spec 3679 1 3680
mp 210 3681 849
mp 214 3673 3682
imp 645 131
spec 120 5 849
spec 3684 1 3685
refl 1
law 3687
subst 2094 1 5 849 3688
mp 114 3686 3689
mp 118 849 3690
intro 3691
mp 3671 3683 3692
intro 3693
gen 3694
gen 3695
mp 603 3670 3696
intro 3697
= 340 137
imp 3699 89
imp 339 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 267 3708
spec 352 5 849
spec 3709 1 3710
spec 971 1 972
spec 112 1 849
mp 112 3712 3713
subst 201 0 1 849 977
mp 201 849 3715
intro 3716
mp 969 3714 3717
mp 267 3711 3718
imp 2524 89
imp 682 201
imp 643 89
all 3722
imp 3723 89
imp 688 3724
imp 3725 89
imp 3721 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
spec 3729 5 849
imp 578 2731
imp 643 2633
all 3734
imp 2741 2660
all 3736
all 3737
spec 589 122 849
spec 3738 17 3739
spec 3735 5 3740
spec 3733 1 3741
mp 344 3742 849
mp 585 3732 3743
intro 3744
mp 3731 849 3745
intro 3746
gen 3747
mp 346 849 3748
intro 3749
dne 3750
mp 3720 849 3751
intro 3752
gen 3753
mp 349 3719 3754
intro 3755
dne 3756
mp 598 849 3757
intro 3758
= 0 0
imp 201 3760
+ 1164 1
= 3762 17
imp 3763 89
imp 385 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 267 3769
imp 3770 89
imp 3761 3771
imp 3772 89
spec 596 0 849
intro 977
mp 3761 849 3775
imp 267 969
spec 199 0 849
spec 3777 1 3778
mp 267 3779 849
subst 2094 1 0 849 3688
mp 968 3780 3781
intro 3782
dne 3783
intro 3784
mp 3770 3776 3785
intro 3786
mp 3773 3774 3787
intro 3788
mp 598 849 3789
intro 3790
mp 202 3759 3791
intro 3792
dne 3793
gen 3794
gen 3795
mp 600 3698 3796
intro 3797
spec 3777 17 3778
= 259 178
imp 3800 89
all 3801
imp 3802 89
imp 196 267
imp 3803 3804
spec 3053 203 3054
spec 3805 17 3806
spec 3057 1 3058
mp 112 3808 3713
mp 315 3807 3809
mp 343 849 2181
intro 3811
dne 3812
mp 339 3810 3813
mp 360 3799 3814
subst 355 17 0 849 1202
mp 2165 3815 3816
intro 3817
dne 3818
intro 3819
mp 568 849 3820
spec 579 1 849
mp 344 3822 849
intro 3823
intro 3824
mp 582 3821 3825
intro 3826
intro 3827
gen 3828
gen 3829
gen 3830
gen 3831
mp 590 3798 3832
intro 3833
+ 122 69
+ 0 70
= 3835 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
spec 468 1 849
spec 467 5 3844
+ 137 69
= 3846 3836
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
+ 137 70
= 3835 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
+ 137 158
+ 470 361
= 3862 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
+ 470 158
+ 17 361
= 3871 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 3862 3872
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3879 3886
imp 3870 3887
+ 470 504
= 3889 516
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
= 3889 507
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 514 3903
imp 3896 3904
all 3905
spec 502 1 849
spec 501 5 3907
spec 3906 17 3908
spec 3888 0 3909
+ 122 70
= 3846 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
= 458 3863
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3879 3925
spec 526 1 849
spec 525 17 3927
spec 3926 5 3928
= 70 470
imp 3930 89
all 3931
imp 3932 89
+ 470 1609
+ 17 1115
= 3934 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 3879
imp 3933 3943
= 361 760
imp 3945 89
all 3946
imp 3947 89
+ 122 2403
+ 17 2282
= 3949 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 514
imp 3948 3958
all 3959
spec 536 1 849
spec 535 122 3961
spec 3960 17 3962
spec 3944 5 3963
mp 550 849 849
intro 3965
intro 3966
mp 552 849 3967
intro 3968
dne 3969
mp 413 849 849
intro 3971
intro 3972
mp 549 3970 3973
intro 3974
dne 3975
mp 413 3964 3976
mp 481 3977 849
mp 3918 3929 3978
mp 3861 3910 3979
spec 539 1 849
spec 538 17 3981
mp 409 849 849
intro 3983
intro 3984
mp 552 849 3985
intro 3986
dne 3987
mp 409 3982 3988
mp 3853 3980 3989
mp 3843 3845 3990
mp 299 849 3991
mp 413 849 3976
imp 764 409
imp 544 3994
all 3995
imp 3996 89
imp 3933 3997
imp 3998 89
imp 3999 89
imp 1348 4000
mp 3999 849 849
intro 4002
intro 4003
mp 4001 849 4004
intro 4005
dne 4006
mp 3996 849 849
intro 4008
intro 4009
mp 3998 4007 4010
intro 4011
dne 4012
spec 3995 1 4013
+ 470 69
= 4015 3836
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
spec 467 122 3844
= 4015 3854
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
+ 760 158
= 4031 3863
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
= 4031 3872
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 3879 4045
imp 4038 4046
+ 1031 504
= 4048 516
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
= 4048 507
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 514 4062
imp 4055 4063
all 4064
spec 501 122 3907
spec 4065 17 4066
spec 4047 0 4067
+ 470 70
= 3846 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
spec 3926 122 3928
= 70 760
imp 4078 89
all 4079
imp 4080 89
= 2404 3950
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 3879
imp 4081 4089
= 361 1031
imp 4091 89
all 4092
imp 4093 89
+ 122 2424
+ 17 2426
= 4095 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 514
imp 4094 4104
all 4105
spec 535 137 3961
spec 4106 17 4107
spec 4090 122 4108
mp 544 4109 849
+ 137 1115
= 3934 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
+ 760 2403
= 4119 3950
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
+ 17 2403
+ 760 2282
= 4127 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4126 4135
+ 17 2424
= 4137 2427
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4103 4144
all 4145
spec 526 137 849
spec 4146 122 4147
spec 4136 17 4148
mp 4118 4149 849
mp 2400 4110 4150
mp 4076 4077 4151
mp 4030 4068 4152
mp 409 3982 849
mp 3853 4153 4154
mp 4022 4023 4155
mp 413 4014 4156
mp 544 4157 849
intro 4158
intro 4159
gen 4160
mp 555 3993 4161
intro 4162
mp 558 3992 4163
intro 4164
intro 4165
intro 4166
gen 4167
gen 4168
gen 4169
gen 4170
mp 567 3834 4171
intro 4172
+ 0 506
= 505 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
+ 17 2557
= 4182 459
imp 4183 89
all 4184
imp 4185 89
spec 4179 0 849
+ 5 1166
= 4188 3836
spec 4184 1 849
= 4182 1
= 158 1
+ 0 158
= 1 4193
= 4193 1
+ 0 851
spec 3 851 849
= 4193 2
refl 3836
law 4199
subst 4198 70 851 1334 4200
subst 4195 4196 851 4197 4201
subst 4194 3836 851 4202 4200
subst 4192 851 3836 4203 1334
subst 1331 70 5 849 1336
subst 645 70 3836 4204 4205
+ 5 0
add0 5
law 4208
= 4182 25
refl 4188
law 4211
subst 4210 1166 0 2566 4212
subst 4191 4207 5 4209 4213
subst 4191 5 3836 4206 4214
mp 4189 4190 4215
intro 4216
mp 4186 4187 4217
intro 4218
mp 4181 849 4219
intro 4220
gen 4221
mp 285 849 4222
intro 4223
dne 4224
intro 4225
gen 4226
gen 4227
mp 540 4173 4228
intro 4229
+ 122 1115
= 2392 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
+ 137 2282
= 2404 4239
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
+ 760 2424
+ 470 2426
= 4247 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
* 1031 573
+ 470 4256
= 4257 4239
imp 4258 89
all 4259
imp 4260 89
spec 4253 69 849
* 760 69
+ 137 4263
* 760 70
+ 122 4265
= 4264 4266
spec 4259 70 849
= 4257 1
* 1022 5
+ 137 4270
* 1031 122
* 4272 17
+ 470 4273
= 4274 1
+ 470 1022
= 4276 1
= 2392 1
+ 122 1608
* 4272 5
+ 137 4280
= 4281 1
* 17 760
* 1 4283
+ 4284 122
* 1031 158
+ 137 4286
= 1 4287
= 4287 1
+ 122 4284
= 138 3228
spec 15 122 849
spec 4291 4284 4292
= 4287 138
= 4286 1
* 760 851
* 1031 850
= 4297 1
* 1 1022
* 5 4272
= 4300 59
* 1 1031
= 2282 4302
spec 66 760 849
spec 4303 17 4304
refl 4299
law 4306
subst 4301 1022 4283 4305 4307
* 1 760
* 4309 17
* 5 1031
* 4311 1
* 5 2282
= 4312 4313
spec 85 760 1886
spec 4314 17 4315
* 1115 17
* 2403 122
= 4318 1174
spec 4303 1 4304
refl 4317
law 4321
subst 4319 1115 4309 4320 4322
= 1 4318
* 2403 1
* 1031 59
= 4325 4326
* 2424 1
* 1470 59
= 4328 4329
all 4330
spec 86 760 849
spec 4331 1 4332
spec 4327 17 4333
subst 4324 4317 4296 4334 4322
subst 4298 4317 4310 4323 4335
subst 4298 4310 4299 4316 4336
subst 4298 4299 4284 4308 4337
= 4286 2282
refl 4265
law 4340
subst 4339 70 851 1334 4341
subst 4295 4296 4284 4338 4342
refl 4266
law 4344
subst 4294 4265 4284 4343 4345
subst 4289 4290 4285 4293 4346
subst 4288 4266 4285 4347 4345
= 4281 138
= 4280 1
* 4283 1
* 122 1031
* 4352 5
= 4353 1
* 17 4309
* 122 4311
= 4356 1
* 851 760
spec 1912 760 1913
* 70 760
* 158 1031
= 4361 4302
refl 4360
law 4363
subst 4362 70 851 1334 4364
= 1 4361
spec 1792 760 1923
subst 4366 4360 4355 4367 4364
subst 4357 4360 4358 4365 4368
subst 4357 4358 4284 4359 4369
* 17 1115
* 122 2403
= 4372 361
refl 4371
law 4374
subst 4373 1115 4309 4320 4375
* 4352 1
* 122 2282
= 4377 4378
spec 1921 760 1922
spec 4379 1 4380
subst 4354 4371 4355 4376 4381
subst 4354 4355 4284 4370 4382
= 4280 64
refl 1608
law 4385
subst 4384 1022 4283 4305 4386
subst 4350 4351 4284 4383 4387
refl 4279
law 4389
subst 4349 1608 4284 4388 4390
subst 4282 4290 4285 4293 4391
subst 4282 4285 4266 4348 4392
+ 137 64
= 2392 4394
= 1 4272
refl 1022
law 4397
subst 4396 1022 470 849 4398
refl 474
law 4400
subst 4395 470 1022 4399 4401
subst 4278 4279 4266 4393 4402
subst 4277 474 4266 4403 849
+ 470 851
= 4274 4405
refl 4271
law 4407
subst 4406 1022 470 849 4408
subst 4275 472 4266 4404 4409
* 5 4283
+ 4411 137
= 1 4274
+ 137 4411
= 1006 3231
spec 15 137 849
spec 4415 4411 4416
= 4274 1006
= 4273 1
* 4283 5
* 4352 17
= 4421 1
* 5 760
* 17 4423
* 17 1031
* 122 4425
= 4426 1
* 1374 760
= 1905 1928
spec 1793 17 1794
spec 4429 760 4430
* 69 760
* 573 1031
= 4433 4302
spec 1332 5 1333
refl 4432
law 4436
subst 4434 69 1374 4435 4437
= 1 4433
= 737 1864
spec 1921 5 1922
spec 4440 760 4441
subst 4439 4432 4424 4442 4437
subst 4427 4432 4428 4438 4443
subst 4427 4428 4411 4431 4444
* 17 1609
* 122 1037
= 4447 361
spec 4303 5 4304
refl 4446
law 4450
subst 4448 1609 4423 4449 4451
spec 4379 5 4380
subst 4422 4446 4424 4452 4453
subst 4422 4424 4411 4445 4454
= 4273 851
refl 4270
law 4457
subst 4456 1022 4283 4305 4458
subst 4419 4420 4411 4455 4459
subst 4418 4270 4411 4460 4408
subst 4275 4414 4412 4417 4461
subst 4413 4271 4412 4462 4408
= 4257 1006
= 4256 1
* 760 1374
* 1031 784
= 4467 1
* 5 1022
* 17 4272
= 4470 70
refl 4469
law 4472
subst 4471 1022 4283 4305 4473
* 4423 17
* 4425 1
* 17 2282
= 4476 4477
spec 1793 760 1794
spec 4478 17 4479
* 1609 17
* 1037 122
= 4482 1174
refl 4481
law 4484
subst 4483 1609 4423 4449 4485
= 1 4482
* 1037 1
* 1031 70
= 4488 4489
spec 4331 5 4332
spec 4490 17 4491
subst 4487 4481 4466 4492 4485
subst 4468 4481 4475 4486 4493
subst 4468 4475 4469 4480 4494
subst 4468 4469 4411 4474 4495
= 4256 2282
refl 4263
law 4498
subst 4497 69 1374 4435 4499
subst 4465 4466 4411 4496 4500
refl 4264
law 4502
subst 4464 4263 4411 4501 4503
subst 4269 4414 4412 4417 4504
subst 4269 4412 4271 4463 4505
subst 4269 4271 4266 4410 4506
mp 4267 4268 4507
intro 4508
mp 4261 4262 4509
intro 4510
mp 4255 849 4511
intro 4512
gen 4513
mp 477 849 4514
intro 4515
dne 4516
mp 4246 849 4517
intro 4518
gen 4519
mp 480 849 4520
intro 4521
dne 4522
mp 4238 849 4523
intro 4524
gen 4525
mp 530 849 4526
intro 4527
dne 4528
intro 4529
intro 4530
gen 4531
gen 4532
gen 4533
gen 4534
mp 537 4230 4535
intro 4536
spec 2398 1 849
= 507 505
spec 2386 5 849
+ 137 1601
= 1 4541
refl 505
law 4543
subst 4542 505 507 849 4544
mp 4539 4540 4545
intro 4546
mp 2388 4538 4547
intro 4548
mp 2400 849 4549
intro 4550
gen 4551
mp 510 849 4552
intro 4553
dne 4554
mp 2391 849 4555
intro 4556
gen 4557
mp 513 849 4558
intro 4559
dne 4560
intro 4561
gen 4562
gen 4563
gen 4564
mp 527 4537 4565
intro 4566
= 3934 4231
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
= 4119 4239
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
+ 1031 2424
= 4582 4248
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
* 2905 5
+ 1470 4590
* 2905 1
+ 760 4592
= 4591 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
* 1470 143
+ 1031 4601
= 4602 4248
imp 4603 89
all 4604
imp 4605 89
spec 4598 145 849
* 1031 145
+ 760 4608
* 1031 25
+ 137 4610
= 4609 4611
spec 4604 25 849
= 4602 1
+ 760 4272
+ 4615 2403
* 1470 137
+ 1031 4617
* 1470 17
+ 4618 4619
= 4620 1
+ 470 1037
+ 4622 2403
+ 760 2910
+ 4624 4619
= 4625 1
+ 2404 1037
+ 760 4619
+ 4628 2910
= 4629 1
+ 4239 1037
+ 470 2424
+ 4632 2910
= 4633 1
+ 4425 137
+ 4302 4635
* 1470 145
+ 470 4637
= 1 4638
= 4638 1
+ 4302 4425
+ 137 4641
* 5 1470
* 122 1470
+ 4643 4644
+ 470 4645
= 4646 1
+ 137 4425
+ 4302 4648
+ 470 4644
+ 4643 4650
+ 4643 1
= 4651 4652
spec 4415 4425 4416
refl 4649
law 4655
subst 4653 4648 4635 4654 4656
+ 470 4652
+ 4643 1006
= 4658 4659
+ 760 8
+ 5 1017
= 4661 4662
all 4663
spec 34 137 849
spec 4664 4302 4665
spec 4660 4425 4666
subst 4647 4649 4636 4657 4667
= 4638 1006
= 4637 1
* 1031 42
+ 5 122
* 1470 4672
= 4673 1
+ 2282 1037
+ 2424 2910
= 4676 1
+ 4302 1037
+ 4643 2910
= 4679 4652
* 1 1470
= 2426 4681
spec 66 1031 849
spec 4682 17 4683
refl 4678
law 4685
subst 4680 1037 4425 4684 4686
+ 1 2910
= 4676 4688
spec 4682 1 4683
refl 4675
law 4691
subst 4689 2282 4302 4690 4692
subst 4677 4678 4641 4687 4693
* 1470 8
+ 2424 2426
= 4695 4696
* 2905 8
+ 4590 4592
= 4698 4699
all 4700
spec 74 1031 849
spec 4701 1 4702
spec 4697 17 4703
subst 4674 4675 4641 4694 4704
= 4637 2426
+ 1 122
= 123 4707
spec 15 17 849
spec 4708 1 4709
refl 4610
law 4711
subst 4706 25 42 4710 4712
subst 4670 4671 4641 4705 4713
refl 4611
law 4715
subst 4669 4610 4641 4714 4716
subst 4640 4642 4636 4668 4717
subst 4639 4611 4636 4718 4716
+ 4302 137
+ 4720 4425
+ 4643 470
+ 4722 4644
= 4723 1
+ 4722 1
= 4725 4659
* 17 2905
+ 4727 5
+ 4728 1
+ 4727 8
= 4729 4730
all 4731
spec 23 4302 849
spec 4732 137 4733
spec 4726 4425 4734
subst 4724 4649 4636 4657 4735
+ 4720 1037
+ 4722 2910
= 4738 4725
refl 4737
law 4740
subst 4739 1037 4425 4684 4741
= 4633 4688
= 4632 1
+ 137 4302
spec 4415 4302 4416
= 4632 1006
refl 4239
law 4748
subst 4747 2282 4302 4690 4749
subst 4744 4745 4720 4746 4750
refl 4631
law 4752
subst 4743 4239 4720 4751 4753
subst 4634 4737 4721 4742 4754
subst 4634 4721 4636 4736 4755
subst 4634 4636 4611 4719 4756
= 4629 4688
refl 4627
law 4759
subst 4758 2404 4239 849 4760
subst 4630 4631 4611 4757 4761
+ 4425 470
+ 4311 4763
= 1 4629
+ 4311 470
+ 4766 4425
* 17 1470
+ 4768 760
+ 4769 4644
= 4770 1
+ 470 4425
+ 4311 4772
+ 760 4644
+ 4768 4774
+ 4768 1
= 4775 4776
+ 1 760
= 1017 4778
spec 15 470 849
spec 4779 4425 4780
refl 4773
law 4782
subst 4777 4772 4763 4781 4783
+ 4769 1
+ 4768 1017
= 4785 4786
* 122 2905
+ 4788 5
+ 4789 1
+ 4788 8
= 4790 4791
all 4792
spec 23 4311 849
spec 4793 470 4794
spec 4787 4425 4795
subst 4771 4773 4764 4784 4796
+ 4766 1037
+ 4769 2910
= 4799 4785
refl 4798
law 4801
subst 4800 1037 4425 4684 4802
= 4628 1
+ 470 4311
spec 4779 4311 4780
= 4628 1017
spec 4682 5 4683
refl 2404
law 4809
subst 4807 2403 4311 4808 4810
subst 4804 4805 4766 4806 4811
subst 4758 2404 4766 4812 4760
subst 4630 4798 4767 4803 4813
subst 4630 4767 4764 4797 4814
subst 4765 4627 4764 4815 4760
+ 4763 4311
+ 4644 760
+ 4818 4768
= 4819 1
+ 4425 4766
+ 4644 4776
+ 4644 1
+ 4768 4823
= 4822 4824
* 137 2905
+ 4826 8
+ 4826 1
+ 5 4828
= 4827 4829
all 4830
spec 34 4425 849
spec 4831 4311 4832
spec 4825 470 4833
+ 4425 4805
+ 760 4768
+ 4644 4836
= 4837 4823
refl 4835
law 4839
subst 4838 4805 4766 4806 4840
+ 4818 1
+ 4644 1017
= 4842 4843
+ 4826 5
+ 4845 1
= 4846 4827
all 4847
spec 23 4425 849
spec 4848 470 4849
spec 4844 4311 4850
subst 4820 4835 4821 4841 4851
subst 4820 4821 4764 4834 4852
+ 4763 2403
+ 4818 4619
= 4855 4842
refl 4854
law 4857
subst 4856 2403 4311 4808 4858
+ 1 4619
= 4625 4860
= 4624 1
= 4624 1017
refl 4622
law 4864
subst 4863 1037 4425 4684 4865
subst 4862 4772 4763 4781 4866
refl 4623
law 4868
subst 4861 4622 4763 4867 4869
subst 4626 4854 4817 4859 4870
subst 4626 4817 4764 4853 4871
subst 4626 4764 4627 4816 4872
subst 4626 4627 4611 4762 4873
= 4620 4860
refl 4616
law 4876
subst 4875 4615 4622 849 4877
subst 4621 4623 4611 4874 4878
+ 4352 760
+ 4311 4880
= 1 4620
+ 4880 4311
* 137 1470
+ 4884 1031
+ 4885 4768
= 4886 1
+ 4311 760
+ 4352 4888
+ 4884 4776
+ 4884 1
+ 4768 4891
= 4890 4892
* 470 2905
+ 4894 8
+ 4894 1
+ 5 4896
= 4895 4897
all 4898
spec 34 4352 849
spec 4899 4311 4900
spec 4893 760 4901
+ 760 4311
+ 4352 4903
+ 1031 4768
+ 4884 4905
= 4906 4891
+ 1 1031
= 1032 4908
spec 15 760 849
spec 4909 4311 4910
refl 4904
law 4912
subst 4907 4903 4888 4911 4913
+ 4885 1
+ 4884 1032
= 4915 4916
+ 4894 5
+ 4918 1
= 4919 4895
all 4920
spec 23 4352 849
spec 4921 760 4922
spec 4917 4311 4923
subst 4887 4904 4889 4914 4924
subst 4887 4889 4881 4902 4925
+ 4880 2403
+ 4885 4619
= 4928 4915
refl 4927
law 4930
subst 4929 2403 4311 4808 4931
= 4618 1
+ 760 4352
spec 4909 4352 4910
= 4618 1032
spec 4682 122 4683
refl 4615
law 4938
subst 4936 4272 4352 4937 4939
subst 4933 4934 4880 4935 4940
subst 4875 4615 4880 4941 4877
subst 4621 4927 4883 4932 4942
subst 4621 4883 4881 4926 4943
subst 4882 4616 4881 4944 4877
+ 4311 4352
+ 760 4946
+ 4768 4884
+ 1031 4948
= 4949 1
+ 4311 4934
+ 1031 4884
+ 4768 4952
= 4953 4776
refl 4951
law 4955
subst 4954 4934 4880 4935 4956
+ 1031 4776
+ 4768 1032
= 4958 4959
+ 1470 8
+ 1470 1
+ 5 4962
= 4961 4963
all 4964
spec 34 760 849
spec 4965 4311 4966
spec 4960 4352 4967
subst 4950 4951 4881 4957 4968
= 4602 1032
= 4601 1
* 1031 4672
+ 17 137
* 1470 4973
= 4974 1
+ 2403 4272
+ 4619 4617
= 4977 1
+ 4311 4272
+ 4768 4617
= 4980 4776
refl 4979
law 4982
subst 4981 4272 4352 4937 4983
+ 1 4617
= 4977 4985
refl 4976
law 4987
subst 4986 2403 4311 4808 4988
subst 4978 4979 4946 4984 4989
* 1470 25
+ 4619 2426
= 4991 4992
spec 4701 5 4702
spec 4993 122 4994
subst 4975 4976 4946 4990 4995
= 4601 2426
spec 4291 5 4292
refl 4608
law 4999
subst 4997 145 4672 4998 5000
subst 4971 4972 4946 4996 5001
refl 4609
law 5003
subst 4970 4608 4946 5002 5004
subst 4614 4947 4881 4969 5005
subst 4614 4881 4616 4945 5006
subst 4614 4616 4611 4879 5007
mp 4612 4613 5008
intro 5009
mp 4606 4607 5010
intro 5011
mp 4600 849 5012
intro 5013
gen 5014
mp 4242 849 5015
intro 5016
dne 5017
mp 4589 849 5018
intro 5019
gen 5020
mp 4245 849 5021
intro 5022
dne 5023
mp 4581 849 5024
intro 5025
gen 5026
mp 477 849 5027
intro 5028
dne 5029
mp 4574 849 5030
intro 5031
gen 5032
mp 480 849 5033
intro 5034
dne 5035
intro 5036
intro 5037
gen 5038
gen 5039
gen 5040
gen 5041
mp 503 4567 5042
intro 5043
+ 122 156
= 506 5045
imp 5046 89
all 5047
imp 5048 89
= 506 156
imp 5050 89
all 5051
imp 5052 89
+ 137 5
= 473 5054
imp 5055 89
all 5056
imp 5057 89
= 473 137
imp 5059 89
all 5060
imp 5061 89
imp 5058 5062
imp 1058 5063
imp 1123 1119
imp 1127 5065
all 5066
spec 456 122 849
spec 5067 17 5068
spec 5064 158 5069
= 158 158
spec 5051 5 849
refl 158
law 5073
mp 5071 5072 5074
intro 5075
mp 5053 5070 5076
= 361 458
spec 5047 1 849
= 504 1
= 1 5045
refl 458
law 5082
subst 5081 458 459 849 5083
+ 0 504
= 1 5085
= 5085 1
+ 0 1174
spec 3 1174 849
= 5085 2
refl 459
law 5091
subst 5090 361 1174 1892 5092
subst 5087 5088 1174 5089 5093
subst 5086 459 1174 5094 5092
subst 5080 1174 459 5095 1892
subst 5080 459 458 5084 5096
mp 5078 5079 5097
intro 5098
mp 5049 5077 5099
mp 531 849 5100
intro 5101
gen 5102
mp 462 849 5103
intro 5104
dne 5105
mp 439 849 5106
intro 5107
gen 5108
mp 465 849 5109
intro 5110
dne 5111
intro 5112
gen 5113
gen 5114
mp 469 5044 5115
intro 5116
+ 5 17
= 361 5118
imp 5119 89
all 5120
imp 5121 89
= 506 18
imp 5123 89
all 5124
imp 5125 89
imp 5126 1054
imp 1964 5127
= 473 18
imp 5129 89
all 5130
imp 5131 89
imp 5132 1058
imp 1544 5133
all 5134
spec 451 17 849
spec 5135 1 5136
spec 5128 5 5137
mp 447 5138 849
spec 2694 1 2695
subst 1054 8 13 5140 849
mp 5122 5139 5141
intro 5142
intro 5143
gen 5144
gen 5145
gen 5146
mp 457 5117 5147
intro 5148
+ 122 17
= 506 5150
imp 5151 89
all 5152
+ 137 122
+ 5154 1
= 5155 137
imp 5156 89
all 5157
imp 5158 89
spec 102 137 849
subst 1127 0 17 3816 5160
intro 5161
= 123 0
imp 5163 89
all 5164
imp 5165 89
spec 294 17 849
+ 122 137
+ 5168 1
+ 0 137
= 5169 5170
imp 5171 89
all 5172
imp 5173 89
+ 5054 1
+ 0 5
= 5175 5176
imp 5177 89
all 5178
imp 5179 89
= 138 0
imp 5181 89
all 5182
imp 5183 89
imp 5180 5184
+ 470 5
+ 5186 1
= 5187 18
imp 5188 89
all 5189
imp 5190 89
imp 5191 1010
all 5192
spec 176 17 849
spec 5193 0 5194
spec 5185 122 5195
= 5155 5170
imp 5197 89
all 5198
imp 5199 89
= 5169 5154
imp 5201 89
all 5202
imp 5203 89
+ 137 470
+ 5205 1
+ 470 137
= 5206 5207
imp 5208 89
all 5209
imp 5210 89
+ 5207 1
= 5212 5
imp 5213 89
all 5214
imp 5215 89
= 5206 5
imp 5217 89
all 5218
imp 5219 89
imp 5216 5220
imp 5211 5221
+ 0 122
+ 470 760
+ 5224 1
= 5225 17
imp 5226 89
all 5227
imp 5228 89
= 5225 5
imp 5230 89
all 5231
imp 5232 89
imp 118 5233
imp 5229 5234
all 5235
+ 17 122
spec 135 5237 849
spec 5236 5150 5238
spec 5222 5223 5239
= 5237 5150
= 5168 1
imp 5242 5220
spec 120 5237 849
spec 5243 5150 5244
= 1 5154
spec 4291 17 4292
refl 5150
law 5248
subst 5246 5150 5237 5247 5249
mp 5241 5245 5250
mp 5204 5240 5251
= 138 5170
imp 5253 89
all 5254
imp 5255 89
= 5212 470
imp 5257 89
all 5258
imp 5259 89
imp 1062 5216
imp 5260 5261
+ 760 470
+ 5263 1
= 5264 17
imp 5265 89
all 5266
imp 5267 89
= 5264 5
imp 5269 89
all 5270
imp 5271 89
imp 118 5272
imp 5268 5273
all 5274
spec 135 5150 849
spec 5275 122 5276
spec 5262 5223 5277
mp 5159 5278 849
= 122 5223
= 137 1
imp 5281 1062
spec 120 122 849
spec 5282 5223 5283
= 1 5170
spec 3 122 849
refl 5223
law 5287
subst 5285 5223 122 5286 5288
mp 5280 5284 5289
mp 5256 5279 5290
mp 5200 5252 5291
mp 5174 5196 5292
mp 5166 5167 5293
mp 354 5162 5294
intro 5295
= 2843 137
imp 5297 89
all 5298
imp 5299 89
= 5155 471
imp 5301 89
all 5302
imp 5303 89
= 5212 1022
imp 5305 89
all 5306
imp 5307 89
= 1023 5
imp 5309 89
all 5310
imp 5311 89
imp 5312 5216
imp 5308 5313
spec 5275 506 5276
spec 5314 122 5315
= 5150 506
= 5154 1
imp 5318 5216
spec 120 5150 849
spec 5319 506 5320
= 1 471
refl 506
law 5323
subst 5322 506 5150 849 5324
mp 5317 5321 5325
mp 5304 5316 5326
= 2622 137
imp 5328 89
all 5329
imp 5330 89
= 2843 1601
imp 5332 89
all 5333
imp 5334 89
* 760 122
= 1023 5336
imp 5337 89
all 5338
imp 5339 89
+ 5336 1
= 5341 5
imp 5342 89
all 5343
imp 5344 89
imp 5345 5312
imp 5340 5346
+ 4272 1
= 5348 17
imp 5349 89
all 5350
imp 5351 89
= 5348 5
imp 5353 89
all 5354
imp 5355 89
imp 118 5356
imp 5352 5357
all 5358
spec 135 506 849
spec 5359 504 5360
spec 5347 122 5361
= 1006 470
imp 5363 89
all 5364
imp 5365 89
= 1017 760
imp 5367 89
all 5368
imp 5369 89
= 1023 1609
imp 5371 89
all 5372
imp 5373 89
imp 118 5374
imp 5370 5375
= 1032 1031
imp 5377 89
all 5378
imp 5379 89
= 1038 2403
imp 5381 89
all 5382
imp 5383 89
imp 118 5384
imp 5380 5385
all 5386
= 4962 122
imp 5388 89
all 5389
imp 5390 89
+ 4619 1
= 5392 158
imp 5393 89
all 5394
imp 5395 89
imp 118 5396
imp 5391 5397
all 5398
all 5399
spec 167 137 849
spec 5400 137 5401
spec 5387 1 5402
spec 5376 5 5403
spec 107 137 849
mp 5366 5404 5405
mp 214 5406 3682
mp 5335 5362 5407
= 504 122
= 1601 1
imp 5410 5345
spec 120 504 849
spec 5411 122 5412
mp 5409 5413 849
mp 5331 5408 5414
mp 5300 5327 5415
mp 5159 5296 5416
mp 1968 849 5417
intro 5418
= 1115 137
imp 5420 89
all 5421
imp 5422 89
spec 5421 1 849
= 2384 5154
+ 1 1609
= 5426 3228
= 1609 137
imp 5427 5428
+ 1 1037
= 5430 13
= 1037 5
imp 5431 5432
all 5433
spec 46 473 849
spec 5434 122 5435
spec 5429 137 5436
= 3934 1
+ 1601 473
+ 5336 1609
= 5440 1
* 470 25
* 760 145
= 5443 1
= 5443 1115
refl 5442
law 5446
subst 5445 25 5 849 5447
subst 5444 471 5154 849 5448
= 1 5443
* 760 123
+ 5336 1115
= 5451 5452
* 1031 8
+ 2403 2282
= 5454 5455
all 5456
spec 74 470 849
spec 5457 17 5458
spec 5453 1 5459
subst 5450 5442 5439 5460 5447
subst 5441 5442 5154 5449 5461
= 3934 5426
= 1 5336
refl 1601
law 5465
subst 5464 1601 137 849 5466
refl 2384
law 5468
subst 5463 137 1601 5467 5469
subst 5438 5439 5154 5462 5470
mp 5425 5437 5471
mp 1965 5424 5472
intro 5473
mp 5423 849 5474
intro 5475
gen 5476
mp 117 849 5477
intro 5478
dne 5479
mp 1968 849 5480
intro 5481
mp 210 5419 5482
intro 5483
dne 5484
mp 1968 849 5485
intro 5486
gen 5487
mp 5153 849 5488
intro 5489
dne 5490
mp 1964 849 5491
intro 5492
gen 5493
mp 438 849 5494
intro 5495
dne 5496
intro 5497
intro 5498
gen 5499
gen 5500
gen 5501
mp 452 5149 5502
intro 5503
mp 419 849 849
intro 5505
intro 5506
mp 421 849 5507
intro 5508
dne 5509
mp 299 849 849
intro 5511
intro 5512
mp 418 5510 5513
intro 5514
dne 5515
mp 299 849 5516
mp 421 849 3985
intro 5518
dne 5519
mp 409 849 5520
imp 413 409
imp 544 5522
= 70 122
imp 5524 89
all 5525
imp 5526 89
all 5523
imp 5528 89
imp 5527 5529
imp 5530 89
imp 5531 89
imp 1348 5532
mp 5531 849 849
intro 5534
intro 5535
mp 5533 849 5536
intro 5537
dne 5538
mp 5528 849 849
intro 5540
intro 5541
mp 5530 5539 5542
intro 5543
dne 5544
spec 5523 1 5545
mp 413 5546 849
mp 409 5547 849
intro 5548
intro 5549
gen 5550
mp 425 5521 5551
intro 5552
mp 428 5517 5553
intro 5554
intro 5555
gen 5556
gen 5557
gen 5558
mp 435 5504 5559
intro 5560
+ 17 51
+ 5562 1
+ 5 51
= 5563 5564
imp 5565 89
all 5566
imp 5567 89
= 5175 18
imp 5569 89
all 5570
imp 5571 89
= 138 17
imp 5573 89
all 5574
imp 5575 89
imp 5572 5576
all 5577
spec 176 5 849
spec 5578 1 5579
spec 174 51 5580
= 179 5564
imp 5582 89
all 5583
imp 5584 89
= 5563 178
imp 5586 89
all 5587
imp 5588 89
+ 122 51
+ 5590 1
= 5591 317
imp 5592 89
all 5593
imp 5594 89
= 5591 5
imp 5596 89
all 5597
imp 5598 89
imp 2152 5599
imp 5595 5600
+ 1 51
+ 137 51
+ 5603 1
= 5604 17
imp 5605 89
all 5606
imp 5607 89
= 5604 5
imp 5609 89
all 5610
imp 5611 89
imp 118 5612
imp 5608 5613
all 5614
spec 135 5564 849
spec 5615 6 5616
spec 5601 5602 5617
= 5564 6
= 5562 1
imp 5620 5599
spec 120 5564 849
spec 5621 6 5622
+ 51 5
= 1 178
= 178 1
spec 2694 51 2695
= 1 5562
s 4207
+ 17 0
s 5630
= 5631 203
refl 5629
law 5633
subst 5632 4207 5 4209 5634
addS 5 0
law 5636
subst 5620 5629 6 5635 5637
refl 5564
law 5639
subst 5628 5564 6 5638 5640
subst 5626 5564 5624 5627 5641
refl 6
law 5643
subst 5625 6 5624 5642 5644
subst 5620 5624 6 5645 5627
mp 5619 5623 5646
mp 5589 5618 5647
= 7 5564
imp 5649 89
all 5650
imp 5651 89
imp 196 2152
imp 3113 5653
= 242 17
imp 5655 89
all 5656
imp 5657 89
imp 118 3048
imp 5658 5659
all 5660
spec 135 6 849
spec 5661 203 5662
spec 5654 5602 5663
mp 183 5664 849
= 203 5602
= 6 1
imp 5667 196
spec 120 203 849
spec 5668 5602 5669
= 1 5564
spec 15 1 849
spec 14 51 5672
refl 5602
law 5674
subst 5671 5602 259 5673 5675
= 5564 1
+ 1 0
s 5678
= 5629 203
add0 1
law 5681
refl 5679
law 5683
subst 5680 5678 1 5682 5684
addS 1 0
law 5686
subst 5677 5679 203 5685 5687
subst 5671 5602 203 5688 5675
subst 5667 5602 259 5673 5689
subst 5667 259 5602 5676 5690
mp 5666 5670 5691
mp 5652 5665 5692
mp 5585 5648 5693
mp 5568 5581 5694
intro 5695
gen 5696
gen 5697
mp 405 5561 5698
intro 5699
imp 373 89
all 5701
imp 5702 89
imp 2614 89
all 5704
imp 5705 89
spec 5704 1 849
imp 578 2614
imp 643 2646
all 5709
imp 2741 2673
all 5711
all 5712
spec 377 122 849
spec 5713 17 5714
spec 5710 5 5715
spec 5708 1 5716
mp 344 5717 849
mp 373 5707 5718
intro 5719
mp 5706 849 5720
intro 5721
gen 5722
mp 346 849 5723
intro 5724
dne 5725
mp 5703 849 5726
intro 5727
gen 5728
mp 349 3719 5729
intro 5730
dne 5731
mp 400 849 5732
intro 5733
= 5 5
imp 201 5735
+ 59 17
= 5737 17
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 196 5742
imp 5743 89
imp 267 5744
imp 5745 89
imp 5736 5746
imp 5747 89
spec 398 5 849
intro 1720
mp 5736 849 5750
mp 5745 5751 3785
intro 5752
mp 5748 5749 5753
intro 5754
mp 400 849 5755
intro 5756
mp 202 5734 5757
intro 5758
dne 5759
gen 5760
gen 5761
mp 402 5700 5762
intro 5763
mp 356 849 3820
mp 339 849 3813
spec 364 5 849
mp 343 849 2756
intro 5768
dne 5769
mp 341 5767 5770
intro 5771
mp 366 5766 5772
intro 5773
intro 5774
mp 370 5765 5775
intro 5776
intro 5777
gen 5778
gen 5779
gen 5780
gen 5781
mp 378 5764 5782
intro 5783
spec 310 1 849
mp 267 5785 849
imp 2518 89
all 5787
imp 5788 89
imp 2531 89
all 5790
imp 5791 89
subst 380 5 203 849 1720
= 7 178
imp 5794 89
all 5795
imp 5796 89
+ 3129 5
= 5798 137
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
imp 5805 89
all 5806
spec 334 1 849
spec 333 17 5808
+ 3141 1
= 5810 470
imp 5811 89
imp 2136 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
= 7 604
imp 5821 89
all 5822
imp 5823 89
+ 609 1
= 5825 760
imp 5826 89
imp 5824 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
spec 5833 1 849
= 179 317
imp 5837 89
all 5838
imp 5839 89
imp 5840 5800
imp 5841 89
spec 5815 5 849
mp 5840 849 849
mp 5799 5844 849
intro 5845
mp 5842 5843 5846
intro 5847
mp 5817 5836 5848
intro 5849
mp 5835 849 5850
intro 5851
gen 5852
mp 5801 849 5853
intro 5854
dne 5855
intro 5856
mp 5802 849 849
intro 5858
intro 5859
mp 5804 849 5860
intro 5861
dne 5862
mp 5802 5857 5863
intro 5864
mp 5797 849 849
intro 5866
intro 5867
mp 5804 849 5868
intro 5869
dne 5870
mp 5797 5865 5871
intro 5872
mp 5805 5873 849
mp 5820 849 5874
intro 5875
gen 5876
mp 5807 5809 5877
intro 5878
dne 5879
subst 5792 203 5 5793 5880
mp 5789 849 5881
intro 5882
gen 5883
mp 206 5786 5884
intro 5885
dne 5886
intro 5887
gen 5888
gen 5889
mp 353 5784 5890
intro 5891
= 323 178
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 321 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 333 5902
all 5903
= 5798 0
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5797 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
ind 333
+ 58 0
= 5916 0
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 315 5921
imp 5922 89
spec 5912 0 849
spec 315 1 849
mp 315 849 5925
* 203 0
+ 5927 0
= 5928 0
spec 5918 0 849
* 6 0
+ 5931 0
= 5932 1
mul0 203
law 5934
add0 5927
law 5936
subst 5933 5927 0 5935 5937
mp 5929 5930 5938
intro 5939
mp 5920 5926 5940
intro 5941
mp 5923 5924 5942
intro 5943
mp 5914 5915 5944
+ 612 5
= 5946 317
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 2136 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
mp 327 849 849
intro 5957
intro 5958
mp 329 849 5959
intro 5960
dne 5961
* 604 1
+ 5963 5
= 5964 241
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5824 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
= 6 317
imp 5975 89
s 178
+ 5977 1
= 5978 241
imp 5979 89
all 5980
imp 5981 89
+ 612 178
= 5983 317
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 5982 5988
imp 5989 89
spec 5972 6 849
= 179 241
imp 5992 89
all 5993
imp 5994 89
imp 5626 89
s 317
+ 5997 1
= 5998 5
imp 5999 89
all 6000
imp 6001 89
imp 5996 6002
imp 2152 6003
spec 220 6 849
spec 6004 317 6005
mp 5995 6006 849
mp 5976 6007 849
mp 5982 849 6008
+ 322 6
= 6010 178
spec 5985 1 849
+ 609 178
= 6013 1
s 323
+ 609 17
s 6016
= 6017 203
refl 6015
law 6019
subst 6018 323 17 849 6020
addS 322 5
law 6022
subst 6014 6015 178 6021 6023
mp 6011 6012 6024
intro 6025
mp 5987 6009 6026
intro 6027
mp 5990 5991 6028
intro 6029
mp 5974 849 6030
intro 6031
+ 612 0
= 6033 317
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 3044 6038
imp 6039 89
spec 5972 0 849
spec 315 122 849
mp 3044 849 6042
* 317 203
+ 6044 0
= 6045 178
spec 6035 203 849
+ 3561 0
= 6048 1
+ 322 317
= 3404 1
+ 64 1
+ 64 178
= 6052 6053
= 1 241
subst 5625 6 317 849 5644
refl 317
law 6057
subst 6055 317 6 6056 6058
+ 58 6
refl 6060
law 6061
subst 6054 6 317 6059 6062
subst 6051 6010 178 6024 6063
mulS 317 1
law 6065
add0 6044
law 6067
subst 6049 6044 6050 6066 6068
subst 6049 6050 178 6064 6069
mp 6046 6047 6070
intro 6071
mp 6037 6043 6072
intro 6073
mp 6040 6041 6074
intro 6075
mp 5974 849 6076
intro 6077
mp 5976 6032 6078
intro 6079
dne 6080
mp 5974 849 6081
intro 6082
gen 6083
mp 326 5962 6084
intro 6085
dne 6086
intro 6087
mp 321 849 849
intro 6089
intro 6090
mp 329 849 6091
intro 6092
dne 6093
mp 321 6088 6094
mp 5956 849 6095
intro 6096
gen 6097
mp 332 849 6098
intro 6099
dne 6100
intro 6101
gen 6102
mp 5904 5945 6103
gen 6104
mp 335 5892 6105
intro 6106
gen 3809
mp 316 6107 6108
intro 6109
spec 208 1 849
mp 202 6111 3783
intro 6112
gen 6113
mp 311 6110 6114
intro 6115
mp 102 849 1726
spec 92 1 849
mp 92 849 6118
intro 849
intro 6120
gen 6121
mp 302 6119 6122
intro 6123
mp 305 6117 6124
intro 6125
gen 6126
mp 309 6116 6127
intro 6128
spec 224 1 849
spec 223 0 6130
mp 293 6131 849
mp 112 6132 3713
intro 6133
gen 6134
mp 295 6129 6135
intro 6136
= 2511 17
imp 6138 89
all 6139
imp 6140 89
= 123 158
imp 6142 89
all 6143
imp 6144 89
= 138 156
imp 6146 89
all 6147
imp 6148 89
= 157 5
imp 6150 89
all 6151
imp 6152 89
imp 6153 1005
imp 6149 6154
imp 118 1062
imp 1010 6156
all 6157
spec 135 17 849
spec 6158 70 6159
spec 6155 5 6160
= 138 504
imp 6162 89
all 6163
imp 6164 89
imp 267 6165
spec 281 17 849
spec 6166 1 6167
mp 267 6168 3718
mp 6145 6161 6169
imp 4192 6153
spec 120 70 849
spec 6171 5 6172
mp 283 6173 849
mp 6141 6170 6174
intro 6175
= 158 361
subst 6177 1 0 849 1336
subst 4192 1166 0 2566 6178
subst 645 70 0 6179 4205
mp 379 849 6180
intro 6181
mp 202 6176 6182
mp 127 849 6183
intro 6184
gen 6185
mp 285 849 6186
intro 6187
dne 6188
intro 6189
intro 6190
gen 6191
gen 6192
mp 290 6137 6193
intro 6194
+ 1241 1
= 6196 69
imp 6197 89
all 6198
imp 6199 89
= 25 1241
imp 6201 89
all 6202
imp 6203 89
* 122 51
= 123 6205
imp 6206 89
all 6207
imp 6208 89
+ 6205 1
= 6210 5
imp 6211 89
all 6212
imp 6213 89
imp 6214 131
imp 6209 6215
imp 118 1005
imp 5576 6217
all 6218
spec 135 5 849
spec 6219 1167 6220
spec 6216 59 6221
= 5 1167
spec 3684 1167 3685
= 1 1241
spec 53 5 849
refl 1167
law 6227
subst 6225 1167 5 6226 6228
mp 6223 6224 6229
mp 6204 6222 6230
= 6210 158
imp 6232 89
all 6233
imp 6234 89
imp 267 6235
imp 1001 6236
= 138 137
imp 6238 89
all 6239
imp 6240 89
= 157 504
imp 6242 89
all 6243
imp 6244 89
imp 118 6245
imp 6241 6246
all 6247
= 2622 158
imp 6249 89
all 6250
imp 6251 89
imp 118 6252
imp 3096 6253
all 6254
all 6255
spec 167 5 849
spec 6256 5 6257
spec 6248 51 6258
spec 6237 1 6259
mp 2016 6260 2038
mp 267 6261 849
mp 6200 6231 6262
intro 6263
gen 6264
gen 6265
mp 282 6195 6266
intro 6267
* 51 51
+ 6269 1
= 6270 69
imp 6271 89
all 6272
imp 6273 89
= 259 6269
imp 6275 89
all 6276
imp 6277 89
= 6270 5
imp 6279 89
all 6280
imp 6281 89
imp 6282 267
imp 6278 6283
spec 3053 6269 3054
spec 6284 59 6285
= 51 6269
= 51 1
imp 6288 267
spec 120 51 849
spec 6289 6269 6290
= 1 6269
spec 56 51 849
refl 6269
law 6294
subst 6292 6269 51 6293 6295
mp 6287 6291 6296
mp 6278 6286 6297
= 6270 158
imp 6299 89
all 6300
imp 6301 89
imp 267 6302
imp 360 6303
* 51 17
+ 6305 1
= 6306 504
imp 6307 89
all 6308
imp 6309 89
imp 118 6310
imp 688 6311
all 6312
= 6306 158
imp 6314 89
all 6315
imp 6316 89
imp 118 6317
imp 360 6318
all 6319
all 6320
spec 167 51 849
spec 6321 5 6322
spec 6313 51 6323
spec 6304 1 6324
mp 263 6325 849
mp 267 6326 849
mp 6274 6298 6327
intro 6328
intro 6329
gen 6330
gen 6331
mp 275 6268 6332
intro 6333
+ 241 17
+ 6335 1
= 6336 145
imp 6337 89
all 6338
imp 6339 89
= 248 6335
imp 6341 89
all 6342
imp 6343 89
+ 470 122
s 6345
+ 6346 1
+ 604 122
= 6347 6348
imp 6349 89
all 6350
imp 6351 89
+ 6348 1
= 6353 5
imp 6354 89
all 6355
imp 6356 89
= 6347 5
imp 6358 89
all 6359
imp 6360 89
imp 6357 6361
imp 6352 6362
+ 760 137
s 6364
+ 6365 1
= 6366 17
imp 6367 89
all 6368
imp 6369 89
= 6366 5
imp 6371 89
all 6372
imp 6373 89
imp 118 6374
imp 6370 6375
all 6376
+ 317 5
s 145
spec 135 6379 849
spec 6377 6378 6380
spec 6363 25 6381
= 6379 6378
= 247 1
imp 6384 6361
spec 120 6379 849
spec 6385 6378 6386
= 1 6335
s 138
= 242 6389
spec 11 122 849
spec 6390 5 6391
refl 6378
law 6393
subst 6388 6378 6379 6392 6394
mp 6383 6387 6395
mp 6344 6382 6396
= 3136 137
imp 6398 89
all 6399
imp 6400 89
= 6353 5054
imp 6402 89
all 6403
imp 6404 89
imp 131 6405
imp 6401 6406
= 3192 470
imp 6408 89
all 6409
imp 6410 89
+ 3191 17
+ 6412 1
= 6413 5186
imp 6414 89
all 6415
imp 6416 89
imp 118 6417
imp 6411 6418
all 6419
= 3206 122
imp 6421 89
all 6422
imp 6423 89
+ 3205 17
+ 6425 1
= 6426 145
imp 6427 89
all 6428
imp 6429 89
imp 118 6430
imp 6424 6431
all 6432
all 6433
spec 154 317 849
spec 6434 17 6435
spec 6420 5 6436
spec 6407 1 6437
mp 246 6438 849
mp 118 6439 849
mp 6340 6397 6440
intro 6441
intro 6442
gen 6443
gen 6444
gen 6445
gen 6446
mp 258 6334 6447
intro 6448
imp 127 89
= 231 230
= 123 137
imp 6452 89
all 6453
imp 6454 89
= 230 1753
imp 6456 2201
imp 6455 6457
= 1753 231
imp 6459 644
imp 5576 6460
all 6461
spec 236 5 849
spec 6462 17 6463
spec 6458 1 6464
imp 1005 89
imp 6466 2119
spec 216 17 849
spec 6467 5 6468
mp 6450 6469 849
mp 722 6465 6470
* 122 6
= 1 6472
refl 230
law 6474
subst 6473 230 231 849 6475
mp 6451 6471 6476
subst 380 5 17 6477 1720
mp 37 849 6478
intro 6479
= 1753 230
= 122 17
imp 6481 6482
imp 142 6483
* 137 203
= 6485 231
imp 6486 2848
imp 1010 6487
all 6488
spec 236 17 849
spec 6489 5 6490
spec 6484 1 6491
mp 127 6492 849
mp 232 6493 849
mp 37 849 6494
intro 6495
mp 6450 6480 6496
intro 6497
dne 6498
intro 6499
gen 6500
gen 6501
gen 6502
mp 240 6449 6503
intro 6504
* 1 6
= 6506 0
= 137 138
+ 137 0
= 1 6509
refl 2561
law 6511
subst 6510 2561 122 2563 6512
subst 6508 0 1 3781 6513
subst 5281 123 17 849 6514
intro 6515
= 6052 0
+ 1374 1
= 6518 0
imp 6519 201
spec 228 64 849
spec 6520 1 6521
+ 1374 5
= 6523 1
* 5 178
= 1 6525
mulS 1 5
law 6527
refl 6506
law 6529
subst 6526 6506 6052 6528 6530
subst 6524 6506 0 849 6531
mp 6517 6522 6532
mp 201 6516 6533
intro 6534
+ 6472 6506
+ 6472 0
= 6536 6537
+ 1 6525
= 6539 5678
= 6525 0
imp 6540 6541
* 17 317
+ 1 6543
= 6544 13
= 6543 5
imp 6545 6546
all 6547
spec 46 6506 849
spec 6548 0 6549
spec 6542 6472 6550
* 137 178
+ 6552 6525
= 6553 1
* 123 6
* 5054 178
= 6556 1
* 17 6
* 122 178
= 6559 1
+ 6552 0
= 1 6561
add0 6472
law 6563
refl 6537
law 6565
subst 6562 6537 6472 6564 6566
= 1 6552
refl 6472
law 6569
subst 6568 6472 6558 849 6570
subst 6560 6472 6537 6567 6571
* 1 178
= 6556 6573
refl 6555
law 6575
subst 6574 123 17 849 6576
subst 6557 6558 6537 6572 6577
+ 850 122
+ 64 6579
+ 1 6580
= 1 6556
* 4707 5624
+ 5 137
+ 51 17
* 6584 6585
= 6586 1
+ 1 64
+ 6588 6579
+ 5 1374
+ 6590 1
+ 5 6518
= 6591 6592
spec 23 1 849
spec 22 64 6594
spec 6593 6579 6595
* 1 5624
* 122 5624
+ 6597 6598
* 5 6585
* 137 6585
+ 6600 6601
= 6602 1
+ 6588 6598
+ 6590 6601
= 6605 6591
= 6601 1
+ 122 850
spec 4291 850 4292
+ 6205 158
+ 1277 156
= 6611 1
+ 122 158
+ 137 156
= 6614 138
refl 6613
law 6616
subst 6615 158 850 1136 6617
+ 1 156
= 6611 6619
spec 53 122 849
refl 6610
law 6622
subst 6620 6205 122 6621 6623
subst 6612 6613 6608 6618 6624
* 137 259
+ 1277 506
= 6626 6627
* 470 8
+ 471 473
= 6629 6630
all 6631
spec 74 122 849
spec 6632 51 6633
spec 6628 5 6634
subst 6607 6610 6608 6625 6635
subst 6607 6608 6579 6609 6636
refl 6604
law 6638
subst 6606 6598 6579 6637 6639
+ 1 6601
= 6602 6641
= 6600 1
+ 52 64
+ 1167 1374
+ 1 1374
= 6645 6646
refl 6644
law 6648
subst 6647 52 1 1213 6649
* 5 259
+ 1167 59
= 6651 6652
spec 74 1 849
spec 73 51 6654
spec 6653 5 6655
subst 6643 6644 6588 6650 6656
refl 6599
law 6658
subst 6642 6597 6588 6657 6659
subst 6603 6604 6589 6640 6660
* 6584 1
+ 59 506
= 6662 6663
spec 80 1 849
spec 79 122 6665
spec 6664 5624 6666
subst 6587 6599 6589 6661 6667
subst 6587 6589 6581 6596 6668
* 4707 6
* 6584 178
= 6671 6662
refl 6670
law 6673
subst 6672 6 5624 5642 6674
spec 4291 1 4292
subst 6574 123 4707 6676 6576
subst 6557 6670 6583 6675 6677
subst 6557 6583 6581 6669 6678
subst 6582 6555 6581 6679 6576
+ 6579 6588
+ 779 137
+ 6682 6590
= 6683 1
+ 64 122
+ 1 6685
+ 850 6686
+ 1374 137
+ 5 6688
+ 779 6689
= 6690 1
+ 850 6685
+ 1 6692
+ 779 6688
+ 5 6694
= 6695 8
+ 779 6518
+ 779 1
+ 1374 6698
= 6697 6699
+ 873 8
+ 873 1
+ 5 6702
= 6701 6703
all 6704
spec 34 850 849
spec 6705 64 6706
spec 6700 122 6707
refl 6693
law 6709
subst 6696 6692 6580 6708 6710
+ 779 8
+ 5 6698
= 6712 6713
spec 6705 1 6706
spec 6714 6685 6715
subst 6691 6693 6581 6711 6716
+ 122 6588
+ 850 6718
+ 137 6590
+ 779 6720
= 6721 6698
= 6720 1
+ 122 64
+ 1 6724
+ 137 1374
+ 5 6726
= 6727 8
spec 4291 64 4292
refl 6725
law 6730
subst 6728 6724 6685 6729 6731
+ 137 8
+ 5 138
= 6733 6734
+ 470 8
+ 5 1006
= 6736 6737
all 6738
spec 34 122 849
spec 6739 1 6740
spec 6735 64 6741
subst 6723 6725 6686 6732 6742
refl 6719
law 6744
subst 6722 6718 6686 6743 6745
+ 6682 1
+ 779 138
= 6747 6748
+ 919 1
= 6750 6701
all 6751
spec 23 850 849
spec 6752 122 6753
spec 6749 6588 6754
subst 6684 6719 6687 6746 6755
subst 6684 6687 6581 6717 6756
+ 6579 6506
+ 6682 6525
= 6759 6747
= 6525 1
= 6525 59
subst 6762 6 5624 5642 6530
subst 6761 6597 6588 6657 6763
refl 6758
law 6765
subst 6760 6506 6588 6764 6766
= 6553 6539
= 6552 1
= 6552 506
subst 6770 6 5624 5642 6570
subst 6769 6598 6579 6637 6771
refl 6536
law 6773
subst 6768 6472 6579 6772 6774
subst 6554 6758 6681 6767 6775
subst 6554 6681 6581 6757 6776
subst 6554 6581 6555 6680 6777
subst 6554 6555 6537 6578 6778
mp 6538 6551 6779
mp 6507 6535 6780
mp 6482 849 6781
intro 6782
gen 6783
mp 126 849 6784
intro 6785
dne 6786
intro 6787
intro 6788
gen 6789
gen 6790
gen 6791
mp 237 6505 6792
intro 6793
+ 5 203
= 6795 0
= 203 0
imp 6796 6797
imp 227 6798
all 6799
= 5678 0
imp 6801 3760
ind 227
mp 6802 6803 3775
= 9 0
nz 8
law 6806
s 18
= 6808 1
+ 17 6
= 1 6810
addS 5 1
law 6812
refl 6795
law 6814
subst 6811 6795 9 6813 6815
subst 6809 6795 0 849 6816
mp 6805 6807 6817
intro 6818
dne 6819
intro 6820
intro 6821
gen 6822
mp 6800 6804 6823
gen 6824
mp 229 6794 6825
intro 6826
= 179 17
imp 6828 89
all 6829
imp 6830 89
spec 191 5 849
spec 5661 1 5662
spec 2154 5 6833
imp 646 2152
imp 131 6835
spec 220 5 849
spec 6836 1 6837
mp 118 6838 849
mp 197 6839 849
mp 196 6834 6840
mp 214 6841 849
mp 6831 6832 6842
intro 6843
dne 6844
intro 6845
intro 6846
gen 6847
gen 6848
mp 225 6827 6849
intro 6850
mp 202 6111 849
spec 244 1 849
+ 241 5
= 6854 1
= 1 143
refl 145
law 6857
subst 6856 145 17 849 6858
subst 355 17 145 6859 1202
= 6854 138
+ 51 4707
+ 122 203
+ 137 6
= 1 6864
= 6864 1
+ 122 259
+ 137 5624
= 6868 1
+ 51 123
+ 51 5054
= 6871 259
refl 6870
law 6873
subst 6872 123 4707 6676 6874
+ 137 259
+ 51 138
= 6876 6877
spec 6739 51 6740
spec 6878 1 6879
subst 6869 6870 6862 6875 6880
= 6864 138
refl 6863
law 6883
subst 6882 203 259 5690 6884
subst 6866 6867 6862 6881 6885
subst 6865 6863 6862 6886 6884
+ 51 122
+ 6888 1
+ 51 137
+ 6890 5
= 6891 1
+ 6890 1
= 6893 6877
+ 5624 1
+ 51 8
= 6895 6896
all 6897
spec 23 51 849
spec 6898 122 6899
spec 6894 1 6900
subst 6892 6870 6862 6875 6901
= 6854 13
= 241 1
spec 4291 51 4292
= 1 5603
= 5603 1
s 2561
s 6509
= 6909 203
refl 6908
law 6911
subst 6910 2561 122 2563 6912
addS 122 0
law 6914
subst 6907 6908 317 6913 6915
refl 5590
law 6917
subst 6906 5590 317 6916 6918
subst 6904 5590 6888 6905 6919
refl 624
law 6921
subst 6903 317 6888 6920 6922
subst 6855 6889 6862 6902 6923
subst 6855 6862 6863 6887 6924
subst 6861 203 5 5793 6925
subst 6855 145 17 6860 6926
mp 2145 6853 6927
intro 6928
mp 246 849 6929
intro 6930
gen 6931
mp 206 6852 6932
intro 6933
dne 6934
mp 2148 849 6935
intro 6936
= 122 123
= 1 2561
add0 17
law 6940
refl 5630
law 6942
subst 6939 5630 17 6941 6943
subst 6938 0 1 3781 6944
subst 2822 25 5 849 6945
mp 37 849 6946
intro 6947
dne 6948
mp 2148 849 6949
intro 6950
mp 202 6937 6951
intro 6952
dne 6953
mp 2148 849 6954
intro 6955
gen 6956
mp 117 849 6957
intro 6958
dne 6959
intro 6960
intro 6961
gen 6962
gen 6963
mp 221 6851 6964
intro 6965
imp 196 89
= 8 178
imp 6968 89
all 6969
imp 6970 89
imp 6967 6971
all 6972
imp 216 6973
all 6974
imp 112 89
imp 6976 293
all 6977
ind 216
mp 112 849 3713
intro 6980
dne 6981
intro 6982
gen 6983
mp 6978 6979 6984
= 8 241
imp 6986 89
all 6987
imp 6988 89
spec 185 1 849
spec 184 17 6990
spec 6467 1 849
imp 1005 3076
spec 185 17 849
spec 6993 1 6994
mp 131 6995 849
subst 3048 203 5 5793 6996
mp 2148 849 6997
intro 6998
mp 3674 6992 6999
mp 3678 6991 7000
subst 6989 203 5 5793 7001
mp 2047 849 7002
intro 7003
gen 7004
mp 206 6852 7005
intro 7006
dne 7007
mp 6971 849 7008
intro 7009
= 8 317
imp 7011 89
all 7012
imp 7013 89
spec 112 6 849
subst 7014 0 1 3781 7015
mp 6971 849 7016
intro 7017
mp 202 7010 7018
intro 7019
dne 7020
intro 7021
gen 7022
intro 7023
gen 7024
mp 6975 6985 7025
mp 217 6966 7026
intro 7027
imp 6797 89
= 6 203
imp 7030 89
all 7031
imp 7032 89
imp 7029 7033
imp 208 7034
all 7035
imp 3760 89
= 0 203
imp 7038 89
all 7039
imp 7040 89
imp 7037 7041
ind 208
mp 3760 849 977
intro 7044
dne 7045
intro 7046
mp 7042 7043 7047
= 203 203
spec 7031 1 849
refl 203
law 7051
mp 7049 7050 7052
intro 7053
intro 7054
intro 7055
gen 7056
mp 7036 7048 7057
mp 209 7028 7058
intro 7059
mp 196 6834 849
spec 120 1 849
spec 119 5 7062
subst 380 5 1 849 1720
mp 2094 7063 7064
mp 214 7061 7065
mp 6831 6832 7066
intro 7067
intro 7068
gen 7069
gen 7070
mp 200 7060 7071
intro 7072
nz 1
law 7074
= 6795 4207
+ 1 6
= 7077 5678
= 6 0
imp 7078 7079
+ 1 178
= 7081 13
= 178 5
imp 7082 7083
all 7084
spec 46 203 849
spec 7085 0 7086
spec 7080 5 7087
= 6810 1
+ 178 5
= 7090 1
= 1 5630
refl 4207
law 7093
subst 7092 4207 5 4209 7094
subst 7091 5 4207 7095 849
+ 51 13
= 1 7090
+ 6585 5
= 7099 1
+ 51 18
= 7101 259
refl 6896
law 7103
subst 7102 8 13 5140 7104
+ 6585 1
+ 51 25
= 7106 7107
spec 6898 5 6899
spec 7108 1 7109
subst 7100 6896 7097 7105 7110
= 7090 13
refl 7
law 7113
subst 7112 6 5624 5642 7114
subst 7091 6895 7097 7111 7115
subst 7098 7 7097 7116 7114
+ 5 259
+ 17 5624
= 7119 1
+ 17 259
= 7121 7107
+ 122 8
+ 5 123
= 7123 7124
all 7125
spec 34 5 849
spec 7126 51 7127
spec 7122 1 7128
subst 7120 6896 7097 7105 7129
= 6810 25
subst 7131 203 259 5690 6815
subst 7089 7118 7097 7130 7132
subst 7089 7097 7 7117 7133
subst 7089 7 4207 7096 7134
mp 7076 7088 7135
mp 6797 7075 7136
mp 89 849 7137
intro 7138
gen 7139
mp 189 849 7140
intro 7141
dne 7142
intro 7143
gen 7144
mp 192 7073 7145
intro 7146
spec 3111 1 849
= 6378 203
= 1 145
refl 25
law 7151
subst 7150 25 5 849 7152
subst 380 5 25 7153 1720
= 6378 1
+ 51 42
s 25
= 1 6379
= 6379 1
+ 42 51
+ 4672 51
= 7161 1
+ 1 6585
= 7118 6896
spec 34 1 849
spec 33 51 7165
spec 7164 17 7166
+ 1 5562
+ 5 5590
= 7169 8
spec 4708 51 4709
refl 7168
law 7172
subst 7170 5562 6585 7171 7173
+ 4672 1
= 7175 7124
spec 22 17 6594
spec 7176 51 7177
subst 7162 7168 7163 7174 7178
subst 7162 7163 7156 7167 7179
s 42
= 1 7161
+ 42 0
s 7183
+ 4672 0
s 7185
= 7186 203
add0 42
law 7188
refl 7184
law 7190
subst 7187 7183 42 7189 7191
addS 42 0
law 7193
subst 7162 7184 7181 7192 7194
refl 7160
law 7196
subst 7182 7160 7181 7195 7197
= 6379 203
refl 7157
law 7200
subst 7199 25 42 4710 7201
subst 7159 7181 7160 7198 7202
subst 7159 7160 7156 7180 7203
subst 7158 7157 7156 7204 7201
+ 6888 5
= 7206 1
+ 51 145
= 7208 259
refl 7107
law 7210
subst 7209 25 42 4710 7211
= 6889 6870
spec 6898 17 6899
spec 7213 1 7214
subst 7207 7107 7156 7212 7215
= 6378 13
= 317 1
= 1 5590
= 5590 1
= 6908 203
refl 5631
law 7222
subst 7221 5630 17 6941 7223
addS 17 0
law 7225
subst 7220 5631 178 7224 7226
refl 5562
law 7228
subst 7219 5562 178 7227 7229
subst 7218 5562 6585 7171 7230
refl 179
law 7232
subst 7217 178 6585 7231 7233
subst 7155 7106 7156 7216 7234
subst 7155 7156 7157 7205 7235
subst 7149 25 5 7154 7236
mp 180 7148 7237
intro 7238
mp 3113 849 7239
intro 7240
gen 7241
mp 117 849 7242
intro 7243
dne 7244
intro 7245
gen 7246
gen 7247
mp 186 7147 7248
intro 7249
spec 140 1 849
+ 123 5
= 7252 18
= 5175 123
= 5054 122
imp 7254 7255
+ 470 17
+ 7257 1
= 7258 8
= 7257 5
imp 7259 7260
all 7261
spec 40 123 849
spec 7262 17 7263
spec 7256 5 7264
+ 5054 17
= 7266 1
+ 1 4672
+ 143 5
= 1 7269
= 7269 1
+ 4973 5
= 7272 1
+ 5 4707
spec 7126 1 7127
spec 32 122 7275
+ 17 5054
= 7277 25
refl 7124
law 7279
subst 7278 123 4707 6676 7280
+ 4973 1
+ 17 138
= 7282 7283
= 169 7123
all 7285
spec 23 5 849
spec 7286 122 7287
spec 7284 1 7288
subst 7273 7124 7274 7281 7289
subst 7273 7274 7268 7276 7290
= 7269 13
refl 169
law 7293
subst 7292 145 4672 4998 7294
subst 7271 7175 7268 7291 7295
subst 7270 169 7268 7296 7294
+ 4707 5
+ 6584 17
= 7299 1
+ 1 145
+ 5 143
= 7302 8
refl 7301
law 7304
subst 7303 145 4672 4998 7305
+ 6584 1
= 7307 6734
spec 22 122 6594
spec 7308 5 7309
subst 7300 7301 7268 7306 7310
= 7266 42
refl 7252
law 7313
subst 7312 123 4707 6676 7314
subst 7267 7298 7268 7311 7315
subst 7267 7268 169 7297 7316
subst 7267 169 18 849 7317
mp 7253 7265 7318
mp 124 7251 7319
intro 7320
mp 142 849 7321
intro 7322
gen 7323
mp 172 849 7324
intro 7325
dne 7326
intro 7327
gen 7328
gen 7329
gen 7330
mp 177 7250 7331
intro 7332
+ 1757 1
= 7334 156
imp 7335 89
all 7336
imp 7337 89
* 760 137
+ 7339 1
= 7340 1757
imp 7341 89
all 7342
imp 7343 89
+ 850 506
+ 1757 7345
= 7346 156
spec 7342 7345 849
+ 779 64
+ 7339 7349
= 7350 1174
+ 760 17
= 1 7352
refl 5186
law 7354
subst 7353 5186 137 849 7355
subst 2634 137 5186 7356 3242
* 7352 5
+ 779 7358
+ 7339 7359
* 7352 1
= 7360 7361
= 1 5054
refl 123
law 7364
subst 7363 123 17 849 7365
subst 355 17 123 7366 1202
= 7360 1
+ 850 873
+ 1773 7369
+ 64 7370
* 5186 123
* 7352 5054
= 1 7373
= 7373 1
+ 5 470
* 7376 4707
+ 17 760
* 7378 6584
= 7379 1
+ 64 850
+ 1773 873
+ 7381 7382
+ 1374 779
+ 4423 926
+ 7384 7385
= 7386 1
+ 850 7382
+ 64 7388
+ 779 7385
+ 1374 7390
= 7391 6518
+ 4423 1
+ 779 7393
+ 4423 6698
= 7394 7395
spec 6705 1773 6706
spec 7396 873 7397
refl 7389
law 7399
subst 7392 7388 7370 7398 7400
+ 7384 1
= 7402 6699
+ 784 5
+ 7404 1
+ 784 8
= 7405 7406
all 7407
spec 23 64 849
spec 7408 850 7409
spec 7403 7382 7410
subst 7387 7389 7371 7401 7411
* 5 4707
* 470 4707
+ 7413 7414
* 17 6584
* 760 6584
+ 7416 7417
= 7418 1
+ 7381 7414
+ 7384 7417
= 7421 7402
= 7417 1
+ 473 1757
+ 1609 7339
= 7425 1
+ 1773 1757
+ 4423 7339
= 7428 7393
= 1115 4309
spec 66 470 849
spec 7430 122 7431
refl 7427
law 7433
subst 7429 1757 873 7432 7434
+ 1 7339
= 7425 7436
spec 7430 1 7431
refl 7424
law 7439
subst 7437 473 1773 7438 7440
subst 7426 7427 7382 7435 7441
* 760 8
+ 1609 1115
= 7443 7444
spec 5457 1 5458
spec 7445 122 7446
subst 7423 7424 7382 7442 7447
refl 7420
law 7449
subst 7422 7414 7382 7448 7450
+ 1 7417
= 7418 7452
= 7416 1
+ 59 850
+ 69 779
+ 1 779
= 7456 7457
= 70 851
spec 66 5 849
spec 7459 1 7460
refl 7455
law 7462
subst 7458 59 64 7461 7463
* 122 8
+ 158 361
= 7465 7466
all 7467
spec 74 5 849
spec 7468 1 7469
spec 72 122 7470
subst 7454 7455 7381 7464 7471
refl 7415
law 7473
subst 7453 7413 7381 7472 7474
subst 7419 7420 7383 7451 7475
* 7378 1
+ 70 1115
= 7477 7478
* 145 1
+ 361 59
= 7480 7481
all 7482
spec 80 5 849
spec 7483 470 7484
spec 7479 4707 7485
subst 7380 7415 7383 7476 7486
subst 7380 7383 7371 7412 7487
* 7376 123
* 7378 5054
= 7490 7477
refl 7489
law 7492
subst 7491 123 4707 6676 7493
* 1 5054
= 7373 7495
spec 4779 5 4780
refl 7372
law 7498
subst 7496 5186 7376 7497 7499
subst 7375 7489 7377 7494 7500
subst 7375 7377 7371 7488 7501
subst 7374 7372 7371 7502 7499
+ 1773 850
+ 64 7504
+ 873 7505
+ 4423 779
+ 1374 7507
+ 926 7508
= 7509 1
+ 873 7504
+ 64 7511
+ 926 7507
+ 1374 7513
= 7514 6518
= 7513 1
+ 873 850
+ 1773 7517
+ 926 779
+ 4423 7519
= 7520 7393
+ 926 1
+ 1 926
= 7522 7523
spec 15 873 849
spec 7524 850 7525
refl 7518
law 7527
subst 7521 7517 7369 7526 7528
+ 926 7393
+ 4423 7522
= 7530 7531
+ 1559 8
+ 1559 1
+ 5 7534
= 7533 7535
all 7536
spec 34 873 849
spec 7537 1773 7538
spec 7532 850 7539
subst 7516 7518 7370 7529 7540
refl 7512
law 7542
subst 7515 7511 7370 7541 7543
+ 926 6518
+ 1374 7522
= 7545 7546
spec 7537 64 7538
spec 7547 7504 7548
subst 7510 7512 7371 7544 7549
* 5186 1
+ 850 7551
+ 873 7552
+ 926 7359
= 7554 7522
= 7359 1
+ 64 1773
+ 850 7557
+ 1374 4423
+ 779 7559
= 7560 1
+ 850 1773
+ 64 7562
+ 779 4423
+ 1374 7564
= 7565 6518
= 6698 7457
spec 15 850 849
spec 7567 1773 7568
refl 7563
law 7570
subst 7566 7562 7504 7569 7571
spec 6700 1773 6707
subst 7561 7563 7505 7572 7573
= 7359 6698
= 7358 1
* 7376 1
* 7378 5
= 7578 1
+ 59 473
+ 69 1609
= 7581 1
+ 64 473
+ 1374 1609
= 7584 6518
refl 7583
law 7586
subst 7585 473 1773 7438 7587
= 7581 5426
refl 7580
law 7590
subst 7589 59 64 7461 7591
subst 7582 7583 7557 7588 7592
spec 7479 1 7485
subst 7579 7580 7557 7593 7594
= 7358 64
refl 7551
law 7597
subst 7596 5186 7376 7497 7598
subst 7576 7577 7557 7595 7599
refl 7552
law 7601
subst 7575 7551 7557 7600 7602
subst 7556 7558 7505 7574 7603
refl 7553
law 7605
subst 7555 7552 7505 7604 7606
+ 1 7359
= 7360 7608
+ 1757 7552
refl 7610
law 7611
subst 7609 1757 873 7432 7612
subst 7368 7553 7506 7607 7613
subst 7368 7506 7371 7550 7614
subst 7368 7371 7372 7503 7615
subst 7362 123 17 7367 7616
subst 7351 5186 137 7357 7617
mp 7347 7348 7618
intro 7619
mp 7344 849 7620
intro 7621
gen 7622
mp 126 849 7623
intro 7624
dne 7625
mp 7338 849 7626
intro 7627
gen 7628
mp 141 849 7629
intro 7630
dne 7631
intro 7632
intro 7633
gen 7634
gen 7635
gen 7636
gen 7637
mp 168 7333 7638
intro 7639
+ 6345 1
= 7641 143
imp 7642 89
all 7643
imp 7644 89
+ 6364 1
= 7646 6345
imp 7647 89
all 7648
imp 7649 89
+ 6345 8
= 7651 143
spec 7648 8 849
+ 6364 18
= 7654 4707
+ 7352 1
= 7654 7656
= 7654 1
+ 122 470
+ 5 7659
+ 1 7660
+ 5186 123
+ 7352 5054
= 1 7663
= 7663 1
+ 7376 4707
+ 7378 6584
= 7667 1
+ 1 7659
+ 5 7669
spec 32 7659 7275
+ 470 4707
+ 5 7672
+ 760 6584
+ 17 7674
= 7675 25
= 7674 1
+ 1 6345
+ 5 6364
= 7679 8
spec 4779 122 4780
refl 7678
law 7682
subst 7680 6345 7659 7681 7683
+ 1031 8
+ 5 1032
= 7685 7686
all 7687
spec 34 470 849
spec 7688 1 7689
spec 4663 122 7690
subst 7677 7678 7669 7684 7691
refl 7673
law 7693
subst 7676 7672 7669 7692 7694
+ 7378 1
+ 17 1017
= 7696 7697
spec 7286 470 7287
spec 7698 4707 7699
subst 7668 7673 7670 7695 7700
subst 7668 7670 7661 7671 7701
+ 7376 123
+ 7378 5054
= 7704 7696
refl 7703
law 7706
subst 7705 123 4707 6676 7707
+ 1 5054
= 7663 7709
refl 7662
law 7711
subst 7710 5186 7376 7497 7712
subst 7665 7703 7666 7708 7713
subst 7665 7666 7661 7702 7714
subst 7664 7662 7661 7715 7712
+ 7659 13
+ 137 760
+ 7718 5118
= 7719 1
+ 1 7376
+ 122 7721
+ 5 7378
+ 137 7723
= 7724 1
+ 122 7376
+ 1 7726
+ 137 7378
+ 5 7728
= 7729 8
+ 137 25
= 7731 7283
spec 6739 5 6740
spec 7732 470 7733
refl 7727
law 7735
subst 7730 7726 7660 7734 7736
spec 6735 7376 6741
subst 7725 7727 7661 7737 7738
+ 470 13
+ 122 7740
+ 760 5118
+ 137 7742
= 7743 138
= 7742 1
+ 1 5186
+ 5 7352
= 7747 8
refl 7746
law 7749
subst 7748 5186 7376 7497 7750
spec 4663 5 7690
subst 7745 7746 7721 7751 7752
refl 7741
law 7754
subst 7744 7740 7721 7753 7755
+ 7718 1
+ 137 1017
= 7757 7758
= 5187 6736
all 7760
spec 23 122 849
spec 7761 470 7762
spec 7759 13 7763
subst 7720 7741 7722 7756 7764
subst 7720 7722 7661 7739 7765
+ 7659 8
+ 7718 18
= 7768 7757
refl 7767
law 7770
subst 7769 8 13 5140 7771
+ 1 18
= 7654 7773
refl 7651
law 7775
subst 7774 6345 7659 7681 7776
subst 7658 7767 7717 7772 7777
subst 7658 7717 7661 7766 7778
subst 7658 7661 7662 7716 7779
subst 7657 123 17 7367 7780
subst 7655 5186 137 7357 7781
mp 7652 7653 7782
intro 7783
mp 7650 849 7784
intro 7785
gen 7786
mp 126 849 7787
intro 7788
dne 7789
mp 7645 849 7790
intro 7791
gen 7792
mp 141 849 7793
intro 7794
dne 7795
intro 7796
intro 7797
gen 7798
gen 7799
gen 7800
gen 7801
mp 155 7640 7802
intro 7803
= 6733 17
spec 3094 8 849
+ 470 18
= 7807 1
= 7807 13
= 1 7257
refl 5054
law 7811
subst 7810 5054 122 849 7812
subst 1176 122 5054 7813 1178
+ 1 6584
+ 7257 5
= 1 7816
= 7816 1
+ 17 470
+ 7819 5
= 7820 1
+ 5 3228
spec 32 137 7275
+ 17 5186
= 7824 25
spec 4415 1 4416
refl 6734
law 7827
subst 7825 138 3228 7826 7828
+ 7819 1
+ 17 1006
= 7830 7831
spec 7286 137 7287
spec 7832 1 7833
subst 7821 6734 7822 7829 7834
subst 7821 7822 7815 7823 7835
= 7816 13
spec 4415 5 4416
refl 5175
law 7839
subst 7837 5054 6584 7838 7840
subst 7818 7307 7815 7836 7841
subst 7817 5175 7815 7842 7840
+ 137 13
+ 470 5118
= 7845 1
+ 5 7257
= 7847 8
refl 7709
law 7849
subst 7848 5054 6584 7838 7850
spec 4664 1 4665
spec 6738 5 7852
subst 7846 7709 7815 7851 7853
= 7807 1006
refl 6733
law 7856
subst 7855 8 13 5140 7857
subst 7808 7844 7815 7854 7858
subst 7808 7815 5175 7843 7859
subst 7809 5054 122 7814 7860
subst 7808 123 17 7367 7861
mp 7805 7806 7862
intro 7863
mp 3096 849 7864
intro 7865
gen 7866
mp 126 849 7867
intro 7868
dne 7869
mp 5576 849 7870
intro 7871
gen 7872
mp 126 849 7873
intro 7874
dne 7875
intro 7876
intro 7877
gen 7878
gen 7879
gen 7880
mp 136 7804 7881
intro 7882
= 4207 1
spec 116 0 849
= 5630 1
subst 7886 5 1 849 4209
mp 7884 7885 7887
intro 7888
intro 7889
gen 7890
gen 7891
mp 121 7883 7892
intro 7893
spec 110 1 849
mp 3 7895 1209
intro 7896
gen 7897
mp 113 7894 7898
intro 7899
= 5678 1
spec 105 0 849
mp 7901 7902 5682
intro 7903
gen 7904
mp 108 7900 7905
intro 7906
* 1 0
= 7908 0
spec 100 0 849
mul0 1
law 7911
mp 7909 7910 7912
intro 7913
gen 7914
mp 103 7907 7915
intro 7916
spec 95 1 849
spec 56 1 849
mp 56 7918 7919
intro 7920
gen 7921
mp 98 7917 7922
intro 7923
spec 90 51 849
mp 53 7925 1213
intro 7926
gen 7927
mp 93 7924 7928
intro 7929
* 69 203
* 17 231
= 7931 7932
imp 84 7933
all 7934
* 59 0
* 5 7908
= 7936 7937
ind 84
* 69 0
= 7940 1
= 1166 70
= 1 1164
refl 7908
law 7944
subst 7943 7908 0 7912 7945
refl 1164
law 7947
subst 7942 0 7908 7946 7948
= 1 1166
subst 7950 1164 0 1220 7948
subst 968 1164 7937 7949 7951
mul0 59
law 7953
subst 7941 0 7937 7952 7954
mp 7938 7939 7955
* 573 6
= 7957 1
+ 82 69
* 573 5
+ 7960 573
= 7961 1
+ 83 69
* 122 69
+ 7964 573
= 7965 1
+ 59 5
* 17 7967
+ 69 17
* 122 7969
= 7970 361
= 1 6558
mulS 5 1
law 7973
refl 231
law 7975
subst 7972 231 7967 7974 7976
refl 7968
law 7978
subst 7971 7967 231 7977 7979
= 1 7970
* 122 340
+ 7964 361
= 7982 7983
* 137 8
+ 504 506
= 7985 7986
all 7987
spec 74 17 849
spec 7988 59 7989
spec 7984 5 7990
subst 7981 7968 7963 7991 7979
subst 7966 7968 7932 7980 7992
+ 1 573
= 7961 7994
refl 7959
law 7996
subst 7995 82 83 849 7997
subst 7962 7963 7932 7993 7998
mulS 69 1
law 8000
subst 7958 7959 7932 7999 8001
intro 8002
gen 8003
mp 7935 7956 8004
gen 8005
gen 8006
mp 87 7930 8007
intro 8008
* 5150 5
= 8010 1
* 1 18
* 5 5150
= 8013 1
+ 851 64
+ 850 1374
= 8016 1
+ 70 64
+ 158 1374
= 8019 2511
spec 66 1 849
spec 65 5 8021
refl 8018
law 8023
subst 8020 64 59 8022 8024
= 8016 6646
spec 65 17 8021
refl 8015
law 8028
subst 8026 851 70 8027 8029
subst 8017 8018 77 8025 8030
* 5 123
+ 850 59
= 8032 8033
spec 73 17 6654
spec 8034 5 8035
subst 8014 8015 77 8031 8036
* 5150 1
* 1 5150
= 8038 8039
spec 66 18 849
spec 8040 1 8041
subst 8011 8012 77 8037 8042
gen 8043
gen 8044
gen 8045
mp 81 8009 8046
intro 8047
* 17 6795
+ 69 230
= 8049 8050
imp 72 8051
all 8052
* 5 5678
+ 59 1164
= 8054 8055
ind 72
* 17 4207
= 8058 1
= 69 1
+ 59 0
+ 69 0
= 8062 340
refl 8061
law 8064
subst 8063 0 1164 7951 8065
= 1 8062
add0 59
law 8068
subst 8067 8061 59 8069 8065
subst 8060 8061 8055 8066 8070
= 8058 70
refl 8054
law 8073
subst 8072 5678 1 5682 8074
subst 8059 59 8055 8071 8075
mp 8056 8057 8076
* 122 6810
= 8078 1
* 17 9
* 122 6808
= 8081 1
+ 68 17
* 122 18
+ 8084 122
= 8085 1
+ 71 17
+ 573 158
+ 8088 122
= 8089 1
+ 70 17
+ 69 8091
+ 158 122
+ 573 8093
= 8094 574
mulS 17 1
law 8096
subst 6473 230 8091 8097 6475
refl 8092
law 8099
subst 8095 8091 230 8098 8100
+ 8088 1
+ 573 2511
= 8102 8103
+ 2829 1
+ 629 8
= 8105 8106
all 8107
spec 23 69 849
spec 8108 70 8109
spec 8104 17 8110
subst 8090 8092 8050 8101 8111
= 8085 4707
refl 8083
law 8114
subst 8113 68 71 849 8115
subst 8086 8087 8050 8112 8116
mulS 17 8
law 8118
subst 8082 8083 8050 8117 8119
= 8078 361
refl 8049
law 8122
subst 8121 6795 9 6813 8123
subst 8079 8080 8050 8120 8124
intro 8125
gen 8126
mp 8053 8077 8127
gen 8128
gen 8129
mp 75 8048 8130
intro 8131
* 203 5
= 231 8133
imp 65 8134
all 8135
= 7908 48
ind 65
= 1164 1
= 1 2773
spec 49 1 849
refl 48
law 8142
subst 8140 48 0 8141 8143
subst 8139 0 48 8144 7912
mp 8137 8138 8145
= 6558 1
= 7969 1
+ 64 5
* 6 17
= 1 8150
spec 62 1 849
spec 61 5 8152
refl 8133
law 8154
subst 8151 8133 8149 8153 8155
= 7969 42
refl 7967
law 8158
subst 8157 59 64 849 8159
subst 8148 8149 8133 8156 8160
subst 8147 7967 8133 8161 7974
intro 8162
gen 8163
mp 8136 8146 8164
gen 8165
mp 67 8132 8166
intro 8167
* 6 203
+ 231 203
= 8169 8170
imp 61 8171
all 8172
+ 7908 0
= 5927 8174
ind 61
= 5931 1
+ 1164 0
= 1 8178
add0 7908
law 8180
refl 8174
law 8182
subst 8179 8174 7908 8181 8183
subst 968 7908 8174 8184 7946
subst 8177 0 8174 8185 5935
mp 8175 8176 8186
* 178 6
= 8188 1
+ 3126 178
= 8190 1
+ 60 6
+ 69 5
+ 8193 178
= 8194 1
+ 60 5
s 8196
+ 8193 17
s 8198
= 8199 1
+ 7967 1
s 8201
+ 7969 5
s 8203
= 8204 1
+ 7967 203
+ 7969 6
= 8207 7077
refl 8206
law 8209
subst 8208 7967 231 7977 8210
= 1 8207
addS 7967 1
law 8213
subst 8212 8206 8202 8214 8210
subst 8205 8206 8170 8211 8215
= 8199 203
+ 8193 1
+ 340 5
= 8218 8219
+ 2762 1
+ 574 5
= 8221 8222
all 8223
spec 29 59 849
spec 8224 1 8225
spec 8220 5 8226
refl 8197
law 8228
subst 8217 8196 8201 8227 8229
subst 8200 8202 8170 8216 8230
addS 60 5
law 8232
subst 8195 8197 8170 8231 8233
= 8190 7081
subst 8235 58 60 849 6062
subst 8191 8192 8170 8234 8236
mulS 6 1
law 8238
subst 8189 6060 8170 8237 8239
intro 8240
gen 8241
mp 8173 8187 8242
gen 8243
mp 63 8168 8244
intro 8245
* 51 203
= 8247 203
imp 56 8248
all 8249
* 51 0
= 8251 0
ind 56
mul0 51
law 8254
mp 8252 8253 8255
* 51 6
= 8257 1
+ 55 51
* 51 5
+ 8260 51
= 8261 1
+ 55 0
s 8263
+ 8260 0
s 8265
= 8266 1
s 55
s 8260
= 8269 203
refl 8268
law 8271
subst 8270 55 1 849 8272
= 8266 203
add0 55
law 8275
refl 8264
law 8277
subst 8274 8263 55 8276 8278
subst 8267 8268 203 8273 8279
addS 55 0
law 8281
subst 8262 8264 203 8280 8282
mulS 51 1
law 8284
subst 8258 8259 203 8283 8285
intro 8286
gen 8287
mp 8250 8256 8288
mp 57 8246 8289
intro 8290
= 1167 1
+ 7908 1
+ 1164 5
= 8294 1
= 8294 13
refl 8293
law 8297
subst 8296 7908 0 7912 8298
subst 8295 2 1 1209 8299
mulS 1 0
law 8301
subst 8292 8293 1 8300 8302
gen 8303
mp 54 8291 8304
intro 8305
* 0 203
= 8307 0
imp 49 8308
all 8309
* 0 0
= 8311 0
ind 49
mul0 0
law 8314
mp 8312 8313 8315
* 0 6
= 8317 1
+ 48 0
+ 2773 0
= 8320 1
add0 48
law 8322
subst 8321 48 0 849 8323
mulS 0 1
law 8325
subst 8318 8319 0 8324 8326
intro 8327
gen 8328
mp 8310 8316 8329
mp 50 8306 8330
intro 8331
= 123 25
imp 8333 6482
= 138 8
imp 8335 2848
all 8336
spec 40 17 849
spec 8337 5 8338
spec 8334 1 8339
= 145 1
= 4672 1
spec 14 5 5672
subst 8342 13 8 8343 849
subst 8341 42 8 8344 4710
mp 36 8340 8345
intro 8346
gen 8347
gen 8348
gen 8349
mp 47 8332 8350
intro 8351
+ 17 203
= 8353 6795
imp 8354 37
imp 38 8355
all 8356
= 4207 5678
imp 8358 114
ind 38
subst 7886 5678 1 5682 849
subst 645 4207 1 8361 7095
intro 8362
mp 8359 8360 8363
= 7157 9
inj 25 8
law 8366
+ 122 6
= 8368 1
subst 8369 6795 9 6813 849
= 1 8368
addS 17 1
law 8372
refl 8353
law 8374
subst 8371 8353 7157 8373 8375
subst 7159 8353 9 8370 8376
mp 8365 8367 8377
mp 36 849 8378
intro 8379
intro 8380
gen 8381
mp 8357 8364 8382
gen 8383
gen 8384
mp 41 8352 8385
intro 8386
+ 122 18
= 8388 1
+ 5150 5
= 8390 1
+ 5118 1
+ 5237 1
+ 17 123
= 8393 8394
spec 7286 17 7287
spec 8395 1 8396
= 8390 13
spec 4708 5 4709
refl 19
law 8400
subst 8398 18 5118 8399 8401
subst 8391 8392 31 8397 8402
= 1 8390
+ 5150 1
+ 122 25
= 8405 8406
= 5175 6733
all 8408
spec 23 17 849
spec 8409 5 8410
spec 8407 1 8411
subst 8404 19 20 8412 8401
subst 8389 19 31 8403 8413
gen 8414
gen 8415
gen 8416
mp 35 8387 8417
intro 8418
+ 17 13
+ 145 17
= 1 8421
spec 8409 1 8410
spec 7285 5 8423
refl 26
law 8425
subst 8422 26 8420 8424 8426
= 8388 123
refl 20
law 8429
subst 8428 8 13 5140 8430
subst 8389 8420 26 8427 8431
subst 8391 20 26 8432 8412
gen 8433
gen 8434
gen 8435
mp 30 8419 8436
intro 8437
+ 18 203
+ 17 6795
= 8439 8440
imp 21 8441
all 8442
+ 8 0
+ 5 5678
= 8444 8445
ind 21
+ 18 0
= 8448 1
= 18 25
= 1 4207
refl 5678
law 8452
subst 8451 5678 1 5682 8453
refl 8
law 8455
subst 8450 1 5678 8454 8456
add0 8
law 8458
subst 8449 8 8445 8457 8459
mp 8446 8447 8460
+ 5150 6
= 8462 1
s 19
s 8390
= 8465 1
s 20
s 8388
= 8468 1
+ 17 9
+ 122 6808
= 8471 123
refl 8470
law 8473
subst 8472 9 6795 6816 8474
= 1 8471
addS 17 8
law 8477
subst 8476 8470 8467 8478 8474
subst 8469 8470 8440 8475 8479
= 8465 203
refl 8464
law 8482
subst 8481 19 20 849 8483
subst 8466 8467 8440 8480 8484
addS 18 1
law 8486
subst 8463 8464 8440 8485 8487
intro 8488
gen 8489
mp 8443 8461 8490
gen 8491
gen 8492
mp 24 8438 8493
intro 8494
+ 203 5
= 6795 8496
imp 14 8497
all 8498
= 5678 2
ind 14
= 1 5176
refl 2
law 8503
subst 8502 2 1 1209 8504
subst 7884 1 2 8505 5682
mp 8500 8501 8506
s 13
+ 6 17
= 1 8509
spec 11 1 849
spec 10 5 8511
refl 8496
law 8513
subst 8510 8496 8508 8512 8514
= 6808 203
refl 9
law 8517
subst 8516 8 13 849 8518
subst 6809 8508 8496 8515 8519
subst 7089 9 8496 8520 6813
intro 8521
gen 8522
mp 8499 8507 8523
gen 8524
mp 16 8495 8525
intro 8526
+ 6 203
s 6795
= 8528 8529
imp 10 8530
all 8531
+ 203 0
= 8533 5679
ind 10
+ 6 0
= 8536 1
subst 7030 1 5678 8454 7052
add0 203
law 8539
subst 8537 203 5679 8538 8540
mp 8534 8535 8541
+ 178 6
= 8543 1
s 7
s 7090
= 8546 1
s 9
s 6808
= 8549 203
refl 8548
law 8551
subst 8550 9 6795 6816 8552
= 8546 203
refl 8545
law 8555
subst 8554 7 9 849 8556
subst 8547 8548 8529 8553 8557
addS 6 1
law 8559
subst 8544 8545 8529 8558 8560
intro 8561
gen 8562
mp 8532 8542 8563
gen 8564
mp 12 8527 8565
intro 8566
+ 0 203
= 8568 203
imp 3 8569
all 8570
+ 0 0
= 8572 0
ind 3
add0 0
law 8575
mp 8573 8574 8576
+ 0 6
= 8578 1
s 2
s 5176
= 8581 203
refl 8580
law 8583
subst 8582 2 1 849 8584
addS 0 1
law 8586
subst 8579 8580 203 8585 8587
intro 8588
gen 8589
mp 8571 8577 8590
mp 4 8567 8591"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 5 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((((n2 * n0) + (n3 * n1)) = (n0 * n1)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((((n2 * n0) + (n3 * n1)) = (n0 * n1)) → False)))))))) :=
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
