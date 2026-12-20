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
* 3 4
v n4
+ 5 6
= 2 7
bot
imp 8 9
all 10
imp 11 9
= 2 3
imp 13 9
all 14
imp 15 9
z
s 17
= 1 18
imp 16 19
imp 12 20
all 21
= 2 6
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
* 105 17
+ 342 120
+ 343 128
+ 120 200
= 344 345
imp 346 82
all 347
imp 348 82
imp 349 82
all 350
imp 351 82
* 120 105
+ 353 239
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
+ 52 17
hyp
spec 340 5 392
spec 390 391 393
spec 374 17 394
+ 62 105
* 17 0
+ 396 397
+ 105 63
= 398 399
imp 400 82
all 401
imp 402 82
spec 350 0 392
* 5 0
+ 391 405
+ 17 52
= 406 407
spec 401 1 392
= 398 1
+ 57 17
+ 105 62
= 1 412
= 412 1
+ 17 57
+ 1 105
= 106 416
spec 15 17 392
spec 417 57 418
= 412 106
* 1 17
= 63 421
spec 59 5 392
spec 422 1 423
refl 407
law 425
subst 420 52 57 424 426
subst 414 415 411 419 427
subst 413 407 411 428 426
+ 411 0
add0 411
law 431
+ 411 405
* 5 17
+ 434 105
+ 435 397
+ 435 1
= 436 437
mul0 5
law 439
refl 433
law 441
subst 438 405 0 440 442
+ 1 397
= 398 444
= 396 416
refl 391
law 447
subst 446 52 57 424 448
refl 406
law 450
subst 445 391 411 449 451
subst 410 433 430 443 452
subst 410 430 411 432 453
subst 410 411 407 429 454
mp 408 409 455
intro 456
mp 403 404 457
intro 458
mp 352 395 459
gen 460
gen 461
gen 462
intro 463
imp 317 379
all 465
imp 466 383
imp 266 467
v n6
* 469 5
+ 105 470
* 469 1
+ 17 472
= 471 473
imp 474 82
all 475
imp 476 82
imp 477 82
all 478
imp 479 82
= 52 469
imp 481 82
all 482
imp 483 82
imp 484 319
imp 313 485
all 486
imp 326 485
all 488
imp 487 489
imp 480 490
all 491
spec 332 17 392
spec 492 5 493
spec 468 1 494
mp 283 495 392
mp 322 496 392
intro 497
mp 329 392 498
imp 259 384
spec 492 1 493
spec 500 5 501
+ 17 240
+ 120 242
= 503 504
imp 505 82
all 506
imp 507 82
imp 508 82
all 509
imp 510 82
imp 266 511
+ 17 470
+ 105 472
= 513 514
imp 515 82
all 516
imp 517 82
imp 518 82
all 519
imp 520 82
imp 480 521
all 522
spec 295 17 392
spec 523 5 524
spec 512 1 525
mp 283 526 392
mp 292 502 527
mp 328 528 392
intro 529
mp 334 499 530
intro 531
intro 532
gen 533
gen 534
gen 535
mp 341 464 536
intro 537
spec 465 1 392
+ 120 62
+ 0 63
= 540 541
imp 542 82
all 543
imp 544 82
imp 545 82
all 546
imp 547 82
spec 237 1 392
spec 236 17 549
= 412 541
imp 551 82
all 552
imp 553 82
imp 554 82
all 555
imp 556 82
= 540 399
imp 558 82
all 559
imp 560 82
imp 561 82
all 562
imp 563 82
+ 239 128
= 565 345
imp 566 82
all 567
imp 568 82
imp 569 82
all 570
imp 571 82
+ 120 128
+ 17 200
= 573 574
imp 575 82
all 576
imp 577 82
imp 578 82
all 579
imp 580 82
= 565 574
imp 582 82
all 583
imp 584 82
imp 585 82
all 586
imp 587 82
imp 581 588
imp 572 589
+ 469 273
= 591 285
imp 592 82
all 593
imp 594 82
imp 595 82
all 596
imp 597 82
= 591 276
imp 599 82
all 600
imp 601 82
imp 602 82
all 603
imp 604 82
imp 283 605
imp 598 606
all 607
spec 271 1 392
spec 270 17 609
spec 608 5 610
spec 590 0 611
+ 120 63
= 412 613
imp 614 82
all 615
imp 616 82
imp 617 82
all 618
imp 619 82
= 223 345
imp 621 82
all 622
imp 623 82
imp 624 82
all 625
imp 626 82
imp 581 627
spec 295 1 392
spec 294 5 629
spec 628 17 630
= 251 504
imp 632 82
all 633
imp 634 82
imp 635 82
all 636
imp 637 82
= 63 239
imp 639 82
all 640
imp 641 82
+ 120 470
= 643 473
imp 644 82
all 645
imp 646 82
imp 647 82
all 648
imp 649 82
imp 650 581
imp 642 651
= 200 469
imp 653 82
all 654
imp 655 82
v n7
* 657 5
+ 105 658
* 657 1
+ 17 660
= 659 661
imp 662 82
all 663
imp 664 82
imp 665 82
all 666
imp 667 82
imp 668 283
imp 656 669
all 670
spec 305 1 392
spec 304 105 672
spec 671 5 673
spec 652 17 674
mp 317 675 392
+ 239 470
= 677 473
imp 678 82
all 679
imp 680 82
imp 681 82
all 682
imp 683 82
+ 239 472
= 513 685
imp 686 82
all 687
imp 688 82
imp 689 82
all 690
imp 691 82
imp 684 692
+ 17 658
+ 105 660
= 694 695
imp 696 82
all 697
imp 698 82
imp 699 82
all 700
imp 701 82
imp 668 702
all 703
spec 295 105 392
spec 704 17 705
spec 693 5 706
mp 250 707 392
mp 638 676 708
mp 620 631 709
mp 564 612 710
spec 308 1 392
spec 307 5 712
mp 326 713 392
mp 557 711 714
mp 548 550 715
mp 313 539 716
mp 317 717 392
intro 718
intro 719
gen 720
intro 721
intro 722
gen 723
gen 724
gen 725
mp 333 538 726
intro 727
+ 0 275
= 274 729
imp 730 82
all 731
imp 732 82
imp 733 82
all 734
imp 735 82
* 105 0
+ 17 737
= 738 224
imp 739 82
all 740
imp 741 82
spec 734 0 392
+ 5 397
= 744 541
spec 740 1 392
= 738 1
= 17 1
= 128 1
+ 0 128
= 1 750
= 750 1
+ 0 421
spec 3 421 392
= 750 2
* 1 105
= 200 756
spec 59 17 392
spec 757 1 758
refl 541
law 760
subst 755 63 421 759 761
subst 752 753 421 754 762
subst 751 541 421 763 761
subst 749 421 541 764 759
= 1 128
refl 63
law 767
subst 766 63 5 392 768
subst 748 63 541 765 769
+ 5 0
add0 5
law 772
= 738 25
mul0 17
law 775
refl 744
law 777
subst 774 397 0 776 778
subst 747 771 5 773 779
subst 747 5 541 770 780
mp 745 746 781
intro 782
mp 742 743 783
intro 784
mp 736 392 785
intro 786
gen 787
mp 234 392 788
intro 789
dne 790
intro 791
gen 792
gen 793
mp 309 728 794
intro 795
= 643 514
imp 797 82
all 798
imp 799 82
imp 800 82
all 801
imp 802 82
+ 239 658
+ 120 660
= 804 805
imp 806 82
all 807
imp 808 82
imp 809 82
all 810
imp 811 82
v n8
* 813 5
+ 469 814
* 813 1
+ 239 816
= 815 817
imp 818 82
all 819
imp 820 82
imp 821 82
all 822
imp 823 82
* 657 342
+ 239 825
= 826 805
imp 827 82
all 828
imp 829 82
spec 822 62 392
* 469 62
+ 120 832
* 469 63
+ 105 834
= 833 835
spec 828 63 392
= 826 1
* 469 17
* 839 5
+ 120 840
* 657 105
* 842 17
+ 239 843
= 844 1
+ 239 839
= 846 1
= 643 1
* 839 1
+ 105 849
* 842 5
+ 120 851
= 852 1
* 17 469
* 1 854
+ 855 105
* 657 128
+ 120 857
= 1 858
= 858 1
+ 105 855
+ 1 120
= 121 862
spec 15 105 392
spec 863 855 864
= 858 121
= 857 1
* 469 421
* 5 105
* 657 869
= 870 1
* 1 839
* 5 842
= 873 52
* 1 657
= 660 875
spec 59 469 392
spec 876 17 877
refl 872
law 879
subst 874 839 854 878 880
* 1 469
* 882 17
* 5 657
* 884 1
* 5 660
= 885 886
spec 79 1 392
spec 78 469 888
spec 887 17 889
* 472 17
* 658 105
= 892 756
spec 876 1 877
refl 891
law 895
subst 893 472 882 894 896
= 1 892
* 658 1
* 657 52
= 899 900
* 814 1
* 813 52
= 902 903
all 904
spec 79 469 392
spec 905 1 906
spec 901 17 907
subst 898 891 868 908 896
subst 871 891 883 897 909
subst 871 883 872 890 910
subst 871 872 855 881 911
= 857 660
refl 834
law 914
subst 913 63 421 759 915
subst 867 868 855 912 916
refl 835
law 918
subst 866 834 855 917 919
subst 860 861 856 865 920
subst 859 835 856 921 919
= 852 121
= 851 1
* 854 1
* 105 657
* 926 5
= 927 1
* 17 882
* 105 884
= 930 1
* 421 469
* 869 1
* 5 200
= 933 934
spec 78 17 888
spec 935 469 936
* 63 469
* 128 657
= 939 875
refl 938
law 941
subst 940 63 421 759 942
= 1 939
* 128 1
* 105 52
= 945 946
* 273 1
* 120 52
= 948 949
all 950
spec 79 17 392
spec 951 1 952
spec 947 469 953
subst 944 938 929 954 942
subst 931 938 932 943 955
subst 931 932 855 937 956
* 17 472
* 105 658
= 959 200
refl 958
law 961
subst 960 472 882 894 962
* 926 1
* 105 660
= 964 965
spec 951 469 952
spec 966 1 967
subst 928 958 929 963 968
subst 928 929 855 957 969
= 851 57
refl 849
law 972
subst 971 839 854 878 973
subst 924 925 855 970 974
refl 850
law 976
subst 923 849 855 975 977
subst 853 861 856 865 978
subst 853 856 835 922 979
+ 120 57
= 643 981
= 1 842
refl 839
law 984
subst 983 839 239 392 985
refl 243
law 987
subst 982 239 839 986 988
subst 848 850 835 980 989
subst 847 243 835 990 392
+ 239 421
= 844 992
refl 841
law 994
subst 993 839 239 392 995
subst 845 241 835 991 996
* 5 854
+ 998 120
= 1 844
+ 120 998
+ 239 1
+ 1 239
= 1002 1003
spec 15 120 392
spec 1004 998 1005
= 844 1002
= 843 1
* 854 5
* 926 17
= 1010 1
* 5 469
* 17 1012
* 17 657
* 105 1014
= 1015 1
* 434 469
* 17 105
* 1018 1
* 17 200
= 1019 1020
all 947
spec 79 5 392
spec 1022 17 1023
spec 1021 469 1024
* 62 469
* 342 657
= 1027 875
spec 757 5 758
refl 1026
law 1030
subst 1028 62 434 1029 1031
= 1 1027
* 342 1
* 105 63
= 1034 1035
spec 951 5 952
spec 1036 469 1037
subst 1033 1026 1013 1038 1031
subst 1016 1026 1017 1032 1039
subst 1016 1017 998 1025 1040
* 17 470
* 657 17
* 105 1043
= 1044 200
spec 876 5 877
refl 1042
law 1047
subst 1045 470 1012 1046 1048
spec 966 5 967
subst 1011 1042 1013 1049 1050
subst 1011 1013 998 1041 1051
= 843 421
refl 840
law 1054
subst 1053 839 854 878 1055
subst 1008 1009 998 1052 1056
subst 1007 840 998 1057 995
subst 845 1001 999 1006 1058
subst 1000 841 999 1059 995
= 826 1002
= 825 1
* 469 434
* 657 1018
= 1064 1
* 5 839
* 17 842
= 1067 63
refl 1066
law 1069
subst 1068 839 854 878 1070
* 1012 17
* 1014 1
* 17 660
= 1073 1074
spec 1022 469 1023
spec 1075 17 1076
* 470 17
* 1043 105
= 1079 756
refl 1078
law 1081
subst 1080 470 1012 1046 1082
= 1 1079
* 1043 1
* 657 63
= 1085 1086
spec 905 5 906
spec 1087 17 1088
subst 1084 1078 1063 1089 1082
subst 1065 1078 1072 1083 1090
subst 1065 1072 1066 1077 1091
subst 1065 1066 998 1071 1092
= 825 660
refl 832
law 1095
subst 1094 62 434 1029 1096
subst 1062 1063 998 1093 1097
refl 833
law 1099
subst 1061 832 998 1098 1100
subst 838 1001 999 1006 1101
subst 838 999 841 1060 1102
subst 838 841 835 997 1103
mp 836 837 1104
intro 1105
mp 830 831 1106
intro 1107
mp 824 392 1108
intro 1109
gen 1110
mp 246 392 1111
intro 1112
dne 1113
mp 812 392 1114
intro 1115
gen 1116
mp 249 392 1117
intro 1118
dne 1119
mp 803 392 1120
intro 1121
gen 1122
mp 299 392 1123
intro 1124
dne 1125
intro 1126
intro 1127
gen 1128
gen 1129
gen 1130
gen 1131
mp 306 796 1132
intro 1133
= 643 685
imp 1135 82
all 1136
imp 1137 82
imp 1138 82
all 1139
imp 1140 82
spec 1139 1 392
= 276 274
spec 633 5 392
* 239 17
+ 120 1145
= 1 1146
refl 274
law 1148
subst 1147 274 276 392 1149
mp 1143 1144 1150
intro 1151
mp 635 1142 1152
intro 1153
mp 1141 392 1154
intro 1155
gen 1156
mp 279 392 1157
intro 1158
dne 1159
mp 638 392 1160
intro 1161
gen 1162
mp 282 392 1163
intro 1164
dne 1165
intro 1166
gen 1167
gen 1168
gen 1169
mp 296 1134 1170
intro 1171
= 677 514
imp 1173 82
all 1174
imp 1175 82
imp 1176 82
all 1177
imp 1178 82
+ 469 658
= 1180 805
imp 1181 82
all 1182
imp 1183 82
imp 1184 82
all 1185
imp 1186 82
+ 657 814
= 1188 817
imp 1189 82
all 1190
imp 1191 82
imp 1192 82
all 1193
imp 1194 82
v n9
* 1196 5
+ 813 1197
* 1196 1
+ 469 1199
= 1198 1200
imp 1201 82
all 1202
imp 1203 82
imp 1204 82
all 1205
imp 1206 82
+ 120 17
* 813 1208
+ 657 1209
= 1210 817
imp 1211 82
all 1212
imp 1213 82
spec 1205 139 392
* 657 139
+ 469 1216
* 657 25
+ 120 1218
= 1217 1219
spec 1212 25 392
= 1210 1
+ 469 842
+ 1223 658
* 813 120
+ 657 1225
* 813 17
+ 1226 1227
= 1228 1
+ 239 1043
+ 1230 658
* 813 105
+ 469 1232
+ 1233 1227
= 1234 1
+ 804 1043
+ 469 1227
+ 1237 1232
= 1238 1
+ 805 1043
+ 239 814
+ 1241 1232
= 1242 1
+ 1014 120
+ 875 1244
* 813 139
+ 239 1246
= 1 1247
= 1247 1
+ 875 1014
+ 120 1250
* 5 813
* 105 813
+ 1252 1253
+ 239 1254
= 1255 1
+ 120 1014
+ 875 1257
+ 239 1253
+ 1252 1259
+ 1252 1
= 1260 1261
spec 1004 1014 1005
refl 1258
law 1264
subst 1262 1257 1244 1263 1265
+ 239 1261
+ 1252 1002
= 1267 1268
+ 469 8
+ 469 1
+ 5 1271
= 1270 1272
all 1273
spec 34 120 392
spec 1274 875 1275
spec 1269 1014 1276
subst 1256 1258 1245 1266 1277
= 1247 1002
= 1246 1
* 657 42
+ 5 105
* 813 1282
= 1283 1
+ 660 1043
+ 814 1232
= 1286 1
+ 875 1043
+ 1252 1232
= 1289 1261
* 1 813
= 816 1291
spec 59 657 392
spec 1292 17 1293
refl 1288
law 1295
subst 1290 1043 1014 1294 1296
+ 1 1232
= 1286 1298
spec 1292 1 1293
refl 1285
law 1301
subst 1299 660 875 1300 1302
subst 1287 1288 1250 1297 1303
* 813 8
+ 814 816
= 1305 1306
* 1196 8
+ 1197 1199
= 1308 1309
all 1310
spec 67 657 392
spec 1311 1 1312
spec 1307 17 1313
subst 1284 1285 1250 1304 1314
= 1246 816
spec 417 1 418
refl 1218
law 1318
subst 1316 25 42 1317 1319
subst 1280 1281 1250 1315 1320
refl 1219
law 1322
subst 1279 1218 1250 1321 1323
subst 1249 1251 1245 1278 1324
subst 1248 1219 1245 1325 1323
+ 875 120
+ 1327 1014
+ 1252 239
+ 1329 1253
= 1330 1
+ 1329 1
= 1332 1268
* 17 1196
+ 1334 5
+ 1335 1
+ 1334 8
= 1336 1337
all 1338
spec 23 875 392
spec 1339 120 1340
spec 1333 1014 1341
subst 1331 1258 1245 1266 1342
+ 1327 1043
+ 1329 1232
= 1345 1332
refl 1344
law 1347
subst 1346 1043 1014 1294 1348
= 1242 1298
= 1241 1
+ 120 875
spec 1004 875 1005
= 1241 1002
refl 805
law 1355
subst 1354 660 875 1300 1356
subst 1351 1352 1327 1353 1357
refl 1240
law 1359
subst 1350 805 1327 1358 1360
subst 1243 1344 1328 1349 1361
subst 1243 1328 1245 1343 1362
subst 1243 1245 1219 1326 1363
= 1238 1298
refl 1236
law 1366
subst 1365 804 805 392 1367
subst 1239 1240 1219 1364 1368
+ 1014 239
+ 884 1370
= 1 1238
+ 884 239
+ 1373 1014
* 17 813
+ 1375 469
+ 1376 1253
= 1377 1
+ 239 1014
+ 884 1379
+ 469 1253
+ 1375 1381
+ 1375 1
= 1382 1383
+ 1 469
= 1271 1385
spec 15 239 392
spec 1386 1014 1387
refl 1380
law 1389
subst 1384 1379 1370 1388 1390
+ 1376 1
+ 1375 1271
= 1392 1393
* 105 1196
+ 1395 5
+ 1396 1
+ 1395 8
= 1397 1398
all 1399
spec 23 884 392
spec 1400 239 1401
spec 1394 1014 1402
subst 1378 1380 1371 1391 1403
+ 1373 1043
+ 1376 1232
= 1406 1392
refl 1405
law 1408
subst 1407 1043 1014 1294 1409
= 1237 1
+ 239 884
spec 1386 884 1387
= 1237 1271
spec 1292 5 1293
refl 804
law 1416
subst 1414 658 884 1415 1417
subst 1411 1412 1373 1413 1418
subst 1365 804 1373 1419 1367
subst 1239 1405 1374 1410 1420
subst 1239 1374 1371 1404 1421
subst 1372 1236 1371 1422 1367
+ 1370 884
+ 1253 469
+ 1425 1375
= 1426 1
+ 1014 1373
+ 1253 1383
+ 1253 1
+ 1375 1430
= 1429 1431
* 120 1196
+ 1433 8
+ 1433 1
+ 5 1435
= 1434 1436
all 1437
spec 34 1014 392
spec 1438 884 1439
spec 1432 239 1440
+ 1014 1412
+ 469 1375
+ 1253 1443
= 1444 1430
refl 1442
law 1446
subst 1445 1412 1373 1413 1447
+ 1425 1
+ 1253 1271
= 1449 1450
+ 1433 5
+ 1452 1
= 1453 1434
all 1454
spec 23 1014 392
spec 1455 239 1456
spec 1451 884 1457
subst 1427 1442 1428 1448 1458
subst 1427 1428 1371 1441 1459
+ 1370 658
+ 1425 1227
= 1462 1449
refl 1461
law 1464
subst 1463 658 884 1415 1465
+ 1 1227
= 1234 1467
= 1233 1
= 1233 1271
refl 1230
law 1471
subst 1470 1043 1014 1294 1472
subst 1469 1379 1370 1388 1473
refl 1231
law 1475
subst 1468 1230 1370 1474 1476
subst 1235 1461 1424 1466 1477
subst 1235 1424 1371 1460 1478
subst 1235 1371 1236 1423 1479
subst 1235 1236 1219 1369 1480
= 1228 1467
refl 1224
law 1483
subst 1482 1223 1230 392 1484
subst 1229 1231 1219 1481 1485
+ 926 469
+ 884 1487
= 1 1228
+ 1487 884
* 120 813
+ 1491 657
+ 1492 1375
= 1493 1
+ 884 469
+ 926 1495
+ 1491 1383
+ 1491 1
+ 1375 1498
= 1497 1499
* 239 1196
+ 1501 8
+ 1501 1
+ 5 1503
= 1502 1504
all 1505
spec 34 926 392
spec 1506 884 1507
spec 1500 469 1508
+ 469 884
+ 926 1510
+ 657 1375
+ 1491 1512
= 1513 1498
+ 657 1
+ 1 657
= 1515 1516
spec 15 469 392
spec 1517 884 1518
refl 1511
law 1520
subst 1514 1510 1495 1519 1521
+ 1492 1
+ 1491 1515
= 1523 1524
+ 1501 5
+ 1526 1
= 1527 1502
all 1528
spec 23 926 392
spec 1529 469 1530
spec 1525 884 1531
subst 1494 1511 1496 1522 1532
subst 1494 1496 1488 1509 1533
+ 1487 658
+ 1492 1227
= 1536 1523
refl 1535
law 1538
subst 1537 658 884 1415 1539
= 1226 1
+ 469 926
spec 1517 926 1518
= 1226 1515
spec 1292 105 1293
refl 1223
law 1546
subst 1544 842 926 1545 1547
subst 1541 1542 1487 1543 1548
subst 1482 1223 1487 1549 1484
subst 1229 1535 1490 1540 1550
subst 1229 1490 1488 1534 1551
subst 1489 1224 1488 1552 1484
+ 884 926
+ 469 1554
+ 1375 1491
+ 657 1556
= 1557 1
+ 884 1542
+ 657 1491
+ 1375 1560
= 1561 1383
refl 1559
law 1563
subst 1562 1542 1487 1543 1564
+ 657 1383
+ 1375 1515
= 1566 1567
+ 813 8
+ 813 1
+ 5 1570
= 1569 1571
all 1572
spec 34 469 392
spec 1573 884 1574
spec 1568 926 1575
subst 1558 1559 1488 1565 1576
= 1210 1515
= 1209 1
* 657 1282
+ 17 120
* 813 1581
= 1582 1
+ 658 842
+ 1227 1225
= 1585 1
+ 884 842
+ 1375 1225
= 1588 1383
refl 1587
law 1590
subst 1589 842 926 1545 1591
+ 1 1225
= 1585 1593
refl 1584
law 1595
subst 1594 658 884 1415 1596
subst 1586 1587 1554 1592 1597
* 813 25
+ 1227 816
= 1599 1600
spec 1311 5 1312
spec 1601 105 1602
subst 1583 1584 1554 1598 1603
= 1209 816
spec 863 5 864
refl 1216
law 1607
subst 1605 139 1282 1606 1608
subst 1579 1580 1554 1604 1609
refl 1217
law 1611
subst 1578 1216 1554 1610 1612
subst 1222 1555 1488 1577 1613
subst 1222 1488 1224 1553 1614
subst 1222 1224 1219 1486 1615
mp 1220 1221 1616
intro 1617
mp 1214 1215 1618
intro 1619
mp 1207 392 1620
intro 1621
gen 1622
mp 808 392 1623
intro 1624
dne 1625
mp 1195 392 1626
intro 1627
gen 1628
mp 811 392 1629
intro 1630
dne 1631
mp 1187 392 1632
intro 1633
gen 1634
mp 246 392 1635
intro 1636
dne 1637
mp 1179 392 1638
intro 1639
gen 1640
mp 249 392 1641
intro 1642
dne 1643
intro 1644
intro 1645
gen 1646
gen 1647
gen 1648
gen 1649
mp 272 1172 1650
intro 1651
+ 105 126
= 275 1653
imp 1654 82
all 1655
imp 1656 82
= 275 126
imp 1658 82
all 1659
imp 1660 82
= 242 5
imp 1662 82
all 1663
imp 1664 82
+ 120 5
= 242 1666
imp 1667 82
all 1668
imp 1669 82
= 242 120
imp 1671 82
all 1672
imp 1673 82
imp 1670 1674
imp 1665 1675
= 472 5
imp 1677 82
all 1678
imp 1679 82
= 472 18
imp 1681 82
all 1682
imp 1683 82
= 472 17
imp 1685 82
all 1686
imp 1687 82
imp 1684 1688
imp 1680 1689
all 1690
spec 221 105 392
spec 1691 17 1692
spec 1676 128 1693
= 128 128
spec 1659 5 392
refl 128
law 1697
mp 1695 1696 1698
intro 1699
mp 1661 1694 1700
= 200 223
spec 1655 1 392
= 273 1
= 1 1653
refl 223
law 1706
subst 1705 223 224 392 1707
+ 0 273
= 1 1709
= 1709 1
+ 0 756
spec 3 756 392
= 1709 2
* 1 120
= 275 1715
spec 59 105 392
spec 1716 1 1717
refl 224
law 1719
subst 1714 200 756 1718 1720
subst 1711 1712 756 1713 1721
subst 1710 224 756 1722 1720
subst 1704 756 224 1723 1718
subst 1704 224 223 1708 1724
mp 1702 1703 1725
intro 1726
mp 1657 1701 1727
mp 300 392 1728
intro 1729
gen 1730
mp 227 392 1731
intro 1732
dne 1733
mp 204 392 1734
intro 1735
gen 1736
mp 230 392 1737
intro 1738
dne 1739
intro 1740
gen 1741
gen 1742
mp 238 1652 1743
intro 1744
+ 5 17
= 200 1746
imp 1747 82
all 1748
imp 1749 82
= 275 17
imp 1751 82
all 1752
imp 1753 82
= 275 18
imp 1755 82
all 1756
imp 1757 82
= 275 5
imp 1759 82
all 1760
imp 1761 82
imp 1758 1762
imp 1754 1763
= 242 17
imp 1765 82
all 1766
imp 1767 82
= 242 18
imp 1769 82
all 1770
imp 1771 82
imp 1772 1665
imp 1768 1773
all 1774
spec 216 17 392
spec 1775 1 1776
spec 1764 5 1777
mp 212 1778 392
= 25 42
spec 15 5 392
spec 1780 1 1781
subst 1762 8 13 1782 392
mp 1750 1779 1783
intro 1784
intro 1785
gen 1786
gen 1787
gen 1788
mp 222 1745 1789
intro 1790
+ 105 17
= 275 1792
imp 1793 82
all 1794
= 242 105
imp 1796 82
all 1797
imp 1798 82
+ 120 105
+ 1800 1
= 1801 120
imp 1802 82
all 1803
imp 1804 82
= 17 0
= 1 105
refl 17
law 1808
subst 1807 17 0 392 1809
spec 85 120 392
subst 1680 0 17 1810 1811
intro 1812
= 106 0
imp 1814 82
all 1815
imp 1816 82
spec 198 17 392
+ 105 120
+ 1819 1
+ 0 120
= 1820 1821
imp 1822 82
all 1823
imp 1824 82
+ 1666 1
+ 0 5
= 1826 1827
imp 1828 82
all 1829
imp 1830 82
= 121 0
imp 1832 82
all 1833
imp 1834 82
imp 1831 1835
+ 239 5
+ 1837 1
= 1838 18
imp 1839 82
all 1840
imp 1841 82
= 1002 17
imp 1843 82
all 1844
imp 1845 82
imp 1842 1846
all 1847
spec 147 17 392
spec 1848 0 1849
spec 1836 105 1850
= 1801 1821
imp 1852 82
all 1853
imp 1854 82
= 1820 1800
imp 1856 82
all 1857
imp 1858 82
+ 120 239
+ 1860 1
+ 239 120
= 1861 1862
imp 1863 82
all 1864
imp 1865 82
+ 1862 1
= 1867 5
imp 1868 82
all 1869
imp 1870 82
= 1861 5
imp 1872 82
all 1873
imp 1874 82
imp 1871 1875
imp 1866 1876
+ 0 105
+ 239 469
+ 1879 1
= 1880 17
imp 1881 82
all 1882
imp 1883 82
= 1880 5
imp 1885 82
all 1886
imp 1887 82
imp 101 1888
imp 1884 1889
all 1890
+ 17 105
spec 118 1892 392
spec 1891 1792 1893
spec 1877 1878 1894
= 1892 1792
= 1819 1
imp 1897 1875
spec 103 1892 392
spec 1898 1792 1899
= 1 1800
spec 863 17 864
refl 1792
law 1903
subst 1901 1792 1892 1902 1904
mp 1896 1900 1905
mp 1859 1895 1906
= 121 1821
imp 1908 82
all 1909
imp 1910 82
= 1867 239
imp 1912 82
all 1913
imp 1914 82
= 1002 5
imp 1916 82
all 1917
imp 1918 82
imp 1919 1871
imp 1915 1920
+ 469 239
+ 1922 1
= 1923 17
imp 1924 82
all 1925
imp 1926 82
= 1923 5
imp 1928 82
all 1929
imp 1930 82
imp 101 1931
imp 1927 1932
all 1933
spec 118 1792 392
spec 1934 105 1935
spec 1921 1878 1936
mp 1805 1937 392
= 105 1878
= 120 1
imp 1940 1919
spec 103 105 392
spec 1941 1878 1942
= 1 1821
spec 3 105 392
refl 1878
law 1946
subst 1944 1878 105 1945 1947
mp 1939 1943 1948
mp 1911 1938 1949
mp 1855 1907 1950
mp 1825 1851 1951
mp 1817 1818 1952
mp 1806 1813 1953
intro 1954
+ 240 1
= 1956 120
imp 1957 82
all 1958
imp 1959 82
= 1801 240
imp 1961 82
all 1962
imp 1963 82
= 1867 839
imp 1965 82
all 1966
imp 1967 82
+ 839 1
= 1969 5
imp 1970 82
all 1971
imp 1972 82
imp 1973 1871
imp 1968 1974
spec 1934 275 1935
spec 1975 105 1976
= 1792 275
= 1800 1
imp 1979 1871
spec 103 1792 392
spec 1980 275 1981
= 1 240
refl 275
law 1984
subst 1983 275 1792 392 1985
mp 1978 1982 1986
mp 1964 1977 1987
+ 1145 1
= 1989 120
imp 1990 82
all 1991
imp 1992 82
= 1956 1145
imp 1994 82
all 1995
imp 1996 82
* 469 105
= 1969 1998
imp 1999 82
all 2000
imp 2001 82
+ 1998 1
= 2003 5
imp 2004 82
all 2005
imp 2006 82
imp 2007 1973
imp 2002 2008
+ 842 1
= 2010 17
imp 2011 82
all 2012
imp 2013 82
= 2010 5
imp 2015 82
all 2016
imp 2017 82
imp 101 2018
imp 2014 2019
all 2020
spec 118 275 392
spec 2021 273 2022
spec 2009 105 2023
= 1002 239
imp 2025 82
all 2026
imp 2027 82
= 1271 469
imp 2029 82
all 2030
imp 2031 82
= 1969 470
imp 2033 82
all 2034
imp 2035 82
imp 101 2036
imp 2032 2037
= 1515 657
imp 2039 82
all 2040
imp 2041 82
+ 1043 1
= 2043 658
imp 2044 82
all 2045
imp 2046 82
imp 101 2047
imp 2042 2048
all 2049
= 1570 105
imp 2051 82
all 2052
imp 2053 82
+ 1227 1
= 2055 128
imp 2056 82
all 2057
imp 2058 82
imp 101 2059
imp 2054 2060
all 2061
all 2062
spec 137 120 392
spec 2063 120 2064
spec 2050 1 2065
spec 2038 5 2066
spec 90 120 392
mp 2028 2067 2068
imp 114 82
= 8 105
imp 2071 82
all 2072
imp 2073 82
imp 2070 2074
spec 179 5 392
spec 2075 1 2076
mp 173 2077 392
mp 177 2069 2078
mp 1997 2024 2079
= 273 105
= 1145 1
imp 2082 2007
spec 103 273 392
spec 2083 105 2084
mp 2081 2085 392
mp 1993 2080 2086
mp 1960 1988 2087
mp 1805 1955 2088
mp 1799 392 2089
intro 2090
= 472 120
imp 2092 82
all 2093
imp 2094 82
spec 2093 1 392
= 504 1800
+ 1 470
= 2098 862
= 470 120
imp 2099 2100
+ 1 1043
= 2102 13
= 1043 5
imp 2103 2104
all 2105
spec 46 242 392
spec 2106 105 2107
spec 2101 120 2108
= 677 1
+ 1145 242
+ 1998 470
= 2112 1
* 239 25
* 469 139
= 2115 1
= 2115 472
refl 2114
law 2118
subst 2117 25 5 392 2119
subst 2116 240 1800 392 2120
= 1 2115
* 469 106
+ 1998 472
= 2123 2124
* 657 8
+ 658 660
= 2126 2127
all 2128
spec 67 239 392
spec 2129 17 2130
spec 2125 1 2131
subst 2122 2114 2111 2132 2119
subst 2113 2114 1800 2121 2133
= 677 2098
= 1 1998
refl 1145
law 2137
subst 2136 1145 120 392 2138
refl 504
law 2140
subst 2135 120 1145 2139 2141
subst 2110 2111 1800 2134 2142
mp 2097 2109 2143
mp 1796 2096 2144
intro 2145
mp 2095 392 2146
intro 2147
gen 2148
mp 100 392 2149
intro 2150
dne 2151
mp 1799 392 2152
intro 2153
mp 173 2091 2154
intro 2155
dne 2156
mp 1799 392 2157
intro 2158
gen 2159
mp 1795 392 2160
intro 2161
dne 2162
mp 1754 392 2163
intro 2164
gen 2165
mp 203 392 2166
intro 2167
dne 2168
intro 2169
intro 2170
gen 2171
gen 2172
gen 2173
mp 217 1791 2174
intro 2175
spec 192 1 392
spec 191 0 2177
mp 197 2178 392
spec 95 1 392
mp 95 2179 2180
intro 2181
gen 2182
mp 199 2176 2183
intro 2184
= 150 17
imp 2186 82
all 2187
imp 2188 82
spec 162 5 392
s 105
+ 2191 1
= 2192 17
imp 2193 82
all 2194
imp 2195 82
= 2192 5
imp 2197 82
all 2198
imp 2199 82
imp 101 2200
imp 2196 2201
s 120
+ 2203 1
= 2204 17
imp 2205 82
all 2206
imp 2207 82
= 2204 5
imp 2209 82
all 2210
imp 2211 82
imp 101 2212
imp 2208 2213
all 2214
spec 118 6 392
spec 2215 1 2216
spec 2202 5 2217
imp 748 82
imp 2219 2200
imp 114 2220
spec 188 5 392
spec 2221 1 2222
mp 101 2223 392
mp 181 2224 392
mp 185 2218 2225
mp 177 2226 392
mp 2189 2190 2227
intro 2228
dne 2229
intro 2230
intro 2231
gen 2232
gen 2233
mp 193 2185 2234
intro 2235
spec 171 1 392
mp 165 2237 392
= 2204 105
imp 2239 82
all 2240
imp 2241 82
spec 2240 1 392
+ 2203 5
= 2244 1
= 1 1208
refl 139
law 2247
subst 2246 139 17 392 2248
subst 1807 17 139 2249 1809
= 2244 121
= 1 17
refl 5
law 2253
subst 2252 5 166 392 2254
+ 318 416
+ 105 166
+ 120 6
= 1 2258
= 2258 1
+ 318 1
+ 105 2261
+ 318 5
+ 120 2263
= 2264 1
+ 318 106
+ 318 1666
= 2267 2261
spec 863 1 864
refl 2266
law 2270
subst 2268 106 416 2269 2271
+ 120 2261
+ 318 121
= 2273 2274
+ 239 8
+ 5 1002
= 2276 2277
all 2278
spec 34 105 392
spec 2279 318 2280
spec 2275 1 2281
subst 2265 2266 2256 2272 2282
= 2258 121
= 6 1
+ 1 318
spec 15 1 392
spec 14 318 2287
+ 5 318
= 1 2289
= 2289 1
+ 1 0
s 2292
s 771
= 2294 166
add0 1
law 2296
refl 2293
law 2298
subst 2295 2292 1 2297 2299
addS 1 0
law 2301
subst 2291 2293 166 2300 2302
refl 2286
law 2304
subst 2290 2286 166 2303 2305
subst 2285 2286 2261 2288 2306
refl 2257
law 2308
subst 2284 166 2261 2307 2309
subst 2260 2262 2256 2283 2310
subst 2259 2257 2256 2311 2309
+ 318 105
+ 2313 1
+ 318 120
+ 2315 5
= 2316 1
+ 2315 1
= 2318 2274
+ 2263 1
+ 318 8
= 2320 2321
all 2322
spec 23 318 392
spec 2323 105 2324
spec 2319 1 2325
subst 2317 2266 2256 2272 2326
= 2244 13
= 2203 1
+ 105 318
spec 863 318 864
+ 120 318
= 1 2332
= 2332 1
+ 105 0
s 2335
+ 120 0
s 2337
= 2338 166
add0 105
law 2340
refl 2336
law 2342
subst 2339 2335 105 2341 2343
addS 105 0
law 2345
subst 2334 2336 2191 2344 2346
refl 2330
law 2348
subst 2333 2330 2191 2347 2349
subst 2329 2330 2313 2331 2350
refl 2192
law 2352
subst 2328 2191 2313 2351 2353
subst 2245 2314 2256 2327 2354
subst 2245 2256 2257 2312 2355
subst 2251 166 5 2255 2356
subst 2245 139 17 2250 2357
mp 2193 2243 2358
intro 2359
mp 2242 392 2360
intro 2361
gen 2362
mp 169 2238 2363
intro 2364
dne 2365
mp 2196 392 2366
intro 2367
= 105 1
= 105 106
= 1 5
refl 1
law 2372
subst 2371 1 0 392 2373
= 1 2335
+ 17 0
add0 17
law 2377
refl 2376
law 2379
subst 2375 2376 17 2378 2380
subst 2370 0 1 2374 2381
subst 2369 25 5 392 2382
mp 37 392 2383
intro 2384
dne 2385
mp 2196 392 2386
intro 2387
mp 165 2368 2388
intro 2389
dne 2390
mp 2196 392 2391
intro 2392
gen 2393
mp 100 392 2394
intro 2395
dne 2396
intro 2397
intro 2398
gen 2399
gen 2400
mp 189 2236 2401
intro 2402
imp 185 82
= 8 149
imp 2405 82
all 2406
imp 2407 82
imp 2404 2408
all 2409
imp 179 2410
all 2411
imp 95 82
imp 2413 197
all 2414
ind 179
mp 95 392 2180
intro 2417
dne 2418
intro 2419
gen 2420
mp 2415 2416 2421
= 25 2191
imp 2423 82
all 2424
imp 2425 82
= 8 2203
imp 2427 82
all 2428
imp 2429 82
spec 156 1 392
spec 155 17 2431
= 121 5
imp 2433 82
all 2434
imp 2435 82
imp 2436 82
= 8 120
imp 2438 82
all 2439
imp 2440 82
imp 2437 2441
spec 2442 1 392
= 2204 6
imp 2444 82
all 2445
imp 2446 82
imp 2436 2447
spec 156 17 392
spec 2448 1 2449
mp 114 2450 392
subst 2212 166 5 2255 2451
mp 2196 392 2452
intro 2453
mp 2070 2443 2454
mp 2074 2432 2455
subst 2430 166 5 2255 2456
mp 2426 392 2457
intro 2458
gen 2459
mp 169 2238 2460
intro 2461
dne 2462
mp 2408 392 2463
intro 2464
= 8 2191
imp 2466 82
all 2467
imp 2468 82
spec 95 6 392
subst 2469 0 1 2374 2470
mp 2408 392 2471
intro 2472
mp 165 2465 2473
intro 2474
dne 2475
intro 2476
gen 2477
intro 2478
gen 2479
mp 2412 2422 2480
mp 180 2403 2481
intro 2482
= 166 0
imp 2484 82
= 6 166
imp 2486 82
all 2487
imp 2488 82
imp 2485 2489
imp 171 2490
all 2491
= 0 0
imp 2493 82
= 0 166
imp 2495 82
all 2496
imp 2497 82
imp 2494 2498
ind 171
refl 0
law 2501
mp 2493 392 2502
intro 2503
dne 2504
intro 2505
mp 2499 2500 2506
= 166 166
spec 2487 1 392
refl 166
law 2510
mp 2508 2509 2511
intro 2512
intro 2513
intro 2514
gen 2515
mp 2492 2507 2516
mp 172 2483 2517
intro 2518
nz 1
law 2520
+ 5 166
= 2522 771
+ 1 6
= 2524 2292
= 6 0
imp 2525 2526
+ 1 149
= 2528 13
= 149 5
imp 2529 2530
all 2531
spec 46 166 392
spec 2532 0 2533
spec 2527 5 2534
+ 17 6
= 2536 1
+ 149 5
= 2538 1
= 1 2376
refl 771
law 2541
subst 2540 771 5 773 2542
subst 2539 5 771 2543 392
+ 318 13
= 1 2538
+ 318 17
+ 2547 5
= 2548 1
+ 318 18
= 2550 2261
refl 2321
law 2552
subst 2551 8 13 1782 2553
+ 2547 1
+ 318 25
= 2555 2556
spec 2323 5 2324
spec 2557 1 2558
subst 2549 2321 2545 2554 2559
= 2538 13
= 149 1
spec 1780 318 1781
+ 17 318
= 1 2564
= 2564 1
s 2376
= 2567 166
refl 2294
law 2569
subst 2568 771 5 773 2570
addS 5 0
law 2572
subst 2566 2294 6 2571 2573
refl 2289
law 2575
subst 2565 2289 6 2574 2576
subst 2562 2289 2263 2563 2577
refl 7
law 2579
subst 2561 6 2263 2578 2580
subst 2539 2320 2545 2560 2581
subst 2546 7 2545 2582 2580
+ 5 2261
+ 17 2263
= 2585 1
+ 17 2261
= 2587 2556
+ 105 8
+ 5 106
= 2589 2590
all 2591
spec 34 5 392
spec 2592 318 2593
spec 2588 1 2594
subst 2586 2321 2545 2554 2595
= 2536 25
refl 2522
law 2598
subst 2597 166 2261 2307 2599
subst 2537 2584 2545 2596 2600
subst 2537 2545 7 2583 2601
subst 2537 7 771 2544 2602
mp 2523 2535 2603
mp 2484 2521 2604
mp 82 392 2605
intro 2606
gen 2607
mp 160 392 2608
intro 2609
dne 2610
intro 2611
gen 2612
mp 163 2519 2613
intro 2614
= 2192 149
imp 2616 82
all 2617
imp 2618 82
spec 2617 1 392
+ 2191 5
= 2621 166
= 1 139
refl 25
law 2624
subst 2623 25 5 392 2625
subst 2252 5 25 2626 2254
= 2621 1
+ 318 42
s 25
s 139
= 1 2631
= 2631 1
+ 42 318
+ 1282 318
= 2635 1
+ 1 2547
= 2584 2321
spec 34 1 392
spec 33 318 2639
spec 2638 17 2640
+ 1 2564
+ 5 2330
= 2643 8
spec 417 318 418
refl 2642
law 2646
subst 2644 2564 2547 2645 2647
+ 1282 1
= 2649 2590
spec 23 1 392
spec 22 17 2651
spec 2650 318 2652
subst 2636 2642 2637 2648 2653
subst 2636 2637 2629 2641 2654
s 42
= 1 2635
+ 42 0
s 2658
+ 1282 0
s 2660
= 2661 166
add0 42
law 2663
refl 2659
law 2665
subst 2662 2658 42 2664 2666
addS 42 0
law 2668
subst 2636 2659 2656 2667 2669
refl 2634
law 2671
subst 2657 2634 2656 2670 2672
= 2631 166
refl 2630
law 2675
subst 2674 25 42 1317 2676
subst 2633 2656 2634 2673 2677
subst 2633 2634 2629 2655 2678
subst 2632 2630 2629 2679 2676
+ 2313 5
= 2681 1
+ 318 139
= 2683 2261
refl 2556
law 2685
subst 2684 25 42 1317 2686
= 2314 2266
spec 2323 17 2324
spec 2688 1 2689
subst 2682 2556 2629 2687 2690
= 2621 13
= 2191 1
= 1 2330
= 2330 1
= 2336 166
refl 2567
law 2697
subst 2696 2376 17 2378 2698
addS 17 0
law 2700
subst 2695 2567 149 2699 2701
refl 2564
law 2703
subst 2694 2564 149 2702 2704
subst 2693 2564 2547 2645 2705
refl 150
law 2707
subst 2692 149 2547 2706 2708
subst 2628 2555 2629 2691 2709
subst 2628 2629 2630 2680 2710
subst 2622 25 5 2627 2711
mp 151 2620 2712
intro 2713
mp 2619 392 2714
intro 2715
gen 2716
mp 100 392 2717
intro 2718
dne 2719
intro 2720
gen 2721
gen 2722
mp 157 2615 2723
intro 2724
spec 123 1 392
+ 106 5
= 2727 18
= 1826 106
= 1666 105
imp 2729 2730
+ 239 17
+ 2732 1
= 2733 8
= 2732 5
imp 2734 2735
all 2736
spec 40 106 392
spec 2737 17 2738
spec 2731 5 2739
+ 1666 17
= 2741 1
+ 1 1282
+ 1208 5
= 1 2744
= 2744 1
+ 1581 5
= 2747 1
+ 5 416
spec 2592 1 2593
spec 32 105 2750
+ 17 1666
= 2752 25
refl 2590
law 2754
subst 2753 106 416 2269 2755
+ 1581 1
+ 17 121
= 2757 2758
= 140 2589
all 2760
spec 23 5 392
spec 2761 105 2762
spec 2759 1 2763
subst 2748 2590 2749 2756 2764
subst 2748 2749 2743 2751 2765
= 2744 13
refl 140
law 2768
subst 2767 139 1282 1606 2769
subst 2746 2649 2743 2766 2770
subst 2745 140 2743 2771 2769
+ 416 5
+ 5 120
+ 2774 17
= 2775 1
+ 1 139
+ 5 1208
= 2778 8
refl 2777
law 2780
subst 2779 139 1282 1606 2781
+ 2774 1
+ 5 121
= 2783 2784
spec 22 105 2651
spec 2785 5 2786
subst 2776 2777 2743 2782 2787
= 2741 42
refl 2727
law 2790
subst 2789 106 416 2269 2791
subst 2742 2773 2743 2788 2792
subst 2742 2743 140 2772 2793
subst 2742 140 18 392 2794
mp 2728 2740 2795
mp 107 2726 2796
intro 2797
mp 125 392 2798
intro 2799
gen 2800
mp 143 392 2801
intro 2802
dne 2803
intro 2804
gen 2805
gen 2806
gen 2807
mp 148 2725 2808
intro 2809
* 239 105
+ 2811 1
= 2812 126
imp 2813 82
all 2814
imp 2815 82
* 469 120
+ 2817 1
= 2818 2811
imp 2819 82
all 2820
imp 2821 82
+ 869 275
+ 2811 2823
= 2824 126
spec 2820 2823 392
* 17 120
+ 2827 57
+ 2817 2828
= 2829 756
= 1 239
+ 469 17
= 1 2832
refl 1837
law 2834
subst 2833 1837 120 392 2835
refl 120
law 2837
subst 2831 120 1837 2836 2838
* 2832 5
+ 2827 2840
+ 2817 2841
* 2832 1
= 2842 2843
= 1 1666
refl 106
law 2846
subst 2845 106 17 392 2847
subst 1807 17 106 2848 1809
= 2842 1
* 1 239
* 105 239
+ 869 2852
+ 2851 2853
+ 57 2854
* 1837 106
* 2832 1666
= 1 2857
= 2857 1
+ 5 239
* 2860 416
+ 17 469
* 2862 2774
= 2863 1
+ 57 869
+ 2851 2852
+ 2865 2866
+ 434 2827
* 120 469
+ 1012 2869
+ 2868 2870
= 2871 1
+ 869 2866
+ 57 2873
+ 2827 2870
+ 434 2875
+ 434 1
= 2876 2877
+ 1012 1
+ 2827 2879
+ 2827 1
+ 1012 2881
= 2880 2882
+ 2852 8
+ 2852 1
+ 5 2885
= 2884 2886
all 2887
spec 34 869 392
spec 2888 2851 2889
spec 2883 2852 2890
refl 2874
law 2892
subst 2878 2873 2854 2891 2893
+ 2868 1
+ 434 2881
= 2895 2896
+ 1018 5
+ 2898 1
+ 1018 8
= 2899 2900
all 2901
spec 23 57 392
spec 2902 869 2903
spec 2897 2866 2904
subst 2872 2874 2855 2894 2905
* 5 416
* 239 416
+ 2907 2908
* 17 2774
* 469 2774
+ 2910 2911
= 2912 1
+ 2865 2908
+ 2868 2911
= 2915 2895
= 2911 1
+ 242 2811
+ 470 2817
= 2919 1
+ 2851 2811
+ 1012 2817
= 2922 2879
= 472 882
spec 59 239 392
spec 2924 105 2925
refl 2921
law 2927
subst 2923 2811 2852 2926 2928
+ 1 2817
= 2919 2930
spec 2924 1 2925
refl 2918
law 2933
subst 2931 242 2851 2932 2934
subst 2920 2921 2866 2929 2935
* 469 8
+ 470 472
= 2937 2938
spec 2129 1 2130
spec 2939 105 2940
subst 2917 2918 2866 2936 2941
refl 2914
law 2943
subst 2916 2908 2866 2942 2944
+ 1 2911
= 2912 2946
= 2910 1
+ 52 869
+ 62 2827
+ 1 2827
= 2950 2951
refl 2949
law 2953
subst 2952 52 57 424 2954
* 105 8
+ 128 200
= 2956 2957
all 2958
spec 67 5 392
spec 2959 1 2960
spec 65 105 2961
subst 2948 2949 2865 2955 2962
refl 2909
law 2964
subst 2947 2907 2865 2963 2965
subst 2913 2914 2867 2945 2966
* 2862 1
+ 63 472
= 2968 2969
* 139 1
+ 200 52
= 2971 2972
all 2973
spec 73 5 392
spec 2974 239 2975
spec 2970 416 2976
subst 2864 2909 2867 2967 2977
subst 2864 2867 2855 2906 2978
* 2860 106
* 2862 1666
= 2981 2968
refl 2980
law 2983
subst 2982 106 416 2269 2984
* 1 1666
= 2857 2986
spec 1386 5 1387
refl 2856
law 2989
subst 2987 1837 2860 2988 2990
subst 2859 2980 2861 2985 2991
subst 2859 2861 2855 2979 2992
subst 2858 2856 2855 2993 2990
+ 2851 869
+ 57 2995
+ 2852 2996
+ 1012 2827
+ 434 2998
+ 2869 2999
= 3000 1
+ 2852 2995
+ 57 3002
+ 2869 2998
+ 434 3004
= 3005 2877
= 3004 1
+ 2852 869
+ 2851 3008
+ 2869 2827
+ 1012 3010
= 3011 2879
+ 2869 1
+ 1 2869
= 3013 3014
spec 15 2852 392
spec 3015 869 3016
refl 3009
law 3018
subst 3012 3008 2853 3017 3019
+ 2869 2879
+ 1012 3013
= 3021 3022
* 239 657
+ 3024 8
+ 3024 1
+ 5 3026
= 3025 3027
all 3028
spec 34 2852 392
spec 3029 2851 3030
spec 3023 869 3031
subst 3007 3009 2854 3020 3032
refl 3003
law 3034
subst 3006 3002 2854 3033 3035
+ 2869 2877
+ 434 3013
= 3037 3038
spec 3029 57 3030
spec 3039 2995 3040
subst 3001 3003 2855 3036 3041
* 1837 1
+ 869 3043
+ 2852 3044
+ 2869 2841
= 3046 3013
= 2841 1
+ 57 2851
+ 869 3049
+ 434 1012
+ 2827 3051
= 3052 1
+ 869 2851
+ 57 3054
+ 2827 1012
+ 434 3056
= 3057 2877
= 2881 2951
spec 15 869 392
spec 3059 2851 3060
refl 3055
law 3062
subst 3058 3054 2995 3061 3063
+ 2827 2877
= 3065 2896
spec 2888 57 2889
spec 3066 2851 3067
subst 3053 3055 2996 3064 3068
= 2841 2881
= 2840 1
* 2860 1
* 2862 5
= 3073 1
+ 52 242
+ 62 470
= 3076 1
+ 57 242
+ 434 470
= 3079 2877
refl 3078
law 3081
subst 3080 242 2851 2932 3082
= 3076 2098
refl 3075
law 3085
subst 3084 52 57 424 3086
subst 3077 3078 3049 3083 3087
spec 2970 1 2976
subst 3074 3075 3049 3088 3089
= 2840 57
refl 3043
law 3092
subst 3091 1837 2860 2988 3093
subst 3071 3072 3049 3090 3094
refl 3044
law 3096
subst 3070 3043 3049 3095 3097
subst 3048 3050 2996 3069 3098
refl 3045
law 3100
subst 3047 3044 2996 3099 3101
+ 1 2841
= 2842 3103
+ 2811 3044
refl 3105
law 3106
subst 3104 2811 2852 2926 3107
subst 2850 3045 2997 3102 3108
subst 2850 2997 2855 3042 3109
subst 2850 2855 2856 2994 3110
subst 2844 106 17 2849 3111
subst 2830 1837 120 2839 3112
mp 2825 2826 3113
intro 3114
mp 2822 392 3115
intro 3116
gen 3117
mp 109 392 3118
intro 3119
dne 3120
mp 2816 392 3121
intro 3122
gen 3123
mp 124 392 3124
intro 3125
dne 3126
intro 3127
intro 3128
gen 3129
gen 3130
gen 3131
gen 3132
mp 138 2810 3133
intro 3134
= 121 17
imp 3136 82
all 3137
imp 3138 82
= 1002 105
imp 3140 82
all 3141
imp 3142 82
+ 120 8
= 3144 17
spec 3141 8 392
+ 239 18
= 3147 1
= 3147 13
= 1 120
= 1 2732
refl 1666
law 3152
subst 3151 1666 105 392 3153
refl 105
law 3155
subst 3150 105 1666 3154 3156
+ 1 2774
+ 2732 5
= 1 3159
= 3159 1
+ 17 239
+ 3162 5
= 3163 1
+ 5 862
spec 32 120 2750
+ 17 1837
= 3167 25
spec 1004 1 1005
refl 2784
law 3170
subst 3168 121 862 3169 3171
+ 3162 1
+ 17 1002
= 3173 3174
spec 2761 120 2762
spec 3175 1 3176
subst 3164 2784 3165 3172 3177
subst 3164 3165 3158 3166 3178
= 3159 13
spec 1004 5 1005
refl 1826
law 3182
subst 3180 1666 2774 3181 3183
subst 3161 2783 3158 3179 3184
subst 3160 1826 3158 3185 3183
+ 120 13
+ 239 1746
= 3188 1
+ 1 1666
+ 5 2732
= 3191 8
refl 3190
law 3193
subst 3192 1666 2774 3181 3194
spec 1274 1 1275
spec 2278 5 3196
subst 3189 3190 3158 3195 3197
= 3147 1002
refl 3144
law 3200
subst 3199 8 13 1782 3201
subst 3148 3187 3158 3198 3202
subst 3148 3158 1826 3186 3203
subst 3149 1666 105 3157 3204
subst 3148 106 17 2849 3205
mp 3145 3146 3206
intro 3207
mp 3143 392 3208
intro 3209
gen 3210
mp 109 392 3211
intro 3212
dne 3213
mp 3139 392 3214
intro 3215
gen 3216
mp 109 392 3217
intro 3218
dne 3219
intro 3220
intro 3221
gen 3222
gen 3223
gen 3224
mp 119 3135 3225
intro 3226
= 771 1
spec 99 0 392
= 2376 1
subst 3230 5 1 392 773
mp 3228 3229 3231
intro 3232
intro 3233
gen 3234
gen 3235
mp 104 3227 3236
intro 3237
spec 93 1 392
spec 3 1 392
mp 3 3239 3240
intro 3241
gen 3242
mp 96 3238 3243
intro 3244
= 2292 1
spec 88 0 392
mp 3246 3247 2297
intro 3248
gen 3249
mp 91 3245 3250
intro 3251
* 1 0
= 3253 0
spec 83 0 392
mul0 1
law 3256
mp 3254 3255 3257
intro 3258
gen 3259
mp 86 3252 3260
intro 3261
* 62 166
* 5 166
* 17 3264
= 3263 3265
imp 77 3266
all 3267
* 52 0
* 5 3253
= 3269 3270
ind 77
* 62 0
= 3273 1
= 0 1
= 397 63
= 1 405
refl 3253
law 3278
subst 3277 3253 0 3257 3279
refl 405
law 3281
subst 3276 0 3253 3280 3282
= 1 397
subst 3284 405 0 440 3282
subst 3275 405 3270 3283 3285
mul0 52
law 3287
subst 3274 0 3270 3286 3288
mp 3271 3272 3289
* 342 6
= 3291 1
+ 75 62
* 342 5
+ 3294 342
= 3295 1
+ 76 62
* 105 62
+ 3298 342
= 3299 1
+ 52 5
* 17 3301
+ 62 17
* 105 3303
= 3304 200
* 17 6
= 1 3306
mulS 5 1
law 3308
refl 3264
law 3310
subst 3307 3264 3301 3309 3311
refl 3302
law 3313
subst 3305 3301 3264 3312 3314
= 1 3304
+ 62 1
* 105 3317
+ 3298 200
= 3318 3319
* 120 8
+ 273 275
= 3321 3322
all 3323
spec 67 17 392
spec 3324 52 3325
spec 3320 5 3326
subst 3316 3302 3297 3327 3314
subst 3300 3302 3265 3315 3328
+ 1 342
= 3295 3330
refl 3293
law 3332
subst 3331 75 76 392 3333
subst 3296 3297 3265 3329 3334
mulS 62 1
law 3336
subst 3292 3293 3265 3335 3337
intro 3338
gen 3339
mp 3268 3290 3340
gen 3341
gen 3342
mp 80 3262 3343
intro 3344
* 1792 5
= 3346 1
* 1 18
* 5 1792
= 3349 1
+ 421 57
+ 869 434
= 3352 1
+ 63 57
+ 128 434
+ 128 1
= 3355 3356
spec 59 1 392
spec 58 5 3358
refl 3354
law 3360
subst 3357 57 52 3359 3361
+ 1 434
= 3352 3363
spec 58 17 3358
refl 3351
law 3366
subst 3364 421 63 3365 3367
subst 3353 3354 70 3362 3368
* 5 106
+ 869 52
= 3370 3371
spec 67 1 392
spec 66 17 3373
spec 3372 5 3374
subst 3350 3351 70 3369 3375
* 1792 1
* 1 1792
= 3377 3378
spec 59 18 392
spec 3379 1 3380
subst 3347 3348 70 3376 3381
gen 3382
gen 3383
gen 3384
mp 74 3345 3385
intro 3386
* 17 2522
* 17 166
+ 62 3389
= 3388 3390
imp 65 3391
all 3392
* 5 2292
+ 52 405
= 3394 3395
ind 65
* 17 771
= 3398 1
= 62 1
+ 52 0
+ 62 0
= 3402 3317
refl 3401
law 3404
subst 3403 0 405 3285 3405
= 1 3402
add0 52
law 3408
subst 3407 3401 52 3409 3405
subst 3400 3401 3395 3406 3410
= 3398 63
refl 3394
law 3413
subst 3412 2292 1 2297 3414
subst 3399 52 3395 3411 3415
mp 3396 3397 3416
* 105 2536
= 3418 1
* 17 9
s 18
* 105 3421
= 3422 1
+ 61 17
* 105 18
+ 3425 105
= 3426 1
+ 64 17
+ 342 128
+ 3429 105
= 3430 1
+ 63 17
+ 62 3432
+ 128 105
+ 342 3434
+ 342 1
= 3435 3436
* 105 6
= 1 3438
mulS 17 1
law 3440
refl 3389
law 3442
subst 3439 3389 3432 3441 3443
refl 3433
law 3445
subst 3437 3432 3389 3444 3446
+ 3429 1
+ 342 3356
= 3448 3449
+ 353 5
+ 3451 1
+ 353 8
= 3452 3453
all 3454
spec 23 62 392
spec 3455 63 3456
spec 3450 17 3457
subst 3431 3433 3390 3447 3458
= 3426 416
refl 3424
law 3461
subst 3460 61 64 392 3462
subst 3427 3428 3390 3459 3463
mulS 17 8
law 3465
subst 3423 3424 3390 3464 3466
= 3418 200
addS 5 1
law 3469
refl 3388
law 3471
subst 3468 2522 9 3470 3472
subst 3419 3420 3390 3467 3473
intro 3474
gen 3475
mp 3393 3417 3476
gen 3477
gen 3478
mp 68 3387 3479
intro 3480
* 166 5
= 3264 3482
imp 58 3483
all 3484
= 3253 48
ind 58
= 405 1
* 0 5
= 1 3489
spec 49 1 392
refl 48
law 3492
subst 3490 48 0 3491 3493
subst 3488 0 48 3494 3257
mp 3486 3487 3495
= 3306 1
= 3303 1
+ 57 5
* 6 17
= 1 3500
spec 55 1 392
spec 54 5 3502
refl 3482
law 3504
subst 3501 3482 3499 3503 3505
= 3303 42
refl 3301
law 3508
subst 3507 52 57 392 3509
subst 3498 3499 3482 3506 3510
subst 3497 3301 3482 3511 3309
intro 3512
gen 3513
mp 3485 3496 3514
gen 3515
mp 60 3481 3516
intro 3517
* 6 166
+ 3264 166
= 3519 3520
imp 54 3521
all 3522
* 166 0
+ 3253 0
= 3524 3525
ind 54
* 6 0
= 3528 1
+ 405 0
= 1 3530
add0 3253
law 3532
refl 3525
law 3534
subst 3531 3525 3253 3533 3535
subst 3275 3253 3525 3536 3280
mul0 166
law 3538
subst 3529 0 3525 3537 3539
mp 3526 3527 3540
* 149 6
= 3542 1
+ 51 6
* 149 5
+ 3545 149
= 3546 1
+ 53 6
+ 62 5
+ 3549 149
= 3550 1
+ 53 5
s 3552
+ 3549 17
s 3554
= 3555 1
+ 3301 1
s 3557
+ 3303 5
s 3559
= 3560 1
+ 3301 166
+ 3303 6
= 3563 2524
refl 3562
law 3565
subst 3564 3301 3264 3312 3566
= 1 3563
addS 3301 1
law 3569
subst 3568 3562 3558 3570 3566
subst 3561 3562 3520 3567 3571
= 3555 166
+ 3549 1
+ 3317 5
= 3574 3575
+ 342 5
+ 3577 1
+ 3436 5
= 3578 3579
all 3580
spec 29 52 392
spec 3581 1 3582
spec 3576 5 3583
refl 3553
law 3585
subst 3573 3552 3557 3584 3586
subst 3556 3558 3520 3572 3587
addS 53 5
law 3589
subst 3551 3553 3520 3588 3590
= 3546 2528
refl 3544
law 3593
subst 3592 51 53 392 3594
subst 3547 3548 3520 3591 3595
mulS 6 1
law 3597
subst 3543 3544 3520 3596 3598
intro 3599
gen 3600
mp 3523 3541 3601
gen 3602
mp 56 3518 3603
intro 3604
* 0 166
= 3606 0
imp 49 3607
all 3608
* 0 0
= 3610 0
ind 49
mul0 0
law 3613
mp 3611 3612 3614
* 0 6
= 3616 1
+ 48 0
+ 3489 0
= 3619 1
add0 48
law 3621
subst 3620 48 0 392 3622
mulS 0 1
law 3624
subst 3617 3618 0 3623 3625
intro 3626
gen 3627
mp 3609 3615 3628
mp 50 3605 3629
intro 3630
= 106 25
= 105 17
imp 3632 3633
= 121 8
= 120 5
imp 3635 3636
all 3637
spec 40 17 392
spec 3638 5 3639
spec 3634 1 3640
= 139 1
= 1282 1
spec 14 5 2287
subst 3643 13 8 3644 392
subst 3642 42 8 3645 1317
mp 36 3641 3646
intro 3647
gen 3648
gen 3649
gen 3650
mp 47 3631 3651
intro 3652
+ 17 166
= 3654 2522
imp 3655 37
imp 38 3656
all 3657
= 771 2292
imp 3659 97
ind 38
subst 3230 2292 1 2297 392
subst 748 771 1 3662 2543
intro 3663
mp 3660 3661 3664
= 2630 9
inj 25 8
law 3667
+ 105 6
= 3669 1
subst 3670 2522 9 3470 392
= 1 3669
addS 17 1
law 3673
refl 3654
law 3675
subst 3672 3654 2630 3674 3676
subst 2633 3654 9 3671 3677
mp 3666 3668 3678
mp 36 392 3679
intro 3680
intro 3681
gen 3682
mp 3658 3665 3683
gen 3684
gen 3685
mp 41 3653 3686
intro 3687
+ 105 18
= 3689 1
+ 1792 5
= 3691 1
+ 1746 1
+ 1892 1
+ 17 106
= 3694 3695
spec 2761 17 2762
spec 3696 1 3697
= 3691 13
spec 417 5 418
refl 19
law 3701
subst 3699 18 1746 3700 3702
subst 3692 3693 31 3698 3703
= 1 3691
+ 1792 1
+ 105 25
= 3706 3707
= 1826 3144
all 3709
spec 23 17 392
spec 3710 5 3711
spec 3708 1 3712
subst 3705 19 20 3713 3702
subst 3690 19 31 3704 3714
gen 3715
gen 3716
gen 3717
mp 35 3688 3718
intro 3719
+ 17 13
+ 139 17
= 1 3722
spec 3710 1 3711
spec 2760 5 3724
refl 26
law 3726
subst 3723 26 3721 3725 3727
= 3689 106
refl 20
law 3730
subst 3729 8 13 1782 3731
subst 3690 3721 26 3728 3732
subst 3692 20 26 3733 3713
gen 3734
gen 3735
gen 3736
mp 30 3720 3737
intro 3738
+ 18 166
+ 17 2522
= 3740 3741
imp 21 3742
all 3743
+ 8 0
+ 5 2292
= 3745 3746
ind 21
+ 18 0
= 3749 1
= 18 25
= 1 771
refl 2292
law 3753
subst 3752 2292 1 2297 3754
refl 8
law 3756
subst 3751 1 2292 3755 3757
add0 8
law 3759
subst 3750 8 3746 3758 3760
mp 3747 3748 3761
+ 1792 6
= 3763 1
s 19
s 3691
= 3766 1
s 20
s 3689
= 3769 1
+ 17 9
+ 105 3421
= 3772 106
= 1 2536
subst 3774 2522 9 3470 2599
refl 3771
law 3776
subst 3773 9 2522 3775 3777
= 1 3772
addS 17 8
law 3780
subst 3779 3771 3768 3781 3777
subst 3770 3771 3741 3778 3782
= 3766 166
refl 3765
law 3785
subst 3784 19 20 392 3786
subst 3767 3768 3741 3783 3787
addS 18 1
law 3789
subst 3764 3765 3741 3788 3790
intro 3791
gen 3792
mp 3744 3762 3793
gen 3794
gen 3795
mp 24 3739 3796
intro 3797
+ 166 5
= 2522 3799
imp 14 3800
all 3801
= 2292 2
ind 14
= 1 1827
refl 2
law 3806
subst 3805 2 1 3240 3807
subst 3228 1 2 3808 2297
mp 3803 3804 3809
= 3421 1
s 13
+ 6 17
= 1 3813
spec 11 1 392
spec 10 5 3815
refl 3799
law 3817
subst 3814 3799 3812 3816 3818
= 3421 166
refl 9
law 3821
subst 3820 8 13 392 3822
subst 3811 3812 3799 3819 3823
subst 2537 9 3799 3824 3470
intro 3825
gen 3826
mp 3802 3810 3827
gen 3828
mp 16 3798 3829
intro 3830
+ 6 166
s 2522
= 3832 3833
imp 10 3834
all 3835
+ 166 0
= 3837 2293
ind 10
+ 6 0
= 3840 1
subst 2486 1 2292 3755 2511
add0 166
law 3843
subst 3841 166 2293 3842 3844
mp 3838 3839 3845
+ 149 6
= 3847 1
s 7
s 2538
= 3850 1
s 9
s 3421
= 3853 166
refl 3852
law 3855
subst 3854 9 2522 3775 3856
= 3850 166
refl 3849
law 3859
subst 3858 7 9 392 3860
subst 3851 3852 3833 3857 3861
addS 6 1
law 3863
subst 3848 3849 3833 3862 3864
intro 3865
gen 3866
mp 3836 3846 3867
gen 3868
mp 12 3831 3869
intro 3870
+ 0 166
= 3872 166
imp 3 3873
all 3874
+ 0 0
= 3876 0
ind 3
add0 0
law 3879
mp 3877 3878 3880
+ 0 6
= 3882 1
s 2
s 1827
= 3885 166
refl 3884
law 3887
subst 3886 2 1 392 3888
addS 0 1
law 3890
subst 3883 3884 166 3889 3891
intro 3892
gen 3893
mp 3875 3881 3894
mp 4 3871 3895"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = ((n1 * n2) + n0)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = ((n1 * n2) + n0)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = ((n1 * n2) + n0))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = ((n1 * n2) + n0))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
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
