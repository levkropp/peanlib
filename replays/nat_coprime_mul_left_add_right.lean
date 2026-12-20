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
v n2
* 3 9
v n3
+ 10 11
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
= 2 11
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
+ 126 105
+ 356 292
= 357 304
imp 358 82
all 359
imp 360 82
imp 361 82
all 362
imp 363 82
* 258 105
+ 365 120
+ 366 259
= 367 271
imp 368 82
all 369
imp 370 82
imp 371 82
all 372
imp 373 82
= 52 258
imp 375 82
all 376
imp 377 82
= 52 366
imp 379 82
all 380
imp 381 82
imp 382 203
imp 378 383
all 384
imp 378 204
all 386
imp 385 387
imp 387 385
imp 389 82
imp 388 390
imp 391 82
imp 374 392
v n6
* 394 5
+ 105 395
* 394 1
+ 17 397
= 396 398
imp 399 82
all 400
imp 401 82
imp 402 82
all 403
imp 404 82
= 52 394
imp 406 82
all 407
imp 408 82
imp 409 207
all 410
imp 409 204
all 412
imp 411 413
imp 413 411
imp 415 82
imp 414 416
imp 417 82
imp 405 418
all 419
+ 63 5
hyp
spec 354 17 422
spec 420 421 423
spec 393 5 424
+ 128 17
* 105 0
+ 426 427
+ 17 219
= 428 429
imp 430 82
all 431
imp 432 82
spec 362 0 422
* 17 0
+ 421 435
+ 5 63
= 436 437
spec 431 1 422
= 428 1
* 1 17
+ 441 5
= 1 242
= 242 1
+ 5 441
= 25 42
spec 15 5 422
spec 446 441 447
= 242 25
* 1 105
= 219 450
spec 59 17 422
spec 451 1 452
refl 437
law 454
subst 449 63 441 453 455
subst 444 445 442 448 456
subst 443 437 442 457 455
+ 442 0
add0 442
law 460
+ 442 435
* 5 105
+ 463 17
+ 464 427
+ 464 1
= 465 466
mul0 17
law 468
refl 462
law 470
subst 467 435 0 469 471
+ 1 427
= 428 473
= 426 42
refl 421
law 476
subst 475 63 441 453 477
refl 436
law 479
subst 474 421 442 478 480
subst 440 462 459 472 481
subst 440 459 442 461 482
subst 440 442 437 458 483
mp 438 439 484
intro 485
mp 433 434 486
intro 487
mp 364 425 488
gen 489
gen 490
gen 491
intro 492
spec 211 1 422
spec 210 17 494
imp 378 203
imp 332 496
all 497
imp 201 496
all 499
imp 498 500
imp 285 501
imp 409 203
imp 197 503
all 504
imp 201 503
all 506
imp 505 507
imp 405 508
all 509
spec 341 17 422
spec 510 5 511
spec 502 1 512
mp 302 513 422
imp 387 500
spec 211 17 422
spec 515 5 516
mp 344 517 422
mp 335 514 518
mp 337 495 519
intro 520
mp 347 422 521
imp 346 337
spec 211 5 422
spec 523 17 524
imp 197 496
all 526
imp 527 500
imp 278 528
spec 510 1 511
spec 529 5 530
+ 17 259
+ 120 261
= 532 533
imp 534 82
all 535
imp 536 82
imp 537 82
all 538
imp 539 82
imp 285 540
+ 17 395
+ 105 397
= 542 543
imp 544 82
all 545
imp 546 82
imp 547 82
all 548
imp 549 82
imp 405 550
all 551
spec 314 17 422
spec 552 5 553
spec 541 1 554
mp 302 555 422
mp 311 531 556
spec 515 1 516
mp 346 558 422
mp 337 557 559
mp 335 525 560
intro 561
mp 348 522 562
intro 563
intro 564
gen 565
gen 566
gen 567
mp 355 493 568
intro 569
spec 497 1 422
+ 120 62
+ 0 63
= 572 573
imp 574 82
all 575
imp 576 82
imp 577 82
all 578
imp 579 82
spec 256 1 422
spec 255 17 581
+ 105 62
= 583 573
imp 584 82
all 585
imp 586 82
imp 587 82
all 588
imp 589 82
+ 105 63
= 572 591
imp 592 82
all 593
imp 594 82
imp 595 82
all 596
imp 597 82
+ 258 128
+ 120 219
= 599 600
imp 601 82
all 602
imp 603 82
imp 604 82
all 605
imp 606 82
+ 120 128
= 608 429
imp 609 82
all 610
imp 611 82
imp 612 82
all 613
imp 614 82
= 599 429
imp 616 82
all 617
imp 618 82
imp 619 82
all 620
imp 621 82
imp 615 622
imp 607 623
+ 394 292
= 625 304
imp 626 82
all 627
imp 628 82
imp 629 82
all 630
imp 631 82
= 625 295
imp 633 82
all 634
imp 635 82
imp 636 82
all 637
imp 638 82
imp 302 639
imp 632 640
all 641
spec 290 1 422
spec 289 17 643
spec 642 5 644
spec 624 0 645
+ 120 63
= 583 647
imp 648 82
all 649
imp 650 82
imp 651 82
all 652
imp 653 82
= 242 600
imp 655 82
all 656
imp 657 82
imp 658 82
all 659
imp 660 82
imp 615 661
spec 314 1 422
spec 313 5 663
spec 662 17 664
= 270 533
imp 666 82
all 667
imp 668 82
imp 669 82
all 670
imp 671 82
= 63 258
imp 673 82
all 674
imp 675 82
+ 120 395
= 677 398
imp 678 82
all 679
imp 680 82
imp 681 82
all 682
imp 683 82
imp 684 615
imp 676 685
= 219 394
imp 687 82
all 688
imp 689 82
v n7
* 691 5
+ 105 692
* 691 1
+ 17 694
= 693 695
imp 696 82
all 697
imp 698 82
imp 699 82
all 700
imp 701 82
imp 702 302
imp 690 703
all 704
spec 324 1 422
spec 323 105 706
spec 705 5 707
spec 686 17 708
mp 332 709 422
+ 258 395
= 711 398
imp 712 82
all 713
imp 714 82
imp 715 82
all 716
imp 717 82
+ 258 397
= 542 719
imp 720 82
all 721
imp 722 82
imp 723 82
all 724
imp 725 82
imp 718 726
+ 17 692
+ 105 694
= 728 729
imp 730 82
all 731
imp 732 82
imp 733 82
all 734
imp 735 82
imp 702 736
all 737
spec 314 105 422
spec 738 17 739
spec 727 5 740
mp 269 741 422
mp 672 710 742
mp 654 665 743
mp 598 646 744
spec 327 1 422
spec 326 5 746
mp 201 747 422
mp 590 745 748
mp 580 582 749
mp 197 571 750
mp 332 751 422
intro 752
intro 753
gen 754
intro 755
intro 756
gen 757
gen 758
gen 759
mp 342 570 760
intro 761
+ 0 294
= 293 763
imp 764 82
all 765
imp 766 82
imp 767 82
all 768
imp 769 82
+ 17 427
= 771 243
imp 772 82
all 773
imp 774 82
spec 768 0 422
+ 5 435
= 777 573
spec 773 1 422
= 771 1
= 17 1
= 128 1
+ 0 128
= 1 783
= 783 1
+ 0 441
spec 3 441 422
= 783 2
refl 573
law 789
subst 788 63 441 453 790
subst 785 786 441 787 791
subst 784 573 441 792 790
subst 782 441 573 793 453
= 1 128
refl 63
law 796
subst 795 63 5 422 797
subst 781 63 573 794 798
+ 5 0
add0 5
law 801
= 771 25
refl 777
law 804
subst 803 435 0 469 805
subst 780 800 5 802 806
subst 780 5 573 799 807
mp 778 779 808
intro 809
mp 775 776 810
intro 811
mp 770 422 812
intro 813
gen 814
mp 253 422 815
intro 816
dne 817
intro 818
gen 819
gen 820
mp 328 762 821
intro 822
= 677 543
imp 824 82
all 825
imp 826 82
imp 827 82
all 828
imp 829 82
+ 258 692
+ 120 694
= 831 832
imp 833 82
all 834
imp 835 82
imp 836 82
all 837
imp 838 82
v n8
* 840 5
+ 394 841
* 840 1
+ 258 843
= 842 844
imp 845 82
all 846
imp 847 82
imp 848 82
all 849
imp 850 82
* 105 17
* 691 852
+ 258 853
= 854 832
imp 855 82
all 856
imp 857 82
spec 849 62 422
* 394 62
+ 120 860
* 394 63
+ 105 862
= 861 863
spec 856 63 422
= 854 1
* 394 17
* 867 5
+ 120 868
* 691 105
* 870 17
+ 258 871
= 872 1
+ 258 867
= 874 1
= 677 1
* 867 1
+ 105 877
* 870 5
+ 120 879
= 880 1
* 17 394
* 1 882
+ 883 105
* 691 128
+ 120 885
= 1 886
= 886 1
+ 105 883
+ 1 120
= 121 890
spec 15 105 422
spec 891 883 892
= 886 121
= 885 1
* 394 441
* 691 463
= 897 1
* 1 867
* 5 870
= 900 52
* 1 691
= 694 902
spec 59 394 422
spec 903 17 904
refl 899
law 906
subst 901 867 882 905 907
* 1 394
* 909 17
* 5 691
* 911 1
* 5 694
= 912 913
spec 79 1 422
spec 78 394 915
spec 914 17 916
* 397 17
* 692 105
= 919 450
spec 903 1 904
refl 918
law 922
subst 920 397 909 921 923
= 1 919
* 692 1
* 691 52
= 926 927
* 841 1
* 840 52
= 929 930
all 931
spec 79 394 422
spec 932 1 933
spec 928 17 934
subst 925 918 896 935 923
subst 898 918 910 924 936
subst 898 910 899 917 937
subst 898 899 883 908 938
= 885 694
refl 862
law 941
subst 940 63 441 453 942
subst 895 896 883 939 943
refl 863
law 945
subst 894 862 883 944 946
subst 888 889 884 893 947
subst 887 863 884 948 946
= 880 121
= 879 1
* 882 1
* 105 691
* 953 5
= 954 1
* 17 909
* 105 911
= 957 1
* 441 394
* 463 1
* 5 219
= 960 961
spec 78 17 915
spec 962 394 963
* 63 394
* 128 691
= 966 902
refl 965
law 968
subst 967 63 441 453 969
= 1 966
* 128 1
* 105 52
= 972 973
* 292 1
* 120 52
= 975 976
all 977
spec 79 17 422
spec 978 1 979
spec 974 394 980
subst 971 965 956 981 969
subst 958 965 959 970 982
subst 958 959 883 964 983
* 17 397
* 105 692
= 986 219
refl 985
law 988
subst 987 397 909 921 989
* 953 1
* 105 694
= 991 992
spec 978 394 979
spec 993 1 994
subst 955 985 956 990 995
subst 955 956 883 984 996
= 879 57
refl 877
law 999
subst 998 867 882 905 1000
subst 951 952 883 997 1001
refl 878
law 1003
subst 950 877 883 1002 1004
subst 881 889 884 893 1005
subst 881 884 863 949 1006
+ 120 57
= 677 1008
= 1 870
refl 867
law 1011
subst 1010 867 258 422 1012
refl 262
law 1014
subst 1009 258 867 1013 1015
subst 876 878 863 1007 1016
subst 875 262 863 1017 422
+ 258 441
= 872 1019
refl 869
law 1021
subst 1020 867 258 422 1022
subst 873 260 863 1018 1023
* 5 882
+ 1025 120
= 1 872
+ 120 1025
+ 258 1
+ 1 258
= 1029 1030
spec 15 120 422
spec 1031 1025 1032
= 872 1029
= 871 1
* 882 5
* 953 17
= 1037 1
* 5 394
* 17 1039
* 17 691
* 105 1041
= 1042 1
* 5 17
* 1044 394
* 17 105
* 1046 1
* 17 219
= 1047 1048
all 974
spec 79 5 422
spec 1050 17 1051
spec 1049 394 1052
* 62 394
* 852 691
= 1055 902
spec 451 5 452
refl 1054
law 1058
subst 1056 62 1044 1057 1059
= 1 1055
* 852 1
* 105 63
= 1062 1063
spec 978 5 979
spec 1064 394 1065
subst 1061 1054 1040 1066 1059
subst 1043 1054 1045 1060 1067
subst 1043 1045 1025 1053 1068
* 17 395
* 691 17
* 105 1071
= 1072 219
spec 903 5 904
refl 1070
law 1075
subst 1073 395 1039 1074 1076
spec 993 5 994
subst 1038 1070 1040 1077 1078
subst 1038 1040 1025 1069 1079
= 871 441
refl 868
law 1082
subst 1081 867 882 905 1083
subst 1035 1036 1025 1080 1084
subst 1034 868 1025 1085 1022
subst 873 1028 1026 1033 1086
subst 1027 869 1026 1087 1022
= 854 1029
= 853 1
* 394 1044
* 691 1046
= 1092 1
* 5 867
* 17 870
= 1095 63
refl 1094
law 1097
subst 1096 867 882 905 1098
* 1039 17
* 1041 1
* 17 694
= 1101 1102
spec 1050 394 1051
spec 1103 17 1104
* 395 17
* 1071 105
= 1107 450
refl 1106
law 1109
subst 1108 395 1039 1074 1110
= 1 1107
* 1071 1
* 691 63
= 1113 1114
spec 932 5 933
spec 1115 17 1116
subst 1112 1106 1091 1117 1110
subst 1093 1106 1100 1111 1118
subst 1093 1100 1094 1105 1119
subst 1093 1094 1025 1099 1120
= 853 694
refl 860
law 1123
subst 1122 62 1044 1057 1124
subst 1090 1091 1025 1121 1125
refl 861
law 1127
subst 1089 860 1025 1126 1128
subst 866 1028 1026 1033 1129
subst 866 1026 869 1088 1130
subst 866 869 863 1024 1131
mp 864 865 1132
intro 1133
mp 858 859 1134
intro 1135
mp 851 422 1136
intro 1137
gen 1138
mp 265 422 1139
intro 1140
dne 1141
mp 839 422 1142
intro 1143
gen 1144
mp 268 422 1145
intro 1146
dne 1147
mp 830 422 1148
intro 1149
gen 1150
mp 318 422 1151
intro 1152
dne 1153
intro 1154
intro 1155
gen 1156
gen 1157
gen 1158
gen 1159
mp 325 823 1160
intro 1161
= 677 719
imp 1163 82
all 1164
imp 1165 82
imp 1166 82
all 1167
imp 1168 82
spec 1167 1 422
= 295 293
spec 667 5 422
* 258 17
+ 120 1173
= 1 1174
refl 293
law 1176
subst 1175 293 295 422 1177
mp 1171 1172 1178
intro 1179
mp 669 1170 1180
intro 1181
mp 1169 422 1182
intro 1183
gen 1184
mp 298 422 1185
intro 1186
dne 1187
mp 672 422 1188
intro 1189
gen 1190
mp 301 422 1191
intro 1192
dne 1193
intro 1194
gen 1195
gen 1196
gen 1197
mp 315 1162 1198
intro 1199
= 711 543
imp 1201 82
all 1202
imp 1203 82
imp 1204 82
all 1205
imp 1206 82
+ 394 692
= 1208 832
imp 1209 82
all 1210
imp 1211 82
imp 1212 82
all 1213
imp 1214 82
+ 691 841
= 1216 844
imp 1217 82
all 1218
imp 1219 82
imp 1220 82
all 1221
imp 1222 82
v n9
* 1224 5
+ 840 1225
* 1224 1
+ 394 1227
= 1226 1228
imp 1229 82
all 1230
imp 1231 82
imp 1232 82
all 1233
imp 1234 82
+ 120 17
* 840 1236
+ 691 1237
= 1238 844
imp 1239 82
all 1240
imp 1241 82
spec 1233 139 422
* 691 139
+ 394 1244
* 691 25
+ 120 1246
= 1245 1247
spec 1240 25 422
= 1238 1
+ 394 870
+ 1251 692
* 840 120
+ 691 1253
* 840 17
+ 1254 1255
= 1256 1
+ 258 1071
+ 1258 692
* 840 105
+ 394 1260
+ 1261 1255
= 1262 1
+ 831 1071
+ 394 1255
+ 1265 1260
= 1266 1
+ 832 1071
+ 258 841
+ 1269 1260
= 1270 1
+ 1041 120
+ 902 1272
* 840 139
+ 258 1274
= 1 1275
= 1275 1
+ 902 1041
+ 120 1278
* 5 840
* 105 840
+ 1280 1281
+ 258 1282
= 1283 1
+ 120 1041
+ 902 1285
+ 258 1281
+ 1280 1287
+ 1280 1
= 1288 1289
spec 1031 1041 1032
refl 1286
law 1292
subst 1290 1285 1272 1291 1293
+ 258 1289
+ 1280 1029
= 1295 1296
+ 394 8
+ 394 1
+ 5 1299
= 1298 1300
all 1301
spec 34 120 422
spec 1302 902 1303
spec 1297 1041 1304
subst 1284 1286 1273 1294 1305
= 1275 1029
= 1274 1
* 691 42
+ 5 105
* 840 1310
= 1311 1
+ 694 1071
+ 841 1260
= 1314 1
+ 902 1071
+ 1280 1260
= 1317 1289
* 1 840
= 843 1319
spec 59 691 422
spec 1320 17 1321
refl 1316
law 1323
subst 1318 1071 1041 1322 1324
+ 1 1260
= 1314 1326
spec 1320 1 1321
refl 1313
law 1329
subst 1327 694 902 1328 1330
subst 1315 1316 1278 1325 1331
* 840 8
+ 841 843
= 1333 1334
* 1224 8
+ 1225 1227
= 1336 1337
all 1338
spec 67 691 422
spec 1339 1 1340
spec 1335 17 1341
subst 1312 1313 1278 1332 1342
= 1274 843
+ 1 105
= 106 1345
spec 15 17 422
spec 1346 1 1347
refl 1246
law 1349
subst 1344 25 42 1348 1350
subst 1308 1309 1278 1343 1351
refl 1247
law 1353
subst 1307 1246 1278 1352 1354
subst 1277 1279 1273 1306 1355
subst 1276 1247 1273 1356 1354
+ 902 120
+ 1358 1041
+ 1280 258
+ 1360 1281
= 1361 1
+ 1360 1
= 1363 1296
* 17 1224
+ 1365 5
+ 1366 1
+ 1365 8
= 1367 1368
all 1369
spec 23 902 422
spec 1370 120 1371
spec 1364 1041 1372
subst 1362 1286 1273 1294 1373
+ 1358 1071
+ 1360 1260
= 1376 1363
refl 1375
law 1378
subst 1377 1071 1041 1322 1379
= 1270 1326
= 1269 1
+ 120 902
spec 1031 902 1032
= 1269 1029
refl 832
law 1386
subst 1385 694 902 1328 1387
subst 1382 1383 1358 1384 1388
refl 1268
law 1390
subst 1381 832 1358 1389 1391
subst 1271 1375 1359 1380 1392
subst 1271 1359 1273 1374 1393
subst 1271 1273 1247 1357 1394
= 1266 1326
refl 1264
law 1397
subst 1396 831 832 422 1398
subst 1267 1268 1247 1395 1399
+ 1041 258
+ 911 1401
= 1 1266
+ 911 258
+ 1404 1041
* 17 840
+ 1406 394
+ 1407 1281
= 1408 1
+ 258 1041
+ 911 1410
+ 394 1281
+ 1406 1412
+ 1406 1
= 1413 1414
+ 1 394
= 1299 1416
spec 15 258 422
spec 1417 1041 1418
refl 1411
law 1420
subst 1415 1410 1401 1419 1421
+ 1407 1
+ 1406 1299
= 1423 1424
* 105 1224
+ 1426 5
+ 1427 1
+ 1426 8
= 1428 1429
all 1430
spec 23 911 422
spec 1431 258 1432
spec 1425 1041 1433
subst 1409 1411 1402 1422 1434
+ 1404 1071
+ 1407 1260
= 1437 1423
refl 1436
law 1439
subst 1438 1071 1041 1322 1440
= 1265 1
+ 258 911
spec 1417 911 1418
= 1265 1299
spec 1320 5 1321
refl 831
law 1447
subst 1445 692 911 1446 1448
subst 1442 1443 1404 1444 1449
subst 1396 831 1404 1450 1398
subst 1267 1436 1405 1441 1451
subst 1267 1405 1402 1435 1452
subst 1403 1264 1402 1453 1398
+ 1401 911
+ 1281 394
+ 1456 1406
= 1457 1
+ 1041 1404
+ 1281 1414
+ 1281 1
+ 1406 1461
= 1460 1462
* 120 1224
+ 1464 8
+ 1464 1
+ 5 1466
= 1465 1467
all 1468
spec 34 1041 422
spec 1469 911 1470
spec 1463 258 1471
+ 1041 1443
+ 394 1406
+ 1281 1474
= 1475 1461
refl 1473
law 1477
subst 1476 1443 1404 1444 1478
+ 1456 1
+ 1281 1299
= 1480 1481
+ 1464 5
+ 1483 1
= 1484 1465
all 1485
spec 23 1041 422
spec 1486 258 1487
spec 1482 911 1488
subst 1458 1473 1459 1479 1489
subst 1458 1459 1402 1472 1490
+ 1401 692
+ 1456 1255
= 1493 1480
refl 1492
law 1495
subst 1494 692 911 1446 1496
+ 1 1255
= 1262 1498
= 1261 1
= 1261 1299
refl 1258
law 1502
subst 1501 1071 1041 1322 1503
subst 1500 1410 1401 1419 1504
refl 1259
law 1506
subst 1499 1258 1401 1505 1507
subst 1263 1492 1455 1497 1508
subst 1263 1455 1402 1491 1509
subst 1263 1402 1264 1454 1510
subst 1263 1264 1247 1400 1511
= 1256 1498
refl 1252
law 1514
subst 1513 1251 1258 422 1515
subst 1257 1259 1247 1512 1516
+ 953 394
+ 911 1518
= 1 1256
+ 1518 911
* 120 840
+ 1522 691
+ 1523 1406
= 1524 1
+ 911 394
+ 953 1526
+ 1522 1414
+ 1522 1
+ 1406 1529
= 1528 1530
* 258 1224
+ 1532 8
+ 1532 1
+ 5 1534
= 1533 1535
all 1536
spec 34 953 422
spec 1537 911 1538
spec 1531 394 1539
+ 394 911
+ 953 1541
+ 691 1406
+ 1522 1543
= 1544 1529
+ 691 1
+ 1 691
= 1546 1547
spec 15 394 422
spec 1548 911 1549
refl 1542
law 1551
subst 1545 1541 1526 1550 1552
+ 1523 1
+ 1522 1546
= 1554 1555
+ 1532 5
+ 1557 1
= 1558 1533
all 1559
spec 23 953 422
spec 1560 394 1561
spec 1556 911 1562
subst 1525 1542 1527 1553 1563
subst 1525 1527 1519 1540 1564
+ 1518 692
+ 1523 1255
= 1567 1554
refl 1566
law 1569
subst 1568 692 911 1446 1570
= 1254 1
+ 394 953
spec 1548 953 1549
= 1254 1546
spec 1320 105 1321
refl 1251
law 1577
subst 1575 870 953 1576 1578
subst 1572 1573 1518 1574 1579
subst 1513 1251 1518 1580 1515
subst 1257 1566 1521 1571 1581
subst 1257 1521 1519 1565 1582
subst 1520 1252 1519 1583 1515
+ 911 953
+ 394 1585
+ 1406 1522
+ 691 1587
= 1588 1
+ 911 1573
+ 691 1522
+ 1406 1591
= 1592 1414
refl 1590
law 1594
subst 1593 1573 1518 1574 1595
+ 691 1414
+ 1406 1546
= 1597 1598
+ 840 8
+ 840 1
+ 5 1601
= 1600 1602
all 1603
spec 34 394 422
spec 1604 911 1605
spec 1599 953 1606
subst 1589 1590 1519 1596 1607
= 1238 1546
= 1237 1
* 691 1310
+ 17 120
* 840 1612
= 1613 1
+ 692 870
+ 1255 1253
= 1616 1
+ 911 870
+ 1406 1253
= 1619 1414
refl 1618
law 1621
subst 1620 870 953 1576 1622
+ 1 1253
= 1616 1624
refl 1615
law 1626
subst 1625 692 911 1446 1627
subst 1617 1618 1585 1623 1628
* 840 25
+ 1255 843
= 1630 1631
spec 1339 5 1340
spec 1632 105 1633
subst 1614 1615 1585 1629 1634
= 1237 843
spec 891 5 892
refl 1244
law 1638
subst 1636 139 1310 1637 1639
subst 1610 1611 1585 1635 1640
refl 1245
law 1642
subst 1609 1244 1585 1641 1643
subst 1250 1586 1519 1608 1644
subst 1250 1519 1252 1584 1645
subst 1250 1252 1247 1517 1646
mp 1248 1249 1647
intro 1648
mp 1242 1243 1649
intro 1650
mp 1235 422 1651
intro 1652
gen 1653
mp 835 422 1654
intro 1655
dne 1656
mp 1223 422 1657
intro 1658
gen 1659
mp 838 422 1660
intro 1661
dne 1662
mp 1215 422 1663
intro 1664
gen 1665
mp 265 422 1666
intro 1667
dne 1668
mp 1207 422 1669
intro 1670
gen 1671
mp 268 422 1672
intro 1673
dne 1674
intro 1675
intro 1676
gen 1677
gen 1678
gen 1679
gen 1680
mp 291 1200 1681
intro 1682
+ 105 126
= 294 1684
imp 1685 82
all 1686
imp 1687 82
= 294 126
imp 1689 82
all 1690
imp 1691 82
= 261 5
imp 1693 82
all 1694
imp 1695 82
+ 120 5
= 261 1697
imp 1698 82
all 1699
imp 1700 82
= 261 120
imp 1702 82
all 1703
imp 1704 82
imp 1701 1705
imp 1696 1706
= 397 5
imp 1708 82
all 1709
imp 1710 82
= 397 18
imp 1712 82
all 1713
imp 1714 82
= 397 17
imp 1716 82
all 1717
imp 1718 82
imp 1715 1719
imp 1711 1720
all 1721
spec 240 105 422
spec 1722 17 1723
spec 1707 128 1724
= 128 128
spec 1690 5 422
refl 128
law 1728
mp 1726 1727 1729
intro 1730
mp 1692 1725 1731
= 219 242
spec 1686 1 422
= 292 1
= 1 1684
refl 242
law 1737
subst 1736 242 243 422 1738
+ 0 292
= 1 1740
= 1740 1
+ 0 450
spec 3 450 422
= 1740 2
* 1 120
= 294 1746
spec 59 105 422
spec 1747 1 1748
refl 243
law 1750
subst 1745 219 450 1749 1751
subst 1742 1743 450 1744 1752
subst 1741 243 450 1753 1751
subst 1735 450 243 1754 1749
subst 1735 243 242 1739 1755
mp 1733 1734 1756
intro 1757
mp 1688 1732 1758
mp 319 422 1759
intro 1760
gen 1761
mp 246 422 1762
intro 1763
dne 1764
mp 223 422 1765
intro 1766
gen 1767
mp 249 422 1768
intro 1769
dne 1770
intro 1771
gen 1772
gen 1773
mp 257 1683 1774
intro 1775
+ 5 17
= 219 1777
imp 1778 82
all 1779
imp 1780 82
= 294 17
imp 1782 82
all 1783
imp 1784 82
= 294 18
imp 1786 82
all 1787
imp 1788 82
= 294 5
imp 1790 82
all 1791
imp 1792 82
imp 1789 1793
imp 1785 1794
= 261 17
imp 1796 82
all 1797
imp 1798 82
= 261 18
imp 1800 82
all 1801
imp 1802 82
imp 1803 1696
imp 1799 1804
all 1805
spec 235 17 422
spec 1806 1 1807
spec 1795 5 1808
mp 231 1809 422
spec 446 1 447
subst 1793 8 13 1811 422
mp 1781 1810 1812
intro 1813
intro 1814
gen 1815
gen 1816
gen 1817
mp 241 1776 1818
intro 1819
+ 105 17
= 294 1821
imp 1822 82
all 1823
= 261 105
imp 1825 82
all 1826
imp 1827 82
+ 120 105
+ 1829 1
= 1830 120
imp 1831 82
all 1832
imp 1833 82
= 17 0
= 1 105
refl 17
law 1837
subst 1836 17 0 422 1838
spec 85 120 422
subst 1711 0 17 1839 1840
intro 1841
= 106 0
imp 1843 82
all 1844
imp 1845 82
spec 217 17 422
+ 105 120
+ 1848 1
+ 0 120
= 1849 1850
imp 1851 82
all 1852
imp 1853 82
+ 1697 1
+ 0 5
= 1855 1856
imp 1857 82
all 1858
imp 1859 82
= 121 0
imp 1861 82
all 1862
imp 1863 82
imp 1860 1864
+ 258 5
+ 1866 1
= 1867 18
imp 1868 82
all 1869
imp 1870 82
= 1029 17
imp 1872 82
all 1873
imp 1874 82
imp 1871 1875
all 1876
spec 147 17 422
spec 1877 0 1878
spec 1865 105 1879
= 1830 1850
imp 1881 82
all 1882
imp 1883 82
= 1849 1829
imp 1885 82
all 1886
imp 1887 82
+ 120 258
+ 1889 1
+ 258 120
= 1890 1891
imp 1892 82
all 1893
imp 1894 82
+ 1891 1
= 1896 5
imp 1897 82
all 1898
imp 1899 82
= 1890 5
imp 1901 82
all 1902
imp 1903 82
imp 1900 1904
imp 1895 1905
+ 0 105
+ 258 394
+ 1908 1
= 1909 17
imp 1910 82
all 1911
imp 1912 82
= 1909 5
imp 1914 82
all 1915
imp 1916 82
imp 101 1917
imp 1913 1918
all 1919
+ 17 105
spec 118 1921 422
spec 1920 1821 1922
spec 1906 1907 1923
= 1921 1821
= 1848 1
imp 1926 1904
spec 103 1921 422
spec 1927 1821 1928
= 1 1829
spec 891 17 892
refl 1821
law 1932
subst 1930 1821 1921 1931 1933
mp 1925 1929 1934
mp 1888 1924 1935
= 121 1850
imp 1937 82
all 1938
imp 1939 82
= 1896 258
imp 1941 82
all 1942
imp 1943 82
= 1029 5
imp 1945 82
all 1946
imp 1947 82
imp 1948 1900
imp 1944 1949
+ 394 258
+ 1951 1
= 1952 17
imp 1953 82
all 1954
imp 1955 82
= 1952 5
imp 1957 82
all 1958
imp 1959 82
imp 101 1960
imp 1956 1961
all 1962
spec 118 1821 422
spec 1963 105 1964
spec 1950 1907 1965
mp 1834 1966 422
= 105 1907
= 120 1
imp 1969 1948
spec 103 105 422
spec 1970 1907 1971
= 1 1850
spec 3 105 422
refl 1907
law 1975
subst 1973 1907 105 1974 1976
mp 1968 1972 1977
mp 1940 1967 1978
mp 1884 1936 1979
mp 1854 1880 1980
mp 1846 1847 1981
mp 1835 1842 1982
intro 1983
+ 259 1
= 1985 120
imp 1986 82
all 1987
imp 1988 82
= 1830 259
imp 1990 82
all 1991
imp 1992 82
= 1896 867
imp 1994 82
all 1995
imp 1996 82
+ 867 1
= 1998 5
imp 1999 82
all 2000
imp 2001 82
imp 2002 1900
imp 1997 2003
spec 1963 294 1964
spec 2004 105 2005
= 1821 294
= 1829 1
imp 2008 1900
spec 103 1821 422
spec 2009 294 2010
= 1 259
refl 294
law 2013
subst 2012 294 1821 422 2014
mp 2007 2011 2015
mp 1993 2006 2016
+ 1173 1
= 2018 120
imp 2019 82
all 2020
imp 2021 82
= 1985 1173
imp 2023 82
all 2024
imp 2025 82
* 394 105
= 1998 2027
imp 2028 82
all 2029
imp 2030 82
+ 2027 1
= 2032 5
imp 2033 82
all 2034
imp 2035 82
imp 2036 2002
imp 2031 2037
+ 870 1
= 2039 17
imp 2040 82
all 2041
imp 2042 82
= 2039 5
imp 2044 82
all 2045
imp 2046 82
imp 101 2047
imp 2043 2048
all 2049
spec 118 294 422
spec 2050 292 2051
spec 2038 105 2052
= 1029 258
imp 2054 82
all 2055
imp 2056 82
= 1299 394
imp 2058 82
all 2059
imp 2060 82
= 1998 395
imp 2062 82
all 2063
imp 2064 82
imp 101 2065
imp 2061 2066
= 1546 691
imp 2068 82
all 2069
imp 2070 82
+ 1071 1
= 2072 692
imp 2073 82
all 2074
imp 2075 82
imp 101 2076
imp 2071 2077
all 2078
= 1601 105
imp 2080 82
all 2081
imp 2082 82
+ 1255 1
= 2084 128
imp 2085 82
all 2086
imp 2087 82
imp 101 2088
imp 2083 2089
all 2090
all 2091
spec 137 120 422
spec 2092 120 2093
spec 2079 1 2094
spec 2067 5 2095
spec 90 120 422
mp 2057 2096 2097
imp 114 82
= 8 105
imp 2100 82
all 2101
imp 2102 82
imp 2099 2103
spec 179 5 422
spec 2104 1 2105
mp 173 2106 422
mp 177 2098 2107
mp 2026 2053 2108
= 292 105
= 1173 1
imp 2111 2036
spec 103 292 422
spec 2112 105 2113
mp 2110 2114 422
mp 2022 2109 2115
mp 1989 2017 2116
mp 1834 1984 2117
mp 1828 422 2118
intro 2119
= 397 120
imp 2121 82
all 2122
imp 2123 82
spec 2122 1 422
= 533 1829
+ 1 395
= 2127 890
= 395 120
imp 2128 2129
+ 1 1071
= 2131 13
= 1071 5
imp 2132 2133
all 2134
spec 46 261 422
spec 2135 105 2136
spec 2130 120 2137
= 711 1
+ 1173 261
+ 2027 395
= 2141 1
* 258 25
* 394 139
= 2144 1
= 2144 397
refl 2143
law 2147
subst 2146 25 5 422 2148
subst 2145 259 1829 422 2149
= 1 2144
* 394 106
+ 2027 397
= 2152 2153
* 691 8
+ 692 694
= 2155 2156
all 2157
spec 67 258 422
spec 2158 17 2159
spec 2154 1 2160
subst 2151 2143 2140 2161 2148
subst 2142 2143 1829 2150 2162
= 711 2127
= 1 2027
refl 1173
law 2166
subst 2165 1173 120 422 2167
refl 533
law 2169
subst 2164 120 1173 2168 2170
subst 2139 2140 1829 2163 2171
mp 2126 2138 2172
mp 1825 2125 2173
intro 2174
mp 2124 422 2175
intro 2176
gen 2177
mp 100 422 2178
intro 2179
dne 2180
mp 1828 422 2181
intro 2182
mp 173 2120 2183
intro 2184
dne 2185
mp 1828 422 2186
intro 2187
gen 2188
mp 1824 422 2189
intro 2190
dne 2191
mp 1785 422 2192
intro 2193
gen 2194
mp 222 422 2195
intro 2196
dne 2197
intro 2198
intro 2199
gen 2200
gen 2201
gen 2202
mp 236 1820 2203
intro 2204
spec 192 1 422
spec 191 0 2206
mp 216 2207 422
spec 95 1 422
mp 95 2208 2209
intro 2210
gen 2211
mp 218 2205 2212
intro 2213
spec 343 1 422
mp 197 2215 422
mp 201 2216 422
intro 2217
intro 2218
gen 2219
intro 2220
gen 2221
gen 2222
mp 212 2214 2223
intro 2224
= 150 17
imp 2226 82
all 2227
imp 2228 82
spec 162 5 422
s 105
+ 2231 1
= 2232 17
imp 2233 82
all 2234
imp 2235 82
= 2232 5
imp 2237 82
all 2238
imp 2239 82
imp 101 2240
imp 2236 2241
s 120
+ 2243 1
= 2244 17
imp 2245 82
all 2246
imp 2247 82
= 2244 5
imp 2249 82
all 2250
imp 2251 82
imp 101 2252
imp 2248 2253
all 2254
spec 118 6 422
spec 2255 1 2256
spec 2242 5 2257
imp 781 82
imp 2259 2240
imp 114 2260
spec 188 5 422
spec 2261 1 2262
mp 101 2263 422
mp 181 2264 422
mp 185 2258 2265
mp 177 2266 422
mp 2229 2230 2267
intro 2268
dne 2269
intro 2270
intro 2271
gen 2272
gen 2273
mp 193 2225 2274
intro 2275
spec 171 1 422
mp 165 2277 422
= 2244 105
imp 2279 82
all 2280
imp 2281 82
spec 2280 1 422
+ 2243 5
= 2284 1
= 1 1236
refl 139
law 2287
subst 2286 139 17 422 2288
subst 1836 17 139 2289 1838
= 2284 121
= 1 17
refl 5
law 2293
subst 2292 5 166 422 2294
+ 202 1345
+ 105 166
+ 120 6
= 1 2298
= 2298 1
+ 202 1
+ 105 2301
+ 202 5
+ 120 2303
= 2304 1
+ 202 106
+ 202 1697
= 2307 2301
spec 891 1 892
refl 2306
law 2310
subst 2308 106 1345 2309 2311
+ 120 2301
+ 202 121
= 2313 2314
+ 258 8
+ 5 1029
= 2316 2317
all 2318
spec 34 105 422
spec 2319 202 2320
spec 2315 1 2321
subst 2305 2306 2296 2312 2322
= 2298 121
= 6 1
+ 1 202
spec 15 1 422
spec 14 202 2327
+ 5 202
= 1 2329
= 2329 1
+ 1 0
s 2332
s 800
= 2334 166
add0 1
law 2336
refl 2333
law 2338
subst 2335 2332 1 2337 2339
addS 1 0
law 2341
subst 2331 2333 166 2340 2342
refl 2326
law 2344
subst 2330 2326 166 2343 2345
subst 2325 2326 2301 2328 2346
refl 2297
law 2348
subst 2324 166 2301 2347 2349
subst 2300 2302 2296 2323 2350
subst 2299 2297 2296 2351 2349
+ 202 105
+ 2353 1
+ 202 120
+ 2355 5
= 2356 1
+ 2355 1
= 2358 2314
+ 2303 1
+ 202 8
= 2360 2361
all 2362
spec 23 202 422
spec 2363 105 2364
spec 2359 1 2365
subst 2357 2306 2296 2312 2366
= 2284 13
= 2243 1
+ 105 202
spec 891 202 892
+ 120 202
= 1 2372
= 2372 1
+ 105 0
s 2375
+ 120 0
s 2377
= 2378 166
add0 105
law 2380
refl 2376
law 2382
subst 2379 2375 105 2381 2383
addS 105 0
law 2385
subst 2374 2376 2231 2384 2386
refl 2370
law 2388
subst 2373 2370 2231 2387 2389
subst 2369 2370 2353 2371 2390
refl 2232
law 2392
subst 2368 2231 2353 2391 2393
subst 2285 2354 2296 2367 2394
subst 2285 2296 2297 2352 2395
subst 2291 166 5 2295 2396
subst 2285 139 17 2290 2397
mp 2233 2283 2398
intro 2399
mp 2282 422 2400
intro 2401
gen 2402
mp 169 2278 2403
intro 2404
dne 2405
mp 2236 422 2406
intro 2407
= 105 1
= 105 106
= 1 5
refl 1
law 2412
subst 2411 1 0 422 2413
= 1 2375
+ 17 0
add0 17
law 2417
refl 2416
law 2419
subst 2415 2416 17 2418 2420
subst 2410 0 1 2414 2421
subst 2409 25 5 422 2422
mp 37 422 2423
intro 2424
dne 2425
mp 2236 422 2426
intro 2427
mp 165 2408 2428
intro 2429
dne 2430
mp 2236 422 2431
intro 2432
gen 2433
mp 100 422 2434
intro 2435
dne 2436
intro 2437
intro 2438
gen 2439
gen 2440
mp 189 2276 2441
intro 2442
imp 185 82
= 8 149
imp 2445 82
all 2446
imp 2447 82
imp 2444 2448
all 2449
imp 179 2450
all 2451
imp 95 82
imp 2453 216
all 2454
ind 179
mp 95 422 2209
intro 2457
dne 2458
intro 2459
gen 2460
mp 2455 2456 2461
= 25 2231
imp 2463 82
all 2464
imp 2465 82
= 8 2243
imp 2467 82
all 2468
imp 2469 82
spec 156 1 422
spec 155 17 2471
= 121 5
imp 2473 82
all 2474
imp 2475 82
imp 2476 82
= 8 120
imp 2478 82
all 2479
imp 2480 82
imp 2477 2481
spec 2482 1 422
= 2244 6
imp 2484 82
all 2485
imp 2486 82
imp 2476 2487
spec 156 17 422
spec 2488 1 2489
mp 114 2490 422
subst 2252 166 5 2295 2491
mp 2236 422 2492
intro 2493
mp 2099 2483 2494
mp 2103 2472 2495
subst 2470 166 5 2295 2496
mp 2466 422 2497
intro 2498
gen 2499
mp 169 2278 2500
intro 2501
dne 2502
mp 2448 422 2503
intro 2504
= 8 2231
imp 2506 82
all 2507
imp 2508 82
spec 95 6 422
subst 2509 0 1 2414 2510
mp 2448 422 2511
intro 2512
mp 165 2505 2513
intro 2514
dne 2515
intro 2516
gen 2517
intro 2518
gen 2519
mp 2452 2462 2520
mp 180 2443 2521
intro 2522
= 166 0
imp 2524 82
= 6 166
imp 2526 82
all 2527
imp 2528 82
imp 2525 2529
imp 171 2530
all 2531
= 0 0
imp 2533 82
= 0 166
imp 2535 82
all 2536
imp 2537 82
imp 2534 2538
ind 171
refl 0
law 2541
mp 2533 422 2542
intro 2543
dne 2544
intro 2545
mp 2539 2540 2546
= 166 166
spec 2527 1 422
refl 166
law 2550
mp 2548 2549 2551
intro 2552
intro 2553
intro 2554
gen 2555
mp 2532 2547 2556
mp 172 2523 2557
intro 2558
nz 1
law 2560
+ 5 166
= 2562 800
+ 1 6
= 2564 2332
= 6 0
imp 2565 2566
+ 1 149
= 2568 13
= 149 5
imp 2569 2570
all 2571
spec 46 166 422
spec 2572 0 2573
spec 2567 5 2574
+ 17 6
= 2576 1
+ 149 5
= 2578 1
= 1 2416
refl 800
law 2581
subst 2580 800 5 802 2582
subst 2579 5 800 2583 422
+ 202 13
= 1 2578
+ 202 17
+ 2587 5
= 2588 1
+ 202 18
= 2590 2301
refl 2361
law 2592
subst 2591 8 13 1811 2593
+ 2587 1
+ 202 25
= 2595 2596
spec 2363 5 2364
spec 2597 1 2598
subst 2589 2361 2585 2594 2599
= 2578 13
= 149 1
spec 446 202 447
+ 17 202
= 1 2604
= 2604 1
s 2416
= 2607 166
refl 2334
law 2609
subst 2608 800 5 802 2610
addS 5 0
law 2612
subst 2606 2334 6 2611 2613
refl 2329
law 2615
subst 2605 2329 6 2614 2616
subst 2602 2329 2303 2603 2617
refl 7
law 2619
subst 2601 6 2303 2618 2620
subst 2579 2360 2585 2600 2621
subst 2586 7 2585 2622 2620
+ 5 2301
+ 17 2303
= 2625 1
+ 17 2301
= 2627 2596
+ 105 8
+ 5 106
= 2629 2630
all 2631
spec 34 5 422
spec 2632 202 2633
spec 2628 1 2634
subst 2626 2361 2585 2594 2635
= 2576 25
refl 2562
law 2638
subst 2637 166 2301 2347 2639
subst 2577 2624 2585 2636 2640
subst 2577 2585 7 2623 2641
subst 2577 7 800 2584 2642
mp 2563 2575 2643
mp 2524 2561 2644
mp 82 422 2645
intro 2646
gen 2647
mp 160 422 2648
intro 2649
dne 2650
intro 2651
gen 2652
mp 163 2559 2653
intro 2654
= 2232 149
imp 2656 82
all 2657
imp 2658 82
spec 2657 1 422
+ 2231 5
= 2661 166
= 1 139
refl 25
law 2664
subst 2663 25 5 422 2665
subst 2292 5 25 2666 2294
= 2661 1
+ 202 42
s 25
s 139
= 1 2671
= 2671 1
+ 42 202
+ 1310 202
= 2675 1
+ 1 2587
= 2624 2361
spec 34 1 422
spec 33 202 2679
spec 2678 17 2680
+ 1 2604
+ 5 2370
= 2683 8
spec 1346 202 1347
refl 2682
law 2686
subst 2684 2604 2587 2685 2687
+ 1310 1
= 2689 2630
spec 23 1 422
spec 22 17 2691
spec 2690 202 2692
subst 2676 2682 2677 2688 2693
subst 2676 2677 2669 2681 2694
s 42
= 1 2675
+ 42 0
s 2698
+ 1310 0
s 2700
= 2701 166
add0 42
law 2703
refl 2699
law 2705
subst 2702 2698 42 2704 2706
addS 42 0
law 2708
subst 2676 2699 2696 2707 2709
refl 2674
law 2711
subst 2697 2674 2696 2710 2712
= 2671 166
refl 2670
law 2715
subst 2714 25 42 1348 2716
subst 2673 2696 2674 2713 2717
subst 2673 2674 2669 2695 2718
subst 2672 2670 2669 2719 2716
+ 2353 5
= 2721 1
+ 202 139
= 2723 2301
refl 2596
law 2725
subst 2724 25 42 1348 2726
= 2354 2306
spec 2363 17 2364
spec 2728 1 2729
subst 2722 2596 2669 2727 2730
= 2661 13
= 2231 1
= 1 2370
= 2370 1
= 2376 166
refl 2607
law 2737
subst 2736 2416 17 2418 2738
addS 17 0
law 2740
subst 2735 2607 149 2739 2741
refl 2604
law 2743
subst 2734 2604 149 2742 2744
subst 2733 2604 2587 2685 2745
refl 150
law 2747
subst 2732 149 2587 2746 2748
subst 2668 2595 2669 2731 2749
subst 2668 2669 2670 2720 2750
subst 2662 25 5 2667 2751
mp 151 2660 2752
intro 2753
mp 2659 422 2754
intro 2755
gen 2756
mp 100 422 2757
intro 2758
dne 2759
intro 2760
gen 2761
gen 2762
mp 157 2655 2763
intro 2764
spec 123 1 422
+ 106 5
= 2767 18
= 1855 106
= 1697 105
imp 2769 2770
+ 258 17
+ 2772 1
= 2773 8
= 2772 5
imp 2774 2775
all 2776
spec 40 106 422
spec 2777 17 2778
spec 2771 5 2779
+ 1697 17
= 2781 1
+ 1 1310
+ 1236 5
= 1 2784
= 2784 1
+ 1612 5
= 2787 1
+ 5 1345
spec 2632 1 2633
spec 32 105 2790
+ 17 1697
= 2792 25
refl 2630
law 2794
subst 2793 106 1345 2309 2795
+ 1612 1
+ 17 121
= 2797 2798
= 140 2629
all 2800
spec 23 5 422
spec 2801 105 2802
spec 2799 1 2803
subst 2788 2630 2789 2796 2804
subst 2788 2789 2783 2791 2805
= 2784 13
refl 140
law 2808
subst 2807 139 1310 1637 2809
subst 2786 2689 2783 2806 2810
subst 2785 140 2783 2811 2809
+ 1345 5
+ 5 120
+ 2814 17
= 2815 1
+ 1 139
+ 5 1236
= 2818 8
refl 2817
law 2820
subst 2819 139 1310 1637 2821
+ 2814 1
+ 5 121
= 2823 2824
spec 22 105 2691
spec 2825 5 2826
subst 2816 2817 2783 2822 2827
= 2781 42
refl 2767
law 2830
subst 2829 106 1345 2309 2831
subst 2782 2813 2783 2828 2832
subst 2782 2783 140 2812 2833
subst 2782 140 18 422 2834
mp 2768 2780 2835
mp 107 2766 2836
intro 2837
mp 125 422 2838
intro 2839
gen 2840
mp 143 422 2841
intro 2842
dne 2843
intro 2844
gen 2845
gen 2846
gen 2847
mp 148 2765 2848
intro 2849
+ 365 1
= 2851 126
imp 2852 82
all 2853
imp 2854 82
* 394 120
+ 2856 1
= 2857 365
imp 2858 82
all 2859
imp 2860 82
+ 463 294
+ 365 2862
= 2863 126
spec 2859 2862 422
* 17 120
+ 2866 57
+ 2856 2867
= 2868 450
= 1 258
+ 394 17
= 1 2871
refl 1866
law 2873
subst 2872 1866 120 422 2874
refl 120
law 2876
subst 2870 120 1866 2875 2877
* 2871 5
+ 2866 2879
+ 2856 2880
* 2871 1
= 2881 2882
= 1 1697
refl 106
law 2885
subst 2884 106 17 422 2886
subst 1836 17 106 2887 1838
= 2881 1
* 1 258
* 105 258
+ 463 2891
+ 2890 2892
+ 57 2893
* 1866 106
* 2871 1697
= 1 2896
= 2896 1
+ 5 258
* 2899 1345
+ 17 394
* 2901 2814
= 2902 1
+ 57 463
+ 2890 2891
+ 2904 2905
+ 1044 2866
* 120 394
+ 1039 2908
+ 2907 2909
= 2910 1
+ 463 2905
+ 57 2912
+ 2866 2909
+ 1044 2914
+ 1044 1
= 2915 2916
+ 1039 1
+ 2866 2918
+ 2866 1
+ 1039 2920
= 2919 2921
+ 2891 8
+ 2891 1
+ 5 2924
= 2923 2925
all 2926
spec 34 463 422
spec 2927 2890 2928
spec 2922 2891 2929
refl 2913
law 2931
subst 2917 2912 2893 2930 2932
+ 2907 1
+ 1044 2920
= 2934 2935
+ 1046 5
+ 2937 1
+ 1046 8
= 2938 2939
all 2940
spec 23 57 422
spec 2941 463 2942
spec 2936 2905 2943
subst 2911 2913 2894 2933 2944
* 5 1345
* 258 1345
+ 2946 2947
* 17 2814
* 394 2814
+ 2949 2950
= 2951 1
+ 2904 2947
+ 2907 2950
= 2954 2934
= 2950 1
+ 261 365
+ 395 2856
= 2958 1
+ 2890 365
+ 1039 2856
= 2961 2918
= 397 909
spec 59 258 422
spec 2963 105 2964
refl 2960
law 2966
subst 2962 365 2891 2965 2967
+ 1 2856
= 2958 2969
spec 2963 1 2964
refl 2957
law 2972
subst 2970 261 2890 2971 2973
subst 2959 2960 2905 2968 2974
* 394 8
+ 395 397
= 2976 2977
spec 2158 1 2159
spec 2978 105 2979
subst 2956 2957 2905 2975 2980
refl 2953
law 2982
subst 2955 2947 2905 2981 2983
+ 1 2950
= 2951 2985
= 2949 1
+ 52 463
+ 62 2866
+ 1 2866
= 2989 2990
= 63 441
spec 59 5 422
spec 2992 1 2993
refl 2988
law 2995
subst 2991 52 57 2994 2996
* 105 8
+ 128 219
= 2998 2999
all 3000
spec 67 5 422
spec 3001 1 3002
spec 65 105 3003
subst 2987 2988 2904 2997 3004
refl 2948
law 3006
subst 2986 2946 2904 3005 3007
subst 2952 2953 2906 2984 3008
* 2901 1
+ 63 397
= 3010 3011
* 139 1
+ 219 52
= 3013 3014
all 3015
spec 73 5 422
spec 3016 258 3017
spec 3012 1345 3018
subst 2903 2948 2906 3009 3019
subst 2903 2906 2894 2945 3020
* 2899 106
* 2901 1697
= 3023 3010
refl 3022
law 3025
subst 3024 106 1345 2309 3026
* 1 1697
= 2896 3028
spec 1417 5 1418
refl 2895
law 3031
subst 3029 1866 2899 3030 3032
subst 2898 3022 2900 3027 3033
subst 2898 2900 2894 3021 3034
subst 2897 2895 2894 3035 3032
+ 2890 463
+ 57 3037
+ 2891 3038
+ 1039 2866
+ 1044 3040
+ 2908 3041
= 3042 1
+ 2891 3037
+ 57 3044
+ 2908 3040
+ 1044 3046
= 3047 2916
= 3046 1
+ 2891 463
+ 2890 3050
+ 2908 2866
+ 1039 3052
= 3053 2918
+ 2908 1
+ 1 2908
= 3055 3056
spec 15 2891 422
spec 3057 463 3058
refl 3051
law 3060
subst 3054 3050 2892 3059 3061
+ 2908 2918
+ 1039 3055
= 3063 3064
* 258 691
+ 3066 8
+ 3066 1
+ 5 3068
= 3067 3069
all 3070
spec 34 2891 422
spec 3071 2890 3072
spec 3065 463 3073
subst 3049 3051 2893 3062 3074
refl 3045
law 3076
subst 3048 3044 2893 3075 3077
+ 2908 2916
+ 1044 3055
= 3079 3080
spec 3071 57 3072
spec 3081 3037 3082
subst 3043 3045 2894 3078 3083
* 1866 1
+ 463 3085
+ 2891 3086
+ 2908 2880
= 3088 3055
= 2880 1
+ 57 2890
+ 463 3091
+ 1044 1039
+ 2866 3093
= 3094 1
+ 463 2890
+ 57 3096
+ 2866 1039
+ 1044 3098
= 3099 2916
= 2920 2990
spec 15 463 422
spec 3101 2890 3102
refl 3097
law 3104
subst 3100 3096 3037 3103 3105
+ 2866 2916
= 3107 2935
spec 2927 57 2928
spec 3108 2890 3109
subst 3095 3097 3038 3106 3110
= 2880 2920
= 2879 1
* 2899 1
* 2901 5
= 3115 1
+ 52 261
+ 62 395
= 3118 1
+ 57 261
+ 1044 395
= 3121 2916
refl 3120
law 3123
subst 3122 261 2890 2971 3124
= 3118 2127
refl 3117
law 3127
subst 3126 52 57 2994 3128
subst 3119 3120 3091 3125 3129
spec 3012 1 3018
subst 3116 3117 3091 3130 3131
= 2879 57
refl 3085
law 3134
subst 3133 1866 2899 3030 3135
subst 3113 3114 3091 3132 3136
refl 3086
law 3138
subst 3112 3085 3091 3137 3139
subst 3090 3092 3038 3111 3140
refl 3087
law 3142
subst 3089 3086 3038 3141 3143
+ 1 2880
= 2881 3145
+ 365 3086
refl 3147
law 3148
subst 3146 365 2891 2965 3149
subst 2889 3087 3039 3144 3150
subst 2889 3039 2894 3084 3151
subst 2889 2894 2895 3036 3152
subst 2883 106 17 2888 3153
subst 2869 1866 120 2878 3154
mp 2864 2865 3155
intro 3156
mp 2861 422 3157
intro 3158
gen 3159
mp 109 422 3160
intro 3161
dne 3162
mp 2855 422 3163
intro 3164
gen 3165
mp 124 422 3166
intro 3167
dne 3168
intro 3169
intro 3170
gen 3171
gen 3172
gen 3173
gen 3174
mp 138 2850 3175
intro 3176
= 121 17
imp 3178 82
all 3179
imp 3180 82
= 1029 105
imp 3182 82
all 3183
imp 3184 82
+ 120 8
= 3186 17
spec 3183 8 422
+ 258 18
= 3189 1
= 3189 13
= 1 120
= 1 2772
refl 1697
law 3194
subst 3193 1697 105 422 3195
refl 105
law 3197
subst 3192 105 1697 3196 3198
+ 1 2814
+ 2772 5
= 1 3201
= 3201 1
+ 17 258
+ 3204 5
= 3205 1
+ 5 890
spec 32 120 2790
+ 17 1866
= 3209 25
spec 1031 1 1032
refl 2824
law 3212
subst 3210 121 890 3211 3213
+ 3204 1
+ 17 1029
= 3215 3216
spec 2801 120 2802
spec 3217 1 3218
subst 3206 2824 3207 3214 3219
subst 3206 3207 3200 3208 3220
= 3201 13
spec 1031 5 1032
refl 1855
law 3224
subst 3222 1697 2814 3223 3225
subst 3203 2823 3200 3221 3226
subst 3202 1855 3200 3227 3225
+ 120 13
+ 258 1777
= 3230 1
+ 1 1697
+ 5 2772
= 3233 8
refl 3232
law 3235
subst 3234 1697 2814 3223 3236
spec 1302 1 1303
spec 2318 5 3238
subst 3231 3232 3200 3237 3239
= 3189 1029
refl 3186
law 3242
subst 3241 8 13 1811 3243
subst 3190 3229 3200 3240 3244
subst 3190 3200 1855 3228 3245
subst 3191 1697 105 3199 3246
subst 3190 106 17 2888 3247
mp 3187 3188 3248
intro 3249
mp 3185 422 3250
intro 3251
gen 3252
mp 109 422 3253
intro 3254
dne 3255
mp 3181 422 3256
intro 3257
gen 3258
mp 109 422 3259
intro 3260
dne 3261
intro 3262
intro 3263
gen 3264
gen 3265
gen 3266
mp 119 3177 3267
intro 3268
= 800 1
spec 99 0 422
= 2416 1
subst 3272 5 1 422 802
mp 3270 3271 3273
intro 3274
intro 3275
gen 3276
gen 3277
mp 104 3269 3278
intro 3279
spec 93 1 422
spec 3 1 422
mp 3 3281 3282
intro 3283
gen 3284
mp 96 3280 3285
intro 3286
= 2332 1
spec 88 0 422
mp 3288 3289 2337
intro 3290
gen 3291
mp 91 3287 3292
intro 3293
* 1 0
= 3295 0
spec 83 0 422
mul0 1
law 3298
mp 3296 3297 3299
intro 3300
gen 3301
mp 86 3294 3302
intro 3303
* 62 166
* 5 166
* 17 3306
= 3305 3307
imp 77 3308
all 3309
* 52 0
* 5 3295
= 3311 3312
ind 77
* 62 0
= 3315 1
= 0 1
* 5 0
= 435 63
= 1 3318
refl 3295
law 3321
subst 3320 3295 0 3299 3322
refl 3318
law 3324
subst 3319 0 3295 3323 3325
= 1 435
mul0 5
law 3328
subst 3327 3318 0 3329 3325
subst 3317 3318 3312 3326 3330
mul0 52
law 3332
subst 3316 0 3312 3331 3333
mp 3313 3314 3334
* 852 6
= 3336 1
+ 75 62
* 852 5
+ 3339 852
= 3340 1
+ 76 62
* 105 62
+ 3343 852
= 3344 1
+ 52 5
* 17 3346
+ 62 17
* 105 3348
= 3349 219
* 17 6
= 1 3351
mulS 5 1
law 3353
refl 3306
law 3355
subst 3352 3306 3346 3354 3356
refl 3347
law 3358
subst 3350 3346 3306 3357 3359
= 1 3349
+ 62 1
* 105 3362
+ 3343 219
= 3363 3364
* 120 8
+ 292 294
= 3366 3367
all 3368
spec 67 17 422
spec 3369 52 3370
spec 3365 5 3371
subst 3361 3347 3342 3372 3359
subst 3345 3347 3307 3360 3373
+ 1 852
= 3340 3375
refl 3338
law 3377
subst 3376 75 76 422 3378
subst 3341 3342 3307 3374 3379
mulS 62 1
law 3381
subst 3337 3338 3307 3380 3382
intro 3383
gen 3384
mp 3310 3335 3385
gen 3386
gen 3387
mp 80 3304 3388
intro 3389
* 1821 5
= 3391 1
* 1 18
* 5 1821
= 3394 1
+ 441 57
+ 463 1044
= 3397 1
+ 63 57
+ 128 1044
+ 128 1
= 3400 3401
spec 59 1 422
spec 58 5 3403
refl 3399
law 3405
subst 3402 57 52 3404 3406
+ 1 1044
= 3397 3408
spec 58 17 3403
refl 3396
law 3411
subst 3409 441 63 3410 3412
subst 3398 3399 70 3407 3413
* 5 106
+ 463 52
= 3415 3416
spec 67 1 422
spec 66 17 3418
spec 3417 5 3419
subst 3395 3396 70 3414 3420
* 1821 1
* 1 1821
= 3422 3423
spec 59 18 422
spec 3424 1 3425
subst 3392 3393 70 3421 3426
gen 3427
gen 3428
gen 3429
mp 74 3390 3430
intro 3431
* 17 2562
* 17 166
+ 62 3434
= 3433 3435
imp 65 3436
all 3437
* 5 2332
+ 52 3318
= 3439 3440
ind 65
* 17 800
= 3443 1
= 62 1
+ 52 0
+ 62 0
= 3447 3362
refl 3446
law 3449
subst 3448 0 3318 3330 3450
= 1 3447
add0 52
law 3453
subst 3452 3446 52 3454 3450
subst 3445 3446 3440 3451 3455
= 3443 63
refl 3439
law 3458
subst 3457 2332 1 2337 3459
subst 3444 52 3440 3456 3460
mp 3441 3442 3461
* 105 2576
= 3463 1
* 17 9
s 18
* 105 3466
= 3467 1
+ 61 17
* 105 18
+ 3470 105
= 3471 1
+ 64 17
+ 852 128
+ 3474 105
= 3475 1
+ 63 17
+ 62 3477
+ 128 105
+ 852 3479
+ 852 1
= 3480 3481
* 105 6
= 1 3483
mulS 17 1
law 3485
refl 3434
law 3487
subst 3484 3434 3477 3486 3488
refl 3478
law 3490
subst 3482 3477 3434 3489 3491
+ 3474 1
+ 852 3401
= 3493 3494
* 120 105
+ 3496 5
+ 3497 1
+ 3496 8
= 3498 3499
all 3500
spec 23 62 422
spec 3501 63 3502
spec 3495 17 3503
subst 3476 3478 3435 3492 3504
= 3471 1345
refl 3469
law 3507
subst 3506 61 64 422 3508
subst 3472 3473 3435 3505 3509
mulS 17 8
law 3511
subst 3468 3469 3435 3510 3512
= 3463 219
addS 5 1
law 3515
refl 3433
law 3517
subst 3514 2562 9 3516 3518
subst 3464 3465 3435 3513 3519
intro 3520
gen 3521
mp 3438 3462 3522
gen 3523
gen 3524
mp 68 3432 3525
intro 3526
* 166 5
= 3306 3528
imp 58 3529
all 3530
= 3295 48
ind 58
= 3318 1
* 0 5
= 1 3535
spec 49 1 422
refl 48
law 3538
subst 3536 48 0 3537 3539
subst 3534 0 48 3540 3299
mp 3532 3533 3541
= 3351 1
= 3348 1
+ 57 5
* 6 17
= 1 3546
spec 55 1 422
spec 54 5 3548
refl 3528
law 3550
subst 3547 3528 3545 3549 3551
= 3348 42
refl 3346
law 3554
subst 3553 52 57 422 3555
subst 3544 3545 3528 3552 3556
subst 3543 3346 3528 3557 3354
intro 3558
gen 3559
mp 3531 3542 3560
gen 3561
mp 60 3527 3562
intro 3563
* 6 166
+ 3306 166
= 3565 3566
imp 54 3567
all 3568
* 166 0
+ 3295 0
= 3570 3571
ind 54
* 6 0
= 3574 1
+ 3318 0
= 1 3576
add0 3295
law 3578
refl 3571
law 3580
subst 3577 3571 3295 3579 3581
subst 3317 3295 3571 3582 3323
mul0 166
law 3584
subst 3575 0 3571 3583 3585
mp 3572 3573 3586
* 149 6
= 3588 1
+ 51 6
* 149 5
+ 3591 149
= 3592 1
+ 53 6
+ 62 5
+ 3595 149
= 3596 1
+ 53 5
s 3598
+ 3595 17
s 3600
= 3601 1
+ 3346 1
s 3603
+ 3348 5
s 3605
= 3606 1
+ 3346 166
+ 3348 6
= 3609 2564
refl 3608
law 3611
subst 3610 3346 3306 3357 3612
= 1 3609
addS 3346 1
law 3615
subst 3614 3608 3604 3616 3612
subst 3607 3608 3566 3613 3617
= 3601 166
+ 3595 1
+ 3362 5
= 3620 3621
+ 852 5
+ 3623 1
+ 3481 5
= 3624 3625
all 3626
spec 29 52 422
spec 3627 1 3628
spec 3622 5 3629
refl 3599
law 3631
subst 3619 3598 3603 3630 3632
subst 3602 3604 3566 3618 3633
addS 53 5
law 3635
subst 3597 3599 3566 3634 3636
= 3592 2568
refl 3590
law 3639
subst 3638 51 53 422 3640
subst 3593 3594 3566 3637 3641
mulS 6 1
law 3643
subst 3589 3590 3566 3642 3644
intro 3645
gen 3646
mp 3569 3587 3647
gen 3648
mp 56 3564 3649
intro 3650
* 0 166
= 3652 0
imp 49 3653
all 3654
* 0 0
= 3656 0
ind 49
mul0 0
law 3659
mp 3657 3658 3660
* 0 6
= 3662 1
+ 48 0
+ 3535 0
= 3665 1
add0 48
law 3667
subst 3666 48 0 422 3668
mulS 0 1
law 3670
subst 3663 3664 0 3669 3671
intro 3672
gen 3673
mp 3655 3661 3674
mp 50 3651 3675
intro 3676
= 106 25
= 105 17
imp 3678 3679
= 121 8
= 120 5
imp 3681 3682
all 3683
spec 40 17 422
spec 3684 5 3685
spec 3680 1 3686
= 139 1
= 1310 1
spec 14 5 2327
subst 3689 13 8 3690 422
subst 3688 42 8 3691 1348
mp 36 3687 3692
intro 3693
gen 3694
gen 3695
gen 3696
mp 47 3677 3697
intro 3698
+ 17 166
= 3700 2562
imp 3701 37
imp 38 3702
all 3703
= 800 2332
imp 3705 97
ind 38
subst 3272 2332 1 2337 422
subst 781 800 1 3708 2583
intro 3709
mp 3706 3707 3710
= 2670 9
inj 25 8
law 3713
+ 105 6
= 3715 1
subst 3716 2562 9 3516 422
= 1 3715
addS 17 1
law 3719
refl 3700
law 3721
subst 3718 3700 2670 3720 3722
subst 2673 3700 9 3717 3723
mp 3712 3714 3724
mp 36 422 3725
intro 3726
intro 3727
gen 3728
mp 3704 3711 3729
gen 3730
gen 3731
mp 41 3699 3732
intro 3733
+ 105 18
= 3735 1
+ 1821 5
= 3737 1
+ 1777 1
+ 1921 1
+ 17 106
= 3740 3741
spec 2801 17 2802
spec 3742 1 3743
= 3737 13
spec 1346 5 1347
refl 19
law 3747
subst 3745 18 1777 3746 3748
subst 3738 3739 31 3744 3749
= 1 3737
+ 1821 1
+ 105 25
= 3752 3753
= 1855 3186
all 3755
spec 23 17 422
spec 3756 5 3757
spec 3754 1 3758
subst 3751 19 20 3759 3748
subst 3736 19 31 3750 3760
gen 3761
gen 3762
gen 3763
mp 35 3734 3764
intro 3765
+ 17 13
+ 139 17
= 1 3768
spec 3756 1 3757
spec 2800 5 3770
refl 26
law 3772
subst 3769 26 3767 3771 3773
= 3735 106
refl 20
law 3776
subst 3775 8 13 1811 3777
subst 3736 3767 26 3774 3778
subst 3738 20 26 3779 3759
gen 3780
gen 3781
gen 3782
mp 30 3766 3783
intro 3784
+ 18 166
+ 17 2562
= 3786 3787
imp 21 3788
all 3789
+ 8 0
+ 5 2332
= 3791 3792
ind 21
+ 18 0
= 3795 1
= 18 25
= 1 800
refl 2332
law 3799
subst 3798 2332 1 2337 3800
refl 8
law 3802
subst 3797 1 2332 3801 3803
add0 8
law 3805
subst 3796 8 3792 3804 3806
mp 3793 3794 3807
+ 1821 6
= 3809 1
s 19
s 3737
= 3812 1
s 20
s 3735
= 3815 1
+ 17 9
+ 105 3466
= 3818 106
= 1 2576
subst 3820 2562 9 3516 2639
refl 3817
law 3822
subst 3819 9 2562 3821 3823
= 1 3818
addS 17 8
law 3826
subst 3825 3817 3814 3827 3823
subst 3816 3817 3787 3824 3828
= 3812 166
refl 3811
law 3831
subst 3830 19 20 422 3832
subst 3813 3814 3787 3829 3833
addS 18 1
law 3835
subst 3810 3811 3787 3834 3836
intro 3837
gen 3838
mp 3790 3808 3839
gen 3840
gen 3841
mp 24 3785 3842
intro 3843
+ 166 5
= 2562 3845
imp 14 3846
all 3847
= 2332 2
ind 14
= 1 1856
refl 2
law 3852
subst 3851 2 1 3282 3853
subst 3270 1 2 3854 2337
mp 3849 3850 3855
= 3466 1
s 13
+ 6 17
= 1 3859
spec 11 1 422
spec 10 5 3861
refl 3845
law 3863
subst 3860 3845 3858 3862 3864
= 3466 166
refl 9
law 3867
subst 3866 8 13 422 3868
subst 3857 3858 3845 3865 3869
subst 2577 9 3845 3870 3516
intro 3871
gen 3872
mp 3848 3856 3873
gen 3874
mp 16 3844 3875
intro 3876
+ 6 166
s 2562
= 3878 3879
imp 10 3880
all 3881
+ 166 0
= 3883 2333
ind 10
+ 6 0
= 3886 1
subst 2526 1 2332 3801 2551
add0 166
law 3889
subst 3887 166 2333 3888 3890
mp 3884 3885 3891
+ 149 6
= 3893 1
s 7
s 2578
= 3896 1
s 9
s 3466
= 3899 166
refl 3898
law 3901
subst 3900 9 2562 3821 3902
= 3896 166
refl 3895
law 3905
subst 3904 7 9 422 3906
subst 3897 3898 3879 3903 3907
addS 6 1
law 3909
subst 3894 3895 3879 3908 3910
intro 3911
gen 3912
mp 3882 3892 3913
gen 3914
mp 12 3877 3915
intro 3916
+ 0 166
= 3918 166
imp 3 3919
all 3920
+ 0 0
= 3922 0
ind 3
add0 0
law 3925
mp 3923 3924 3926
+ 0 6
= 3928 1
s 2
s 1856
= 3931 166
refl 3930
law 3933
subst 3932 2 1 422 3934
addS 0 1
law 3936
subst 3929 3930 166 3935 3937
intro 3938
gen 3939
mp 3921 3927 3940
mp 4 3917 3941"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = ((n0 * n2) + n1)) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = ((n0 * n2) + n1)) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = ((n0 * n2) + n1))) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = ((n0 * n2) + n1))) → (n3 = (Nat.succ 0)))))))))) :=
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
