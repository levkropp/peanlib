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
v n3
* 3 4
v n4
+ 5 6
= 2 7
bot
imp 8 9
all 10
imp 11 9
= 2 4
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
* 17 105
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
* 105 120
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
+ 57 17
hyp
spec 340 5 392
spec 390 391 393
spec 374 17 394
* 5 17
+ 396 105
* 17 0
+ 397 398
+ 105 63
= 399 400
imp 401 82
all 402
imp 403 82
spec 350 0 392
* 5 0
+ 391 406
+ 17 52
= 407 408
spec 402 1 392
= 399 1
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
refl 408
law 425
subst 420 52 57 424 426
subst 414 415 391 419 427
subst 413 408 391 428 426
+ 391 0
add0 391
law 431
+ 397 1
= 399 433
mul0 5
law 435
refl 407
law 437
subst 434 406 0 436 438
subst 411 430 391 432 439
subst 411 391 408 429 440
mp 409 410 441
intro 442
mp 404 405 443
intro 444
mp 352 395 445
gen 446
gen 447
gen 448
intro 449
imp 317 379
all 451
imp 452 383
imp 266 453
v n6
* 455 5
+ 105 456
* 455 1
+ 17 458
= 457 459
imp 460 82
all 461
imp 462 82
imp 463 82
all 464
imp 465 82
= 52 455
imp 467 82
all 468
imp 469 82
imp 470 319
imp 313 471
all 472
imp 326 471
all 474
imp 473 475
imp 466 476
all 477
spec 332 17 392
spec 478 5 479
spec 454 1 480
mp 283 481 392
mp 322 482 392
intro 483
mp 329 392 484
imp 259 384
spec 478 1 479
spec 486 5 487
+ 17 240
+ 120 242
= 489 490
imp 491 82
all 492
imp 493 82
imp 494 82
all 495
imp 496 82
imp 266 497
+ 17 456
+ 105 458
= 499 500
imp 501 82
all 502
imp 503 82
imp 504 82
all 505
imp 506 82
imp 466 507
all 508
spec 295 17 392
spec 509 5 510
spec 498 1 511
mp 283 512 392
mp 292 488 513
mp 328 514 392
intro 515
mp 334 485 516
intro 517
intro 518
gen 519
gen 520
gen 521
mp 341 450 522
intro 523
spec 451 1 392
+ 120 62
+ 0 63
= 526 527
imp 528 82
all 529
imp 530 82
imp 531 82
all 532
imp 533 82
spec 237 1 392
spec 236 17 535
= 412 527
imp 537 82
all 538
imp 539 82
imp 540 82
all 541
imp 542 82
= 526 400
imp 544 82
all 545
imp 546 82
imp 547 82
all 548
imp 549 82
+ 239 128
= 551 345
imp 552 82
all 553
imp 554 82
imp 555 82
all 556
imp 557 82
+ 120 128
+ 17 200
= 559 560
imp 561 82
all 562
imp 563 82
imp 564 82
all 565
imp 566 82
= 551 560
imp 568 82
all 569
imp 570 82
imp 571 82
all 572
imp 573 82
imp 567 574
imp 558 575
+ 455 273
= 577 285
imp 578 82
all 579
imp 580 82
imp 581 82
all 582
imp 583 82
= 577 276
imp 585 82
all 586
imp 587 82
imp 588 82
all 589
imp 590 82
imp 283 591
imp 584 592
all 593
spec 271 1 392
spec 270 17 595
spec 594 5 596
spec 576 0 597
+ 120 63
= 412 599
imp 600 82
all 601
imp 602 82
imp 603 82
all 604
imp 605 82
= 223 345
imp 607 82
all 608
imp 609 82
imp 610 82
all 611
imp 612 82
imp 567 613
spec 295 1 392
spec 294 5 615
spec 614 17 616
= 251 490
imp 618 82
all 619
imp 620 82
imp 621 82
all 622
imp 623 82
= 63 239
imp 625 82
all 626
imp 627 82
+ 120 456
= 629 459
imp 630 82
all 631
imp 632 82
imp 633 82
all 634
imp 635 82
imp 636 567
imp 628 637
= 200 455
imp 639 82
all 640
imp 641 82
v n7
* 643 5
+ 105 644
* 643 1
+ 17 646
= 645 647
imp 648 82
all 649
imp 650 82
imp 651 82
all 652
imp 653 82
imp 654 283
imp 642 655
all 656
spec 305 1 392
spec 304 105 658
spec 657 5 659
spec 638 17 660
mp 317 661 392
+ 239 456
= 663 459
imp 664 82
all 665
imp 666 82
imp 667 82
all 668
imp 669 82
+ 239 458
= 499 671
imp 672 82
all 673
imp 674 82
imp 675 82
all 676
imp 677 82
imp 670 678
+ 17 644
+ 105 646
= 680 681
imp 682 82
all 683
imp 684 82
imp 685 82
all 686
imp 687 82
imp 654 688
all 689
spec 295 105 392
spec 690 17 691
spec 679 5 692
mp 250 693 392
mp 624 662 694
mp 606 617 695
mp 550 598 696
spec 308 1 392
spec 307 5 698
mp 326 699 392
mp 543 697 700
mp 534 536 701
mp 313 525 702
mp 317 703 392
intro 704
intro 705
gen 706
intro 707
intro 708
gen 709
gen 710
gen 711
mp 333 524 712
intro 713
+ 0 275
= 274 715
imp 716 82
all 717
imp 718 82
imp 719 82
all 720
imp 721 82
* 105 0
+ 17 723
= 724 224
imp 725 82
all 726
imp 727 82
spec 720 0 392
+ 5 398
= 730 527
spec 726 1 392
= 724 1
= 17 1
= 128 1
+ 0 128
= 1 736
= 736 1
+ 0 421
spec 3 421 392
= 736 2
* 1 105
= 200 742
spec 59 17 392
spec 743 1 744
refl 527
law 746
subst 741 63 421 745 747
subst 738 739 421 740 748
subst 737 527 421 749 747
subst 735 421 527 750 745
= 1 128
refl 63
law 753
subst 752 63 5 392 754
subst 734 63 527 751 755
+ 5 0
add0 5
law 758
= 724 25
mul0 17
law 761
refl 730
law 763
subst 760 398 0 762 764
subst 733 757 5 759 765
subst 733 5 527 756 766
mp 731 732 767
intro 768
mp 728 729 769
intro 770
mp 722 392 771
intro 772
gen 773
mp 234 392 774
intro 775
dne 776
intro 777
gen 778
gen 779
mp 309 714 780
intro 781
= 629 500
imp 783 82
all 784
imp 785 82
imp 786 82
all 787
imp 788 82
+ 239 644
+ 120 646
= 790 791
imp 792 82
all 793
imp 794 82
imp 795 82
all 796
imp 797 82
v n8
* 799 5
+ 455 800
* 799 1
+ 239 802
= 801 803
imp 804 82
all 805
imp 806 82
imp 807 82
all 808
imp 809 82
* 105 17
* 643 811
+ 239 812
= 813 791
imp 814 82
all 815
imp 816 82
spec 808 62 392
* 455 62
+ 120 819
* 455 63
+ 105 821
= 820 822
spec 815 63 392
= 813 1
* 455 17
* 826 5
+ 120 827
* 643 105
* 829 17
+ 239 830
= 831 1
+ 239 826
= 833 1
= 629 1
* 826 1
+ 105 836
* 829 5
+ 120 838
= 839 1
* 17 455
* 1 841
+ 842 105
* 643 128
+ 120 844
= 1 845
= 845 1
+ 105 842
+ 1 120
= 121 849
spec 15 105 392
spec 850 842 851
= 845 121
= 844 1
* 455 421
* 5 105
* 643 856
= 857 1
* 1 826
* 5 829
= 860 52
* 1 643
= 646 862
spec 59 455 392
spec 863 17 864
refl 859
law 866
subst 861 826 841 865 867
* 1 455
* 869 17
* 5 643
* 871 1
* 5 646
= 872 873
spec 79 1 392
spec 78 455 875
spec 874 17 876
* 458 17
* 644 105
= 879 742
spec 863 1 864
refl 878
law 882
subst 880 458 869 881 883
= 1 879
* 644 1
* 643 52
= 886 887
* 800 1
* 799 52
= 889 890
all 891
spec 79 455 392
spec 892 1 893
spec 888 17 894
subst 885 878 855 895 883
subst 858 878 870 884 896
subst 858 870 859 877 897
subst 858 859 842 868 898
= 844 646
refl 821
law 901
subst 900 63 421 745 902
subst 854 855 842 899 903
refl 822
law 905
subst 853 821 842 904 906
subst 847 848 843 852 907
subst 846 822 843 908 906
= 839 121
= 838 1
* 841 1
* 105 643
* 913 5
= 914 1
* 17 869
* 105 871
= 917 1
* 421 455
* 856 1
* 5 200
= 920 921
spec 78 17 875
spec 922 455 923
* 63 455
* 128 643
= 926 862
refl 925
law 928
subst 927 63 421 745 929
= 1 926
* 128 1
* 105 52
= 932 933
* 273 1
* 120 52
= 935 936
all 937
spec 79 17 392
spec 938 1 939
spec 934 455 940
subst 931 925 916 941 929
subst 918 925 919 930 942
subst 918 919 842 924 943
* 17 458
* 105 644
= 946 200
refl 945
law 948
subst 947 458 869 881 949
* 913 1
* 105 646
= 951 952
spec 938 455 939
spec 953 1 954
subst 915 945 916 950 955
subst 915 916 842 944 956
= 838 57
refl 836
law 959
subst 958 826 841 865 960
subst 911 912 842 957 961
refl 837
law 963
subst 910 836 842 962 964
subst 840 848 843 852 965
subst 840 843 822 909 966
+ 120 57
= 629 968
= 1 829
refl 826
law 971
subst 970 826 239 392 972
refl 243
law 974
subst 969 239 826 973 975
subst 835 837 822 967 976
subst 834 243 822 977 392
+ 239 421
= 831 979
refl 828
law 981
subst 980 826 239 392 982
subst 832 241 822 978 983
* 5 841
+ 985 120
= 1 831
+ 120 985
+ 239 1
+ 1 239
= 989 990
spec 15 120 392
spec 991 985 992
= 831 989
= 830 1
* 841 5
* 913 17
= 997 1
* 5 455
* 17 999
* 17 643
* 105 1001
= 1002 1
* 396 455
* 342 1
* 17 200
= 1005 1006
all 934
spec 79 5 392
spec 1008 17 1009
spec 1007 455 1010
* 62 455
* 811 643
= 1013 862
spec 743 5 744
refl 1012
law 1016
subst 1014 62 396 1015 1017
= 1 1013
* 811 1
* 105 63
= 1020 1021
spec 938 5 939
spec 1022 455 1023
subst 1019 1012 1000 1024 1017
subst 1003 1012 1004 1018 1025
subst 1003 1004 985 1011 1026
* 17 456
* 643 17
* 105 1029
= 1030 200
spec 863 5 864
refl 1028
law 1033
subst 1031 456 999 1032 1034
spec 953 5 954
subst 998 1028 1000 1035 1036
subst 998 1000 985 1027 1037
= 830 421
refl 827
law 1040
subst 1039 826 841 865 1041
subst 995 996 985 1038 1042
subst 994 827 985 1043 982
subst 832 988 986 993 1044
subst 987 828 986 1045 982
= 813 989
= 812 1
* 455 396
* 643 342
= 1050 1
* 5 826
* 17 829
= 1053 63
refl 1052
law 1055
subst 1054 826 841 865 1056
* 999 17
* 1001 1
* 17 646
= 1059 1060
spec 1008 455 1009
spec 1061 17 1062
* 456 17
* 1029 105
= 1065 742
refl 1064
law 1067
subst 1066 456 999 1032 1068
= 1 1065
* 1029 1
* 643 63
= 1071 1072
spec 892 5 893
spec 1073 17 1074
subst 1070 1064 1049 1075 1068
subst 1051 1064 1058 1069 1076
subst 1051 1058 1052 1063 1077
subst 1051 1052 985 1057 1078
= 812 646
refl 819
law 1081
subst 1080 62 396 1015 1082
subst 1048 1049 985 1079 1083
refl 820
law 1085
subst 1047 819 985 1084 1086
subst 825 988 986 993 1087
subst 825 986 828 1046 1088
subst 825 828 822 984 1089
mp 823 824 1090
intro 1091
mp 817 818 1092
intro 1093
mp 810 392 1094
intro 1095
gen 1096
mp 246 392 1097
intro 1098
dne 1099
mp 798 392 1100
intro 1101
gen 1102
mp 249 392 1103
intro 1104
dne 1105
mp 789 392 1106
intro 1107
gen 1108
mp 299 392 1109
intro 1110
dne 1111
intro 1112
intro 1113
gen 1114
gen 1115
gen 1116
gen 1117
mp 306 782 1118
intro 1119
= 629 671
imp 1121 82
all 1122
imp 1123 82
imp 1124 82
all 1125
imp 1126 82
spec 1125 1 392
= 276 274
spec 619 5 392
* 239 17
+ 120 1131
= 1 1132
refl 274
law 1134
subst 1133 274 276 392 1135
mp 1129 1130 1136
intro 1137
mp 621 1128 1138
intro 1139
mp 1127 392 1140
intro 1141
gen 1142
mp 279 392 1143
intro 1144
dne 1145
mp 624 392 1146
intro 1147
gen 1148
mp 282 392 1149
intro 1150
dne 1151
intro 1152
gen 1153
gen 1154
gen 1155
mp 296 1120 1156
intro 1157
= 663 500
imp 1159 82
all 1160
imp 1161 82
imp 1162 82
all 1163
imp 1164 82
+ 455 644
= 1166 791
imp 1167 82
all 1168
imp 1169 82
imp 1170 82
all 1171
imp 1172 82
+ 643 800
= 1174 803
imp 1175 82
all 1176
imp 1177 82
imp 1178 82
all 1179
imp 1180 82
v n9
* 1182 5
+ 799 1183
* 1182 1
+ 455 1185
= 1184 1186
imp 1187 82
all 1188
imp 1189 82
imp 1190 82
all 1191
imp 1192 82
+ 120 17
* 799 1194
+ 643 1195
= 1196 803
imp 1197 82
all 1198
imp 1199 82
spec 1191 139 392
* 643 139
+ 455 1202
* 643 25
+ 120 1204
= 1203 1205
spec 1198 25 392
= 1196 1
+ 455 829
+ 1209 644
* 799 120
+ 643 1211
* 799 17
+ 1212 1213
= 1214 1
+ 239 1029
+ 1216 644
* 799 105
+ 455 1218
+ 1219 1213
= 1220 1
+ 790 1029
+ 455 1213
+ 1223 1218
= 1224 1
+ 791 1029
+ 239 800
+ 1227 1218
= 1228 1
+ 1001 120
+ 862 1230
* 799 139
+ 239 1232
= 1 1233
= 1233 1
+ 862 1001
+ 120 1236
* 5 799
* 105 799
+ 1238 1239
+ 239 1240
= 1241 1
+ 120 1001
+ 862 1243
+ 239 1239
+ 1238 1245
+ 1238 1
= 1246 1247
spec 991 1001 992
refl 1244
law 1250
subst 1248 1243 1230 1249 1251
+ 239 1247
+ 1238 989
= 1253 1254
+ 455 8
+ 455 1
+ 5 1257
= 1256 1258
all 1259
spec 34 120 392
spec 1260 862 1261
spec 1255 1001 1262
subst 1242 1244 1231 1252 1263
= 1233 989
= 1232 1
* 643 42
+ 5 105
* 799 1268
= 1269 1
+ 646 1029
+ 800 1218
= 1272 1
+ 862 1029
+ 1238 1218
= 1275 1247
* 1 799
= 802 1277
spec 59 643 392
spec 1278 17 1279
refl 1274
law 1281
subst 1276 1029 1001 1280 1282
+ 1 1218
= 1272 1284
spec 1278 1 1279
refl 1271
law 1287
subst 1285 646 862 1286 1288
subst 1273 1274 1236 1283 1289
* 799 8
+ 800 802
= 1291 1292
* 1182 8
+ 1183 1185
= 1294 1295
all 1296
spec 67 643 392
spec 1297 1 1298
spec 1293 17 1299
subst 1270 1271 1236 1290 1300
= 1232 802
spec 417 1 418
refl 1204
law 1304
subst 1302 25 42 1303 1305
subst 1266 1267 1236 1301 1306
refl 1205
law 1308
subst 1265 1204 1236 1307 1309
subst 1235 1237 1231 1264 1310
subst 1234 1205 1231 1311 1309
+ 862 120
+ 1313 1001
+ 1238 239
+ 1315 1239
= 1316 1
+ 1315 1
= 1318 1254
* 17 1182
+ 1320 5
+ 1321 1
+ 1320 8
= 1322 1323
all 1324
spec 23 862 392
spec 1325 120 1326
spec 1319 1001 1327
subst 1317 1244 1231 1252 1328
+ 1313 1029
+ 1315 1218
= 1331 1318
refl 1330
law 1333
subst 1332 1029 1001 1280 1334
= 1228 1284
= 1227 1
+ 120 862
spec 991 862 992
= 1227 989
refl 791
law 1341
subst 1340 646 862 1286 1342
subst 1337 1338 1313 1339 1343
refl 1226
law 1345
subst 1336 791 1313 1344 1346
subst 1229 1330 1314 1335 1347
subst 1229 1314 1231 1329 1348
subst 1229 1231 1205 1312 1349
= 1224 1284
refl 1222
law 1352
subst 1351 790 791 392 1353
subst 1225 1226 1205 1350 1354
+ 1001 239
+ 871 1356
= 1 1224
+ 871 239
+ 1359 1001
* 17 799
+ 1361 455
+ 1362 1239
= 1363 1
+ 239 1001
+ 871 1365
+ 455 1239
+ 1361 1367
+ 1361 1
= 1368 1369
+ 1 455
= 1257 1371
spec 15 239 392
spec 1372 1001 1373
refl 1366
law 1375
subst 1370 1365 1356 1374 1376
+ 1362 1
+ 1361 1257
= 1378 1379
* 105 1182
+ 1381 5
+ 1382 1
+ 1381 8
= 1383 1384
all 1385
spec 23 871 392
spec 1386 239 1387
spec 1380 1001 1388
subst 1364 1366 1357 1377 1389
+ 1359 1029
+ 1362 1218
= 1392 1378
refl 1391
law 1394
subst 1393 1029 1001 1280 1395
= 1223 1
+ 239 871
spec 1372 871 1373
= 1223 1257
spec 1278 5 1279
refl 790
law 1402
subst 1400 644 871 1401 1403
subst 1397 1398 1359 1399 1404
subst 1351 790 1359 1405 1353
subst 1225 1391 1360 1396 1406
subst 1225 1360 1357 1390 1407
subst 1358 1222 1357 1408 1353
+ 1356 871
+ 1239 455
+ 1411 1361
= 1412 1
+ 1001 1359
+ 1239 1369
+ 1239 1
+ 1361 1416
= 1415 1417
* 120 1182
+ 1419 8
+ 1419 1
+ 5 1421
= 1420 1422
all 1423
spec 34 1001 392
spec 1424 871 1425
spec 1418 239 1426
+ 1001 1398
+ 455 1361
+ 1239 1429
= 1430 1416
refl 1428
law 1432
subst 1431 1398 1359 1399 1433
+ 1411 1
+ 1239 1257
= 1435 1436
+ 1419 5
+ 1438 1
= 1439 1420
all 1440
spec 23 1001 392
spec 1441 239 1442
spec 1437 871 1443
subst 1413 1428 1414 1434 1444
subst 1413 1414 1357 1427 1445
+ 1356 644
+ 1411 1213
= 1448 1435
refl 1447
law 1450
subst 1449 644 871 1401 1451
+ 1 1213
= 1220 1453
= 1219 1
= 1219 1257
refl 1216
law 1457
subst 1456 1029 1001 1280 1458
subst 1455 1365 1356 1374 1459
refl 1217
law 1461
subst 1454 1216 1356 1460 1462
subst 1221 1447 1410 1452 1463
subst 1221 1410 1357 1446 1464
subst 1221 1357 1222 1409 1465
subst 1221 1222 1205 1355 1466
= 1214 1453
refl 1210
law 1469
subst 1468 1209 1216 392 1470
subst 1215 1217 1205 1467 1471
+ 913 455
+ 871 1473
= 1 1214
+ 1473 871
* 120 799
+ 1477 643
+ 1478 1361
= 1479 1
+ 871 455
+ 913 1481
+ 1477 1369
+ 1477 1
+ 1361 1484
= 1483 1485
* 239 1182
+ 1487 8
+ 1487 1
+ 5 1489
= 1488 1490
all 1491
spec 34 913 392
spec 1492 871 1493
spec 1486 455 1494
+ 455 871
+ 913 1496
+ 643 1361
+ 1477 1498
= 1499 1484
+ 643 1
+ 1 643
= 1501 1502
spec 15 455 392
spec 1503 871 1504
refl 1497
law 1506
subst 1500 1496 1481 1505 1507
+ 1478 1
+ 1477 1501
= 1509 1510
+ 1487 5
+ 1512 1
= 1513 1488
all 1514
spec 23 913 392
spec 1515 455 1516
spec 1511 871 1517
subst 1480 1497 1482 1508 1518
subst 1480 1482 1474 1495 1519
+ 1473 644
+ 1478 1213
= 1522 1509
refl 1521
law 1524
subst 1523 644 871 1401 1525
= 1212 1
+ 455 913
spec 1503 913 1504
= 1212 1501
spec 1278 105 1279
refl 1209
law 1532
subst 1530 829 913 1531 1533
subst 1527 1528 1473 1529 1534
subst 1468 1209 1473 1535 1470
subst 1215 1521 1476 1526 1536
subst 1215 1476 1474 1520 1537
subst 1475 1210 1474 1538 1470
+ 871 913
+ 455 1540
+ 1361 1477
+ 643 1542
= 1543 1
+ 871 1528
+ 643 1477
+ 1361 1546
= 1547 1369
refl 1545
law 1549
subst 1548 1528 1473 1529 1550
+ 643 1369
+ 1361 1501
= 1552 1553
+ 799 8
+ 799 1
+ 5 1556
= 1555 1557
all 1558
spec 34 455 392
spec 1559 871 1560
spec 1554 913 1561
subst 1544 1545 1474 1551 1562
= 1196 1501
= 1195 1
* 643 1268
+ 17 120
* 799 1567
= 1568 1
+ 644 829
+ 1213 1211
= 1571 1
+ 871 829
+ 1361 1211
= 1574 1369
refl 1573
law 1576
subst 1575 829 913 1531 1577
+ 1 1211
= 1571 1579
refl 1570
law 1581
subst 1580 644 871 1401 1582
subst 1572 1573 1540 1578 1583
* 799 25
+ 1213 802
= 1585 1586
spec 1297 5 1298
spec 1587 105 1588
subst 1569 1570 1540 1584 1589
= 1195 802
spec 850 5 851
refl 1202
law 1593
subst 1591 139 1268 1592 1594
subst 1565 1566 1540 1590 1595
refl 1203
law 1597
subst 1564 1202 1540 1596 1598
subst 1208 1541 1474 1563 1599
subst 1208 1474 1210 1539 1600
subst 1208 1210 1205 1472 1601
mp 1206 1207 1602
intro 1603
mp 1200 1201 1604
intro 1605
mp 1193 392 1606
intro 1607
gen 1608
mp 794 392 1609
intro 1610
dne 1611
mp 1181 392 1612
intro 1613
gen 1614
mp 797 392 1615
intro 1616
dne 1617
mp 1173 392 1618
intro 1619
gen 1620
mp 246 392 1621
intro 1622
dne 1623
mp 1165 392 1624
intro 1625
gen 1626
mp 249 392 1627
intro 1628
dne 1629
intro 1630
intro 1631
gen 1632
gen 1633
gen 1634
gen 1635
mp 272 1158 1636
intro 1637
+ 105 126
= 275 1639
imp 1640 82
all 1641
imp 1642 82
= 275 126
imp 1644 82
all 1645
imp 1646 82
= 242 5
imp 1648 82
all 1649
imp 1650 82
+ 120 5
= 242 1652
imp 1653 82
all 1654
imp 1655 82
= 242 120
imp 1657 82
all 1658
imp 1659 82
imp 1656 1660
imp 1651 1661
= 458 5
imp 1663 82
all 1664
imp 1665 82
= 458 18
imp 1667 82
all 1668
imp 1669 82
= 458 17
imp 1671 82
all 1672
imp 1673 82
imp 1670 1674
imp 1666 1675
all 1676
spec 221 105 392
spec 1677 17 1678
spec 1662 128 1679
= 128 128
spec 1645 5 392
refl 128
law 1683
mp 1681 1682 1684
intro 1685
mp 1647 1680 1686
= 200 223
spec 1641 1 392
= 273 1
= 1 1639
refl 223
law 1692
subst 1691 223 224 392 1693
+ 0 273
= 1 1695
= 1695 1
+ 0 742
spec 3 742 392
= 1695 2
* 1 120
= 275 1701
spec 59 105 392
spec 1702 1 1703
refl 224
law 1705
subst 1700 200 742 1704 1706
subst 1697 1698 742 1699 1707
subst 1696 224 742 1708 1706
subst 1690 742 224 1709 1704
subst 1690 224 223 1694 1710
mp 1688 1689 1711
intro 1712
mp 1643 1687 1713
mp 300 392 1714
intro 1715
gen 1716
mp 227 392 1717
intro 1718
dne 1719
mp 204 392 1720
intro 1721
gen 1722
mp 230 392 1723
intro 1724
dne 1725
intro 1726
gen 1727
gen 1728
mp 238 1638 1729
intro 1730
+ 5 17
= 200 1732
imp 1733 82
all 1734
imp 1735 82
= 275 17
imp 1737 82
all 1738
imp 1739 82
= 275 18
imp 1741 82
all 1742
imp 1743 82
= 275 5
imp 1745 82
all 1746
imp 1747 82
imp 1744 1748
imp 1740 1749
= 242 17
imp 1751 82
all 1752
imp 1753 82
= 242 18
imp 1755 82
all 1756
imp 1757 82
imp 1758 1651
imp 1754 1759
all 1760
spec 216 17 392
spec 1761 1 1762
spec 1750 5 1763
mp 212 1764 392
= 25 42
spec 15 5 392
spec 1766 1 1767
subst 1748 8 13 1768 392
mp 1736 1765 1769
intro 1770
intro 1771
gen 1772
gen 1773
gen 1774
mp 222 1731 1775
intro 1776
+ 105 17
= 275 1778
imp 1779 82
all 1780
= 242 105
imp 1782 82
all 1783
imp 1784 82
+ 120 105
+ 1786 1
= 1787 120
imp 1788 82
all 1789
imp 1790 82
= 17 0
= 1 105
refl 17
law 1794
subst 1793 17 0 392 1795
spec 85 120 392
subst 1666 0 17 1796 1797
intro 1798
= 106 0
imp 1800 82
all 1801
imp 1802 82
spec 198 17 392
+ 105 120
+ 1805 1
+ 0 120
= 1806 1807
imp 1808 82
all 1809
imp 1810 82
+ 1652 1
+ 0 5
= 1812 1813
imp 1814 82
all 1815
imp 1816 82
= 121 0
imp 1818 82
all 1819
imp 1820 82
imp 1817 1821
+ 239 5
+ 1823 1
= 1824 18
imp 1825 82
all 1826
imp 1827 82
= 989 17
imp 1829 82
all 1830
imp 1831 82
imp 1828 1832
all 1833
spec 147 17 392
spec 1834 0 1835
spec 1822 105 1836
= 1787 1807
imp 1838 82
all 1839
imp 1840 82
= 1806 1786
imp 1842 82
all 1843
imp 1844 82
+ 120 239
+ 1846 1
+ 239 120
= 1847 1848
imp 1849 82
all 1850
imp 1851 82
+ 1848 1
= 1853 5
imp 1854 82
all 1855
imp 1856 82
= 1847 5
imp 1858 82
all 1859
imp 1860 82
imp 1857 1861
imp 1852 1862
+ 0 105
+ 239 455
+ 1865 1
= 1866 17
imp 1867 82
all 1868
imp 1869 82
= 1866 5
imp 1871 82
all 1872
imp 1873 82
imp 101 1874
imp 1870 1875
all 1876
+ 17 105
spec 118 1878 392
spec 1877 1778 1879
spec 1863 1864 1880
= 1878 1778
= 1805 1
imp 1883 1861
spec 103 1878 392
spec 1884 1778 1885
= 1 1786
spec 850 17 851
refl 1778
law 1889
subst 1887 1778 1878 1888 1890
mp 1882 1886 1891
mp 1845 1881 1892
= 121 1807
imp 1894 82
all 1895
imp 1896 82
= 1853 239
imp 1898 82
all 1899
imp 1900 82
= 989 5
imp 1902 82
all 1903
imp 1904 82
imp 1905 1857
imp 1901 1906
+ 455 239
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
spec 118 1778 392
spec 1920 105 1921
spec 1907 1864 1922
mp 1791 1923 392
= 105 1864
= 120 1
imp 1926 1905
spec 103 105 392
spec 1927 1864 1928
= 1 1807
spec 3 105 392
refl 1864
law 1932
subst 1930 1864 105 1931 1933
mp 1925 1929 1934
mp 1897 1924 1935
mp 1841 1893 1936
mp 1811 1837 1937
mp 1803 1804 1938
mp 1792 1799 1939
intro 1940
+ 240 1
= 1942 120
imp 1943 82
all 1944
imp 1945 82
= 1787 240
imp 1947 82
all 1948
imp 1949 82
= 1853 826
imp 1951 82
all 1952
imp 1953 82
+ 826 1
= 1955 5
imp 1956 82
all 1957
imp 1958 82
imp 1959 1857
imp 1954 1960
spec 1920 275 1921
spec 1961 105 1962
= 1778 275
= 1786 1
imp 1965 1857
spec 103 1778 392
spec 1966 275 1967
= 1 240
refl 275
law 1970
subst 1969 275 1778 392 1971
mp 1964 1968 1972
mp 1950 1963 1973
+ 1131 1
= 1975 120
imp 1976 82
all 1977
imp 1978 82
= 1942 1131
imp 1980 82
all 1981
imp 1982 82
* 455 105
= 1955 1984
imp 1985 82
all 1986
imp 1987 82
+ 1984 1
= 1989 5
imp 1990 82
all 1991
imp 1992 82
imp 1993 1959
imp 1988 1994
+ 829 1
= 1996 17
imp 1997 82
all 1998
imp 1999 82
= 1996 5
imp 2001 82
all 2002
imp 2003 82
imp 101 2004
imp 2000 2005
all 2006
spec 118 275 392
spec 2007 273 2008
spec 1995 105 2009
= 989 239
imp 2011 82
all 2012
imp 2013 82
= 1257 455
imp 2015 82
all 2016
imp 2017 82
= 1955 456
imp 2019 82
all 2020
imp 2021 82
imp 101 2022
imp 2018 2023
= 1501 643
imp 2025 82
all 2026
imp 2027 82
+ 1029 1
= 2029 644
imp 2030 82
all 2031
imp 2032 82
imp 101 2033
imp 2028 2034
all 2035
= 1556 105
imp 2037 82
all 2038
imp 2039 82
+ 1213 1
= 2041 128
imp 2042 82
all 2043
imp 2044 82
imp 101 2045
imp 2040 2046
all 2047
all 2048
spec 137 120 392
spec 2049 120 2050
spec 2036 1 2051
spec 2024 5 2052
spec 90 120 392
mp 2014 2053 2054
imp 114 82
= 8 105
imp 2057 82
all 2058
imp 2059 82
imp 2056 2060
spec 179 5 392
spec 2061 1 2062
mp 173 2063 392
mp 177 2055 2064
mp 1983 2010 2065
= 273 105
= 1131 1
imp 2068 1993
spec 103 273 392
spec 2069 105 2070
mp 2067 2071 392
mp 1979 2066 2072
mp 1946 1974 2073
mp 1791 1941 2074
mp 1785 392 2075
intro 2076
= 458 120
imp 2078 82
all 2079
imp 2080 82
spec 2079 1 392
= 490 1786
+ 1 456
= 2084 849
= 456 120
imp 2085 2086
+ 1 1029
= 2088 13
= 1029 5
imp 2089 2090
all 2091
spec 46 242 392
spec 2092 105 2093
spec 2087 120 2094
= 663 1
+ 1131 242
+ 1984 456
= 2098 1
* 239 25
* 455 139
= 2101 1
= 2101 458
refl 2100
law 2104
subst 2103 25 5 392 2105
subst 2102 240 1786 392 2106
= 1 2101
* 455 106
+ 1984 458
= 2109 2110
* 643 8
+ 644 646
= 2112 2113
all 2114
spec 67 239 392
spec 2115 17 2116
spec 2111 1 2117
subst 2108 2100 2097 2118 2105
subst 2099 2100 1786 2107 2119
= 663 2084
= 1 1984
refl 1131
law 2123
subst 2122 1131 120 392 2124
refl 490
law 2126
subst 2121 120 1131 2125 2127
subst 2096 2097 1786 2120 2128
mp 2083 2095 2129
mp 1782 2082 2130
intro 2131
mp 2081 392 2132
intro 2133
gen 2134
mp 100 392 2135
intro 2136
dne 2137
mp 1785 392 2138
intro 2139
mp 173 2077 2140
intro 2141
dne 2142
mp 1785 392 2143
intro 2144
gen 2145
mp 1781 392 2146
intro 2147
dne 2148
mp 1740 392 2149
intro 2150
gen 2151
mp 203 392 2152
intro 2153
dne 2154
intro 2155
intro 2156
gen 2157
gen 2158
gen 2159
mp 217 1777 2160
intro 2161
spec 192 1 392
spec 191 0 2163
mp 197 2164 392
spec 95 1 392
mp 95 2165 2166
intro 2167
gen 2168
mp 199 2162 2169
intro 2170
= 150 17
imp 2172 82
all 2173
imp 2174 82
spec 162 5 392
s 105
+ 2177 1
= 2178 17
imp 2179 82
all 2180
imp 2181 82
= 2178 5
imp 2183 82
all 2184
imp 2185 82
imp 101 2186
imp 2182 2187
s 120
+ 2189 1
= 2190 17
imp 2191 82
all 2192
imp 2193 82
= 2190 5
imp 2195 82
all 2196
imp 2197 82
imp 101 2198
imp 2194 2199
all 2200
spec 118 6 392
spec 2201 1 2202
spec 2188 5 2203
imp 734 82
imp 2205 2186
imp 114 2206
spec 188 5 392
spec 2207 1 2208
mp 101 2209 392
mp 181 2210 392
mp 185 2204 2211
mp 177 2212 392
mp 2175 2176 2213
intro 2214
dne 2215
intro 2216
intro 2217
gen 2218
gen 2219
mp 193 2171 2220
intro 2221
spec 171 1 392
mp 165 2223 392
= 2190 105
imp 2225 82
all 2226
imp 2227 82
spec 2226 1 392
+ 2189 5
= 2230 1
= 1 1194
refl 139
law 2233
subst 2232 139 17 392 2234
subst 1793 17 139 2235 1795
= 2230 121
= 1 17
refl 5
law 2239
subst 2238 5 166 392 2240
+ 318 416
+ 105 166
+ 120 6
= 1 2244
= 2244 1
+ 318 1
+ 105 2247
+ 318 5
+ 120 2249
= 2250 1
+ 318 106
+ 318 1652
= 2253 2247
spec 850 1 851
refl 2252
law 2256
subst 2254 106 416 2255 2257
+ 120 2247
+ 318 121
= 2259 2260
+ 239 8
+ 5 989
= 2262 2263
all 2264
spec 34 105 392
spec 2265 318 2266
spec 2261 1 2267
subst 2251 2252 2242 2258 2268
= 2244 121
= 6 1
+ 1 318
spec 15 1 392
spec 14 318 2273
+ 5 318
= 1 2275
= 2275 1
+ 1 0
s 2278
s 757
= 2280 166
add0 1
law 2282
refl 2279
law 2284
subst 2281 2278 1 2283 2285
addS 1 0
law 2287
subst 2277 2279 166 2286 2288
refl 2272
law 2290
subst 2276 2272 166 2289 2291
subst 2271 2272 2247 2274 2292
refl 2243
law 2294
subst 2270 166 2247 2293 2295
subst 2246 2248 2242 2269 2296
subst 2245 2243 2242 2297 2295
+ 318 105
+ 2299 1
+ 318 120
+ 2301 5
= 2302 1
+ 2301 1
= 2304 2260
+ 2249 1
+ 318 8
= 2306 2307
all 2308
spec 23 318 392
spec 2309 105 2310
spec 2305 1 2311
subst 2303 2252 2242 2258 2312
= 2230 13
= 2189 1
+ 105 318
spec 850 318 851
+ 120 318
= 1 2318
= 2318 1
+ 105 0
s 2321
+ 120 0
s 2323
= 2324 166
add0 105
law 2326
refl 2322
law 2328
subst 2325 2321 105 2327 2329
addS 105 0
law 2331
subst 2320 2322 2177 2330 2332
refl 2316
law 2334
subst 2319 2316 2177 2333 2335
subst 2315 2316 2299 2317 2336
refl 2178
law 2338
subst 2314 2177 2299 2337 2339
subst 2231 2300 2242 2313 2340
subst 2231 2242 2243 2298 2341
subst 2237 166 5 2241 2342
subst 2231 139 17 2236 2343
mp 2179 2229 2344
intro 2345
mp 2228 392 2346
intro 2347
gen 2348
mp 169 2224 2349
intro 2350
dne 2351
mp 2182 392 2352
intro 2353
= 105 1
= 105 106
= 1 5
refl 1
law 2358
subst 2357 1 0 392 2359
= 1 2321
+ 17 0
add0 17
law 2363
refl 2362
law 2365
subst 2361 2362 17 2364 2366
subst 2356 0 1 2360 2367
subst 2355 25 5 392 2368
mp 37 392 2369
intro 2370
dne 2371
mp 2182 392 2372
intro 2373
mp 165 2354 2374
intro 2375
dne 2376
mp 2182 392 2377
intro 2378
gen 2379
mp 100 392 2380
intro 2381
dne 2382
intro 2383
intro 2384
gen 2385
gen 2386
mp 189 2222 2387
intro 2388
imp 185 82
= 8 149
imp 2391 82
all 2392
imp 2393 82
imp 2390 2394
all 2395
imp 179 2396
all 2397
imp 95 82
imp 2399 197
all 2400
ind 179
mp 95 392 2166
intro 2403
dne 2404
intro 2405
gen 2406
mp 2401 2402 2407
= 25 2177
imp 2409 82
all 2410
imp 2411 82
= 8 2189
imp 2413 82
all 2414
imp 2415 82
spec 156 1 392
spec 155 17 2417
= 121 5
imp 2419 82
all 2420
imp 2421 82
imp 2422 82
= 8 120
imp 2424 82
all 2425
imp 2426 82
imp 2423 2427
spec 2428 1 392
= 2190 6
imp 2430 82
all 2431
imp 2432 82
imp 2422 2433
spec 156 17 392
spec 2434 1 2435
mp 114 2436 392
subst 2198 166 5 2241 2437
mp 2182 392 2438
intro 2439
mp 2056 2429 2440
mp 2060 2418 2441
subst 2416 166 5 2241 2442
mp 2412 392 2443
intro 2444
gen 2445
mp 169 2224 2446
intro 2447
dne 2448
mp 2394 392 2449
intro 2450
= 8 2177
imp 2452 82
all 2453
imp 2454 82
spec 95 6 392
subst 2455 0 1 2360 2456
mp 2394 392 2457
intro 2458
mp 165 2451 2459
intro 2460
dne 2461
intro 2462
gen 2463
intro 2464
gen 2465
mp 2398 2408 2466
mp 180 2389 2467
intro 2468
= 166 0
imp 2470 82
= 6 166
imp 2472 82
all 2473
imp 2474 82
imp 2471 2475
imp 171 2476
all 2477
= 0 0
imp 2479 82
= 0 166
imp 2481 82
all 2482
imp 2483 82
imp 2480 2484
ind 171
refl 0
law 2487
mp 2479 392 2488
intro 2489
dne 2490
intro 2491
mp 2485 2486 2492
= 166 166
spec 2473 1 392
refl 166
law 2496
mp 2494 2495 2497
intro 2498
intro 2499
intro 2500
gen 2501
mp 2478 2493 2502
mp 172 2469 2503
intro 2504
nz 1
law 2506
+ 5 166
= 2508 757
+ 1 6
= 2510 2278
= 6 0
imp 2511 2512
+ 1 149
= 2514 13
= 149 5
imp 2515 2516
all 2517
spec 46 166 392
spec 2518 0 2519
spec 2513 5 2520
+ 17 6
= 2522 1
+ 149 5
= 2524 1
= 1 2362
refl 757
law 2527
subst 2526 757 5 759 2528
subst 2525 5 757 2529 392
+ 318 13
= 1 2524
+ 318 17
+ 2533 5
= 2534 1
+ 318 18
= 2536 2247
refl 2307
law 2538
subst 2537 8 13 1768 2539
+ 2533 1
+ 318 25
= 2541 2542
spec 2309 5 2310
spec 2543 1 2544
subst 2535 2307 2531 2540 2545
= 2524 13
= 149 1
spec 1766 318 1767
+ 17 318
= 1 2550
= 2550 1
s 2362
= 2553 166
refl 2280
law 2555
subst 2554 757 5 759 2556
addS 5 0
law 2558
subst 2552 2280 6 2557 2559
refl 2275
law 2561
subst 2551 2275 6 2560 2562
subst 2548 2275 2249 2549 2563
refl 7
law 2565
subst 2547 6 2249 2564 2566
subst 2525 2306 2531 2546 2567
subst 2532 7 2531 2568 2566
+ 5 2247
+ 17 2249
= 2571 1
+ 17 2247
= 2573 2542
+ 105 8
+ 5 106
= 2575 2576
all 2577
spec 34 5 392
spec 2578 318 2579
spec 2574 1 2580
subst 2572 2307 2531 2540 2581
= 2522 25
refl 2508
law 2584
subst 2583 166 2247 2293 2585
subst 2523 2570 2531 2582 2586
subst 2523 2531 7 2569 2587
subst 2523 7 757 2530 2588
mp 2509 2521 2589
mp 2470 2507 2590
mp 82 392 2591
intro 2592
gen 2593
mp 160 392 2594
intro 2595
dne 2596
intro 2597
gen 2598
mp 163 2505 2599
intro 2600
= 2178 149
imp 2602 82
all 2603
imp 2604 82
spec 2603 1 392
+ 2177 5
= 2607 166
= 1 139
refl 25
law 2610
subst 2609 25 5 392 2611
subst 2238 5 25 2612 2240
= 2607 1
+ 318 42
s 25
s 139
= 1 2617
= 2617 1
+ 42 318
+ 1268 318
= 2621 1
+ 1 2533
= 2570 2307
spec 34 1 392
spec 33 318 2625
spec 2624 17 2626
+ 1 2550
+ 5 2316
= 2629 8
spec 417 318 418
refl 2628
law 2632
subst 2630 2550 2533 2631 2633
+ 1268 1
= 2635 2576
spec 23 1 392
spec 22 17 2637
spec 2636 318 2638
subst 2622 2628 2623 2634 2639
subst 2622 2623 2615 2627 2640
s 42
= 1 2621
+ 42 0
s 2644
+ 1268 0
s 2646
= 2647 166
add0 42
law 2649
refl 2645
law 2651
subst 2648 2644 42 2650 2652
addS 42 0
law 2654
subst 2622 2645 2642 2653 2655
refl 2620
law 2657
subst 2643 2620 2642 2656 2658
= 2617 166
refl 2616
law 2661
subst 2660 25 42 1303 2662
subst 2619 2642 2620 2659 2663
subst 2619 2620 2615 2641 2664
subst 2618 2616 2615 2665 2662
+ 2299 5
= 2667 1
+ 318 139
= 2669 2247
refl 2542
law 2671
subst 2670 25 42 1303 2672
= 2300 2252
spec 2309 17 2310
spec 2674 1 2675
subst 2668 2542 2615 2673 2676
= 2607 13
= 2177 1
= 1 2316
= 2316 1
= 2322 166
refl 2553
law 2683
subst 2682 2362 17 2364 2684
addS 17 0
law 2686
subst 2681 2553 149 2685 2687
refl 2550
law 2689
subst 2680 2550 149 2688 2690
subst 2679 2550 2533 2631 2691
refl 150
law 2693
subst 2678 149 2533 2692 2694
subst 2614 2541 2615 2677 2695
subst 2614 2615 2616 2666 2696
subst 2608 25 5 2613 2697
mp 151 2606 2698
intro 2699
mp 2605 392 2700
intro 2701
gen 2702
mp 100 392 2703
intro 2704
dne 2705
intro 2706
gen 2707
gen 2708
mp 157 2601 2709
intro 2710
spec 123 1 392
+ 106 5
= 2713 18
= 1812 106
= 1652 105
imp 2715 2716
+ 239 17
+ 2718 1
= 2719 8
= 2718 5
imp 2720 2721
all 2722
spec 40 106 392
spec 2723 17 2724
spec 2717 5 2725
+ 1652 17
= 2727 1
+ 1 1268
+ 1194 5
= 1 2730
= 2730 1
+ 1567 5
= 2733 1
+ 5 416
spec 2578 1 2579
spec 32 105 2736
+ 17 1652
= 2738 25
refl 2576
law 2740
subst 2739 106 416 2255 2741
+ 1567 1
+ 17 121
= 2743 2744
= 140 2575
all 2746
spec 23 5 392
spec 2747 105 2748
spec 2745 1 2749
subst 2734 2576 2735 2742 2750
subst 2734 2735 2729 2737 2751
= 2730 13
refl 140
law 2754
subst 2753 139 1268 1592 2755
subst 2732 2635 2729 2752 2756
subst 2731 140 2729 2757 2755
+ 416 5
+ 5 120
+ 2760 17
= 2761 1
+ 1 139
+ 5 1194
= 2764 8
refl 2763
law 2766
subst 2765 139 1268 1592 2767
+ 2760 1
+ 5 121
= 2769 2770
spec 22 105 2637
spec 2771 5 2772
subst 2762 2763 2729 2768 2773
= 2727 42
refl 2713
law 2776
subst 2775 106 416 2255 2777
subst 2728 2759 2729 2774 2778
subst 2728 2729 140 2758 2779
subst 2728 140 18 392 2780
mp 2714 2726 2781
mp 107 2712 2782
intro 2783
mp 125 392 2784
intro 2785
gen 2786
mp 143 392 2787
intro 2788
dne 2789
intro 2790
gen 2791
gen 2792
gen 2793
mp 148 2711 2794
intro 2795
* 239 105
+ 2797 1
= 2798 126
imp 2799 82
all 2800
imp 2801 82
* 455 120
+ 2803 1
= 2804 2797
imp 2805 82
all 2806
imp 2807 82
+ 856 275
+ 2797 2809
= 2810 126
spec 2806 2809 392
* 17 120
+ 2813 57
+ 2803 2814
= 2815 742
= 1 239
+ 455 17
= 1 2818
refl 1823
law 2820
subst 2819 1823 120 392 2821
refl 120
law 2823
subst 2817 120 1823 2822 2824
* 2818 5
+ 2813 2826
+ 2803 2827
* 2818 1
= 2828 2829
= 1 1652
refl 106
law 2832
subst 2831 106 17 392 2833
subst 1793 17 106 2834 1795
= 2828 1
* 1 239
* 105 239
+ 856 2838
+ 2837 2839
+ 57 2840
* 1823 106
* 2818 1652
= 1 2843
= 2843 1
+ 5 239
* 2846 416
+ 17 455
* 2848 2760
= 2849 1
+ 57 856
+ 2837 2838
+ 2851 2852
+ 396 2813
* 120 455
+ 999 2855
+ 2854 2856
= 2857 1
+ 856 2852
+ 57 2859
+ 2813 2856
+ 396 2861
+ 396 1
= 2862 2863
+ 999 1
+ 2813 2865
+ 2813 1
+ 999 2867
= 2866 2868
+ 2838 8
+ 2838 1
+ 5 2871
= 2870 2872
all 2873
spec 34 856 392
spec 2874 2837 2875
spec 2869 2838 2876
refl 2860
law 2878
subst 2864 2859 2840 2877 2879
+ 2854 1
+ 396 2867
= 2881 2882
+ 342 5
+ 2884 1
+ 342 8
= 2885 2886
all 2887
spec 23 57 392
spec 2888 856 2889
spec 2883 2852 2890
subst 2858 2860 2841 2880 2891
* 5 416
* 239 416
+ 2893 2894
* 17 2760
* 455 2760
+ 2896 2897
= 2898 1
+ 2851 2894
+ 2854 2897
= 2901 2881
= 2897 1
+ 242 2797
+ 456 2803
= 2905 1
+ 2837 2797
+ 999 2803
= 2908 2865
= 458 869
spec 59 239 392
spec 2910 105 2911
refl 2907
law 2913
subst 2909 2797 2838 2912 2914
+ 1 2803
= 2905 2916
spec 2910 1 2911
refl 2904
law 2919
subst 2917 242 2837 2918 2920
subst 2906 2907 2852 2915 2921
* 455 8
+ 456 458
= 2923 2924
spec 2115 1 2116
spec 2925 105 2926
subst 2903 2904 2852 2922 2927
refl 2900
law 2929
subst 2902 2894 2852 2928 2930
+ 1 2897
= 2898 2932
= 2896 1
+ 52 856
+ 62 2813
+ 1 2813
= 2936 2937
refl 2935
law 2939
subst 2938 52 57 424 2940
* 105 8
+ 128 200
= 2942 2943
all 2944
spec 67 5 392
spec 2945 1 2946
spec 65 105 2947
subst 2934 2935 2851 2941 2948
refl 2895
law 2950
subst 2933 2893 2851 2949 2951
subst 2899 2900 2853 2931 2952
* 2848 1
+ 63 458
= 2954 2955
* 139 1
+ 200 52
= 2957 2958
all 2959
spec 73 5 392
spec 2960 239 2961
spec 2956 416 2962
subst 2850 2895 2853 2953 2963
subst 2850 2853 2841 2892 2964
* 2846 106
* 2848 1652
= 2967 2954
refl 2966
law 2969
subst 2968 106 416 2255 2970
* 1 1652
= 2843 2972
spec 1372 5 1373
refl 2842
law 2975
subst 2973 1823 2846 2974 2976
subst 2845 2966 2847 2971 2977
subst 2845 2847 2841 2965 2978
subst 2844 2842 2841 2979 2976
+ 2837 856
+ 57 2981
+ 2838 2982
+ 999 2813
+ 396 2984
+ 2855 2985
= 2986 1
+ 2838 2981
+ 57 2988
+ 2855 2984
+ 396 2990
= 2991 2863
= 2990 1
+ 2838 856
+ 2837 2994
+ 2855 2813
+ 999 2996
= 2997 2865
+ 2855 1
+ 1 2855
= 2999 3000
spec 15 2838 392
spec 3001 856 3002
refl 2995
law 3004
subst 2998 2994 2839 3003 3005
+ 2855 2865
+ 999 2999
= 3007 3008
* 239 643
+ 3010 8
+ 3010 1
+ 5 3012
= 3011 3013
all 3014
spec 34 2838 392
spec 3015 2837 3016
spec 3009 856 3017
subst 2993 2995 2840 3006 3018
refl 2989
law 3020
subst 2992 2988 2840 3019 3021
+ 2855 2863
+ 396 2999
= 3023 3024
spec 3015 57 3016
spec 3025 2981 3026
subst 2987 2989 2841 3022 3027
* 1823 1
+ 856 3029
+ 2838 3030
+ 2855 2827
= 3032 2999
= 2827 1
+ 57 2837
+ 856 3035
+ 396 999
+ 2813 3037
= 3038 1
+ 856 2837
+ 57 3040
+ 2813 999
+ 396 3042
= 3043 2863
= 2867 2937
spec 15 856 392
spec 3045 2837 3046
refl 3041
law 3048
subst 3044 3040 2981 3047 3049
+ 2813 2863
= 3051 2882
spec 2874 57 2875
spec 3052 2837 3053
subst 3039 3041 2982 3050 3054
= 2827 2867
= 2826 1
* 2846 1
* 2848 5
= 3059 1
+ 52 242
+ 62 456
= 3062 1
+ 57 242
+ 396 456
= 3065 2863
refl 3064
law 3067
subst 3066 242 2837 2918 3068
= 3062 2084
refl 3061
law 3071
subst 3070 52 57 424 3072
subst 3063 3064 3035 3069 3073
spec 2956 1 2962
subst 3060 3061 3035 3074 3075
= 2826 57
refl 3029
law 3078
subst 3077 1823 2846 2974 3079
subst 3057 3058 3035 3076 3080
refl 3030
law 3082
subst 3056 3029 3035 3081 3083
subst 3034 3036 2982 3055 3084
refl 3031
law 3086
subst 3033 3030 2982 3085 3087
+ 1 2827
= 2828 3089
+ 2797 3030
refl 3091
law 3092
subst 3090 2797 2838 2912 3093
subst 2836 3031 2983 3088 3094
subst 2836 2983 2841 3028 3095
subst 2836 2841 2842 2980 3096
subst 2830 106 17 2835 3097
subst 2816 1823 120 2825 3098
mp 2811 2812 3099
intro 3100
mp 2808 392 3101
intro 3102
gen 3103
mp 109 392 3104
intro 3105
dne 3106
mp 2802 392 3107
intro 3108
gen 3109
mp 124 392 3110
intro 3111
dne 3112
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
gen 3118
mp 138 2796 3119
intro 3120
= 121 17
imp 3122 82
all 3123
imp 3124 82
= 989 105
imp 3126 82
all 3127
imp 3128 82
+ 120 8
= 3130 17
spec 3127 8 392
+ 239 18
= 3133 1
= 3133 13
= 1 120
= 1 2718
refl 1652
law 3138
subst 3137 1652 105 392 3139
refl 105
law 3141
subst 3136 105 1652 3140 3142
+ 1 2760
+ 2718 5
= 1 3145
= 3145 1
+ 17 239
+ 3148 5
= 3149 1
+ 5 849
spec 32 120 2736
+ 17 1823
= 3153 25
spec 991 1 992
refl 2770
law 3156
subst 3154 121 849 3155 3157
+ 3148 1
+ 17 989
= 3159 3160
spec 2747 120 2748
spec 3161 1 3162
subst 3150 2770 3151 3158 3163
subst 3150 3151 3144 3152 3164
= 3145 13
spec 991 5 992
refl 1812
law 3168
subst 3166 1652 2760 3167 3169
subst 3147 2769 3144 3165 3170
subst 3146 1812 3144 3171 3169
+ 120 13
+ 239 1732
= 3174 1
+ 1 1652
+ 5 2718
= 3177 8
refl 3176
law 3179
subst 3178 1652 2760 3167 3180
spec 1260 1 1261
spec 2264 5 3182
subst 3175 3176 3144 3181 3183
= 3133 989
refl 3130
law 3186
subst 3185 8 13 1768 3187
subst 3134 3173 3144 3184 3188
subst 3134 3144 1812 3172 3189
subst 3135 1652 105 3143 3190
subst 3134 106 17 2835 3191
mp 3131 3132 3192
intro 3193
mp 3129 392 3194
intro 3195
gen 3196
mp 109 392 3197
intro 3198
dne 3199
mp 3125 392 3200
intro 3201
gen 3202
mp 109 392 3203
intro 3204
dne 3205
intro 3206
intro 3207
gen 3208
gen 3209
gen 3210
mp 119 3121 3211
intro 3212
= 757 1
spec 99 0 392
= 2362 1
subst 3216 5 1 392 759
mp 3214 3215 3217
intro 3218
intro 3219
gen 3220
gen 3221
mp 104 3213 3222
intro 3223
spec 93 1 392
spec 3 1 392
mp 3 3225 3226
intro 3227
gen 3228
mp 96 3224 3229
intro 3230
= 2278 1
spec 88 0 392
mp 3232 3233 2283
intro 3234
gen 3235
mp 91 3231 3236
intro 3237
* 1 0
= 3239 0
spec 83 0 392
mul0 1
law 3242
mp 3240 3241 3243
intro 3244
gen 3245
mp 86 3238 3246
intro 3247
* 62 166
* 5 166
* 17 3250
= 3249 3251
imp 77 3252
all 3253
* 52 0
* 5 3239
= 3255 3256
ind 77
* 62 0
= 3259 1
= 0 1
= 398 63
= 1 406
refl 3239
law 3264
subst 3263 3239 0 3243 3265
refl 406
law 3267
subst 3262 0 3239 3266 3268
= 1 398
subst 3270 406 0 436 3268
subst 3261 406 3256 3269 3271
mul0 52
law 3273
subst 3260 0 3256 3272 3274
mp 3257 3258 3275
* 811 6
= 3277 1
+ 75 62
* 811 5
+ 3280 811
= 3281 1
+ 76 62
* 105 62
+ 3284 811
= 3285 1
+ 52 5
* 17 3287
+ 62 17
* 105 3289
= 3290 200
* 17 6
= 1 3292
mulS 5 1
law 3294
refl 3250
law 3296
subst 3293 3250 3287 3295 3297
refl 3288
law 3299
subst 3291 3287 3250 3298 3300
= 1 3290
+ 62 1
* 105 3303
+ 3284 200
= 3304 3305
* 120 8
+ 273 275
= 3307 3308
all 3309
spec 67 17 392
spec 3310 52 3311
spec 3306 5 3312
subst 3302 3288 3283 3313 3300
subst 3286 3288 3251 3301 3314
+ 1 811
= 3281 3316
refl 3279
law 3318
subst 3317 75 76 392 3319
subst 3282 3283 3251 3315 3320
mulS 62 1
law 3322
subst 3278 3279 3251 3321 3323
intro 3324
gen 3325
mp 3254 3276 3326
gen 3327
gen 3328
mp 80 3248 3329
intro 3330
* 1778 5
= 3332 1
* 1 18
* 5 1778
= 3335 1
+ 421 57
+ 856 396
= 3338 1
+ 63 57
+ 128 396
+ 128 1
= 3341 3342
spec 59 1 392
spec 58 5 3344
refl 3340
law 3346
subst 3343 57 52 3345 3347
+ 1 396
= 3338 3349
spec 58 17 3344
refl 3337
law 3352
subst 3350 421 63 3351 3353
subst 3339 3340 70 3348 3354
* 5 106
+ 856 52
= 3356 3357
spec 67 1 392
spec 66 17 3359
spec 3358 5 3360
subst 3336 3337 70 3355 3361
* 1778 1
* 1 1778
= 3363 3364
spec 59 18 392
spec 3365 1 3366
subst 3333 3334 70 3362 3367
gen 3368
gen 3369
gen 3370
mp 74 3331 3371
intro 3372
* 17 2508
* 17 166
+ 62 3375
= 3374 3376
imp 65 3377
all 3378
* 5 2278
+ 52 406
= 3380 3381
ind 65
* 17 757
= 3384 1
= 62 1
+ 52 0
+ 62 0
= 3388 3303
refl 3387
law 3390
subst 3389 0 406 3271 3391
= 1 3388
add0 52
law 3394
subst 3393 3387 52 3395 3391
subst 3386 3387 3381 3392 3396
= 3384 63
refl 3380
law 3399
subst 3398 2278 1 2283 3400
subst 3385 52 3381 3397 3401
mp 3382 3383 3402
* 105 2522
= 3404 1
* 17 9
s 18
* 105 3407
= 3408 1
+ 61 17
* 105 18
+ 3411 105
= 3412 1
+ 64 17
+ 811 128
+ 3415 105
= 3416 1
+ 63 17
+ 62 3418
+ 128 105
+ 811 3420
+ 811 1
= 3421 3422
* 105 6
= 1 3424
mulS 17 1
law 3426
refl 3375
law 3428
subst 3425 3375 3418 3427 3429
refl 3419
law 3431
subst 3423 3418 3375 3430 3432
+ 3415 1
+ 811 3342
= 3434 3435
* 120 105
+ 3437 5
+ 3438 1
+ 3437 8
= 3439 3440
all 3441
spec 23 62 392
spec 3442 63 3443
spec 3436 17 3444
subst 3417 3419 3376 3433 3445
= 3412 416
refl 3410
law 3448
subst 3447 61 64 392 3449
subst 3413 3414 3376 3446 3450
mulS 17 8
law 3452
subst 3409 3410 3376 3451 3453
= 3404 200
addS 5 1
law 3456
refl 3374
law 3458
subst 3455 2508 9 3457 3459
subst 3405 3406 3376 3454 3460
intro 3461
gen 3462
mp 3379 3403 3463
gen 3464
gen 3465
mp 68 3373 3466
intro 3467
* 166 5
= 3250 3469
imp 58 3470
all 3471
= 3239 48
ind 58
= 406 1
* 0 5
= 1 3476
spec 49 1 392
refl 48
law 3479
subst 3477 48 0 3478 3480
subst 3475 0 48 3481 3243
mp 3473 3474 3482
= 3292 1
= 3289 1
+ 57 5
* 6 17
= 1 3487
spec 55 1 392
spec 54 5 3489
refl 3469
law 3491
subst 3488 3469 3486 3490 3492
= 3289 42
refl 3287
law 3495
subst 3494 52 57 392 3496
subst 3485 3486 3469 3493 3497
subst 3484 3287 3469 3498 3295
intro 3499
gen 3500
mp 3472 3483 3501
gen 3502
mp 60 3468 3503
intro 3504
* 6 166
+ 3250 166
= 3506 3507
imp 54 3508
all 3509
* 166 0
+ 3239 0
= 3511 3512
ind 54
* 6 0
= 3515 1
+ 406 0
= 1 3517
add0 3239
law 3519
refl 3512
law 3521
subst 3518 3512 3239 3520 3522
subst 3261 3239 3512 3523 3266
mul0 166
law 3525
subst 3516 0 3512 3524 3526
mp 3513 3514 3527
* 149 6
= 3529 1
+ 51 6
* 149 5
+ 3532 149
= 3533 1
+ 53 6
+ 62 5
+ 3536 149
= 3537 1
+ 53 5
s 3539
+ 3536 17
s 3541
= 3542 1
+ 3287 1
s 3544
+ 3289 5
s 3546
= 3547 1
+ 3287 166
+ 3289 6
= 3550 2510
refl 3549
law 3552
subst 3551 3287 3250 3298 3553
= 1 3550
addS 3287 1
law 3556
subst 3555 3549 3545 3557 3553
subst 3548 3549 3507 3554 3558
= 3542 166
+ 3536 1
+ 3303 5
= 3561 3562
+ 811 5
+ 3564 1
+ 3422 5
= 3565 3566
all 3567
spec 29 52 392
spec 3568 1 3569
spec 3563 5 3570
refl 3540
law 3572
subst 3560 3539 3544 3571 3573
subst 3543 3545 3507 3559 3574
addS 53 5
law 3576
subst 3538 3540 3507 3575 3577
= 3533 2514
refl 3531
law 3580
subst 3579 51 53 392 3581
subst 3534 3535 3507 3578 3582
mulS 6 1
law 3584
subst 3530 3531 3507 3583 3585
intro 3586
gen 3587
mp 3510 3528 3588
gen 3589
mp 56 3505 3590
intro 3591
* 0 166
= 3593 0
imp 49 3594
all 3595
* 0 0
= 3597 0
ind 49
mul0 0
law 3600
mp 3598 3599 3601
* 0 6
= 3603 1
+ 48 0
+ 3476 0
= 3606 1
add0 48
law 3608
subst 3607 48 0 392 3609
mulS 0 1
law 3611
subst 3604 3605 0 3610 3612
intro 3613
gen 3614
mp 3596 3602 3615
mp 50 3592 3616
intro 3617
= 106 25
= 105 17
imp 3619 3620
= 121 8
= 120 5
imp 3622 3623
all 3624
spec 40 17 392
spec 3625 5 3626
spec 3621 1 3627
= 139 1
= 1268 1
spec 14 5 2273
subst 3630 13 8 3631 392
subst 3629 42 8 3632 1303
mp 36 3628 3633
intro 3634
gen 3635
gen 3636
gen 3637
mp 47 3618 3638
intro 3639
+ 17 166
= 3641 2508
imp 3642 37
imp 38 3643
all 3644
= 757 2278
imp 3646 97
ind 38
subst 3216 2278 1 2283 392
subst 734 757 1 3649 2529
intro 3650
mp 3647 3648 3651
= 2616 9
inj 25 8
law 3654
+ 105 6
= 3656 1
subst 3657 2508 9 3457 392
= 1 3656
addS 17 1
law 3660
refl 3641
law 3662
subst 3659 3641 2616 3661 3663
subst 2619 3641 9 3658 3664
mp 3653 3655 3665
mp 36 392 3666
intro 3667
intro 3668
gen 3669
mp 3645 3652 3670
gen 3671
gen 3672
mp 41 3640 3673
intro 3674
+ 105 18
= 3676 1
+ 1778 5
= 3678 1
+ 1732 1
+ 1878 1
+ 17 106
= 3681 3682
spec 2747 17 2748
spec 3683 1 3684
= 3678 13
spec 417 5 418
refl 19
law 3688
subst 3686 18 1732 3687 3689
subst 3679 3680 31 3685 3690
= 1 3678
+ 1778 1
+ 105 25
= 3693 3694
= 1812 3130
all 3696
spec 23 17 392
spec 3697 5 3698
spec 3695 1 3699
subst 3692 19 20 3700 3689
subst 3677 19 31 3691 3701
gen 3702
gen 3703
gen 3704
mp 35 3675 3705
intro 3706
+ 17 13
+ 139 17
= 1 3709
spec 3697 1 3698
spec 2746 5 3711
refl 26
law 3713
subst 3710 26 3708 3712 3714
= 3676 106
refl 20
law 3717
subst 3716 8 13 1768 3718
subst 3677 3708 26 3715 3719
subst 3679 20 26 3720 3700
gen 3721
gen 3722
gen 3723
mp 30 3707 3724
intro 3725
+ 18 166
+ 17 2508
= 3727 3728
imp 21 3729
all 3730
+ 8 0
+ 5 2278
= 3732 3733
ind 21
+ 18 0
= 3736 1
= 18 25
= 1 757
refl 2278
law 3740
subst 3739 2278 1 2283 3741
refl 8
law 3743
subst 3738 1 2278 3742 3744
add0 8
law 3746
subst 3737 8 3733 3745 3747
mp 3734 3735 3748
+ 1778 6
= 3750 1
s 19
s 3678
= 3753 1
s 20
s 3676
= 3756 1
+ 17 9
+ 105 3407
= 3759 106
= 1 2522
subst 3761 2508 9 3457 2585
refl 3758
law 3763
subst 3760 9 2508 3762 3764
= 1 3759
addS 17 8
law 3767
subst 3766 3758 3755 3768 3764
subst 3757 3758 3728 3765 3769
= 3753 166
refl 3752
law 3772
subst 3771 19 20 392 3773
subst 3754 3755 3728 3770 3774
addS 18 1
law 3776
subst 3751 3752 3728 3775 3777
intro 3778
gen 3779
mp 3731 3749 3780
gen 3781
gen 3782
mp 24 3726 3783
intro 3784
+ 166 5
= 2508 3786
imp 14 3787
all 3788
= 2278 2
ind 14
= 1 1813
refl 2
law 3793
subst 3792 2 1 3226 3794
subst 3214 1 2 3795 2283
mp 3790 3791 3796
= 3407 1
s 13
+ 6 17
= 1 3800
spec 11 1 392
spec 10 5 3802
refl 3786
law 3804
subst 3801 3786 3799 3803 3805
= 3407 166
refl 9
law 3808
subst 3807 8 13 392 3809
subst 3798 3799 3786 3806 3810
subst 2523 9 3786 3811 3457
intro 3812
gen 3813
mp 3789 3797 3814
gen 3815
mp 16 3785 3816
intro 3817
+ 6 166
s 2508
= 3819 3820
imp 10 3821
all 3822
+ 166 0
= 3824 2279
ind 10
+ 6 0
= 3827 1
subst 2472 1 2278 3742 2497
add0 166
law 3830
subst 3828 166 2279 3829 3831
mp 3825 3826 3832
+ 149 6
= 3834 1
s 7
s 2524
= 3837 1
s 9
s 3407
= 3840 166
refl 3839
law 3842
subst 3841 9 2508 3762 3843
= 3837 166
refl 3836
law 3846
subst 3845 7 9 392 3847
subst 3838 3839 3820 3844 3848
addS 6 1
law 3850
subst 3835 3836 3820 3849 3851
intro 3852
gen 3853
mp 3823 3833 3854
gen 3855
mp 12 3818 3856
intro 3857
+ 0 166
= 3859 166
imp 3 3860
all 3861
+ 0 0
= 3863 0
ind 3
add0 0
law 3866
mp 3864 3865 3867
+ 0 6
= 3869 1
s 2
s 1813
= 3872 166
refl 3871
law 3874
subst 3873 2 1 392 3875
addS 0 1
law 3877
subst 3870 3871 166 3876 3878
intro 3879
gen 3880
mp 3862 3868 3881
mp 4 3858 3882"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = ((n2 * n1) + n0)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = ((n2 * n1) + n0)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = ((n2 * n1) + n0))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = ((n2 * n1) + n0))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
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
