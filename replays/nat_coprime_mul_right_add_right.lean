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
* 9 3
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
* 17 120
+ 356 105
+ 357 292
= 358 304
imp 359 82
all 360
imp 361 82
imp 362 82
all 363
imp 364 82
* 105 258
+ 366 120
+ 367 259
= 368 271
imp 369 82
all 370
imp 371 82
imp 372 82
all 373
imp 374 82
= 52 258
imp 376 82
all 377
imp 378 82
= 52 367
imp 380 82
all 381
imp 382 82
imp 383 203
imp 379 384
all 385
imp 379 204
all 387
imp 386 388
imp 388 386
imp 390 82
imp 389 391
imp 392 82
imp 375 393
v n6
* 395 5
+ 105 396
* 395 1
+ 17 398
= 397 399
imp 400 82
all 401
imp 402 82
imp 403 82
all 404
imp 405 82
= 52 395
imp 407 82
all 408
imp 409 82
imp 410 207
all 411
imp 410 204
all 413
imp 412 414
imp 414 412
imp 416 82
imp 415 417
imp 418 82
imp 406 419
all 420
* 1 17
+ 422 5
hyp
spec 354 17 424
spec 421 423 425
spec 394 5 426
* 5 105
+ 428 17
* 105 0
+ 429 430
+ 17 219
= 431 432
imp 433 82
all 434
imp 435 82
spec 363 0 424
* 17 0
+ 423 438
+ 5 63
= 439 440
spec 434 1 424
= 431 1
= 1 242
= 242 1
+ 5 422
= 25 42
spec 15 5 424
spec 447 422 448
= 242 25
* 1 105
= 219 451
spec 59 17 424
spec 452 1 453
refl 440
law 455
subst 450 63 422 454 456
subst 445 446 423 449 457
subst 444 440 423 458 456
+ 423 0
add0 423
law 461
+ 429 1
= 431 463
mul0 17
law 465
refl 439
law 467
subst 464 438 0 466 468
subst 443 460 423 462 469
subst 443 423 440 459 470
mp 441 442 471
intro 472
mp 436 437 473
intro 474
mp 365 427 475
gen 476
gen 477
gen 478
intro 479
spec 211 1 424
spec 210 17 481
imp 379 203
imp 332 483
all 484
imp 201 483
all 486
imp 485 487
imp 285 488
imp 410 203
imp 197 490
all 491
imp 201 490
all 493
imp 492 494
imp 406 495
all 496
spec 341 17 424
spec 497 5 498
spec 489 1 499
mp 302 500 424
imp 388 487
spec 211 17 424
spec 502 5 503
mp 344 504 424
mp 335 501 505
mp 337 482 506
intro 507
mp 347 424 508
imp 346 337
spec 211 5 424
spec 510 17 511
imp 197 483
all 513
imp 514 487
imp 278 515
spec 497 1 498
spec 516 5 517
+ 17 259
+ 120 261
= 519 520
imp 521 82
all 522
imp 523 82
imp 524 82
all 525
imp 526 82
imp 285 527
+ 17 396
+ 105 398
= 529 530
imp 531 82
all 532
imp 533 82
imp 534 82
all 535
imp 536 82
imp 406 537
all 538
spec 314 17 424
spec 539 5 540
spec 528 1 541
mp 302 542 424
mp 311 518 543
spec 502 1 503
mp 346 545 424
mp 337 544 546
mp 335 512 547
intro 548
mp 348 509 549
intro 550
intro 551
gen 552
gen 553
gen 554
mp 355 480 555
intro 556
spec 484 1 424
+ 120 62
+ 0 63
= 559 560
imp 561 82
all 562
imp 563 82
imp 564 82
all 565
imp 566 82
spec 256 1 424
spec 255 17 568
+ 105 62
= 570 560
imp 571 82
all 572
imp 573 82
imp 574 82
all 575
imp 576 82
+ 105 63
= 559 578
imp 579 82
all 580
imp 581 82
imp 582 82
all 583
imp 584 82
+ 258 128
+ 120 219
= 586 587
imp 588 82
all 589
imp 590 82
imp 591 82
all 592
imp 593 82
+ 120 128
= 595 432
imp 596 82
all 597
imp 598 82
imp 599 82
all 600
imp 601 82
= 586 432
imp 603 82
all 604
imp 605 82
imp 606 82
all 607
imp 608 82
imp 602 609
imp 594 610
+ 395 292
= 612 304
imp 613 82
all 614
imp 615 82
imp 616 82
all 617
imp 618 82
= 612 295
imp 620 82
all 621
imp 622 82
imp 623 82
all 624
imp 625 82
imp 302 626
imp 619 627
all 628
spec 290 1 424
spec 289 17 630
spec 629 5 631
spec 611 0 632
+ 120 63
= 570 634
imp 635 82
all 636
imp 637 82
imp 638 82
all 639
imp 640 82
= 242 587
imp 642 82
all 643
imp 644 82
imp 645 82
all 646
imp 647 82
imp 602 648
spec 314 1 424
spec 313 5 650
spec 649 17 651
= 270 520
imp 653 82
all 654
imp 655 82
imp 656 82
all 657
imp 658 82
= 63 258
imp 660 82
all 661
imp 662 82
+ 120 396
= 664 399
imp 665 82
all 666
imp 667 82
imp 668 82
all 669
imp 670 82
imp 671 602
imp 663 672
= 219 395
imp 674 82
all 675
imp 676 82
v n7
* 678 5
+ 105 679
* 678 1
+ 17 681
= 680 682
imp 683 82
all 684
imp 685 82
imp 686 82
all 687
imp 688 82
imp 689 302
imp 677 690
all 691
spec 324 1 424
spec 323 105 693
spec 692 5 694
spec 673 17 695
mp 332 696 424
+ 258 396
= 698 399
imp 699 82
all 700
imp 701 82
imp 702 82
all 703
imp 704 82
+ 258 398
= 529 706
imp 707 82
all 708
imp 709 82
imp 710 82
all 711
imp 712 82
imp 705 713
+ 17 679
+ 105 681
= 715 716
imp 717 82
all 718
imp 719 82
imp 720 82
all 721
imp 722 82
imp 689 723
all 724
spec 314 105 424
spec 725 17 726
spec 714 5 727
mp 269 728 424
mp 659 697 729
mp 641 652 730
mp 585 633 731
spec 327 1 424
spec 326 5 733
mp 201 734 424
mp 577 732 735
mp 567 569 736
mp 197 558 737
mp 332 738 424
intro 739
intro 740
gen 741
intro 742
intro 743
gen 744
gen 745
gen 746
mp 342 557 747
intro 748
+ 0 294
= 293 750
imp 751 82
all 752
imp 753 82
imp 754 82
all 755
imp 756 82
+ 17 430
= 758 243
imp 759 82
all 760
imp 761 82
spec 755 0 424
+ 5 438
= 764 560
spec 760 1 424
= 758 1
= 17 1
= 128 1
+ 0 128
= 1 770
= 770 1
+ 0 422
spec 3 422 424
= 770 2
refl 560
law 776
subst 775 63 422 454 777
subst 772 773 422 774 778
subst 771 560 422 779 777
subst 769 422 560 780 454
= 1 128
refl 63
law 783
subst 782 63 5 424 784
subst 768 63 560 781 785
+ 5 0
add0 5
law 788
= 758 25
refl 764
law 791
subst 790 438 0 466 792
subst 767 787 5 789 793
subst 767 5 560 786 794
mp 765 766 795
intro 796
mp 762 763 797
intro 798
mp 757 424 799
intro 800
gen 801
mp 253 424 802
intro 803
dne 804
intro 805
gen 806
gen 807
mp 328 749 808
intro 809
= 664 530
imp 811 82
all 812
imp 813 82
imp 814 82
all 815
imp 816 82
+ 258 679
+ 120 681
= 818 819
imp 820 82
all 821
imp 822 82
imp 823 82
all 824
imp 825 82
v n8
* 827 5
+ 395 828
* 827 1
+ 258 830
= 829 831
imp 832 82
all 833
imp 834 82
imp 835 82
all 836
imp 837 82
* 105 17
* 678 839
+ 258 840
= 841 819
imp 842 82
all 843
imp 844 82
spec 836 62 424
* 395 62
+ 120 847
* 395 63
+ 105 849
= 848 850
spec 843 63 424
= 841 1
* 395 17
* 854 5
+ 120 855
* 678 105
* 857 17
+ 258 858
= 859 1
+ 258 854
= 861 1
= 664 1
* 854 1
+ 105 864
* 857 5
+ 120 866
= 867 1
* 17 395
* 1 869
+ 870 105
* 678 128
+ 120 872
= 1 873
= 873 1
+ 105 870
+ 1 120
= 121 877
spec 15 105 424
spec 878 870 879
= 873 121
= 872 1
* 395 422
* 678 428
= 884 1
* 1 854
* 5 857
= 887 52
* 1 678
= 681 889
spec 59 395 424
spec 890 17 891
refl 886
law 893
subst 888 854 869 892 894
* 1 395
* 896 17
* 5 678
* 898 1
* 5 681
= 899 900
spec 79 1 424
spec 78 395 902
spec 901 17 903
* 398 17
* 679 105
= 906 451
spec 890 1 891
refl 905
law 909
subst 907 398 896 908 910
= 1 906
* 679 1
* 678 52
= 913 914
* 828 1
* 827 52
= 916 917
all 918
spec 79 395 424
spec 919 1 920
spec 915 17 921
subst 912 905 883 922 910
subst 885 905 897 911 923
subst 885 897 886 904 924
subst 885 886 870 895 925
= 872 681
refl 849
law 928
subst 927 63 422 454 929
subst 882 883 870 926 930
refl 850
law 932
subst 881 849 870 931 933
subst 875 876 871 880 934
subst 874 850 871 935 933
= 867 121
= 866 1
* 869 1
* 105 678
* 940 5
= 941 1
* 17 896
* 105 898
= 944 1
* 422 395
* 428 1
* 5 219
= 947 948
spec 78 17 902
spec 949 395 950
* 63 395
* 128 678
= 953 889
refl 952
law 955
subst 954 63 422 454 956
= 1 953
* 128 1
* 105 52
= 959 960
* 292 1
* 120 52
= 962 963
all 964
spec 79 17 424
spec 965 1 966
spec 961 395 967
subst 958 952 943 968 956
subst 945 952 946 957 969
subst 945 946 870 951 970
* 17 398
* 105 679
= 973 219
refl 972
law 975
subst 974 398 896 908 976
* 940 1
* 105 681
= 978 979
spec 965 395 966
spec 980 1 981
subst 942 972 943 977 982
subst 942 943 870 971 983
= 866 57
refl 864
law 986
subst 985 854 869 892 987
subst 938 939 870 984 988
refl 865
law 990
subst 937 864 870 989 991
subst 868 876 871 880 992
subst 868 871 850 936 993
+ 120 57
= 664 995
= 1 857
refl 854
law 998
subst 997 854 258 424 999
refl 262
law 1001
subst 996 258 854 1000 1002
subst 863 865 850 994 1003
subst 862 262 850 1004 424
+ 258 422
= 859 1006
refl 856
law 1008
subst 1007 854 258 424 1009
subst 860 260 850 1005 1010
* 5 869
+ 1012 120
= 1 859
+ 120 1012
+ 258 1
+ 1 258
= 1016 1017
spec 15 120 424
spec 1018 1012 1019
= 859 1016
= 858 1
* 869 5
* 940 17
= 1024 1
* 5 395
* 17 1026
* 17 678
* 105 1028
= 1029 1
* 5 17
* 1031 395
* 17 105
* 1033 1
* 17 219
= 1034 1035
all 961
spec 79 5 424
spec 1037 17 1038
spec 1036 395 1039
* 62 395
* 839 678
= 1042 889
spec 452 5 453
refl 1041
law 1045
subst 1043 62 1031 1044 1046
= 1 1042
* 839 1
* 105 63
= 1049 1050
spec 965 5 966
spec 1051 395 1052
subst 1048 1041 1027 1053 1046
subst 1030 1041 1032 1047 1054
subst 1030 1032 1012 1040 1055
* 17 396
* 678 17
* 105 1058
= 1059 219
spec 890 5 891
refl 1057
law 1062
subst 1060 396 1026 1061 1063
spec 980 5 981
subst 1025 1057 1027 1064 1065
subst 1025 1027 1012 1056 1066
= 858 422
refl 855
law 1069
subst 1068 854 869 892 1070
subst 1022 1023 1012 1067 1071
subst 1021 855 1012 1072 1009
subst 860 1015 1013 1020 1073
subst 1014 856 1013 1074 1009
= 841 1016
= 840 1
* 395 1031
* 678 1033
= 1079 1
* 5 854
* 17 857
= 1082 63
refl 1081
law 1084
subst 1083 854 869 892 1085
* 1026 17
* 1028 1
* 17 681
= 1088 1089
spec 1037 395 1038
spec 1090 17 1091
* 396 17
* 1058 105
= 1094 451
refl 1093
law 1096
subst 1095 396 1026 1061 1097
= 1 1094
* 1058 1
* 678 63
= 1100 1101
spec 919 5 920
spec 1102 17 1103
subst 1099 1093 1078 1104 1097
subst 1080 1093 1087 1098 1105
subst 1080 1087 1081 1092 1106
subst 1080 1081 1012 1086 1107
= 840 681
refl 847
law 1110
subst 1109 62 1031 1044 1111
subst 1077 1078 1012 1108 1112
refl 848
law 1114
subst 1076 847 1012 1113 1115
subst 853 1015 1013 1020 1116
subst 853 1013 856 1075 1117
subst 853 856 850 1011 1118
mp 851 852 1119
intro 1120
mp 845 846 1121
intro 1122
mp 838 424 1123
intro 1124
gen 1125
mp 265 424 1126
intro 1127
dne 1128
mp 826 424 1129
intro 1130
gen 1131
mp 268 424 1132
intro 1133
dne 1134
mp 817 424 1135
intro 1136
gen 1137
mp 318 424 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
gen 1145
gen 1146
mp 325 810 1147
intro 1148
= 664 706
imp 1150 82
all 1151
imp 1152 82
imp 1153 82
all 1154
imp 1155 82
spec 1154 1 424
= 295 293
spec 654 5 424
* 258 17
+ 120 1160
= 1 1161
refl 293
law 1163
subst 1162 293 295 424 1164
mp 1158 1159 1165
intro 1166
mp 656 1157 1167
intro 1168
mp 1156 424 1169
intro 1170
gen 1171
mp 298 424 1172
intro 1173
dne 1174
mp 659 424 1175
intro 1176
gen 1177
mp 301 424 1178
intro 1179
dne 1180
intro 1181
gen 1182
gen 1183
gen 1184
mp 315 1149 1185
intro 1186
= 698 530
imp 1188 82
all 1189
imp 1190 82
imp 1191 82
all 1192
imp 1193 82
+ 395 679
= 1195 819
imp 1196 82
all 1197
imp 1198 82
imp 1199 82
all 1200
imp 1201 82
+ 678 828
= 1203 831
imp 1204 82
all 1205
imp 1206 82
imp 1207 82
all 1208
imp 1209 82
v n9
* 1211 5
+ 827 1212
* 1211 1
+ 395 1214
= 1213 1215
imp 1216 82
all 1217
imp 1218 82
imp 1219 82
all 1220
imp 1221 82
+ 120 17
* 827 1223
+ 678 1224
= 1225 831
imp 1226 82
all 1227
imp 1228 82
spec 1220 139 424
* 678 139
+ 395 1231
* 678 25
+ 120 1233
= 1232 1234
spec 1227 25 424
= 1225 1
+ 395 857
+ 1238 679
* 827 120
+ 678 1240
* 827 17
+ 1241 1242
= 1243 1
+ 258 1058
+ 1245 679
* 827 105
+ 395 1247
+ 1248 1242
= 1249 1
+ 818 1058
+ 395 1242
+ 1252 1247
= 1253 1
+ 819 1058
+ 258 828
+ 1256 1247
= 1257 1
+ 1028 120
+ 889 1259
* 827 139
+ 258 1261
= 1 1262
= 1262 1
+ 889 1028
+ 120 1265
* 5 827
* 105 827
+ 1267 1268
+ 258 1269
= 1270 1
+ 120 1028
+ 889 1272
+ 258 1268
+ 1267 1274
+ 1267 1
= 1275 1276
spec 1018 1028 1019
refl 1273
law 1279
subst 1277 1272 1259 1278 1280
+ 258 1276
+ 1267 1016
= 1282 1283
+ 395 8
+ 395 1
+ 5 1286
= 1285 1287
all 1288
spec 34 120 424
spec 1289 889 1290
spec 1284 1028 1291
subst 1271 1273 1260 1281 1292
= 1262 1016
= 1261 1
* 678 42
+ 5 105
* 827 1297
= 1298 1
+ 681 1058
+ 828 1247
= 1301 1
+ 889 1058
+ 1267 1247
= 1304 1276
* 1 827
= 830 1306
spec 59 678 424
spec 1307 17 1308
refl 1303
law 1310
subst 1305 1058 1028 1309 1311
+ 1 1247
= 1301 1313
spec 1307 1 1308
refl 1300
law 1316
subst 1314 681 889 1315 1317
subst 1302 1303 1265 1312 1318
* 827 8
+ 828 830
= 1320 1321
* 1211 8
+ 1212 1214
= 1323 1324
all 1325
spec 67 678 424
spec 1326 1 1327
spec 1322 17 1328
subst 1299 1300 1265 1319 1329
= 1261 830
+ 1 105
= 106 1332
spec 15 17 424
spec 1333 1 1334
refl 1233
law 1336
subst 1331 25 42 1335 1337
subst 1295 1296 1265 1330 1338
refl 1234
law 1340
subst 1294 1233 1265 1339 1341
subst 1264 1266 1260 1293 1342
subst 1263 1234 1260 1343 1341
+ 889 120
+ 1345 1028
+ 1267 258
+ 1347 1268
= 1348 1
+ 1347 1
= 1350 1283
* 17 1211
+ 1352 5
+ 1353 1
+ 1352 8
= 1354 1355
all 1356
spec 23 889 424
spec 1357 120 1358
spec 1351 1028 1359
subst 1349 1273 1260 1281 1360
+ 1345 1058
+ 1347 1247
= 1363 1350
refl 1362
law 1365
subst 1364 1058 1028 1309 1366
= 1257 1313
= 1256 1
+ 120 889
spec 1018 889 1019
= 1256 1016
refl 819
law 1373
subst 1372 681 889 1315 1374
subst 1369 1370 1345 1371 1375
refl 1255
law 1377
subst 1368 819 1345 1376 1378
subst 1258 1362 1346 1367 1379
subst 1258 1346 1260 1361 1380
subst 1258 1260 1234 1344 1381
= 1253 1313
refl 1251
law 1384
subst 1383 818 819 424 1385
subst 1254 1255 1234 1382 1386
+ 1028 258
+ 898 1388
= 1 1253
+ 898 258
+ 1391 1028
* 17 827
+ 1393 395
+ 1394 1268
= 1395 1
+ 258 1028
+ 898 1397
+ 395 1268
+ 1393 1399
+ 1393 1
= 1400 1401
+ 1 395
= 1286 1403
spec 15 258 424
spec 1404 1028 1405
refl 1398
law 1407
subst 1402 1397 1388 1406 1408
+ 1394 1
+ 1393 1286
= 1410 1411
* 105 1211
+ 1413 5
+ 1414 1
+ 1413 8
= 1415 1416
all 1417
spec 23 898 424
spec 1418 258 1419
spec 1412 1028 1420
subst 1396 1398 1389 1409 1421
+ 1391 1058
+ 1394 1247
= 1424 1410
refl 1423
law 1426
subst 1425 1058 1028 1309 1427
= 1252 1
+ 258 898
spec 1404 898 1405
= 1252 1286
spec 1307 5 1308
refl 818
law 1434
subst 1432 679 898 1433 1435
subst 1429 1430 1391 1431 1436
subst 1383 818 1391 1437 1385
subst 1254 1423 1392 1428 1438
subst 1254 1392 1389 1422 1439
subst 1390 1251 1389 1440 1385
+ 1388 898
+ 1268 395
+ 1443 1393
= 1444 1
+ 1028 1391
+ 1268 1401
+ 1268 1
+ 1393 1448
= 1447 1449
* 120 1211
+ 1451 8
+ 1451 1
+ 5 1453
= 1452 1454
all 1455
spec 34 1028 424
spec 1456 898 1457
spec 1450 258 1458
+ 1028 1430
+ 395 1393
+ 1268 1461
= 1462 1448
refl 1460
law 1464
subst 1463 1430 1391 1431 1465
+ 1443 1
+ 1268 1286
= 1467 1468
+ 1451 5
+ 1470 1
= 1471 1452
all 1472
spec 23 1028 424
spec 1473 258 1474
spec 1469 898 1475
subst 1445 1460 1446 1466 1476
subst 1445 1446 1389 1459 1477
+ 1388 679
+ 1443 1242
= 1480 1467
refl 1479
law 1482
subst 1481 679 898 1433 1483
+ 1 1242
= 1249 1485
= 1248 1
= 1248 1286
refl 1245
law 1489
subst 1488 1058 1028 1309 1490
subst 1487 1397 1388 1406 1491
refl 1246
law 1493
subst 1486 1245 1388 1492 1494
subst 1250 1479 1442 1484 1495
subst 1250 1442 1389 1478 1496
subst 1250 1389 1251 1441 1497
subst 1250 1251 1234 1387 1498
= 1243 1485
refl 1239
law 1501
subst 1500 1238 1245 424 1502
subst 1244 1246 1234 1499 1503
+ 940 395
+ 898 1505
= 1 1243
+ 1505 898
* 120 827
+ 1509 678
+ 1510 1393
= 1511 1
+ 898 395
+ 940 1513
+ 1509 1401
+ 1509 1
+ 1393 1516
= 1515 1517
* 258 1211
+ 1519 8
+ 1519 1
+ 5 1521
= 1520 1522
all 1523
spec 34 940 424
spec 1524 898 1525
spec 1518 395 1526
+ 395 898
+ 940 1528
+ 678 1393
+ 1509 1530
= 1531 1516
+ 678 1
+ 1 678
= 1533 1534
spec 15 395 424
spec 1535 898 1536
refl 1529
law 1538
subst 1532 1528 1513 1537 1539
+ 1510 1
+ 1509 1533
= 1541 1542
+ 1519 5
+ 1544 1
= 1545 1520
all 1546
spec 23 940 424
spec 1547 395 1548
spec 1543 898 1549
subst 1512 1529 1514 1540 1550
subst 1512 1514 1506 1527 1551
+ 1505 679
+ 1510 1242
= 1554 1541
refl 1553
law 1556
subst 1555 679 898 1433 1557
= 1241 1
+ 395 940
spec 1535 940 1536
= 1241 1533
spec 1307 105 1308
refl 1238
law 1564
subst 1562 857 940 1563 1565
subst 1559 1560 1505 1561 1566
subst 1500 1238 1505 1567 1502
subst 1244 1553 1508 1558 1568
subst 1244 1508 1506 1552 1569
subst 1507 1239 1506 1570 1502
+ 898 940
+ 395 1572
+ 1393 1509
+ 678 1574
= 1575 1
+ 898 1560
+ 678 1509
+ 1393 1578
= 1579 1401
refl 1577
law 1581
subst 1580 1560 1505 1561 1582
+ 678 1401
+ 1393 1533
= 1584 1585
+ 827 8
+ 827 1
+ 5 1588
= 1587 1589
all 1590
spec 34 395 424
spec 1591 898 1592
spec 1586 940 1593
subst 1576 1577 1506 1583 1594
= 1225 1533
= 1224 1
* 678 1297
+ 17 120
* 827 1599
= 1600 1
+ 679 857
+ 1242 1240
= 1603 1
+ 898 857
+ 1393 1240
= 1606 1401
refl 1605
law 1608
subst 1607 857 940 1563 1609
+ 1 1240
= 1603 1611
refl 1602
law 1613
subst 1612 679 898 1433 1614
subst 1604 1605 1572 1610 1615
* 827 25
+ 1242 830
= 1617 1618
spec 1326 5 1327
spec 1619 105 1620
subst 1601 1602 1572 1616 1621
= 1224 830
spec 878 5 879
refl 1231
law 1625
subst 1623 139 1297 1624 1626
subst 1597 1598 1572 1622 1627
refl 1232
law 1629
subst 1596 1231 1572 1628 1630
subst 1237 1573 1506 1595 1631
subst 1237 1506 1239 1571 1632
subst 1237 1239 1234 1504 1633
mp 1235 1236 1634
intro 1635
mp 1229 1230 1636
intro 1637
mp 1222 424 1638
intro 1639
gen 1640
mp 822 424 1641
intro 1642
dne 1643
mp 1210 424 1644
intro 1645
gen 1646
mp 825 424 1647
intro 1648
dne 1649
mp 1202 424 1650
intro 1651
gen 1652
mp 265 424 1653
intro 1654
dne 1655
mp 1194 424 1656
intro 1657
gen 1658
mp 268 424 1659
intro 1660
dne 1661
intro 1662
intro 1663
gen 1664
gen 1665
gen 1666
gen 1667
mp 291 1187 1668
intro 1669
+ 105 126
= 294 1671
imp 1672 82
all 1673
imp 1674 82
= 294 126
imp 1676 82
all 1677
imp 1678 82
= 261 5
imp 1680 82
all 1681
imp 1682 82
+ 120 5
= 261 1684
imp 1685 82
all 1686
imp 1687 82
= 261 120
imp 1689 82
all 1690
imp 1691 82
imp 1688 1692
imp 1683 1693
= 398 5
imp 1695 82
all 1696
imp 1697 82
= 398 18
imp 1699 82
all 1700
imp 1701 82
= 398 17
imp 1703 82
all 1704
imp 1705 82
imp 1702 1706
imp 1698 1707
all 1708
spec 240 105 424
spec 1709 17 1710
spec 1694 128 1711
= 128 128
spec 1677 5 424
refl 128
law 1715
mp 1713 1714 1716
intro 1717
mp 1679 1712 1718
= 219 242
spec 1673 1 424
= 292 1
= 1 1671
refl 242
law 1724
subst 1723 242 243 424 1725
+ 0 292
= 1 1727
= 1727 1
+ 0 451
spec 3 451 424
= 1727 2
* 1 120
= 294 1733
spec 59 105 424
spec 1734 1 1735
refl 243
law 1737
subst 1732 219 451 1736 1738
subst 1729 1730 451 1731 1739
subst 1728 243 451 1740 1738
subst 1722 451 243 1741 1736
subst 1722 243 242 1726 1742
mp 1720 1721 1743
intro 1744
mp 1675 1719 1745
mp 319 424 1746
intro 1747
gen 1748
mp 246 424 1749
intro 1750
dne 1751
mp 223 424 1752
intro 1753
gen 1754
mp 249 424 1755
intro 1756
dne 1757
intro 1758
gen 1759
gen 1760
mp 257 1670 1761
intro 1762
+ 5 17
= 219 1764
imp 1765 82
all 1766
imp 1767 82
= 294 17
imp 1769 82
all 1770
imp 1771 82
= 294 18
imp 1773 82
all 1774
imp 1775 82
= 294 5
imp 1777 82
all 1778
imp 1779 82
imp 1776 1780
imp 1772 1781
= 261 17
imp 1783 82
all 1784
imp 1785 82
= 261 18
imp 1787 82
all 1788
imp 1789 82
imp 1790 1683
imp 1786 1791
all 1792
spec 235 17 424
spec 1793 1 1794
spec 1782 5 1795
mp 231 1796 424
spec 447 1 448
subst 1780 8 13 1798 424
mp 1768 1797 1799
intro 1800
intro 1801
gen 1802
gen 1803
gen 1804
mp 241 1763 1805
intro 1806
+ 105 17
= 294 1808
imp 1809 82
all 1810
= 261 105
imp 1812 82
all 1813
imp 1814 82
+ 120 105
+ 1816 1
= 1817 120
imp 1818 82
all 1819
imp 1820 82
= 17 0
= 1 105
refl 17
law 1824
subst 1823 17 0 424 1825
spec 85 120 424
subst 1698 0 17 1826 1827
intro 1828
= 106 0
imp 1830 82
all 1831
imp 1832 82
spec 217 17 424
+ 105 120
+ 1835 1
+ 0 120
= 1836 1837
imp 1838 82
all 1839
imp 1840 82
+ 1684 1
+ 0 5
= 1842 1843
imp 1844 82
all 1845
imp 1846 82
= 121 0
imp 1848 82
all 1849
imp 1850 82
imp 1847 1851
+ 258 5
+ 1853 1
= 1854 18
imp 1855 82
all 1856
imp 1857 82
= 1016 17
imp 1859 82
all 1860
imp 1861 82
imp 1858 1862
all 1863
spec 147 17 424
spec 1864 0 1865
spec 1852 105 1866
= 1817 1837
imp 1868 82
all 1869
imp 1870 82
= 1836 1816
imp 1872 82
all 1873
imp 1874 82
+ 120 258
+ 1876 1
+ 258 120
= 1877 1878
imp 1879 82
all 1880
imp 1881 82
+ 1878 1
= 1883 5
imp 1884 82
all 1885
imp 1886 82
= 1877 5
imp 1888 82
all 1889
imp 1890 82
imp 1887 1891
imp 1882 1892
+ 0 105
+ 258 395
+ 1895 1
= 1896 17
imp 1897 82
all 1898
imp 1899 82
= 1896 5
imp 1901 82
all 1902
imp 1903 82
imp 101 1904
imp 1900 1905
all 1906
+ 17 105
spec 118 1908 424
spec 1907 1808 1909
spec 1893 1894 1910
= 1908 1808
= 1835 1
imp 1913 1891
spec 103 1908 424
spec 1914 1808 1915
= 1 1816
spec 878 17 879
refl 1808
law 1919
subst 1917 1808 1908 1918 1920
mp 1912 1916 1921
mp 1875 1911 1922
= 121 1837
imp 1924 82
all 1925
imp 1926 82
= 1883 258
imp 1928 82
all 1929
imp 1930 82
= 1016 5
imp 1932 82
all 1933
imp 1934 82
imp 1935 1887
imp 1931 1936
+ 395 258
+ 1938 1
= 1939 17
imp 1940 82
all 1941
imp 1942 82
= 1939 5
imp 1944 82
all 1945
imp 1946 82
imp 101 1947
imp 1943 1948
all 1949
spec 118 1808 424
spec 1950 105 1951
spec 1937 1894 1952
mp 1821 1953 424
= 105 1894
= 120 1
imp 1956 1935
spec 103 105 424
spec 1957 1894 1958
= 1 1837
spec 3 105 424
refl 1894
law 1962
subst 1960 1894 105 1961 1963
mp 1955 1959 1964
mp 1927 1954 1965
mp 1871 1923 1966
mp 1841 1867 1967
mp 1833 1834 1968
mp 1822 1829 1969
intro 1970
+ 259 1
= 1972 120
imp 1973 82
all 1974
imp 1975 82
= 1817 259
imp 1977 82
all 1978
imp 1979 82
= 1883 854
imp 1981 82
all 1982
imp 1983 82
+ 854 1
= 1985 5
imp 1986 82
all 1987
imp 1988 82
imp 1989 1887
imp 1984 1990
spec 1950 294 1951
spec 1991 105 1992
= 1808 294
= 1816 1
imp 1995 1887
spec 103 1808 424
spec 1996 294 1997
= 1 259
refl 294
law 2000
subst 1999 294 1808 424 2001
mp 1994 1998 2002
mp 1980 1993 2003
+ 1160 1
= 2005 120
imp 2006 82
all 2007
imp 2008 82
= 1972 1160
imp 2010 82
all 2011
imp 2012 82
* 395 105
= 1985 2014
imp 2015 82
all 2016
imp 2017 82
+ 2014 1
= 2019 5
imp 2020 82
all 2021
imp 2022 82
imp 2023 1989
imp 2018 2024
+ 857 1
= 2026 17
imp 2027 82
all 2028
imp 2029 82
= 2026 5
imp 2031 82
all 2032
imp 2033 82
imp 101 2034
imp 2030 2035
all 2036
spec 118 294 424
spec 2037 292 2038
spec 2025 105 2039
= 1016 258
imp 2041 82
all 2042
imp 2043 82
= 1286 395
imp 2045 82
all 2046
imp 2047 82
= 1985 396
imp 2049 82
all 2050
imp 2051 82
imp 101 2052
imp 2048 2053
= 1533 678
imp 2055 82
all 2056
imp 2057 82
+ 1058 1
= 2059 679
imp 2060 82
all 2061
imp 2062 82
imp 101 2063
imp 2058 2064
all 2065
= 1588 105
imp 2067 82
all 2068
imp 2069 82
+ 1242 1
= 2071 128
imp 2072 82
all 2073
imp 2074 82
imp 101 2075
imp 2070 2076
all 2077
all 2078
spec 137 120 424
spec 2079 120 2080
spec 2066 1 2081
spec 2054 5 2082
spec 90 120 424
mp 2044 2083 2084
imp 114 82
= 8 105
imp 2087 82
all 2088
imp 2089 82
imp 2086 2090
spec 179 5 424
spec 2091 1 2092
mp 173 2093 424
mp 177 2085 2094
mp 2013 2040 2095
= 292 105
= 1160 1
imp 2098 2023
spec 103 292 424
spec 2099 105 2100
mp 2097 2101 424
mp 2009 2096 2102
mp 1976 2004 2103
mp 1821 1971 2104
mp 1815 424 2105
intro 2106
= 398 120
imp 2108 82
all 2109
imp 2110 82
spec 2109 1 424
= 520 1816
+ 1 396
= 2114 877
= 396 120
imp 2115 2116
+ 1 1058
= 2118 13
= 1058 5
imp 2119 2120
all 2121
spec 46 261 424
spec 2122 105 2123
spec 2117 120 2124
= 698 1
+ 1160 261
+ 2014 396
= 2128 1
* 258 25
* 395 139
= 2131 1
= 2131 398
refl 2130
law 2134
subst 2133 25 5 424 2135
subst 2132 259 1816 424 2136
= 1 2131
* 395 106
+ 2014 398
= 2139 2140
* 678 8
+ 679 681
= 2142 2143
all 2144
spec 67 258 424
spec 2145 17 2146
spec 2141 1 2147
subst 2138 2130 2127 2148 2135
subst 2129 2130 1816 2137 2149
= 698 2114
= 1 2014
refl 1160
law 2153
subst 2152 1160 120 424 2154
refl 520
law 2156
subst 2151 120 1160 2155 2157
subst 2126 2127 1816 2150 2158
mp 2113 2125 2159
mp 1812 2112 2160
intro 2161
mp 2111 424 2162
intro 2163
gen 2164
mp 100 424 2165
intro 2166
dne 2167
mp 1815 424 2168
intro 2169
mp 173 2107 2170
intro 2171
dne 2172
mp 1815 424 2173
intro 2174
gen 2175
mp 1811 424 2176
intro 2177
dne 2178
mp 1772 424 2179
intro 2180
gen 2181
mp 222 424 2182
intro 2183
dne 2184
intro 2185
intro 2186
gen 2187
gen 2188
gen 2189
mp 236 1807 2190
intro 2191
spec 192 1 424
spec 191 0 2193
mp 216 2194 424
spec 95 1 424
mp 95 2195 2196
intro 2197
gen 2198
mp 218 2192 2199
intro 2200
spec 343 1 424
mp 197 2202 424
mp 201 2203 424
intro 2204
intro 2205
gen 2206
intro 2207
gen 2208
gen 2209
mp 212 2201 2210
intro 2211
= 150 17
imp 2213 82
all 2214
imp 2215 82
spec 162 5 424
s 105
+ 2218 1
= 2219 17
imp 2220 82
all 2221
imp 2222 82
= 2219 5
imp 2224 82
all 2225
imp 2226 82
imp 101 2227
imp 2223 2228
s 120
+ 2230 1
= 2231 17
imp 2232 82
all 2233
imp 2234 82
= 2231 5
imp 2236 82
all 2237
imp 2238 82
imp 101 2239
imp 2235 2240
all 2241
spec 118 6 424
spec 2242 1 2243
spec 2229 5 2244
imp 768 82
imp 2246 2227
imp 114 2247
spec 188 5 424
spec 2248 1 2249
mp 101 2250 424
mp 181 2251 424
mp 185 2245 2252
mp 177 2253 424
mp 2216 2217 2254
intro 2255
dne 2256
intro 2257
intro 2258
gen 2259
gen 2260
mp 193 2212 2261
intro 2262
spec 171 1 424
mp 165 2264 424
= 2231 105
imp 2266 82
all 2267
imp 2268 82
spec 2267 1 424
+ 2230 5
= 2271 1
= 1 1223
refl 139
law 2274
subst 2273 139 17 424 2275
subst 1823 17 139 2276 1825
= 2271 121
= 1 17
refl 5
law 2280
subst 2279 5 166 424 2281
+ 202 1332
+ 105 166
+ 120 6
= 1 2285
= 2285 1
+ 202 1
+ 105 2288
+ 202 5
+ 120 2290
= 2291 1
+ 202 106
+ 202 1684
= 2294 2288
spec 878 1 879
refl 2293
law 2297
subst 2295 106 1332 2296 2298
+ 120 2288
+ 202 121
= 2300 2301
+ 258 8
+ 5 1016
= 2303 2304
all 2305
spec 34 105 424
spec 2306 202 2307
spec 2302 1 2308
subst 2292 2293 2283 2299 2309
= 2285 121
= 6 1
+ 1 202
spec 15 1 424
spec 14 202 2314
+ 5 202
= 1 2316
= 2316 1
+ 1 0
s 2319
s 787
= 2321 166
add0 1
law 2323
refl 2320
law 2325
subst 2322 2319 1 2324 2326
addS 1 0
law 2328
subst 2318 2320 166 2327 2329
refl 2313
law 2331
subst 2317 2313 166 2330 2332
subst 2312 2313 2288 2315 2333
refl 2284
law 2335
subst 2311 166 2288 2334 2336
subst 2287 2289 2283 2310 2337
subst 2286 2284 2283 2338 2336
+ 202 105
+ 2340 1
+ 202 120
+ 2342 5
= 2343 1
+ 2342 1
= 2345 2301
+ 2290 1
+ 202 8
= 2347 2348
all 2349
spec 23 202 424
spec 2350 105 2351
spec 2346 1 2352
subst 2344 2293 2283 2299 2353
= 2271 13
= 2230 1
+ 105 202
spec 878 202 879
+ 120 202
= 1 2359
= 2359 1
+ 105 0
s 2362
+ 120 0
s 2364
= 2365 166
add0 105
law 2367
refl 2363
law 2369
subst 2366 2362 105 2368 2370
addS 105 0
law 2372
subst 2361 2363 2218 2371 2373
refl 2357
law 2375
subst 2360 2357 2218 2374 2376
subst 2356 2357 2340 2358 2377
refl 2219
law 2379
subst 2355 2218 2340 2378 2380
subst 2272 2341 2283 2354 2381
subst 2272 2283 2284 2339 2382
subst 2278 166 5 2282 2383
subst 2272 139 17 2277 2384
mp 2220 2270 2385
intro 2386
mp 2269 424 2387
intro 2388
gen 2389
mp 169 2265 2390
intro 2391
dne 2392
mp 2223 424 2393
intro 2394
= 105 1
= 105 106
= 1 5
refl 1
law 2399
subst 2398 1 0 424 2400
= 1 2362
+ 17 0
add0 17
law 2404
refl 2403
law 2406
subst 2402 2403 17 2405 2407
subst 2397 0 1 2401 2408
subst 2396 25 5 424 2409
mp 37 424 2410
intro 2411
dne 2412
mp 2223 424 2413
intro 2414
mp 165 2395 2415
intro 2416
dne 2417
mp 2223 424 2418
intro 2419
gen 2420
mp 100 424 2421
intro 2422
dne 2423
intro 2424
intro 2425
gen 2426
gen 2427
mp 189 2263 2428
intro 2429
imp 185 82
= 8 149
imp 2432 82
all 2433
imp 2434 82
imp 2431 2435
all 2436
imp 179 2437
all 2438
imp 95 82
imp 2440 216
all 2441
ind 179
mp 95 424 2196
intro 2444
dne 2445
intro 2446
gen 2447
mp 2442 2443 2448
= 25 2218
imp 2450 82
all 2451
imp 2452 82
= 8 2230
imp 2454 82
all 2455
imp 2456 82
spec 156 1 424
spec 155 17 2458
= 121 5
imp 2460 82
all 2461
imp 2462 82
imp 2463 82
= 8 120
imp 2465 82
all 2466
imp 2467 82
imp 2464 2468
spec 2469 1 424
= 2231 6
imp 2471 82
all 2472
imp 2473 82
imp 2463 2474
spec 156 17 424
spec 2475 1 2476
mp 114 2477 424
subst 2239 166 5 2282 2478
mp 2223 424 2479
intro 2480
mp 2086 2470 2481
mp 2090 2459 2482
subst 2457 166 5 2282 2483
mp 2453 424 2484
intro 2485
gen 2486
mp 169 2265 2487
intro 2488
dne 2489
mp 2435 424 2490
intro 2491
= 8 2218
imp 2493 82
all 2494
imp 2495 82
spec 95 6 424
subst 2496 0 1 2401 2497
mp 2435 424 2498
intro 2499
mp 165 2492 2500
intro 2501
dne 2502
intro 2503
gen 2504
intro 2505
gen 2506
mp 2439 2449 2507
mp 180 2430 2508
intro 2509
= 166 0
imp 2511 82
= 6 166
imp 2513 82
all 2514
imp 2515 82
imp 2512 2516
imp 171 2517
all 2518
= 0 0
imp 2520 82
= 0 166
imp 2522 82
all 2523
imp 2524 82
imp 2521 2525
ind 171
refl 0
law 2528
mp 2520 424 2529
intro 2530
dne 2531
intro 2532
mp 2526 2527 2533
= 166 166
spec 2514 1 424
refl 166
law 2537
mp 2535 2536 2538
intro 2539
intro 2540
intro 2541
gen 2542
mp 2519 2534 2543
mp 172 2510 2544
intro 2545
nz 1
law 2547
+ 5 166
= 2549 787
+ 1 6
= 2551 2319
= 6 0
imp 2552 2553
+ 1 149
= 2555 13
= 149 5
imp 2556 2557
all 2558
spec 46 166 424
spec 2559 0 2560
spec 2554 5 2561
+ 17 6
= 2563 1
+ 149 5
= 2565 1
= 1 2403
refl 787
law 2568
subst 2567 787 5 789 2569
subst 2566 5 787 2570 424
+ 202 13
= 1 2565
+ 202 17
+ 2574 5
= 2575 1
+ 202 18
= 2577 2288
refl 2348
law 2579
subst 2578 8 13 1798 2580
+ 2574 1
+ 202 25
= 2582 2583
spec 2350 5 2351
spec 2584 1 2585
subst 2576 2348 2572 2581 2586
= 2565 13
= 149 1
spec 447 202 448
+ 17 202
= 1 2591
= 2591 1
s 2403
= 2594 166
refl 2321
law 2596
subst 2595 787 5 789 2597
addS 5 0
law 2599
subst 2593 2321 6 2598 2600
refl 2316
law 2602
subst 2592 2316 6 2601 2603
subst 2589 2316 2290 2590 2604
refl 7
law 2606
subst 2588 6 2290 2605 2607
subst 2566 2347 2572 2587 2608
subst 2573 7 2572 2609 2607
+ 5 2288
+ 17 2290
= 2612 1
+ 17 2288
= 2614 2583
+ 105 8
+ 5 106
= 2616 2617
all 2618
spec 34 5 424
spec 2619 202 2620
spec 2615 1 2621
subst 2613 2348 2572 2581 2622
= 2563 25
refl 2549
law 2625
subst 2624 166 2288 2334 2626
subst 2564 2611 2572 2623 2627
subst 2564 2572 7 2610 2628
subst 2564 7 787 2571 2629
mp 2550 2562 2630
mp 2511 2548 2631
mp 82 424 2632
intro 2633
gen 2634
mp 160 424 2635
intro 2636
dne 2637
intro 2638
gen 2639
mp 163 2546 2640
intro 2641
= 2219 149
imp 2643 82
all 2644
imp 2645 82
spec 2644 1 424
+ 2218 5
= 2648 166
= 1 139
refl 25
law 2651
subst 2650 25 5 424 2652
subst 2279 5 25 2653 2281
= 2648 1
+ 202 42
s 25
s 139
= 1 2658
= 2658 1
+ 42 202
+ 1297 202
= 2662 1
+ 1 2574
= 2611 2348
spec 34 1 424
spec 33 202 2666
spec 2665 17 2667
+ 1 2591
+ 5 2357
= 2670 8
spec 1333 202 1334
refl 2669
law 2673
subst 2671 2591 2574 2672 2674
+ 1297 1
= 2676 2617
spec 23 1 424
spec 22 17 2678
spec 2677 202 2679
subst 2663 2669 2664 2675 2680
subst 2663 2664 2656 2668 2681
s 42
= 1 2662
+ 42 0
s 2685
+ 1297 0
s 2687
= 2688 166
add0 42
law 2690
refl 2686
law 2692
subst 2689 2685 42 2691 2693
addS 42 0
law 2695
subst 2663 2686 2683 2694 2696
refl 2661
law 2698
subst 2684 2661 2683 2697 2699
= 2658 166
refl 2657
law 2702
subst 2701 25 42 1335 2703
subst 2660 2683 2661 2700 2704
subst 2660 2661 2656 2682 2705
subst 2659 2657 2656 2706 2703
+ 2340 5
= 2708 1
+ 202 139
= 2710 2288
refl 2583
law 2712
subst 2711 25 42 1335 2713
= 2341 2293
spec 2350 17 2351
spec 2715 1 2716
subst 2709 2583 2656 2714 2717
= 2648 13
= 2218 1
= 1 2357
= 2357 1
= 2363 166
refl 2594
law 2724
subst 2723 2403 17 2405 2725
addS 17 0
law 2727
subst 2722 2594 149 2726 2728
refl 2591
law 2730
subst 2721 2591 149 2729 2731
subst 2720 2591 2574 2672 2732
refl 150
law 2734
subst 2719 149 2574 2733 2735
subst 2655 2582 2656 2718 2736
subst 2655 2656 2657 2707 2737
subst 2649 25 5 2654 2738
mp 151 2647 2739
intro 2740
mp 2646 424 2741
intro 2742
gen 2743
mp 100 424 2744
intro 2745
dne 2746
intro 2747
gen 2748
gen 2749
mp 157 2642 2750
intro 2751
spec 123 1 424
+ 106 5
= 2754 18
= 1842 106
= 1684 105
imp 2756 2757
+ 258 17
+ 2759 1
= 2760 8
= 2759 5
imp 2761 2762
all 2763
spec 40 106 424
spec 2764 17 2765
spec 2758 5 2766
+ 1684 17
= 2768 1
+ 1 1297
+ 1223 5
= 1 2771
= 2771 1
+ 1599 5
= 2774 1
+ 5 1332
spec 2619 1 2620
spec 32 105 2777
+ 17 1684
= 2779 25
refl 2617
law 2781
subst 2780 106 1332 2296 2782
+ 1599 1
+ 17 121
= 2784 2785
= 140 2616
all 2787
spec 23 5 424
spec 2788 105 2789
spec 2786 1 2790
subst 2775 2617 2776 2783 2791
subst 2775 2776 2770 2778 2792
= 2771 13
refl 140
law 2795
subst 2794 139 1297 1624 2796
subst 2773 2676 2770 2793 2797
subst 2772 140 2770 2798 2796
+ 1332 5
+ 5 120
+ 2801 17
= 2802 1
+ 1 139
+ 5 1223
= 2805 8
refl 2804
law 2807
subst 2806 139 1297 1624 2808
+ 2801 1
+ 5 121
= 2810 2811
spec 22 105 2678
spec 2812 5 2813
subst 2803 2804 2770 2809 2814
= 2768 42
refl 2754
law 2817
subst 2816 106 1332 2296 2818
subst 2769 2800 2770 2815 2819
subst 2769 2770 140 2799 2820
subst 2769 140 18 424 2821
mp 2755 2767 2822
mp 107 2753 2823
intro 2824
mp 125 424 2825
intro 2826
gen 2827
mp 143 424 2828
intro 2829
dne 2830
intro 2831
gen 2832
gen 2833
gen 2834
mp 148 2752 2835
intro 2836
* 258 105
+ 2838 1
= 2839 126
imp 2840 82
all 2841
imp 2842 82
* 395 120
+ 2844 1
= 2845 2838
imp 2846 82
all 2847
imp 2848 82
+ 428 294
+ 2838 2850
= 2851 126
spec 2847 2850 424
+ 356 57
+ 2844 2854
= 2855 451
= 1 258
+ 395 17
= 1 2858
refl 1853
law 2860
subst 2859 1853 120 424 2861
refl 120
law 2863
subst 2857 120 1853 2862 2864
* 2858 5
+ 356 2866
+ 2844 2867
* 2858 1
= 2868 2869
= 1 1684
refl 106
law 2872
subst 2871 106 17 424 2873
subst 1823 17 106 2874 1825
= 2868 1
* 1 258
+ 428 366
+ 2877 2878
+ 57 2879
* 1853 106
* 2858 1684
= 1 2882
= 2882 1
+ 5 258
* 2885 1332
+ 17 395
* 2887 2801
= 2888 1
+ 57 428
+ 2877 366
+ 2890 2891
+ 1031 356
* 120 395
+ 1026 2894
+ 2893 2895
= 2896 1
+ 428 2891
+ 57 2898
+ 356 2895
+ 1031 2900
+ 1031 1
= 2901 2902
+ 1026 1
+ 356 2904
+ 356 1
+ 1026 2906
= 2905 2907
+ 366 8
+ 366 1
+ 5 2910
= 2909 2911
all 2912
spec 34 428 424
spec 2913 2877 2914
spec 2908 366 2915
refl 2899
law 2917
subst 2903 2898 2879 2916 2918
+ 2893 1
+ 1031 2906
= 2920 2921
+ 1033 5
+ 2923 1
+ 1033 8
= 2924 2925
all 2926
spec 23 57 424
spec 2927 428 2928
spec 2922 2891 2929
subst 2897 2899 2880 2919 2930
* 5 1332
* 258 1332
+ 2932 2933
* 17 2801
* 395 2801
+ 2935 2936
= 2937 1
+ 2890 2933
+ 2893 2936
= 2940 2920
= 2936 1
+ 261 2838
+ 396 2844
= 2944 1
+ 2877 2838
+ 1026 2844
= 2947 2904
= 398 896
spec 59 258 424
spec 2949 105 2950
refl 2946
law 2952
subst 2948 2838 366 2951 2953
+ 1 2844
= 2944 2955
spec 2949 1 2950
refl 2943
law 2958
subst 2956 261 2877 2957 2959
subst 2945 2946 2891 2954 2960
* 395 8
+ 396 398
= 2962 2963
spec 2145 1 2146
spec 2964 105 2965
subst 2942 2943 2891 2961 2966
refl 2939
law 2968
subst 2941 2933 2891 2967 2969
+ 1 2936
= 2937 2971
= 2935 1
+ 52 428
+ 62 356
+ 1 356
= 2975 2976
= 63 422
spec 59 5 424
spec 2978 1 2979
refl 2974
law 2981
subst 2977 52 57 2980 2982
* 105 8
+ 128 219
= 2984 2985
all 2986
spec 67 5 424
spec 2987 1 2988
spec 65 105 2989
subst 2973 2974 2890 2983 2990
refl 2934
law 2992
subst 2972 2932 2890 2991 2993
subst 2938 2939 2892 2970 2994
* 2887 1
+ 63 398
= 2996 2997
* 139 1
+ 219 52
= 2999 3000
all 3001
spec 73 5 424
spec 3002 258 3003
spec 2998 1332 3004
subst 2889 2934 2892 2995 3005
subst 2889 2892 2880 2931 3006
* 2885 106
* 2887 1684
= 3009 2996
refl 3008
law 3011
subst 3010 106 1332 2296 3012
* 1 1684
= 2882 3014
spec 1404 5 1405
refl 2881
law 3017
subst 3015 1853 2885 3016 3018
subst 2884 3008 2886 3013 3019
subst 2884 2886 2880 3007 3020
subst 2883 2881 2880 3021 3018
+ 2877 428
+ 57 3023
+ 366 3024
+ 1026 356
+ 1031 3026
+ 2894 3027
= 3028 1
+ 366 3023
+ 57 3030
+ 2894 3026
+ 1031 3032
= 3033 2902
= 3032 1
+ 366 428
+ 2877 3036
+ 2894 356
+ 1026 3038
= 3039 2904
+ 2894 1
+ 1 2894
= 3041 3042
spec 15 366 424
spec 3043 428 3044
refl 3037
law 3046
subst 3040 3036 2878 3045 3047
+ 2894 2904
+ 1026 3041
= 3049 3050
* 258 678
+ 3052 8
+ 3052 1
+ 5 3054
= 3053 3055
all 3056
spec 34 366 424
spec 3057 2877 3058
spec 3051 428 3059
subst 3035 3037 2879 3048 3060
refl 3031
law 3062
subst 3034 3030 2879 3061 3063
+ 2894 2902
+ 1031 3041
= 3065 3066
spec 3057 57 3058
spec 3067 3023 3068
subst 3029 3031 2880 3064 3069
* 1853 1
+ 428 3071
+ 366 3072
+ 2894 2867
= 3074 3041
= 2867 1
+ 57 2877
+ 428 3077
+ 1031 1026
+ 356 3079
= 3080 1
+ 428 2877
+ 57 3082
+ 356 1026
+ 1031 3084
= 3085 2902
= 2906 2976
spec 15 428 424
spec 3087 2877 3088
refl 3083
law 3090
subst 3086 3082 3023 3089 3091
+ 356 2902
= 3093 2921
spec 2913 57 2914
spec 3094 2877 3095
subst 3081 3083 3024 3092 3096
= 2867 2906
= 2866 1
* 2885 1
* 2887 5
= 3101 1
+ 52 261
+ 62 396
= 3104 1
+ 57 261
+ 1031 396
= 3107 2902
refl 3106
law 3109
subst 3108 261 2877 2957 3110
= 3104 2114
refl 3103
law 3113
subst 3112 52 57 2980 3114
subst 3105 3106 3077 3111 3115
spec 2998 1 3004
subst 3102 3103 3077 3116 3117
= 2866 57
refl 3071
law 3120
subst 3119 1853 2885 3016 3121
subst 3099 3100 3077 3118 3122
refl 3072
law 3124
subst 3098 3071 3077 3123 3125
subst 3076 3078 3024 3097 3126
refl 3073
law 3128
subst 3075 3072 3024 3127 3129
+ 1 2867
= 2868 3131
+ 2838 3072
refl 3133
law 3134
subst 3132 2838 366 2951 3135
subst 2876 3073 3025 3130 3136
subst 2876 3025 2880 3070 3137
subst 2876 2880 2881 3022 3138
subst 2870 106 17 2875 3139
subst 2856 1853 120 2865 3140
mp 2852 2853 3141
intro 3142
mp 2849 424 3143
intro 3144
gen 3145
mp 109 424 3146
intro 3147
dne 3148
mp 2843 424 3149
intro 3150
gen 3151
mp 124 424 3152
intro 3153
dne 3154
intro 3155
intro 3156
gen 3157
gen 3158
gen 3159
gen 3160
mp 138 2837 3161
intro 3162
= 121 17
imp 3164 82
all 3165
imp 3166 82
= 1016 105
imp 3168 82
all 3169
imp 3170 82
+ 120 8
= 3172 17
spec 3169 8 424
+ 258 18
= 3175 1
= 3175 13
= 1 120
= 1 2759
refl 1684
law 3180
subst 3179 1684 105 424 3181
refl 105
law 3183
subst 3178 105 1684 3182 3184
+ 1 2801
+ 2759 5
= 1 3187
= 3187 1
+ 17 258
+ 3190 5
= 3191 1
+ 5 877
spec 32 120 2777
+ 17 1853
= 3195 25
spec 1018 1 1019
refl 2811
law 3198
subst 3196 121 877 3197 3199
+ 3190 1
+ 17 1016
= 3201 3202
spec 2788 120 2789
spec 3203 1 3204
subst 3192 2811 3193 3200 3205
subst 3192 3193 3186 3194 3206
= 3187 13
spec 1018 5 1019
refl 1842
law 3210
subst 3208 1684 2801 3209 3211
subst 3189 2810 3186 3207 3212
subst 3188 1842 3186 3213 3211
+ 120 13
+ 258 1764
= 3216 1
+ 1 1684
+ 5 2759
= 3219 8
refl 3218
law 3221
subst 3220 1684 2801 3209 3222
spec 1289 1 1290
spec 2305 5 3224
subst 3217 3218 3186 3223 3225
= 3175 1016
refl 3172
law 3228
subst 3227 8 13 1798 3229
subst 3176 3215 3186 3226 3230
subst 3176 3186 1842 3214 3231
subst 3177 1684 105 3185 3232
subst 3176 106 17 2875 3233
mp 3173 3174 3234
intro 3235
mp 3171 424 3236
intro 3237
gen 3238
mp 109 424 3239
intro 3240
dne 3241
mp 3167 424 3242
intro 3243
gen 3244
mp 109 424 3245
intro 3246
dne 3247
intro 3248
intro 3249
gen 3250
gen 3251
gen 3252
mp 119 3163 3253
intro 3254
= 787 1
spec 99 0 424
= 2403 1
subst 3258 5 1 424 789
mp 3256 3257 3259
intro 3260
intro 3261
gen 3262
gen 3263
mp 104 3255 3264
intro 3265
spec 93 1 424
spec 3 1 424
mp 3 3267 3268
intro 3269
gen 3270
mp 96 3266 3271
intro 3272
= 2319 1
spec 88 0 424
mp 3274 3275 2324
intro 3276
gen 3277
mp 91 3273 3278
intro 3279
* 1 0
= 3281 0
spec 83 0 424
mul0 1
law 3284
mp 3282 3283 3285
intro 3286
gen 3287
mp 86 3280 3288
intro 3289
* 62 166
* 5 166
* 17 3292
= 3291 3293
imp 77 3294
all 3295
* 52 0
* 5 3281
= 3297 3298
ind 77
* 62 0
= 3301 1
= 0 1
* 5 0
= 438 63
= 1 3304
refl 3281
law 3307
subst 3306 3281 0 3285 3308
refl 3304
law 3310
subst 3305 0 3281 3309 3311
= 1 438
mul0 5
law 3314
subst 3313 3304 0 3315 3311
subst 3303 3304 3298 3312 3316
mul0 52
law 3318
subst 3302 0 3298 3317 3319
mp 3299 3300 3320
* 839 6
= 3322 1
+ 75 62
* 839 5
+ 3325 839
= 3326 1
+ 76 62
* 105 62
+ 3329 839
= 3330 1
+ 52 5
* 17 3332
+ 62 17
* 105 3334
= 3335 219
* 17 6
= 1 3337
mulS 5 1
law 3339
refl 3292
law 3341
subst 3338 3292 3332 3340 3342
refl 3333
law 3344
subst 3336 3332 3292 3343 3345
= 1 3335
+ 62 1
* 105 3348
+ 3329 219
= 3349 3350
* 120 8
+ 292 294
= 3352 3353
all 3354
spec 67 17 424
spec 3355 52 3356
spec 3351 5 3357
subst 3347 3333 3328 3358 3345
subst 3331 3333 3293 3346 3359
+ 1 839
= 3326 3361
refl 3324
law 3363
subst 3362 75 76 424 3364
subst 3327 3328 3293 3360 3365
mulS 62 1
law 3367
subst 3323 3324 3293 3366 3368
intro 3369
gen 3370
mp 3296 3321 3371
gen 3372
gen 3373
mp 80 3290 3374
intro 3375
* 1808 5
= 3377 1
* 1 18
* 5 1808
= 3380 1
+ 422 57
+ 428 1031
= 3383 1
+ 63 57
+ 128 1031
+ 128 1
= 3386 3387
spec 59 1 424
spec 58 5 3389
refl 3385
law 3391
subst 3388 57 52 3390 3392
+ 1 1031
= 3383 3394
spec 58 17 3389
refl 3382
law 3397
subst 3395 422 63 3396 3398
subst 3384 3385 70 3393 3399
* 5 106
+ 428 52
= 3401 3402
spec 67 1 424
spec 66 17 3404
spec 3403 5 3405
subst 3381 3382 70 3400 3406
* 1808 1
* 1 1808
= 3408 3409
spec 59 18 424
spec 3410 1 3411
subst 3378 3379 70 3407 3412
gen 3413
gen 3414
gen 3415
mp 74 3376 3416
intro 3417
* 17 2549
* 17 166
+ 62 3420
= 3419 3421
imp 65 3422
all 3423
* 5 2319
+ 52 3304
= 3425 3426
ind 65
* 17 787
= 3429 1
= 62 1
+ 52 0
+ 62 0
= 3433 3348
refl 3432
law 3435
subst 3434 0 3304 3316 3436
= 1 3433
add0 52
law 3439
subst 3438 3432 52 3440 3436
subst 3431 3432 3426 3437 3441
= 3429 63
refl 3425
law 3444
subst 3443 2319 1 2324 3445
subst 3430 52 3426 3442 3446
mp 3427 3428 3447
* 105 2563
= 3449 1
* 17 9
s 18
* 105 3452
= 3453 1
+ 61 17
* 105 18
+ 3456 105
= 3457 1
+ 64 17
+ 839 128
+ 3460 105
= 3461 1
+ 63 17
+ 62 3463
+ 128 105
+ 839 3465
+ 839 1
= 3466 3467
* 105 6
= 1 3469
mulS 17 1
law 3471
refl 3420
law 3473
subst 3470 3420 3463 3472 3474
refl 3464
law 3476
subst 3468 3463 3420 3475 3477
+ 3460 1
+ 839 3387
= 3479 3480
* 120 105
+ 3482 5
+ 3483 1
+ 3482 8
= 3484 3485
all 3486
spec 23 62 424
spec 3487 63 3488
spec 3481 17 3489
subst 3462 3464 3421 3478 3490
= 3457 1332
refl 3455
law 3493
subst 3492 61 64 424 3494
subst 3458 3459 3421 3491 3495
mulS 17 8
law 3497
subst 3454 3455 3421 3496 3498
= 3449 219
addS 5 1
law 3501
refl 3419
law 3503
subst 3500 2549 9 3502 3504
subst 3450 3451 3421 3499 3505
intro 3506
gen 3507
mp 3424 3448 3508
gen 3509
gen 3510
mp 68 3418 3511
intro 3512
* 166 5
= 3292 3514
imp 58 3515
all 3516
= 3281 48
ind 58
= 3304 1
* 0 5
= 1 3521
spec 49 1 424
refl 48
law 3524
subst 3522 48 0 3523 3525
subst 3520 0 48 3526 3285
mp 3518 3519 3527
= 3337 1
= 3334 1
+ 57 5
* 6 17
= 1 3532
spec 55 1 424
spec 54 5 3534
refl 3514
law 3536
subst 3533 3514 3531 3535 3537
= 3334 42
refl 3332
law 3540
subst 3539 52 57 424 3541
subst 3530 3531 3514 3538 3542
subst 3529 3332 3514 3543 3340
intro 3544
gen 3545
mp 3517 3528 3546
gen 3547
mp 60 3513 3548
intro 3549
* 6 166
+ 3292 166
= 3551 3552
imp 54 3553
all 3554
* 166 0
+ 3281 0
= 3556 3557
ind 54
* 6 0
= 3560 1
+ 3304 0
= 1 3562
add0 3281
law 3564
refl 3557
law 3566
subst 3563 3557 3281 3565 3567
subst 3303 3281 3557 3568 3309
mul0 166
law 3570
subst 3561 0 3557 3569 3571
mp 3558 3559 3572
* 149 6
= 3574 1
+ 51 6
* 149 5
+ 3577 149
= 3578 1
+ 53 6
+ 62 5
+ 3581 149
= 3582 1
+ 53 5
s 3584
+ 3581 17
s 3586
= 3587 1
+ 3332 1
s 3589
+ 3334 5
s 3591
= 3592 1
+ 3332 166
+ 3334 6
= 3595 2551
refl 3594
law 3597
subst 3596 3332 3292 3343 3598
= 1 3595
addS 3332 1
law 3601
subst 3600 3594 3590 3602 3598
subst 3593 3594 3552 3599 3603
= 3587 166
+ 3581 1
+ 3348 5
= 3606 3607
+ 839 5
+ 3609 1
+ 3467 5
= 3610 3611
all 3612
spec 29 52 424
spec 3613 1 3614
spec 3608 5 3615
refl 3585
law 3617
subst 3605 3584 3589 3616 3618
subst 3588 3590 3552 3604 3619
addS 53 5
law 3621
subst 3583 3585 3552 3620 3622
= 3578 2555
refl 3576
law 3625
subst 3624 51 53 424 3626
subst 3579 3580 3552 3623 3627
mulS 6 1
law 3629
subst 3575 3576 3552 3628 3630
intro 3631
gen 3632
mp 3555 3573 3633
gen 3634
mp 56 3550 3635
intro 3636
* 0 166
= 3638 0
imp 49 3639
all 3640
* 0 0
= 3642 0
ind 49
mul0 0
law 3645
mp 3643 3644 3646
* 0 6
= 3648 1
+ 48 0
+ 3521 0
= 3651 1
add0 48
law 3653
subst 3652 48 0 424 3654
mulS 0 1
law 3656
subst 3649 3650 0 3655 3657
intro 3658
gen 3659
mp 3641 3647 3660
mp 50 3637 3661
intro 3662
= 106 25
= 105 17
imp 3664 3665
= 121 8
= 120 5
imp 3667 3668
all 3669
spec 40 17 424
spec 3670 5 3671
spec 3666 1 3672
= 139 1
= 1297 1
spec 14 5 2314
subst 3675 13 8 3676 424
subst 3674 42 8 3677 1335
mp 36 3673 3678
intro 3679
gen 3680
gen 3681
gen 3682
mp 47 3663 3683
intro 3684
+ 17 166
= 3686 2549
imp 3687 37
imp 38 3688
all 3689
= 787 2319
imp 3691 97
ind 38
subst 3258 2319 1 2324 424
subst 768 787 1 3694 2570
intro 3695
mp 3692 3693 3696
= 2657 9
inj 25 8
law 3699
+ 105 6
= 3701 1
subst 3702 2549 9 3502 424
= 1 3701
addS 17 1
law 3705
refl 3686
law 3707
subst 3704 3686 2657 3706 3708
subst 2660 3686 9 3703 3709
mp 3698 3700 3710
mp 36 424 3711
intro 3712
intro 3713
gen 3714
mp 3690 3697 3715
gen 3716
gen 3717
mp 41 3685 3718
intro 3719
+ 105 18
= 3721 1
+ 1808 5
= 3723 1
+ 1764 1
+ 1908 1
+ 17 106
= 3726 3727
spec 2788 17 2789
spec 3728 1 3729
= 3723 13
spec 1333 5 1334
refl 19
law 3733
subst 3731 18 1764 3732 3734
subst 3724 3725 31 3730 3735
= 1 3723
+ 1808 1
+ 105 25
= 3738 3739
= 1842 3172
all 3741
spec 23 17 424
spec 3742 5 3743
spec 3740 1 3744
subst 3737 19 20 3745 3734
subst 3722 19 31 3736 3746
gen 3747
gen 3748
gen 3749
mp 35 3720 3750
intro 3751
+ 17 13
+ 139 17
= 1 3754
spec 3742 1 3743
spec 2787 5 3756
refl 26
law 3758
subst 3755 26 3753 3757 3759
= 3721 106
refl 20
law 3762
subst 3761 8 13 1798 3763
subst 3722 3753 26 3760 3764
subst 3724 20 26 3765 3745
gen 3766
gen 3767
gen 3768
mp 30 3752 3769
intro 3770
+ 18 166
+ 17 2549
= 3772 3773
imp 21 3774
all 3775
+ 8 0
+ 5 2319
= 3777 3778
ind 21
+ 18 0
= 3781 1
= 18 25
= 1 787
refl 2319
law 3785
subst 3784 2319 1 2324 3786
refl 8
law 3788
subst 3783 1 2319 3787 3789
add0 8
law 3791
subst 3782 8 3778 3790 3792
mp 3779 3780 3793
+ 1808 6
= 3795 1
s 19
s 3723
= 3798 1
s 20
s 3721
= 3801 1
+ 17 9
+ 105 3452
= 3804 106
= 1 2563
subst 3806 2549 9 3502 2626
refl 3803
law 3808
subst 3805 9 2549 3807 3809
= 1 3804
addS 17 8
law 3812
subst 3811 3803 3800 3813 3809
subst 3802 3803 3773 3810 3814
= 3798 166
refl 3797
law 3817
subst 3816 19 20 424 3818
subst 3799 3800 3773 3815 3819
addS 18 1
law 3821
subst 3796 3797 3773 3820 3822
intro 3823
gen 3824
mp 3776 3794 3825
gen 3826
gen 3827
mp 24 3771 3828
intro 3829
+ 166 5
= 2549 3831
imp 14 3832
all 3833
= 2319 2
ind 14
= 1 1843
refl 2
law 3838
subst 3837 2 1 3268 3839
subst 3256 1 2 3840 2324
mp 3835 3836 3841
= 3452 1
s 13
+ 6 17
= 1 3845
spec 11 1 424
spec 10 5 3847
refl 3831
law 3849
subst 3846 3831 3844 3848 3850
= 3452 166
refl 9
law 3853
subst 3852 8 13 424 3854
subst 3843 3844 3831 3851 3855
subst 2564 9 3831 3856 3502
intro 3857
gen 3858
mp 3834 3842 3859
gen 3860
mp 16 3830 3861
intro 3862
+ 6 166
s 2549
= 3864 3865
imp 10 3866
all 3867
+ 166 0
= 3869 2320
ind 10
+ 6 0
= 3872 1
subst 2513 1 2319 3787 2538
add0 166
law 3875
subst 3873 166 2320 3874 3876
mp 3870 3871 3877
+ 149 6
= 3879 1
s 7
s 2565
= 3882 1
s 9
s 3452
= 3885 166
refl 3884
law 3887
subst 3886 9 2549 3807 3888
= 3882 166
refl 3881
law 3891
subst 3890 7 9 424 3892
subst 3883 3884 3865 3889 3893
addS 6 1
law 3895
subst 3880 3881 3865 3894 3896
intro 3897
gen 3898
mp 3868 3878 3899
gen 3900
mp 12 3863 3901
intro 3902
+ 0 166
= 3904 166
imp 3 3905
all 3906
+ 0 0
= 3908 0
ind 3
add0 0
law 3911
mp 3909 3910 3912
+ 0 6
= 3914 1
s 2
s 1843
= 3917 166
refl 3916
law 3919
subst 3918 2 1 424 3920
addS 0 1
law 3922
subst 3915 3916 166 3921 3923
intro 3924
gen 3925
mp 3907 3913 3926
mp 4 3903 3927"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = ((n2 * n0) + n1)) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = ((n2 * n0) + n1)) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = ((n2 * n0) + n1))) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = ((n2 * n0) + n1))) → (n3 = (Nat.succ 0)))))))))) :=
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
