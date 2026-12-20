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
  peanis_table% "v n4
v n0
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
v n2
= 9 10
imp 8 11
= 9 0
imp 13 5
all 14
imp 15 5
z
= 1 17
imp 16 18
imp 19 5
imp 12 20
imp 21 5
v n1
* 23 1
= 24 10
imp 25 5
all 26
imp 27 5
imp 22 28
all 29
* 0 10
s 17
+ 31 32
= 24 33
imp 34 5
all 35
imp 36 5
* 3 10
+ 38 32
= 24 39
imp 40 5
all 41
imp 42 5
= 1 32
imp 43 44
imp 37 45
all 46
imp 30 47
all 48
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
* 122 1
= 241 17
imp 242 89
all 243
imp 244 89
= 70 5
imp 246 89
all 247
imp 248 89
= 241 5
imp 250 89
all 251
imp 252 89
imp 249 253
imp 245 254
all 255
all 256
all 257
= 59 122
imp 259 89
all 260
imp 261 89
= 59 17
imp 263 89
all 264
imp 265 89
= 1 51
imp 266 267
imp 262 268
all 269
= 59 137
imp 271 89
all 272
imp 273 89
imp 274 268
all 275
imp 270 276
imp 245 277
all 278
all 279
all 280
+ 51 1
= 282 5
imp 283 89
all 284
imp 285 89
= 25 69
imp 287 89
all 288
imp 289 89
imp 286 290
all 291
all 292
imp 202 118
imp 249 294
all 295
all 296
= 48 5
imp 298 89
all 299
imp 300 89
imp 301 201
all 302
imp 266 114
imp 249 304
all 305
all 306
= 59 51
imp 308 89
all 309
imp 310 89
imp 311 267
all 312
imp 226 89
all 314
imp 315 89
imp 316 201
all 317
= 241 18
imp 319 89
all 320
imp 321 89
imp 322 253
imp 245 323
all 324
all 325
all 326
= 241 69
imp 328 89
all 329
imp 330 89
imp 245 331
all 332
all 333
all 334
* 122 17
+ 336 51
= 59 337
imp 338 89
all 339
imp 340 89
imp 341 268
all 342
all 343
all 344
= 25 122
imp 346 89
all 347
imp 348 89
imp 349 211
imp 127 201
imp 351 89
imp 350 352
imp 353 89
imp 354 89
all 355
imp 356 89
all 357
all 358
imp 266 266
imp 102 360
all 361
imp 362 89
imp 92 363
imp 364 89
imp 365 89
imp 102 366
imp 367 89
all 368
imp 286 207
all 370
= 282 6
imp 372 89
all 373
imp 374 89
all 375
s 122
= 7 377
imp 378 89
all 379
imp 380 89
* 377 1
+ 382 5
= 383 17
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
imp 390 89
all 391
imp 392 89
all 393
all 394
= 7 122
imp 396 89
all 397
imp 398 89
+ 69 1
= 400 122
imp 401 89
imp 399 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 286 410
all 411
all 412
= 17 0
= 1 122
imp 414 415
= 282 122
imp 417 89
all 418
imp 419 89
+ 241 5
= 421 137
imp 422 89
all 423
imp 424 89
imp 425 89
imp 399 426
imp 427 89
imp 420 428
imp 429 89
imp 416 430
imp 431 89
imp 404 432
all 433
all 434
all 435
all 436
= 5 0
= 1 17
imp 438 439
= 282 17
imp 441 89
all 442
imp 443 89
= 7 17
imp 445 89
all 446
imp 447 89
+ 70 5
= 449 122
imp 450 89
all 451
imp 452 89
imp 453 89
imp 448 454
imp 455 89
imp 444 456
imp 457 89
imp 440 458
imp 459 89
imp 460 89
all 461
imp 462 89
all 463
all 464
imp 183 118
all 466
all 467
imp 262 266
imp 274 469
all 470
imp 471 89
imp 266 472
imp 473 89
imp 474 89
imp 262 475
imp 476 89
imp 274 266
imp 262 478
all 479
imp 480 89
imp 262 481
imp 482 89
imp 483 89
imp 266 484
imp 485 89
imp 477 486
all 487
all 488
all 489
imp 322 245
imp 253 491
all 492
all 493
all 494
+ 17 158
+ 0 241
= 496 497
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 249
all 505
all 506
v n5
* 508 5
+ 137 509
* 508 1
+ 122 511
= 510 512
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
+ 122 509
+ 17 511
= 520 521
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
= 510 521
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 528 535
imp 519 536
all 537
all 538
all 539
all 540
* 137 5
+ 122 542
* 137 1
+ 17 544
= 543 545
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
+ 17 542
+ 122 544
= 553 554
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 552 561
all 562
all 563
all 564
= 544 122
imp 566 89
all 567
imp 568 89
imp 552 528
imp 569 570
all 571
all 572
all 573
all 574
imp 249 504
all 576
all 577
= 59 508
imp 579 89
all 580
imp 581 89
imp 582 266
imp 274 583
all 584
imp 585 89
imp 274 586
imp 587 89
imp 588 89
imp 262 589
imp 590 89
imp 262 583
all 592
imp 593 89
imp 274 594
imp 595 89
imp 596 89
imp 266 597
imp 598 89
imp 591 599
imp 519 600
all 601
all 602
all 603
all 604
imp 414 438
= 7 137
imp 607 89
all 608
imp 609 89
+ 336 1
= 611 137
imp 612 89
imp 610 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 420 618
imp 619 89
imp 606 620
imp 621 89
imp 404 622
all 623
all 624
all 625
all 626
imp 438 201
imp 444 407
imp 629 89
imp 628 630
imp 631 89
imp 632 89
all 633
imp 634 89
all 635
all 636
imp 210 448
all 638
all 639
s 137
+ 641 1
s 508
= 642 643
imp 644 89
all 645
imp 646 89
* 641 5
+ 648 122
= 649 508
* 641 1
+ 651 17
= 652 508
imp 653 214
imp 650 654
imp 647 655
all 656
all 657
all 658
all 659
all 660
all 661
+ 377 1
= 663 508
imp 664 89
all 665
imp 666 89
* 137 122
+ 668 17
= 669 508
imp 670 89
imp 667 671
imp 672 89
= 7 508
imp 674 89
all 675
imp 676 89
+ 542 1
= 678 508
imp 679 89
imp 677 680
imp 681 89
= 122 5
= 17 1
imp 684 89
imp 683 685
imp 686 89
imp 682 687
imp 673 688
all 689
all 690
all 691
all 692
all 693
all 694
imp 432 404
imp 622 696
imp 420 697
all 698
all 699
all 700
all 701
imp 432 401
imp 622 703
all 704
all 705
all 706
all 707
+ 137 241
= 496 709
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 460 716
all 717
all 718
all 719
= 122 0
= 5 17
imp 721 722
= 282 137
imp 724 89
all 725
imp 726 89
= 179 137
imp 728 89
all 729
imp 730 89
+ 544 17
= 732 122
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 727 739
imp 740 89
imp 723 741
imp 742 89
imp 582 478
all 744
imp 745 89
imp 262 746
imp 747 89
imp 748 89
imp 274 749
imp 750 89
imp 599 751
imp 743 752
all 753
all 754
all 755
all 756
imp 477 89
all 758
imp 759 89
imp 349 760
all 761
all 762
all 763
all 760
all 765
* 336 1
= 767 158
imp 768 89
all 769
imp 770 89
imp 249 771
all 772
all 773
all 774
imp 414 89
imp 771 249
imp 776 777
all 778
all 779
all 780
= 241 508
imp 782 89
all 783
imp 784 89
= 241 137
imp 786 89
all 787
imp 788 89
v n6
= 59 790
imp 791 89
all 792
imp 793 89
imp 582 274
imp 794 795
all 796
imp 797 89
imp 789 798
imp 799 89
imp 800 89
imp 785 801
imp 802 89
* 17 508
= 59 804
imp 805 89
all 806
imp 807 89
* 17 137
= 59 809
imp 810 89
all 811
imp 812 89
* 17 122
= 59 814
imp 815 89
all 816
imp 817 89
imp 813 818
imp 808 819
imp 803 820
all 821
all 822
all 823
all 824
all 825
imp 114 249
all 827
all 828
= 55 17
imp 830 89
all 831
imp 832 89
imp 266 311
imp 262 834
all 835
imp 836 89
imp 97 837
imp 838 89
imp 839 89
imp 833 840
imp 841 89
imp 270 842
all 843
all 844
imp 262 267
imp 266 846
all 847
= 59 336
imp 849 89
all 850
imp 851 89
imp 852 262
imp 262 852
imp 854 89
imp 853 855
imp 856 89
imp 848 857
all 858
all 859
all 860
+ 508 1
= 862 137
imp 863 89
all 864
imp 865 89
imp 866 139
= 138 508
imp 868 89
all 869
imp 870 89
imp 871 201
imp 872 89
imp 867 873
imp 874 89
imp 875 89
all 876
= 25 508
imp 878 89
all 879
imp 880 89
= 8 137
imp 881 882
= 862 17
imp 884 89
all 885
imp 886 89
imp 887 201
imp 888 89
imp 883 889
imp 890 89
imp 891 89
all 892
imp 893 89
hyp
spec 358 17 895
spec 894 122 896
= 5 51
= 70 122
imp 899 89
all 900
imp 901 89
= 70 17
imp 903 89
all 904
imp 905 89
imp 274 267
imp 262 907
spec 908 5 895
spec 92 5 895
mp 906 909 910
= 544 17
imp 912 89
all 913
imp 914 89
= 544 5
imp 916 89
all 917
imp 918 89
imp 249 919
imp 915 920
all 921
spec 257 5 895
spec 922 1 923
spec 255 17 924
* 5 122
= 70 926
imp 927 89
all 928
imp 929 89
imp 930 249
imp 249 930
imp 932 89
imp 931 933
all 908
imp 582 267
imp 266 936
all 937
imp 813 266
imp 266 813
imp 940 89
imp 939 941
imp 942 89
imp 938 943
spec 860 1 895
spec 859 17 945
spec 944 5 946
mp 935 947 895
mp 931 895 895
intro 949
intro 950
mp 934 948 951
intro 952
dne 953
imp 866 89
* 1 17
= 1 926
* 1 122
= 958 0
= 1 5
mp 872 895 895
intro 961
intro 962
mp 874 895 963
intro 964
dne 965
+ 790 1
= 967 5
imp 968 89
all 969
imp 970 89
imp 971 89
= 8 790
imp 973 89
all 974
imp 975 89
imp 972 976
spec 216 137 895
spec 977 122 978
mp 955 979 895
mp 871 966 980
refl 1
law 982
subst 960 1 0 981 983
spec 49 17 895
subst 959 0 1 984 985
refl 956
law 987
subst 957 956 0 986 988
spec 102 5 895
subst 253 0 956 989 990
mp 930 895 991
intro 992
* 508 122
+ 994 51
+ 995 926
= 70 996
imp 997 89
all 998
imp 999 89
= 70 995
imp 1001 89
all 1002
imp 1003 89
* 790 137
+ 1005 51
= 241 1006
imp 1007 89
all 1008
imp 1009 89
+ 1006 5
= 241 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 253
imp 1010 1016
= 544 18
imp 1018 89
all 1019
imp 1020 89
imp 1021 919
imp 915 1022
all 1023
+ 156 51
spec 326 5 895
spec 1024 1025 1026
spec 1017 956 1027
mp 1004 1028 895
+ 1025 956
+ 668 51
= 1031 1
* 138 17
+ 1033 51
+ 508 5
* 1035 122
+ 1036 51
= 1037 1
+ 956 809
+ 51 1039
= 1 996
= 996 1
+ 51 809
+ 1043 956
* 122 508
+ 51 1045
+ 1046 926
= 1047 1
+ 809 956
+ 51 1049
+ 1045 926
+ 51 1051
= 1052 282
+ 1045 1
+ 1 1045
= 1054 1055
spec 15 809 895
spec 1056 956 1057
refl 1050
law 1059
subst 1053 1049 1039 1058 1060
+ 1046 1
+ 51 1054
= 1062 1063
+ 51 5
+ 1065 1
+ 51 8
= 1066 1067
all 1068
spec 23 51 895
spec 1069 809 1070
spec 1064 956 1071
subst 1048 1050 1040 1061 1072
+ 1 926
= 996 1074
= 995 1
+ 809 51
spec 1056 51 1057
+ 1 51
= 995 1079
* 1 508
= 511 1081
spec 66 137 895
spec 1082 17 1083
refl 1025
law 1085
subst 1080 156 809 1084 1086
subst 1076 1077 1043 1078 1087
refl 1030
law 1089
subst 1075 1025 1043 1088 1090
subst 1042 1044 1040 1073 1091
subst 1041 1030 1040 1092 1090
+ 1039 51
+ 926 1045
+ 1095 51
= 1096 1
+ 956 1043
+ 926 282
+ 926 1
+ 51 1100
= 1099 1101
+ 809 8
+ 809 1
+ 5 1104
= 1103 1105
all 1106
spec 34 956 895
spec 1107 51 1108
spec 1102 809 1109
+ 956 1077
+ 1045 51
+ 926 1112
= 1113 1100
refl 1111
law 1115
subst 1114 1077 1043 1078 1116
+ 1095 1
+ 926 1054
= 1118 1119
+ 809 5
+ 1121 1
= 1122 1103
all 1123
spec 23 956 895
spec 1124 809 1125
spec 1120 51 1126
subst 1097 1111 1098 1117 1127
subst 1097 1098 1040 1110 1128
= 1037 1079
= 1036 1
+ 1 137
* 1132 17
+ 5 508
* 1134 122
= 1135 1
+ 956 156
+ 926 994
= 1138 1100
refl 1137
law 1140
subst 1139 156 809 1084 1141
* 1134 1
+ 59 511
= 1143 1144
spec 80 1 895
spec 79 137 1146
spec 1145 17 1147
subst 1136 1137 1039 1142 1148
= 1036 958
+ 1 508
= 862 1151
spec 15 137 895
spec 1152 1 1153
refl 1033
law 1155
subst 1150 138 1132 1154 1156
subst 1131 1133 1039 1149 1157
refl 1034
law 1159
subst 1130 1033 1039 1158 1160
subst 1038 1094 1040 1129 1161
subst 1038 1040 1030 1093 1162
+ 958 51
= 1164 1037
= 1 137
= 1 1035
mp 867 895 895
intro 1168
intro 1169
mp 874 895 1170
intro 1171
dne 1172
mp 866 1173 895
refl 138
law 1175
subst 1167 138 122 1174 1176
refl 122
law 1178
subst 1166 122 138 1177 1179
subst 1165 138 122 1180 1160
subst 1032 1034 1030 1163 1181
subst 253 337 1030 1182 895
mp 1000 1029 1183
mp 930 895 1184
intro 1185
mp 955 993 1186
intro 1187
dne 1188
mp 930 954 1189
mp 249 925 1190
= 967 508
imp 1192 89
all 1193
imp 1194 89
imp 1195 863
= 862 790
imp 1197 89
all 1198
imp 1199 89
imp 1200 201
imp 1201 89
imp 1196 1202
imp 1203 89
imp 1204 274
spec 1205 1 895
mp 875 1206 895
mp 262 1191 1207
mp 902 911 1208
mp 898 895 1209
intro 1210
gen 1211
mp 877 897 1212
intro 1213
dne 1214
intro 1215
= 59 995
imp 1217 89
all 1218
imp 1219 89
imp 1220 846
all 1221
= 59 1025
imp 1223 89
all 1224
imp 1225 89
= 59 1006
imp 1227 89
all 1228
imp 1229 89
imp 1230 268
all 1231
imp 1232 270
imp 1004 1233
+ 158 51
spec 280 1 895
spec 279 1235 1236
spec 1234 5 1237
mp 1226 1238 895
* 790 17
+ 1240 51
= 59 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 268
all 1246
spec 344 122 895
spec 1247 5 1248
mp 1222 1239 1249
mp 848 1216 1250
intro 1251
intro 1252
gen 1253
intro 1254
gen 1255
gen 1256
gen 1257
intro 1258
* 17 51
spec 53 17 895
= 59 158
imp 1262 89
all 1263
imp 1264 89
imp 262 311
imp 266 1266
all 1267
imp 1268 89
imp 833 1269
imp 1270 89
imp 1271 89
imp 97 1272
imp 1273 89
= 55 122
imp 1275 89
all 1276
imp 1277 89
imp 274 311
imp 262 1279
all 1280
imp 1281 89
imp 1278 1282
imp 1283 89
imp 1284 89
imp 833 1285
imp 1286 89
= 59 156
imp 1288 89
all 1289
imp 1290 89
= 59 668
imp 1292 89
all 1293
imp 1294 89
* 137 51
= 59 1296
imp 1297 89
all 1298
imp 1299 89
imp 1295 1300
imp 1291 1301
imp 1287 1302
= 55 137
imp 1304 89
all 1305
imp 1306 89
imp 582 311
imp 274 1308
all 1309
imp 1310 89
imp 1307 1311
imp 1312 89
imp 1313 89
imp 1278 1314
imp 1315 89
= 59 1260
imp 1317 89
all 1318
imp 1319 89
imp 813 1320
imp 818 1321
imp 1316 1322
all 1323
imp 794 274
imp 582 1325
all 1326
imp 1327 89
imp 785 1328
imp 1329 89
imp 1330 89
imp 789 1331
imp 1332 89
imp 808 818
imp 813 1334
imp 1333 1335
all 1336
all 1337
spec 825 1 895
spec 824 5 1339
spec 1338 51 1340
spec 1324 17 1341
spec 1303 1 1342
spec 844 1 895
spec 843 5 1344
mp 848 1345 895
mp 1274 1343 1346
= 956 70
spec 1263 17 895
= 1 158
= 241 958
spec 66 17 895
spec 1351 1 1352
refl 70
law 1354
subst 1350 70 956 1353 1355
mp 1348 1349 1356
intro 1357
mp 1265 1347 1358
mp 852 1359 895
subst 249 1260 17 1261 1360
intro 1361
mp 853 895 1362
= 70 137
imp 1364 89
all 1365
imp 1366 89
= 70 542
imp 1368 89
all 1369
imp 1370 89
imp 1367 1371
spec 334 1 895
spec 333 17 1373
spec 1372 5 1374
mp 262 1375 895
intro 1376
mp 854 1363 1377
intro 1378
intro 1379
gen 1380
gen 1381
gen 1382
mp 861 1259 1383
intro 1384
spec 97 5 895
mp 833 895 1386
spec 97 1 895
mp 97 895 1388
spec 828 1 895
spec 827 51 1390
imp 274 846
spec 1392 1 895
mp 262 1393 895
mp 266 1394 895
mp 267 1391 1395
intro 1396
intro 1397
gen 1398
mp 836 1389 1399
intro 1400
mp 839 1387 1401
intro 1402
intro 1403
gen 1404
gen 1405
mp 845 1385 1406
intro 1407
subst 253 5 1 895 910
intro 1409
gen 1410
gen 1411
mp 829 1408 1412
intro 1413
imp 438 89
* 122 790
= 59 1416
imp 1417 89
all 1418
imp 1419 89
= 59 1045
imp 1421 89
all 1422
imp 1423 89
v n7
* 137 1425
= 59 1426
imp 1427 89
all 1428
imp 1429 89
* 137 790
= 59 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 266
imp 1430 1436
all 1437
imp 1438 89
imp 1424 1439
imp 1440 89
imp 1441 89
imp 1420 1442
imp 1443 89
imp 1444 89
all 1445
v n8
* 508 1447
= 59 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 469
all 1453
imp 1454 89
imp 266 1455
imp 1456 89
imp 1457 89
imp 1430 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
* 5 137
spec 765 1464 895
spec 1463 926 1465
* 122 137
= 70 1467
imp 1468 89
all 1469
imp 1470 89
= 241 1045
imp 1472 89
all 1473
imp 1474 89
= 241 1416
imp 1476 89
all 1477
imp 1478 89
mp 1441 895 895
intro 1480
intro 1481
mp 1443 895 1482
intro 1483
dne 1484
mp 1438 895 895
intro 1486
intro 1487
mp 1440 1485 1488
intro 1489
dne 1490
spec 1437 17 1491
= 804 804
spec 1477 508 895
refl 804
law 1495
mp 1493 1494 1496
intro 1497
mp 1479 1492 1498
= 809 809
spec 1473 137 895
refl 809
law 1502
mp 1500 1501 1503
intro 1504
mp 1475 1499 1505
* 137 508
= 241 1507
imp 1508 89
all 1509
imp 1510 89
= 70 1507
imp 1512 89
all 1513
imp 1514 89
imp 253 919
imp 569 1516
= 511 17
imp 1518 89
all 1519
imp 1520 89
= 511 5
imp 1522 89
all 1523
imp 1524 89
imp 249 1525
imp 1521 1526
all 1527
spec 257 17 895
spec 1528 5 1529
spec 1517 1467 1530
= 241 1431
imp 1532 89
all 1533
imp 1534 89
= 241 1426
imp 1536 89
all 1537
imp 1538 89
* 508 1425
= 59 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 262
imp 1452 1545
= 70 1431
imp 1547 89
all 1548
imp 1549 89
all 1546
imp 1551 89
imp 1550 1552
= 70 1426
imp 1554 89
all 1555
imp 1556 89
imp 1553 89
imp 1558 89
imp 1557 1559
mp 1558 895 895
intro 1561
intro 1562
mp 1560 895 1563
intro 1564
dne 1565
mp 1551 895 895
intro 1567
intro 1568
mp 1553 1566 1569
intro 1570
dne 1571
spec 1546 17 1572
mp 1539 1573 895
mp 1535 1574 895
mp 245 1531 1575
* 508 790
= 59 1577
imp 1578 89
all 1579
imp 1580 89
* 508 17
* 1582 1
= 1583 509
imp 1584 89
all 1585
imp 1586 89
imp 249 1587
* 1240 1
* 790 5
= 1589 1590
imp 1591 89
all 1592
imp 1593 89
imp 249 1594
all 1595
spec 774 122 895
spec 1596 1 1597
spec 1588 137 1598
= 59 1425
imp 1600 89
all 1601
imp 1602 89
= 59 1447
imp 1604 89
all 1605
imp 1606 89
imp 1603 794
imp 1607 1608
= 511 790
imp 1610 89
all 1611
imp 1612 89
all 1609
imp 1614 89
imp 1613 1615
= 511 1425
imp 1617 89
all 1618
imp 1619 89
imp 1616 89
imp 1621 89
imp 1620 1622
mp 1621 895 895
intro 1624
intro 1625
mp 1623 895 1626
intro 1627
dne 1628
mp 1614 895 895
intro 1630
intro 1631
mp 1616 1629 1632
intro 1633
dne 1634
spec 1609 1 1635
* 542 1
= 1637 1426
imp 1638 89
all 1639
imp 1640 89
imp 721 89
= 137 0
imp 1643 89
imp 1587 249
imp 1644 1645
= 508 0
imp 1647 89
imp 1594 249
imp 1648 1649
all 1650
spec 780 122 895
spec 1651 1 1652
spec 1646 790 1653
mp 1642 1654 895
= 1 542
refl 241
law 1657
subst 1656 241 5 895 1658
mp 1557 895 895
intro 1660
intro 1661
mp 1560 895 1662
intro 1663
dne 1664
subst 1452 5 241 1659 1665
mp 1641 1655 1666
mp 1603 1636 1667
= 1637 1431
imp 1669 89
all 1670
imp 1671 89
spec 1646 508 1653
mp 1642 1673 895
mp 1550 895 895
intro 1675
intro 1676
mp 1553 1566 1677
intro 1678
dne 1679
subst 1544 5 241 1659 1680
mp 1672 1674 1681
mp 794 1668 1682
mp 582 1599 1683
subst 1581 241 5 895 1684
mp 1515 1576 1685
mp 1511 895 1686
intro 1687
gen 1688
mp 252 1506 1689
intro 1690
dne 1691
mp 1471 895 1692
intro 1693
gen 1694
mp 1446 1466 1695
intro 1696
dne 1697
mp 818 895 1698
intro 1699
* 5 17
= 1 814
refl 5
law 1703
subst 439 5 0 895 1704
subst 959 0 5 1705 985
refl 1701
law 1707
subst 1702 1701 0 1706 1708
spec 102 1 895
subst 249 0 1701 1709 1710
mp 818 895 1711
intro 1712
mp 1415 1700 1713
intro 1714
dne 1715
intro 1716
intro 1717
intro 1718
gen 1719
gen 1720
gen 1721
gen 1722
gen 1723
mp 826 1414 1724
intro 1725
spec 243 1 895
= 137 203
imp 1728 89
all 1729
spec 208 122 895
mp 1642 1731 895
= 158 17
* 158 203
= 1734 230
* 156 203
* 122 203
= 1736 1737
= 156 122
imp 1738 1739
* 994 203
= 1741 231
= 994 5
imp 1742 1743
all 1744
spec 239 158 895
spec 1745 17 1746
spec 1740 1 1747
* 156 1
= 1749 241
* 156 508
= 1751 1
* 668 5
* 508 137
* 1754 17
= 1755 1
subst 1756 156 809 1084 895
* 5 1467
= 1 1755
* 1467 5
* 1507 17
= 1761 1
* 122 1464
* 137 804
= 1764 1
* 926 137
* 809 1
* 17 544
= 1767 1768
* 158 1
* 122 59
= 1770 1771
all 1772
spec 86 5 895
spec 1773 122 1774
spec 1769 137 1775
* 158 137
= 1751 1081
* 1 137
= 544 1779
spec 66 122 895
spec 1780 5 1781
refl 1777
law 1783
subst 1778 158 926 1782 1784
= 1 1751
* 137 70
= 1749 1787
* 509 1
* 508 59
= 1789 1790
all 1791
spec 86 122 895
spec 1792 5 1793
spec 1788 137 1794
subst 1786 1777 1763 1795 1784
subst 1765 1777 1766 1785 1796
subst 1765 1766 1758 1776 1797
* 122 542
* 137 1582
= 1800 544
spec 1082 5 1083
refl 1799
law 1803
subst 1801 542 1464 1802 1804
* 1507 1
* 137 511
= 1806 1807
spec 1792 137 1793
spec 1808 5 1809
subst 1762 1799 1763 1805 1810
subst 1762 1763 1758 1798 1811
= 1755 956
spec 1082 122 1083
refl 1753
law 1815
subst 1813 668 1467 1814 1816
subst 1756 1760 1758 1812 1817
subst 1759 1753 1758 1818 1816
subst 1752 1766 1758 1776 1785
subst 1752 1758 1753 1819 1820
subst 1752 1753 809 1757 1821
subst 1750 137 203 895 1822
mp 1735 1748 1823
mp 1733 895 1824
intro 1825
gen 1826
mp 1730 1732 1827
intro 1828
dne 1829
mp 246 1727 1830
intro 1831
mp 245 895 1832
intro 1833
gen 1834
mp 770 895 1835
intro 1836
dne 1837
intro 1838
intro 1839
gen 1840
gen 1841
gen 1842
mp 781 1726 1843
intro 1844
* 668 1
= 1846 156
imp 1847 89
all 1848
imp 1849 89
spec 1848 1 895
= 1753 1
* 122 70
* 137 158
= 1854 544
refl 1853
law 1856
subst 1855 70 5 895 1857
* 1 814
= 1 1854
= 1854 1
* 122 956
* 137 926
= 1863 1
* 1 336
* 5 668
= 1866 59
spec 1780 17 1781
refl 1865
law 1869
subst 1867 336 814 1868 1870
* 958 17
* 1464 1
* 5 544
= 1873 1874
spec 86 1 895
spec 85 122 1876
spec 1875 17 1877
* 241 17
* 542 122
= 1880 958
spec 1780 1 1781
refl 1879
law 1883
subst 1881 241 958 1882 1884
= 1 1880
* 137 59
= 1637 1887
spec 1792 1 1793
spec 1888 17 1889
subst 1886 1879 1862 1890 1884
subst 1864 1879 1872 1885 1891
subst 1864 1872 1865 1878 1892
subst 1864 1865 1859 1871 1893
subst 1855 70 956 1353 1857
subst 1861 1862 1859 1894 1895
subst 1860 1853 1859 1896 1857
* 814 1
= 1760 1
* 17 958
= 1763 1
* 956 122
* 926 1
* 5 241
= 1903 1904
spec 85 17 1876
spec 1905 122 1906
* 70 122
= 1777 1779
refl 1908
law 1910
subst 1909 70 956 1353 1911
= 1 1777
all 1888
spec 86 17 895
spec 1914 1 1915
spec 1772 122 1916
subst 1913 1908 1900 1917 1911
subst 1901 1908 1902 1912 1918
subst 1901 1902 1859 1907 1919
* 17 241
= 1799 241
refl 1921
law 1923
subst 1922 241 958 1882 1924
* 1467 1
* 122 544
= 1926 1927
spec 1914 122 1915
spec 1928 1 1929
subst 1899 1921 1900 1925 1930
subst 1899 1900 1859 1920 1931
= 1753 64
refl 767
law 1934
subst 1933 336 814 1868 1935
subst 1852 1898 1859 1932 1936
subst 1852 1859 1853 1897 1937
subst 1852 1853 158 1858 1938
mp 768 1851 1939
intro 1940
mp 1850 895 1941
intro 1942
gen 1943
mp 248 895 1944
intro 1945
dne 1946
intro 1947
gen 1948
gen 1949
gen 1950
mp 775 1845 1951
intro 1952
= 25 17
imp 1954 89
all 1955
imp 1956 89
= 123 122
imp 1958 89
all 1959
imp 1960 89
imp 582 469
all 1962
imp 1963 89
imp 266 1964
imp 1965 89
imp 1966 89
imp 274 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1961 1972
= 25 137
imp 1974 89
all 1975
imp 1976 89
imp 1977 760
all 1978
spec 763 5 895
spec 1979 5 1980
spec 1973 1 1981
spec 107 5 895
mp 1957 1982 1983
gen 1984
gen 1985
mp 766 1953 1986
intro 1987
= 25 377
imp 1989 89
all 1990
imp 1991 89
imp 1992 760
all 1993
all 1994
imp 763 1995
all 1996
= 25 0
imp 1998 89
all 1999
imp 2000 89
imp 2001 760
all 2002
all 2003
ind 763
imp 262 360
all 2006
imp 2007 89
imp 92 2008
imp 2009 89
imp 2010 89
imp 266 2011
imp 2012 89
spec 758 1 895
imp 262 262
imp 266 2015
all 2016
imp 2017 89
imp 906 2018
imp 2019 89
imp 2020 89
imp 249 2021
imp 2022 89
spec 317 5 895
mp 2001 2024 895
subst 439 5 0 2025 1704
spec 368 1 895
subst 2023 0 5 2026 2027
mp 2013 2014 2028
intro 2029
intro 2030
gen 2031
gen 2032
mp 2004 2005 2033
imp 414 960
= 421 17
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 399 2040
imp 2041 89
imp 420 2042
imp 2043 89
imp 2035 2044
imp 2045 89
imp 2046 89
all 2047
spec 464 1 895
spec 463 5 2049
imp 751 89
all 2051
imp 2052 89
imp 599 89
all 2054
imp 882 89
all 2056
imp 2057 89
imp 881 760
= 25 790
imp 2060 89
all 2061
imp 2062 89
imp 2063 760
all 2064
spec 2065 1 895
spec 2059 17 2066
= 7 641
imp 2068 89
all 2069
imp 2070 89
spec 467 1 895
spec 466 122 2072
= 123 641
imp 2074 89
all 2075
imp 2076 89
= 138 5
imp 2078 89
all 2079
imp 2080 89
imp 2081 196
imp 731 2082
= 663 17
imp 2084 89
all 2085
imp 2086 89
= 663 5
imp 2088 89
all 2089
imp 2090 89
imp 118 2091
imp 2087 2092
all 2093
spec 135 203 895
spec 2094 17 2095
spec 2083 377 2096
mp 2043 895 895
intro 2098
intro 2099
mp 2045 895 2100
intro 2101
dne 2102
= 0 17
imp 2104 89
= 2 122
imp 2106 89
all 2107
imp 2108 89
= 0 1
imp 2110 89
imp 2111 286
imp 112 2112
spec 220 0 895
spec 2113 17 2114
spec 112 17 895
mp 2109 2115 2116
refl 0
law 2118
subst 201 0 17 895 2119
mp 414 895 2120
intro 2121
mp 2105 2117 2122
mp 420 2103 2123
mp 399 895 895
intro 2125
intro 2126
mp 2041 2124 2127
intro 2128
dne 2129
mp 399 2097 2130
mp 2077 2131 895
mp 2071 2073 2132
mp 2058 2067 2133
imp 794 583
all 2135
imp 2136 89
imp 274 2137
imp 2138 89
imp 2139 89
imp 582 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
spec 2143 1 895
= 17 122
imp 1643 2147
= 282 508
imp 2149 89
all 2150
imp 2151 89
+ 511 122
= 2153 137
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 667 2158
imp 2159 89
imp 2152 2160
imp 2161 89
imp 2148 2162
imp 2163 89
imp 794 266
imp 274 2165
all 2166
imp 2167 89
imp 582 2168
imp 2169 89
imp 2170 89
imp 262 2171
imp 2172 89
imp 2173 2142
imp 2164 2174
= 5 137
imp 1647 2176
= 282 790
imp 2178 89
all 2179
imp 2180 89
= 179 790
imp 2182 89
all 2183
imp 2184 89
* 790 1
+ 2186 17
= 2187 508
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 2181 2194
imp 2195 89
imp 2177 2196
imp 2197 89
imp 1603 266
imp 262 2199
all 2200
imp 2201 89
imp 794 2202
imp 2203 89
imp 2204 89
imp 266 2205
imp 2206 89
imp 1603 2165
all 2208
imp 2209 89
imp 582 2210
imp 2211 89
imp 2212 89
imp 794 2213
imp 2214 89
imp 2207 2215
imp 2198 2216
all 2217
= 790 0
imp 2219 722
= 282 1425
imp 2221 89
all 2222
imp 2223 89
= 179 1425
imp 2225 89
all 2226
imp 2227 89
* 1425 1
+ 2229 17
= 2230 122
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2224 2237
imp 2238 89
imp 2220 2239
imp 2240 89
imp 1607 266
imp 262 2242
all 2243
imp 2244 89
imp 1603 2245
imp 2246 89
imp 2247 89
imp 266 2248
imp 2249 89
imp 1607 478
all 2251
imp 2252 89
imp 262 2253
imp 2254 89
imp 2255 89
imp 1603 2256
imp 2257 89
imp 2250 2258
imp 2241 2259
all 2260
all 2261
spec 756 122 895
spec 2262 17 2263
spec 2218 5 2264
spec 2175 1 2265
mp 743 2266 895
mp 599 2267 895
mp 751 2146 2268
intro 2269
mp 2145 895 2270
intro 2271
gen 2272
mp 2055 2134 2273
intro 2274
dne 2275
mp 2053 895 2276
intro 2277
gen 2278
mp 2048 2050 2279
intro 2280
dne 2281
mp 760 895 2282
intro 2283
subst 2023 0 5 1705 2027
mp 2013 2014 2285
intro 2286
mp 760 895 2287
intro 2288
mp 1415 2284 2289
intro 2290
dne 2291
intro 2292
gen 2293
gen 2294
intro 2295
gen 2296
mp 1997 2034 2297
mp 764 1988 2298
intro 2299
imp 582 2165
all 2301
imp 2302 89
imp 582 2303
imp 2304 89
imp 2305 89
imp 274 2306
imp 2307 89
imp 2308 2142
imp 794 469
all 2310
imp 2311 89
imp 266 2312
imp 2313 89
imp 2314 89
imp 582 2315
imp 2316 89
imp 262 2165
all 2318
imp 2319 89
imp 582 2320
imp 2321 89
imp 2322 89
imp 266 2323
imp 2324 89
imp 2317 2325
all 2326
spec 489 17 895
spec 2327 122 2328
spec 2309 1 2329
+ 137 511
= 520 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
+ 137 1590
+ 508 2186
= 2339 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2173 2308
imp 2347 2348
* 1425 5
+ 508 2350
+ 122 2229
= 2351 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 582 2199
all 2360
imp 2361 89
imp 794 2362
imp 2363 89
imp 2364 89
imp 274 2365
imp 2366 89
imp 2367 2207
imp 2359 2368
all 2369
* 1447 5
+ 137 2371
* 1447 1
+ 122 2373
= 2372 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 274 2242
all 2382
imp 2383 89
imp 1603 2384
imp 2385 89
imp 2386 89
imp 262 2387
imp 2388 89
imp 2389 2250
imp 2381 2390
all 2391
all 2392
spec 604 122 895
spec 2393 5 2394
spec 2370 17 2395
spec 2349 1 2396
imp 1643 415
+ 511 5
= 2399 137
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
imp 677 2404
imp 2405 89
imp 2152 2406
imp 2407 89
imp 2398 2408
imp 2409 89
+ 17 1590
= 2411 2340
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2410 2418
imp 438 1166
= 449 508
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 448 2425
imp 2426 89
imp 444 2427
imp 2428 89
imp 2420 2429
imp 2430 89
+ 790 241
= 496 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2431 2439
all 2440
spec 719 17 895
spec 2441 122 2442
spec 2419 5 2443
mp 743 2444 895
mp 2338 2397 2445
mp 599 2446 895
mp 591 2330 2447
intro 2448
intro 2449
gen 2450
gen 2451
gen 2452
gen 2453
mp 757 2300 2454
intro 2455
imp 414 201
+ 158 1
= 2458 137
imp 2459 89
imp 610 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 420 2465
imp 2466 89
imp 2457 2467
imp 2468 89
imp 2469 89
all 2470
= 400 508
imp 2472 89
imp 399 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 444 2478
imp 2479 89
imp 628 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
spec 636 17 895
spec 2485 5 2486
+ 508 544
= 543 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
spec 2493 1 895
+ 5 70
* 17 0
+ 122 2498
= 2497 2499
spec 711 0 895
= 496 1
+ 158 17
= 2503 1
* 122 0
+ 137 2505
= 1 2506
= 2506 1
+ 122 0
add0 122
law 2510
= 2506 138
mul0 17
law 2513
refl 2499
law 2515
subst 2512 2498 0 2514 2516
subst 2508 2509 122 2511 2517
subst 2507 2499 122 2518 2516
= 5 122
imp 414 2520
= 179 122
imp 2522 89
all 2523
imp 2524 89
+ 241 17
= 2526 137
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2525 2531
imp 2532 89
imp 420 2533
imp 2534 89
imp 2521 2535
imp 2536 89
imp 721 438
= 157 508
imp 2539 89
imp 677 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 727 2545
imp 2546 89
imp 2538 2547
imp 2548 89
imp 721 1166
+ 544 5
= 2551 508
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 610 2556
imp 2557 89
imp 727 2558
imp 2559 89
imp 2550 2560
imp 2561 89
imp 2562 2459
imp 2549 2563
imp 1643 438
= 7 790
imp 2566 89
all 2567
imp 2568 89
+ 1582 1
= 2570 790
imp 2571 89
imp 2569 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2152 2577
imp 2578 89
imp 2565 2579
imp 2580 89
= 1 508
imp 1643 2582
= 2399 790
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 677 2588
imp 2589 89
imp 2152 2590
imp 2591 89
imp 2583 2592
imp 2593 89
imp 2594 679
imp 2581 2595
all 2596
= 611 1425
imp 2598 89
imp 610 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 420 2604
imp 2605 89
imp 606 2606
imp 2607 89
= 1 790
imp 414 2609
= 421 1425
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 399 2615
imp 2616 89
imp 420 2617
imp 2618 89
imp 2610 2619
imp 2620 89
= 400 790
imp 2621 2622
imp 2608 2623
all 2624
all 2625
spec 707 122 895
spec 2626 17 2627
spec 2597 1 2628
spec 2564 5 2629
mp 2469 2630 895
mp 2537 2631 895
subst 2504 122 2499 2519 2632
+ 956 5
= 1 2503
= 2503 42
refl 449
law 2637
subst 2636 70 956 1353 2638
subst 2635 449 2634 2639 2638
+ 5 956
= 25 42
spec 15 5 895
spec 2642 956 2643
= 496 25
refl 2497
law 2646
subst 2645 70 956 1353 2647
subst 2502 2641 2634 2644 2648
subst 2502 2634 449 2640 2649
subst 2502 449 2499 2633 2650
mp 2500 2501 2651
intro 2652
mp 713 2496 2653
intro 2654
mp 2495 895 2655
intro 2656
gen 2657
mp 2471 2487 2658
intro 2659
dne 2660
intro 2661
gen 2662
gen 2663
gen 2664
mp 720 2456 2665
intro 2666
imp 721 414
+ 668 1
= 2669 508
imp 2670 89
imp 677 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 727 2676
imp 2677 89
imp 2668 2678
imp 2679 89
imp 2562 615
imp 2680 2681
imp 727 2682
imp 2594 682
imp 2581 2684
imp 2152 2685
all 2686
imp 2622 89
imp 399 2688
imp 2689 89
imp 2621 2690
imp 2608 2691
imp 420 2692
all 2693
all 2694
spec 701 122 895
spec 2695 17 2696
spec 2687 5 2697
spec 2683 1 2698
mp 420 2699 2123
mp 622 2700 895
mp 432 2701 895
mp 401 895 895
intro 2703
intro 2704
mp 403 2702 2705
intro 2706
dne 2707
mp 401 895 2708
intro 2709
+ 336 5
= 2711 1
mp 416 895 895
intro 2713
intro 2714
mp 431 895 2715
intro 2716
dne 2717
mp 414 2718 895
spec 3 1 895
= 2711 13
= 336 1
* 0 5
spec 49 5 895
= 336 956
refl 69
law 2726
subst 2725 17 0 895 2727
subst 2722 2723 0 2724 2728
refl 400
law 2730
subst 2721 69 0 2729 2731
subst 2712 2 1 2720 2732
subst 2712 1 122 2719 2733
mp 401 895 2734
intro 2735
mp 776 2710 2736
intro 2737
dne 2738
intro 2739
intro 2740
gen 2741
gen 2742
gen 2743
gen 2744
mp 708 2667 2745
intro 2746
mp 619 895 895
intro 2748
intro 2749
mp 621 895 2750
intro 2751
dne 2752
mp 420 2753 895
= 2711 137
imp 2755 89
imp 731 2756
imp 2757 89
= 732 508
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 731 2763
imp 2764 89
imp 667 2760
imp 2766 89
+ 1754 1
= 2768 790
imp 2769 89
imp 2569 2770
imp 2771 89
= 122 1
imp 722 89
imp 2773 2774
= 179 508
imp 2776 89
all 2777
imp 2778 89
+ 668 5
= 2780 508
imp 2781 89
imp 2779 2782
imp 2783 89
= 663 790
imp 2785 89
all 2786
imp 2787 89
+ 1754 17
= 2789 790
imp 2790 89
imp 2788 2791
imp 2792 89
+ 509 1
= 2794 790
imp 2795 89
imp 2569 2796
imp 2797 89
= 137 5
imp 2799 685
imp 2800 89
imp 2798 2801
imp 2793 2802
= 642 1425
imp 2804 89
all 2805
imp 2806 89
* 790 508
+ 2808 122
= 2809 1425
imp 2810 89
imp 2807 2811
imp 2812 89
= 7 1425
imp 2814 89
all 2815
imp 2816 89
+ 1590 1
= 2818 1425
imp 2819 89
imp 2817 2820
imp 2821 89
= 508 5
imp 2773 89
imp 2823 2824
imp 2825 89
imp 2822 2826
imp 2813 2827
all 2828
= 663 1447
imp 2830 89
all 2831
imp 2832 89
* 1425 790
+ 2834 17
= 2835 1447
imp 2836 89
imp 2833 2837
imp 2838 89
= 7 1447
imp 2840 89
all 2841
imp 2842 89
+ 2350 1
= 2844 1447
imp 2845 89
imp 2843 2846
imp 2847 89
= 790 5
imp 2849 685
imp 2850 89
imp 2848 2851
imp 2839 2852
all 2853
all 2854
v n9
= 663 2856
imp 2857 89
all 2858
imp 2859 89
* 1447 122
+ 2861 17
= 2862 2856
imp 2863 89
imp 2860 2864
imp 2865 89
= 7 2856
imp 2867 89
all 2868
imp 2869 89
+ 2371 1
= 2871 2856
imp 2872 89
imp 2870 2873
imp 2874 89
imp 2875 687
imp 2866 2876
all 2877
all 2878
all 2879
v n10
= 669 2881
imp 2882 89
imp 667 2883
imp 2884 89
= 678 2881
imp 2886 89
imp 677 2887
imp 2888 89
imp 2889 687
imp 2885 2890
all 2891
all 2892
all 2893
all 2894
spec 694 508 895
spec 2895 137 2896
spec 2880 122 2897
spec 2855 5 2898
spec 2829 1 2899
spec 2803 17 2900
mp 2784 2901 895
mp 2767 2902 895
mp 722 895 895
intro 2904
intro 2905
mp 2775 2903 2906
intro 2907
dne 2908
subst 2772 5 17 2909 895
intro 2910
mp 667 895 895
mp 2759 2912 895
intro 2913
mp 2767 2911 2914
mp 673 895 2915
intro 2916
gen 2917
mp 2761 895 2918
intro 2919
dne 2920
intro 2921
mp 2762 895 895
intro 2923
intro 2924
mp 2764 895 2925
intro 2926
dne 2927
mp 2762 2922 2928
intro 2929
mp 731 895 895
intro 2931
intro 2932
mp 2764 895 2933
intro 2934
dne 2935
mp 731 2930 2936
intro 2937
imp 721 2176
imp 727 2765
imp 2940 89
imp 2939 2941
mp 2940 895 895
intro 2943
intro 2944
mp 2942 895 2945
intro 2946
dne 2947
mp 727 2948 895
mp 2765 2938 2949
intro 2950
mp 612 895 895
intro 2952
intro 2953
mp 614 895 2954
intro 2955
dne 2956
mp 612 2951 2957
intro 2958
mp 610 895 895
intro 2960
intro 2961
mp 614 895 2962
intro 2963
dne 2964
mp 610 2959 2965
intro 2966
mp 615 2967 895
mp 2758 895 2968
intro 2969
gen 2970
mp 617 2754 2971
intro 2972
dne 2973
intro 2974
intro 2975
intro 2976
gen 2977
gen 2978
gen 2979
gen 2980
mp 702 2747 2981
intro 2982
= 508 203
imp 2984 89
all 2985
spec 370 137 895
= 282 377
imp 2988 89
all 2989
imp 2990 89
= 282 641
imp 2992 89
all 2993
imp 2994 89
= 642 5
imp 2996 89
all 2997
imp 2998 89
imp 2999 286
imp 2995 3000
imp 118 286
imp 444 3002
all 3003
spec 135 51 895
spec 3004 178 3005
spec 3001 137 3006
imp 112 375
spec 185 0 895
spec 3008 17 3009
mp 2109 3010 2116
mp 2991 3007 3011
intro 2912
intro 3013
mp 672 895 3014
intro 3015
dne 3016
mp 667 3012 3017
mp 2152 2987 3018
= 137 17
imp 683 89
imp 3020 3021
imp 3022 89
= 642 6
imp 3024 89
all 3025
imp 3026 89
* 203 137
+ 3028 122
= 3029 790
imp 3030 89
imp 3027 3031
imp 3032 89
* 203 17
+ 3034 5
= 3035 790
imp 3036 89
imp 183 3037
imp 3038 89
= 123 508
imp 3040 89
all 3041
imp 3042 89
= 862 122
imp 3044 89
all 3045
imp 3046 89
= 508 1
imp 976 3048
imp 971 3049
spec 224 137 895
spec 3050 17 3051
= 663 178
imp 3053 89
all 3054
imp 3055 89
* 6 122
+ 3057 17
= 3058 1425
+ 58 137
= 3060 1425
imp 3061 2058
imp 3059 3062
imp 3056 3063
= 642 377
imp 3065 89
all 3066
imp 3067 89
* 178 5
+ 3069 122
= 3070 1447
* 178 1
+ 3072 508
= 3073 1447
imp 3074 214
imp 3071 3075
imp 3068 3076
all 3077
+ 643 1
= 3079 641
imp 3080 89
all 3081
imp 3082 89
* 377 5
+ 3084 137
= 3085 2856
+ 382 17
= 3087 2856
imp 3088 214
imp 3086 3089
imp 3083 3090
all 3091
all 3092
= 649 2881
= 652 2881
imp 3095 214
imp 3094 3096
imp 647 3097
all 3098
all 3099
all 3100
v n11
= 649 3102
= 652 3102
imp 3104 214
imp 3103 3105
imp 647 3106
all 3107
all 3108
all 3109
all 3110
spec 661 790 895
spec 3111 1 3112
spec 3101 5 3113
spec 3093 122 3114
spec 3078 17 3115
spec 3064 137 3116
mp 183 3117 895
mp 3036 3118 895
mp 3030 3119 895
mp 3047 3052 3120
= 3079 178
imp 3122 89
all 3123
imp 3124 89
* 6 508
+ 3126 137
= 3127 1425
+ 58 17
= 3129 1425
imp 3130 976
imp 3128 3131
imp 3125 3132
s 790
+ 3134 1
= 3135 377
imp 3136 89
all 3137
imp 3138 89
+ 3069 508
= 3140 1447
+ 3072 122
= 3142 1447
imp 3143 214
imp 3141 3144
imp 3139 3145
all 3146
s 1425
+ 3148 1
= 3149 641
imp 3150 89
all 3151
imp 3152 89
+ 3084 790
= 3154 2856
imp 3155 3089
imp 3153 3156
all 3157
all 3158
spec 3101 122 3113
spec 3159 5 3160
spec 3147 137 3161
spec 3133 17 3162
mp 3027 3163 895
mp 3030 3164 895
mp 3036 3165 895
mp 3043 3121 3166
mp 3020 895 3167
+ 3028 5
= 3029 3169
= 1132 42
imp 3171 3020
= 1151 13
imp 3173 2823
all 3174
spec 46 122 895
spec 3175 5 3176
spec 3172 3028 3177
= 3127 1
= 1425 1
= 3058 3129
refl 137
law 3182
subst 2582 137 17 3167 3183
refl 3035
law 3185
subst 3181 17 137 3184 3186
= 1 3058
subst 3188 3035 790 895 3186
subst 3180 3035 3169 3187 3189
subst 3179 790 3169 3190 895
mp 3170 3178 3191
mp 683 3168 3192
intro 3193
intro 3194
mp 3036 895 895
intro 3196
intro 3197
mp 3038 895 3198
intro 3199
dne 3200
mp 3036 3195 3201
intro 3202
mp 183 895 895
intro 3204
intro 3205
mp 3038 895 3206
intro 3207
dne 3208
mp 183 3203 3209
intro 3210
+ 958 17
= 3212 1425
imp 3213 89
imp 2091 3214
imp 3215 89
subst 3216 508 203 895 895
mp 3039 3211 3217
intro 3218
mp 3030 895 895
intro 3220
intro 3221
mp 3032 895 3222
intro 3223
dne 3224
mp 3030 3219 3225
intro 3226
mp 3027 895 895
intro 3228
intro 3229
mp 3032 895 3230
intro 3231
dne 3232
mp 3027 3227 3233
intro 3234
= 3079 5
imp 3236 89
all 3237
imp 3238 89
+ 1081 137
= 3240 1425
imp 3241 89
imp 3239 3242
imp 3243 89
subst 3244 508 203 895 895
mp 3033 3235 3245
mp 3023 895 3246
intro 3247
gen 3248
mp 2986 3019 3249
intro 3250
dne 3251
intro 3252
intro 3253
gen 3254
gen 3255
gen 3256
gen 3257
gen 3258
gen 3259
mp 695 2983 3260
intro 3261
* 643 17
+ 3263 137
s 3264
+ 3265 1
= 3266 3264
imp 3267 89
all 3268
imp 3269 89
spec 191 649 895
* 643 5
+ 3272 122
+ 3273 1
= 3274 3264
imp 3275 89
all 3276
imp 3277 89
= 3266 3273
imp 3279 89
all 3280
imp 3281 89
* 3134 122
+ 3283 508
s 3284
+ 3285 1
* 3134 17
+ 3287 137
= 3286 3288
imp 3289 89
all 3290
imp 3291 89
+ 3288 1
= 3293 5
imp 3294 89
all 3295
imp 3296 89
= 3286 5
imp 3298 89
all 3299
imp 3300 89
imp 3297 3301
imp 3292 3302
* 3148 137
+ 3304 790
s 3305
+ 3306 1
= 3307 17
imp 3308 89
all 3309
imp 3310 89
= 3307 5
imp 3312 89
all 3313
imp 3314 89
imp 118 3315
imp 3311 3316
all 3317
s 649
spec 135 3319 895
spec 3318 652 3320
spec 3303 649 3321
+ 3263 643
+ 3323 1
= 3324 3273
imp 3325 89
all 3326
imp 3327 89
= 3266 3323
imp 3329 89
all 3330
imp 3331 89
+ 3283 3134
= 3286 3333
imp 3334 89
all 3335
imp 3336 89
+ 3333 1
= 3338 5
imp 3339 89
all 3340
imp 3341 89
imp 3342 3301
imp 3337 3343
+ 648 641
spec 3318 3345 3320
spec 3344 652 3346
+ 3263 641
+ 3348 1
= 3349 3323
imp 3350 89
all 3351
imp 3352 89
= 3266 3348
imp 3354 89
all 3355
imp 3356 89
+ 3283 643
= 3286 3358
imp 3359 89
all 3360
imp 3361 89
+ 3358 1
= 3363 5
imp 3364 89
all 3365
imp 3366 89
imp 3367 3301
imp 3362 3368
+ 648 377
spec 3318 3370 3320
spec 3369 3345 3371
= 3319 3370
= 3265 1
imp 3374 3301
spec 120 3319 895
spec 3375 3370 3376
= 1 3348
addS 648 122
law 3379
refl 3370
law 3381
subst 3378 3370 3319 3380 3382
mp 3373 3377 3383
mp 3357 3372 3384
+ 3263 1
= 3386 3263
imp 3387 89
all 3388
imp 3389 89
+ 3283 1
= 3391 3283
imp 3392 89
all 3393
imp 3394 89
+ 3283 5
= 3363 3396
imp 3397 89
all 3398
imp 3399 89
imp 3239 3400
imp 3395 3401
+ 3304 1
= 3403 3304
imp 3404 89
all 3405
imp 3406 89
+ 3304 17
+ 3408 1
+ 3304 5
= 3409 3410
imp 3411 89
all 3412
imp 3413 89
imp 118 3414
imp 3407 3415
all 3416
s 1447
* 3418 508
+ 3419 1
= 3420 122
imp 3421 89
all 3422
imp 3423 89
+ 3419 17
+ 3425 1
= 3426 145
imp 3427 89
all 3428
imp 3429 89
imp 118 3430
imp 3424 3431
all 3432
all 3433
spec 154 648 895
spec 3434 648 3435
spec 3417 377 3436
spec 3402 641 3437
spec 107 648 895
mp 3390 3438 3439
mp 647 3440 895
mp 3353 3385 3441
mp 3332 3347 3442
+ 3272 1
= 3444 3273
imp 3445 89
all 3446
imp 3447 89
= 3324 3272
imp 3449 89
all 3450
imp 3451 89
= 3338 3287
imp 3453 89
all 3454
imp 3455 89
+ 3287 1
= 3457 5
imp 3458 89
all 3459
imp 3460 89
imp 3461 3342
imp 3456 3462
+ 3304 3148
+ 3464 1
= 3465 17
imp 3466 89
all 3467
imp 3468 89
= 3465 5
imp 3470 89
all 3471
imp 3472 89
imp 118 3473
imp 3469 3474
all 3475
spec 135 3345 895
spec 3476 651 3477
spec 3463 652 3478
* 643 178
+ 3480 1
= 3481 3272
imp 3482 89
all 3483
imp 3484 89
= 3324 3480
imp 3486 89
all 3487
imp 3488 89
* 3134 377
= 3338 3490
imp 3491 89
all 3492
imp 3493 89
+ 3490 1
= 3495 5
imp 3496 89
all 3497
imp 3498 89
imp 3499 3342
imp 3494 3500
* 641 6
spec 3476 3502 3477
spec 3501 651 3503
= 3345 3502
= 3323 1
imp 3506 3342
spec 120 3345 895
spec 3507 3502 3508
= 1 3480
mulS 641 5
law 3511
refl 3502
law 3513
subst 3510 3502 3345 3512 3514
mp 3505 3509 3515
mp 3489 3504 3516
= 3079 643
imp 3518 89
all 3519
imp 3520 89
= 3135 3134
imp 3522 89
all 3523
imp 3524 89
* 3134 5
= 3495 3526
imp 3527 89
all 3528
imp 3529 89
imp 2091 3530
imp 3525 3531
= 3149 3148
imp 3533 89
all 3534
imp 3535 89
* 3148 17
+ 3537 1
* 3148 5
= 3538 3539
imp 3540 89
all 3541
imp 3542 89
imp 118 3543
imp 3536 3544
all 3545
+ 3418 1
= 3547 122
imp 3548 89
all 3549
imp 3550 89
* 3418 17
+ 3552 1
= 3553 158
imp 3554 89
all 3555
imp 3556 89
imp 118 3557
imp 3551 3558
all 3559
all 3560
spec 167 641 895
spec 3561 641 3562
spec 3546 6 3563
spec 3532 1 3564
spec 107 641 895
mp 3521 3565 3566
mp 196 3567 895
mp 3485 3517 3568
mp 3452 3479 3569
= 652 652
spec 3446 17 895
refl 652
law 3573
mp 3571 3572 3574
intro 3575
mp 3448 3570 3576
mp 3328 3443 3577
mp 3282 3322 3578
= 652 649
= 3273 1
imp 3581 3297
spec 120 652 895
spec 3582 649 3583
= 1 3264
refl 649
law 3586
subst 3585 649 508 895 3587
subst 3581 508 649 3588 895
mp 3580 3584 3589
mp 3278 3579 3590
mp 3270 3271 3591
intro 3592
imp 214 89
spec 639 1 895
spec 638 5 3595
mp 3594 3596 895
mp 196 3593 3597
intro 3598
dne 3599
intro 3600
intro 3601
intro 3602
gen 3603
gen 3604
gen 3605
gen 3606
gen 3607
gen 3608
mp 662 3262 3609
intro 3610
imp 960 89
spec 220 1 895
spec 219 5 3613
imp 131 89
= 8 122
imp 3616 89
all 3617
imp 3618 89
imp 3615 3619
spec 216 5 895
spec 3620 1 3621
mp 210 3622 895
mp 214 3614 3623
imp 684 131
spec 120 5 895
spec 3625 1 3626
subst 960 1 5 895 983
mp 114 3627 3628
mp 118 895 3629
intro 3630
mp 3612 3624 3631
intro 3632
gen 3633
gen 3634
mp 640 3611 3635
intro 3636
= 400 137
imp 3638 89
imp 399 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 286 3647
spec 412 5 895
spec 3648 1 3649
spec 2113 1 2114
spec 112 1 895
mp 112 3651 3652
subst 201 0 1 895 2119
mp 201 895 3654
intro 3655
mp 2111 3653 3656
mp 286 3650 3657
imp 2471 89
imp 721 201
imp 682 89
all 3661
imp 3662 89
imp 727 3663
imp 3664 89
imp 3660 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
spec 3668 5 895
imp 615 2680
imp 682 2581
all 3673
imp 2690 2608
all 3675
all 3676
spec 626 122 895
spec 3677 17 3678
spec 3674 5 3679
spec 3672 1 3680
mp 404 3681 895
mp 622 3671 3682
intro 3683
mp 3670 895 3684
intro 3685
gen 3686
mp 406 895 3687
intro 3688
dne 3689
mp 3659 895 3690
intro 3691
gen 3692
mp 409 3658 3693
intro 3694
dne 3695
mp 635 895 3696
intro 3697
= 0 0
imp 201 3699
* 5 0
+ 3701 1
= 3702 17
imp 3703 89
imp 448 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 286 3709
imp 3710 89
imp 3700 3711
imp 3712 89
spec 633 0 895
intro 2119
mp 3700 895 3715
imp 286 2111
spec 199 0 895
spec 3717 1 3718
mp 286 3719 895
subst 960 1 0 895 983
mp 2110 3720 3721
intro 3722
dne 3723
intro 3724
mp 3710 3716 3725
intro 3726
mp 3713 3714 3727
intro 3728
mp 635 895 3729
intro 3730
mp 202 3698 3731
intro 3732
dne 3733
gen 3734
gen 3735
mp 637 3637 3736
intro 3737
spec 3717 17 3718
= 282 178
imp 3740 89
all 3741
imp 3742 89
imp 196 286
imp 3743 3744
spec 3004 203 3005
spec 3745 17 3746
spec 3008 1 3009
mp 112 3748 3652
mp 375 3747 3749
mp 403 895 2127
intro 3751
dne 3752
mp 399 3750 3753
mp 420 3739 3754
refl 17
law 3756
subst 415 17 0 895 3757
mp 2104 3755 3758
intro 3759
dne 3760
intro 3761
mp 606 895 3762
spec 616 1 895
mp 404 3764 895
intro 3765
intro 3766
mp 619 3763 3767
intro 3768
intro 3769
gen 3770
gen 3771
gen 3772
gen 3773
mp 627 3738 3774
intro 3775
+ 122 69
+ 0 70
= 3777 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
spec 506 1 895
spec 505 5 3786
+ 137 69
= 3788 3778
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
+ 137 70
= 3777 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
+ 137 158
+ 508 241
= 3804 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
+ 508 158
+ 17 241
= 3813 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
= 3804 3814
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3821 3828
imp 3812 3829
+ 508 542
= 3831 554
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
= 3831 545
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 552 3845
imp 3838 3846
all 3847
spec 540 1 895
spec 539 5 3849
spec 3848 17 3850
spec 3830 0 3851
+ 122 70
= 3788 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 496 3805
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3821 3867
spec 564 1 895
spec 563 17 3869
spec 3868 5 3870
= 70 508
imp 3872 89
all 3873
imp 3874 89
+ 508 1590
+ 17 2186
= 3876 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 3821
imp 3875 3885
= 241 790
imp 3887 89
all 3888
imp 3889 89
+ 122 2350
+ 17 2229
= 3891 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 552
imp 3890 3900
all 3901
spec 574 1 895
spec 573 122 3903
spec 3902 17 3904
spec 3886 5 3905
mp 588 895 895
intro 3907
intro 3908
mp 590 895 3909
intro 3910
dne 3911
mp 274 895 895
intro 3913
intro 3914
mp 587 3912 3915
intro 3916
dne 3917
mp 274 3906 3918
mp 519 3919 895
mp 3860 3871 3920
mp 3803 3852 3921
spec 577 1 895
spec 576 17 3923
mp 262 895 895
intro 3925
intro 3926
mp 590 895 3927
intro 3928
dne 3929
mp 262 3924 3930
mp 3795 3922 3931
mp 3785 3787 3932
mp 266 895 3933
mp 274 895 3918
imp 794 262
imp 582 3936
all 3937
imp 3938 89
imp 3875 3939
imp 3940 89
imp 3941 89
imp 1367 3942
mp 3941 895 895
intro 3944
intro 3945
mp 3943 895 3946
intro 3947
dne 3948
mp 3938 895 895
intro 3950
intro 3951
mp 3940 3949 3952
intro 3953
dne 3954
spec 3937 1 3955
+ 508 69
= 3957 3778
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
spec 505 122 3786
= 3957 3796
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
+ 790 158
= 3973 3805
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
= 3973 3814
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3821 3987
imp 3980 3988
+ 1425 542
= 3990 554
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
= 3990 545
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 552 4004
imp 3997 4005
all 4006
spec 539 122 3849
spec 4007 17 4008
spec 3989 0 4009
+ 508 70
= 3788 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
spec 3868 122 3870
= 70 790
imp 4020 89
all 4021
imp 4022 89
= 2351 3892
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 3821
imp 4023 4031
= 241 1425
imp 4033 89
all 4034
imp 4035 89
+ 122 2371
+ 17 2373
= 4037 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 552
imp 4036 4046
all 4047
spec 573 137 3903
spec 4048 17 4049
spec 4032 122 4050
mp 582 4051 895
+ 137 2186
= 3876 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
+ 790 2350
= 4061 3892
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
+ 17 2350
+ 790 2229
= 4069 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4068 4077
+ 17 2371
= 4079 2374
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4045 4086
all 4087
spec 564 137 895
spec 4088 122 4089
spec 4078 17 4090
mp 4060 4091 895
mp 2347 4052 4092
mp 4018 4019 4093
mp 3972 4010 4094
mp 262 3924 895
mp 3795 4095 4096
mp 3964 3965 4097
mp 274 3956 4098
mp 582 4099 895
intro 4100
intro 4101
gen 4102
mp 593 3935 4103
intro 4104
mp 596 3934 4105
intro 4106
intro 4107
intro 4108
gen 4109
gen 4110
gen 4111
gen 4112
mp 605 3776 4113
intro 4114
+ 0 544
= 543 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
+ 17 2505
= 4124 497
imp 4125 89
all 4126
imp 4127 89
spec 4121 0 895
+ 5 2498
= 4130 3778
spec 4126 1 895
= 4124 1
= 158 1
+ 0 158
= 1 4135
= 4135 1
+ 0 956
spec 3 956 895
= 4135 2
refl 3778
law 4141
subst 4140 70 956 1353 4142
subst 4137 4138 956 4139 4143
subst 4136 3778 956 4144 4142
subst 4134 956 3778 4145 1353
subst 1350 70 5 895 1355
subst 684 70 3778 4146 4147
+ 5 0
add0 5
law 4150
= 4124 25
refl 4130
law 4153
subst 4152 2498 0 2514 4154
subst 4133 4149 5 4151 4155
subst 4133 5 3778 4148 4156
mp 4131 4132 4157
intro 4158
mp 4128 4129 4159
intro 4160
mp 4123 895 4161
intro 4162
gen 4163
mp 248 895 4164
intro 4165
dne 4166
intro 4167
gen 4168
gen 4169
mp 578 4115 4170
intro 4171
+ 122 2186
= 2339 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
+ 137 2229
= 2351 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
+ 790 2371
+ 508 2373
= 4189 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
* 1425 336
+ 508 4198
= 4199 4181
imp 4200 89
all 4201
imp 4202 89
spec 4195 69 895
* 790 69
+ 137 4205
* 790 70
+ 122 4207
= 4206 4208
spec 4201 70 895
= 4199 1
* 1240 5
+ 137 4212
* 1425 122
* 4214 17
+ 508 4215
= 4216 1
+ 508 1240
= 4218 1
= 2339 1
+ 122 1589
* 4214 5
+ 137 4222
= 4223 1
* 17 790
* 1 4225
+ 4226 122
* 1425 158
+ 137 4228
= 1 4229
= 4229 1
+ 122 4226
= 138 1132
spec 15 122 895
spec 4233 4226 4234
= 4229 138
= 4228 1
* 790 956
* 1425 926
= 4239 1
* 1 1240
* 5 4214
= 4242 59
* 1 1425
= 2229 4244
spec 66 790 895
spec 4245 17 4246
refl 4241
law 4248
subst 4243 1240 4225 4247 4249
* 1 790
* 4251 17
* 5 1425
* 4253 1
* 5 2229
= 4254 4255
spec 85 790 1876
spec 4256 17 4257
* 2186 17
* 2350 122
= 4260 958
spec 4245 1 4246
refl 4259
law 4263
subst 4261 2186 4251 4262 4264
= 1 4260
* 2350 1
* 1425 59
= 4267 4268
* 2371 1
* 1447 59
= 4270 4271
all 4272
spec 86 790 895
spec 4273 1 4274
spec 4269 17 4275
subst 4266 4259 4238 4276 4264
subst 4240 4259 4252 4265 4277
subst 4240 4252 4241 4258 4278
subst 4240 4241 4226 4250 4279
= 4228 2229
refl 4207
law 4282
subst 4281 70 956 1353 4283
subst 4237 4238 4226 4280 4284
refl 4208
law 4286
subst 4236 4207 4226 4285 4287
subst 4231 4232 4227 4235 4288
subst 4230 4208 4227 4289 4287
= 4223 138
= 4222 1
* 4225 1
* 122 1425
* 4294 5
= 4295 1
* 17 4251
* 122 4253
= 4298 1
* 956 790
spec 1905 790 1906
* 70 790
* 158 1425
= 4303 4244
refl 4302
law 4305
subst 4304 70 956 1353 4306
= 1 4303
spec 1772 790 1916
subst 4308 4302 4297 4309 4306
subst 4299 4302 4300 4307 4310
subst 4299 4300 4226 4301 4311
* 17 2186
* 122 2350
= 4314 241
refl 4313
law 4316
subst 4315 2186 4251 4262 4317
* 4294 1
* 122 2229
= 4319 4320
spec 1914 790 1915
spec 4321 1 4322
subst 4296 4313 4297 4318 4323
subst 4296 4297 4226 4312 4324
= 4222 64
refl 1589
law 4327
subst 4326 1240 4225 4247 4328
subst 4292 4293 4226 4325 4329
refl 4221
law 4331
subst 4291 1589 4226 4330 4332
subst 4224 4232 4227 4235 4333
subst 4224 4227 4208 4290 4334
+ 137 64
= 2339 4336
= 1 4214
refl 1240
law 4339
subst 4338 1240 508 895 4340
refl 512
law 4342
subst 4337 508 1240 4341 4343
subst 4220 4221 4208 4335 4344
subst 4219 512 4208 4345 895
+ 508 956
= 4216 4347
refl 4213
law 4349
subst 4348 1240 508 895 4350
subst 4217 510 4208 4346 4351
* 5 4225
+ 4353 137
= 1 4216
+ 137 4353
spec 1152 4353 1153
= 4216 862
= 4215 1
* 4225 5
* 4294 17
= 4361 1
* 5 790
* 17 4363
* 17 1425
* 122 4365
= 4366 1
* 1701 790
= 1898 1921
spec 1773 17 1774
spec 4369 790 4370
* 69 790
* 336 1425
= 4373 4244
spec 1351 5 1352
refl 4372
law 4376
subst 4374 69 1701 4375 4377
= 1 4373
= 767 1853
spec 1914 5 1915
spec 4380 790 4381
subst 4379 4372 4364 4382 4377
subst 4367 4372 4368 4378 4383
subst 4367 4368 4353 4371 4384
* 17 1590
* 1425 17
* 122 4387
= 4388 241
spec 4245 5 4246
refl 4386
law 4391
subst 4389 1590 4363 4390 4392
spec 4321 5 4322
subst 4362 4386 4364 4393 4394
subst 4362 4364 4353 4385 4395
= 4215 956
refl 4212
law 4398
subst 4397 1240 4225 4247 4399
subst 4359 4360 4353 4396 4400
subst 4358 4212 4353 4401 4350
subst 4217 4356 4354 4357 4402
subst 4355 4213 4354 4403 4350
= 4199 862
= 4198 1
* 790 1701
* 1425 814
= 4408 1
* 5 1240
* 17 4214
= 4411 70
refl 4410
law 4413
subst 4412 1240 4225 4247 4414
* 4363 17
* 4365 1
* 17 2229
= 4417 4418
spec 1773 790 1774
spec 4419 17 4420
* 1590 17
* 4387 122
= 4423 958
refl 4422
law 4425
subst 4424 1590 4363 4390 4426
= 1 4423
* 4387 1
* 1425 70
= 4429 4430
spec 4273 5 4274
spec 4431 17 4432
subst 4428 4422 4407 4433 4426
subst 4409 4422 4416 4427 4434
subst 4409 4416 4410 4421 4435
subst 4409 4410 4353 4415 4436
= 4198 2229
refl 4205
law 4439
subst 4438 69 1701 4375 4440
subst 4406 4407 4353 4437 4441
refl 4206
law 4443
subst 4405 4205 4353 4442 4444
subst 4211 4356 4354 4357 4445
subst 4211 4354 4213 4404 4446
subst 4211 4213 4208 4352 4447
mp 4209 4210 4448
intro 4449
mp 4203 4204 4450
intro 4451
mp 4197 895 4452
intro 4453
gen 4454
mp 515 895 4455
intro 4456
dne 4457
mp 4188 895 4458
intro 4459
gen 4460
mp 518 895 4461
intro 4462
dne 4463
mp 4180 895 4464
intro 4465
gen 4466
mp 568 895 4467
intro 4468
dne 4469
intro 4470
intro 4471
gen 4472
gen 4473
gen 4474
gen 4475
mp 575 4172 4476
intro 4477
spec 2345 1 895
= 545 543
spec 2333 5 895
+ 137 1582
= 1 4482
refl 543
law 4484
subst 4483 543 545 895 4485
mp 4480 4481 4486
intro 4487
mp 2335 4479 4488
intro 4489
mp 2347 895 4490
intro 4491
gen 4492
mp 548 895 4493
intro 4494
dne 4495
mp 2338 895 4496
intro 4497
gen 4498
mp 551 895 4499
intro 4500
dne 4501
intro 4502
gen 4503
gen 4504
gen 4505
mp 565 4478 4506
intro 4507
= 3876 4173
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
= 4061 4181
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
+ 1425 2371
= 4523 4190
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
* 2856 5
+ 1447 4531
* 2856 1
+ 790 4533
= 4532 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
* 1447 143
+ 1425 4542
= 4543 4190
imp 4544 89
all 4545
imp 4546 89
spec 4539 145 895
* 1425 145
+ 790 4549
* 1425 25
+ 137 4551
= 4550 4552
spec 4545 25 895
= 4543 1
+ 790 4214
+ 4556 2350
* 1447 137
+ 1425 4558
* 1447 17
+ 4559 4560
= 4561 1
+ 508 4387
+ 4563 2350
+ 790 2861
+ 4565 4560
= 4566 1
+ 2351 4387
+ 790 4560
+ 4569 2861
= 4570 1
+ 4181 4387
+ 508 2371
+ 4573 2861
= 4574 1
+ 4365 137
+ 4244 4576
* 1447 145
+ 508 4578
= 1 4579
= 4579 1
+ 4244 4365
+ 137 4582
* 5 1447
* 122 1447
+ 4584 4585
+ 508 4586
= 4587 1
+ 137 4365
+ 4244 4589
+ 508 4585
+ 4584 4591
+ 4584 1
= 4592 4593
spec 1152 4365 1153
refl 4590
law 4596
subst 4594 4589 4576 4595 4597
+ 508 4593
+ 4584 862
= 4599 4600
+ 790 8
+ 5 967
= 4602 4603
all 4604
spec 34 137 895
spec 4605 4244 4606
spec 4601 4365 4607
subst 4588 4590 4577 4598 4608
= 4579 862
= 4578 1
* 1425 42
+ 5 122
* 1447 4613
= 4614 1
+ 2229 4387
+ 2371 2861
= 4617 1
+ 4244 4387
+ 4584 2861
= 4620 4593
* 1 1447
= 2373 4622
spec 66 1425 895
spec 4623 17 4624
refl 4619
law 4626
subst 4621 4387 4365 4625 4627
+ 1 2861
= 4617 4629
spec 4623 1 4624
refl 4616
law 4632
subst 4630 2229 4244 4631 4633
subst 4618 4619 4582 4628 4634
* 1447 8
+ 2371 2373
= 4636 4637
* 2856 8
+ 4531 4533
= 4639 4640
all 4641
spec 74 1425 895
spec 4642 1 4643
spec 4638 17 4644
subst 4615 4616 4582 4635 4645
= 4578 2373
+ 1 122
= 123 4648
spec 15 17 895
spec 4649 1 4650
refl 4551
law 4652
subst 4647 25 42 4651 4653
subst 4611 4612 4582 4646 4654
refl 4552
law 4656
subst 4610 4551 4582 4655 4657
subst 4581 4583 4577 4609 4658
subst 4580 4552 4577 4659 4657
+ 4244 137
+ 4661 4365
+ 4584 508
+ 4663 4585
= 4664 1
+ 4663 1
= 4666 4600
* 17 2856
+ 4668 5
+ 4669 1
+ 4668 8
= 4670 4671
all 4672
spec 23 4244 895
spec 4673 137 4674
spec 4667 4365 4675
subst 4665 4590 4577 4598 4676
+ 4661 4387
+ 4663 2861
= 4679 4666
refl 4678
law 4681
subst 4680 4387 4365 4625 4682
= 4574 4629
= 4573 1
+ 137 4244
spec 1152 4244 1153
= 4573 862
refl 4181
law 4689
subst 4688 2229 4244 4631 4690
subst 4685 4686 4661 4687 4691
refl 4572
law 4693
subst 4684 4181 4661 4692 4694
subst 4575 4678 4662 4683 4695
subst 4575 4662 4577 4677 4696
subst 4575 4577 4552 4660 4697
= 4570 4629
refl 4568
law 4700
subst 4699 2351 4181 895 4701
subst 4571 4572 4552 4698 4702
+ 4365 508
+ 4253 4704
= 1 4570
+ 4253 508
+ 4707 4365
* 17 1447
+ 4709 790
+ 4710 4585
= 4711 1
+ 508 4365
+ 4253 4713
+ 790 4585
+ 4709 4715
+ 4709 1
= 4716 4717
+ 1 790
= 967 4719
spec 15 508 895
spec 4720 4365 4721
refl 4714
law 4723
subst 4718 4713 4704 4722 4724
+ 4710 1
+ 4709 967
= 4726 4727
* 122 2856
+ 4729 5
+ 4730 1
+ 4729 8
= 4731 4732
all 4733
spec 23 4253 895
spec 4734 508 4735
spec 4728 4365 4736
subst 4712 4714 4705 4725 4737
+ 4707 4387
+ 4710 2861
= 4740 4726
refl 4739
law 4742
subst 4741 4387 4365 4625 4743
= 4569 1
+ 508 4253
spec 4720 4253 4721
= 4569 967
spec 4623 5 4624
refl 2351
law 4750
subst 4748 2350 4253 4749 4751
subst 4745 4746 4707 4747 4752
subst 4699 2351 4707 4753 4701
subst 4571 4739 4708 4744 4754
subst 4571 4708 4705 4738 4755
subst 4706 4568 4705 4756 4701
+ 4704 4253
+ 4585 790
+ 4759 4709
= 4760 1
+ 4365 4707
+ 4585 4717
+ 4585 1
+ 4709 4764
= 4763 4765
* 137 2856
+ 4767 8
+ 4767 1
+ 5 4769
= 4768 4770
all 4771
spec 34 4365 895
spec 4772 4253 4773
spec 4766 508 4774
+ 4365 4746
+ 790 4709
+ 4585 4777
= 4778 4764
refl 4776
law 4780
subst 4779 4746 4707 4747 4781
+ 4759 1
+ 4585 967
= 4783 4784
+ 4767 5
+ 4786 1
= 4787 4768
all 4788
spec 23 4365 895
spec 4789 508 4790
spec 4785 4253 4791
subst 4761 4776 4762 4782 4792
subst 4761 4762 4705 4775 4793
+ 4704 2350
+ 4759 4560
= 4796 4783
refl 4795
law 4798
subst 4797 2350 4253 4749 4799
+ 1 4560
= 4566 4801
= 4565 1
= 4565 967
refl 4563
law 4805
subst 4804 4387 4365 4625 4806
subst 4803 4713 4704 4722 4807
refl 4564
law 4809
subst 4802 4563 4704 4808 4810
subst 4567 4795 4758 4800 4811
subst 4567 4758 4705 4794 4812
subst 4567 4705 4568 4757 4813
subst 4567 4568 4552 4703 4814
= 4561 4801
refl 4557
law 4817
subst 4816 4556 4563 895 4818
subst 4562 4564 4552 4815 4819
+ 4294 790
+ 4253 4821
= 1 4561
+ 4821 4253
* 137 1447
+ 4825 1425
+ 4826 4709
= 4827 1
+ 4253 790
+ 4294 4829
+ 4825 4717
+ 4825 1
+ 4709 4832
= 4831 4833
* 508 2856
+ 4835 8
+ 4835 1
+ 5 4837
= 4836 4838
all 4839
spec 34 4294 895
spec 4840 4253 4841
spec 4834 790 4842
+ 790 4253
+ 4294 4844
+ 1425 4709
+ 4825 4846
= 4847 4832
+ 1425 1
+ 1 1425
= 4849 4850
spec 15 790 895
spec 4851 4253 4852
refl 4845
law 4854
subst 4848 4844 4829 4853 4855
+ 4826 1
+ 4825 4849
= 4857 4858
+ 4835 5
+ 4860 1
= 4861 4836
all 4862
spec 23 4294 895
spec 4863 790 4864
spec 4859 4253 4865
subst 4828 4845 4830 4856 4866
subst 4828 4830 4822 4843 4867
+ 4821 2350
+ 4826 4560
= 4870 4857
refl 4869
law 4872
subst 4871 2350 4253 4749 4873
= 4559 1
+ 790 4294
spec 4851 4294 4852
= 4559 4849
spec 4623 122 4624
refl 4556
law 4880
subst 4878 4214 4294 4879 4881
subst 4875 4876 4821 4877 4882
subst 4816 4556 4821 4883 4818
subst 4562 4869 4824 4874 4884
subst 4562 4824 4822 4868 4885
subst 4823 4557 4822 4886 4818
+ 4253 4294
+ 790 4888
+ 4709 4825
+ 1425 4890
= 4891 1
+ 4253 4876
+ 1425 4825
+ 4709 4894
= 4895 4717
refl 4893
law 4897
subst 4896 4876 4821 4877 4898
+ 1425 4717
+ 4709 4849
= 4900 4901
+ 1447 8
+ 1447 1
+ 5 4904
= 4903 4905
all 4906
spec 34 790 895
spec 4907 4253 4908
spec 4902 4294 4909
subst 4892 4893 4822 4899 4910
= 4543 4849
= 4542 1
* 1425 4613
+ 17 137
* 1447 4915
= 4916 1
+ 2350 4214
+ 4560 4558
= 4919 1
+ 4253 4214
+ 4709 4558
= 4922 4717
refl 4921
law 4924
subst 4923 4214 4294 4879 4925
+ 1 4558
= 4919 4927
refl 4918
law 4929
subst 4928 2350 4253 4749 4930
subst 4920 4921 4888 4926 4931
* 1447 25
+ 4560 2373
= 4933 4934
spec 4642 5 4643
spec 4935 122 4936
subst 4917 4918 4888 4932 4937
= 4542 2373
spec 4233 5 4234
refl 4549
law 4941
subst 4939 145 4613 4940 4942
subst 4913 4914 4888 4938 4943
refl 4550
law 4945
subst 4912 4549 4888 4944 4946
subst 4555 4889 4822 4911 4947
subst 4555 4822 4557 4887 4948
subst 4555 4557 4552 4820 4949
mp 4553 4554 4950
intro 4951
mp 4547 4548 4952
intro 4953
mp 4541 895 4954
intro 4955
gen 4956
mp 4184 895 4957
intro 4958
dne 4959
mp 4530 895 4960
intro 4961
gen 4962
mp 4187 895 4963
intro 4964
dne 4965
mp 4522 895 4966
intro 4967
gen 4968
mp 515 895 4969
intro 4970
dne 4971
mp 4515 895 4972
intro 4973
gen 4974
mp 518 895 4975
intro 4976
dne 4977
intro 4978
intro 4979
gen 4980
gen 4981
gen 4982
gen 4983
mp 541 4508 4984
intro 4985
+ 122 156
= 544 4987
imp 4988 89
all 4989
imp 4990 89
= 544 156
imp 4992 89
all 4993
imp 4994 89
+ 137 5
= 511 4996
imp 4997 89
all 4998
imp 4999 89
= 511 137
imp 5001 89
all 5002
imp 5003 89
imp 5000 5004
imp 1525 5005
= 2186 5
imp 5007 89
all 5008
imp 5009 89
= 2186 18
imp 5011 89
all 5012
imp 5013 89
= 2186 17
imp 5015 89
all 5016
imp 5017 89
imp 5014 5018
imp 5010 5019
all 5020
spec 494 122 895
spec 5021 17 5022
spec 5006 158 5023
= 158 158
spec 4993 5 895
refl 158
law 5027
mp 5025 5026 5028
intro 5029
mp 4995 5024 5030
= 241 496
spec 4989 1 895
= 542 1
= 1 4987
refl 496
law 5036
subst 5035 496 497 895 5037
+ 0 542
= 1 5039
= 5039 1
+ 0 958
spec 3 958 895
= 5039 2
refl 497
law 5045
subst 5044 241 958 1882 5046
subst 5041 5042 958 5043 5047
subst 5040 497 958 5048 5046
subst 5034 958 497 5049 1882
subst 5034 497 496 5038 5050
mp 5032 5033 5051
intro 5052
mp 4991 5031 5053
mp 569 895 5054
intro 5055
gen 5056
mp 500 895 5057
intro 5058
dne 5059
mp 245 895 5060
intro 5061
gen 5062
mp 503 895 5063
intro 5064
dne 5065
intro 5066
gen 5067
gen 5068
mp 507 4986 5069
intro 5070
+ 5 17
= 241 5072
imp 5073 89
all 5074
imp 5075 89
= 511 18
imp 5077 89
all 5078
imp 5079 89
imp 5080 1525
imp 1521 5081
all 5082
spec 326 17 895
spec 5083 1 5084
spec 1023 5 5085
mp 253 5086 895
spec 2642 1 2643
subst 919 8 13 5088 895
mp 5076 5087 5089
intro 5090
intro 5091
gen 5092
gen 5093
gen 5094
mp 495 5071 5095
intro 5096
mp 474 895 895
intro 5098
intro 5099
mp 476 895 5100
intro 5101
dne 5102
mp 266 895 895
intro 5104
intro 5105
mp 473 5103 5106
intro 5107
dne 5108
mp 266 895 5109
mp 476 895 3927
intro 5111
dne 5112
mp 262 895 5113
imp 274 262
imp 582 5115
all 5116
imp 5117 89
imp 902 5118
imp 5119 89
imp 5120 89
imp 1367 5121
mp 5120 895 895
intro 5123
intro 5124
mp 5122 895 5125
intro 5126
dne 5127
mp 5117 895 895
intro 5129
intro 5130
mp 5119 5128 5131
intro 5132
dne 5133
spec 5116 1 5134
mp 274 5135 895
mp 262 5136 895
intro 5137
intro 5138
gen 5139
mp 480 5114 5140
intro 5141
mp 483 5110 5142
intro 5143
intro 5144
gen 5145
gen 5146
gen 5147
mp 490 5097 5148
intro 5149
+ 17 51
+ 5151 1
+ 5 51
= 5152 5153
imp 5154 89
all 5155
imp 5156 89
+ 4996 1
= 5158 18
imp 5159 89
all 5160
imp 5161 89
= 138 17
imp 5163 89
all 5164
imp 5165 89
imp 5162 5166
all 5167
spec 176 5 895
spec 5168 1 5169
spec 174 51 5170
= 179 5153
imp 5172 89
all 5173
imp 5174 89
= 5152 178
imp 5176 89
all 5177
imp 5178 89
+ 122 51
+ 5180 1
= 5181 377
imp 5182 89
all 5183
imp 5184 89
= 5181 5
imp 5186 89
all 5187
imp 5188 89
imp 2091 5189
imp 5185 5190
+ 137 51
+ 5192 1
= 5193 17
imp 5194 89
all 5195
imp 5196 89
= 5193 5
imp 5198 89
all 5199
imp 5200 89
imp 118 5201
imp 5197 5202
all 5203
spec 135 5153 895
spec 5204 6 5205
spec 5191 1079 5206
= 5153 6
= 5151 1
imp 5209 5189
spec 120 5153 895
spec 5210 6 5211
= 1 178
= 178 1
spec 2642 51 2643
= 1 5151
s 4149
+ 17 0
s 5218
= 5219 203
refl 5217
law 5221
subst 5220 4149 5 4151 5222
addS 5 0
law 5224
subst 5209 5217 6 5223 5225
refl 5153
law 5227
subst 5216 5153 6 5226 5228
subst 5214 5153 1065 5215 5229
refl 6
law 5231
subst 5213 6 1065 5230 5232
subst 5209 1065 6 5233 5215
mp 5208 5212 5234
mp 5179 5207 5235
= 7 5153
imp 5237 89
all 5238
imp 5239 89
imp 196 2091
imp 3056 5241
= 642 17
imp 5243 89
all 5244
imp 5245 89
imp 118 2999
imp 5246 5247
all 5248
spec 135 6 895
spec 5249 203 5250
spec 5242 1079 5251
mp 183 5252 895
= 203 1079
= 6 1
imp 5255 196
spec 120 203 895
spec 5256 1079 5257
= 1 5153
spec 15 1 895
spec 14 51 5260
refl 1079
law 5262
subst 5259 1079 282 5261 5263
= 5153 1
+ 1 0
s 5266
= 5217 203
add0 1
law 5269
refl 5267
law 5271
subst 5268 5266 1 5270 5272
addS 1 0
law 5274
subst 5265 5267 203 5273 5275
subst 5259 1079 203 5276 5263
subst 5255 1079 282 5261 5277
subst 5255 282 1079 5264 5278
mp 5254 5258 5279
mp 5240 5253 5280
mp 5175 5236 5281
mp 5157 5171 5282
intro 5283
gen 5284
gen 5285
mp 468 5150 5286
intro 5287
imp 432 89
all 5289
imp 5290 89
imp 2562 89
all 5292
imp 5293 89
spec 5292 1 895
imp 615 2562
imp 682 2594
all 5297
imp 2690 2621
all 5299
all 5300
spec 436 122 895
spec 5301 17 5302
spec 5298 5 5303
spec 5296 1 5304
mp 404 5305 895
mp 432 5295 5306
intro 5307
mp 5294 895 5308
intro 5309
gen 5310
mp 406 895 5311
intro 5312
dne 5313
mp 5291 895 5314
intro 5315
gen 5316
mp 409 3658 5317
intro 5318
dne 5319
mp 463 895 5320
intro 5321
= 5 5
imp 201 5323
+ 59 17
= 5325 17
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 196 5330
imp 5331 89
imp 286 5332
imp 5333 89
imp 5324 5334
imp 5335 89
spec 461 5 895
intro 1704
mp 5324 895 5338
mp 5333 5339 3725
intro 5340
mp 5336 5337 5341
intro 5342
mp 463 895 5343
intro 5344
mp 202 5322 5345
intro 5346
dne 5347
gen 5348
gen 5349
mp 465 5288 5350
intro 5351
mp 416 895 3762
mp 399 895 3753
spec 423 5 895
mp 403 895 2705
intro 5356
dne 5357
mp 401 5355 5358
intro 5359
mp 425 5354 5360
intro 5361
intro 5362
mp 429 5353 5363
intro 5364
intro 5365
gen 5366
gen 5367
gen 5368
gen 5369
mp 437 5352 5370
intro 5371
spec 370 1 895
mp 286 5373 895
imp 2465 89
all 5375
imp 5376 89
imp 2478 89
all 5378
imp 5379 89
subst 439 5 203 895 1704
= 7 178
imp 5382 89
all 5383
imp 5384 89
+ 3072 5
= 5386 137
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5385 5391
imp 5392 89
imp 5393 89
all 5394
spec 394 1 895
spec 393 17 5396
+ 3084 1
= 5398 508
imp 5399 89
imp 2071 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
= 7 643
imp 5409 89
all 5410
imp 5411 89
+ 648 1
= 5413 790
imp 5414 89
imp 5412 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
spec 5421 1 895
= 179 377
imp 5425 89
all 5426
imp 5427 89
imp 5428 5388
imp 5429 89
spec 5403 5 895
mp 5428 895 895
mp 5387 5432 895
intro 5433
mp 5430 5431 5434
intro 5435
mp 5405 5424 5436
intro 5437
mp 5423 895 5438
intro 5439
gen 5440
mp 5389 895 5441
intro 5442
dne 5443
intro 5444
mp 5390 895 895
intro 5446
intro 5447
mp 5392 895 5448
intro 5449
dne 5450
mp 5390 5445 5451
intro 5452
mp 5385 895 895
intro 5454
intro 5455
mp 5392 895 5456
intro 5457
dne 5458
mp 5385 5453 5459
intro 5460
mp 5393 5461 895
mp 5408 895 5462
intro 5463
gen 5464
mp 5395 5397 5465
intro 5466
dne 5467
subst 5380 203 5 5381 5468
mp 5377 895 5469
intro 5470
gen 5471
mp 206 5374 5472
intro 5473
dne 5474
intro 5475
gen 5476
gen 5477
mp 413 5372 5478
intro 5479
= 383 178
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 381 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 393 5490
all 5491
= 5386 0
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5385 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
ind 393
+ 58 0
= 5504 0
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 375 5509
imp 5510 89
spec 5500 0 895
spec 375 1 895
mp 375 895 5513
* 203 0
+ 5515 0
= 5516 0
spec 5506 0 895
* 6 0
+ 5519 0
= 5520 1
mul0 203
law 5522
add0 5515
law 5524
subst 5521 5515 0 5523 5525
mp 5517 5518 5526
intro 5527
mp 5508 5514 5528
intro 5529
mp 5511 5512 5530
intro 5531
mp 5502 5503 5532
+ 651 5
= 5534 377
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 2071 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
mp 387 895 895
intro 5545
intro 5546
mp 389 895 5547
intro 5548
dne 5549
* 643 1
+ 5551 5
= 5552 641
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5412 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
= 6 377
imp 5563 89
s 178
+ 5565 1
= 5566 641
imp 5567 89
all 5568
imp 5569 89
+ 651 178
= 5571 377
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
spec 5560 6 895
= 179 641
imp 5580 89
all 5581
imp 5582 89
imp 5214 89
s 377
+ 5585 1
= 5586 5
imp 5587 89
all 5588
imp 5589 89
imp 5584 5590
imp 2091 5591
spec 220 6 895
spec 5592 377 5593
mp 5583 5594 895
mp 5564 5595 895
mp 5570 895 5596
+ 382 6
= 5598 178
spec 5573 1 895
+ 648 178
= 5601 1
s 383
+ 648 17
s 5604
= 5605 203
refl 5603
law 5607
subst 5606 383 17 895 5608
addS 382 5
law 5610
subst 5602 5603 178 5609 5611
mp 5599 5600 5612
intro 5613
mp 5575 5597 5614
intro 5615
mp 5578 5579 5616
intro 5617
mp 5562 895 5618
intro 5619
+ 651 0
= 5621 377
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 2995 5626
imp 5627 89
spec 5560 0 895
spec 375 122 895
mp 2995 895 5630
* 377 203
+ 5632 0
= 5633 178
spec 5623 203 895
+ 3502 0
= 5636 1
+ 382 377
= 3345 1
+ 64 1
+ 64 178
= 5640 5641
= 1 641
subst 5213 6 377 895 5232
refl 377
law 5645
subst 5643 377 6 5644 5646
+ 58 6
refl 5648
law 5649
subst 5642 6 377 5647 5650
subst 5639 5598 178 5612 5651
mulS 377 1
law 5653
add0 5632
law 5655
subst 5637 5632 5638 5654 5656
subst 5637 5638 178 5652 5657
mp 5634 5635 5658
intro 5659
mp 5625 5631 5660
intro 5661
mp 5628 5629 5662
intro 5663
mp 5562 895 5664
intro 5665
mp 5564 5620 5666
intro 5667
dne 5668
mp 5562 895 5669
intro 5670
gen 5671
mp 386 5550 5672
intro 5673
dne 5674
intro 5675
mp 381 895 895
intro 5677
intro 5678
mp 389 895 5679
intro 5680
dne 5681
mp 381 5676 5682
mp 5544 895 5683
intro 5684
gen 5685
mp 392 895 5686
intro 5687
dne 5688
intro 5689
gen 5690
mp 5492 5533 5691
gen 5692
mp 395 5480 5693
intro 5694
gen 3749
mp 376 5695 5696
intro 5697
spec 208 1 895
mp 202 5699 3723
intro 5700
gen 5701
mp 371 5698 5702
intro 5703
mp 102 895 1710
spec 92 1 895
mp 92 895 5706
intro 895
intro 5708
gen 5709
mp 362 5707 5710
intro 5711
mp 365 5705 5712
intro 5713
gen 5714
mp 369 5704 5715
intro 5716
= 123 137
imp 5718 89
all 5719
imp 5720 89
imp 5721 346
imp 142 201
imp 5723 89
imp 5722 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
spec 5727 1 895
mp 350 895 5708
mp 127 895 895
intro 5732
dne 5733
intro 5734
mp 351 5731 5735
intro 5736
mp 354 5730 5737
intro 5738
mp 5729 895 5739
intro 5740
gen 5741
mp 213 3623 5742
intro 5743
dne 5744
mp 357 895 5745
intro 5746
= 5266 5
imp 214 5748
imp 118 3699
imp 5750 89
imp 5749 5751
imp 5752 89
spec 355 0 895
= 4149 1
spec 224 1 895
spec 223 5 5756
mp 214 5757 895
mp 118 5758 895
subst 5755 1 5 5759 5270
intro 5760
mp 5749 895 5761
mp 5750 5762 3715
intro 5763
mp 5753 5754 5764
intro 5765
mp 357 895 5766
intro 5767
mp 210 5747 5768
intro 5769
dne 5770
gen 5771
gen 5772
mp 359 5717 5773
intro 5774
spec 312 1 895
= 70 668
imp 5777 89
all 5778
imp 5779 89
= 70 2780
imp 5781 89
all 5782
imp 5783 89
imp 5784 249
imp 5780 5785
spec 326 1 895
spec 325 69 5787
spec 5786 51 5788
= 1 336
subst 5790 69 1701 4375 2727
= 70 158
imp 5792 89
all 5793
imp 5794 89
imp 902 5795
spec 333 5 1373
spec 5796 17 5797
mp 266 5798 895
subst 249 1701 69 5791 5799
mp 852 5789 5800
mp 341 5801 895
mp 311 5776 5802
intro 5803
intro 5804
gen 5805
gen 5806
gen 5807
mp 345 5775 5808
intro 5809
= 544 336
imp 5811 89
all 5812
imp 5813 89
* 122 64
= 5815 69
spec 5812 64 895
* 137 1701
= 5818 1
* 241 5
* 542 17
= 5821 956
refl 5820
law 5823
subst 5822 241 17 895 5824
= 1 5821
spec 1888 5 1889
subst 5826 5820 5815 5827 5824
subst 5819 5820 69 5825 5828
mp 5816 5817 5829
intro 5830
mp 5814 895 5831
intro 5832
gen 5833
mp 244 895 5834
intro 5835
dne 5836
intro 5837
gen 5838
gen 5839
gen 5840
mp 335 5810 5841
intro 5842
+ 122 17
= 544 5844
imp 5845 89
all 5846
= 511 122
imp 5848 89
all 5849
imp 5850 89
+ 137 122
+ 5852 1
= 5853 137
imp 5854 89
all 5855
imp 5856 89
spec 102 137 895
subst 5010 0 17 3758 5858
intro 5859
= 123 0
imp 5861 89
all 5862
imp 5863 89
spec 317 17 895
+ 122 137
+ 5866 1
+ 0 137
= 5867 5868
imp 5869 89
all 5870
imp 5871 89
+ 0 5
= 5158 5873
imp 5874 89
all 5875
imp 5876 89
= 138 0
imp 5878 89
all 5879
imp 5880 89
imp 5877 5881
+ 1035 1
= 5883 18
imp 5884 89
all 5885
imp 5886 89
imp 5887 887
all 5888
spec 176 17 895
spec 5889 0 5890
spec 5882 122 5891
= 5853 5868
imp 5893 89
all 5894
imp 5895 89
= 5867 5852
imp 5897 89
all 5898
imp 5899 89
+ 137 508
+ 5901 1
+ 508 137
= 5902 5903
imp 5904 89
all 5905
imp 5906 89
+ 5903 1
= 5908 5
imp 5909 89
all 5910
imp 5911 89
= 5902 5
imp 5913 89
all 5914
imp 5915 89
imp 5912 5916
imp 5907 5917
+ 0 122
+ 508 790
+ 5920 1
= 5921 17
imp 5922 89
all 5923
imp 5924 89
= 5921 5
imp 5926 89
all 5927
imp 5928 89
imp 118 5929
imp 5925 5930
all 5931
+ 17 122
spec 135 5933 895
spec 5932 5844 5934
spec 5918 5919 5935
= 5933 5844
= 5866 1
imp 5938 5916
spec 120 5933 895
spec 5939 5844 5940
= 1 5852
spec 4233 17 4234
refl 5844
law 5944
subst 5942 5844 5933 5943 5945
mp 5937 5941 5946
mp 5900 5936 5947
= 138 5868
imp 5949 89
all 5950
imp 5951 89
= 5908 508
imp 5953 89
all 5954
imp 5955 89
= 862 5
imp 5957 89
all 5958
imp 5959 89
imp 5960 5912
imp 5956 5961
+ 790 508
+ 5963 1
= 5964 17
imp 5965 89
all 5966
imp 5967 89
= 5964 5
imp 5969 89
all 5970
imp 5971 89
imp 118 5972
imp 5968 5973
all 5974
spec 135 5844 895
spec 5975 122 5976
spec 5962 5919 5977
mp 5857 5978 895
= 122 5919
= 137 1
imp 5981 5960
spec 120 122 895
spec 5982 5919 5983
= 1 5868
spec 3 122 895
refl 5919
law 5987
subst 5985 5919 122 5986 5988
mp 5980 5984 5989
mp 5952 5979 5990
mp 5896 5948 5991
mp 5872 5892 5992
mp 5864 5865 5993
mp 414 5860 5994
intro 5995
= 2794 137
imp 5997 89
all 5998
imp 5999 89
= 5853 509
imp 6001 89
all 6002
imp 6003 89
= 5908 1240
imp 6005 89
all 6006
imp 6007 89
+ 1240 1
= 6009 5
imp 6010 89
all 6011
imp 6012 89
imp 6013 5912
imp 6008 6014
spec 5975 544 5976
spec 6015 122 6016
= 5844 544
= 5852 1
imp 6019 5912
spec 120 5844 895
spec 6020 544 6021
= 1 509
refl 544
law 6024
subst 6023 544 5844 895 6025
mp 6018 6022 6026
mp 6004 6017 6027
= 2570 137
imp 6029 89
all 6030
imp 6031 89
= 2794 1582
imp 6033 89
all 6034
imp 6035 89
* 790 122
= 6009 6037
imp 6038 89
all 6039
imp 6040 89
+ 6037 1
= 6042 5
imp 6043 89
all 6044
imp 6045 89
imp 6046 6013
imp 6041 6047
+ 4214 1
= 6049 17
imp 6050 89
all 6051
imp 6052 89
= 6049 5
imp 6054 89
all 6055
imp 6056 89
imp 118 6057
imp 6053 6058
all 6059
spec 135 544 895
spec 6060 542 6061
spec 6048 122 6062
= 862 508
imp 6064 89
all 6065
imp 6066 89
= 967 790
imp 6068 89
all 6069
imp 6070 89
= 6009 1590
imp 6072 89
all 6073
imp 6074 89
imp 118 6075
imp 6071 6076
= 4849 1425
imp 6078 89
all 6079
imp 6080 89
+ 4387 1
= 6082 2350
imp 6083 89
all 6084
imp 6085 89
imp 118 6086
imp 6081 6087
all 6088
= 4904 122
imp 6090 89
all 6091
imp 6092 89
+ 4560 1
= 6094 158
imp 6095 89
all 6096
imp 6097 89
imp 118 6098
imp 6093 6099
all 6100
all 6101
spec 167 137 895
spec 6102 137 6103
spec 6089 1 6104
spec 6077 5 6105
spec 107 137 895
mp 6067 6106 6107
mp 214 6108 3623
mp 6036 6063 6109
= 542 122
= 1582 1
imp 6112 6046
spec 120 542 895
spec 6113 122 6114
mp 6111 6115 895
mp 6032 6110 6116
mp 6000 6028 6117
mp 5857 5996 6118
mp 5851 895 6119
intro 6120
= 2186 137
imp 6122 89
all 6123
imp 6124 89
spec 6123 1 895
= 2331 5852
+ 1 1590
= 6128 1132
= 1590 137
imp 6129 6130
+ 1 4387
= 6132 13
= 4387 5
imp 6133 6134
all 6135
spec 46 511 895
spec 6136 122 6137
spec 6131 137 6138
= 3876 1
+ 1582 511
+ 6037 1590
= 6142 1
* 508 25
* 790 145
= 6145 1
= 6145 2186
refl 6144
law 6148
subst 6147 25 5 895 6149
subst 6146 509 5852 895 6150
= 1 6145
* 790 123
+ 6037 2186
= 6153 6154
* 1425 8
+ 2350 2229
= 6156 6157
all 6158
spec 74 508 895
spec 6159 17 6160
spec 6155 1 6161
subst 6152 6144 6141 6162 6149
subst 6143 6144 5852 6151 6163
= 3876 6128
= 1 6037
refl 1582
law 6167
subst 6166 1582 137 895 6168
refl 2331
law 6170
subst 6165 137 1582 6169 6171
subst 6140 6141 5852 6164 6172
mp 6127 6139 6173
mp 5848 6126 6174
intro 6175
mp 6125 895 6176
intro 6177
gen 6178
mp 117 895 6179
intro 6180
dne 6181
mp 5851 895 6182
intro 6183
mp 210 6121 6184
intro 6185
dne 6186
mp 5851 895 6187
intro 6188
gen 6189
mp 5847 895 6190
intro 6191
dne 6192
mp 915 895 6193
intro 6194
gen 6195
mp 244 895 6196
intro 6197
dne 6198
intro 6199
intro 6200
gen 6201
gen 6202
gen 6203
mp 327 5843 6204
intro 6205
spec 223 0 5756
mp 316 6207 895
mp 112 6208 3652
intro 6209
gen 6210
mp 318 6206 6211
intro 6212
spec 306 1 895
spec 305 51 6214
mp 311 6215 895
mp 97 6216 1388
intro 6217
gen 6218
mp 313 6213 6219
intro 6220
imp 3619 684
imp 131 6222
spec 224 5 895
spec 6223 1 6224
imp 202 131
imp 253 6226
spec 296 5 895
spec 6227 1 6228
mp 249 6229 895
mp 202 6230 895
mp 118 6225 6231
spec 296 1 895
spec 295 5 6233
mp 266 6234 895
mp 1415 6235 895
mp 214 6232 6236
mp 114 895 6237
intro 6238
subst 114 0 5 1705 895
intro 6240
= 48 17
imp 6242 89
all 6243
imp 6244 89
spec 302 5 895
subst 262 1 0 895 895
mp 6245 6246 6247
mp 438 6241 6248
subst 960 1 5 6249 983
mp 114 895 6250
intro 6251
mp 202 6239 6252
intro 6253
dne 6254
mp 114 895 6255
intro 6256
subst 684 0 1 3721 895
intro 6258
spec 302 1 895
subst 266 5 0 895 895
mp 301 6260 6261
mp 201 6259 6262
mp 114 895 6263
intro 6264
mp 1415 6257 6265
intro 6266
dne 6267
intro 6268
intro 6269
gen 6270
gen 6271
mp 307 6221 6272
intro 6273
spec 49 1 895
= 1 2723
refl 48
law 6277
subst 6276 48 5 895 6278
subst 684 48 0 6275 6279
mp 438 895 6280
intro 6281
gen 6282
mp 300 895 6283
intro 6284
dne 6285
intro 6286
gen 6287
mp 303 6274 6288
intro 6289
= 2458 17
imp 6291 89
all 6292
imp 6293 89
= 123 158
imp 6295 89
all 6296
imp 6297 89
= 138 156
imp 6299 89
all 6300
imp 6301 89
= 157 5
imp 6303 89
all 6304
imp 6305 89
imp 6306 2081
imp 6302 6307
imp 118 5960
imp 887 6309
all 6310
spec 135 17 895
spec 6311 70 6312
spec 6308 5 6313
= 138 542
imp 6315 89
all 6316
imp 6317 89
imp 286 6318
spec 292 17 895
spec 6319 1 6320
mp 286 6321 3657
mp 6298 6314 6322
imp 4134 6306
spec 120 70 895
spec 6324 5 6325
mp 246 6326 895
mp 6294 6323 6327
intro 6328
= 158 241
subst 6330 1 0 895 1355
subst 4134 2498 0 2514 6331
subst 684 70 0 6332 4147
mp 438 895 6333
intro 6334
mp 202 6329 6335
mp 127 895 6336
intro 6337
gen 6338
mp 248 895 6339
intro 6340
dne 6341
intro 6342
intro 6343
gen 6344
gen 6345
mp 297 6290 6346
intro 6347
+ 1260 1
= 6349 69
imp 6350 89
all 6351
imp 6352 89
= 25 1260
imp 6354 89
all 6355
imp 6356 89
* 122 51
= 123 6358
imp 6359 89
all 6360
imp 6361 89
+ 6358 1
= 6363 5
imp 6364 89
all 6365
imp 6366 89
imp 6367 131
imp 6362 6368
imp 118 2081
imp 5166 6370
all 6371
* 5 51
spec 135 5 895
spec 6372 6373 6374
spec 6369 59 6375
= 5 6373
spec 3625 6373 3626
= 1 1260
spec 53 5 895
refl 6373
law 6381
subst 6379 6373 5 6380 6382
mp 6377 6378 6383
mp 6357 6376 6384
= 6363 158
imp 6386 89
all 6387
imp 6388 89
imp 286 6389
imp 1961 6390
= 138 137
imp 6392 89
all 6393
imp 6394 89
= 157 542
imp 6396 89
all 6397
imp 6398 89
imp 118 6399
imp 6395 6400
all 6401
= 2570 158
imp 6403 89
all 6404
imp 6405 89
imp 118 6406
imp 3047 6407
all 6408
all 6409
spec 167 5 895
spec 6410 5 6411
spec 6402 51 6412
spec 6391 1 6413
mp 1957 6414 1983
mp 286 6415 895
mp 6353 6385 6416
intro 6417
gen 6418
gen 6419
mp 293 6348 6420
intro 6421
imp 1525 249
imp 3875 6423
spec 257 1 895
spec 256 122 6425
spec 6424 17 6426
mp 274 6427 895
mp 569 6428 895
mp 262 1393 6429
mp 266 6430 895
intro 6431
intro 6432
gen 6433
intro 6434
intro 6435
gen 6436
gen 6437
gen 6438
mp 281 6422 6439
intro 6440
= 1887 17
spec 5849 59 895
* 508 69
= 6444 1
* 1582 5
= 6446 1
= 6446 64
refl 1637
law 6449
subst 6448 542 122 895 6450
subst 6447 241 17 895 6451
= 1 6446
* 508 70
= 1583 6454
* 1590 1
* 790 59
= 6456 6457
all 6458
spec 86 137 895
spec 6459 5 6460
spec 6455 1 6461
subst 6453 1637 1887 6462 6450
subst 6445 1637 17 6452 6463
mp 6442 6443 6464
intro 6465
mp 5851 895 6466
intro 6467
gen 6468
mp 244 895 6469
intro 6470
dne 6471
mp 915 895 6472
intro 6473
gen 6474
mp 244 895 6475
intro 6476
dne 6477
intro 6478
intro 6479
gen 6480
gen 6481
gen 6482
mp 258 6441 6483
intro 6484
imp 127 89
= 231 230
= 230 1737
imp 6488 2147
imp 5721 6489
= 1737 231
imp 6491 683
imp 5166 6492
all 6493
spec 236 5 895
spec 6494 17 6495
spec 6490 1 6496
imp 2081 89
imp 6498 2058
spec 216 17 895
spec 6499 5 6500
mp 6486 6501 895
mp 349 6497 6502
* 122 6
= 1 6504
refl 230
law 6506
subst 6505 230 231 895 6507
mp 6487 6503 6508
subst 439 5 17 6509 1704
mp 37 895 6510
intro 6511
= 1737 230
= 122 17
imp 6513 6514
imp 142 6515
* 137 203
= 6517 231
imp 6518 2799
imp 887 6519
all 6520
spec 236 17 895
spec 6521 5 6522
spec 6516 1 6523
mp 127 6524 895
mp 232 6525 895
mp 37 895 6526
intro 6527
mp 6486 6512 6528
intro 6529
dne 6530
intro 6531
gen 6532
gen 6533
gen 6534
mp 240 6485 6535
intro 6536
* 1 6
= 6538 0
= 137 138
+ 137 0
= 1 6541
refl 2509
law 6543
subst 6542 2509 122 2511 6544
subst 6540 0 1 3721 6545
subst 5981 123 17 895 6546
intro 6547
= 5640 0
+ 1701 1
= 6550 0
imp 6551 201
spec 228 64 895
spec 6552 1 6553
+ 1701 5
= 6555 1
* 5 178
= 1 6557
mulS 1 5
law 6559
refl 6538
law 6561
subst 6558 6538 5640 6560 6562
subst 6556 6538 0 895 6563
mp 6549 6554 6564
mp 201 6548 6565
intro 6566
+ 6504 6538
+ 6504 0
= 6568 6569
+ 1 6557
= 6571 5266
= 6557 0
imp 6572 6573
* 17 377
+ 1 6575
= 6576 13
= 6575 5
imp 6577 6578
all 6579
spec 46 6538 895
spec 6580 0 6581
spec 6574 6504 6582
* 137 178
+ 6584 6557
= 6585 1
* 123 6
* 4996 178
= 6588 1
* 17 6
* 122 178
= 6591 1
+ 6584 0
= 1 6593
add0 6504
law 6595
refl 6569
law 6597
subst 6594 6569 6504 6596 6598
= 1 6584
refl 6504
law 6601
subst 6600 6504 6590 895 6602
subst 6592 6504 6569 6599 6603
* 1 178
= 6588 6605
refl 6587
law 6607
subst 6606 123 17 895 6608
subst 6589 6590 6569 6604 6609
+ 926 122
+ 64 6611
+ 1 6612
= 1 6588
* 4648 1065
+ 5 137
+ 51 17
* 6616 6617
= 6618 1
+ 1 64
+ 6620 6611
+ 5 1701
+ 6622 1
+ 5 6550
= 6623 6624
spec 23 1 895
spec 22 64 6626
spec 6625 6611 6627
* 1 1065
* 122 1065
+ 6629 6630
* 5 6617
* 137 6617
+ 6632 6633
= 6634 1
+ 6620 6630
+ 6622 6633
= 6637 6623
= 6633 1
+ 122 926
spec 4233 926 4234
+ 6358 158
+ 1296 156
= 6643 1
+ 122 158
+ 137 156
= 6646 138
refl 6645
law 6648
subst 6647 158 926 1782 6649
+ 1 156
= 6643 6651
spec 53 122 895
refl 6642
law 6654
subst 6652 6358 122 6653 6655
subst 6644 6645 6640 6650 6656
* 137 282
+ 1296 544
= 6658 6659
* 508 8
+ 509 511
= 6661 6662
all 6663
spec 74 122 895
spec 6664 51 6665
spec 6660 5 6666
subst 6639 6642 6640 6657 6667
subst 6639 6640 6611 6641 6668
refl 6636
law 6670
subst 6638 6630 6611 6669 6671
+ 1 6633
= 6634 6673
= 6632 1
+ 52 64
+ 6373 1701
+ 1 1701
= 6677 6678
spec 53 1 895
refl 6676
law 6681
subst 6679 52 1 6680 6682
* 5 282
+ 6373 59
= 6684 6685
spec 74 1 895
spec 73 51 6687
spec 6686 5 6688
subst 6675 6676 6620 6683 6689
refl 6631
law 6691
subst 6674 6629 6620 6690 6692
subst 6635 6636 6621 6672 6693
* 6616 1
+ 59 544
= 6695 6696
spec 79 122 1146
spec 6697 1065 6698
subst 6619 6631 6621 6694 6699
subst 6619 6621 6613 6628 6700
* 4648 6
* 6616 178
= 6703 6695
refl 6702
law 6705
subst 6704 6 1065 5230 6706
spec 4233 1 4234
subst 6606 123 4648 6708 6608
subst 6589 6702 6615 6707 6709
subst 6589 6615 6613 6701 6710
subst 6614 6587 6613 6711 6608
+ 6611 6620
+ 809 137
+ 6714 6622
= 6715 1
+ 64 122
+ 1 6717
+ 926 6718
+ 1701 137
+ 5 6720
+ 809 6721
= 6722 1
+ 926 6717
+ 1 6724
+ 809 6720
+ 5 6726
= 6727 8
+ 809 6550
+ 1701 1104
= 6729 6730
+ 1045 8
+ 5 1054
= 6732 6733
all 6734
spec 34 926 895
spec 6735 64 6736
spec 6731 122 6737
refl 6725
law 6739
subst 6728 6724 6612 6738 6740
spec 6735 1 6736
spec 1106 6717 6742
subst 6723 6725 6613 6741 6743
+ 122 6620
+ 926 6745
+ 137 6622
+ 809 6747
= 6748 1104
= 6747 1
+ 122 64
+ 1 6751
+ 137 1701
+ 5 6753
= 6754 8
spec 4233 64 4234
refl 6752
law 6757
subst 6755 6751 6717 6756 6758
+ 137 8
+ 5 138
= 6760 6761
+ 508 8
+ 5 862
= 6763 6764
all 6765
spec 34 122 895
spec 6766 1 6767
spec 6762 64 6768
subst 6750 6752 6718 6759 6769
refl 6746
law 6771
subst 6749 6745 6718 6770 6772
+ 6714 1
+ 809 138
= 6774 6775
+ 1045 5
+ 6777 1
= 6778 6732
all 6779
spec 23 926 895
spec 6780 122 6781
spec 6776 6620 6782
subst 6716 6746 6719 6773 6783
subst 6716 6719 6613 6744 6784
+ 6611 6538
+ 6714 6557
= 6787 6774
= 6557 1
= 6557 59
subst 6790 6 1065 5230 6562
subst 6789 6629 6620 6690 6791
refl 6786
law 6793
subst 6788 6538 6620 6792 6794
= 6585 6571
= 6584 1
= 6584 544
subst 6798 6 1065 5230 6602
subst 6797 6630 6611 6669 6799
refl 6568
law 6801
subst 6796 6504 6611 6800 6802
subst 6586 6786 6713 6795 6803
subst 6586 6713 6613 6785 6804
subst 6586 6613 6587 6712 6805
subst 6586 6587 6569 6610 6806
mp 6570 6583 6807
mp 6539 6567 6808
mp 6514 895 6809
intro 6810
gen 6811
mp 126 895 6812
intro 6813
dne 6814
intro 6815
intro 6816
gen 6817
gen 6818
gen 6819
mp 237 6537 6820
intro 6821
+ 5 203
= 6823 0
= 203 0
imp 6824 6825
imp 227 6826
all 6827
= 5266 0
imp 6829 3699
ind 227
mp 6830 6831 3715
= 9 0
nz 8
law 6834
s 18
= 6836 1
+ 17 6
= 1 6838
addS 5 1
law 6840
refl 6823
law 6842
subst 6839 6823 9 6841 6843
subst 6837 6823 0 895 6844
mp 6833 6835 6845
intro 6846
dne 6847
intro 6848
intro 6849
gen 6850
mp 6828 6832 6851
gen 6852
mp 229 6822 6853
intro 6854
= 179 17
imp 6856 89
all 6857
imp 6858 89
spec 191 5 895
spec 5249 1 5250
spec 2093 5 6861
imp 685 2091
imp 131 6863
spec 220 5 895
spec 6864 1 6865
mp 118 6866 895
mp 197 6867 895
mp 196 6862 6868
mp 214 6869 895
mp 6859 6860 6870
intro 6871
dne 6872
intro 6873
intro 6874
gen 6875
gen 6876
mp 225 6855 6877
intro 6878
mp 202 5699 895
= 642 122
imp 6881 89
all 6882
imp 6883 89
spec 6882 1 895
+ 641 5
= 6886 1
= 1 143
refl 145
law 6889
subst 6888 145 17 895 6890
subst 415 17 145 6891 3757
= 6886 138
+ 51 4648
+ 122 203
+ 137 6
= 1 6896
= 6896 1
+ 122 282
+ 137 1065
= 6900 1
+ 51 123
+ 51 4996
= 6903 282
refl 6902
law 6905
subst 6904 123 4648 6708 6906
+ 137 282
+ 51 138
= 6908 6909
spec 6766 51 6767
spec 6910 1 6911
subst 6901 6902 6894 6907 6912
= 6896 138
refl 6895
law 6915
subst 6914 203 282 5278 6916
subst 6898 6899 6894 6913 6917
subst 6897 6895 6894 6918 6916
+ 51 122
+ 6920 1
+ 51 137
+ 6922 5
= 6923 1
+ 6922 1
= 6925 6909
spec 1069 122 1070
spec 6926 1 6927
subst 6924 6902 6894 6907 6928
= 6886 13
= 641 1
spec 4233 51 4234
= 1 5192
= 5192 1
s 2509
s 6541
= 6936 203
refl 6935
law 6938
subst 6937 2509 122 2511 6939
addS 122 0
law 6941
subst 6934 6935 377 6940 6942
refl 5180
law 6944
subst 6933 5180 377 6943 6945
subst 6931 5180 6920 6932 6946
refl 663
law 6948
subst 6930 377 6920 6947 6949
subst 6887 6921 6894 6929 6950
subst 6887 6894 6895 6919 6951
subst 6893 203 5 5381 6952
subst 6887 145 17 6892 6953
mp 2084 6885 6954
intro 6955
mp 6884 895 6956
intro 6957
gen 6958
mp 206 6880 6959
intro 6960
dne 6961
mp 2087 895 6962
intro 6963
= 122 123
= 1 2509
add0 17
law 6967
refl 5218
law 6969
subst 6966 5218 17 6968 6970
subst 6965 0 1 3721 6971
subst 2773 25 5 895 6972
mp 37 895 6973
intro 6974
dne 6975
mp 2087 895 6976
intro 6977
mp 202 6964 6978
intro 6979
dne 6980
mp 2087 895 6981
intro 6982
gen 6983
mp 117 895 6984
intro 6985
dne 6986
intro 6987
intro 6988
gen 6989
gen 6990
mp 221 6879 6991
intro 6992
imp 196 89
= 8 178
imp 6995 89
all 6996
imp 6997 89
imp 6994 6998
all 6999
imp 216 7000
all 7001
imp 112 89
imp 7003 316
all 7004
ind 216
mp 112 895 3652
intro 7007
dne 7008
intro 7009
gen 7010
mp 7005 7006 7011
= 8 641
imp 7013 89
all 7014
imp 7015 89
spec 185 1 895
spec 184 17 7017
spec 6499 1 895
imp 2081 3027
spec 185 17 895
spec 7020 1 7021
mp 131 7022 895
subst 2999 203 5 5381 7023
mp 2087 895 7024
intro 7025
mp 3615 7019 7026
mp 3619 7018 7027
subst 7016 203 5 5381 7028
mp 1992 895 7029
intro 7030
gen 7031
mp 206 6880 7032
intro 7033
dne 7034
mp 6998 895 7035
intro 7036
= 8 377
imp 7038 89
all 7039
imp 7040 89
spec 112 6 895
subst 7041 0 1 3721 7042
mp 6998 895 7043
intro 7044
mp 202 7037 7045
intro 7046
dne 7047
intro 7048
gen 7049
intro 7050
gen 7051
mp 7002 7012 7052
mp 217 6993 7053
intro 7054
imp 6825 89
= 6 203
imp 7057 89
all 7058
imp 7059 89
imp 7056 7060
imp 208 7061
all 7062
imp 3699 89
= 0 203
imp 7065 89
all 7066
imp 7067 89
imp 7064 7068
ind 208
mp 3699 895 2119
intro 7071
dne 7072
intro 7073
mp 7069 7070 7074
= 203 203
spec 7058 1 895
refl 203
law 7078
mp 7076 7077 7079
intro 7080
intro 7081
intro 7082
gen 7083
mp 7063 7075 7084
mp 209 7055 7085
intro 7086
mp 196 6862 895
spec 120 1 895
spec 119 5 7089
subst 439 5 1 895 1704
mp 960 7090 7091
mp 214 7088 7092
mp 6859 6860 7093
intro 7094
intro 7095
gen 7096
gen 7097
mp 200 7087 7098
intro 7099
nz 1
law 7101
= 6823 4149
+ 1 6
= 7104 5266
= 6 0
imp 7105 7106
+ 1 178
= 7108 13
= 178 5
imp 7109 7110
all 7111
spec 46 203 895
spec 7112 0 7113
spec 7107 5 7114
= 6838 1
+ 178 5
= 7117 1
= 1 5218
refl 4149
law 7120
subst 7119 4149 5 4151 7121
subst 7118 5 4149 7122 895
+ 51 13
= 1 7117
+ 6617 5
= 7126 1
+ 51 18
= 7128 282
refl 1067
law 7130
subst 7129 8 13 5088 7131
+ 6617 1
+ 51 25
= 7133 7134
spec 1069 5 1070
spec 7135 1 7136
subst 7127 1067 7124 7132 7137
= 7117 13
refl 7
law 7140
subst 7139 6 1065 5230 7141
subst 7118 1066 7124 7138 7142
subst 7125 7 7124 7143 7141
+ 5 282
+ 17 1065
= 7146 1
+ 17 282
= 7148 7134
+ 122 8
+ 5 123
= 7150 7151
all 7152
spec 34 5 895
spec 7153 51 7154
spec 7149 1 7155
subst 7147 1067 7124 7132 7156
= 6838 25
subst 7158 203 282 5278 6843
subst 7116 7145 7124 7157 7159
subst 7116 7124 7 7144 7160
subst 7116 7 4149 7123 7161
mp 7103 7115 7162
mp 6825 7102 7163
mp 89 895 7164
intro 7165
gen 7166
mp 189 895 7167
intro 7168
dne 7169
intro 7170
gen 7171
mp 192 7100 7172
intro 7173
spec 3054 1 895
+ 377 5
= 7176 203
= 1 145
refl 25
law 7179
subst 7178 25 5 895 7180
subst 439 5 25 7181 1704
= 7176 1
+ 51 42
s 25
s 145
= 1 7186
= 7186 1
+ 42 51
+ 4613 51
= 7190 1
+ 1 6617
= 7145 1067
spec 34 1 895
spec 33 51 7194
spec 7193 17 7195
+ 1 5151
+ 5 5180
= 7198 8
spec 4649 51 4650
refl 7197
law 7201
subst 7199 5151 6617 7200 7202
+ 4613 1
= 7204 7151
spec 22 17 6626
spec 7205 51 7206
subst 7191 7197 7192 7203 7207
subst 7191 7192 7184 7196 7208
s 42
= 1 7190
+ 42 0
s 7212
+ 4613 0
s 7214
= 7215 203
add0 42
law 7217
refl 7213
law 7219
subst 7216 7212 42 7218 7220
addS 42 0
law 7222
subst 7191 7213 7210 7221 7223
refl 7189
law 7225
subst 7211 7189 7210 7224 7226
= 7186 203
refl 7185
law 7229
subst 7228 25 42 4651 7230
subst 7188 7210 7189 7227 7231
subst 7188 7189 7184 7209 7232
subst 7187 7185 7184 7233 7230
+ 6920 5
= 7235 1
+ 51 145
= 7237 282
refl 7134
law 7239
subst 7238 25 42 4651 7240
= 6921 6902
spec 1069 17 1070
spec 7242 1 7243
subst 7236 7134 7184 7241 7244
= 7176 13
= 377 1
= 1 5180
= 5180 1
= 6935 203
refl 5219
law 7251
subst 7250 5218 17 6968 7252
addS 17 0
law 7254
subst 7249 5219 178 7253 7255
refl 5151
law 7257
subst 7248 5151 178 7256 7258
subst 7247 5151 6617 7200 7259
refl 179
law 7261
subst 7246 178 6617 7260 7262
subst 7183 7133 7184 7245 7263
subst 7183 7184 7185 7234 7264
subst 7177 25 5 7182 7265
mp 180 7175 7266
intro 7267
mp 3056 895 7268
intro 7269
gen 7270
mp 117 895 7271
intro 7272
dne 7273
intro 7274
gen 7275
gen 7276
mp 186 7174 7277
intro 7278
spec 140 1 895
+ 123 5
= 7281 18
= 5158 123
= 4996 122
imp 7283 7284
+ 508 17
+ 7286 1
= 7287 8
= 7286 5
imp 7288 7289
all 7290
spec 40 123 895
spec 7291 17 7292
spec 7285 5 7293
+ 4996 17
= 7295 1
+ 1 4613
+ 143 5
= 1 7298
= 7298 1
+ 4915 5
= 7301 1
+ 5 4648
spec 7153 1 7154
spec 32 122 7304
+ 17 4996
= 7306 25
refl 7151
law 7308
subst 7307 123 4648 6708 7309
+ 4915 1
+ 17 138
= 7311 7312
= 169 7150
all 7314
spec 23 5 895
spec 7315 122 7316
spec 7313 1 7317
subst 7302 7151 7303 7310 7318
subst 7302 7303 7297 7305 7319
= 7298 13
refl 169
law 7322
subst 7321 145 4613 4940 7323
subst 7300 7204 7297 7320 7324
subst 7299 169 7297 7325 7323
+ 4648 5
+ 6616 17
= 7328 1
+ 1 145
+ 5 143
= 7331 8
refl 7330
law 7333
subst 7332 145 4613 4940 7334
+ 6616 1
= 7336 6761
spec 22 122 6626
spec 7337 5 7338
subst 7329 7330 7297 7335 7339
= 7295 42
refl 7281
law 7342
subst 7341 123 4648 6708 7343
subst 7296 7327 7297 7340 7344
subst 7296 7297 169 7326 7345
subst 7296 169 18 895 7346
mp 7282 7294 7347
mp 124 7280 7348
intro 7349
mp 142 895 7350
intro 7351
gen 7352
mp 172 895 7353
intro 7354
dne 7355
intro 7356
gen 7357
gen 7358
gen 7359
mp 177 7279 7360
intro 7361
+ 994 1
= 7363 156
imp 7364 89
all 7365
imp 7366 89
+ 1005 1
= 7368 994
imp 7369 89
all 7370
imp 7371 89
+ 926 544
+ 994 7373
= 7374 156
spec 7370 7373 895
+ 809 64
+ 1005 7377
= 7378 958
+ 790 17
= 1 7380
refl 1035
law 7382
subst 7381 1035 137 895 7383
subst 2582 137 1035 7384 3183
* 7380 5
+ 809 7386
+ 1005 7387
* 7380 1
= 7388 7389
= 1 4996
refl 123
law 7392
subst 7391 123 17 895 7393
subst 415 17 123 7394 3757
= 7388 1
+ 1081 1095
+ 64 7397
* 1035 123
* 7380 4996
= 1 7400
= 7400 1
* 1134 4648
+ 17 790
* 7404 6616
= 7405 1
+ 64 926
+ 1081 1045
+ 7407 7408
+ 1701 809
+ 4363 1431
+ 7410 7411
= 7412 1
+ 926 7408
+ 64 7414
+ 809 7411
+ 1701 7416
= 7417 6550
+ 4363 1
+ 809 7419
+ 4363 1104
= 7420 7421
spec 6735 1081 6736
spec 7422 1045 7423
refl 7415
law 7425
subst 7418 7414 7397 7424 7426
+ 7410 1
= 7428 6730
+ 814 5
+ 7430 1
+ 814 8
= 7431 7432
all 7433
spec 23 64 895
spec 7434 926 7435
spec 7429 7408 7436
subst 7413 7415 7398 7427 7437
* 5 4648
* 508 4648
+ 7439 7440
* 17 6616
* 790 6616
+ 7442 7443
= 7444 1
+ 7407 7440
+ 7410 7443
= 7447 7428
= 7443 1
+ 511 994
+ 1590 1005
= 7451 1
+ 1081 994
+ 4363 1005
= 7454 7419
= 2186 4251
spec 66 508 895
spec 7456 122 7457
refl 7453
law 7459
subst 7455 994 1045 7458 7460
+ 1 1005
= 7451 7462
spec 7456 1 7457
refl 7450
law 7465
subst 7463 511 1081 7464 7466
subst 7452 7453 7408 7461 7467
* 790 8
+ 1590 2186
= 7469 7470
spec 6159 1 6160
spec 7471 122 7472
subst 7449 7450 7408 7468 7473
refl 7446
law 7475
subst 7448 7440 7408 7474 7476
+ 1 7443
= 7444 7478
= 7442 1
+ 59 926
+ 69 809
+ 1 809
= 7482 7483
= 70 956
spec 66 5 895
spec 7485 1 7486
refl 7481
law 7488
subst 7484 59 64 7487 7489
* 122 8
+ 158 241
= 7491 7492
all 7493
spec 74 5 895
spec 7494 1 7495
spec 72 122 7496
subst 7480 7481 7407 7490 7497
refl 7441
law 7499
subst 7479 7439 7407 7498 7500
subst 7445 7446 7409 7477 7501
* 7404 1
+ 70 2186
= 7503 7504
* 145 1
+ 241 59
= 7506 7507
all 7508
spec 80 5 895
spec 7509 508 7510
spec 7505 4648 7511
subst 7406 7441 7409 7502 7512
subst 7406 7409 7398 7438 7513
* 1134 123
* 7404 4996
= 7516 7503
refl 7515
law 7518
subst 7517 123 4648 6708 7519
* 1 4996
= 7400 7521
spec 4720 5 4721
refl 7399
law 7524
subst 7522 1035 1134 7523 7525
subst 7402 7515 7403 7520 7526
subst 7402 7403 7398 7514 7527
subst 7401 7399 7398 7528 7525
+ 1081 926
+ 64 7530
+ 1045 7531
+ 4363 809
+ 1701 7533
+ 1431 7534
= 7535 1
+ 1045 7530
+ 64 7537
+ 1431 7533
+ 1701 7539
= 7540 6550
= 7539 1
+ 1081 1051
+ 1431 809
+ 4363 7544
= 7545 7419
+ 1431 1
+ 1 1431
= 7547 7548
spec 15 1045 895
spec 7549 926 7550
refl 7543
law 7552
subst 7546 1051 1095 7551 7553
+ 1431 7419
+ 4363 7547
= 7555 7556
+ 1540 8
+ 1540 1
+ 5 7559
= 7558 7560
all 7561
spec 34 1045 895
spec 7562 1081 7563
spec 7557 926 7564
subst 7542 7543 7397 7554 7565
refl 7538
law 7567
subst 7541 7537 7397 7566 7568
+ 1431 6550
+ 1701 7547
= 7570 7571
spec 7562 64 7563
spec 7572 7530 7573
subst 7536 7538 7398 7569 7574
* 1035 1
+ 926 7576
+ 1045 7577
+ 1431 7387
= 7579 7547
= 7387 1
+ 64 1081
+ 926 7582
+ 1701 4363
+ 809 7584
= 7585 1
+ 926 1081
+ 64 7587
+ 809 4363
+ 1701 7589
= 7590 6550
= 1104 7483
spec 15 926 895
spec 7592 1081 7593
refl 7588
law 7595
subst 7591 7587 7530 7594 7596
spec 6731 1081 6737
subst 7586 7588 7531 7597 7598
= 7387 1104
= 7386 1
* 7404 5
= 7602 1
+ 69 1590
= 7604 1
+ 64 511
+ 1701 1590
= 7607 6550
refl 7606
law 7609
subst 7608 511 1081 7464 7610
= 7604 6128
refl 1144
law 7613
subst 7612 59 64 7487 7614
subst 7605 7606 7582 7611 7615
spec 7505 1 7511
subst 7603 1144 7582 7616 7617
= 7386 64
refl 7576
law 7620
subst 7619 1035 1134 7523 7621
subst 7601 1143 7582 7618 7622
refl 7577
law 7624
subst 7600 7576 7582 7623 7625
subst 7581 7583 7531 7599 7626
refl 7578
law 7628
subst 7580 7577 7531 7627 7629
+ 1 7387
= 7388 7631
+ 994 7577
refl 7633
law 7634
subst 7632 994 1045 7458 7635
subst 7396 7578 7532 7630 7636
subst 7396 7532 7398 7575 7637
subst 7396 7398 7399 7529 7638
subst 7390 123 17 7395 7639
subst 7379 1035 137 7385 7640
mp 7375 7376 7641
intro 7642
mp 7372 895 7643
intro 7644
gen 7645
mp 126 895 7646
intro 7647
dne 7648
mp 7367 895 7649
intro 7650
gen 7651
mp 141 895 7652
intro 7653
dne 7654
intro 7655
intro 7656
gen 7657
gen 7658
gen 7659
gen 7660
mp 168 7362 7661
intro 7662
+ 508 122
+ 7664 1
= 7665 143
imp 7666 89
all 7667
imp 7668 89
+ 790 137
+ 7670 1
= 7671 7664
imp 7672 89
all 7673
imp 7674 89
+ 7664 8
= 7676 143
spec 7673 8 895
+ 7670 18
= 7679 4648
+ 7380 1
= 7679 7681
= 7679 1
+ 122 508
+ 5 7684
+ 1 7685
+ 1035 123
+ 7380 4996
= 1 7688
= 7688 1
+ 1134 4648
+ 7404 6616
= 7692 1
+ 1 7684
+ 5 7694
spec 32 7684 7304
+ 508 4648
+ 5 7697
+ 790 6616
+ 17 7699
= 7700 25
= 7699 1
+ 1 7664
+ 5 7670
= 7704 8
spec 4720 122 4721
refl 7703
law 7707
subst 7705 7664 7684 7706 7708
+ 1425 8
+ 5 4849
= 7710 7711
all 7712
spec 34 508 895
spec 7713 1 7714
spec 4604 122 7715
subst 7702 7703 7694 7709 7716
refl 7698
law 7718
subst 7701 7697 7694 7717 7719
+ 7404 1
+ 17 967
= 7721 7722
spec 7315 508 7316
spec 7723 4648 7724
subst 7693 7698 7695 7720 7725
subst 7693 7695 7686 7696 7726
+ 1134 123
+ 7404 4996
= 7729 7721
refl 7728
law 7731
subst 7730 123 4648 6708 7732
+ 1 4996
= 7688 7734
refl 7687
law 7736
subst 7735 1035 1134 7523 7737
subst 7690 7728 7691 7733 7738
subst 7690 7691 7686 7727 7739
subst 7689 7687 7686 7740 7737
+ 7684 13
+ 137 790
+ 7743 5072
= 7744 1
+ 1 1134
+ 122 7746
+ 5 7404
+ 137 7748
= 7749 1
+ 122 1134
+ 1 7751
+ 137 7404
+ 5 7753
= 7754 8
+ 137 25
= 7756 7312
spec 6766 5 6767
spec 7757 508 7758
refl 7752
law 7760
subst 7755 7751 7685 7759 7761
spec 6762 1134 6768
subst 7750 7752 7686 7762 7763
+ 508 13
+ 122 7765
+ 790 5072
+ 137 7767
= 7768 138
= 7767 1
+ 1 1035
+ 5 7380
= 7772 8
refl 7771
law 7774
subst 7773 1035 1134 7523 7775
spec 4604 5 7715
subst 7770 7771 7746 7776 7777
refl 7766
law 7779
subst 7769 7765 7746 7778 7780
+ 7743 1
+ 137 967
= 7782 7783
= 5883 6763
all 7785
spec 23 122 895
spec 7786 508 7787
spec 7784 13 7788
subst 7745 7766 7747 7781 7789
subst 7745 7747 7686 7764 7790
+ 7684 8
+ 7743 18
= 7793 7782
refl 7792
law 7795
subst 7794 8 13 5088 7796
+ 1 18
= 7679 7798
refl 7676
law 7800
subst 7799 7664 7684 7706 7801
subst 7683 7792 7742 7797 7802
subst 7683 7742 7686 7791 7803
subst 7683 7686 7687 7741 7804
subst 7682 123 17 7395 7805
subst 7680 1035 137 7385 7806
mp 7677 7678 7807
intro 7808
mp 7675 895 7809
intro 7810
gen 7811
mp 126 895 7812
intro 7813
dne 7814
mp 7669 895 7815
intro 7816
gen 7817
mp 141 895 7818
intro 7819
dne 7820
intro 7821
intro 7822
gen 7823
gen 7824
gen 7825
gen 7826
mp 155 7663 7827
intro 7828
= 6760 17
spec 3045 8 895
+ 508 18
= 7832 1
= 7832 13
= 1 7286
refl 4996
law 7836
subst 7835 4996 122 895 7837
subst 1166 122 4996 7838 1179
+ 1 6616
+ 7286 5
= 1 7841
= 7841 1
+ 17 508
+ 7844 5
= 7845 1
+ 5 1132
spec 32 137 7304
+ 17 1035
= 7849 25
refl 6761
law 7851
subst 7850 138 1132 1154 7852
+ 7844 1
+ 17 862
= 7854 7855
spec 7315 137 7316
spec 7856 1 7857
subst 7846 6761 7847 7853 7858
subst 7846 7847 7840 7848 7859
= 7841 13
spec 1152 5 1153
refl 5158
law 7863
subst 7861 4996 6616 7862 7864
subst 7843 7336 7840 7860 7865
subst 7842 5158 7840 7866 7864
+ 137 13
+ 508 5072
= 7869 1
+ 5 7286
= 7871 8
refl 7734
law 7873
subst 7872 4996 6616 7862 7874
spec 4605 1 4606
spec 6765 5 7876
subst 7870 7734 7840 7875 7877
= 7832 862
refl 6760
law 7880
subst 7879 8 13 5088 7881
subst 7833 7868 7840 7878 7882
subst 7833 7840 5158 7867 7883
subst 7834 4996 122 7839 7884
subst 7833 123 17 7395 7885
mp 7830 7831 7886
intro 7887
mp 3047 895 7888
intro 7889
gen 7890
mp 126 895 7891
intro 7892
dne 7893
mp 5166 895 7894
intro 7895
gen 7896
mp 126 895 7897
intro 7898
dne 7899
intro 7900
intro 7901
gen 7902
gen 7903
gen 7904
mp 136 7829 7905
intro 7906
spec 116 0 895
= 5218 1
subst 7909 5 1 895 4151
mp 5755 7908 7910
intro 7911
intro 7912
gen 7913
gen 7914
mp 121 7907 7915
intro 7916
spec 110 1 895
mp 3 7918 2720
intro 7919
gen 7920
mp 113 7917 7921
intro 7922
= 5266 1
spec 105 0 895
mp 7924 7925 5270
intro 7926
gen 7927
mp 108 7923 7928
intro 7929
* 1 0
= 7931 0
spec 100 0 895
mul0 1
law 7934
mp 7932 7933 7935
intro 7936
gen 7937
mp 103 7930 7938
intro 7939
spec 95 1 895
spec 56 1 895
mp 56 7941 7942
intro 7943
gen 7944
mp 98 7940 7945
intro 7946
spec 90 51 895
mp 53 7948 6680
intro 7949
gen 7950
mp 93 7947 7951
intro 7952
* 69 203
* 17 231
= 7954 7955
imp 84 7956
all 7957
* 59 0
* 5 7931
= 7959 7960
ind 84
* 69 0
= 7963 1
= 2498 70
= 1 3701
refl 7931
law 7967
subst 7966 7931 0 7935 7968
refl 3701
law 7970
subst 7965 0 7931 7969 7971
= 1 2498
mul0 5
law 7974
subst 7973 3701 0 7975 7971
subst 2110 3701 7960 7972 7976
mul0 59
law 7978
subst 7964 0 7960 7977 7979
mp 7961 7962 7980
* 336 6
= 7982 1
+ 82 69
* 336 5
+ 7985 336
= 7986 1
+ 83 69
* 122 69
+ 7989 336
= 7990 1
+ 59 5
* 17 7992
+ 69 17
* 122 7994
= 7995 241
= 1 6590
mulS 5 1
law 7998
refl 231
law 8000
subst 7997 231 7992 7999 8001
refl 7993
law 8003
subst 7996 7992 231 8002 8004
= 1 7995
* 122 400
+ 7989 241
= 8007 8008
* 137 8
+ 542 544
= 8010 8011
all 8012
spec 74 17 895
spec 8013 59 8014
spec 8009 5 8015
subst 8006 7993 7988 8016 8004
subst 7991 7993 7955 8005 8017
+ 1 336
= 7986 8019
refl 7984
law 8021
subst 8020 82 83 895 8022
subst 7987 7988 7955 8018 8023
mulS 69 1
law 8025
subst 7983 7984 7955 8024 8026
intro 8027
gen 8028
mp 7958 7981 8029
gen 8030
gen 8031
mp 87 7953 8032
intro 8033
* 5844 5
= 8035 1
* 1 18
* 5 5844
= 8038 1
+ 956 64
+ 926 1701
= 8041 1
+ 70 64
+ 158 1701
= 8044 2458
spec 66 1 895
spec 65 5 8046
refl 8043
law 8048
subst 8045 64 59 8047 8049
= 8041 6678
spec 65 17 8046
refl 8040
law 8053
subst 8051 956 70 8052 8054
subst 8042 8043 77 8050 8055
* 5 123
+ 926 59
= 8057 8058
spec 73 17 6687
spec 8059 5 8060
subst 8039 8040 77 8056 8061
* 5844 1
* 1 5844
= 8063 8064
spec 66 18 895
spec 8065 1 8066
subst 8036 8037 77 8062 8067
gen 8068
gen 8069
gen 8070
mp 81 8034 8071
intro 8072
* 17 6823
+ 69 230
= 8074 8075
imp 72 8076
all 8077
* 5 5266
+ 59 3701
= 8079 8080
ind 72
* 17 4149
= 8083 1
= 69 1
+ 59 0
+ 69 0
= 8087 400
refl 8086
law 8089
subst 8088 0 3701 7976 8090
= 1 8087
add0 59
law 8093
subst 8092 8086 59 8094 8090
subst 8085 8086 8080 8091 8095
= 8083 70
refl 8079
law 8098
subst 8097 5266 1 5270 8099
subst 8084 59 8080 8096 8100
mp 8081 8082 8101
* 122 6838
= 8103 1
* 17 9
* 122 6836
= 8106 1
+ 68 17
* 122 18
+ 8109 122
= 8110 1
+ 71 17
+ 336 158
+ 8113 122
= 8114 1
+ 70 17
+ 69 8116
+ 158 122
+ 336 8118
= 8119 611
mulS 17 1
law 8121
subst 6505 230 8116 8122 6507
refl 8117
law 8124
subst 8120 8116 230 8123 8125
+ 8113 1
+ 336 2458
= 8127 8128
+ 2780 1
+ 668 8
= 8130 8131
all 8132
spec 23 69 895
spec 8133 70 8134
spec 8129 17 8135
subst 8115 8117 8075 8126 8136
= 8110 4648
refl 8108
law 8139
subst 8138 68 71 895 8140
subst 8111 8112 8075 8137 8141
mulS 17 8
law 8143
subst 8107 8108 8075 8142 8144
= 8103 241
refl 8074
law 8147
subst 8146 6823 9 6841 8148
subst 8104 8105 8075 8145 8149
intro 8150
gen 8151
mp 8078 8102 8152
gen 8153
gen 8154
mp 75 8073 8155
intro 8156
* 203 5
= 231 8158
imp 65 8159
all 8160
= 7931 48
ind 65
= 3701 1
subst 6276 48 0 6275 6278
subst 8164 0 48 8165 7935
mp 8162 8163 8166
= 6590 1
= 7994 1
+ 64 5
* 6 17
= 1 8171
spec 62 1 895
spec 61 5 8173
refl 8158
law 8175
subst 8172 8158 8170 8174 8176
= 7994 42
refl 7992
law 8179
subst 8178 59 64 895 8180
subst 8169 8170 8158 8177 8181
subst 8168 7992 8158 8182 7999
intro 8183
gen 8184
mp 8161 8167 8185
gen 8186
mp 67 8157 8187
intro 8188
* 6 203
+ 231 203
= 8190 8191
imp 61 8192
all 8193
+ 7931 0
= 5515 8195
ind 61
= 5519 1
+ 3701 0
= 1 8199
add0 7931
law 8201
refl 8195
law 8203
subst 8200 8195 7931 8202 8204
subst 2110 7931 8195 8205 7969
subst 8198 0 8195 8206 5523
mp 8196 8197 8207
* 178 6
= 8209 1
+ 3069 178
= 8211 1
+ 60 6
+ 69 5
+ 8214 178
= 8215 1
+ 60 5
s 8217
+ 8214 17
s 8219
= 8220 1
+ 7992 1
s 8222
+ 7994 5
s 8224
= 8225 1
+ 7992 203
+ 7994 6
= 8228 7104
refl 8227
law 8230
subst 8229 7992 231 8002 8231
= 1 8228
addS 7992 1
law 8234
subst 8233 8227 8223 8235 8231
subst 8226 8227 8191 8232 8236
= 8220 203
+ 8214 1
+ 400 5
= 8239 8240
+ 2711 1
+ 611 5
= 8242 8243
all 8244
spec 29 59 895
spec 8245 1 8246
spec 8241 5 8247
refl 8218
law 8249
subst 8238 8217 8222 8248 8250
subst 8221 8223 8191 8237 8251
addS 60 5
law 8253
subst 8216 8218 8191 8252 8254
= 8211 7108
subst 8256 58 60 895 5650
subst 8212 8213 8191 8255 8257
mulS 6 1
law 8259
subst 8210 5648 8191 8258 8260
intro 8261
gen 8262
mp 8194 8208 8263
gen 8264
mp 63 8189 8265
intro 8266
* 51 203
= 8268 203
imp 56 8269
all 8270
* 51 0
= 8272 0
ind 56
mul0 51
law 8275
mp 8273 8274 8276
* 51 6
= 8278 1
+ 55 51
* 51 5
+ 8281 51
= 8282 1
+ 55 0
s 8284
+ 8281 0
s 8286
= 8287 1
s 55
s 8281
= 8290 203
refl 8289
law 8292
subst 8291 55 1 895 8293
= 8287 203
add0 55
law 8296
refl 8285
law 8298
subst 8295 8284 55 8297 8299
subst 8288 8289 203 8294 8300
addS 55 0
law 8302
subst 8283 8285 203 8301 8303
mulS 51 1
law 8305
subst 8279 8280 203 8304 8306
intro 8307
gen 8308
mp 8271 8277 8309
mp 57 8267 8310
intro 8311
= 6373 1
+ 7931 1
+ 3701 5
= 8315 1
= 8315 13
refl 8314
law 8318
subst 8317 7931 0 7935 8319
subst 8316 2 1 2720 8320
mulS 1 0
law 8322
subst 8313 8314 1 8321 8323
gen 8324
mp 54 8312 8325
intro 8326
* 0 203
= 8328 0
imp 49 8329
all 8330
* 0 0
= 8332 0
ind 49
mul0 0
law 8335
mp 8333 8334 8336
* 0 6
= 8338 1
+ 48 0
+ 2723 0
= 8341 1
add0 48
law 8343
subst 8342 48 0 895 8344
mulS 0 1
law 8346
subst 8339 8340 0 8345 8347
intro 8348
gen 8349
mp 8331 8337 8350
mp 50 8327 8351
intro 8352
= 123 25
imp 8354 6514
= 138 8
imp 8356 2799
all 8357
spec 40 17 895
spec 8358 5 8359
spec 8355 1 8360
= 145 1
= 4613 1
spec 14 5 5260
subst 8363 13 8 8364 895
subst 8362 42 8 8365 4651
mp 36 8361 8366
intro 8367
gen 8368
gen 8369
gen 8370
mp 47 8353 8371
intro 8372
+ 17 203
= 8374 6823
imp 8375 37
imp 38 8376
all 8377
= 4149 5266
imp 8379 114
ind 38
subst 7909 5266 1 5270 895
subst 684 4149 1 8382 7122
intro 8383
mp 8380 8381 8384
= 7185 9
inj 25 8
law 8387
+ 122 6
= 8389 1
subst 8390 6823 9 6841 895
= 1 8389
addS 17 1
law 8393
refl 8374
law 8395
subst 8392 8374 7185 8394 8396
subst 7188 8374 9 8391 8397
mp 8386 8388 8398
mp 36 895 8399
intro 8400
intro 8401
gen 8402
mp 8378 8385 8403
gen 8404
gen 8405
mp 41 8373 8406
intro 8407
+ 122 18
= 8409 1
+ 5844 5
= 8411 1
+ 5072 1
+ 5933 1
+ 17 123
= 8414 8415
spec 7315 17 7316
spec 8416 1 8417
= 8411 13
spec 4649 5 4650
refl 19
law 8421
subst 8419 18 5072 8420 8422
subst 8412 8413 31 8418 8423
= 1 8411
+ 5844 1
+ 122 25
= 8426 8427
= 5158 6760
all 8429
spec 23 17 895
spec 8430 5 8431
spec 8428 1 8432
subst 8425 19 20 8433 8422
subst 8410 19 31 8424 8434
gen 8435
gen 8436
gen 8437
mp 35 8408 8438
intro 8439
+ 17 13
+ 145 17
= 1 8442
spec 8430 1 8431
spec 7314 5 8444
refl 26
law 8446
subst 8443 26 8441 8445 8447
= 8409 123
refl 20
law 8450
subst 8449 8 13 5088 8451
subst 8410 8441 26 8448 8452
subst 8412 20 26 8453 8433
gen 8454
gen 8455
gen 8456
mp 30 8440 8457
intro 8458
+ 18 203
+ 17 6823
= 8460 8461
imp 21 8462
all 8463
+ 8 0
+ 5 5266
= 8465 8466
ind 21
+ 18 0
= 8469 1
= 18 25
= 1 4149
refl 5266
law 8473
subst 8472 5266 1 5270 8474
refl 8
law 8476
subst 8471 1 5266 8475 8477
add0 8
law 8479
subst 8470 8 8466 8478 8480
mp 8467 8468 8481
+ 5844 6
= 8483 1
s 19
s 8411
= 8486 1
s 20
s 8409
= 8489 1
+ 17 9
+ 122 6836
= 8492 123
refl 8491
law 8494
subst 8493 9 6823 6844 8495
= 1 8492
addS 17 8
law 8498
subst 8497 8491 8488 8499 8495
subst 8490 8491 8461 8496 8500
= 8486 203
refl 8485
law 8503
subst 8502 19 20 895 8504
subst 8487 8488 8461 8501 8505
addS 18 1
law 8507
subst 8484 8485 8461 8506 8508
intro 8509
gen 8510
mp 8464 8482 8511
gen 8512
gen 8513
mp 24 8459 8514
intro 8515
+ 203 5
= 6823 8517
imp 14 8518
all 8519
= 5266 2
ind 14
= 1 5873
refl 2
law 8524
subst 8523 2 1 2720 8525
subst 5755 1 2 8526 5270
mp 8521 8522 8527
s 13
+ 6 17
= 1 8530
spec 11 1 895
spec 10 5 8532
refl 8517
law 8534
subst 8531 8517 8529 8533 8535
= 6836 203
refl 9
law 8538
subst 8537 8 13 895 8539
subst 6837 8529 8517 8536 8540
subst 7116 9 8517 8541 6841
intro 8542
gen 8543
mp 8520 8528 8544
gen 8545
mp 16 8516 8546
intro 8547
+ 6 203
s 6823
= 8549 8550
imp 10 8551
all 8552
+ 203 0
= 8554 5267
ind 10
+ 6 0
= 8557 1
subst 7057 1 5266 8475 7079
add0 203
law 8560
subst 8558 203 5267 8559 8561
mp 8555 8556 8562
+ 178 6
= 8564 1
s 7
s 7117
= 8567 1
s 9
s 6836
= 8570 203
refl 8569
law 8572
subst 8571 9 6823 6844 8573
= 8567 203
refl 8566
law 8576
subst 8575 7 9 895 8577
subst 8568 8569 8550 8574 8578
addS 6 1
law 8580
subst 8565 8566 8550 8579 8581
intro 8582
gen 8583
mp 8553 8563 8584
gen 8585
mp 12 8548 8586
intro 8587
+ 0 203
= 8589 203
imp 3 8590
all 8591
+ 0 0
= 8593 0
ind 3
add0 0
law 8596
mp 8594 8595 8597
+ 0 6
= 8599 1
s 2
s 5873
= 8602 203
refl 8601
law 8604
subst 8603 2 1 895 8605
addS 0 1
law 8607
subst 8600 8601 203 8606 8608
intro 8609
gen 8610
mp 8592 8598 8611
mp 4 8588 8612"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 17
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 17 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = ((n0 * n2) + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = ((n1 * n2) + (Nat.succ 0))) → False)) → False) → (n3 = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = 0))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = ((n0 * n2) + (Nat.succ 0)))) → ((∃ n4 : Nat, ((n3 * n4) = ((n1 * n2) + (Nat.succ 0)))) → (n3 = (Nat.succ 0))))))))) :=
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
