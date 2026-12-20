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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
v n3
= 11 26
imp 27 7
all 28
imp 29 7
= 11 1
imp 31 7
all 32
imp 33 7
imp 16 34
imp 30 35
imp 25 36
all 37
imp 16 17
imp 30 39
all 40
imp 38 41
all 42
all 43"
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
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
imp 188 123
all 231
all 232
s 51
+ 234 1
= 235 5
imp 236 89
all 237
imp 238 89
= 59 17
imp 240 89
all 241
imp 242 89
= 1 51
imp 244 89
= 1 5
imp 245 246
imp 243 247
all 248
imp 249 89
imp 239 250
imp 251 89
imp 252 89
imp 246 89
imp 254 89
imp 245 255
imp 256 89
imp 257 89
imp 243 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 253 263
imp 239 264
all 265
= 48 5
imp 267 89
all 268
imp 269 89
imp 270 206
all 271
= 70 5
imp 273 89
all 274
imp 275 89
= 5 0
imp 277 89
imp 207 278
imp 276 279
all 280
all 281
+ 51 1
= 283 5
imp 284 89
all 285
imp 286 89
= 25 69
imp 288 89
all 289
imp 290 89
imp 287 291
all 292
all 293
imp 207 123
imp 276 295
all 296
all 297
= 7 17
imp 299 89
all 300
imp 301 89
imp 302 89
imp 239 303
imp 304 89
imp 305 89
imp 243 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 253 311
imp 239 312
all 313
* 127 1
= 315 17
imp 316 89
all 317
imp 318 89
= 315 5
imp 320 89
all 321
imp 322 89
imp 276 323
imp 319 324
all 325
all 326
all 327
* 0 0
+ 329 1
= 330 0
imp 331 89
all 332
imp 333 89
* 51 51
= 283 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 215 302
all 343
all 344
imp 201 89
imp 346 219
all 347
all 348
* 5 5
s 350
+ 351 1
* 6 6
= 352 353
imp 354 89
all 355
imp 356 89
all 357
+ 350 1
= 359 350
imp 360 89
all 361
imp 362 89
imp 357 89
imp 363 364
imp 365 89
all 366
= 359 17
imp 368 89
all 369
imp 370 89
= 184 353
imp 372 89
all 373
imp 374 89
imp 375 89
imp 371 376
imp 377 89
s 127
= 359 379
imp 380 89
all 381
imp 382 89
s 379
+ 384 1
= 385 353
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 378 395
all 396
all 397
imp 378 89
all 399
imp 400 89
all 401
= 5 51
imp 403 89
imp 202 253
imp 404 405
imp 276 406
all 407
all 408
= 235 17
imp 410 89
all 411
imp 412 89
imp 201 253
imp 413 414
imp 276 415
all 416
all 417
s 142
+ 419 1
= 420 127
imp 421 89
all 422
imp 423 89
= 283 17
imp 425 89
all 426
imp 427 89
s 161
+ 429 1
= 430 163
imp 431 89
all 432
imp 433 89
imp 123 434
imp 428 435
imp 424 436
all 437
all 438
all 439
all 440
= 7 350
imp 442 89
all 443
imp 444 89
imp 239 445
all 446
imp 378 302
imp 413 448
all 449
all 450
all 448
imp 239 452
all 453
* 17 17
+ 455 1
= 456 127
imp 457 89
all 458
imp 459 89
= 359 127
imp 461 89
all 462
imp 463 89
+ 379 1
= 465 353
imp 466 89
all 467
imp 468 89
imp 469 89
imp 464 470
imp 471 89
imp 472 123
imp 460 473
all 474
all 475
all 476
all 473
imp 243 89
imp 478 479
imp 239 480
all 481
imp 482 89
imp 239 483
imp 484 89
imp 252 485
imp 485 252
imp 487 89
imp 486 488
imp 489 89
all 490
= 59 127
imp 492 89
all 493
imp 494 89
imp 495 89
imp 219 496
imp 239 497
all 498
= 1 17
imp 245 500
imp 495 501
all 502
imp 503 89
imp 413 504
imp 505 89
imp 499 506
imp 375 507
imp 413 508
all 509
all 510
= 235 234
imp 512 89
all 513
imp 514 89
= 59 234
imp 516 89
all 517
imp 518 89
= 1 234
imp 245 520
imp 519 521
all 522
imp 523 89
imp 515 524
imp 525 89
imp 252 479
imp 527 89
imp 528 89
all 529
imp 530 89
imp 245 531
all 532
imp 495 479
imp 252 534
all 535
imp 243 244
imp 495 537
all 538
imp 536 539
all 540
all 541
imp 243 119
imp 276 543
all 544
all 545
= 59 51
imp 547 89
all 548
imp 549 89
imp 550 244
all 551
imp 550 89
imp 252 553
all 554
= 59 142
imp 556 89
all 557
imp 558 89
imp 559 479
imp 252 560
all 561
imp 559 537
all 563
imp 562 564
hyp
spec 541 5 566
spec 565 1 567
spec 554 1 566
mp 252 569 566
imp 495 550
imp 559 571
imp 252 572
spec 573 1 566
mp 252 574 566
mp 495 575 566
mp 243 576 566
mp 550 570 577
intro 578
intro 579
intro 580
gen 581
mp 536 568 582
intro 583
gen 584
gen 585
intro 586
= 51 1
imp 588 89
imp 239 589
spec 204 51 566
spec 590 1 591
mp 239 566 566
intro 593
intro 594
mp 251 566 595
intro 596
dne 597
mp 239 592 598
refl 1
law 600
subst 246 1 51 566 601
mp 588 599 602
intro 603
spec 551 1 566
mp 550 605 566
mp 244 604 606
intro 607
intro 608
gen 609
mp 555 587 610
intro 611
spec 545 1 566
spec 544 51 613
mp 550 614 566
spec 97 1 566
mp 97 615 616
intro 617
gen 618
mp 552 612 619
intro 620
= 8 127
imp 622 89
all 623
imp 624 89
= 17 1
imp 625 626
imp 136 627
spec 229 5 566
spec 628 1 629
imp 207 136
imp 323 631
spec 297 5 566
spec 632 1 633
mp 276 634 566
mp 207 635 566
mp 123 630 636
spec 297 1 566
spec 296 5 638
mp 243 639 566
mp 278 640 566
mp 219 637 641
mp 119 566 642
intro 643
refl 5
law 645
subst 500 5 0 566 646
subst 119 0 5 647 566
intro 648
= 48 17
imp 650 89
all 651
imp 652 89
spec 271 5 566
subst 495 1 0 566 566
mp 653 654 655
mp 277 649 656
subst 246 1 5 657 601
mp 119 566 658
intro 659
mp 207 644 660
intro 661
dne 662
mp 119 566 663
intro 664
subst 246 1 0 566 601
subst 626 0 1 666 566
intro 667
spec 271 1 566
subst 243 5 0 566 566
mp 270 669 670
mp 206 668 671
mp 119 566 672
intro 673
mp 278 665 674
intro 675
dne 676
intro 677
intro 678
gen 679
gen 680
mp 546 621 681
intro 682
spec 532 1 566
mp 245 684 566
v n5
= 59 686
imp 687 89
all 688
imp 689 89
imp 559 89
imp 690 691
imp 252 692
spec 693 1 566
mp 252 694 566
= 70 142
imp 696 89
all 697
imp 698 89
= 70 127
imp 700 89
all 701
imp 702 89
imp 323 276
imp 703 704
spec 327 1 566
spec 326 5 706
spec 705 127 707
mp 243 708 566
mp 699 709 566
mp 559 695 710
spec 705 17 707
mp 243 712 566
mp 703 713 566
mp 495 711 714
intro 715
mp 243 566 566
intro 717
intro 718
mp 527 566 719
intro 720
dne 721
mp 243 716 722
intro 723
mp 252 566 566
intro 725
intro 726
mp 527 566 727
intro 728
dne 729
mp 252 724 730
intro 731
mp 528 732 566
mp 89 566 733
intro 734
gen 735
mp 530 685 736
intro 737
dne 738
intro 739
dne 740
intro 741
intro 742
gen 743
intro 744
gen 745
gen 746
mp 542 683 747
intro 748
imp 302 532
all 750
all 751
= 7 6
imp 753 89
all 754
imp 755 89
= 7 183
imp 757 89
all 758
imp 759 89
imp 760 532
spec 751 208 566
spec 761 1 762
spec 107 208 566
mp 756 763 764
gen 765
intro 766
all 761
imp 751 768
all 769
= 7 0
imp 771 89
all 772
imp 773 89
imp 774 532
all 775
ind 751
spec 196 1 566
= 184 0
imp 779 89
all 780
imp 781 89
imp 112 201
imp 782 783
= 465 17
imp 785 89
all 786
imp 787 89
= 465 5
imp 789 89
all 790
imp 791 89
imp 123 792
imp 788 793
all 794
spec 140 208 566
spec 795 0 796
spec 784 1 797
mp 774 798 566
spec 112 1 566
mp 112 799 800
mp 195 778 801
intro 802
dne 803
intro 804
gen 805
mp 776 777 806
spec 313 1 566
imp 589 239
imp 287 809
spec 225 51 566
spec 810 1 811
= 0 1
imp 813 89
imp 814 287
imp 112 815
spec 225 0 566
spec 816 1 817
mp 112 818 800
refl 0
law 820
subst 206 0 1 566 821
mp 206 566 822
intro 823
mp 814 819 824
mp 287 812 825
refl 51
law 827
subst 244 51 1 566 828
mp 244 566 829
intro 830
mp 589 826 831
mp 239 808 832
mp 253 833 566
imp 252 496
imp 835 89
imp 836 89
all 837
imp 838 89
= 7 127
imp 840 89
all 841
imp 842 89
imp 843 532
spec 844 1 566
mp 302 845 566
mp 239 592 566
mp 588 847 602
intro 848
mp 245 846 849
imp 252 691
imp 851 89
imp 852 89
all 853
imp 854 89
spec 853 1 566
mp 495 725 714
intro 857
mp 836 856 858
intro 859
intro 860
mp 243 861 722
intro 862
mp 252 863 730
intro 864
mp 528 865 566
mp 855 566 866
intro 867
gen 868
mp 530 850 869
intro 870
dne 871
intro 872
mp 302 566 566
intro 874
intro 875
mp 304 566 876
intro 877
dne 878
mp 302 873 879
intro 880
mp 304 566 595
intro 882
dne 883
mp 239 881 884
intro 885
mp 305 566 566
intro 887
intro 888
mp 307 566 889
intro 890
dne 891
mp 305 886 892
intro 893
mp 307 566 719
intro 895
dne 896
mp 243 894 897
intro 898
mp 308 899 566
mp 839 566 900
intro 901
gen 902
mp 310 834 903
intro 904
dne 905
mp 531 566 906
intro 907
imp 92 89
imp 252 909
imp 910 89
spec 529 1 566
spec 92 1 566
mp 92 725 913
intro 914
mp 911 912 915
intro 916
mp 531 566 917
intro 918
mp 253 908 919
intro 920
dne 921
mp 531 566 922
intro 923
* 234 1
= 925 5
imp 926 89
all 927
imp 928 89
imp 929 89
imp 526 930
imp 931 89
spec 529 234 566
mp 526 566 566
spec 102 234 566
subst 929 0 1 666 935
mp 929 934 936
intro 937
mp 932 933 938
intro 939
mp 531 566 940
intro 941
mp 207 924 942
intro 943
dne 944
intro 945
intro 946
= 7 142
imp 948 89
all 949
imp 950 89
imp 951 532
spec 952 1 566
= 25 127
imp 954 89
all 955
imp 956 89
= 184 127
imp 958 89
all 959
imp 960 89
imp 136 201
imp 961 962
spec 795 5 796
spec 963 17 964
mp 302 965 566
= 184 379
imp 967 89
all 968
imp 969 89
= 465 6
imp 971 89
all 972
imp 973 89
imp 974 136
spec 232 5 566
spec 975 17 976
mp 970 977 566
mp 957 966 978
mp 843 953 979
intro 980
gen 981
mp 751 947 982
intro 983
gen 984
intro 985
gen 986
mp 770 807 987
mp 752 767 988
mp 533 749 989
intro 990
= 8 51
imp 992 89
all 993
imp 994 89
imp 519 89
imp 995 996
imp 239 997
all 998
s 234
+ 1000 1
* 234 234
= 1001 1002
imp 1003 89
all 1004
imp 1005 89
= 1001 353
imp 1007 89
all 1008
imp 1009 89
imp 219 996
imp 239 1011
all 1012
imp 1013 526
imp 1010 1014
imp 515 1015
spec 510 234 566
spec 1016 51 1017
+ 234 0
= 1019 234
spec 513 0 566
= 1019 1
+ 51 51
= 1 1023
= 1023 1
+ 51 0
s 1026
= 1027 208
add0 51
law 1029
refl 1027
law 1031
subst 1028 1026 51 1030 1032
addS 51 0
law 1034
subst 1025 1027 234 1033 1035
refl 1023
law 1037
subst 1024 1023 234 1036 1038
refl 234
law 1040
subst 520 234 1023 1039 1041
+ 1023 0
add0 1023
law 1044
+ 1 0
= 1019 1046
refl 1019
law 1048
subst 1047 234 1023 1039 1049
subst 1022 1043 1023 1045 1050
subst 1022 1023 234 1042 1051
mp 1020 1021 1052
intro 1053
mp 515 1018 1054
+ 1000 51
= 1056 1002
spec 1004 51 566
= 1056 1
+ 51 1023
+ 51 1060
= 1 1002
= 1002 1
* 1023 1023
= 1064 1
+ 1023 1023
+ 1023 1
+ 51 283
= 1067 1068
+ 51 5
+ 1070 1
+ 51 8
= 1071 1072
all 1073
spec 23 51 566
spec 1074 51 1075
spec 1069 1023 1076
* 51 1023
+ 1078 1078
= 1079 1
+ 1023 1078
= 1081 1067
= 1078 1
+ 335 335
= 1084 1
+ 51 335
= 1086 283
spec 56 51 566
refl 1086
law 1089
subst 1087 335 51 1088 1090
+ 1 335
= 1084 1092
refl 1084
law 1094
subst 1093 335 51 1088 1095
subst 1085 1086 1023 1091 1096
* 51 283
+ 335 55
= 1098 1099
* 51 8
* 51 5
+ 1102 55
= 1101 1103
all 1104
spec 74 51 566
spec 1105 51 1106
spec 1100 51 1107
subst 1083 1084 1023 1097 1108
refl 1081
law 1110
subst 1082 1078 1023 1109 1111
+ 1 1078
= 1079 1113
refl 1079
law 1115
subst 1114 1078 1023 1109 1116
subst 1080 1081 1066 1112 1117
* 1023 1
+ 55 55
= 1119 1120
* 1070 1
+ 55 59
= 1122 1123
all 1124
spec 80 51 566
spec 1125 51 1126
spec 1121 1023 1127
subst 1065 1079 1066 1118 1128
subst 1065 1066 1061 1077 1129
* 1023 234
= 1131 1119
refl 1131
law 1133
subst 1132 234 1023 1039 1134
* 1 234
= 1002 1136
refl 1002
law 1138
subst 1137 234 1023 1039 1139
subst 1063 1131 1064 1135 1140
subst 1063 1064 1061 1130 1141
subst 1062 1002 1061 1142 1139
+ 1060 51
= 1144 1
+ 1023 51
+ 51 1146
= 1147 283
spec 1069 51 1076
refl 1147
law 1150
subst 1148 1146 1060 1149 1151
+ 1060 1
+ 51 1067
= 1153 1154
spec 1074 1023 1075
spec 1155 51 1156
subst 1145 1147 1061 1152 1157
+ 1 51
= 1056 1159
= 1000 1
s 1023
= 1 1146
= 1146 1
s 1043
= 1165 208
refl 1165
law 1167
subst 1166 1043 1023 1045 1168
addS 1023 0
law 1170
subst 1164 1165 1162 1169 1171
refl 1146
law 1173
subst 1163 1146 1162 1172 1174
= 1000 208
refl 1000
law 1177
subst 1176 234 1023 1039 1178
subst 1161 1162 1146 1175 1179
subst 1161 1146 1060 1149 1180
refl 1056
law 1182
subst 1160 1000 1060 1181 1183
subst 1059 1144 1061 1158 1184
subst 1059 1061 1002 1143 1185
mp 1057 1058 1186
intro 1187
mp 1006 1055 1188
= 235 51
imp 1190 89
all 1191
imp 1192 89
spec 196 51 566
imp 123 239
imp 413 1195
all 1196
spec 140 234 566
spec 1197 1 1198
spec 1196 51 1199
mp 239 1200 566
mp 995 1201 566
mp 1193 1194 1202
intro 1203
intro 1204
intro 1205
gen 1206
mp 999 1189 1207
mp 526 991 1208
intro 1209
= 359 142
imp 1211 89
all 1212
imp 1213 89
= 420 353
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1214 1219
imp 1220 89
imp 1221 123
all 1222
imp 1223 496
imp 239 1224
all 1225
imp 1226 89
imp 413 1227
imp 1228 89
imp 506 1229
imp 1229 506
imp 1231 89
imp 1230 1232
spec 490 5 566
mp 1231 566 566
intro 1235
intro 1236
mp 1233 1234 1237
intro 1238
dne 1239
mp 413 566 566
imp 625 691
imp 239 1242
spec 1243 1 566
mp 239 1244 566
imp 792 89
imp 1246 625
spec 348 5 566
spec 1247 1 1248
imp 1221 89
all 1250
spec 401 17 566
= 420 142
imp 1253 89
all 1254
imp 1255 89
spec 196 127 566
* 379 379
+ 1258 1
= 1259 142
imp 1260 89
all 1261
imp 1262 89
= 420 1258
imp 1264 89
all 1265
imp 1266 89
s 686
+ 1268 1
* 419 419
= 1269 1270
imp 1271 89
all 1272
imp 1273 89
+ 1270 1
= 1275 5
imp 1276 89
all 1277
imp 1278 89
= 1269 5
imp 1280 89
all 1281
imp 1282 89
imp 1279 1283
imp 1274 1284
v n6
s 1286
+ 1287 1
= 1288 17
imp 1289 89
all 1290
imp 1291 89
= 1288 5
imp 1293 89
all 1294
imp 1295 89
imp 123 1296
imp 1292 1297
all 1298
* 183 183
spec 140 379 566
spec 1299 1300 1301
spec 1285 127 1302
mp 1267 1303 566
= 1259 350
imp 1305 89
all 1306
imp 1307 89
= 1275 455
imp 1309 89
all 1310
imp 1311 89
= 456 5
imp 1313 89
all 1314
imp 1315 89
imp 1316 1279
imp 1312 1317
* 1268 1268
+ 1319 1
= 1320 17
imp 1321 89
all 1322
imp 1323 89
= 1320 5
imp 1325 89
all 1326
imp 1327 89
imp 123 1328
imp 1324 1329
all 1330
* 1 1
spec 140 1300 566
spec 1331 1332 1333
spec 1318 127 1334
= 420 17
imp 1336 89
all 1337
imp 1338 89
= 420 5
imp 1340 89
all 1341
imp 1342 89
= 1275 69
imp 1344 89
all 1345
imp 1346 89
imp 1343 1347
imp 1339 1348
= 1269 127
imp 1350 89
all 1351
imp 1352 89
* 1268 17
+ 1354 1
= 1355 163
imp 1356 89
all 1357
imp 1358 89
imp 123 1359
imp 1353 1360
all 1361
= 1288 127
imp 1363 89
all 1364
imp 1365 89
* 1287 17
+ 1367 1
= 1368 163
imp 1369 89
all 1370
imp 1371 89
imp 123 1372
imp 1366 1373
all 1374
all 1375
spec 172 183 566
spec 1376 1 1377
spec 1362 183 1378
spec 1349 1 1379
imp 136 1343
imp 424 1381
= 1269 17
imp 1383 89
all 1384
imp 1385 89
imp 123 1283
imp 1386 1387
all 1388
spec 140 183 566
spec 1389 5 1390
spec 1382 1 1391
mp 788 1392 566
= 359 686
imp 1394 89
all 1395
imp 1396 89
= 1269 353
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1397 1402
imp 1403 89
imp 1404 136
spec 1405 1 566
mp 1221 1406 566
mp 123 1393 1407
mp 792 1380 1408
mp 792 1409 1408
mp 1308 1335 1410
mp 1214 566 566
intro 1412
intro 1413
mp 1220 566 1414
intro 1415
dne 1416
mp 1214 1411 1417
mp 1263 1304 1418
mp 1256 1257 1419
mp 89 566 1420
intro 1421
gen 1422
mp 1251 1252 1423
intro 1424
dne 1425
intro 1426
mp 346 1249 1427
mp 219 1245 1428
mp 495 1429 566
intro 1430
intro 1431
intro 1432
gen 1433
mp 1226 1241 1434
intro 1435
mp 1229 1240 1436
intro 1437
intro 1438
intro 1439
gen 1440
gen 1441
mp 511 1210 1442
intro 1443
mp 239 566 598
imp 472 89
all 1446
spec 401 5 566
= 235 127
imp 1449 89
all 1450
imp 1451 89
= 1 127
imp 245 1453
imp 559 1454
all 1455
imp 1456 89
imp 1452 1457
imp 1458 89
imp 792 253
imp 1452 1460
imp 323 1461
spec 417 5 566
spec 1462 17 1463
mp 703 1464 566
mp 413 1465 566
= 465 183
imp 1467 89
all 1468
imp 1469 89
imp 201 792
imp 1470 1471
imp 123 1343
imp 1339 1473
all 1474
spec 140 6 566
spec 1475 208 1476
spec 1472 17 1477
imp 136 974
spec 190 5 566
spec 1479 1 1480
imp 1221 136
spec 1482 1 566
mp 472 1483 566
mp 123 1481 1484
mp 188 1478 1485
imp 1221 951
spec 453 17 566
mp 1452 566 566
intro 1489
intro 1490
mp 1458 566 1491
intro 1492
dne 1493
mp 1452 1488 1494
spec 1487 1 1495
mp 472 1496 566
mp 843 1486 1497
mp 961 1466 1498
mp 1459 1499 566
mp 89 566 1500
intro 1501
gen 1502
mp 1447 1448 1503
intro 1504
dne 1505
intro 1506
intro 1507
intro 1508
gen 1509
mp 482 1445 1510
intro 1511
intro 1512
mp 486 566 1513
mp 239 808 566
mp 253 1515 566
imp 1404 123
all 1517
imp 1518 691
imp 239 1519
spec 1520 1 566
= 17 0
imp 1522 89
spec 281 1 566
spec 280 17 1524
= 64 17
spec 493 5 566
* 5 17
= 1528 1
= 1 69
* 1 17
= 70 1531
spec 66 5 566
spec 1532 1 1533
refl 59
law 1535
subst 1530 59 64 1534 1536
subst 1529 59 17 566 1537
mp 1526 1527 1538
intro 1539
mp 495 1525 1540
= 0 17
= 283 127
imp 1543 89
all 1544
imp 1545 89
imp 287 814
spec 204 0 566
spec 1547 17 1548
= 283 234
imp 1550 89
all 1551
imp 1552 89
imp 239 287
imp 1553 1554
imp 123 287
imp 428 1556
all 1557
spec 140 51 566
spec 1558 234 1559
spec 1555 17 1560
spec 117 51 566
mp 1553 1561 1562
mp 1452 1563 566
mp 1546 1549 1564
refl 17
law 1566
subst 1453 17 0 566 1567
mp 1542 1565 1568
intro 1569
mp 1523 1541 1570
mp 206 1571 822
intro 1572
mp 814 819 1573
mp 287 812 1574
= 5 17
imp 626 89
imp 792 1577
spec 204 5 566
spec 1578 17 1579
mp 961 1580 566
= 70 17
spec 53 5 566
subst 1582 51 1 602 1583
subst 1530 59 5 1584 1536
subst 626 59 17 566 1585
mp 1576 1581 1586
intro 1587
mp 244 1588 829
intro 1589
mp 589 1575 1590
mp 239 1521 1591
= 456 142
imp 1593 89
all 1594
imp 1595 89
* 127 127
+ 1597 1
= 1598 686
imp 1599 89
all 1600
imp 1601 89
imp 1602 1405
= 456 1286
imp 1604 89
all 1605
imp 1606 89
= 359 1286
imp 1608 89
all 1609
imp 1610 89
= 1288 353
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1611 1616
imp 1617 89
imp 1618 123
imp 1607 1619
all 1620
spec 476 127 566
spec 1621 5 1622
spec 1603 1 1623
* 127 17
+ 1625 1
= 1626 142
imp 1627 89
all 1628
imp 1629 89
= 456 1625
imp 1631 89
all 1632
imp 1633 89
* 142 127
= 1598 1635
imp 1636 89
all 1637
imp 1638 89
+ 1635 1
= 1640 5
imp 1641 89
all 1642
imp 1643 89
= 1598 5
imp 1645 89
all 1646
imp 1647 89
imp 1644 1648
imp 1639 1649
* 142 142
+ 1651 1
= 1652 17
imp 1653 89
all 1654
imp 1655 89
= 1652 5
imp 1657 89
all 1658
imp 1659 89
imp 123 1660
imp 1656 1661
all 1662
spec 140 350 566
spec 1663 69 1664
spec 1650 127 1665
= 25 17
imp 1667 89
all 1668
imp 1669 89
= 128 142
imp 1671 89
all 1672
imp 1673 89
* 142 5
= 1598 1675
imp 1676 89
all 1677
imp 1678 89
imp 136 1679
imp 1674 1680
= 143 686
imp 1682 89
all 1683
imp 1684 89
* 686 5
= 162 1686
imp 1687 89
all 1688
imp 1689 89
imp 123 1690
imp 1685 1691
all 1692
+ 686 1
= 1694 127
imp 1695 89
all 1696
imp 1697 89
* 686 17
+ 1699 1
= 1700 163
imp 1701 89
all 1702
imp 1703 89
imp 123 1704
imp 1698 1705
all 1706
all 1707
spec 172 5 566
spec 1708 17 1709
spec 1693 5 1710
spec 1681 5 1711
imp 132 89
= 143 5
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
= 8 142
imp 1719 89
all 1720
imp 1721 89
imp 1718 1722
spec 221 17 566
spec 1723 5 1724
mp 1713 1725 566
mp 957 1712 1726
spec 107 5 566
mp 1670 1727 1728
mp 1634 1666 1729
= 69 127
= 1625 1
imp 1732 1644
spec 125 69 566
spec 1733 127 1734
mp 1731 1735 566
mp 1630 1730 1736
mp 1596 1624 1737
mp 1221 1738 566
intro 1739
gen 1740
mp 1223 1592 1741
mp 495 1742 1540
mp 89 566 1743
intro 1744
all 1482
spec 1520 5 566
mp 413 1747 566
= 1598 142
imp 1749 89
all 1750
imp 1751 89
= 1652 686
imp 1753 89
all 1754
imp 1755 89
imp 1404 1717
imp 1756 1757
spec 1621 17 1622
spec 1758 1 1759
= 1598 1625
imp 1761 89
all 1762
imp 1763 89
= 1652 1635
imp 1765 89
all 1766
imp 1767 89
imp 1644 1660
imp 1768 1769
* 686 686
+ 1771 1
= 1772 17
imp 1773 89
all 1774
imp 1775 89
= 1772 5
imp 1777 89
all 1778
imp 1779 89
imp 123 1780
imp 1776 1781
all 1782
spec 140 455 566
spec 1783 69 1784
spec 1770 127 1785
= 128 127
imp 1787 89
all 1788
imp 1789 89
= 143 142
imp 1791 89
all 1792
imp 1793 89
= 1652 1675
imp 1795 89
all 1796
imp 1797 89
imp 1717 1798
imp 1794 1799
= 1694 686
imp 1801 89
all 1802
imp 1803 89
= 1700 1686
imp 1805 89
all 1806
imp 1807 89
imp 123 1808
imp 1804 1809
all 1810
+ 1286 1
= 1812 127
imp 1813 89
all 1814
imp 1815 89
* 1286 17
+ 1817 1
= 1818 163
imp 1819 89
all 1820
imp 1821 89
imp 123 1822
imp 1816 1823
all 1824
all 1825
spec 172 17 566
spec 1826 17 1827
spec 1811 17 1828
spec 1800 5 1829
spec 107 17 566
mp 1790 1830 1831
mp 132 1832 566
mp 1764 1786 1833
mp 1630 1834 1736
mp 1752 1760 1835
mp 1221 1836 566
intro 1837
gen 1838
mp 1746 1748 1839
mp 703 1840 566
mp 89 566 1841
intro 1842
mp 215 1745 1843
intro 1844
dne 1845
mp 89 566 1846
intro 1847
gen 1848
mp 242 566 1849
intro 1850
dne 1851
intro 1852
mp 302 1853 879
intro 1854
mp 239 1855 884
intro 1856
mp 305 1857 892
intro 1858
mp 243 1859 897
intro 1860
mp 308 1861 566
mp 89 566 1862
intro 1863
gen 1864
mp 310 1516 1865
intro 1866
dne 1867
intro 1868
dne 1869
intro 1870
mp 482 566 566
intro 1872
intro 1873
mp 484 566 1874
intro 1875
dne 1876
mp 482 1871 1877
intro 1878
mp 484 566 595
intro 1880
dne 1881
mp 239 1879 1882
intro 1883
mp 485 1884 566
intro 1885
mp 487 1514 1886
intro 1887
gen 1888
mp 491 1444 1889
intro 1890
spec 348 1 566
spec 347 5 1892
= 465 127
imp 1894 89
all 1895
imp 1896 89
spec 196 17 566
+ 353 1
= 1899 127
imp 1900 89
all 1901
imp 1902 89
= 420 1300
imp 1904 89
all 1905
imp 1906 89
+ 1300 1
= 1908 5
imp 1909 89
all 1910
imp 1911 89
imp 1912 1343
imp 1907 1913
* 208 208
spec 1389 1915 1390
spec 1914 17 1916
mp 469 566 566
intro 1918
intro 1919
mp 471 566 1920
intro 1921
dne 1922
mp 469 1917 1923
= 1899 455
imp 1925 89
all 1926
imp 1927 89
= 1908 1597
imp 1929 89
all 1930
imp 1931 89
imp 1648 1912
imp 1932 1933
= 1259 17
imp 1935 89
all 1936
imp 1937 89
= 1259 5
imp 1939 89
all 1940
imp 1941 89
imp 123 1942
imp 1938 1943
all 1944
spec 140 1915 566
spec 1945 350 1946
spec 1934 17 1947
= 1908 163
imp 1949 89
all 1950
imp 1951 89
imp 201 1952
imp 961 1953
= 465 142
imp 1955 89
all 1956
imp 1957 89
* 379 17
+ 1959 1
= 1960 1675
imp 1961 89
all 1962
imp 1963 89
imp 123 1964
imp 1958 1965
all 1966
* 419 17
+ 1968 1
= 1969 163
imp 1970 89
all 1971
imp 1972 89
imp 123 1973
imp 424 1974
all 1975
all 1976
spec 172 208 566
spec 1977 5 1978
spec 1967 208 1979
spec 1954 5 1980
mp 302 1981 566
mp 302 1982 566
mp 1928 1948 1983
mp 460 1984 566
mp 1903 1924 1985
mp 1897 1898 1986
intro 1987
mp 303 1893 1988
intro 1989
intro 1990
gen 1991
gen 1992
gen 1993
mp 477 1891 1994
intro 1995
imp 472 843
imp 1452 1997
spec 450 5 566
spec 1998 1 1999
mp 413 2000 566
mp 378 2001 566
intro 2002
gen 2003
intro 2004
gen 2005
mp 454 1996 2006
intro 2007
imp 136 89
imp 2009 843
spec 344 5 566
spec 2010 1 2011
= 184 17
imp 2013 89
all 2014
imp 2015 89
spec 196 5 566
= 456 17
imp 2018 89
all 2019
imp 2020 89
= 184 455
imp 2022 89
all 2023
imp 2024 89
= 465 1597
imp 2026 89
all 2027
imp 2028 89
imp 1648 792
imp 2029 2030
spec 1475 350 1476
spec 2031 5 2032
spec 446 5 566
mp 413 2034 566
mp 2025 2033 2035
= 456 350
imp 2037 89
all 2038
imp 2039 89
= 1598 455
imp 2041 89
all 2042
imp 2043 89
imp 1316 1648
imp 2044 2045
spec 1663 1332 1664
spec 2046 5 2047
= 1598 69
imp 2049 89
all 2050
imp 2051 89
imp 136 2052
imp 132 2053
spec 1708 1 1709
spec 170 5 2055
spec 2054 1 2056
mp 123 2057 566
mp 123 2058 566
mp 2040 2048 2059
mp 371 566 566
intro 2061
intro 2062
mp 377 566 2063
intro 2064
dne 2065
mp 371 2060 2066
mp 2021 2036 2067
mp 2016 2017 2068
intro 2069
mp 215 2012 2070
intro 2071
intro 2072
gen 2073
gen 2074
mp 451 2008 2075
intro 2076
s 1102
+ 2078 1
= 2079 350
imp 2080 89
all 2081
imp 2082 89
= 7 2078
imp 2084 89
all 2085
imp 2086 89
* 51 17
s 2088
= 184 2089
imp 2090 89
all 2091
imp 2092 89
+ 2089 1
= 2094 5
imp 2095 89
all 2096
imp 2097 89
imp 2098 201
imp 2093 2099
s 55
spec 795 2101 796
spec 2100 1332 2102
= 208 2101
= 6 1
imp 2105 201
spec 125 208 566
spec 2106 2101 2107
= 1 2078
= 2078 1
spec 15 1 566
spec 14 51 2111
+ 5 51
= 1 2113
= 2113 1
s 1046
+ 5 0
s 2117
= 2118 208
add0 1
law 2120
refl 2116
law 2122
subst 2119 1046 1 2121 2123
addS 1 0
law 2125
subst 2115 2116 208 2124 2126
refl 1159
law 2128
subst 2114 1159 208 2127 2129
= 2078 208
spec 56 1 566
refl 2101
law 2133
subst 2131 55 1 2132 2134
subst 2110 208 1159 2130 2135
subst 2110 1159 283 2112 2136
subst 2109 2101 283 2137 2134
subst 2105 1159 283 2112 2130
subst 2105 283 2101 2138 2139
mp 2104 2108 2140
mp 2087 2103 2141
= 2094 455
imp 2143 89
all 2144
imp 2145 89
imp 1316 2098
imp 2146 2147
* 51 127
s 2149
+ 2150 1
= 2151 17
imp 2152 89
all 2153
imp 2154 89
= 2151 5
imp 2156 89
all 2157
imp 2158 89
imp 123 2159
imp 2155 2160
all 2161
spec 140 2101 566
spec 2162 1332 2163
spec 2148 1332 2164
= 2094 69
imp 2166 89
all 2167
imp 2168 89
imp 123 2169
imp 428 2170
imp 413 2171
= 2094 163
imp 2173 89
all 2174
imp 2175 89
imp 123 2176
imp 428 2177
imp 1452 2178
all 2179
all 2180
spec 440 51 566
spec 2181 1 2182
spec 2180 1 2183
spec 2172 1 2184
mp 239 2185 566
spec 1555 1 1560
mp 1553 2187 1562
mp 239 2188 566
mp 287 2186 2189
spec 107 1 566
mp 107 2190 2191
mp 2083 2165 2192
= 1332 1332
= 350 1
imp 2195 1316
spec 125 1332 566
spec 2196 1332 2197
refl 1332
law 2199
mp 2194 2198 2200
mp 363 2193 2201
mp 2083 2142 2202
intro 2203
gen 2204
mp 447 2077 2205
intro 2206
= 430 1968
imp 2208 89
all 2209
imp 2210 89
* 686 127
s 2212
+ 2213 1
* 1268 127
= 2214 2215
imp 2216 89
all 2217
imp 2218 89
+ 2215 1
= 2220 5
imp 2221 89
all 2222
imp 2223 89
= 2214 5
imp 2225 89
all 2226
imp 2227 89
imp 2224 2228
imp 2219 2229
* 1286 142
s 2231
+ 2232 1
= 2233 17
imp 2234 89
all 2235
imp 2236 89
= 2233 5
imp 2238 89
all 2239
imp 2240 89
imp 123 2241
imp 2237 2242
all 2243
* 379 5
s 163
spec 140 2246 566
spec 2244 2245 2247
spec 2230 70 2248
+ 161 51
+ 2250 1
= 2251 1968
imp 2252 89
all 2253
imp 2254 89
= 430 2250
imp 2256 89
all 2257
imp 2258 89
+ 2212 51
= 2214 2260
imp 2261 89
all 2262
imp 2263 89
+ 2260 1
= 2265 5
imp 2266 89
all 2267
imp 2268 89
imp 2269 2228
imp 2264 2270
+ 163 51
spec 2244 2272 2247
spec 2271 2245 2273
= 2246 2272
= 429 1
imp 2276 2228
spec 125 2246 566
spec 2277 2272 2278
* 5 127
+ 51 2280
= 1 2250
= 2250 1
+ 2280 51
* 17 142
+ 2285 1
+ 1 2285
= 2286 2287
spec 15 2280 566
spec 2288 51 2289
= 2250 1159
* 142 1
* 1 142
= 2292 2293
spec 66 127 566
spec 2294 5 2295
refl 2272
law 2297
subst 2291 163 2280 2296 2298
subst 2283 2284 2281 2290 2299
subst 2282 2272 2281 2300 2298
s 2280
+ 2285 51
= 1 2303
= 2303 1
+ 2280 0
s 2306
+ 2285 0
s 2308
= 2309 208
add0 2280
law 2311
refl 2307
law 2313
subst 2310 2306 2280 2312 2314
addS 2280 0
law 2316
subst 2305 2307 2302 2315 2317
refl 2284
law 2319
subst 2304 2284 2302 2318 2320
= 429 208
refl 2246
law 2323
subst 2322 163 2280 2296 2324
subst 2276 2302 2284 2321 2325
subst 2276 2284 2281 2290 2326
subst 2276 2281 2272 2301 2327
mp 2275 2279 2328
mp 2259 2274 2329
+ 161 17
+ 2331 1
= 2332 1968
imp 2333 89
all 2334
imp 2335 89
= 2251 2331
imp 2337 89
all 2338
imp 2339 89
+ 2212 127
= 2265 2341
imp 2342 89
all 2343
imp 2344 89
+ 2341 1
= 2346 5
imp 2347 89
all 2348
imp 2349 89
imp 2350 2269
imp 2345 2351
+ 2231 51
+ 2353 1
= 2354 17
imp 2355 89
all 2356
imp 2357 89
= 2354 5
imp 2359 89
all 2360
imp 2361 89
imp 123 2362
imp 2358 2363
all 2364
+ 163 5
spec 140 2272 566
spec 2365 2366 2367
spec 2352 2245 2368
= 162 161
imp 2370 89
all 2371
imp 2372 89
+ 2212 1
= 2374 2212
imp 2375 89
all 2376
imp 2377 89
+ 2212 5
= 2265 2379
imp 2380 89
all 2381
imp 2382 89
imp 287 2383
imp 2378 2384
+ 2231 1
= 2386 2231
imp 2387 89
all 2388
imp 2389 89
+ 2231 17
+ 2391 1
+ 2231 5
= 2392 2393
imp 2394 89
all 2395
imp 2396 89
imp 123 2397
imp 2390 2398
all 2399
v n7
* 2401 686
+ 2402 1
= 2403 127
imp 2404 89
all 2405
imp 2406 89
+ 2402 17
+ 2408 1
= 2409 150
imp 2410 89
all 2411
imp 2412 89
imp 123 2413
imp 2407 2414
all 2415
all 2416
spec 159 163 566
spec 2417 163 2418
spec 2400 51 2419
spec 2385 5 2420
spec 107 163 566
mp 2373 2421 2422
mp 428 2423 566
mp 2340 2369 2424
= 2366 2245
= 2331 1
imp 2427 2350
spec 125 2366 566
spec 2428 2245 2429
+ 5 2280
= 1 1968
= 1968 1
+ 51 127
* 2434 5
+ 51 142
* 2436 17
= 2437 1
+ 1102 163
+ 2088 161
= 2440 1
+ 5 163
+ 17 161
= 2443 25
refl 2442
law 2445
subst 2444 163 2280 2296 2446
+ 1 161
= 2440 2448
spec 56 5 566
refl 2439
law 2451
subst 2449 1102 5 2450 2452
subst 2441 2442 2431 2447 2453
* 2436 1
+ 55 2292
= 2455 2456
spec 1125 127 1126
spec 2457 5 2458
subst 2438 2439 2431 2454 2459
= 1968 1531
= 419 1
+ 127 51
+ 1 142
= 143 2464
spec 15 127 566
spec 2465 51 2466
+ 142 51
= 1 2468
= 2468 1
+ 127 0
s 2471
+ 142 0
s 2473
= 2474 208
add0 127
law 2476
refl 2472
law 2478
subst 2475 2471 127 2477 2479
addS 127 0
law 2481
subst 2470 2472 379 2480 2482
refl 2463
law 2484
subst 2469 2463 379 2483 2485
subst 2462 2463 2434 2467 2486
refl 2245
law 2488
subst 2461 379 2434 2487 2489
subst 2433 2435 2431 2460 2490
subst 2432 2245 2431 2491 2489
+ 2280 5
spec 2288 5 2289
= 2331 42
refl 2366
law 2496
subst 2495 163 2280 2296 2497
subst 2427 2493 2431 2494 2498
subst 2427 2431 2245 2492 2499
mp 2426 2430 2500
mp 2336 2425 2501
mp 2255 2330 2502
mp 2211 2249 2503
= 1269 142
imp 2505 89
all 2506
imp 2507 89
= 2220 1675
imp 2509 89
all 2510
imp 2511 89
imp 136 2512
imp 2508 2513
= 1288 686
imp 2515 89
all 2516
imp 2517 89
= 1368 1686
imp 2519 89
all 2520
imp 2521 89
imp 123 2522
imp 2518 2523
all 2524
s 2401
+ 2526 1
= 2527 127
imp 2528 89
all 2529
imp 2530 89
* 2526 17
+ 2532 1
= 2533 163
imp 2534 89
all 2535
imp 2536 89
imp 123 2537
imp 2531 2538
all 2539
all 2540
spec 172 379 566
spec 2541 17 2542
spec 2525 5 2543
spec 2514 1 2544
mp 424 2545 566
mp 123 2546 566
mp 1973 2504 2547
intro 2548
intro 2549
intro 2550
gen 2551
gen 2552
gen 2553
gen 2554
mp 441 2207 2555
intro 2556
= 17 51
imp 2558 89
imp 1577 253
imp 2559 2560
imp 323 2561
spec 408 5 566
spec 2562 1 2563
mp 276 2564 566
= 51 5
spec 590 5 591
mp 413 2567 566
subst 500 5 51 566 646
mp 2566 2568 2569
intro 2570
mp 404 2565 2571
spec 1578 1 1579
mp 201 2573 566
mp 202 2572 2574
intro 2575
intro 2576
intro 2577
gen 2578
gen 2579
mp 418 2557 2580
intro 2581
mp 249 566 566
intro 2583
intro 2584
mp 251 566 2585
intro 2586
dne 2587
spec 248 5 2588
mp 276 2589 566
mp 404 2590 566
mp 119 566 2591
intro 2592
intro 2593
intro 2594
intro 2595
gen 2596
gen 2597
mp 409 2582 2598
intro 2599
= 359 183
imp 2601 89
all 2602
imp 2603 89
s 183
+ 2605 1
= 2606 353
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 401 2616
all 2617
= 359 0
imp 2619 89
all 2620
imp 2621 89
= 283 353
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2622 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
ind 401
spec 2630 0 566
mp 342 2634 566
intro 2635
mp 2632 2633 2636
= 359 419
imp 2638 89
all 2639
imp 2640 89
s 419
+ 2642 1
= 2643 353
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 472 2653
spec 397 5 566
spec 2654 1 2655
mp 378 2656 566
mp 395 566 2657
intro 2658
gen 2659
mp 400 566 2660
intro 2661
dne 2662
intro 2663
gen 2664
mp 2618 2637 2665
mp 402 2600 2666
intro 2667
= 1899 183
imp 2669 89
all 2670
imp 2671 89
s 6
* 2673 2673
= 2606 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
spec 393 208 566
* 2605 2605
= 7 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 1912 2688
imp 2689 89
= 8 1300
imp 2691 89
all 2692
imp 2693 89
= 353 1
imp 2694 2695
imp 1912 2696
spec 229 1915 566
spec 2697 6 2698
= 385 5
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
= 8 379
imp 2705 89
all 2706
imp 2707 89
imp 2704 2708
spec 348 6 566
spec 2709 1915 2710
mp 2611 2711 566
mp 2672 2699 2712
mp 375 566 566
intro 2714
intro 2715
mp 377 566 2716
intro 2717
dne 2718
mp 375 2713 2719
spec 366 208 566
subst 2690 1915 6 2720 2721
mp 2681 2682 2722
intro 2723
mp 395 566 2724
intro 2725
spec 393 1 566
= 25 183
imp 2728 89
all 2729
imp 2730 89
imp 136 1316
imp 460 2732
= 1598 17
imp 2734 89
all 2735
imp 2736 89
imp 123 1648
imp 2737 2738
all 2739
spec 140 1332 566
spec 2740 5 2741
spec 2733 6 2742
mp 371 2743 2066
spec 117 5 566
mp 2731 2744 2745
mp 2604 566 2746
mp 2610 2747 566
intro 2748
mp 2613 2727 2749
intro 2750
mp 395 566 2751
intro 2752
mp 2611 2726 2753
intro 2754
dne 2755
intro 2756
gen 2757
gen 2758
mp 398 2668 2759
intro 2760
spec 107 1332 566
mp 363 566 2762
spec 357 1 566
mp 357 2763 2764
intro 2765
gen 2766
mp 367 2761 2767
intro 2768
s 1332
+ 1 1
+ 2770 2771
= 2772 1915
spec 355 2771 566
+ 5 5
+ 351 2775
= 2776 1
+ 1 1332
+ 1 2778
+ 51 2779
= 1 353
* 283 283
* 1070 1070
= 2783 1
+ 283 2778
spec 1074 1 1075
spec 1073 2778 2786
* 1 283
+ 1098 2788
* 51 1070
* 5 1070
+ 2790 2791
= 2792 1
+ 283 2788
+ 1070 2791
= 2795 1071
= 2791 1
+ 52 1332
* 5 51
+ 2799 350
+ 1 350
= 2800 2801
spec 53 1 566
refl 2798
law 2804
subst 2802 52 1 2803 2805
* 5 283
+ 2799 59
= 2807 2808
spec 74 1 566
spec 73 51 2810
spec 2809 1 2811
subst 2797 2798 2778 2806 2812
refl 2794
law 2814
subst 2796 2788 2778 2813 2815
+ 1 2791
= 2792 2817
= 2790 1
+ 335 1102
= 2820 1
+ 51 55
+ 51 1102
= 2823 283
refl 2822
law 2825
subst 2824 55 1 2132 2826
+ 1 1102
= 2820 2828
refl 1099
law 2830
subst 2829 335 51 1088 2831
subst 2821 2822 283 2827 2832
spec 1100 1 1107
subst 2819 1099 283 2833 2834
refl 2789
law 2836
subst 2818 1098 283 2835 2837
subst 2793 2794 2785 2816 2838
spec 1125 1 1126
spec 1124 283 2840
subst 2784 2789 2785 2839 2841
subst 2784 2785 2780 2787 2842
* 283 208
* 1070 6
= 2845 1122
refl 2844
law 2847
subst 2846 208 283 2139 2848
* 1 6
= 353 2850
refl 1915
law 2852
subst 2851 208 283 2139 2853
subst 2695 2844 2782 2849 2854
subst 2695 2782 2780 2843 2855
subst 2781 1915 2780 2856 2853
+ 51 1332
+ 2858 2771
+ 51 350
+ 2860 2775
= 2861 1
+ 1332 2771
+ 51 2863
+ 350 2775
+ 51 2865
= 2866 283
= 2865 1
+ 1332 1
+ 1 2869
+ 350 5
+ 5 2871
= 2872 8
= 359 2801
spec 15 1332 566
spec 2874 1 2875
refl 2870
law 2877
subst 2873 2869 2778 2876 2878
+ 350 8
+ 5 359
= 2880 2881
+ 455 8
+ 5 456
= 2883 2884
all 2885
spec 34 1332 566
spec 2886 1 2887
spec 2882 1 2888
subst 2868 2870 2779 2879 2889
refl 2864
law 2891
subst 2867 2863 2779 2890 2892
+ 2860 1
+ 51 359
= 2894 2895
spec 1074 1332 1075
spec 2896 2771 2897
subst 2862 2864 2780 2893 2898
+ 1 2775
= 2776 2900
= 351 1
+ 1332 51
spec 2874 51 2875
+ 350 51
= 1 2905
= 2905 1
+ 1332 0
s 2908
+ 350 0
s 2910
= 2911 208
add0 1332
law 2913
refl 2909
law 2915
subst 2912 2908 1332 2914 2916
addS 1332 0
law 2918
subst 2907 2909 2770 2917 2919
refl 2903
law 2921
subst 2906 2903 2770 2920 2922
subst 2902 2903 2858 2904 2923
refl 2772
law 2925
subst 2901 2770 2858 2924 2926
subst 2777 2859 2780 2899 2927
subst 2777 2780 1915 2857 2928
mp 2773 2774 2929
intro 2930
gen 2931
mp 358 2769 2932
intro 2933
imp 219 89
spec 344 1 566
spec 343 5 2936
mp 2935 2937 566
mp 201 566 2938
intro 2939
dne 2940
intro 2941
gen 2942
gen 2943
mp 349 2934 2944
intro 2945
spec 225 1 566
spec 224 5 2947
imp 2009 625
spec 221 5 566
spec 2949 1 2950
mp 215 2951 566
mp 219 2948 2952
imp 626 136
spec 125 5 566
spec 2954 1 2955
subst 246 1 5 566 601
mp 119 2956 2957
mp 123 566 2958
intro 2959
mp 254 2953 2960
intro 2961
gen 2962
gen 2963
mp 345 2946 2964
intro 2965
+ 329 0
= 2967 0
spec 332 0 566
= 2967 1
+ 0 0
add0 0
law 2972
= 2967 1046
mul0 0
law 2975
refl 2967
law 2977
subst 2974 329 0 2976 2978
subst 2970 2971 0 2973 2979
mp 2968 2969 2980
intro 2981
mp 334 566 2982
= 1026 335
spec 337 0 566
= 1026 1
= 1 335
refl 335
law 2988
subst 2987 335 51 1088 2989
subst 2986 51 335 2990 1030
mp 2984 2985 2991
intro 2992
mp 339 2983 2993
intro 2994
mp 342 2966 2995
intro 2996
= 2292 17
imp 2998 89
all 2999
imp 3000 89
* 686 1
= 3002 127
imp 3003 89
all 3004
imp 3005 89
* 142 59
= 3007 17
spec 3004 59 566
* 686 69
= 3010 1
* 1675 1
* 1699 5
= 3013 1
= 3013 64
refl 3012
law 3016
subst 3015 1675 127 566 3017
subst 3014 315 17 566 3018
= 1 3013
* 1699 1
* 686 70
= 3021 3022
* 1286 5
* 3024 1
* 1286 59
= 3025 3026
all 3027
spec 86 142 566
spec 3028 5 3029
spec 3023 1 3030
subst 3020 3012 3007 3031 3017
subst 3011 3012 17 3019 3032
mp 3008 3009 3033
intro 3034
mp 3006 566 3035
intro 3036
gen 3037
mp 318 566 3038
intro 3039
dne 3040
mp 3001 566 3041
intro 3042
gen 3043
mp 318 566 3044
intro 3045
dne 3046
intro 3047
intro 3048
gen 3049
gen 3050
gen 3051
mp 328 2997 3052
intro 3053
spec 265 1 566
mp 239 3055 566
mp 253 3056 566
imp 843 89
imp 239 3058
imp 3059 89
imp 3060 89
imp 495 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
spec 3064 1 566
spec 280 5 1524
mp 243 3068 566
= 0 5
spec 1547 5 1548
spec 1555 5 1560
mp 1553 3072 1562
mp 413 3073 566
mp 428 3071 3074
mp 3070 3075 647
intro 3076
mp 278 3069 3077
mp 206 3078 822
intro 3079
mp 814 819 3080
mp 287 812 3081
mp 589 3082 831
mp 239 566 3083
mp 278 640 3077
mp 219 2948 3085
mp 254 3086 566
mp 302 3084 3087
intro 3088
mp 305 717 3089
intro 3090
mp 308 3067 3091
intro 3092
intro 3093
mp 254 566 566
intro 3095
intro 3096
mp 256 566 3097
intro 3098
dne 3099
mp 254 3094 3100
intro 3101
mp 245 566 566
intro 3103
intro 3104
mp 256 566 3105
intro 3106
dne 3107
mp 245 3102 3108
intro 3109
mp 257 566 566
intro 3111
intro 3112
mp 259 566 3113
intro 3114
dne 3115
mp 257 3110 3116
intro 3117
mp 259 566 719
intro 3119
dne 3120
mp 243 3118 3121
intro 3122
mp 260 3123 566
mp 3066 566 3124
intro 3125
gen 3126
mp 262 3057 3127
intro 3128
dne 3129
intro 3130
intro 3131
gen 3132
mp 314 3054 3133
intro 3134
+ 163 1
= 3136 17
imp 3137 89
all 3138
imp 3139 89
= 128 163
imp 3141 89
all 3142
imp 3143 89
= 143 161
imp 3145 89
all 3146
imp 3147 89
= 162 5
imp 3149 89
all 3150
imp 3151 89
imp 3152 1717
imp 3148 3153
= 1694 17
imp 3155 89
all 3156
imp 3157 89
= 1694 5
imp 3159 89
all 3160
imp 3161 89
imp 123 3162
imp 3158 3163
all 3164
spec 140 17 566
spec 3165 70 3166
spec 3154 5 3167
= 143 1675
imp 3169 89
all 3170
imp 3171 89
imp 287 3172
spec 293 17 566
spec 3173 1 3174
mp 287 3175 825
mp 3144 3168 3176
= 163 1
imp 3178 3152
spec 125 70 566
spec 3179 5 3180
mp 273 3181 566
mp 3140 3177 3182
intro 3183
* 17 0
mul0 17
law 3186
= 163 315
refl 70
law 3189
subst 3188 1 0 566 3190
subst 3178 3185 0 3187 3191
= 1 163
subst 3193 70 5 566 3190
subst 626 70 0 3192 3194
mp 277 566 3195
intro 3196
mp 207 3184 3197
mp 132 566 3198
intro 3199
gen 3200
mp 275 566 3201
intro 3202
dne 3203
intro 3204
intro 3205
gen 3206
gen 3207
mp 298 3135 3208
intro 3209
* 17 51
+ 3211 1
= 3212 69
imp 3213 89
all 3214
imp 3215 89
= 25 3211
imp 3217 89
all 3218
imp 3219 89
* 127 51
= 128 3221
imp 3222 89
all 3223
imp 3224 89
+ 3221 1
= 3226 5
imp 3227 89
all 3228
imp 3229 89
imp 3230 136
imp 3225 3231
= 143 17
imp 3233 89
all 3234
imp 3235 89
imp 123 1717
imp 3236 3237
all 3238
spec 140 5 566
spec 3239 2799 3240
spec 3232 59 3241
= 5 2799
spec 2954 2799 2955
= 1 3211
refl 2799
law 3246
subst 3245 2799 5 1583 3247
mp 3243 3244 3248
mp 3220 3242 3249
= 3226 163
imp 3251 89
all 3252
imp 3253 89
imp 287 3254
imp 1790 3255
= 162 1675
imp 3257 89
all 3258
imp 3259 89
imp 123 3260
imp 1794 3261
all 3262
spec 1708 5 1709
spec 3263 51 3264
spec 3256 1 3265
mp 1670 3266 1728
mp 287 3267 566
mp 3216 3250 3268
intro 3269
gen 3270
gen 3271
mp 294 3210 3272
intro 3273
mp 206 566 671
intro 3275
intro 3276
intro 3277
gen 3278
gen 3279
mp 282 3274 3280
intro 3281
spec 49 1 566
* 0 5
= 1 3284
refl 48
law 3286
subst 3285 48 5 566 3287
subst 626 48 0 3283 3288
mp 277 566 3289
intro 3290
gen 3291
mp 269 566 3292
intro 3293
dne 3294
intro 3295
gen 3296
mp 272 3282 3297
intro 3298
imp 500 89
imp 3300 89
imp 245 3301
imp 3302 89
imp 3303 89
imp 495 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
spec 3307 1 566
mp 254 3103 566
intro 3311
mp 257 717 3312
intro 3313
mp 260 3310 3314
intro 3315
mp 3309 566 3316
intro 3317
dne 3318
intro 3319
intro 3320
gen 3321
mp 249 593 3322
intro 3323
mp 252 566 3324
intro 3325
dne 3326
intro 3327
intro 3328
gen 3329
mp 266 3299 3330
intro 3331
+ 17 51
+ 3333 1
= 3334 2113
imp 3335 89
all 3336
imp 3337 89
+ 142 5
+ 3339 1
= 3340 18
imp 3341 89
all 3342
imp 3343 89
imp 3344 3236
all 3345
spec 181 5 566
spec 3346 1 3347
spec 179 51 3348
= 184 2113
imp 3350 89
all 3351
imp 3352 89
= 3334 183
imp 3354 89
all 3355
imp 3356 89
+ 2463 1
= 3358 379
imp 3359 89
all 3360
imp 3361 89
= 3358 5
imp 3363 89
all 3364
imp 3365 89
imp 792 3366
imp 3362 3367
+ 2468 1
= 3369 17
imp 3370 89
all 3371
imp 3372 89
= 3369 5
imp 3374 89
all 3375
imp 3376 89
imp 123 3377
imp 3373 3378
all 3379
spec 140 2113 566
spec 3380 6 3381
spec 3368 1159 3382
= 2113 6
= 3333 1
imp 3385 3366
spec 125 2113 566
spec 3386 6 3387
= 1 183
= 183 1
= 25 42
spec 15 5 566
spec 3391 51 3392
= 1 3333
+ 17 0
s 3395
= 3396 208
add0 5
law 3398
refl 2118
law 3400
subst 3397 2117 5 3399 3401
addS 5 0
law 3403
subst 3385 2118 6 3402 3404
refl 2113
law 3406
subst 3394 2113 6 3405 3407
subst 3390 2113 1070 3393 3408
refl 6
law 3410
subst 3389 6 1070 3409 3411
subst 3385 1070 6 3412 3393
mp 3384 3388 3413
mp 3357 3383 3414
= 7 2113
imp 3416 89
all 3417
imp 3418 89
spec 1472 1159 1477
mp 188 3420 566
= 208 1159
spec 2106 1159 2107
subst 2114 1159 283 2112 2129
subst 2105 283 1159 3424 2139
mp 3422 3423 3425
mp 3419 3421 3426
mp 3353 3415 3427
mp 3338 3349 3428
intro 3429
gen 3430
gen 3431
mp 233 3332 3432
intro 3433
spec 1475 1 1476
spec 794 5 3435
imp 1577 792
imp 136 3437
spec 225 5 566
spec 3438 1 3439
mp 123 3440 566
mp 202 3441 566
mp 201 3436 3442
mp 219 3443 566
mp 2016 2017 3444
intro 3445
dne 3446
intro 3447
intro 3448
gen 3449
gen 3450
mp 230 3434 3451
intro 3452
spec 213 1 566
mp 207 3454 566
spec 422 1 566
+ 419 5
= 3457 1
= 1 148
refl 150
law 3460
subst 3459 150 17 566 3461
subst 1453 17 150 3462 1567
= 3457 143
subst 500 5 208 566 646
+ 1 127
+ 51 3466
+ 127 208
+ 142 6
= 1 3469
= 3469 1
+ 127 283
+ 142 1070
= 3473 1
+ 51 128
+ 51 3339
= 3476 283
spec 2465 1 2466
refl 3475
law 3479
subst 3477 128 3466 3478 3480
+ 142 283
+ 51 143
= 3482 3483
+ 686 8
+ 5 1694
= 3485 3486
all 3487
spec 34 127 566
spec 3488 51 3489
spec 3484 1 3490
subst 3474 3475 3467 3481 3491
= 3469 143
refl 3468
law 3494
subst 3493 208 283 2139 3495
subst 3471 3472 3467 3492 3496
subst 3470 3468 3467 3497 3495
+ 2434 1
+ 2436 5
= 3500 1
+ 2436 1
= 3502 3483
spec 1074 127 1075
spec 3503 1 3504
subst 3501 3475 3467 3481 3505
= 3457 13
refl 465
law 3508
subst 3507 379 2434 2487 3509
subst 3458 3499 3467 3506 3510
subst 3458 3467 3468 3498 3511
subst 3464 208 5 3465 3512
subst 3458 150 17 3463 3513
mp 785 3456 3514
intro 3515
mp 424 566 3516
intro 3517
gen 3518
mp 211 3455 3519
intro 3520
dne 3521
mp 788 566 3522
intro 3523
= 127 1
= 127 128
= 1 2471
add0 17
law 3528
refl 3395
law 3530
subst 3527 3395 17 3529 3531
subst 3526 0 1 666 3532
subst 3525 25 5 566 3533
mp 37 566 3534
intro 3535
dne 3536
mp 788 566 3537
intro 3538
mp 207 3524 3539
intro 3540
dne 3541
mp 788 566 3542
intro 3543
gen 3544
mp 122 566 3545
intro 3546
dne 3547
intro 3548
intro 3549
gen 3550
gen 3551
mp 226 3453 3552
intro 3553
= 8 183
imp 3555 89
all 3556
imp 3557 89
imp 346 3558
all 3559
imp 221 3560
all 3561
imp 112 89
= 8 0
imp 3564 89
all 3565
imp 3566 89
imp 3563 3567
all 3568
ind 221
mp 112 566 800
intro 3571
dne 3572
intro 3573
gen 3574
mp 3569 3570 3575
= 25 379
imp 3577 89
all 3578
imp 3579 89
= 8 419
imp 3581 89
all 3582
imp 3583 89
spec 190 1 566
spec 189 17 3585
spec 1723 1 566
= 420 6
imp 3588 89
all 3589
imp 3590 89
imp 1717 3591
spec 190 17 566
spec 3592 1 3593
mp 136 3594 566
subst 1343 208 5 3465 3595
mp 788 566 3596
intro 3597
mp 2009 3587 3598
mp 625 3586 3599
subst 3584 208 5 3465 3600
mp 3580 566 3601
intro 3602
gen 3603
mp 211 3455 3604
intro 3605
dne 3606
mp 3558 566 3607
intro 3608
spec 112 6 566
subst 2708 0 1 666 3610
mp 3558 566 3611
intro 3612
mp 207 3609 3613
intro 3614
dne 3615
intro 3616
gen 3617
intro 3618
gen 3619
mp 3562 3576 3620
mp 222 3554 3621
intro 3622
= 208 0
imp 3624 89
= 6 208
imp 3626 89
all 3627
imp 3628 89
imp 3625 3629
imp 213 3630
all 3631
= 0 0
imp 3633 89
= 0 208
imp 3635 89
all 3636
imp 3637 89
imp 3634 3638
ind 213
mp 3633 566 821
intro 3641
dne 3642
intro 3643
mp 3639 3640 3644
= 208 208
spec 3627 1 566
refl 208
law 3648
mp 3646 3647 3649
intro 3650
intro 3651
intro 3652
gen 3653
mp 3632 3645 3654
mp 214 3623 3655
intro 3656
mp 201 3436 566
spec 125 1 566
spec 124 5 3659
subst 500 5 1 566 646
mp 246 3660 3661
mp 219 3658 3662
mp 2016 2017 3663
intro 3664
intro 3665
gen 3666
gen 3667
mp 205 3657 3668
intro 3669
nz 1
law 3671
+ 5 208
= 3673 2117
+ 1 6
= 3675 1046
= 6 0
imp 3676 3677
+ 1 183
= 3679 13
= 183 5
imp 3680 3681
all 3682
spec 46 208 566
spec 3683 0 3684
spec 3678 5 3685
+ 17 6
= 3687 1
+ 183 5
= 3689 1
= 1 3395
refl 2117
law 3692
subst 3691 2117 5 3399 3693
subst 3690 5 2117 3694 566
+ 51 13
= 1 3689
+ 51 17
+ 3698 5
= 3699 1
+ 51 18
= 3701 283
spec 3391 1 3392
refl 1072
law 3704
subst 3702 8 13 3703 3705
+ 3698 1
+ 51 25
= 3707 3708
spec 1074 5 1075
spec 3709 1 3710
subst 3700 1072 3696 3706 3711
= 3689 13
refl 7
law 3714
subst 3713 6 1070 3409 3715
subst 3690 1071 3696 3712 3716
subst 3697 7 3696 3717 3715
+ 5 283
+ 17 1070
= 3720 1
+ 17 283
= 3722 3708
+ 127 8
+ 5 128
= 3724 3725
all 3726
spec 34 5 566
spec 3727 51 3728
spec 3723 1 3729
subst 3721 1072 3696 3706 3730
= 3687 25
refl 3673
law 3733
subst 3732 208 283 2139 3734
subst 3688 3719 3696 3731 3735
subst 3688 3696 7 3718 3736
subst 3688 7 2117 3695 3737
mp 3674 3686 3738
mp 3624 3672 3739
mp 89 566 3740
intro 3741
gen 3742
mp 194 566 3743
intro 3744
dne 3745
intro 3746
gen 3747
mp 197 3670 3748
intro 3749
spec 1468 1 566
+ 379 5
= 3752 208
= 1 150
refl 25
law 3755
subst 3754 25 5 566 3756
subst 500 5 25 3757 646
= 3752 1
+ 51 42
s 25
s 150
= 1 3762
= 3762 1
+ 42 51
+ 5 127
+ 3766 51
= 3767 1
+ 1 3698
= 3719 1072
spec 34 1 566
spec 33 51 3771
spec 3770 17 3772
+ 1 3333
+ 5 2463
= 3775 8
= 128 3466
spec 15 17 566
spec 3777 51 3778
refl 3774
law 3780
subst 3776 3333 3698 3779 3781
+ 3766 1
= 3783 3725
spec 23 1 566
spec 22 17 3785
spec 3784 51 3786
subst 3768 3774 3769 3782 3787
subst 3768 3769 3760 3773 3788
s 42
= 1 3767
+ 42 0
s 3792
+ 3766 0
s 3794
= 3795 208
add0 42
law 3797
refl 3793
law 3799
subst 3796 3792 42 3798 3800
addS 42 0
law 3802
subst 3768 3793 3790 3801 3803
refl 3765
law 3805
subst 3791 3765 3790 3804 3806
= 3762 208
spec 3777 1 3778
refl 3761
law 3810
subst 3808 25 42 3809 3811
subst 3764 3790 3765 3807 3812
subst 3764 3765 3760 3789 3813
subst 3763 3761 3760 3814 3811
+ 2434 5
= 3816 1
+ 51 150
= 3818 283
refl 3708
law 3820
subst 3819 25 42 3809 3821
= 3499 3475
spec 1074 17 1075
spec 3823 1 3824
subst 3817 3708 3760 3822 3825
= 3752 13
= 379 1
= 1 2463
= 2463 1
= 2472 208
refl 3396
law 3832
subst 3831 3395 17 3529 3833
addS 17 0
law 3835
subst 3830 3396 183 3834 3836
refl 3333
law 3838
subst 3829 3333 183 3837 3839
subst 3828 3333 3698 3779 3840
refl 184
law 3842
subst 3827 183 3698 3841 3843
subst 3759 3707 3760 3826 3844
subst 3759 3760 3761 3815 3845
subst 3753 25 5 3758 3846
mp 185 3751 3847
intro 3848
mp 1470 566 3849
intro 3850
gen 3851
mp 122 566 3852
intro 3853
dne 3854
intro 3855
gen 3856
gen 3857
mp 191 3750 3858
intro 3859
spec 145 1 566
+ 128 5
= 3862 18
= 3340 128
= 3339 127
imp 3864 3865
+ 686 17
+ 3867 1
= 3868 8
= 3867 5
imp 3869 3870
all 3871
spec 40 128 566
spec 3872 17 3873
spec 3866 5 3874
+ 3339 17
= 3876 1
+ 1 3766
+ 148 5
= 1 3879
= 3879 1
+ 17 142
+ 3882 5
= 3883 1
+ 5 3466
spec 3727 1 3728
spec 32 127 3886
+ 17 3339
= 3888 25
refl 3725
law 3890
subst 3889 128 3466 3478 3891
+ 3882 1
+ 17 143
= 3893 3894
= 174 3724
all 3896
spec 23 5 566
spec 3897 127 3898
spec 3895 1 3899
subst 3884 3725 3885 3892 3900
subst 3884 3885 3878 3887 3901
= 3879 13
spec 2465 5 2466
refl 174
law 3905
subst 3903 150 3766 3904 3906
subst 3881 3783 3878 3902 3907
subst 3880 174 3878 3908 3906
+ 3466 5
+ 5 142
+ 3911 17
= 3912 1
+ 1 150
+ 5 148
= 3915 8
refl 3914
law 3917
subst 3916 150 3766 3904 3918
+ 3911 1
+ 5 143
= 3920 3921
spec 22 127 3785
spec 3922 5 3923
subst 3913 3914 3878 3919 3924
= 3876 42
refl 3862
law 3927
subst 3926 128 3466 3478 3928
subst 3877 3910 3878 3925 3929
subst 3877 3878 174 3909 3930
subst 3877 174 18 566 3931
mp 3863 3875 3932
mp 129 3861 3933
intro 3934
mp 147 566 3935
intro 3936
gen 3937
mp 177 566 3938
intro 3939
dne 3940
intro 3941
gen 3942
gen 3943
gen 3944
mp 182 3860 3945
intro 3946
= 2374 161
imp 3948 89
all 3949
imp 3950 89
= 2386 2212
imp 3952 89
all 3953
imp 3954 89
+ 2280 2292
+ 2212 3956
= 3957 161
spec 3953 3956 566
+ 2285 64
+ 2231 3960
* 1 127
= 3961 3962
+ 686 5
= 1 686
+ 1286 17
= 1 3966
refl 3964
law 3968
subst 3967 3964 142 566 3969
refl 142
law 3971
subst 3965 142 3964 3970 3972
* 3966 5
+ 2285 3974
+ 2231 3975
* 3966 1
= 3976 3977
= 1 3339
refl 128
law 3980
subst 3979 128 17 566 3981
subst 1453 17 128 3982 1567
= 3976 1
* 1 686
* 127 686
+ 2280 3986
+ 3985 3987
+ 64 3988
* 3964 128
* 3966 3339
= 1 3991
= 3991 1
+ 5 686
* 3994 3466
+ 17 1286
* 3996 3911
= 3997 1
+ 64 2280
+ 3985 3986
+ 3999 4000
+ 1528 2285
* 5 1286
* 142 1286
+ 4003 4004
+ 4002 4005
= 4006 1
+ 2280 4000
+ 64 4008
+ 2285 4005
+ 1528 4010
+ 1528 1
= 4011 4012
+ 4003 1
+ 2285 4014
+ 4003 2286
= 4015 4016
+ 3986 8
+ 3986 1
+ 5 4019
= 4018 4020
all 4021
spec 34 2280 566
spec 4022 3985 4023
spec 4017 3986 4024
refl 4009
law 4026
subst 4013 4008 3988 4025 4027
+ 4002 1
+ 1528 2286
= 4029 4030
* 17 127
+ 4032 5
+ 4033 1
+ 4032 8
= 4034 4035
all 4036
spec 23 64 566
spec 4037 2280 4038
spec 4031 4000 4039
subst 4007 4009 3989 4028 4040
* 5 3466
* 686 3466
+ 4042 4043
* 17 3911
* 1286 3911
+ 4045 4046
= 4047 1
+ 3999 4043
+ 4002 4046
= 4050 4029
= 4046 1
+ 3002 2212
+ 3024 2231
= 4054 1
+ 3985 2212
+ 4003 2231
= 4057 4014
* 1286 1
* 1 1286
= 4059 4060
spec 66 686 566
spec 4061 127 4062
refl 4056
law 4064
subst 4058 2212 3986 4063 4065
+ 1 2231
= 4054 4067
spec 4061 1 4062
refl 4053
law 4070
subst 4068 3002 3985 4069 4071
subst 4055 4056 4000 4066 4072
* 1286 8
+ 3024 4059
= 4074 4075
* 2401 8
* 2401 5
* 2401 1
+ 4078 4079
= 4077 4080
all 4081
spec 74 686 566
spec 4082 1 4083
spec 4076 127 4084
subst 4052 4053 4000 4073 4085
refl 4049
law 4087
subst 4051 4043 4000 4086 4088
+ 1 4046
= 4047 4090
= 4045 1
+ 59 2280
+ 69 2285
= 4094 2287
refl 4093
law 4096
subst 4095 59 64 1534 4097
* 127 8
+ 163 315
= 4099 4100
all 4101
spec 74 5 566
spec 4102 1 4103
spec 72 127 4104
subst 4092 4093 3999 4098 4105
refl 4044
law 4107
subst 4091 4042 3999 4106 4108
subst 4048 4049 4001 4089 4109
* 3996 1
+ 70 4059
= 4111 4112
* 150 1
+ 315 59
= 4114 4115
all 4116
spec 80 5 566
spec 4117 686 4118
spec 4113 3466 4119
subst 3998 4044 4001 4110 4120
subst 3998 4001 3989 4041 4121
* 3994 128
* 3996 3339
= 4124 4111
refl 4123
law 4126
subst 4125 128 3466 3478 4127
* 1 3339
= 3991 4129
+ 1 1286
= 1812 4131
spec 15 686 566
spec 4132 5 4133
refl 3990
law 4135
subst 4130 3964 3994 4134 4136
subst 3993 4123 3995 4128 4137
subst 3993 3995 3989 4122 4138
subst 3992 3990 3989 4139 4136
+ 3985 2280
+ 64 4141
+ 3986 4142
+ 4003 2285
+ 1528 4144
+ 4004 4145
= 4146 1
+ 3986 4141
+ 64 4148
+ 4004 4144
+ 1528 4150
= 4151 4012
= 4150 1
+ 3986 2280
+ 3985 4154
+ 4004 2285
+ 4003 4156
= 4157 4014
+ 4004 1
+ 1 4004
= 4159 4160
spec 15 3986 566
spec 4161 2280 4162
refl 4155
law 4164
subst 4158 4154 3987 4163 4165
+ 4004 4014
+ 4003 4159
= 4167 4168
* 686 2401
+ 4170 8
+ 4170 1
+ 5 4172
= 4171 4173
all 4174
spec 34 3986 566
spec 4175 3985 4176
spec 4169 2280 4177
subst 4153 4155 3988 4166 4178
refl 4149
law 4180
subst 4152 4148 3988 4179 4181
+ 4004 4012
+ 1528 4159
= 4183 4184
spec 4175 64 4176
spec 4185 4141 4186
subst 4147 4149 3989 4182 4187
* 3964 1
+ 2280 4189
+ 3986 4190
+ 4004 3975
= 4192 4159
= 3975 1
+ 64 3985
+ 2280 4195
+ 1528 4003
+ 2285 4197
= 4198 1
+ 2280 3985
+ 64 4200
+ 2285 4003
+ 1528 4202
= 4203 4012
spec 2288 3985 2289
refl 4201
law 4206
subst 4204 4200 4141 4205 4207
+ 2285 4012
= 4209 4030
spec 4022 64 4023
spec 4210 3985 4211
subst 4199 4201 4142 4208 4212
= 3975 2286
= 3974 1
* 3994 1
* 3996 5
= 4217 1
+ 59 3002
+ 69 3024
= 4220 1
+ 64 3002
+ 1528 3024
= 4223 4012
refl 4222
law 4225
subst 4224 3002 3985 4069 4226
+ 1 3024
= 4220 4228
refl 4219
law 4230
subst 4229 59 64 1534 4231
subst 4221 4222 4195 4227 4232
spec 4113 1 4119
subst 4218 4219 4195 4233 4234
= 3974 64
refl 4189
law 4237
subst 4236 3964 3994 4134 4238
subst 4215 4216 4195 4235 4239
refl 4190
law 4241
subst 4214 4189 4195 4240 4242
subst 4194 4196 4142 4213 4243
refl 4191
law 4245
subst 4193 4190 4142 4244 4246
+ 1 3975
= 3976 4248
+ 2212 4190
refl 4250
law 4251
subst 4249 2212 3986 4063 4252
subst 3984 4191 4143 4247 4253
subst 3984 4143 3989 4188 4254
subst 3984 3989 3990 4140 4255
subst 3978 128 17 3983 4256
subst 3963 3964 142 3973 4257
mp 3958 3959 4258
intro 4259
mp 3955 566 4260
intro 4261
gen 4262
mp 131 566 4263
intro 4264
dne 4265
mp 3951 566 4266
intro 4267
gen 4268
mp 146 566 4269
intro 4270
dne 4271
intro 4272
intro 4273
gen 4274
gen 4275
gen 4276
gen 4277
mp 173 3947 4278
intro 4279
+ 686 127
+ 4281 1
= 4282 148
imp 4283 89
all 4284
imp 4285 89
+ 1286 142
+ 4287 1
= 4288 4281
imp 4289 89
all 4290
imp 4291 89
+ 4281 8
= 4293 148
spec 4290 8 566
+ 4287 18
= 4296 3466
+ 3966 1
= 4296 4298
= 4296 1
+ 127 686
+ 5 4301
+ 1 4302
+ 3964 128
+ 3966 3339
= 1 4305
= 4305 1
+ 3994 3466
+ 3996 3911
= 4309 1
+ 1 4301
+ 5 4311
spec 32 4301 3886
+ 686 3466
+ 5 4314
+ 1286 3911
+ 17 4316
= 4317 25
= 4316 1
+ 1 4281
+ 5 4287
= 4321 8
spec 4132 127 4133
refl 4320
law 4324
subst 4322 4281 4301 4323 4325
+ 1286 8
+ 5 1812
= 4327 4328
+ 2401 8
+ 2401 1
+ 5 4331
= 4330 4332
all 4333
spec 34 686 566
spec 4334 1 4335
spec 4329 127 4336
subst 4319 4320 4311 4326 4337
refl 4315
law 4339
subst 4318 4314 4311 4338 4340
+ 3996 1
+ 17 1812
= 4342 4343
spec 3897 686 3898
spec 4344 3466 4345
subst 4310 4315 4312 4341 4346
subst 4310 4312 4303 4313 4347
+ 3994 128
+ 3996 3339
= 4350 4342
refl 4349
law 4352
subst 4351 128 3466 3478 4353
+ 1 3339
= 4305 4355
refl 4304
law 4357
subst 4356 3964 3994 4134 4358
subst 4307 4349 4308 4354 4359
subst 4307 4308 4303 4348 4360
subst 4306 4304 4303 4361 4358
+ 4301 13
+ 142 1286
+ 5 17
+ 4364 4365
= 4366 1
+ 1 3994
+ 127 4368
+ 5 3996
+ 142 4370
= 4371 1
+ 127 3994
+ 1 4373
+ 142 3996
+ 5 4375
= 4376 8
+ 142 25
= 4378 3894
spec 3488 5 3489
spec 4379 686 4380
refl 4374
law 4382
subst 4377 4373 4302 4381 4383
+ 142 8
= 4385 3921
spec 3488 1 3489
spec 4386 3994 4387
subst 4372 4374 4303 4384 4388
+ 686 13
+ 127 4390
+ 1286 4365
+ 142 4392
= 4393 143
= 4392 1
+ 1 3964
+ 5 3966
= 4397 8
refl 4396
law 4399
subst 4398 3964 3994 4134 4400
spec 4329 5 4336
subst 4395 4396 4368 4401 4402
refl 4391
law 4404
subst 4394 4390 4368 4403 4405
+ 4364 1
+ 142 1812
= 4407 4408
+ 3964 1
= 4410 3485
all 4411
spec 23 127 566
spec 4412 686 4413
spec 4409 13 4414
subst 4367 4391 4369 4406 4415
subst 4367 4369 4303 4389 4416
+ 4301 8
+ 4364 18
= 4419 4407
refl 4418
law 4421
subst 4420 8 13 3703 4422
+ 1 18
= 4296 4424
refl 4293
law 4426
subst 4425 4281 4301 4323 4427
subst 4300 4418 4363 4423 4428
subst 4300 4363 4303 4417 4429
subst 4300 4303 4304 4362 4430
subst 4299 128 17 3983 4431
subst 4297 3964 142 3973 4432
mp 4294 4295 4433
intro 4434
mp 4292 566 4435
intro 4436
gen 4437
mp 131 566 4438
intro 4439
dne 4440
mp 4286 566 4441
intro 4442
gen 4443
mp 146 566 4444
intro 4445
dne 4446
intro 4447
intro 4448
gen 4449
gen 4450
gen 4451
gen 4452
mp 160 4280 4453
intro 4454
= 4385 17
spec 1696 8 566
+ 686 18
= 4458 1
= 4458 13
= 1 142
= 1 3867
refl 3339
law 4463
subst 4462 3339 127 566 4464
refl 127
law 4466
subst 4461 127 3339 4465 4467
+ 1 3911
+ 3867 5
= 1 4470
= 4470 1
+ 17 686
+ 4473 5
= 4474 1
+ 5 2464
spec 32 142 3886
+ 17 3964
= 4478 25
+ 1 686
= 1694 4480
spec 15 142 566
spec 4481 1 4482
refl 3921
law 4484
subst 4479 143 2464 4483 4485
+ 4473 1
+ 17 1694
= 4487 4488
spec 3897 142 3898
spec 4489 1 4490
subst 4475 3921 4476 4486 4491
subst 4475 4476 4469 4477 4492
= 4470 13
spec 4481 5 4482
refl 3340
law 4496
subst 4494 3339 3911 4495 4497
subst 4472 3920 4469 4493 4498
subst 4471 3340 4469 4499 4497
+ 142 13
+ 686 4365
= 4502 1
+ 5 3867
= 4504 8
refl 4355
law 4506
subst 4505 3339 3911 4495 4507
all 4329
spec 34 142 566
spec 4509 1 4510
spec 3487 5 4511
subst 4503 4355 4469 4508 4512
= 4458 1694
refl 4385
law 4515
subst 4514 8 13 3703 4516
subst 4459 4501 4469 4513 4517
subst 4459 4469 3340 4500 4518
subst 4460 3339 127 4468 4519
subst 4459 128 17 3983 4520
mp 4456 4457 4521
intro 4522
mp 1698 566 4523
intro 4524
gen 4525
mp 131 566 4526
intro 4527
dne 4528
mp 3236 566 4529
intro 4530
gen 4531
mp 131 566 4532
intro 4533
dne 4534
intro 4535
intro 4536
gen 4537
gen 4538
gen 4539
mp 141 4455 4540
intro 4541
= 2117 1
spec 121 0 566
= 3395 1
subst 4545 5 1 566 3399
mp 4543 4544 4546
intro 4547
intro 4548
gen 4549
gen 4550
mp 126 4542 4551
intro 4552
= 1159 208
spec 115 51 566
= 1 6
subst 4556 208 283 2139 3649
subst 2115 283 208 4557 2112
mp 4554 4555 4558
intro 4559
gen 4560
mp 118 4553 4561
intro 4562
spec 110 1 566
spec 3 1 566
mp 3 4564 4565
intro 4566
gen 4567
mp 113 4563 4568
intro 4569
= 1046 1
spec 105 0 566
mp 4571 4572 2121
intro 4573
gen 4574
mp 108 4570 4575
intro 4576
* 1 0
= 4578 0
spec 100 0 566
mul0 1
law 4581
mp 4579 4580 4582
intro 4583
gen 4584
mp 103 4577 4585
intro 4586
spec 95 1 566
mp 56 4588 2132
intro 4589
gen 4590
mp 98 4587 4591
intro 4592
spec 90 51 566
mp 53 4594 2803
intro 4595
gen 4596
mp 93 4593 4597
intro 4598
* 69 208
* 5 208
* 17 4601
= 4600 4602
imp 84 4603
all 4604
* 59 0
* 5 4578
= 4606 4607
ind 84
* 69 0
= 4610 1
* 5 0
= 3185 70
= 1 4612
refl 4578
law 4615
subst 4614 4578 0 4582 4616
refl 4612
law 4618
subst 4613 0 4578 4617 4619
= 1 3185
mul0 5
law 4622
subst 4621 4612 0 4623 4619
subst 813 4612 4607 4620 4624
mul0 59
law 4626
subst 4611 0 4607 4625 4627
mp 4608 4609 4628
* 1625 6
= 4630 1
+ 82 69
* 1625 5
+ 4633 1625
= 4634 1
+ 83 69
* 127 69
+ 4637 1625
= 4638 1
+ 59 5
* 17 4640
+ 69 17
* 127 4642
= 4643 315
* 17 6
= 1 4645
mulS 5 1
law 4647
refl 4601
law 4649
subst 4646 4601 4640 4648 4650
refl 4641
law 4652
subst 4644 4640 4601 4651 4653
= 1 4643
+ 69 1
* 127 4656
+ 4637 315
= 4657 4658
* 142 8
+ 1675 2292
= 4660 4661
all 4662
spec 74 17 566
spec 4663 59 4664
spec 4659 5 4665
subst 4655 4641 4636 4666 4653
subst 4639 4641 4602 4654 4667
+ 1 1625
= 4634 4669
refl 4632
law 4671
subst 4670 82 83 566 4672
subst 4635 4636 4602 4668 4673
mulS 69 1
law 4675
subst 4631 4632 4602 4674 4676
intro 4677
gen 4678
mp 4605 4629 4679
gen 4680
gen 4681
mp 87 4599 4682
intro 4683
+ 127 17
* 4685 5
= 4686 1
* 1 18
* 5 4685
= 4689 1
+ 1531 64
+ 2280 1528
= 4692 1
+ 70 64
+ 163 1528
= 4695 3136
spec 66 1 566
spec 65 5 4697
refl 4694
law 4699
subst 4696 64 59 4698 4700
+ 1 1528
= 4692 4702
spec 65 17 4697
refl 4691
law 4705
subst 4703 1531 70 4704 4706
subst 4693 4694 77 4701 4707
* 5 128
+ 2280 59
= 4709 4710
spec 73 17 2810
spec 4711 5 4712
subst 4690 4691 77 4708 4713
* 4685 1
* 1 4685
= 4715 4716
spec 66 18 566
spec 4717 1 4718
subst 4687 4688 77 4714 4719
gen 4720
gen 4721
gen 4722
mp 81 4684 4723
intro 4724
* 17 3673
* 17 208
+ 69 4727
= 4726 4728
imp 72 4729
all 4730
* 5 1046
+ 59 4612
= 4732 4733
ind 72
* 17 2117
= 4736 1
= 69 1
+ 59 0
+ 69 0
= 4740 4656
refl 4739
law 4742
subst 4741 0 4612 4624 4743
= 1 4740
add0 59
law 4746
subst 4745 4739 59 4747 4743
subst 4738 4739 4733 4744 4748
= 4736 70
refl 4732
law 4751
subst 4750 1046 1 2121 4752
subst 4737 59 4733 4749 4753
mp 4734 4735 4754
* 127 3687
= 4756 1
* 17 9
s 18
* 127 4759
= 4760 1
+ 68 17
* 127 18
+ 4763 127
= 4764 1
+ 71 17
+ 1625 163
+ 4767 127
= 4768 1
+ 70 17
+ 69 4770
+ 163 127
+ 1625 4772
= 4773 1626
* 127 6
= 1 4775
mulS 17 1
law 4777
refl 4727
law 4779
subst 4776 4727 4770 4778 4780
refl 4771
law 4782
subst 4774 4770 4727 4781 4783
+ 4767 1
+ 1625 3136
= 4785 4786
+ 1635 5
+ 4788 1
+ 1635 8
= 4789 4790
all 4791
spec 23 69 566
spec 4792 70 4793
spec 4787 17 4794
subst 4769 4771 4728 4784 4795
= 4764 3466
refl 4762
law 4798
subst 4797 68 71 566 4799
subst 4765 4766 4728 4796 4800
mulS 17 8
law 4802
subst 4761 4762 4728 4801 4803
= 4756 315
addS 5 1
law 4806
refl 4726
law 4808
subst 4805 3673 9 4807 4809
subst 4757 4758 4728 4804 4810
intro 4811
gen 4812
mp 4731 4755 4813
gen 4814
gen 4815
mp 75 4725 4816
intro 4817
* 208 5
= 4601 4819
imp 65 4820
all 4821
= 4578 48
ind 65
= 4612 1
subst 3285 48 0 3283 3287
subst 4825 0 48 4826 4582
mp 4823 4824 4827
= 4645 1
= 4642 1
+ 64 5
* 6 17
= 1 4832
spec 62 1 566
spec 61 5 4834
refl 4819
law 4836
subst 4833 4819 4831 4835 4837
= 4642 42
refl 4640
law 4840
subst 4839 59 64 566 4841
subst 4830 4831 4819 4838 4842
subst 4829 4640 4819 4843 4648
intro 4844
gen 4845
mp 4822 4828 4846
gen 4847
mp 67 4818 4848
intro 4849
* 6 208
+ 4601 208
= 4851 4852
imp 61 4853
all 4854
* 208 0
+ 4578 0
= 4856 4857
ind 61
* 6 0
= 4860 1
+ 4612 0
= 1 4862
add0 4578
law 4864
refl 4857
law 4866
subst 4863 4857 4578 4865 4867
subst 813 4578 4857 4868 4617
mul0 208
law 4870
subst 4861 0 4857 4869 4871
mp 4858 4859 4872
* 183 6
= 4874 1
+ 58 6
* 183 5
+ 4877 183
= 4878 1
+ 60 6
+ 69 5
+ 4881 183
= 4882 1
+ 60 5
s 4884
+ 4881 17
s 4886
= 4887 1
+ 4640 1
s 4889
+ 4642 5
s 4891
= 4892 1
+ 4640 208
+ 4642 6
= 4895 3675
refl 4894
law 4897
subst 4896 4640 4601 4651 4898
= 1 4895
addS 4640 1
law 4901
subst 4900 4894 4890 4902 4898
subst 4893 4894 4852 4899 4903
= 4887 208
+ 4881 1
+ 4656 5
= 4906 4907
+ 1625 5
+ 4909 1
+ 1626 5
= 4910 4911
all 4912
spec 29 59 566
spec 4913 1 4914
spec 4908 5 4915
refl 4885
law 4917
subst 4905 4884 4889 4916 4918
subst 4888 4890 4852 4904 4919
addS 60 5
law 4921
subst 4883 4885 4852 4920 4922
= 4878 3679
refl 4876
law 4925
subst 4924 58 60 566 4926
subst 4879 4880 4852 4923 4927
mulS 6 1
law 4929
subst 4875 4876 4852 4928 4930
intro 4931
gen 4932
mp 4855 4873 4933
gen 4934
mp 63 4850 4935
intro 4936
* 51 208
= 4938 208
imp 56 4939
all 4940
* 51 0
= 4942 0
ind 56
mul0 51
law 4945
mp 4943 4944 4946
* 51 6
= 4948 1
+ 55 51
+ 1102 51
= 4951 1
+ 55 0
s 4953
+ 1102 0
s 4955
= 4956 1
subst 2131 55 1 566 2134
= 4956 208
add0 55
law 4960
refl 4954
law 4962
subst 4959 4953 55 4961 4963
subst 4957 2101 208 4958 4964
addS 55 0
law 4966
subst 4952 4954 208 4965 4967
mulS 51 1
law 4969
subst 4949 4950 208 4968 4970
intro 4971
gen 4972
mp 4941 4947 4973
mp 57 4937 4974
intro 4975
= 2799 1
+ 4578 1
+ 4612 5
= 4979 1
= 4979 13
refl 4978
law 4982
subst 4981 4578 0 4582 4983
subst 4980 2 1 4565 4984
mulS 1 0
law 4986
subst 4977 4978 1 4985 4987
gen 4988
mp 54 4976 4989
intro 4990
* 0 208
= 4992 0
imp 49 4993
all 4994
= 329 0
ind 49
mp 4996 4997 2976
* 0 6
= 4999 1
+ 48 0
+ 3284 0
= 5002 1
add0 48
law 5004
subst 5003 48 0 566 5005
mulS 0 1
law 5007
subst 5000 5001 0 5006 5008
intro 5009
gen 5010
mp 4995 4998 5011
mp 50 4991 5012
intro 5013
= 128 25
= 127 17
imp 5015 5016
= 143 8
= 142 5
imp 5018 5019
all 5020
spec 40 17 566
spec 5021 5 5022
spec 5017 1 5023
= 150 1
= 3766 1
spec 14 5 2111
subst 5026 13 8 5027 566
subst 5025 42 8 5028 3809
mp 36 5024 5029
intro 5030
gen 5031
gen 5032
gen 5033
mp 47 5014 5034
intro 5035
+ 17 208
= 5037 3673
imp 5038 37
imp 38 5039
all 5040
= 2117 1046
imp 5042 119
ind 38
subst 4545 1046 1 2121 566
subst 626 2117 1 5045 3694
intro 5046
mp 5043 5044 5047
= 3761 9
inj 25 8
law 5050
+ 127 6
= 5052 1
subst 5053 3673 9 4807 566
= 1 5052
addS 17 1
law 5056
refl 5037
law 5058
subst 5055 5037 3761 5057 5059
subst 3764 5037 9 5054 5060
mp 5049 5051 5061
mp 36 566 5062
intro 5063
intro 5064
gen 5065
mp 5041 5048 5066
gen 5067
gen 5068
mp 41 5036 5069
intro 5070
+ 127 18
= 5072 1
+ 4685 5
= 5074 1
+ 4365 1
+ 17 127
+ 5077 1
+ 17 128
= 5078 5079
spec 3897 17 3898
spec 5080 1 5081
= 5074 13
spec 3777 5 3778
refl 19
law 5085
subst 5083 18 4365 5084 5086
subst 5075 5076 31 5082 5087
= 1 5074
+ 4685 1
+ 127 25
= 5090 5091
= 3340 4385
all 5093
spec 23 17 566
spec 5094 5 5095
spec 5092 1 5096
subst 5089 19 20 5097 5086
subst 5073 19 31 5088 5098
gen 5099
gen 5100
gen 5101
mp 35 5071 5102
intro 5103
+ 17 13
+ 150 17
= 1 5106
spec 5094 1 5095
spec 3896 5 5108
refl 26
law 5110
subst 5107 26 5105 5109 5111
= 5072 128
refl 20
law 5114
subst 5113 8 13 3703 5115
subst 5073 5105 26 5112 5116
subst 5075 20 26 5117 5097
gen 5118
gen 5119
gen 5120
mp 30 5104 5121
intro 5122
+ 18 208
+ 17 3673
= 5124 5125
imp 21 5126
all 5127
+ 8 0
+ 5 1046
= 5129 5130
ind 21
+ 18 0
= 5133 1
= 18 25
= 1 2117
refl 1046
law 5137
subst 5136 1046 1 2121 5138
refl 8
law 5140
subst 5135 1 1046 5139 5141
add0 8
law 5143
subst 5134 8 5130 5142 5144
mp 5131 5132 5145
+ 4685 6
= 5147 1
s 19
s 5074
= 5150 1
s 20
s 5072
= 5153 1
+ 17 9
+ 127 4759
= 5156 128
= 1 3687
subst 5158 3673 9 4807 3734
refl 5155
law 5160
subst 5157 9 3673 5159 5161
= 1 5156
addS 17 8
law 5164
subst 5163 5155 5152 5165 5161
subst 5154 5155 5125 5162 5166
= 5150 208
refl 5149
law 5169
subst 5168 19 20 566 5170
subst 5151 5152 5125 5167 5171
addS 18 1
law 5173
subst 5148 5149 5125 5172 5174
intro 5175
gen 5176
mp 5128 5146 5177
gen 5178
gen 5179
mp 24 5123 5180
intro 5181
+ 208 5
= 3673 5183
imp 14 5184
all 5185
= 1046 2
ind 14
+ 0 5
= 1 5189
refl 2
law 5191
subst 5190 2 1 4565 5192
subst 4543 1 2 5193 2121
mp 5187 5188 5194
= 4759 1
s 13
+ 6 17
= 1 5198
spec 11 1 566
spec 10 5 5200
refl 5183
law 5202
subst 5199 5183 5197 5201 5203
= 4759 208
refl 9
law 5206
subst 5205 8 13 566 5207
subst 5196 5197 5183 5204 5208
subst 3688 9 5183 5209 4807
intro 5210
gen 5211
mp 5186 5195 5212
gen 5213
mp 16 5182 5214
intro 5215
+ 6 208
s 3673
= 5217 5218
imp 10 5219
all 5220
+ 208 0
= 5222 2116
ind 10
+ 6 0
= 5225 1
subst 3626 1 1046 5139 3649
add0 208
law 5228
subst 5226 208 2116 5227 5229
mp 5223 5224 5230
+ 183 6
= 5232 1
s 7
s 3689
= 5235 1
s 9
s 4759
= 5238 208
refl 5237
law 5240
subst 5239 9 3673 5159 5241
= 5235 208
refl 5234
law 5244
subst 5243 7 9 566 5245
subst 5236 5237 5218 5242 5246
addS 6 1
law 5248
subst 5233 5234 5218 5247 5249
intro 5250
gen 5251
mp 5221 5231 5252
gen 5253
mp 12 5216 5254
intro 5255
+ 0 208
= 5257 208
imp 3 5258
all 5259
= 2971 0
ind 3
mp 5261 5262 2973
+ 0 6
= 5264 1
s 2
s 5189
= 5267 208
refl 5266
law 5269
subst 5268 2 1 566 5270
addS 0 1
law 5272
subst 5265 5266 208 5271 5273
intro 5274
gen 5275
mp 5260 5263 5276
mp 4 5256 5277"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 17
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 17 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 5 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = (Nat.succ 0)) → False)) → False))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n2 * n3) = (Nat.succ 0))))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))))) :=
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
