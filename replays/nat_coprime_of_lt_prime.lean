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
z
= 0 1
bot
imp 2 3
v n2
s 5
v n0
+ 6 7
= 8 0
imp 9 3
all 10
imp 11 3
s 1
s 13
+ 14 7
= 15 0
imp 16 3
all 17
imp 18 3
* 0 7
= 20 5
imp 21 3
all 22
imp 23 3
= 7 13
imp 25 3
= 7 0
imp 26 27
imp 24 28
all 29
imp 30 3
imp 19 31
imp 32 3
v n3
= 20 34
imp 35 3
all 36
imp 37 3
imp 38 25
imp 24 39
all 40
imp 33 41
imp 12 42
imp 4 43
all 44
all 45"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
+ 51 1
= 167 5
imp 168 89
all 169
imp 170 89
= 25 69
imp 172 89
all 173
imp 174 89
imp 171 175
all 176
all 177
= 70 5
imp 179 89
all 180
imp 181 89
imp 148 103
imp 182 183
all 184
all 185
= 70 107
imp 187 89
all 188
imp 189 89
s 107
+ 191 1
= 192 107
imp 193 89
all 194
imp 195 89
hyp
spec 145 17 197
= 25 107
imp 199 89
all 200
imp 201 89
= 192 17
imp 203 89
all 204
imp 205 89
s 122
+ 207 1
= 208 107
imp 209 89
all 210
imp 211 89
= 208 5
imp 213 89
all 214
imp 215 89
imp 116 216
imp 212 217
v n5
s 219
+ 220 1
= 221 17
imp 222 89
all 223
imp 224 89
= 221 5
imp 226 89
all 227
imp 228 89
imp 103 229
imp 225 230
all 231
spec 120 157 197
spec 232 5 233
spec 218 17 234
mp 206 235 197
= 17 0
imp 237 89
* 107 1
= 239 5
imp 240 89
all 241
imp 242 89
imp 148 116
imp 243 244
spec 185 5 197
spec 245 17 246
mp 190 247 197
mp 238 248 197
mp 202 236 249
mp 196 198 250
intro 251
= 59 122
imp 253 89
all 254
imp 255 89
= 1 51
imp 257 89
= 59 17
imp 259 89
all 260
imp 261 89
= 59 107
imp 263 89
all 264
imp 265 89
= 1 17
imp 258 267
imp 266 268
s 51
+ 270 1
= 271 17
imp 272 89
all 273
imp 274 89
all 269
imp 276 89
imp 275 277
mp 276 197 197
intro 279
intro 280
mp 278 197 281
intro 282
dne 283
spec 269 1 284
mp 262 285 197
mp 258 286 197
subst 256 1 5 287 197
mp 190 252 288
intro 289
dne 290
intro 291
intro 292
gen 293
intro 294
intro 295
intro 296
gen 297
gen 298
intro 299
+ 130 1
= 301 17
imp 302 89
all 303
imp 304 89
= 108 130
imp 306 89
all 307
imp 308 89
= 123 128
imp 310 89
all 311
imp 312 89
= 129 5
imp 314 89
all 315
imp 316 89
= 123 5
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
+ 219 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 5
imp 329 89
all 330
imp 331 89
imp 103 332
imp 328 333
all 334
spec 120 17 197
spec 335 70 336
spec 323 5 337
* 122 5
= 123 339
imp 340 89
all 341
imp 342 89
imp 171 343
spec 177 17 197
spec 344 1 345
= 0 1
imp 347 89
imp 348 171
imp 97 349
spec 165 0 197
spec 350 1 351
spec 97 1 197
mp 97 352 353
refl 0
law 355
subst 147 0 1 197 356
mp 147 197 357
intro 358
mp 348 354 359
mp 171 346 360
mp 309 338 361
= 130 1
imp 363 317
spec 105 70 197
spec 364 5 365
mp 179 366 197
mp 305 362 367
intro 368
= 5 0
= 17 1
* 17 0
mul0 17
law 373
= 130 239
refl 70
law 376
subst 375 1 0 197 377
subst 363 372 0 374 378
= 1 130
subst 380 70 5 197 377
subst 371 70 0 379 381
mp 370 197 382
intro 383
mp 148 369 384
mp 112 197 385
intro 386
gen 387
mp 181 197 388
intro 389
dne 390
intro 391
intro 392
gen 393
gen 394
mp 186 300 395
intro 396
* 17 51
+ 398 1
= 399 69
imp 400 89
all 401
imp 402 89
= 25 398
imp 404 89
all 405
imp 406 89
* 107 51
= 108 408
imp 409 89
all 410
imp 411 89
+ 408 1
= 413 5
imp 414 89
all 415
imp 416 89
imp 417 116
imp 412 418
= 123 17
imp 420 89
all 421
imp 422 89
imp 103 321
imp 423 424
all 425
* 5 51
spec 120 5 197
spec 426 427 428
spec 419 59 429
= 5 427
imp 371 116
spec 105 5 197
spec 432 427 433
= 1 398
spec 53 5 197
refl 427
law 437
subst 435 427 5 436 438
mp 431 434 439
mp 407 430 440
= 25 17
imp 442 89
all 443
imp 444 89
= 108 107
imp 446 89
all 447
imp 448 89
= 413 130
imp 450 89
all 451
imp 452 89
imp 171 453
imp 449 454
= 123 122
imp 456 89
all 457
imp 458 89
= 129 339
imp 460 89
all 461
imp 462 89
imp 103 463
imp 459 464
all 465
= 324 107
imp 467 89
all 468
imp 469 89
* 219 17
+ 471 1
= 472 130
imp 473 89
all 474
imp 475 89
imp 103 476
imp 470 477
all 478
all 479
spec 139 5 197
spec 480 5 481
spec 466 51 482
spec 455 1 483
spec 92 5 197
mp 445 484 485
mp 171 486 197
mp 403 441 487
intro 488
gen 489
gen 490
mp 178 397 491
intro 492
spec 154 1 197
mp 148 494 197
spec 210 1 197
+ 207 5
= 497 1
+ 107 5
= 1 107
+ 122 17
= 1 501
refl 499
law 503
subst 502 499 17 197 504
refl 17
law 506
subst 500 17 499 505 507
= 497 123
refl 5
law 510
subst 267 5 149 197 511
+ 1 107
+ 51 513
+ 107 149
+ 122 6
= 1 516
= 516 1
+ 107 167
+ 51 5
+ 122 520
= 521 1
+ 51 108
+ 122 5
+ 51 524
= 525 167
+ 1 122
= 123 527
spec 15 107 197
spec 528 1 529
refl 523
law 531
subst 526 108 513 530 532
+ 122 167
+ 51 123
= 534 535
+ 219 8
+ 5 324
= 537 538
all 539
spec 34 107 197
spec 540 51 541
spec 536 1 542
subst 522 523 514 533 543
= 516 123
= 6 1
+ 1 51
spec 15 1 197
spec 14 51 548
+ 5 51
= 1 550
= 550 1
+ 1 0
s 553
+ 5 0
s 555
= 556 149
add0 1
law 558
refl 554
law 560
subst 557 553 1 559 561
addS 1 0
law 563
subst 552 554 149 562 564
refl 547
law 566
subst 551 547 149 565 567
subst 546 547 167 549 568
refl 515
law 570
subst 545 149 167 569 571
subst 518 519 514 544 572
subst 517 515 514 573 571
+ 51 107
+ 575 1
+ 51 122
+ 577 5
= 578 1
+ 577 1
= 580 535
+ 520 1
+ 51 8
= 582 583
all 584
spec 23 51 197
spec 585 107 586
spec 581 1 587
subst 579 523 514 533 588
= 497 13
= 207 1
+ 107 51
spec 528 51 529
+ 122 51
= 1 594
= 594 1
+ 107 0
s 597
+ 122 0
s 599
= 600 149
add0 107
law 602
refl 598
law 604
subst 601 597 107 603 605
addS 107 0
law 607
subst 596 598 191 606 608
refl 592
law 610
subst 595 592 191 609 611
subst 591 592 575 593 612
refl 192
law 614
subst 590 191 575 613 615
subst 498 576 514 589 616
subst 498 514 515 574 617
subst 509 149 5 512 618
subst 498 499 17 508 619
mp 203 496 620
intro 621
mp 212 197 622
intro 623
gen 624
mp 152 495 625
intro 626
dne 627
mp 206 197 628
intro 629
= 107 1
= 107 108
= 1 5
refl 1
law 634
subst 633 1 0 197 635
= 1 597
+ 17 0
add0 17
law 639
refl 638
law 641
subst 637 638 17 640 642
subst 632 0 1 636 643
subst 631 25 5 197 644
mp 37 197 645
intro 646
dne 647
mp 206 197 648
intro 649
mp 148 630 650
intro 651
dne 652
mp 206 197 653
intro 654
gen 655
mp 102 197 656
intro 657
dne 658
intro 659
intro 660
gen 661
gen 662
mp 166 493 663
intro 664
= 149 0
imp 666 89
= 6 149
imp 668 89
all 669
imp 670 89
imp 667 671
imp 154 672
all 673
= 0 0
imp 675 89
= 0 149
imp 677 89
all 678
imp 679 89
imp 676 680
ind 154
mp 675 197 356
intro 683
dne 684
intro 685
mp 681 682 686
= 149 149
spec 669 1 197
refl 149
law 690
mp 688 689 691
intro 692
intro 693
intro 694
gen 695
mp 674 687 696
mp 155 665 697
intro 698
nz 1
law 700
+ 5 149
= 702 555
+ 1 6
= 704 553
= 6 0
imp 705 706
+ 1 157
= 708 13
= 157 5
imp 709 710
all 711
spec 46 149 197
spec 712 0 713
spec 707 5 714
+ 17 6
= 716 1
+ 157 5
= 718 1
= 1 638
add0 5
law 721
refl 555
law 723
subst 720 555 5 722 724
subst 719 5 555 725 197
+ 51 13
= 1 718
+ 51 17
+ 729 5
= 730 1
+ 51 18
= 732 167
= 25 42
spec 15 5 197
spec 734 1 735
refl 583
law 737
subst 733 8 13 736 738
+ 729 1
+ 51 25
= 740 741
spec 585 5 586
spec 742 1 743
subst 731 583 727 739 744
= 718 13
= 157 1
spec 734 51 735
+ 17 51
= 1 749
= 749 1
s 638
= 752 149
refl 556
law 754
subst 753 555 5 722 755
addS 5 0
law 757
subst 751 556 6 756 758
refl 550
law 760
subst 750 550 6 759 761
subst 747 550 520 748 762
refl 7
law 764
subst 746 6 520 763 765
subst 719 582 727 745 766
subst 728 7 727 767 765
+ 5 167
+ 17 520
= 770 1
+ 17 167
= 772 741
+ 107 8
+ 5 108
= 774 775
all 776
spec 34 5 197
spec 777 51 778
spec 773 1 779
subst 771 583 727 739 780
= 716 25
refl 702
law 783
subst 782 149 167 569 784
subst 717 769 727 781 785
subst 717 727 7 768 786
subst 717 7 555 726 787
mp 703 715 788
mp 666 701 789
mp 89 197 790
intro 791
gen 792
mp 143 197 793
intro 794
dne 795
intro 796
gen 797
mp 146 699 798
intro 799
* 219 107
+ 801 1
= 802 128
imp 803 89
all 804
imp 805 89
v n6
* 807 122
+ 808 1
= 809 801
imp 810 89
all 811
imp 812 89
* 5 107
* 122 1
+ 814 815
+ 801 816
= 817 128
spec 811 816 197
* 17 122
+ 820 64
+ 808 821
* 1 107
= 822 823
+ 219 5
= 1 219
+ 807 17
= 1 827
refl 825
law 829
subst 828 825 122 197 830
refl 122
law 832
subst 826 122 825 831 833
* 827 5
+ 820 835
+ 808 836
* 827 1
= 837 838
= 1 524
refl 108
law 841
subst 840 108 17 197 842
subst 500 17 108 843 507
= 837 1
* 1 219
* 107 219
+ 814 847
+ 846 848
+ 64 849
* 825 108
* 827 524
= 1 852
= 852 1
+ 5 219
* 855 513
+ 17 807
+ 5 122
* 857 858
= 859 1
+ 64 814
+ 846 847
+ 861 862
* 5 17
+ 864 820
* 5 807
* 122 807
+ 866 867
+ 865 868
= 869 1
+ 814 862
+ 64 871
+ 820 868
+ 864 873
+ 864 1
= 874 875
+ 866 1
+ 820 877
+ 820 1
+ 866 879
= 878 880
+ 847 8
+ 847 1
+ 5 883
= 882 884
all 885
spec 34 814 197
spec 886 846 887
spec 881 847 888
refl 872
law 890
subst 876 871 849 889 891
+ 865 1
+ 864 879
= 893 894
* 17 107
+ 896 5
+ 897 1
+ 896 8
= 898 899
all 900
spec 23 64 197
spec 901 814 902
spec 895 862 903
subst 870 872 850 892 904
* 5 513
* 219 513
+ 906 907
* 17 858
* 807 858
+ 909 910
= 911 1
+ 861 907
+ 865 910
= 914 893
= 910 1
* 219 1
+ 917 801
* 807 5
+ 919 808
= 920 1
+ 846 801
+ 866 808
= 923 877
* 807 1
* 1 807
= 925 926
spec 66 219 197
spec 927 107 928
refl 922
law 930
subst 924 801 847 929 931
+ 1 808
= 920 933
spec 927 1 928
refl 918
law 936
subst 934 917 846 935 937
subst 921 922 862 932 938
* 807 8
+ 919 925
= 940 941
v n7
* 943 8
* 943 5
* 943 1
+ 945 946
= 944 947
all 948
spec 74 219 197
spec 949 1 950
spec 942 107 951
subst 916 918 862 939 952
refl 913
law 954
subst 915 907 862 953 955
+ 1 910
= 911 957
= 909 1
+ 59 814
+ 69 820
+ 1 820
= 961 962
* 1 17
= 70 964
spec 66 5 197
spec 965 1 966
refl 960
law 968
subst 963 59 64 967 969
* 107 8
+ 130 239
= 971 972
all 973
spec 74 5 197
spec 974 1 975
spec 72 107 976
subst 959 960 861 970 977
refl 908
law 979
subst 958 906 861 978 980
subst 912 913 863 956 981
* 857 1
+ 70 925
= 983 984
* 499 1
+ 239 59
= 986 987
all 988
spec 80 5 197
spec 989 219 990
spec 985 513 991
subst 860 908 863 982 992
subst 860 863 850 905 993
* 855 108
* 857 524
= 996 983
refl 995
law 998
subst 997 108 513 530 999
* 1 524
= 852 1001
+ 807 1
+ 1 807
= 1003 1004
spec 15 219 197
spec 1005 5 1006
refl 851
law 1008
subst 1002 825 855 1007 1009
subst 854 995 856 1000 1010
subst 854 856 850 994 1011
subst 853 851 850 1012 1009
+ 846 814
+ 64 1014
+ 847 1015
+ 866 820
+ 864 1017
+ 867 1018
= 1019 1
+ 847 1014
+ 64 1021
+ 867 1017
+ 864 1023
= 1024 875
= 1023 1
+ 847 814
+ 846 1027
+ 867 820
+ 866 1029
= 1030 877
+ 867 1
+ 1 867
= 1032 1033
spec 15 847 197
spec 1034 814 1035
refl 1028
law 1037
subst 1031 1027 848 1036 1038
+ 867 877
+ 866 1032
= 1040 1041
* 219 943
+ 1043 8
+ 1043 1
+ 5 1045
= 1044 1046
all 1047
spec 34 847 197
spec 1048 846 1049
spec 1042 814 1050
subst 1026 1028 849 1039 1051
refl 1022
law 1053
subst 1025 1021 849 1052 1054
+ 867 875
+ 864 1032
= 1056 1057
spec 1048 64 1049
spec 1058 1014 1059
subst 1020 1022 850 1055 1060
* 825 1
+ 814 1062
+ 847 1063
+ 867 836
= 1065 1032
= 836 1
+ 64 846
+ 814 1068
+ 864 866
+ 820 1070
= 1071 1
+ 814 846
+ 64 1073
+ 820 866
+ 864 1075
= 1076 875
= 879 962
spec 15 814 197
spec 1078 846 1079
refl 1074
law 1081
subst 1077 1073 1014 1080 1082
+ 820 875
= 1084 894
spec 886 64 887
spec 1085 846 1086
subst 1072 1074 1015 1083 1087
= 836 879
= 835 1
* 855 1
* 857 5
= 1092 1
+ 59 917
+ 69 919
= 1095 1
+ 64 917
+ 864 919
= 1098 875
refl 1097
law 1100
subst 1099 917 846 935 1101
+ 1 919
= 1095 1103
refl 1094
law 1105
subst 1104 59 64 967 1106
subst 1096 1097 1068 1102 1107
spec 985 1 991
subst 1093 1094 1068 1108 1109
= 835 64
refl 1062
law 1112
subst 1111 825 855 1007 1113
subst 1090 1091 1068 1110 1114
refl 1063
law 1116
subst 1089 1062 1068 1115 1117
subst 1067 1069 1015 1088 1118
refl 1064
law 1120
subst 1066 1063 1015 1119 1121
+ 1 836
= 837 1123
+ 801 1063
refl 1125
law 1126
subst 1124 801 847 929 1127
subst 845 1064 1016 1122 1128
subst 845 1016 850 1061 1129
subst 845 850 851 1013 1130
subst 839 108 17 844 1131
subst 824 825 122 834 1132
mp 818 819 1133
intro 1134
mp 813 197 1135
intro 1136
gen 1137
mp 111 197 1138
intro 1139
dne 1140
mp 806 197 1141
intro 1142
gen 1143
mp 126 197 1144
intro 1145
dne 1146
intro 1147
intro 1148
gen 1149
gen 1150
gen 1151
gen 1152
mp 140 800 1153
intro 1154
+ 122 8
= 1156 17
spec 468 8 197
+ 219 18
= 1159 1
= 1159 13
= 1 122
+ 219 17
= 1 1163
refl 524
law 1165
subst 1164 524 107 197 1166
refl 107
law 1168
subst 1162 107 524 1167 1169
+ 1 858
+ 524 1
+ 1163 5
= 1 1173
= 1173 1
+ 858 1
+ 17 219
+ 1177 5
= 1178 1
+ 5 527
spec 777 1 778
spec 32 122 1181
+ 5 123
+ 17 825
= 1184 25
+ 1 219
= 324 1186
spec 15 122 197
spec 1187 1 1188
refl 1183
law 1190
subst 1185 123 527 1189 1191
+ 1177 1
+ 17 324
= 1193 1194
+ 499 1
= 1196 774
all 1197
spec 23 5 197
spec 1198 122 1199
spec 1195 1 1200
subst 1179 1183 1180 1192 1201
subst 1179 1180 1171 1182 1202
= 1173 13
spec 1187 5 1188
refl 1172
law 1206
subst 1204 524 858 1205 1207
subst 1175 1176 1171 1203 1208
subst 1174 1172 1171 1209 1207
+ 122 13
+ 5 17
+ 219 1212
= 1213 1
+ 1 524
+ 5 1163
= 1216 8
refl 1215
law 1218
subst 1217 524 858 1205 1219
+ 807 8
+ 5 1003
= 1221 1222
all 1223
spec 34 122 197
spec 1224 1 1225
spec 539 5 1226
subst 1214 1215 1171 1220 1227
= 1159 324
refl 1156
law 1230
subst 1229 8 13 736 1231
subst 1160 1211 1171 1228 1232
subst 1160 1171 1172 1210 1233
subst 1161 524 107 1170 1234
subst 1160 108 17 844 1235
mp 1157 1158 1236
intro 1237
mp 470 197 1238
intro 1239
gen 1240
mp 111 197 1241
intro 1242
dne 1243
mp 423 197 1244
intro 1245
gen 1246
mp 111 197 1247
intro 1248
dne 1249
intro 1250
intro 1251
gen 1252
gen 1253
gen 1254
mp 121 1155 1255
intro 1256
= 555 1
spec 101 0 197
= 638 1
subst 1260 5 1 197 722
mp 1258 1259 1261
intro 1262
intro 1263
gen 1264
gen 1265
mp 106 1257 1266
intro 1267
spec 95 1 197
spec 3 1 197
mp 3 1269 1270
intro 1271
gen 1272
mp 98 1268 1273
intro 1274
= 553 1
spec 90 0 197
mp 1276 1277 559
intro 1278
gen 1279
mp 93 1275 1280
intro 1281
* 69 149
* 5 149
* 17 1284
= 1283 1285
imp 84 1286
all 1287
* 59 0
* 1 0
* 5 1290
= 1289 1291
ind 84
* 69 0
= 1294 1
* 5 0
= 372 70
= 1 1296
mul0 1
law 1299
refl 1290
law 1301
subst 1298 1290 0 1300 1302
refl 1296
law 1304
subst 1297 0 1290 1303 1305
= 1 372
mul0 5
law 1308
subst 1307 1296 0 1309 1305
subst 347 1296 1291 1306 1310
mul0 59
law 1312
subst 1295 0 1291 1311 1313
mp 1292 1293 1314
* 107 17
* 1316 6
= 1317 1
+ 82 69
* 1316 5
+ 1320 1316
= 1321 1
+ 83 69
* 107 69
+ 1324 1316
= 1325 1
+ 59 5
* 17 1327
+ 69 17
* 107 1329
= 1330 239
* 17 6
= 1 1332
mulS 5 1
law 1334
refl 1284
law 1336
subst 1333 1284 1327 1335 1337
refl 1328
law 1339
subst 1331 1327 1284 1338 1340
= 1 1330
+ 69 1
* 107 1343
+ 1324 239
= 1344 1345
* 122 8
+ 339 815
= 1347 1348
all 1349
spec 74 17 197
spec 1350 59 1351
spec 1346 5 1352
subst 1342 1328 1323 1353 1340
subst 1326 1328 1285 1341 1354
+ 1 1316
= 1321 1356
refl 1319
law 1358
subst 1357 82 83 197 1359
subst 1322 1323 1285 1355 1360
mulS 69 1
law 1362
subst 1318 1319 1285 1361 1363
intro 1364
gen 1365
mp 1288 1315 1366
gen 1367
gen 1368
mp 87 1282 1369
intro 1370
+ 107 17
* 1372 5
= 1373 1
* 1 18
* 5 1372
= 1376 1
+ 964 64
+ 814 864
= 1379 1
+ 70 64
+ 130 864
= 1382 301
spec 66 1 197
spec 65 5 1384
refl 1381
law 1386
subst 1383 64 59 1385 1387
+ 1 864
= 1379 1389
spec 65 17 1384
refl 1378
law 1392
subst 1390 964 70 1391 1393
subst 1380 1381 77 1388 1394
* 5 108
+ 814 59
= 1396 1397
spec 74 1 197
spec 73 17 1399
spec 1398 5 1400
subst 1377 1378 77 1395 1401
* 1372 1
* 1 1372
= 1403 1404
spec 66 18 197
spec 1405 1 1406
subst 1374 1375 77 1402 1407
gen 1408
gen 1409
gen 1410
mp 81 1371 1411
intro 1412
* 17 702
* 17 149
+ 69 1415
= 1414 1416
imp 72 1417
all 1418
* 5 553
+ 59 1296
= 1420 1421
ind 72
* 17 555
= 1424 1
= 69 1
+ 59 0
+ 69 0
= 1428 1343
refl 1427
law 1430
subst 1429 0 1296 1310 1431
= 1 1428
add0 59
law 1434
subst 1433 1427 59 1435 1431
subst 1426 1427 1421 1432 1436
= 1424 70
refl 1420
law 1439
subst 1438 553 1 559 1440
subst 1425 59 1421 1437 1441
mp 1422 1423 1442
* 107 716
= 1444 1
* 17 9
s 18
* 107 1447
= 1448 1
+ 68 17
* 107 18
+ 1451 107
= 1452 1
+ 71 17
+ 1316 130
+ 1455 107
= 1456 1
+ 70 17
+ 69 1458
+ 130 107
+ 1316 1460
+ 1316 1
= 1461 1462
* 107 6
= 1 1464
mulS 17 1
law 1466
refl 1415
law 1468
subst 1465 1415 1458 1467 1469
refl 1459
law 1471
subst 1463 1458 1415 1470 1472
+ 1455 1
+ 1316 301
= 1474 1475
* 122 107
+ 1477 5
+ 1478 1
+ 1477 8
= 1479 1480
all 1481
spec 23 69 197
spec 1482 70 1483
spec 1476 17 1484
subst 1457 1459 1416 1473 1485
= 1452 513
refl 1450
law 1488
subst 1487 68 71 197 1489
subst 1453 1454 1416 1486 1490
mulS 17 8
law 1492
subst 1449 1450 1416 1491 1493
= 1444 239
addS 5 1
law 1496
refl 1414
law 1498
subst 1495 702 9 1497 1499
subst 1445 1446 1416 1494 1500
intro 1501
gen 1502
mp 1419 1443 1503
gen 1504
gen 1505
mp 75 1413 1506
intro 1507
* 149 5
= 1284 1509
imp 65 1510
all 1511
= 1290 48
ind 65
= 1296 1
* 0 5
= 1 1516
spec 49 1 197
refl 48
law 1519
subst 1517 48 0 1518 1520
subst 1515 0 48 1521 1300
mp 1513 1514 1522
= 1332 1
= 1329 1
+ 64 5
* 6 17
= 1 1527
spec 62 1 197
spec 61 5 1529
refl 1509
law 1531
subst 1528 1509 1526 1530 1532
= 1329 42
refl 1327
law 1535
subst 1534 59 64 197 1536
subst 1525 1526 1509 1533 1537
subst 1524 1327 1509 1538 1335
intro 1539
gen 1540
mp 1512 1523 1541
gen 1542
mp 67 1508 1543
intro 1544
* 6 149
+ 1284 149
= 1546 1547
imp 61 1548
all 1549
* 149 0
+ 1290 0
= 1551 1552
ind 61
* 6 0
= 1555 1
+ 1296 0
= 1 1557
add0 1290
law 1559
refl 1552
law 1561
subst 1558 1552 1290 1560 1562
subst 347 1290 1552 1563 1303
mul0 149
law 1565
subst 1556 0 1552 1564 1566
mp 1553 1554 1567
* 157 6
= 1569 1
+ 58 6
* 157 5
+ 1572 157
= 1573 1
+ 60 6
+ 69 5
+ 1576 157
= 1577 1
+ 60 5
s 1579
+ 1576 17
s 1581
= 1582 1
+ 1327 1
s 1584
+ 1329 5
s 1586
= 1587 1
+ 1327 149
+ 1329 6
= 1590 704
refl 1589
law 1592
subst 1591 1327 1284 1338 1593
= 1 1590
addS 1327 1
law 1596
subst 1595 1589 1585 1597 1593
subst 1588 1589 1547 1594 1598
= 1582 149
+ 1576 1
+ 1343 5
= 1601 1602
+ 1316 5
+ 1604 1
+ 1462 5
= 1605 1606
all 1607
spec 29 59 197
spec 1608 1 1609
spec 1603 5 1610
refl 1580
law 1612
subst 1600 1579 1584 1611 1613
subst 1583 1585 1547 1599 1614
addS 60 5
law 1616
subst 1578 1580 1547 1615 1617
= 1573 708
refl 1571
law 1620
subst 1619 58 60 197 1621
subst 1574 1575 1547 1618 1622
mulS 6 1
law 1624
subst 1570 1571 1547 1623 1625
intro 1626
gen 1627
mp 1550 1568 1628
gen 1629
mp 63 1545 1630
intro 1631
* 51 149
= 1633 149
imp 56 1634
all 1635
* 51 0
= 1637 0
ind 56
mul0 51
law 1640
mp 1638 1639 1641
* 51 6
= 1643 1
+ 55 51
* 51 5
+ 1646 51
= 1647 1
+ 55 0
s 1649
+ 1646 0
s 1651
= 1652 1
s 55
s 1646
= 1655 149
refl 1654
law 1657
subst 1656 55 1 197 1658
= 1652 149
add0 55
law 1661
refl 1650
law 1663
subst 1660 1649 55 1662 1664
subst 1653 1654 149 1659 1665
addS 55 0
law 1667
subst 1648 1650 149 1666 1668
mulS 51 1
law 1670
subst 1644 1645 149 1669 1671
intro 1672
gen 1673
mp 1636 1642 1674
mp 57 1632 1675
intro 1676
= 427 1
+ 1290 1
+ 1296 5
= 1680 1
= 1680 13
refl 1679
law 1683
subst 1682 1290 0 1300 1684
subst 1681 2 1 1270 1685
mulS 1 0
law 1687
subst 1678 1679 1 1686 1688
gen 1689
mp 54 1677 1690
intro 1691
* 0 149
= 1693 0
imp 49 1694
all 1695
* 0 0
= 1697 0
ind 49
mul0 0
law 1700
mp 1698 1699 1701
* 0 6
= 1703 1
+ 48 0
+ 1516 0
= 1706 1
add0 48
law 1708
subst 1707 48 0 197 1709
mulS 0 1
law 1711
subst 1704 1705 0 1710 1712
intro 1713
gen 1714
mp 1696 1702 1715
mp 50 1692 1716
intro 1717
= 108 25
= 107 17
imp 1719 1720
= 123 8
= 122 5
imp 1722 1723
all 1724
spec 40 17 197
spec 1725 5 1726
spec 1721 1 1727
= 499 1
+ 5 107
= 1730 1
spec 14 5 548
subst 1731 13 8 1732 197
= 108 513
spec 15 17 197
spec 1734 1 1735
subst 1729 42 8 1733 1736
mp 36 1728 1737
intro 1738
gen 1739
gen 1740
gen 1741
mp 47 1718 1742
intro 1743
+ 17 149
= 1745 702
imp 1746 37
imp 38 1747
all 1748
= 555 553
imp 1750 99
ind 38
subst 1260 553 1 559 197
subst 371 555 1 1753 725
intro 1754
mp 1751 1752 1755
s 25
= 1757 9
inj 25 8
law 1759
s 499
= 1761 1
+ 107 6
= 1763 1
subst 1764 702 9 1497 197
= 1 1763
addS 17 1
law 1767
refl 1745
law 1769
subst 1766 1745 1757 1768 1770
subst 1762 1745 9 1765 1771
mp 1758 1760 1772
mp 36 197 1773
intro 1774
intro 1775
gen 1776
mp 1749 1756 1777
gen 1778
gen 1779
mp 41 1744 1780
intro 1781
+ 107 18
= 1783 1
+ 1372 5
= 1785 1
+ 1212 1
+ 17 107
+ 1788 1
+ 17 108
= 1789 1790
spec 1198 17 1199
spec 1791 1 1792
= 1785 13
spec 1734 5 1735
refl 19
law 1796
subst 1794 18 1212 1795 1797
subst 1786 1787 31 1793 1798
= 1 1785
+ 1372 1
+ 107 25
= 1801 1802
= 1172 1156
all 1804
spec 23 17 197
spec 1805 5 1806
spec 1803 1 1807
subst 1800 19 20 1808 1797
subst 1784 19 31 1799 1809
gen 1810
gen 1811
gen 1812
mp 35 1782 1813
intro 1814
+ 17 13
+ 499 17
= 1 1817
spec 1805 1 1806
spec 1197 5 1819
refl 26
law 1821
subst 1818 26 1816 1820 1822
= 1783 108
refl 20
law 1825
subst 1824 8 13 736 1826
subst 1784 1816 26 1823 1827
subst 1786 20 26 1828 1808
gen 1829
gen 1830
gen 1831
mp 30 1815 1832
intro 1833
+ 18 149
+ 17 702
= 1835 1836
imp 21 1837
all 1838
+ 8 0
+ 5 553
= 1840 1841
ind 21
+ 18 0
= 1844 1
= 18 25
= 1 555
refl 553
law 1848
subst 1847 553 1 559 1849
refl 8
law 1851
subst 1846 1 553 1850 1852
add0 8
law 1854
subst 1845 8 1841 1853 1855
mp 1842 1843 1856
+ 1372 6
= 1858 1
s 19
s 1785
= 1861 1
s 20
s 1783
= 1864 1
+ 17 9
+ 107 1447
= 1867 108
= 1 716
subst 1869 702 9 1497 784
refl 1866
law 1871
subst 1868 9 702 1870 1872
= 1 1867
addS 17 8
law 1875
subst 1874 1866 1863 1876 1872
subst 1865 1866 1836 1873 1877
= 1861 149
refl 1860
law 1880
subst 1879 19 20 197 1881
subst 1862 1863 1836 1878 1882
addS 18 1
law 1884
subst 1859 1860 1836 1883 1885
intro 1886
gen 1887
mp 1839 1857 1888
gen 1889
gen 1890
mp 24 1834 1891
intro 1892
+ 149 5
= 702 1894
imp 14 1895
all 1896
= 553 2
ind 14
+ 0 5
= 1 1900
refl 2
law 1902
subst 1901 2 1 1270 1903
subst 1258 1 2 1904 559
mp 1898 1899 1905
= 1447 1
s 13
+ 6 17
= 1 1909
spec 11 1 197
spec 10 5 1911
refl 1894
law 1913
subst 1910 1894 1908 1912 1914
= 1447 149
refl 9
law 1917
subst 1916 8 13 197 1918
subst 1907 1908 1894 1915 1919
subst 717 9 1894 1920 1497
intro 1921
gen 1922
mp 1897 1906 1923
gen 1924
mp 16 1893 1925
intro 1926
+ 6 149
s 702
= 1928 1929
imp 10 1930
all 1931
+ 149 0
= 1933 554
ind 10
+ 6 0
= 1936 1
subst 668 1 553 1850 691
add0 149
law 1939
subst 1937 149 554 1938 1940
mp 1934 1935 1941
+ 157 6
= 1943 1
s 7
s 718
= 1946 1
s 9
s 1447
= 1949 149
refl 1948
law 1951
subst 1950 9 702 1870 1952
= 1946 149
refl 1945
law 1955
subst 1954 7 9 197 1956
subst 1947 1948 1929 1953 1957
addS 6 1
law 1959
subst 1944 1945 1929 1958 1960
intro 1961
gen 1962
mp 1932 1942 1963
gen 1964
mp 12 1927 1965
intro 1966
+ 0 149
= 1968 149
imp 3 1969
all 1970
+ 0 0
= 1972 0
ind 3
add0 0
law 1975
mp 1973 1974 1976
+ 0 6
= 1978 1
s 2
s 1900
= 1981 149
refl 1980
law 1983
subst 1982 2 1 197 1984
addS 0 1
law 1986
subst 1979 1980 149 1985 1987
intro 1988
gen 1989
mp 1971 1977 1990
mp 4 1967 1991"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))))))) :=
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
