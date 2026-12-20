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
  peanis_table% "v n3
v n4
* 0 1
v n2
v n1
* 3 4
+ 2 5
z
s 7
v n0
* 3 9
+ 8 10
= 6 11
bot
imp 12 13
all 14
imp 15 13
imp 16 13
all 17
imp 18 13
* 4 9
= 20 0
imp 21 13
all 22
imp 23 13
= 20 3
imp 25 13
all 26
imp 27 13
= 9 8
imp 28 29
imp 24 30
all 31
imp 19 32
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
= 55 5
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
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
* 132 17
+ 138 1
* 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
+ 117 5
+ 151 1
= 152 18
imp 153 89
all 154
imp 155 89
imp 156 122
all 157
all 158
all 159
s 17
+ 161 1
= 162 6
imp 163 89
all 164
imp 165 89
imp 113 166
all 167
all 168
= 7 5
imp 170 89
all 171
imp 172 89
imp 173 89
all 174
= 1 0
imp 176 89
s 1
= 5 178
imp 179 89
all 180
imp 181 89
imp 177 182
all 183
imp 113 89
= 8 17
imp 186 89
all 187
imp 188 89
imp 185 189
all 190
all 191
imp 109 89
= 162 5
imp 194 89
all 195
imp 196 89
imp 193 197
imp 113 198
all 199
all 200
imp 189 109
imp 113 202
all 203
all 204
+ 51 1
= 206 5
imp 207 89
all 208
imp 209 89
= 25 69
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
= 70 5
imp 218 89
all 219
imp 220 89
imp 177 113
imp 221 222
all 223
all 224
= 48 5
imp 226 89
all 227
imp 228 89
imp 229 176
all 230
= 59 17
imp 232 89
all 233
imp 234 89
imp 235 109
imp 221 236
all 237
all 238
= 59 51
imp 240 89
all 241
imp 242 89
= 1 51
imp 243 244
all 245
= 8 0
imp 247 89
all 248
imp 249 89
imp 250 176
all 251
* 117 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 18
imp 258 89
all 259
imp 260 89
= 253 5
imp 262 89
all 263
imp 264 89
imp 261 265
imp 257 266
all 267
all 268
all 269
imp 261 257
imp 265 271
all 272
all 273
all 274
+ 17 140
+ 0 253
= 276 277
imp 278 89
all 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 221
all 285
all 286
v n5
* 288 5
+ 132 289
* 288 1
+ 117 291
= 290 292
imp 293 89
all 294
imp 295 89
imp 296 89
all 297
imp 298 89
+ 117 289
+ 17 291
= 300 301
imp 302 89
all 303
imp 304 89
imp 305 89
all 306
imp 307 89
= 290 301
imp 309 89
all 310
imp 311 89
imp 312 89
all 313
imp 314 89
imp 308 315
imp 299 316
all 317
all 318
all 319
all 320
* 132 5
+ 117 322
* 132 1
+ 17 324
= 323 325
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
+ 17 322
+ 117 324
= 333 334
imp 335 89
all 336
imp 337 89
imp 338 89
all 339
imp 340 89
imp 332 341
all 342
all 343
all 344
= 324 117
imp 346 89
all 347
imp 348 89
imp 332 308
imp 349 350
all 351
all 352
all 353
all 354
imp 221 284
all 356
all 357
= 253 69
imp 359 89
all 360
imp 361 89
imp 257 362
all 363
all 364
all 365
hyp
spec 245 1 367
+ 51 69
+ 0 70
= 369 370
imp 371 89
all 372
imp 373 89
imp 374 89
all 375
imp 376 89
spec 286 1 367
spec 285 51 378
* 132 288
+ 380 69
= 381 370
imp 382 89
all 383
imp 384 89
imp 385 89
all 386
imp 387 89
+ 380 70
= 369 389
imp 390 89
all 391
imp 392 89
imp 393 89
all 394
imp 395 89
+ 51 140
v n6
* 288 398
+ 399 253
= 397 400
imp 401 89
all 402
imp 403 89
imp 404 89
all 405
imp 406 89
+ 399 140
+ 17 253
= 408 409
imp 410 89
all 411
imp 412 89
imp 413 89
all 414
imp 415 89
= 397 409
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 416 423
imp 407 424
+ 51 322
= 426 334
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
= 426 325
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 332 440
imp 433 441
all 442
* 17 117
spec 320 1 367
spec 319 51 445
spec 443 444 446
spec 425 0 447
+ 51 70
= 381 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
= 276 400
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 416 463
spec 344 1 367
spec 343 444 465
spec 464 51 466
+ 380 140
+ 51 253
= 468 469
imp 470 89
all 471
imp 472 89
imp 473 89
all 474
imp 475 89
= 70 117
imp 477 89
all 478
imp 479 89
+ 399 322
= 481 325
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 488 416
imp 480 489
= 253 132
imp 491 89
all 492
imp 493 89
imp 308 332
imp 494 495
all 496
spec 354 1 367
spec 353 5 498
spec 497 444 499
spec 490 51 500
mp 235 501 367
mp 476 502 367
mp 456 467 503
mp 396 448 504
* 117 132
= 59 506
imp 507 89
all 508
imp 509 89
spec 357 1 367
spec 356 444 511
= 59 117
imp 513 89
all 514
imp 515 89
= 70 132
imp 517 89
all 518
imp 519 89
= 70 322
imp 521 89
all 522
imp 523 89
imp 520 524
spec 365 1 367
spec 364 17 526
spec 525 117 527
mp 516 528 367
mp 510 512 529
mp 388 505 530
mp 377 379 531
mp 243 368 532
intro 533
intro 534
gen 535
intro 536
gen 537
gen 538
gen 539
intro 540
* 117 17
= 324 542
imp 543 89
all 544
imp 545 89
* 117 64
= 547 69
spec 544 64 367
* 5 17
* 132 550
= 551 1
* 253 5
* 322 17
* 1 17
= 554 555
refl 553
law 557
subst 556 253 17 367 558
= 1 554
* 322 1
* 132 59
= 561 562
* 289 1
* 288 59
= 564 565
all 566
spec 86 117 367
spec 567 1 568
spec 563 5 569
subst 560 553 547 570 558
subst 552 553 69 559 571
mp 548 549 572
intro 573
mp 546 367 574
intro 575
gen 576
mp 256 367 577
intro 578
dne 579
intro 580
gen 581
gen 582
gen 583
mp 366 541 584
intro 585
+ 0 324
= 323 587
imp 588 89
all 589
imp 590 89
imp 591 89
all 592
imp 593 89
* 117 0
+ 17 595
= 596 277
imp 597 89
all 598
imp 599 89
spec 592 0 367
* 17 0
+ 5 602
= 603 370
spec 598 1 367
= 596 1
= 17 1
= 140 1
+ 0 140
= 1 609
= 609 1
+ 0 555
spec 3 555 367
= 609 2
* 1 117
= 253 615
spec 66 17 367
spec 616 1 617
refl 370
law 619
subst 614 70 555 618 620
subst 611 612 555 613 621
subst 610 370 555 622 620
subst 608 555 370 623 618
= 1 140
refl 70
law 626
subst 625 70 5 367 627
subst 607 70 370 624 628
+ 5 0
add0 5
law 631
= 596 25
mul0 17
law 634
refl 603
law 636
subst 633 602 0 635 637
subst 606 630 5 632 638
subst 606 5 370 629 639
mp 604 605 640
intro 641
mp 600 601 642
intro 643
mp 594 367 644
intro 645
gen 646
mp 220 367 647
intro 648
dne 649
intro 650
gen 651
gen 652
mp 358 586 653
intro 654
* 398 5
+ 132 656
* 398 1
+ 117 658
= 657 659
imp 660 89
all 661
imp 662 89
imp 663 89
all 664
imp 665 89
v n7
* 667 5
+ 288 668
* 667 1
+ 132 670
= 669 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
v n8
* 679 5
+ 398 680
* 679 1
+ 288 682
= 681 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
* 667 542
+ 288 691
= 692 671
imp 693 89
all 694
imp 695 89
spec 688 69 367
* 398 69
+ 132 698
* 398 70
+ 117 700
= 699 701
spec 694 70 367
= 692 1
* 398 17
* 705 5
+ 132 706
* 667 117
* 708 17
+ 288 709
= 710 1
+ 288 705
= 712 1
= 657 1
* 705 1
+ 117 715
* 708 5
+ 132 717
= 718 1
* 17 398
* 1 720
+ 721 117
* 667 140
+ 132 723
= 1 724
= 724 1
+ 117 721
+ 1 132
= 133 728
spec 15 117 367
spec 729 721 730
= 724 133
= 723 1
* 398 555
* 5 117
* 667 735
= 736 1
* 1 705
* 5 708
= 739 59
* 1 667
= 670 741
spec 66 398 367
spec 742 17 743
refl 738
law 745
subst 740 705 720 744 746
* 1 398
* 748 17
* 5 667
* 750 1
* 5 670
= 751 752
spec 86 1 367
spec 85 398 754
spec 753 17 755
* 658 17
* 668 117
= 758 615
spec 742 1 743
refl 757
law 761
subst 759 658 748 760 762
= 1 758
* 668 1
* 667 59
= 765 766
* 680 1
* 679 59
= 768 769
all 770
spec 86 398 367
spec 771 1 772
spec 767 17 773
subst 764 757 734 774 762
subst 737 757 749 763 775
subst 737 749 738 756 776
subst 737 738 721 747 777
= 723 670
refl 700
law 780
subst 779 70 555 618 781
subst 733 734 721 778 782
refl 701
law 784
subst 732 700 721 783 785
subst 726 727 722 731 786
subst 725 701 722 787 785
= 718 133
= 717 1
* 720 1
* 117 667
* 792 5
= 793 1
* 17 748
* 117 750
= 796 1
* 555 398
* 735 1
* 5 253
= 799 800
spec 85 17 754
spec 801 398 802
* 70 398
* 140 667
= 805 741
refl 804
law 807
subst 806 70 555 618 808
= 1 805
* 140 1
* 117 59
= 811 812
all 563
spec 86 17 367
spec 814 1 815
spec 813 398 816
subst 810 804 795 817 808
subst 797 804 798 809 818
subst 797 798 721 803 819
* 17 658
* 117 668
= 822 253
refl 821
law 824
subst 823 658 748 760 825
* 792 1
* 117 670
= 827 828
spec 814 398 815
spec 829 1 830
subst 794 821 795 826 831
subst 794 795 721 820 832
= 717 64
refl 715
law 835
subst 834 705 720 744 836
subst 790 791 721 833 837
refl 716
law 839
subst 789 715 721 838 840
subst 719 727 722 731 841
subst 719 722 701 788 842
+ 132 64
= 657 844
= 1 708
refl 705
law 847
subst 846 705 288 367 848
refl 292
law 850
subst 845 288 705 849 851
subst 714 716 701 843 852
subst 713 292 701 853 367
+ 288 555
= 710 855
refl 707
law 857
subst 856 705 288 367 858
subst 711 290 701 854 859
* 5 720
+ 861 132
= 1 710
+ 132 861
+ 288 1
+ 1 288
= 865 866
spec 15 132 367
spec 867 861 868
= 710 865
= 709 1
* 720 5
* 792 17
= 873 1
* 5 398
* 17 875
* 17 667
* 117 877
= 878 1
* 550 398
* 444 1
* 17 253
= 881 882
all 813
spec 86 5 367
spec 884 17 885
spec 883 398 886
* 69 398
* 542 667
= 889 741
spec 616 5 617
refl 888
law 892
subst 890 69 550 891 893
= 1 889
* 542 1
* 117 70
= 896 897
spec 814 5 815
spec 898 398 899
subst 895 888 876 900 893
subst 879 888 880 894 901
subst 879 880 861 887 902
* 17 656
* 667 17
* 117 905
= 906 253
spec 742 5 743
refl 904
law 909
subst 907 656 875 908 910
spec 829 5 830
subst 874 904 876 911 912
subst 874 876 861 903 913
= 709 555
refl 706
law 916
subst 915 705 720 744 917
subst 871 872 861 914 918
subst 870 706 861 919 858
subst 711 864 862 869 920
subst 863 707 862 921 858
= 692 865
= 691 1
* 398 550
* 667 444
= 926 1
* 5 705
* 17 708
= 929 70
refl 928
law 931
subst 930 705 720 744 932
* 875 17
* 877 1
* 17 670
= 935 936
spec 884 398 885
spec 937 17 938
* 656 17
* 905 117
= 941 615
refl 940
law 943
subst 942 656 875 908 944
= 1 941
* 905 1
* 667 70
= 947 948
spec 771 5 772
spec 949 17 950
subst 946 940 925 951 944
subst 927 940 934 945 952
subst 927 934 928 939 953
subst 927 928 861 933 954
= 691 670
refl 698
law 957
subst 956 69 550 891 958
subst 924 925 861 955 959
refl 699
law 961
subst 923 698 861 960 962
subst 704 864 862 869 963
subst 704 862 707 922 964
subst 704 707 701 860 965
mp 702 703 966
intro 967
mp 696 697 968
intro 969
mp 690 367 970
intro 971
gen 972
mp 295 367 973
intro 974
dne 975
mp 678 367 976
intro 977
gen 978
mp 298 367 979
intro 980
dne 981
mp 666 367 982
intro 983
gen 984
mp 348 367 985
intro 986
dne 987
intro 988
intro 989
gen 990
gen 991
gen 992
gen 993
mp 355 655 994
intro 995
+ 132 291
= 300 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
+ 288 658
= 657 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
spec 1010 1 367
= 325 323
spec 999 5 367
* 288 17
+ 132 1016
= 1 1017
refl 323
law 1019
subst 1018 323 325 367 1020
mp 1014 1015 1021
intro 1022
mp 1001 1013 1023
intro 1024
mp 1012 367 1025
intro 1026
gen 1027
mp 328 367 1028
intro 1029
dne 1030
mp 1004 367 1031
intro 1032
gen 1033
mp 331 367 1034
intro 1035
dne 1036
intro 1037
gen 1038
gen 1039
gen 1040
mp 345 996 1041
intro 1042
+ 288 656
= 1044 659
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
+ 398 668
= 1052 671
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
+ 667 680
= 1060 683
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
v n9
* 1068 5
+ 679 1069
* 1068 1
+ 398 1071
= 1070 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
+ 132 17
* 679 1080
+ 667 1081
= 1082 683
imp 1083 89
all 1084
imp 1085 89
spec 1077 151 367
* 667 151
+ 398 1088
* 667 25
+ 132 1090
= 1089 1091
spec 1084 25 367
= 1082 1
+ 398 708
+ 1095 668
* 679 132
+ 667 1097
* 679 17
+ 1098 1099
= 1100 1
+ 288 905
+ 1102 668
* 679 117
+ 398 1104
+ 1105 1099
= 1106 1
+ 669 905
+ 398 1099
+ 1109 1104
= 1110 1
+ 671 905
+ 288 680
+ 1113 1104
= 1114 1
+ 877 132
+ 741 1116
* 679 151
+ 288 1118
= 1 1119
= 1119 1
+ 741 877
+ 132 1122
* 5 679
* 117 679
+ 1124 1125
+ 288 1126
= 1127 1
+ 132 877
+ 741 1129
+ 288 1125
+ 1124 1131
+ 1124 1
= 1132 1133
spec 867 877 868
refl 1130
law 1136
subst 1134 1129 1116 1135 1137
+ 288 1133
+ 1124 865
= 1139 1140
+ 398 8
+ 398 1
+ 5 1143
= 1142 1144
all 1145
spec 34 132 367
spec 1146 741 1147
spec 1141 877 1148
subst 1128 1130 1117 1138 1149
= 1119 865
= 1118 1
* 667 42
+ 5 117
* 679 1154
= 1155 1
+ 670 905
+ 680 1104
= 1158 1
+ 741 905
+ 1124 1104
= 1161 1133
* 1 679
= 682 1163
spec 66 667 367
spec 1164 17 1165
refl 1160
law 1167
subst 1162 905 877 1166 1168
+ 1 1104
= 1158 1170
spec 1164 1 1165
refl 1157
law 1173
subst 1171 670 741 1172 1174
subst 1159 1160 1122 1169 1175
* 679 8
+ 680 682
= 1177 1178
* 1068 8
+ 1069 1071
= 1180 1181
all 1182
spec 74 667 367
spec 1183 1 1184
spec 1179 17 1185
subst 1156 1157 1122 1176 1186
= 1118 682
+ 1 117
= 118 1189
spec 15 17 367
spec 1190 1 1191
refl 1090
law 1193
subst 1188 25 42 1192 1194
subst 1152 1153 1122 1187 1195
refl 1091
law 1197
subst 1151 1090 1122 1196 1198
subst 1121 1123 1117 1150 1199
subst 1120 1091 1117 1200 1198
+ 741 132
+ 1202 877
+ 1124 288
+ 1204 1125
= 1205 1
+ 1204 1
= 1207 1140
* 17 1068
+ 1209 5
+ 1210 1
+ 1209 8
= 1211 1212
all 1213
spec 23 741 367
spec 1214 132 1215
spec 1208 877 1216
subst 1206 1130 1117 1138 1217
+ 1202 905
+ 1204 1104
= 1220 1207
refl 1219
law 1222
subst 1221 905 877 1166 1223
= 1114 1170
= 1113 1
+ 132 741
spec 867 741 868
= 1113 865
refl 671
law 1230
subst 1229 670 741 1172 1231
subst 1226 1227 1202 1228 1232
refl 1112
law 1234
subst 1225 671 1202 1233 1235
subst 1115 1219 1203 1224 1236
subst 1115 1203 1117 1218 1237
subst 1115 1117 1091 1201 1238
= 1110 1170
refl 1108
law 1241
subst 1240 669 671 367 1242
subst 1111 1112 1091 1239 1243
+ 877 288
+ 750 1245
= 1 1110
+ 750 288
+ 1248 877
* 17 679
+ 1250 398
+ 1251 1125
= 1252 1
+ 288 877
+ 750 1254
+ 398 1125
+ 1250 1256
+ 1250 1
= 1257 1258
+ 1 398
= 1143 1260
spec 15 288 367
spec 1261 877 1262
refl 1255
law 1264
subst 1259 1254 1245 1263 1265
+ 1251 1
+ 1250 1143
= 1267 1268
* 117 1068
+ 1270 5
+ 1271 1
+ 1270 8
= 1272 1273
all 1274
spec 23 750 367
spec 1275 288 1276
spec 1269 877 1277
subst 1253 1255 1246 1266 1278
+ 1248 905
+ 1251 1104
= 1281 1267
refl 1280
law 1283
subst 1282 905 877 1166 1284
= 1109 1
+ 288 750
spec 1261 750 1262
= 1109 1143
spec 1164 5 1165
refl 669
law 1291
subst 1289 668 750 1290 1292
subst 1286 1287 1248 1288 1293
subst 1240 669 1248 1294 1242
subst 1111 1280 1249 1285 1295
subst 1111 1249 1246 1279 1296
subst 1247 1108 1246 1297 1242
+ 1245 750
+ 1125 398
+ 1300 1250
= 1301 1
+ 877 1248
+ 1125 1258
+ 1125 1
+ 1250 1305
= 1304 1306
* 132 1068
+ 1308 8
+ 1308 1
+ 5 1310
= 1309 1311
all 1312
spec 34 877 367
spec 1313 750 1314
spec 1307 288 1315
+ 877 1287
+ 398 1250
+ 1125 1318
= 1319 1305
refl 1317
law 1321
subst 1320 1287 1248 1288 1322
+ 1300 1
+ 1125 1143
= 1324 1325
+ 1308 5
+ 1327 1
= 1328 1309
all 1329
spec 23 877 367
spec 1330 288 1331
spec 1326 750 1332
subst 1302 1317 1303 1323 1333
subst 1302 1303 1246 1316 1334
+ 1245 668
+ 1300 1099
= 1337 1324
refl 1336
law 1339
subst 1338 668 750 1290 1340
+ 1 1099
= 1106 1342
= 1105 1
= 1105 1143
refl 1102
law 1346
subst 1345 905 877 1166 1347
subst 1344 1254 1245 1263 1348
refl 1103
law 1350
subst 1343 1102 1245 1349 1351
subst 1107 1336 1299 1341 1352
subst 1107 1299 1246 1335 1353
subst 1107 1246 1108 1298 1354
subst 1107 1108 1091 1244 1355
= 1100 1342
refl 1096
law 1358
subst 1357 1095 1102 367 1359
subst 1101 1103 1091 1356 1360
+ 792 398
+ 750 1362
= 1 1100
+ 1362 750
* 132 679
+ 1366 667
+ 1367 1250
= 1368 1
+ 750 398
+ 792 1370
+ 1366 1258
+ 1366 1
+ 1250 1373
= 1372 1374
* 288 1068
+ 1376 8
+ 1376 1
+ 5 1378
= 1377 1379
all 1380
spec 34 792 367
spec 1381 750 1382
spec 1375 398 1383
+ 398 750
+ 792 1385
+ 667 1250
+ 1366 1387
= 1388 1373
+ 667 1
+ 1 667
= 1390 1391
spec 15 398 367
spec 1392 750 1393
refl 1386
law 1395
subst 1389 1385 1370 1394 1396
+ 1367 1
+ 1366 1390
= 1398 1399
+ 1376 5
+ 1401 1
= 1402 1377
all 1403
spec 23 792 367
spec 1404 398 1405
spec 1400 750 1406
subst 1369 1386 1371 1397 1407
subst 1369 1371 1363 1384 1408
+ 1362 668
+ 1367 1099
= 1411 1398
refl 1410
law 1413
subst 1412 668 750 1290 1414
= 1098 1
+ 398 792
spec 1392 792 1393
= 1098 1390
spec 1164 117 1165
refl 1095
law 1421
subst 1419 708 792 1420 1422
subst 1416 1417 1362 1418 1423
subst 1357 1095 1362 1424 1359
subst 1101 1410 1365 1415 1425
subst 1101 1365 1363 1409 1426
subst 1364 1096 1363 1427 1359
+ 750 792
+ 398 1429
+ 1250 1366
+ 667 1431
= 1432 1
+ 750 1417
+ 667 1366
+ 1250 1435
= 1436 1258
refl 1434
law 1438
subst 1437 1417 1362 1418 1439
+ 667 1258
+ 1250 1390
= 1441 1442
+ 679 8
+ 679 1
+ 5 1445
= 1444 1446
all 1447
spec 34 398 367
spec 1448 750 1449
spec 1443 792 1450
subst 1433 1434 1363 1440 1451
= 1082 1390
= 1081 1
* 667 1154
+ 17 132
* 679 1456
= 1457 1
+ 668 708
+ 1099 1097
= 1460 1
+ 750 708
+ 1250 1097
= 1463 1258
refl 1462
law 1465
subst 1464 708 792 1420 1466
+ 1 1097
= 1460 1468
refl 1459
law 1470
subst 1469 668 750 1290 1471
subst 1461 1462 1429 1467 1472
* 679 25
+ 1099 682
= 1474 1475
spec 1183 5 1184
spec 1476 117 1477
subst 1458 1459 1429 1473 1478
= 1081 682
spec 729 5 730
refl 1088
law 1482
subst 1480 151 1154 1481 1483
subst 1454 1455 1429 1479 1484
refl 1089
law 1486
subst 1453 1088 1429 1485 1487
subst 1094 1430 1363 1452 1488
subst 1094 1363 1096 1428 1489
subst 1094 1096 1091 1361 1490
mp 1092 1093 1491
intro 1492
mp 1086 1087 1493
intro 1494
mp 1079 367 1495
intro 1496
gen 1497
mp 674 367 1498
intro 1499
dne 1500
mp 1067 367 1501
intro 1502
gen 1503
mp 677 367 1504
intro 1505
dne 1506
mp 1059 367 1507
intro 1508
gen 1509
mp 295 367 1510
intro 1511
dne 1512
mp 1051 367 1513
intro 1514
gen 1515
mp 298 367 1516
intro 1517
dne 1518
intro 1519
intro 1520
gen 1521
gen 1522
gen 1523
gen 1524
mp 321 1043 1525
intro 1526
+ 117 138
= 324 1528
imp 1529 89
all 1530
imp 1531 89
= 324 138
imp 1533 89
all 1534
imp 1535 89
= 291 5
imp 1537 89
all 1538
imp 1539 89
+ 132 5
= 291 1541
imp 1542 89
all 1543
imp 1544 89
= 291 132
imp 1546 89
all 1547
imp 1548 89
imp 1545 1549
imp 1540 1550
= 658 5
imp 1552 89
all 1553
imp 1554 89
= 658 18
imp 1556 89
all 1557
imp 1558 89
= 658 17
imp 1560 89
all 1561
imp 1562 89
imp 1559 1563
imp 1555 1564
all 1565
spec 274 117 367
spec 1566 17 1567
spec 1551 140 1568
= 140 140
spec 1534 5 367
refl 140
law 1572
mp 1570 1571 1573
intro 1574
mp 1536 1569 1575
= 253 276
spec 1530 1 367
= 322 1
= 1 1528
refl 276
law 1581
subst 1580 276 277 367 1582
+ 0 322
= 1 1584
= 1584 1
+ 0 615
spec 3 615 367
= 1584 2
* 1 132
= 324 1590
spec 66 117 367
spec 1591 1 1592
refl 277
law 1594
subst 1589 253 615 1593 1595
subst 1586 1587 615 1588 1596
subst 1585 277 615 1597 1595
subst 1579 615 277 1598 1593
subst 1579 277 276 1583 1599
mp 1577 1578 1600
intro 1601
mp 1532 1576 1602
mp 349 367 1603
intro 1604
gen 1605
mp 280 367 1606
intro 1607
dne 1608
mp 257 367 1609
intro 1610
gen 1611
mp 283 367 1612
intro 1613
dne 1614
intro 1615
gen 1616
gen 1617
mp 287 1527 1618
intro 1619
+ 5 17
= 253 1621
imp 1622 89
all 1623
imp 1624 89
= 324 17
imp 1626 89
all 1627
imp 1628 89
= 324 18
imp 1630 89
all 1631
imp 1632 89
= 324 5
imp 1634 89
all 1635
imp 1636 89
imp 1633 1637
imp 1629 1638
= 291 17
imp 1640 89
all 1641
imp 1642 89
= 291 18
imp 1644 89
all 1645
imp 1646 89
imp 1647 1540
imp 1643 1648
all 1649
spec 269 17 367
spec 1650 1 1651
spec 1639 5 1652
mp 265 1653 367
= 25 42
spec 15 5 367
spec 1655 1 1656
subst 1637 8 13 1657 367
mp 1625 1654 1658
intro 1659
intro 1660
gen 1661
gen 1662
gen 1663
mp 275 1620 1664
intro 1665
+ 117 17
= 324 1667
imp 1668 89
all 1669
= 291 117
imp 1671 89
all 1672
imp 1673 89
+ 132 117
+ 1675 1
= 1676 132
imp 1677 89
all 1678
imp 1679 89
= 17 0
= 1 117
refl 17
law 1683
subst 1682 17 0 367 1684
spec 97 132 367
subst 1555 0 17 1685 1686
intro 1687
= 118 0
imp 1689 89
all 1690
imp 1691 89
spec 251 17 367
+ 117 132
+ 1694 1
+ 0 132
= 1695 1696
imp 1697 89
all 1698
imp 1699 89
+ 1541 1
+ 0 5
= 1701 1702
imp 1703 89
all 1704
imp 1705 89
= 133 0
imp 1707 89
all 1708
imp 1709 89
imp 1706 1710
+ 288 5
+ 1712 1
= 1713 18
imp 1714 89
all 1715
imp 1716 89
= 865 17
imp 1718 89
all 1719
imp 1720 89
imp 1717 1721
all 1722
spec 159 17 367
spec 1723 0 1724
spec 1711 117 1725
= 1676 1696
imp 1727 89
all 1728
imp 1729 89
= 1695 1675
imp 1731 89
all 1732
imp 1733 89
+ 132 288
+ 1735 1
+ 288 132
= 1736 1737
imp 1738 89
all 1739
imp 1740 89
+ 1737 1
= 1742 5
imp 1743 89
all 1744
imp 1745 89
= 1736 5
imp 1747 89
all 1748
imp 1749 89
imp 1746 1750
imp 1741 1751
+ 0 117
+ 288 398
+ 1754 1
= 1755 17
imp 1756 89
all 1757
imp 1758 89
= 1755 5
imp 1760 89
all 1761
imp 1762 89
imp 113 1763
imp 1759 1764
all 1765
+ 17 117
spec 130 1767 367
spec 1766 1667 1768
spec 1752 1753 1769
= 1767 1667
= 1694 1
imp 1772 1750
spec 115 1767 367
spec 1773 1667 1774
= 1 1675
spec 729 17 730
refl 1667
law 1778
subst 1776 1667 1767 1777 1779
mp 1771 1775 1780
mp 1734 1770 1781
= 133 1696
imp 1783 89
all 1784
imp 1785 89
= 1742 288
imp 1787 89
all 1788
imp 1789 89
= 865 5
imp 1791 89
all 1792
imp 1793 89
imp 1794 1746
imp 1790 1795
+ 398 288
+ 1797 1
= 1798 17
imp 1799 89
all 1800
imp 1801 89
= 1798 5
imp 1803 89
all 1804
imp 1805 89
imp 113 1806
imp 1802 1807
all 1808
spec 130 1667 367
spec 1809 117 1810
spec 1796 1753 1811
mp 1680 1812 367
= 117 1753
= 132 1
imp 1815 1794
spec 115 117 367
spec 1816 1753 1817
= 1 1696
spec 3 117 367
refl 1753
law 1821
subst 1819 1753 117 1820 1822
mp 1814 1818 1823
mp 1786 1813 1824
mp 1730 1782 1825
mp 1700 1726 1826
mp 1692 1693 1827
mp 1681 1688 1828
intro 1829
+ 289 1
= 1831 132
imp 1832 89
all 1833
imp 1834 89
= 1676 289
imp 1836 89
all 1837
imp 1838 89
= 1742 705
imp 1840 89
all 1841
imp 1842 89
+ 705 1
= 1844 5
imp 1845 89
all 1846
imp 1847 89
imp 1848 1746
imp 1843 1849
spec 1809 324 1810
spec 1850 117 1851
= 1667 324
= 1675 1
imp 1854 1746
spec 115 1667 367
spec 1855 324 1856
= 1 289
refl 324
law 1859
subst 1858 324 1667 367 1860
mp 1853 1857 1861
mp 1839 1852 1862
+ 1016 1
= 1864 132
imp 1865 89
all 1866
imp 1867 89
= 1831 1016
imp 1869 89
all 1870
imp 1871 89
* 398 117
= 1844 1873
imp 1874 89
all 1875
imp 1876 89
+ 1873 1
= 1878 5
imp 1879 89
all 1880
imp 1881 89
imp 1882 1848
imp 1877 1883
+ 708 1
= 1885 17
imp 1886 89
all 1887
imp 1888 89
= 1885 5
imp 1890 89
all 1891
imp 1892 89
imp 113 1893
imp 1889 1894
all 1895
spec 130 324 367
spec 1896 322 1897
spec 1884 117 1898
= 865 288
imp 1900 89
all 1901
imp 1902 89
= 1143 398
imp 1904 89
all 1905
imp 1906 89
= 1844 656
imp 1908 89
all 1909
imp 1910 89
imp 113 1911
imp 1907 1912
= 1390 667
imp 1914 89
all 1915
imp 1916 89
+ 905 1
= 1918 668
imp 1919 89
all 1920
imp 1921 89
imp 113 1922
imp 1917 1923
all 1924
= 1445 117
imp 1926 89
all 1927
imp 1928 89
+ 1099 1
= 1930 140
imp 1931 89
all 1932
imp 1933 89
imp 113 1934
imp 1929 1935
all 1936
all 1937
spec 149 132 367
spec 1938 132 1939
spec 1925 1 1940
spec 1913 5 1941
spec 102 132 367
mp 1903 1942 1943
imp 126 89
= 8 117
imp 1946 89
all 1947
imp 1948 89
imp 1945 1949
spec 191 5 367
spec 1950 1 1951
mp 185 1952 367
mp 189 1944 1953
mp 1872 1899 1954
= 322 117
= 1016 1
imp 1957 1882
spec 115 322 367
spec 1958 117 1959
mp 1956 1960 367
mp 1868 1955 1961
mp 1835 1863 1962
mp 1680 1830 1963
mp 1674 367 1964
intro 1965
= 658 132
imp 1967 89
all 1968
imp 1969 89
spec 1968 1 367
= 997 1675
+ 1 656
= 1973 728
= 656 132
imp 1974 1975
+ 1 905
= 1977 13
= 905 5
imp 1978 1979
all 1980
spec 46 291 367
spec 1981 117 1982
spec 1976 132 1983
= 1044 1
+ 1016 291
+ 1873 656
= 1987 1
* 288 25
* 398 151
= 1990 1
= 1990 658
refl 1989
law 1993
subst 1992 25 5 367 1994
subst 1991 289 1675 367 1995
= 1 1990
* 398 118
+ 1873 658
= 1998 1999
* 667 8
+ 668 670
= 2001 2002
all 2003
spec 74 288 367
spec 2004 17 2005
spec 2000 1 2006
subst 1997 1989 1986 2007 1994
subst 1988 1989 1675 1996 2008
= 1044 1973
= 1 1873
refl 1016
law 2012
subst 2011 1016 132 367 2013
refl 997
law 2015
subst 2010 132 1016 2014 2016
subst 1985 1986 1675 2009 2017
mp 1972 1984 2018
mp 1671 1971 2019
intro 2020
mp 1970 367 2021
intro 2022
gen 2023
mp 112 367 2024
intro 2025
dne 2026
mp 1674 367 2027
intro 2028
mp 185 1966 2029
intro 2030
dne 2031
mp 1674 367 2032
intro 2033
gen 2034
mp 1670 367 2035
intro 2036
dne 2037
mp 1629 367 2038
intro 2039
gen 2040
mp 256 367 2041
intro 2042
dne 2043
intro 2044
intro 2045
gen 2046
gen 2047
gen 2048
mp 270 1666 2049
intro 2050
spec 204 1 367
spec 203 0 2052
mp 250 2053 367
spec 107 1 367
mp 107 2054 2055
intro 2056
gen 2057
mp 252 2051 2058
intro 2059
spec 238 1 367
spec 237 51 2061
mp 243 2062 367
spec 92 1 367
mp 92 2063 2064
intro 2065
gen 2066
mp 246 2060 2067
intro 2068
= 5 0
imp 2070 89
imp 1949 607
imp 126 2072
spec 204 5 367
spec 2073 1 2074
imp 177 126
imp 265 2076
spec 224 5 367
spec 2077 1 2078
mp 221 2079 367
mp 177 2080 367
mp 113 2075 2081
spec 224 1 367
spec 223 5 2083
mp 235 2084 367
mp 2071 2085 367
mp 189 2082 2086
mp 109 367 2087
intro 2088
= 1 5
= 1 17
refl 5
law 2092
subst 2091 5 0 367 2093
subst 109 0 5 2094 367
intro 2095
= 48 17
imp 2097 89
all 2098
imp 2099 89
spec 230 5 367
subst 516 1 0 367 367
mp 2100 2101 2102
mp 2070 2096 2103
refl 1
law 2105
subst 2090 1 5 2104 2106
mp 109 367 2107
intro 2108
mp 177 2089 2109
intro 2110
dne 2111
mp 109 367 2112
intro 2113
subst 2090 1 0 367 2106
subst 607 0 1 2115 367
intro 2116
spec 230 1 367
subst 235 5 0 367 367
mp 229 2118 2119
mp 176 2117 2120
mp 109 367 2121
intro 2122
mp 2071 2114 2123
intro 2124
dne 2125
intro 2126
intro 2127
gen 2128
gen 2129
mp 239 2069 2130
intro 2131
spec 49 1 367
* 0 5
= 1 2134
refl 48
law 2136
subst 2135 48 5 367 2137
subst 607 48 0 2133 2138
mp 2070 367 2139
intro 2140
gen 2141
mp 228 367 2142
intro 2143
dne 2144
intro 2145
gen 2146
mp 231 2132 2147
intro 2148
+ 140 1
= 2150 17
imp 2151 89
all 2152
imp 2153 89
= 118 140
imp 2155 89
all 2156
imp 2157 89
= 133 138
imp 2159 89
all 2160
imp 2161 89
= 139 5
imp 2163 89
all 2164
imp 2165 89
= 133 5
imp 2167 89
all 2168
imp 2169 89
imp 2166 2170
imp 2162 2171
imp 113 1794
imp 1721 2173
all 2174
spec 130 17 367
spec 2175 70 2176
spec 2172 5 2177
= 133 322
imp 2179 89
all 2180
imp 2181 89
imp 210 2182
spec 216 17 367
spec 2183 1 2184
= 0 1
imp 2186 89
imp 2187 210
imp 107 2188
spec 200 0 367
spec 2189 1 2190
mp 107 2191 2055
refl 0
law 2193
subst 176 0 1 367 2194
mp 176 367 2195
intro 2196
mp 2187 2192 2197
mp 210 2185 2198
mp 2158 2178 2199
imp 608 2166
spec 115 70 367
spec 2201 5 2202
mp 218 2203 367
mp 2154 2200 2204
intro 2205
= 140 253
subst 2207 1 0 367 627
subst 608 602 0 635 2208
subst 607 70 0 2209 628
mp 2070 367 2210
intro 2211
mp 177 2206 2212
mp 122 367 2213
intro 2214
gen 2215
mp 220 367 2216
intro 2217
dne 2218
intro 2219
intro 2220
gen 2221
gen 2222
mp 225 2149 2223
intro 2224
* 17 51
+ 2226 1
= 2227 69
imp 2228 89
all 2229
imp 2230 89
= 25 2226
imp 2232 89
all 2233
imp 2234 89
* 117 51
= 118 2236
imp 2237 89
all 2238
imp 2239 89
+ 2236 1
= 2241 5
imp 2242 89
all 2243
imp 2244 89
imp 2245 126
imp 2240 2246
= 133 17
imp 2248 89
all 2249
imp 2250 89
imp 113 2170
imp 2251 2252
all 2253
* 5 51
spec 130 5 367
spec 2254 2255 2256
spec 2247 59 2257
= 5 2255
imp 607 126
spec 115 5 367
spec 2260 2255 2261
= 1 2226
spec 53 5 367
refl 2255
law 2265
subst 2263 2255 5 2264 2266
mp 2259 2262 2267
mp 2235 2258 2268
= 25 17
imp 2270 89
all 2271
imp 2272 89
= 118 117
imp 2274 89
all 2275
imp 2276 89
= 2241 140
imp 2278 89
all 2279
imp 2280 89
imp 210 2281
imp 2277 2282
= 133 132
imp 2284 89
all 2285
imp 2286 89
= 139 322
imp 2288 89
all 2289
imp 2290 89
imp 113 2291
imp 2287 2292
all 2293
= 865 117
imp 2295 89
all 2296
imp 2297 89
= 1864 140
imp 2299 89
all 2300
imp 2301 89
imp 113 2302
imp 2298 2303
all 2304
all 2305
spec 149 5 367
spec 2306 5 2307
spec 2294 51 2308
spec 2283 1 2309
spec 102 5 367
mp 2273 2310 2311
mp 210 2312 367
mp 2231 2269 2313
intro 2314
gen 2315
gen 2316
mp 217 2225 2317
intro 2318
= 162 17
imp 2320 89
all 2321
imp 2322 89
spec 174 5 367
s 117
+ 2325 1
= 2326 17
imp 2327 89
all 2328
imp 2329 89
= 2326 5
imp 2331 89
all 2332
imp 2333 89
imp 113 2334
imp 2330 2335
s 132
+ 2337 1
= 2338 17
imp 2339 89
all 2340
imp 2341 89
= 2338 5
imp 2343 89
all 2344
imp 2345 89
imp 113 2346
imp 2342 2347
all 2348
spec 130 6 367
spec 2349 1 2350
spec 2336 5 2351
imp 607 89
imp 2353 2334
imp 126 2354
spec 200 5 367
spec 2355 1 2356
mp 113 2357 367
mp 193 2358 367
mp 197 2352 2359
mp 189 2360 367
mp 2323 2324 2361
intro 2362
dne 2363
intro 2364
intro 2365
gen 2366
gen 2367
mp 205 2319 2368
intro 2369
spec 183 1 367
mp 177 2371 367
= 2338 117
imp 2373 89
all 2374
imp 2375 89
spec 2374 1 367
+ 2337 5
= 2378 1
= 1 1080
refl 151
law 2381
subst 2380 151 17 367 2382
subst 1682 17 151 2383 1684
= 2378 133
subst 2091 5 178 367 2093
+ 51 1189
+ 117 178
+ 132 6
= 1 2389
= 2389 1
+ 117 206
+ 51 5
+ 132 2393
= 2394 1
+ 51 118
+ 51 1541
= 2397 206
spec 729 1 730
refl 2396
law 2400
subst 2398 118 1189 2399 2401
+ 132 206
+ 51 133
= 2403 2404
+ 288 8
+ 5 865
= 2406 2407
all 2408
spec 34 117 367
spec 2409 51 2410
spec 2405 1 2411
subst 2395 2396 2387 2402 2412
= 2389 133
= 6 1
+ 1 51
spec 15 1 367
spec 14 51 2417
+ 5 51
= 1 2419
= 2419 1
+ 1 0
s 2422
s 630
= 2424 178
add0 1
law 2426
refl 2423
law 2428
subst 2425 2422 1 2427 2429
addS 1 0
law 2431
subst 2421 2423 178 2430 2432
refl 2416
law 2434
subst 2420 2416 178 2433 2435
subst 2415 2416 206 2418 2436
refl 2388
law 2438
subst 2414 178 206 2437 2439
subst 2391 2392 2387 2413 2440
subst 2390 2388 2387 2441 2439
+ 51 117
+ 2443 1
+ 51 132
+ 2445 5
= 2446 1
+ 2445 1
= 2448 2404
+ 2393 1
+ 51 8
= 2450 2451
all 2452
spec 23 51 367
spec 2453 117 2454
spec 2449 1 2455
subst 2447 2396 2387 2402 2456
= 2378 13
= 2337 1
+ 117 51
spec 729 51 730
+ 132 51
= 1 2462
= 2462 1
+ 117 0
s 2465
+ 132 0
s 2467
= 2468 178
add0 117
law 2470
refl 2466
law 2472
subst 2469 2465 117 2471 2473
addS 117 0
law 2475
subst 2464 2466 2325 2474 2476
refl 2460
law 2478
subst 2463 2460 2325 2477 2479
subst 2459 2460 2443 2461 2480
refl 2326
law 2482
subst 2458 2325 2443 2481 2483
subst 2379 2444 2387 2457 2484
subst 2379 2387 2388 2442 2485
subst 2385 178 5 2386 2486
subst 2379 151 17 2384 2487
mp 2327 2377 2488
intro 2489
mp 2376 367 2490
intro 2491
gen 2492
mp 181 2372 2493
intro 2494
dne 2495
mp 2330 367 2496
intro 2497
= 117 1
= 117 118
= 1 2465
+ 17 0
add0 17
law 2503
refl 2502
law 2505
subst 2501 2502 17 2504 2506
subst 2500 0 1 2115 2507
subst 2499 25 5 367 2508
mp 37 367 2509
intro 2510
dne 2511
mp 2330 367 2512
intro 2513
mp 177 2498 2514
intro 2515
dne 2516
mp 2330 367 2517
intro 2518
gen 2519
mp 112 367 2520
intro 2521
dne 2522
intro 2523
intro 2524
gen 2525
gen 2526
mp 201 2370 2527
intro 2528
imp 197 89
= 8 161
imp 2531 89
all 2532
imp 2533 89
imp 2530 2534
all 2535
imp 191 2536
all 2537
imp 107 89
imp 2539 250
all 2540
ind 191
mp 107 367 2055
intro 2543
dne 2544
intro 2545
gen 2546
mp 2541 2542 2547
= 25 2325
imp 2549 89
all 2550
imp 2551 89
= 8 2337
imp 2553 89
all 2554
imp 2555 89
spec 168 1 367
spec 167 17 2557
imp 2170 89
= 8 132
imp 2560 89
all 2561
imp 2562 89
imp 2559 2563
spec 2564 1 367
= 2338 6
imp 2566 89
all 2567
imp 2568 89
imp 2170 2569
spec 168 17 367
spec 2570 1 2571
mp 126 2572 367
subst 2346 178 5 2386 2573
mp 2330 367 2574
intro 2575
mp 1945 2565 2576
mp 1949 2558 2577
subst 2556 178 5 2386 2578
mp 2552 367 2579
intro 2580
gen 2581
mp 181 2372 2582
intro 2583
dne 2584
mp 2534 367 2585
intro 2586
= 8 2325
imp 2588 89
all 2589
imp 2590 89
spec 107 6 367
subst 2591 0 1 2115 2592
mp 2534 367 2593
intro 2594
mp 177 2587 2595
intro 2596
dne 2597
intro 2598
gen 2599
intro 2600
gen 2601
mp 2538 2548 2602
mp 192 2529 2603
intro 2604
= 178 0
imp 2606 89
= 6 178
imp 2608 89
all 2609
imp 2610 89
imp 2607 2611
imp 183 2612
all 2613
= 0 0
imp 2615 89
= 0 178
imp 2617 89
all 2618
imp 2619 89
imp 2616 2620
ind 183
mp 2615 367 2194
intro 2623
dne 2624
intro 2625
mp 2621 2622 2626
= 178 178
spec 2609 1 367
refl 178
law 2630
mp 2628 2629 2631
intro 2632
intro 2633
intro 2634
gen 2635
mp 2614 2627 2636
mp 184 2605 2637
intro 2638
nz 1
law 2640
+ 5 178
= 2642 630
+ 1 6
= 2644 2422
= 6 0
imp 2645 2646
+ 1 161
= 2648 13
= 161 5
imp 2649 2650
all 2651
spec 46 178 367
spec 2652 0 2653
spec 2647 5 2654
+ 17 6
= 2656 1
+ 161 5
= 2658 1
= 1 2502
refl 630
law 2661
subst 2660 630 5 632 2662
subst 2659 5 630 2663 367
+ 51 13
= 1 2658
+ 51 17
+ 2667 5
= 2668 1
+ 51 18
= 2670 206
refl 2451
law 2672
subst 2671 8 13 1657 2673
+ 2667 1
+ 51 25
= 2675 2676
spec 2453 5 2454
spec 2677 1 2678
subst 2669 2451 2665 2674 2679
= 2658 13
= 161 1
spec 1655 51 1656
+ 17 51
= 1 2684
= 2684 1
s 2502
= 2687 178
refl 2424
law 2689
subst 2688 630 5 632 2690
addS 5 0
law 2692
subst 2686 2424 6 2691 2693
refl 2419
law 2695
subst 2685 2419 6 2694 2696
subst 2682 2419 2393 2683 2697
refl 7
law 2699
subst 2681 6 2393 2698 2700
subst 2659 2450 2665 2680 2701
subst 2666 7 2665 2702 2700
+ 5 206
+ 17 2393
= 2705 1
+ 17 206
= 2707 2676
+ 117 8
+ 5 118
= 2709 2710
all 2711
spec 34 5 367
spec 2712 51 2713
spec 2708 1 2714
subst 2706 2451 2665 2674 2715
= 2656 25
refl 2642
law 2718
subst 2717 178 206 2437 2719
subst 2657 2704 2665 2716 2720
subst 2657 2665 7 2703 2721
subst 2657 7 630 2664 2722
mp 2643 2655 2723
mp 2606 2641 2724
mp 89 367 2725
intro 2726
gen 2727
mp 172 367 2728
intro 2729
dne 2730
intro 2731
gen 2732
mp 175 2639 2733
intro 2734
= 2326 161
imp 2736 89
all 2737
imp 2738 89
spec 2737 1 367
+ 2325 5
= 2741 178
= 1 151
refl 25
law 2744
subst 2743 25 5 367 2745
subst 2091 5 25 2746 2093
= 2741 1
+ 51 42
s 25
s 151
= 1 2751
= 2751 1
+ 42 51
+ 1154 51
= 2755 1
+ 1 2667
= 2704 2451
spec 34 1 367
spec 33 51 2759
spec 2758 17 2760
+ 1 2684
+ 5 2460
= 2763 8
spec 1190 51 1191
refl 2762
law 2766
subst 2764 2684 2667 2765 2767
+ 1154 1
= 2769 2710
spec 23 1 367
spec 22 17 2771
spec 2770 51 2772
subst 2756 2762 2757 2768 2773
subst 2756 2757 2749 2761 2774
s 42
= 1 2755
+ 42 0
s 2778
+ 1154 0
s 2780
= 2781 178
add0 42
law 2783
refl 2779
law 2785
subst 2782 2778 42 2784 2786
addS 42 0
law 2788
subst 2756 2779 2776 2787 2789
refl 2754
law 2791
subst 2777 2754 2776 2790 2792
= 2751 178
refl 2750
law 2795
subst 2794 25 42 1192 2796
subst 2753 2776 2754 2793 2797
subst 2753 2754 2749 2775 2798
subst 2752 2750 2749 2799 2796
+ 2443 5
= 2801 1
+ 51 151
= 2803 206
refl 2676
law 2805
subst 2804 25 42 1192 2806
= 2444 2396
spec 2453 17 2454
spec 2808 1 2809
subst 2802 2676 2749 2807 2810
= 2741 13
= 2325 1
= 1 2460
= 2460 1
= 2466 178
refl 2687
law 2817
subst 2816 2502 17 2504 2818
addS 17 0
law 2820
subst 2815 2687 161 2819 2821
refl 2684
law 2823
subst 2814 2684 161 2822 2824
subst 2813 2684 2667 2765 2825
refl 162
law 2827
subst 2812 161 2667 2826 2828
subst 2748 2675 2749 2811 2829
subst 2748 2749 2750 2800 2830
subst 2742 25 5 2747 2831
mp 163 2740 2832
intro 2833
mp 2739 367 2834
intro 2835
gen 2836
mp 112 367 2837
intro 2838
dne 2839
intro 2840
gen 2841
gen 2842
mp 169 2735 2843
intro 2844
spec 135 1 367
+ 118 5
= 2847 18
= 1701 118
= 1541 117
imp 2849 2850
+ 288 17
+ 2852 1
= 2853 8
= 2852 5
imp 2854 2855
all 2856
spec 40 118 367
spec 2857 17 2858
spec 2851 5 2859
+ 1541 17
= 2861 1
+ 1 1154
+ 1080 5
= 1 2864
= 2864 1
+ 1456 5
= 2867 1
+ 5 1189
spec 2712 1 2713
spec 32 117 2870
+ 17 1541
= 2872 25
refl 2710
law 2874
subst 2873 118 1189 2399 2875
+ 1456 1
+ 17 133
= 2877 2878
= 152 2709
all 2880
spec 23 5 367
spec 2881 117 2882
spec 2879 1 2883
subst 2868 2710 2869 2876 2884
subst 2868 2869 2863 2871 2885
= 2864 13
refl 152
law 2888
subst 2887 151 1154 1481 2889
subst 2866 2769 2863 2886 2890
subst 2865 152 2863 2891 2889
+ 1189 5
+ 5 132
+ 2894 17
= 2895 1
+ 1 151
+ 5 1080
= 2898 8
refl 2897
law 2900
subst 2899 151 1154 1481 2901
+ 2894 1
+ 5 133
= 2903 2904
spec 22 117 2771
spec 2905 5 2906
subst 2896 2897 2863 2902 2907
= 2861 42
refl 2847
law 2910
subst 2909 118 1189 2399 2911
subst 2862 2893 2863 2908 2912
subst 2862 2863 152 2892 2913
subst 2862 152 18 367 2914
mp 2848 2860 2915
mp 119 2846 2916
intro 2917
mp 137 367 2918
intro 2919
gen 2920
mp 155 367 2921
intro 2922
dne 2923
intro 2924
gen 2925
gen 2926
gen 2927
mp 160 2845 2928
intro 2929
* 288 117
+ 2931 1
= 2932 138
imp 2933 89
all 2934
imp 2935 89
* 398 132
+ 2937 1
= 2938 2931
imp 2939 89
all 2940
imp 2941 89
+ 735 324
+ 2931 2943
= 2944 138
spec 2940 2943 367
* 17 132
+ 2947 64
+ 2937 2948
= 2949 615
= 1 288
+ 398 17
= 1 2952
refl 1712
law 2954
subst 2953 1712 132 367 2955
refl 132
law 2957
subst 2951 132 1712 2956 2958
* 2952 5
+ 2947 2960
+ 2937 2961
* 2952 1
= 2962 2963
= 1 1541
refl 118
law 2966
subst 2965 118 17 367 2967
subst 1682 17 118 2968 1684
= 2962 1
* 1 288
* 117 288
+ 735 2972
+ 2971 2973
+ 64 2974
* 1712 118
* 2952 1541
= 1 2977
= 2977 1
+ 5 288
* 2980 1189
+ 17 398
* 2982 2894
= 2983 1
+ 64 735
+ 2971 2972
+ 2985 2986
+ 550 2947
* 132 398
+ 875 2989
+ 2988 2990
= 2991 1
+ 735 2986
+ 64 2993
+ 2947 2990
+ 550 2995
+ 550 1
= 2996 2997
+ 875 1
+ 2947 2999
+ 2947 1
+ 875 3001
= 3000 3002
+ 2972 8
+ 2972 1
+ 5 3005
= 3004 3006
all 3007
spec 34 735 367
spec 3008 2971 3009
spec 3003 2972 3010
refl 2994
law 3012
subst 2998 2993 2974 3011 3013
+ 2988 1
+ 550 3001
= 3015 3016
+ 444 5
+ 3018 1
+ 444 8
= 3019 3020
all 3021
spec 23 64 367
spec 3022 735 3023
spec 3017 2986 3024
subst 2992 2994 2975 3014 3025
* 5 1189
* 288 1189
+ 3027 3028
* 17 2894
* 398 2894
+ 3030 3031
= 3032 1
+ 2985 3028
+ 2988 3031
= 3035 3015
= 3031 1
+ 291 2931
+ 656 2937
= 3039 1
+ 2971 2931
+ 875 2937
= 3042 2999
= 658 748
spec 66 288 367
spec 3044 117 3045
refl 3041
law 3047
subst 3043 2931 2972 3046 3048
+ 1 2937
= 3039 3050
spec 3044 1 3045
refl 3038
law 3053
subst 3051 291 2971 3052 3054
subst 3040 3041 2986 3049 3055
* 398 8
+ 656 658
= 3057 3058
spec 2004 1 2005
spec 3059 117 3060
subst 3037 3038 2986 3056 3061
refl 3034
law 3063
subst 3036 3028 2986 3062 3064
+ 1 3031
= 3032 3066
= 3030 1
+ 59 735
+ 69 2947
+ 1 2947
= 3070 3071
= 70 555
spec 66 5 367
spec 3073 1 3074
refl 3069
law 3076
subst 3072 59 64 3075 3077
* 117 8
+ 140 253
= 3079 3080
all 3081
spec 74 5 367
spec 3082 1 3083
spec 72 117 3084
subst 3068 3069 2985 3078 3085
refl 3029
law 3087
subst 3067 3027 2985 3086 3088
subst 3033 3034 2987 3065 3089
* 2982 1
+ 70 658
= 3091 3092
* 151 1
+ 253 59
= 3094 3095
all 3096
spec 80 5 367
spec 3097 288 3098
spec 3093 1189 3099
subst 2984 3029 2987 3090 3100
subst 2984 2987 2975 3026 3101
* 2980 118
* 2982 1541
= 3104 3091
refl 3103
law 3106
subst 3105 118 1189 2399 3107
* 1 1541
= 2977 3109
spec 1261 5 1262
refl 2976
law 3112
subst 3110 1712 2980 3111 3113
subst 2979 3103 2981 3108 3114
subst 2979 2981 2975 3102 3115
subst 2978 2976 2975 3116 3113
+ 2971 735
+ 64 3118
+ 2972 3119
+ 875 2947
+ 550 3121
+ 2989 3122
= 3123 1
+ 2972 3118
+ 64 3125
+ 2989 3121
+ 550 3127
= 3128 2997
= 3127 1
+ 2972 735
+ 2971 3131
+ 2989 2947
+ 875 3133
= 3134 2999
+ 2989 1
+ 1 2989
= 3136 3137
spec 15 2972 367
spec 3138 735 3139
refl 3132
law 3141
subst 3135 3131 2973 3140 3142
+ 2989 2999
+ 875 3136
= 3144 3145
* 288 667
+ 3147 8
+ 3147 1
+ 5 3149
= 3148 3150
all 3151
spec 34 2972 367
spec 3152 2971 3153
spec 3146 735 3154
subst 3130 3132 2974 3143 3155
refl 3126
law 3157
subst 3129 3125 2974 3156 3158
+ 2989 2997
+ 550 3136
= 3160 3161
spec 3152 64 3153
spec 3162 3118 3163
subst 3124 3126 2975 3159 3164
* 1712 1
+ 735 3166
+ 2972 3167
+ 2989 2961
= 3169 3136
= 2961 1
+ 64 2971
+ 735 3172
+ 550 875
+ 2947 3174
= 3175 1
+ 735 2971
+ 64 3177
+ 2947 875
+ 550 3179
= 3180 2997
= 3001 3071
spec 15 735 367
spec 3182 2971 3183
refl 3178
law 3185
subst 3181 3177 3118 3184 3186
+ 2947 2997
= 3188 3016
spec 3008 64 3009
spec 3189 2971 3190
subst 3176 3178 3119 3187 3191
= 2961 3001
= 2960 1
* 2980 1
* 2982 5
= 3196 1
+ 59 291
+ 69 656
= 3199 1
+ 64 291
+ 550 656
= 3202 2997
refl 3201
law 3204
subst 3203 291 2971 3052 3205
= 3199 1973
refl 3198
law 3208
subst 3207 59 64 3075 3209
subst 3200 3201 3172 3206 3210
spec 3093 1 3099
subst 3197 3198 3172 3211 3212
= 2960 64
refl 3166
law 3215
subst 3214 1712 2980 3111 3216
subst 3194 3195 3172 3213 3217
refl 3167
law 3219
subst 3193 3166 3172 3218 3220
subst 3171 3173 3119 3192 3221
refl 3168
law 3223
subst 3170 3167 3119 3222 3224
+ 1 2961
= 2962 3226
+ 2931 3167
refl 3228
law 3229
subst 3227 2931 2972 3046 3230
subst 2970 3168 3120 3225 3231
subst 2970 3120 2975 3165 3232
subst 2970 2975 2976 3117 3233
subst 2964 118 17 2969 3234
subst 2950 1712 132 2959 3235
mp 2945 2946 3236
intro 3237
mp 2942 367 3238
intro 3239
gen 3240
mp 121 367 3241
intro 3242
dne 3243
mp 2936 367 3244
intro 3245
gen 3246
mp 136 367 3247
intro 3248
dne 3249
intro 3250
intro 3251
gen 3252
gen 3253
gen 3254
gen 3255
mp 150 2930 3256
intro 3257
+ 132 8
= 3259 17
spec 2296 8 367
+ 288 18
= 3262 1
= 3262 13
= 1 132
= 1 2852
refl 1541
law 3267
subst 3266 1541 117 367 3268
refl 117
law 3270
subst 3265 117 1541 3269 3271
+ 1 2894
+ 2852 5
= 1 3274
= 3274 1
+ 17 288
+ 3277 5
= 3278 1
+ 5 728
spec 32 132 2870
+ 17 1712
= 3282 25
spec 867 1 868
refl 2904
law 3285
subst 3283 133 728 3284 3286
+ 3277 1
+ 17 865
= 3288 3289
spec 2881 132 2882
spec 3290 1 3291
subst 3279 2904 3280 3287 3292
subst 3279 3280 3273 3281 3293
= 3274 13
spec 867 5 868
refl 1701
law 3297
subst 3295 1541 2894 3296 3298
subst 3276 2903 3273 3294 3299
subst 3275 1701 3273 3300 3298
+ 132 13
+ 288 1621
= 3303 1
+ 1 1541
+ 5 2852
= 3306 8
refl 3305
law 3308
subst 3307 1541 2894 3296 3309
spec 1146 1 1147
spec 2408 5 3311
subst 3304 3305 3273 3310 3312
= 3262 865
refl 3259
law 3315
subst 3314 8 13 1657 3316
subst 3263 3302 3273 3313 3317
subst 3263 3273 1701 3301 3318
subst 3264 1541 117 3272 3319
subst 3263 118 17 2969 3320
mp 3260 3261 3321
intro 3322
mp 2298 367 3323
intro 3324
gen 3325
mp 121 367 3326
intro 3327
dne 3328
mp 2251 367 3329
intro 3330
gen 3331
mp 121 367 3332
intro 3333
dne 3334
intro 3335
intro 3336
gen 3337
gen 3338
gen 3339
mp 131 3258 3340
intro 3341
= 630 1
spec 111 0 367
= 2502 1
subst 3345 5 1 367 632
mp 3343 3344 3346
intro 3347
intro 3348
gen 3349
gen 3350
mp 116 3342 3351
intro 3352
spec 105 1 367
spec 3 1 367
mp 3 3354 3355
intro 3356
gen 3357
mp 108 3353 3358
intro 3359
= 2422 1
spec 100 0 367
mp 3361 3362 2427
intro 3363
gen 3364
mp 103 3360 3365
intro 3366
* 1 0
= 3368 0
spec 95 0 367
mul0 1
law 3371
mp 3369 3370 3372
intro 3373
gen 3374
mp 98 3367 3375
intro 3376
spec 90 1 367
spec 56 1 367
mp 56 3378 3379
intro 3380
gen 3381
mp 93 3377 3382
intro 3383
* 69 178
* 5 178
* 17 3386
= 3385 3387
imp 84 3388
all 3389
* 59 0
* 5 3368
= 3391 3392
ind 84
* 69 0
= 3395 1
* 5 0
= 602 70
= 1 3397
refl 3368
law 3400
subst 3399 3368 0 3372 3401
refl 3397
law 3403
subst 3398 0 3368 3402 3404
= 1 602
mul0 5
law 3407
subst 3406 3397 0 3408 3404
subst 2186 3397 3392 3405 3409
mul0 59
law 3411
subst 3396 0 3392 3410 3412
mp 3393 3394 3413
* 542 6
= 3415 1
+ 82 69
* 542 5
+ 3418 542
= 3419 1
+ 83 69
* 117 69
+ 3422 542
= 3423 1
+ 59 5
* 17 3425
+ 69 17
* 117 3427
= 3428 253
* 17 6
= 1 3430
mulS 5 1
law 3432
refl 3386
law 3434
subst 3431 3386 3425 3433 3435
refl 3426
law 3437
subst 3429 3425 3386 3436 3438
= 1 3428
+ 69 1
* 117 3441
+ 3422 253
= 3442 3443
* 132 8
+ 322 324
= 3445 3446
all 3447
spec 74 17 367
spec 3448 59 3449
spec 3444 5 3450
subst 3440 3426 3421 3451 3438
subst 3424 3426 3387 3439 3452
+ 1 542
= 3419 3454
refl 3417
law 3456
subst 3455 82 83 367 3457
subst 3420 3421 3387 3453 3458
mulS 69 1
law 3460
subst 3416 3417 3387 3459 3461
intro 3462
gen 3463
mp 3390 3414 3464
gen 3465
gen 3466
mp 87 3384 3467
intro 3468
* 1667 5
= 3470 1
* 1 18
* 5 1667
= 3473 1
+ 555 64
+ 735 550
= 3476 1
+ 70 64
+ 140 550
= 3479 2150
spec 66 1 367
spec 65 5 3481
refl 3478
law 3483
subst 3480 64 59 3482 3484
+ 1 550
= 3476 3486
spec 65 17 3481
refl 3475
law 3489
subst 3487 555 70 3488 3490
subst 3477 3478 77 3485 3491
* 5 118
+ 735 59
= 3493 3494
spec 74 1 367
spec 73 17 3496
spec 3495 5 3497
subst 3474 3475 77 3492 3498
* 1667 1
* 1 1667
= 3500 3501
spec 66 18 367
spec 3502 1 3503
subst 3471 3472 77 3499 3504
gen 3505
gen 3506
gen 3507
mp 81 3469 3508
intro 3509
* 17 2642
* 17 178
+ 69 3512
= 3511 3513
imp 72 3514
all 3515
* 5 2422
+ 59 3397
= 3517 3518
ind 72
* 17 630
= 3521 1
= 69 1
+ 59 0
+ 69 0
= 3525 3441
refl 3524
law 3527
subst 3526 0 3397 3409 3528
= 1 3525
add0 59
law 3531
subst 3530 3524 59 3532 3528
subst 3523 3524 3518 3529 3533
= 3521 70
refl 3517
law 3536
subst 3535 2422 1 2427 3537
subst 3522 59 3518 3534 3538
mp 3519 3520 3539
* 117 2656
= 3541 1
* 17 9
s 18
* 117 3544
= 3545 1
+ 68 17
* 117 18
+ 3548 117
= 3549 1
+ 71 17
+ 542 140
+ 3552 117
= 3553 1
+ 70 17
+ 69 3555
+ 140 117
+ 542 3557
+ 542 1
= 3558 3559
* 117 6
= 1 3561
mulS 17 1
law 3563
refl 3512
law 3565
subst 3562 3512 3555 3564 3566
refl 3556
law 3568
subst 3560 3555 3512 3567 3569
+ 3552 1
+ 542 2150
= 3571 3572
* 132 117
+ 3574 5
+ 3575 1
+ 3574 8
= 3576 3577
all 3578
spec 23 69 367
spec 3579 70 3580
spec 3573 17 3581
subst 3554 3556 3513 3570 3582
= 3549 1189
refl 3547
law 3585
subst 3584 68 71 367 3586
subst 3550 3551 3513 3583 3587
mulS 17 8
law 3589
subst 3546 3547 3513 3588 3590
= 3541 253
addS 5 1
law 3593
refl 3511
law 3595
subst 3592 2642 9 3594 3596
subst 3542 3543 3513 3591 3597
intro 3598
gen 3599
mp 3516 3540 3600
gen 3601
gen 3602
mp 75 3510 3603
intro 3604
* 178 5
= 3386 3606
imp 65 3607
all 3608
= 3368 48
ind 65
= 3397 1
subst 2135 48 0 2133 2137
subst 3612 0 48 3613 3372
mp 3610 3611 3614
= 3430 1
= 3427 1
+ 64 5
* 6 17
= 1 3619
spec 62 1 367
spec 61 5 3621
refl 3606
law 3623
subst 3620 3606 3618 3622 3624
= 3427 42
refl 3425
law 3627
subst 3626 59 64 367 3628
subst 3617 3618 3606 3625 3629
subst 3616 3425 3606 3630 3433
intro 3631
gen 3632
mp 3609 3615 3633
gen 3634
mp 67 3605 3635
intro 3636
* 6 178
+ 3386 178
= 3638 3639
imp 61 3640
all 3641
* 178 0
+ 3368 0
= 3643 3644
ind 61
* 6 0
= 3647 1
+ 3397 0
= 1 3649
add0 3368
law 3651
refl 3644
law 3653
subst 3650 3644 3368 3652 3654
subst 2186 3368 3644 3655 3402
mul0 178
law 3657
subst 3648 0 3644 3656 3658
mp 3645 3646 3659
* 161 6
= 3661 1
+ 58 6
* 161 5
+ 3664 161
= 3665 1
+ 60 6
+ 69 5
+ 3668 161
= 3669 1
+ 60 5
s 3671
+ 3668 17
s 3673
= 3674 1
+ 3425 1
s 3676
+ 3427 5
s 3678
= 3679 1
+ 3425 178
+ 3427 6
= 3682 2644
refl 3681
law 3684
subst 3683 3425 3386 3436 3685
= 1 3682
addS 3425 1
law 3688
subst 3687 3681 3677 3689 3685
subst 3680 3681 3639 3686 3690
= 3674 178
+ 3668 1
+ 3441 5
= 3693 3694
+ 542 5
+ 3696 1
+ 3559 5
= 3697 3698
all 3699
spec 29 59 367
spec 3700 1 3701
spec 3695 5 3702
refl 3672
law 3704
subst 3692 3671 3676 3703 3705
subst 3675 3677 3639 3691 3706
addS 60 5
law 3708
subst 3670 3672 3639 3707 3709
= 3665 2648
refl 3663
law 3712
subst 3711 58 60 367 3713
subst 3666 3667 3639 3710 3714
mulS 6 1
law 3716
subst 3662 3663 3639 3715 3717
intro 3718
gen 3719
mp 3642 3660 3720
gen 3721
mp 63 3637 3722
intro 3723
* 51 178
= 3725 178
imp 56 3726
all 3727
* 51 0
= 3729 0
ind 56
mul0 51
law 3732
mp 3730 3731 3733
* 51 6
= 3735 1
+ 55 51
* 51 5
+ 3738 51
= 3739 1
+ 55 0
s 3741
+ 3738 0
s 3743
= 3744 1
s 55
s 3738
= 3747 178
refl 3746
law 3749
subst 3748 55 1 367 3750
= 3744 178
add0 55
law 3753
refl 3742
law 3755
subst 3752 3741 55 3754 3756
subst 3745 3746 178 3751 3757
addS 55 0
law 3759
subst 3740 3742 178 3758 3760
mulS 51 1
law 3762
subst 3736 3737 178 3761 3763
intro 3764
gen 3765
mp 3728 3734 3766
mp 57 3724 3767
intro 3768
= 2255 1
+ 3368 1
+ 3397 5
= 3772 1
= 3772 13
refl 3771
law 3775
subst 3774 3368 0 3372 3776
subst 3773 2 1 3355 3777
mulS 1 0
law 3779
subst 3770 3771 1 3778 3780
gen 3781
mp 54 3769 3782
intro 3783
* 0 178
= 3785 0
imp 49 3786
all 3787
* 0 0
= 3789 0
ind 49
mul0 0
law 3792
mp 3790 3791 3793
* 0 6
= 3795 1
+ 48 0
+ 2134 0
= 3798 1
add0 48
law 3800
subst 3799 48 0 367 3801
mulS 0 1
law 3803
subst 3796 3797 0 3802 3804
intro 3805
gen 3806
mp 3788 3794 3807
mp 50 3784 3808
intro 3809
= 118 25
= 117 17
imp 3811 3812
= 133 8
= 132 5
imp 3814 3815
all 3816
spec 40 17 367
spec 3817 5 3818
spec 3813 1 3819
= 151 1
= 1154 1
spec 14 5 2417
subst 3822 13 8 3823 367
subst 3821 42 8 3824 1192
mp 36 3820 3825
intro 3826
gen 3827
gen 3828
gen 3829
mp 47 3810 3830
intro 3831
+ 17 178
= 3833 2642
imp 3834 37
imp 38 3835
all 3836
= 630 2422
imp 3838 109
ind 38
subst 3345 2422 1 2427 367
subst 607 630 1 3841 2663
intro 3842
mp 3839 3840 3843
= 2750 9
inj 25 8
law 3846
+ 117 6
= 3848 1
subst 3849 2642 9 3594 367
= 1 3848
addS 17 1
law 3852
refl 3833
law 3854
subst 3851 3833 2750 3853 3855
subst 2753 3833 9 3850 3856
mp 3845 3847 3857
mp 36 367 3858
intro 3859
intro 3860
gen 3861
mp 3837 3844 3862
gen 3863
gen 3864
mp 41 3832 3865
intro 3866
+ 117 18
= 3868 1
+ 1667 5
= 3870 1
+ 1621 1
+ 1767 1
+ 17 118
= 3873 3874
spec 2881 17 2882
spec 3875 1 3876
= 3870 13
spec 1190 5 1191
refl 19
law 3880
subst 3878 18 1621 3879 3881
subst 3871 3872 31 3877 3882
= 1 3870
+ 1667 1
+ 117 25
= 3885 3886
= 1701 3259
all 3888
spec 23 17 367
spec 3889 5 3890
spec 3887 1 3891
subst 3884 19 20 3892 3881
subst 3869 19 31 3883 3893
gen 3894
gen 3895
gen 3896
mp 35 3867 3897
intro 3898
+ 17 13
+ 151 17
= 1 3901
spec 3889 1 3890
spec 2880 5 3903
refl 26
law 3905
subst 3902 26 3900 3904 3906
= 3868 118
refl 20
law 3909
subst 3908 8 13 1657 3910
subst 3869 3900 26 3907 3911
subst 3871 20 26 3912 3892
gen 3913
gen 3914
gen 3915
mp 30 3899 3916
intro 3917
+ 18 178
+ 17 2642
= 3919 3920
imp 21 3921
all 3922
+ 8 0
+ 5 2422
= 3924 3925
ind 21
+ 18 0
= 3928 1
= 18 25
= 1 630
refl 2422
law 3932
subst 3931 2422 1 2427 3933
refl 8
law 3935
subst 3930 1 2422 3934 3936
add0 8
law 3938
subst 3929 8 3925 3937 3939
mp 3926 3927 3940
+ 1667 6
= 3942 1
s 19
s 3870
= 3945 1
s 20
s 3868
= 3948 1
+ 17 9
+ 117 3544
= 3951 118
= 1 2656
subst 3953 2642 9 3594 2719
refl 3950
law 3955
subst 3952 9 2642 3954 3956
= 1 3951
addS 17 8
law 3959
subst 3958 3950 3947 3960 3956
subst 3949 3950 3920 3957 3961
= 3945 178
refl 3944
law 3964
subst 3963 19 20 367 3965
subst 3946 3947 3920 3962 3966
addS 18 1
law 3968
subst 3943 3944 3920 3967 3969
intro 3970
gen 3971
mp 3923 3941 3972
gen 3973
gen 3974
mp 24 3918 3975
intro 3976
+ 178 5
= 2642 3978
imp 14 3979
all 3980
= 2422 2
ind 14
= 1 1702
refl 2
law 3985
subst 3984 2 1 3355 3986
subst 3343 1 2 3987 2427
mp 3982 3983 3988
= 3544 1
s 13
+ 6 17
= 1 3992
spec 11 1 367
spec 10 5 3994
refl 3978
law 3996
subst 3993 3978 3991 3995 3997
= 3544 178
refl 9
law 4000
subst 3999 8 13 367 4001
subst 3990 3991 3978 3998 4002
subst 2657 9 3978 4003 3594
intro 4004
gen 4005
mp 3981 3989 4006
gen 4007
mp 16 3977 4008
intro 4009
+ 6 178
s 2642
= 4011 4012
imp 10 4013
all 4014
+ 178 0
= 4016 2423
ind 10
+ 6 0
= 4019 1
subst 2608 1 2422 3934 2631
add0 178
law 4022
subst 4020 178 2423 4021 4023
mp 4017 4018 4024
+ 161 6
= 4026 1
s 7
s 2658
= 4029 1
s 9
s 3544
= 4032 178
refl 4031
law 4034
subst 4033 9 2642 3954 4035
= 4029 178
refl 4028
law 4038
subst 4037 7 9 367 4039
subst 4030 4031 4012 4036 4040
addS 6 1
law 4042
subst 4027 4028 4012 4041 4043
intro 4044
gen 4045
mp 4015 4025 4046
gen 4047
mp 12 4010 4048
intro 4049
+ 0 178
= 4051 178
imp 3 4052
all 4053
+ 0 0
= 4055 0
ind 3
add0 0
law 4058
mp 4056 4057 4059
+ 0 6
= 4061 1
s 2
s 1702
= 4064 178
refl 4063
law 4066
subst 4065 2 1 367 4067
addS 0 1
law 4069
subst 4062 4063 178 4068 4070
intro 4071
gen 4072
mp 4054 4060 4073
mp 4 4050 4074"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n0) + (n2 * n3)) = ((Nat.succ 0) + (n2 * n4))) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n0) + (n2 * n3)) = ((Nat.succ 0) + (n2 * n4))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))))) :=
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
