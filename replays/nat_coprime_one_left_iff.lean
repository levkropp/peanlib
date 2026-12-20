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
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 2 10
imp 11 6
all 12
imp 13 6
= 1 4
imp 14 15
imp 9 16
all 17
imp 6 6
imp 18 19
imp 19 18
imp 21 6
imp 20 22
imp 23 6
all 24"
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
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
= 59 51
imp 214 89
all 215
imp 216 89
= 1 51
imp 217 218
all 219
imp 89 89
imp 209 218
imp 217 222
all 223
imp 221 224
imp 224 221
hyp
intro 227
intro 228
mp 226 227 229
spec 219 1 227
mp 217 231 227
intro 232
intro 233
gen 234
intro 235
mp 225 230 236
intro 237
gen 238
intro 239
spec 212 1 227
spec 211 51 241
mp 217 242 227
spec 92 1 227
mp 92 243 244
intro 245
gen 246
mp 220 240 247
intro 248
= 5 0
imp 250 89
= 8 112
imp 252 89
all 253
imp 254 89
= 17 1
imp 255 256
imp 121 257
spec 178 5 227
spec 258 1 259
* 112 1
= 261 5
imp 262 89
all 263
imp 264 89
imp 153 121
imp 265 266
spec 198 5 227
spec 267 1 268
mp 195 269 227
mp 153 270 227
mp 108 260 271
spec 198 1 227
spec 197 5 273
mp 209 274 227
mp 251 275 227
mp 175 272 276
mp 104 227 277
intro 278
= 1 5
= 1 17
refl 5
law 282
subst 281 5 0 227 283
subst 104 0 5 284 227
intro 285
= 48 17
imp 287 89
all 288
imp 289 89
spec 204 5 227
= 59 112
imp 292 89
all 293
imp 294 89
subst 295 1 0 227 227
mp 290 291 296
mp 250 286 297
refl 1
law 299
subst 280 1 5 298 300
mp 104 227 301
intro 302
mp 153 279 303
intro 304
dne 305
mp 104 227 306
intro 307
subst 280 1 0 227 300
subst 256 0 1 309 227
intro 310
spec 204 1 227
subst 209 5 0 227 227
mp 203 312 313
mp 152 311 314
mp 104 227 315
intro 316
mp 251 308 317
intro 318
dne 319
intro 320
intro 321
gen 322
gen 323
mp 213 249 324
intro 325
spec 49 1 227
* 0 5
= 1 328
refl 48
law 330
subst 329 48 5 227 331
subst 256 48 0 327 332
mp 250 227 333
intro 334
gen 335
mp 202 227 336
intro 337
dne 338
intro 339
gen 340
mp 205 326 341
intro 342
+ 135 1
= 344 17
imp 345 89
all 346
imp 347 89
= 113 135
imp 349 89
all 350
imp 351 89
= 128 133
imp 353 89
all 354
imp 355 89
= 134 5
imp 357 89
all 358
imp 359 89
= 128 5
imp 361 89
all 362
imp 363 89
imp 360 364
imp 356 365
v n5
+ 367 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 5
imp 373 89
all 374
imp 375 89
imp 108 376
imp 372 377
all 378
spec 125 17 227
spec 379 70 380
spec 366 5 381
* 127 5
= 128 383
imp 384 89
all 385
imp 386 89
imp 184 387
spec 190 17 227
spec 388 1 389
= 0 1
imp 391 89
imp 392 184
imp 102 393
spec 170 0 227
spec 394 1 395
spec 102 1 227
mp 102 396 397
refl 0
law 399
subst 152 0 1 227 400
mp 152 227 401
intro 402
mp 392 398 403
mp 184 390 404
mp 352 382 405
= 135 1
imp 407 360
spec 110 70 227
spec 408 5 409
mp 192 410 227
mp 348 406 411
intro 412
* 17 0
mul0 17
law 415
= 135 261
refl 70
law 418
subst 417 1 0 227 419
subst 407 414 0 416 420
= 1 135
subst 422 70 5 227 419
subst 256 70 0 421 423
mp 250 227 424
intro 425
mp 153 413 426
mp 117 227 427
intro 428
gen 429
mp 194 227 430
intro 431
dne 432
intro 433
intro 434
gen 435
gen 436
mp 199 343 437
intro 438
* 17 51
+ 440 1
= 441 69
imp 442 89
all 443
imp 444 89
= 25 440
imp 446 89
all 447
imp 448 89
* 112 51
= 113 450
imp 451 89
all 452
imp 453 89
+ 450 1
= 455 5
imp 456 89
all 457
imp 458 89
imp 459 121
imp 454 460
= 128 17
imp 462 89
all 463
imp 464 89
imp 108 364
imp 465 466
all 467
* 5 51
spec 125 5 227
spec 468 469 470
spec 461 59 471
= 5 469
imp 256 121
spec 110 5 227
spec 474 469 475
= 1 440
spec 53 5 227
refl 469
law 479
subst 477 469 5 478 480
mp 473 476 481
mp 449 472 482
= 25 17
imp 484 89
all 485
imp 486 89
= 113 112
imp 488 89
all 489
imp 490 89
= 455 135
imp 492 89
all 493
imp 494 89
imp 184 495
imp 491 496
= 128 127
imp 498 89
all 499
imp 500 89
= 134 383
imp 502 89
all 503
imp 504 89
imp 108 505
imp 501 506
all 507
= 368 112
imp 509 89
all 510
imp 511 89
* 367 17
+ 513 1
= 514 135
imp 515 89
all 516
imp 517 89
imp 108 518
imp 512 519
all 520
all 521
spec 144 5 227
spec 522 5 523
spec 508 51 524
spec 497 1 525
spec 97 5 227
mp 487 526 527
mp 184 528 227
mp 445 483 529
intro 530
gen 531
gen 532
mp 191 439 533
intro 534
= 163 17
imp 536 89
all 537
imp 538 89
spec 150 5 227
s 112
+ 541 1
= 542 17
imp 543 89
all 544
imp 545 89
= 542 5
imp 547 89
all 548
imp 549 89
imp 108 550
imp 546 551
s 127
+ 553 1
= 554 17
imp 555 89
all 556
imp 557 89
= 554 5
imp 559 89
all 560
imp 561 89
imp 108 562
imp 558 563
all 564
spec 125 6 227
spec 565 1 566
spec 552 5 567
imp 256 89
imp 569 550
imp 121 570
spec 170 5 227
spec 571 1 572
mp 108 573 227
mp 161 574 227
mp 167 568 575
mp 175 576 227
mp 539 540 577
intro 578
dne 579
intro 580
intro 581
gen 582
gen 583
mp 179 535 584
intro 585
spec 159 1 227
mp 153 587 227
= 554 112
imp 589 89
all 590
imp 591 89
spec 590 1 227
+ 553 5
= 594 1
+ 112 5
= 1 112
+ 127 17
= 1 598
refl 596
law 600
subst 599 596 17 227 601
refl 17
law 603
subst 597 17 596 602 604
= 594 128
subst 281 5 154 227 283
+ 1 112
+ 51 608
+ 112 154
+ 127 6
= 1 611
= 611 1
+ 112 180
+ 51 5
+ 127 615
= 616 1
+ 51 113
+ 127 5
+ 51 619
= 620 180
+ 1 127
= 128 622
spec 15 112 227
spec 623 1 624
refl 618
law 626
subst 621 113 608 625 627
+ 127 180
+ 51 128
= 629 630
+ 367 8
+ 5 368
= 632 633
all 634
spec 34 112 227
spec 635 51 636
spec 631 1 637
subst 617 618 609 628 638
= 611 128
= 6 1
+ 1 51
spec 15 1 227
spec 14 51 643
+ 5 51
= 1 645
= 645 1
+ 1 0
s 648
+ 5 0
s 650
= 651 154
add0 1
law 653
refl 649
law 655
subst 652 648 1 654 656
addS 1 0
law 658
subst 647 649 154 657 659
refl 642
law 661
subst 646 642 154 660 662
subst 641 642 180 644 663
refl 610
law 665
subst 640 154 180 664 666
subst 613 614 609 639 667
subst 612 610 609 668 666
+ 51 112
+ 670 1
+ 51 127
+ 672 5
= 673 1
+ 672 1
= 675 630
+ 615 1
+ 51 8
= 677 678
all 679
spec 23 51 227
spec 680 112 681
spec 676 1 682
subst 674 618 609 628 683
= 594 13
= 553 1
+ 112 51
spec 623 51 624
+ 127 51
= 1 689
= 689 1
+ 112 0
s 692
+ 127 0
s 694
= 695 154
add0 112
law 697
refl 693
law 699
subst 696 692 112 698 700
addS 112 0
law 702
subst 691 693 541 701 703
refl 687
law 705
subst 690 687 541 704 706
subst 686 687 670 688 707
refl 542
law 709
subst 685 541 670 708 710
subst 595 671 609 684 711
subst 595 609 610 669 712
subst 606 154 5 607 713
subst 595 596 17 605 714
mp 543 593 715
intro 716
mp 592 227 717
intro 718
gen 719
mp 157 588 720
intro 721
dne 722
mp 546 227 723
intro 724
= 112 1
= 112 113
= 1 692
+ 17 0
add0 17
law 730
refl 729
law 732
subst 728 729 17 731 733
subst 727 0 1 309 734
subst 726 25 5 227 735
mp 37 227 736
intro 737
dne 738
mp 546 227 739
intro 740
mp 153 725 741
intro 742
dne 743
mp 546 227 744
intro 745
gen 746
mp 107 227 747
intro 748
dne 749
intro 750
intro 751
gen 752
gen 753
mp 171 586 754
intro 755
= 154 0
imp 757 89
= 6 154
imp 759 89
all 760
imp 761 89
imp 758 762
imp 159 763
all 764
= 0 0
imp 766 89
= 0 154
imp 768 89
all 769
imp 770 89
imp 767 771
ind 159
mp 766 227 400
intro 774
dne 775
intro 776
mp 772 773 777
= 154 154
spec 760 1 227
refl 154
law 781
mp 779 780 782
intro 783
intro 784
intro 785
gen 786
mp 765 778 787
mp 160 756 788
intro 789
nz 1
law 791
+ 5 154
= 793 650
+ 1 6
= 795 648
= 6 0
imp 796 797
+ 1 162
= 799 13
= 162 5
imp 800 801
all 802
spec 46 154 227
spec 803 0 804
spec 798 5 805
+ 17 6
= 807 1
+ 162 5
= 809 1
= 1 729
add0 5
law 812
refl 650
law 814
subst 811 650 5 813 815
subst 810 5 650 816 227
+ 51 13
= 1 809
+ 51 17
+ 820 5
= 821 1
+ 51 18
= 823 180
= 25 42
spec 15 5 227
spec 825 1 826
refl 678
law 828
subst 824 8 13 827 829
+ 820 1
+ 51 25
= 831 832
spec 680 5 681
spec 833 1 834
subst 822 678 818 830 835
= 809 13
= 162 1
spec 825 51 826
+ 17 51
= 1 840
= 840 1
s 729
= 843 154
refl 651
law 845
subst 844 650 5 813 846
addS 5 0
law 848
subst 842 651 6 847 849
refl 645
law 851
subst 841 645 6 850 852
subst 838 645 615 839 853
refl 7
law 855
subst 837 6 615 854 856
subst 810 677 818 836 857
subst 819 7 818 858 856
+ 5 180
+ 17 615
= 861 1
+ 17 180
= 863 832
+ 112 8
+ 5 113
= 865 866
all 867
spec 34 5 227
spec 868 51 869
spec 864 1 870
subst 862 678 818 830 871
= 807 25
refl 793
law 874
subst 873 154 180 664 875
subst 808 860 818 872 876
subst 808 818 7 859 877
subst 808 7 650 817 878
mp 794 806 879
mp 757 792 880
mp 89 227 881
intro 882
gen 883
mp 148 227 884
intro 885
dne 886
intro 887
gen 888
mp 151 790 889
intro 890
* 367 112
+ 892 1
= 893 133
imp 894 89
all 895
imp 896 89
v n6
* 898 127
+ 899 1
= 900 892
imp 901 89
all 902
imp 903 89
* 5 112
* 127 1
+ 905 906
+ 892 907
= 908 133
spec 902 907 227
* 17 127
+ 911 64
+ 899 912
* 1 112
= 913 914
+ 367 5
= 1 367
+ 898 17
= 1 918
refl 916
law 920
subst 919 916 127 227 921
refl 127
law 923
subst 917 127 916 922 924
* 918 5
+ 911 926
+ 899 927
* 918 1
= 928 929
= 1 619
refl 113
law 932
subst 931 113 17 227 933
subst 597 17 113 934 604
= 928 1
* 1 367
* 112 367
+ 905 938
+ 937 939
+ 64 940
* 916 113
* 918 619
= 1 943
= 943 1
+ 5 367
* 946 608
+ 17 898
+ 5 127
* 948 949
= 950 1
+ 64 905
+ 937 938
+ 952 953
* 5 17
+ 955 911
* 5 898
* 127 898
+ 957 958
+ 956 959
= 960 1
+ 905 953
+ 64 962
+ 911 959
+ 955 964
+ 955 1
= 965 966
+ 957 1
+ 911 968
+ 911 1
+ 957 970
= 969 971
+ 938 8
+ 938 1
+ 5 974
= 973 975
all 976
spec 34 905 227
spec 977 937 978
spec 972 938 979
refl 963
law 981
subst 967 962 940 980 982
+ 956 1
+ 955 970
= 984 985
* 17 112
+ 987 5
+ 988 1
+ 987 8
= 989 990
all 991
spec 23 64 227
spec 992 905 993
spec 986 953 994
subst 961 963 941 983 995
* 5 608
* 367 608
+ 997 998
* 17 949
* 898 949
+ 1000 1001
= 1002 1
+ 952 998
+ 956 1001
= 1005 984
= 1001 1
* 367 1
+ 1008 892
* 898 5
+ 1010 899
= 1011 1
+ 937 892
+ 957 899
= 1014 968
* 898 1
* 1 898
= 1016 1017
spec 66 367 227
spec 1018 112 1019
refl 1013
law 1021
subst 1015 892 938 1020 1022
+ 1 899
= 1011 1024
spec 1018 1 1019
refl 1009
law 1027
subst 1025 1008 937 1026 1028
subst 1012 1013 953 1023 1029
* 898 8
+ 1010 1016
= 1031 1032
v n7
* 1034 8
* 1034 5
* 1034 1
+ 1036 1037
= 1035 1038
all 1039
spec 74 367 227
spec 1040 1 1041
spec 1033 112 1042
subst 1007 1009 953 1030 1043
refl 1004
law 1045
subst 1006 998 953 1044 1046
+ 1 1001
= 1002 1048
= 1000 1
+ 59 905
+ 69 911
+ 1 911
= 1052 1053
* 1 17
= 70 1055
spec 66 5 227
spec 1056 1 1057
refl 1051
law 1059
subst 1054 59 64 1058 1060
* 112 8
+ 135 261
= 1062 1063
all 1064
spec 74 5 227
spec 1065 1 1066
spec 72 112 1067
subst 1050 1051 952 1061 1068
refl 999
law 1070
subst 1049 997 952 1069 1071
subst 1003 1004 954 1047 1072
* 948 1
+ 70 1016
= 1074 1075
* 596 1
+ 261 59
= 1077 1078
all 1079
spec 80 5 227
spec 1080 367 1081
spec 1076 608 1082
subst 951 999 954 1073 1083
subst 951 954 941 996 1084
* 946 113
* 948 619
= 1087 1074
refl 1086
law 1089
subst 1088 113 608 625 1090
* 1 619
= 943 1092
+ 898 1
+ 1 898
= 1094 1095
spec 15 367 227
spec 1096 5 1097
refl 942
law 1099
subst 1093 916 946 1098 1100
subst 945 1086 947 1091 1101
subst 945 947 941 1085 1102
subst 944 942 941 1103 1100
+ 937 905
+ 64 1105
+ 938 1106
+ 957 911
+ 955 1108
+ 958 1109
= 1110 1
+ 938 1105
+ 64 1112
+ 958 1108
+ 955 1114
= 1115 966
= 1114 1
+ 938 905
+ 937 1118
+ 958 911
+ 957 1120
= 1121 968
+ 958 1
+ 1 958
= 1123 1124
spec 15 938 227
spec 1125 905 1126
refl 1119
law 1128
subst 1122 1118 939 1127 1129
+ 958 968
+ 957 1123
= 1131 1132
* 367 1034
+ 1134 8
+ 1134 1
+ 5 1136
= 1135 1137
all 1138
spec 34 938 227
spec 1139 937 1140
spec 1133 905 1141
subst 1117 1119 940 1130 1142
refl 1113
law 1144
subst 1116 1112 940 1143 1145
+ 958 966
+ 955 1123
= 1147 1148
spec 1139 64 1140
spec 1149 1105 1150
subst 1111 1113 941 1146 1151
* 916 1
+ 905 1153
+ 938 1154
+ 958 927
= 1156 1123
= 927 1
+ 64 937
+ 905 1159
+ 955 957
+ 911 1161
= 1162 1
+ 905 937
+ 64 1164
+ 911 957
+ 955 1166
= 1167 966
= 970 1053
spec 15 905 227
spec 1169 937 1170
refl 1165
law 1172
subst 1168 1164 1105 1171 1173
+ 911 966
= 1175 985
spec 977 64 978
spec 1176 937 1177
subst 1163 1165 1106 1174 1178
= 927 970
= 926 1
* 946 1
* 948 5
= 1183 1
+ 59 1008
+ 69 1010
= 1186 1
+ 64 1008
+ 955 1010
= 1189 966
refl 1188
law 1191
subst 1190 1008 937 1026 1192
+ 1 1010
= 1186 1194
refl 1185
law 1196
subst 1195 59 64 1058 1197
subst 1187 1188 1159 1193 1198
spec 1076 1 1082
subst 1184 1185 1159 1199 1200
= 926 64
refl 1153
law 1203
subst 1202 916 946 1098 1204
subst 1181 1182 1159 1201 1205
refl 1154
law 1207
subst 1180 1153 1159 1206 1208
subst 1158 1160 1106 1179 1209
refl 1155
law 1211
subst 1157 1154 1106 1210 1212
+ 1 927
= 928 1214
+ 892 1154
refl 1216
law 1217
subst 1215 892 938 1020 1218
subst 936 1155 1107 1213 1219
subst 936 1107 941 1152 1220
subst 936 941 942 1104 1221
subst 930 113 17 935 1222
subst 915 916 127 925 1223
mp 909 910 1224
intro 1225
mp 904 227 1226
intro 1227
gen 1228
mp 116 227 1229
intro 1230
dne 1231
mp 897 227 1232
intro 1233
gen 1234
mp 131 227 1235
intro 1236
dne 1237
intro 1238
intro 1239
gen 1240
gen 1241
gen 1242
gen 1243
mp 145 891 1244
intro 1245
+ 127 8
= 1247 17
spec 510 8 227
+ 367 18
= 1250 1
= 1250 13
= 1 127
+ 367 17
= 1 1254
refl 619
law 1256
subst 1255 619 112 227 1257
refl 112
law 1259
subst 1253 112 619 1258 1260
+ 1 949
+ 619 1
+ 1254 5
= 1 1264
= 1264 1
+ 949 1
+ 17 367
+ 1268 5
= 1269 1
+ 5 622
spec 868 1 869
spec 32 127 1272
+ 5 128
+ 17 916
= 1275 25
+ 1 367
= 368 1277
spec 15 127 227
spec 1278 1 1279
refl 1274
law 1281
subst 1276 128 622 1280 1282
+ 1268 1
+ 17 368
= 1284 1285
+ 596 1
= 1287 865
all 1288
spec 23 5 227
spec 1289 127 1290
spec 1286 1 1291
subst 1270 1274 1271 1283 1292
subst 1270 1271 1262 1273 1293
= 1264 13
spec 1278 5 1279
refl 1263
law 1297
subst 1295 619 949 1296 1298
subst 1266 1267 1262 1294 1299
subst 1265 1263 1262 1300 1298
+ 127 13
+ 5 17
+ 367 1303
= 1304 1
+ 1 619
+ 5 1254
= 1307 8
refl 1306
law 1309
subst 1308 619 949 1296 1310
+ 898 8
+ 5 1094
= 1312 1313
all 1314
spec 34 127 227
spec 1315 1 1316
spec 634 5 1317
subst 1305 1306 1262 1311 1318
= 1250 368
refl 1247
law 1321
subst 1320 8 13 827 1322
subst 1251 1302 1262 1319 1323
subst 1251 1262 1263 1301 1324
subst 1252 619 112 1261 1325
subst 1251 113 17 935 1326
mp 1248 1249 1327
intro 1328
mp 512 227 1329
intro 1330
gen 1331
mp 116 227 1332
intro 1333
dne 1334
mp 465 227 1335
intro 1336
gen 1337
mp 116 227 1338
intro 1339
dne 1340
intro 1341
intro 1342
gen 1343
gen 1344
gen 1345
mp 126 1246 1346
intro 1347
= 650 1
spec 106 0 227
= 729 1
subst 1351 5 1 227 813
mp 1349 1350 1352
intro 1353
intro 1354
gen 1355
gen 1356
mp 111 1348 1357
intro 1358
spec 100 1 227
spec 3 1 227
mp 3 1360 1361
intro 1362
gen 1363
mp 103 1359 1364
intro 1365
= 648 1
spec 95 0 227
mp 1367 1368 654
intro 1369
gen 1370
mp 98 1366 1371
intro 1372
spec 90 1 227
spec 56 1 227
mp 56 1374 1375
intro 1376
gen 1377
mp 93 1373 1378
intro 1379
* 69 154
* 5 154
* 17 1382
= 1381 1383
imp 84 1384
all 1385
* 59 0
* 1 0
* 5 1388
= 1387 1389
ind 84
* 69 0
= 1392 1
* 5 0
= 414 70
= 1 1394
mul0 1
law 1397
refl 1388
law 1399
subst 1396 1388 0 1398 1400
refl 1394
law 1402
subst 1395 0 1388 1401 1403
= 1 414
mul0 5
law 1406
subst 1405 1394 0 1407 1403
subst 391 1394 1389 1404 1408
mul0 59
law 1410
subst 1393 0 1389 1409 1411
mp 1390 1391 1412
* 112 17
* 1414 6
= 1415 1
+ 82 69
* 1414 5
+ 1418 1414
= 1419 1
+ 83 69
* 112 69
+ 1422 1414
= 1423 1
+ 59 5
* 17 1425
+ 69 17
* 112 1427
= 1428 261
* 17 6
= 1 1430
mulS 5 1
law 1432
refl 1382
law 1434
subst 1431 1382 1425 1433 1435
refl 1426
law 1437
subst 1429 1425 1382 1436 1438
= 1 1428
+ 69 1
* 112 1441
+ 1422 261
= 1442 1443
* 127 8
+ 383 906
= 1445 1446
all 1447
spec 74 17 227
spec 1448 59 1449
spec 1444 5 1450
subst 1440 1426 1421 1451 1438
subst 1424 1426 1383 1439 1452
+ 1 1414
= 1419 1454
refl 1417
law 1456
subst 1455 82 83 227 1457
subst 1420 1421 1383 1453 1458
mulS 69 1
law 1460
subst 1416 1417 1383 1459 1461
intro 1462
gen 1463
mp 1386 1413 1464
gen 1465
gen 1466
mp 87 1380 1467
intro 1468
+ 112 17
* 1470 5
= 1471 1
* 1 18
* 5 1470
= 1474 1
+ 1055 64
+ 905 955
= 1477 1
+ 70 64
+ 135 955
= 1480 344
spec 66 1 227
spec 65 5 1482
refl 1479
law 1484
subst 1481 64 59 1483 1485
+ 1 955
= 1477 1487
spec 65 17 1482
refl 1476
law 1490
subst 1488 1055 70 1489 1491
subst 1478 1479 77 1486 1492
* 5 113
+ 905 59
= 1494 1495
spec 74 1 227
spec 73 17 1497
spec 1496 5 1498
subst 1475 1476 77 1493 1499
* 1470 1
* 1 1470
= 1501 1502
spec 66 18 227
spec 1503 1 1504
subst 1472 1473 77 1500 1505
gen 1506
gen 1507
gen 1508
mp 81 1469 1509
intro 1510
* 17 793
* 17 154
+ 69 1513
= 1512 1514
imp 72 1515
all 1516
* 5 648
+ 59 1394
= 1518 1519
ind 72
* 17 650
= 1522 1
= 69 1
+ 59 0
+ 69 0
= 1526 1441
refl 1525
law 1528
subst 1527 0 1394 1408 1529
= 1 1526
add0 59
law 1532
subst 1531 1525 59 1533 1529
subst 1524 1525 1519 1530 1534
= 1522 70
refl 1518
law 1537
subst 1536 648 1 654 1538
subst 1523 59 1519 1535 1539
mp 1520 1521 1540
* 112 807
= 1542 1
* 17 9
s 18
* 112 1545
= 1546 1
+ 68 17
* 112 18
+ 1549 112
= 1550 1
+ 71 17
+ 1414 135
+ 1553 112
= 1554 1
+ 70 17
+ 69 1556
+ 135 112
+ 1414 1558
+ 1414 1
= 1559 1560
* 112 6
= 1 1562
mulS 17 1
law 1564
refl 1513
law 1566
subst 1563 1513 1556 1565 1567
refl 1557
law 1569
subst 1561 1556 1513 1568 1570
+ 1553 1
+ 1414 344
= 1572 1573
* 127 112
+ 1575 5
+ 1576 1
+ 1575 8
= 1577 1578
all 1579
spec 23 69 227
spec 1580 70 1581
spec 1574 17 1582
subst 1555 1557 1514 1571 1583
= 1550 608
refl 1548
law 1586
subst 1585 68 71 227 1587
subst 1551 1552 1514 1584 1588
mulS 17 8
law 1590
subst 1547 1548 1514 1589 1591
= 1542 261
addS 5 1
law 1594
refl 1512
law 1596
subst 1593 793 9 1595 1597
subst 1543 1544 1514 1592 1598
intro 1599
gen 1600
mp 1517 1541 1601
gen 1602
gen 1603
mp 75 1511 1604
intro 1605
* 154 5
= 1382 1607
imp 65 1608
all 1609
= 1388 48
ind 65
= 1394 1
subst 329 48 0 327 331
subst 1613 0 48 1614 1398
mp 1611 1612 1615
= 1430 1
= 1427 1
+ 64 5
* 6 17
= 1 1620
spec 62 1 227
spec 61 5 1622
refl 1607
law 1624
subst 1621 1607 1619 1623 1625
= 1427 42
refl 1425
law 1628
subst 1627 59 64 227 1629
subst 1618 1619 1607 1626 1630
subst 1617 1425 1607 1631 1433
intro 1632
gen 1633
mp 1610 1616 1634
gen 1635
mp 67 1606 1636
intro 1637
* 6 154
+ 1382 154
= 1639 1640
imp 61 1641
all 1642
* 154 0
+ 1388 0
= 1644 1645
ind 61
* 6 0
= 1648 1
+ 1394 0
= 1 1650
add0 1388
law 1652
refl 1645
law 1654
subst 1651 1645 1388 1653 1655
subst 391 1388 1645 1656 1401
mul0 154
law 1658
subst 1649 0 1645 1657 1659
mp 1646 1647 1660
* 162 6
= 1662 1
+ 58 6
* 162 5
+ 1665 162
= 1666 1
+ 60 6
+ 69 5
+ 1669 162
= 1670 1
+ 60 5
s 1672
+ 1669 17
s 1674
= 1675 1
+ 1425 1
s 1677
+ 1427 5
s 1679
= 1680 1
+ 1425 154
+ 1427 6
= 1683 795
refl 1682
law 1685
subst 1684 1425 1382 1436 1686
= 1 1683
addS 1425 1
law 1689
subst 1688 1682 1678 1690 1686
subst 1681 1682 1640 1687 1691
= 1675 154
+ 1669 1
+ 1441 5
= 1694 1695
+ 1414 5
+ 1697 1
+ 1560 5
= 1698 1699
all 1700
spec 29 59 227
spec 1701 1 1702
spec 1696 5 1703
refl 1673
law 1705
subst 1693 1672 1677 1704 1706
subst 1676 1678 1640 1692 1707
addS 60 5
law 1709
subst 1671 1673 1640 1708 1710
= 1666 799
refl 1664
law 1713
subst 1712 58 60 227 1714
subst 1667 1668 1640 1711 1715
mulS 6 1
law 1717
subst 1663 1664 1640 1716 1718
intro 1719
gen 1720
mp 1643 1661 1721
gen 1722
mp 63 1638 1723
intro 1724
* 51 154
= 1726 154
imp 56 1727
all 1728
* 51 0
= 1730 0
ind 56
mul0 51
law 1733
mp 1731 1732 1734
* 51 6
= 1736 1
+ 55 51
* 51 5
+ 1739 51
= 1740 1
+ 55 0
s 1742
+ 1739 0
s 1744
= 1745 1
s 55
s 1739
= 1748 154
refl 1747
law 1750
subst 1749 55 1 227 1751
= 1745 154
add0 55
law 1754
refl 1743
law 1756
subst 1753 1742 55 1755 1757
subst 1746 1747 154 1752 1758
addS 55 0
law 1760
subst 1741 1743 154 1759 1761
mulS 51 1
law 1763
subst 1737 1738 154 1762 1764
intro 1765
gen 1766
mp 1729 1735 1767
mp 57 1725 1768
intro 1769
= 469 1
+ 1388 1
+ 1394 5
= 1773 1
= 1773 13
refl 1772
law 1776
subst 1775 1388 0 1398 1777
subst 1774 2 1 1361 1778
mulS 1 0
law 1780
subst 1771 1772 1 1779 1781
gen 1782
mp 54 1770 1783
intro 1784
* 0 154
= 1786 0
imp 49 1787
all 1788
* 0 0
= 1790 0
ind 49
mul0 0
law 1793
mp 1791 1792 1794
* 0 6
= 1796 1
+ 48 0
+ 328 0
= 1799 1
add0 48
law 1801
subst 1800 48 0 227 1802
mulS 0 1
law 1804
subst 1797 1798 0 1803 1805
intro 1806
gen 1807
mp 1789 1795 1808
mp 50 1785 1809
intro 1810
= 113 25
= 112 17
imp 1812 1813
= 128 8
= 127 5
imp 1815 1816
all 1817
spec 40 17 227
spec 1818 5 1819
spec 1814 1 1820
= 596 1
+ 5 112
= 1823 1
spec 14 5 643
subst 1824 13 8 1825 227
= 113 608
spec 15 17 227
spec 1827 1 1828
subst 1822 42 8 1826 1829
mp 36 1821 1830
intro 1831
gen 1832
gen 1833
gen 1834
mp 47 1811 1835
intro 1836
+ 17 154
= 1838 793
imp 1839 37
imp 38 1840
all 1841
= 650 648
imp 1843 104
ind 38
subst 1351 648 1 654 227
subst 256 650 1 1846 816
intro 1847
mp 1844 1845 1848
s 25
= 1850 9
inj 25 8
law 1852
s 596
= 1854 1
+ 112 6
= 1856 1
subst 1857 793 9 1595 227
= 1 1856
addS 17 1
law 1860
refl 1838
law 1862
subst 1859 1838 1850 1861 1863
subst 1855 1838 9 1858 1864
mp 1851 1853 1865
mp 36 227 1866
intro 1867
intro 1868
gen 1869
mp 1842 1849 1870
gen 1871
gen 1872
mp 41 1837 1873
intro 1874
+ 112 18
= 1876 1
+ 1470 5
= 1878 1
+ 1303 1
+ 17 112
+ 1881 1
+ 17 113
= 1882 1883
spec 1289 17 1290
spec 1884 1 1885
= 1878 13
spec 1827 5 1828
refl 19
law 1889
subst 1887 18 1303 1888 1890
subst 1879 1880 31 1886 1891
= 1 1878
+ 1470 1
+ 112 25
= 1894 1895
= 1263 1247
all 1897
spec 23 17 227
spec 1898 5 1899
spec 1896 1 1900
subst 1893 19 20 1901 1890
subst 1877 19 31 1892 1902
gen 1903
gen 1904
gen 1905
mp 35 1875 1906
intro 1907
+ 17 13
+ 596 17
= 1 1910
spec 1898 1 1899
spec 1288 5 1912
refl 26
law 1914
subst 1911 26 1909 1913 1915
= 1876 113
refl 20
law 1918
subst 1917 8 13 827 1919
subst 1877 1909 26 1916 1920
subst 1879 20 26 1921 1901
gen 1922
gen 1923
gen 1924
mp 30 1908 1925
intro 1926
+ 18 154
+ 17 793
= 1928 1929
imp 21 1930
all 1931
+ 8 0
+ 5 648
= 1933 1934
ind 21
+ 18 0
= 1937 1
= 18 25
= 1 650
refl 648
law 1941
subst 1940 648 1 654 1942
refl 8
law 1944
subst 1939 1 648 1943 1945
add0 8
law 1947
subst 1938 8 1934 1946 1948
mp 1935 1936 1949
+ 1470 6
= 1951 1
s 19
s 1878
= 1954 1
s 20
s 1876
= 1957 1
+ 17 9
+ 112 1545
= 1960 113
= 1 807
subst 1962 793 9 1595 875
refl 1959
law 1964
subst 1961 9 793 1963 1965
= 1 1960
addS 17 8
law 1968
subst 1967 1959 1956 1969 1965
subst 1958 1959 1929 1966 1970
= 1954 154
refl 1953
law 1973
subst 1972 19 20 227 1974
subst 1955 1956 1929 1971 1975
addS 18 1
law 1977
subst 1952 1953 1929 1976 1978
intro 1979
gen 1980
mp 1932 1950 1981
gen 1982
gen 1983
mp 24 1927 1984
intro 1985
+ 154 5
= 793 1987
imp 14 1988
all 1989
= 648 2
ind 14
+ 0 5
= 1 1993
refl 2
law 1995
subst 1994 2 1 1361 1996
subst 1349 1 2 1997 654
mp 1991 1992 1998
= 1545 1
s 13
+ 6 17
= 1 2002
spec 11 1 227
spec 10 5 2004
refl 1987
law 2006
subst 2003 1987 2001 2005 2007
= 1545 154
refl 9
law 2010
subst 2009 8 13 227 2011
subst 2000 2001 1987 2008 2012
subst 808 9 1987 2013 1595
intro 2014
gen 2015
mp 1990 1999 2016
gen 2017
mp 16 1986 2018
intro 2019
+ 6 154
s 793
= 2021 2022
imp 10 2023
all 2024
+ 154 0
= 2026 649
ind 10
+ 6 0
= 2029 1
subst 759 1 648 1943 782
add0 154
law 2032
subst 2030 154 649 2031 2033
mp 2027 2028 2034
+ 162 6
= 2036 1
s 7
s 809
= 2039 1
s 9
s 1545
= 2042 154
refl 2041
law 2044
subst 2043 9 793 1963 2045
= 2039 154
refl 2038
law 2048
subst 2047 7 9 227 2049
subst 2040 2041 2022 2046 2050
addS 6 1
law 2052
subst 2037 2038 2022 2051 2053
intro 2054
gen 2055
mp 2025 2035 2056
gen 2057
mp 12 2020 2058
intro 2059
+ 0 154
= 2061 154
imp 3 2062
all 2063
+ 0 0
= 2065 0
ind 3
add0 0
law 2068
mp 2066 2067 2069
+ 0 6
= 2071 1
s 2
s 1993
= 2074 154
refl 2073
law 2076
subst 2075 2 1 227 2077
addS 0 1
law 2079
subst 2072 2073 154 2078 2080
intro 2081
gen 2082
mp 2064 2070 2083
mp 4 2060 2084"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ 0)) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → (False → False)) → (((False → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ 0)) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ 0))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0))))) → (False → False)) ∧ ((False → False) → (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ 0))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0)))))))) :=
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
