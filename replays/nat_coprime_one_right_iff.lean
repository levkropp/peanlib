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
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
= 2 10
imp 11 5
all 12
imp 13 5
= 1 10
imp 14 15
imp 8 16
all 17
imp 5 5
imp 18 19
imp 19 18
imp 21 5
imp 20 22
imp 23 5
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
imp 209 219
all 222
imp 221 223
imp 223 221
hyp
intro 226
intro 227
mp 225 226 228
spec 219 1 226
mp 217 230 226
intro 231
intro 232
gen 233
intro 234
mp 224 229 235
intro 236
gen 237
intro 238
spec 212 1 226
spec 211 51 240
mp 217 241 226
spec 92 1 226
mp 92 242 243
intro 244
gen 245
mp 220 239 246
intro 247
= 5 0
imp 249 89
= 8 112
imp 251 89
all 252
imp 253 89
= 17 1
imp 254 255
imp 121 256
spec 178 5 226
spec 257 1 258
* 112 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 153 121
imp 264 265
spec 198 5 226
spec 266 1 267
mp 195 268 226
mp 153 269 226
mp 108 259 270
spec 198 1 226
spec 197 5 272
mp 209 273 226
mp 250 274 226
mp 175 271 275
mp 104 226 276
intro 277
= 1 5
= 1 17
refl 5
law 281
subst 280 5 0 226 282
subst 104 0 5 283 226
intro 284
= 48 17
imp 286 89
all 287
imp 288 89
spec 204 5 226
= 59 112
imp 291 89
all 292
imp 293 89
subst 294 1 0 226 226
mp 289 290 295
mp 249 285 296
refl 1
law 298
subst 279 1 5 297 299
mp 104 226 300
intro 301
mp 153 278 302
intro 303
dne 304
mp 104 226 305
intro 306
subst 279 1 0 226 299
subst 255 0 1 308 226
intro 309
spec 204 1 226
subst 209 5 0 226 226
mp 203 311 312
mp 152 310 313
mp 104 226 314
intro 315
mp 250 307 316
intro 317
dne 318
intro 319
intro 320
gen 321
gen 322
mp 213 248 323
intro 324
spec 49 1 226
* 0 5
= 1 327
refl 48
law 329
subst 328 48 5 226 330
subst 255 48 0 326 331
mp 249 226 332
intro 333
gen 334
mp 202 226 335
intro 336
dne 337
intro 338
gen 339
mp 205 325 340
intro 341
+ 135 1
= 343 17
imp 344 89
all 345
imp 346 89
= 113 135
imp 348 89
all 349
imp 350 89
= 128 133
imp 352 89
all 353
imp 354 89
= 134 5
imp 356 89
all 357
imp 358 89
= 128 5
imp 360 89
all 361
imp 362 89
imp 359 363
imp 355 364
v n5
+ 366 1
= 367 17
imp 368 89
all 369
imp 370 89
= 367 5
imp 372 89
all 373
imp 374 89
imp 108 375
imp 371 376
all 377
spec 125 17 226
spec 378 70 379
spec 365 5 380
* 127 5
= 128 382
imp 383 89
all 384
imp 385 89
imp 184 386
spec 190 17 226
spec 387 1 388
= 0 1
imp 390 89
imp 391 184
imp 102 392
spec 170 0 226
spec 393 1 394
spec 102 1 226
mp 102 395 396
refl 0
law 398
subst 152 0 1 226 399
mp 152 226 400
intro 401
mp 391 397 402
mp 184 389 403
mp 351 381 404
= 135 1
imp 406 359
spec 110 70 226
spec 407 5 408
mp 192 409 226
mp 347 405 410
intro 411
* 17 0
mul0 17
law 414
= 135 260
refl 70
law 417
subst 416 1 0 226 418
subst 406 413 0 415 419
= 1 135
subst 421 70 5 226 418
subst 255 70 0 420 422
mp 249 226 423
intro 424
mp 153 412 425
mp 117 226 426
intro 427
gen 428
mp 194 226 429
intro 430
dne 431
intro 432
intro 433
gen 434
gen 435
mp 199 342 436
intro 437
* 17 51
+ 439 1
= 440 69
imp 441 89
all 442
imp 443 89
= 25 439
imp 445 89
all 446
imp 447 89
* 112 51
= 113 449
imp 450 89
all 451
imp 452 89
+ 449 1
= 454 5
imp 455 89
all 456
imp 457 89
imp 458 121
imp 453 459
= 128 17
imp 461 89
all 462
imp 463 89
imp 108 363
imp 464 465
all 466
* 5 51
spec 125 5 226
spec 467 468 469
spec 460 59 470
= 5 468
imp 255 121
spec 110 5 226
spec 473 468 474
= 1 439
spec 53 5 226
refl 468
law 478
subst 476 468 5 477 479
mp 472 475 480
mp 448 471 481
= 25 17
imp 483 89
all 484
imp 485 89
= 113 112
imp 487 89
all 488
imp 489 89
= 454 135
imp 491 89
all 492
imp 493 89
imp 184 494
imp 490 495
= 128 127
imp 497 89
all 498
imp 499 89
= 134 382
imp 501 89
all 502
imp 503 89
imp 108 504
imp 500 505
all 506
= 367 112
imp 508 89
all 509
imp 510 89
* 366 17
+ 512 1
= 513 135
imp 514 89
all 515
imp 516 89
imp 108 517
imp 511 518
all 519
all 520
spec 144 5 226
spec 521 5 522
spec 507 51 523
spec 496 1 524
spec 97 5 226
mp 486 525 526
mp 184 527 226
mp 444 482 528
intro 529
gen 530
gen 531
mp 191 438 532
intro 533
= 163 17
imp 535 89
all 536
imp 537 89
spec 150 5 226
s 112
+ 540 1
= 541 17
imp 542 89
all 543
imp 544 89
= 541 5
imp 546 89
all 547
imp 548 89
imp 108 549
imp 545 550
s 127
+ 552 1
= 553 17
imp 554 89
all 555
imp 556 89
= 553 5
imp 558 89
all 559
imp 560 89
imp 108 561
imp 557 562
all 563
spec 125 6 226
spec 564 1 565
spec 551 5 566
imp 255 89
imp 568 549
imp 121 569
spec 170 5 226
spec 570 1 571
mp 108 572 226
mp 161 573 226
mp 167 567 574
mp 175 575 226
mp 538 539 576
intro 577
dne 578
intro 579
intro 580
gen 581
gen 582
mp 179 534 583
intro 584
spec 159 1 226
mp 153 586 226
= 553 112
imp 588 89
all 589
imp 590 89
spec 589 1 226
+ 552 5
= 593 1
+ 112 5
= 1 112
+ 127 17
= 1 597
refl 595
law 599
subst 598 595 17 226 600
refl 17
law 602
subst 596 17 595 601 603
= 593 128
subst 280 5 154 226 282
+ 1 112
+ 51 607
+ 112 154
+ 127 6
= 1 610
= 610 1
+ 112 180
+ 51 5
+ 127 614
= 615 1
+ 51 113
+ 127 5
+ 51 618
= 619 180
+ 1 127
= 128 621
spec 15 112 226
spec 622 1 623
refl 617
law 625
subst 620 113 607 624 626
+ 127 180
+ 51 128
= 628 629
+ 366 8
+ 5 367
= 631 632
all 633
spec 34 112 226
spec 634 51 635
spec 630 1 636
subst 616 617 608 627 637
= 610 128
= 6 1
+ 1 51
spec 15 1 226
spec 14 51 642
+ 5 51
= 1 644
= 644 1
+ 1 0
s 647
+ 5 0
s 649
= 650 154
add0 1
law 652
refl 648
law 654
subst 651 647 1 653 655
addS 1 0
law 657
subst 646 648 154 656 658
refl 641
law 660
subst 645 641 154 659 661
subst 640 641 180 643 662
refl 609
law 664
subst 639 154 180 663 665
subst 612 613 608 638 666
subst 611 609 608 667 665
+ 51 112
+ 669 1
+ 51 127
+ 671 5
= 672 1
+ 671 1
= 674 629
+ 614 1
+ 51 8
= 676 677
all 678
spec 23 51 226
spec 679 112 680
spec 675 1 681
subst 673 617 608 627 682
= 593 13
= 552 1
+ 112 51
spec 622 51 623
+ 127 51
= 1 688
= 688 1
+ 112 0
s 691
+ 127 0
s 693
= 694 154
add0 112
law 696
refl 692
law 698
subst 695 691 112 697 699
addS 112 0
law 701
subst 690 692 540 700 702
refl 686
law 704
subst 689 686 540 703 705
subst 685 686 669 687 706
refl 541
law 708
subst 684 540 669 707 709
subst 594 670 608 683 710
subst 594 608 609 668 711
subst 605 154 5 606 712
subst 594 595 17 604 713
mp 542 592 714
intro 715
mp 591 226 716
intro 717
gen 718
mp 157 587 719
intro 720
dne 721
mp 545 226 722
intro 723
= 112 1
= 112 113
= 1 691
+ 17 0
add0 17
law 729
refl 728
law 731
subst 727 728 17 730 732
subst 726 0 1 308 733
subst 725 25 5 226 734
mp 37 226 735
intro 736
dne 737
mp 545 226 738
intro 739
mp 153 724 740
intro 741
dne 742
mp 545 226 743
intro 744
gen 745
mp 107 226 746
intro 747
dne 748
intro 749
intro 750
gen 751
gen 752
mp 171 585 753
intro 754
= 154 0
imp 756 89
= 6 154
imp 758 89
all 759
imp 760 89
imp 757 761
imp 159 762
all 763
= 0 0
imp 765 89
= 0 154
imp 767 89
all 768
imp 769 89
imp 766 770
ind 159
mp 765 226 399
intro 773
dne 774
intro 775
mp 771 772 776
= 154 154
spec 759 1 226
refl 154
law 780
mp 778 779 781
intro 782
intro 783
intro 784
gen 785
mp 764 777 786
mp 160 755 787
intro 788
nz 1
law 790
+ 5 154
= 792 649
+ 1 6
= 794 647
= 6 0
imp 795 796
+ 1 162
= 798 13
= 162 5
imp 799 800
all 801
spec 46 154 226
spec 802 0 803
spec 797 5 804
+ 17 6
= 806 1
+ 162 5
= 808 1
= 1 728
add0 5
law 811
refl 649
law 813
subst 810 649 5 812 814
subst 809 5 649 815 226
+ 51 13
= 1 808
+ 51 17
+ 819 5
= 820 1
+ 51 18
= 822 180
= 25 42
spec 15 5 226
spec 824 1 825
refl 677
law 827
subst 823 8 13 826 828
+ 819 1
+ 51 25
= 830 831
spec 679 5 680
spec 832 1 833
subst 821 677 817 829 834
= 808 13
= 162 1
spec 824 51 825
+ 17 51
= 1 839
= 839 1
s 728
= 842 154
refl 650
law 844
subst 843 649 5 812 845
addS 5 0
law 847
subst 841 650 6 846 848
refl 644
law 850
subst 840 644 6 849 851
subst 837 644 614 838 852
refl 7
law 854
subst 836 6 614 853 855
subst 809 676 817 835 856
subst 818 7 817 857 855
+ 5 180
+ 17 614
= 860 1
+ 17 180
= 862 831
+ 112 8
+ 5 113
= 864 865
all 866
spec 34 5 226
spec 867 51 868
spec 863 1 869
subst 861 677 817 829 870
= 806 25
refl 792
law 873
subst 872 154 180 663 874
subst 807 859 817 871 875
subst 807 817 7 858 876
subst 807 7 649 816 877
mp 793 805 878
mp 756 791 879
mp 89 226 880
intro 881
gen 882
mp 148 226 883
intro 884
dne 885
intro 886
gen 887
mp 151 789 888
intro 889
* 366 112
+ 891 1
= 892 133
imp 893 89
all 894
imp 895 89
v n6
* 897 127
+ 898 1
= 899 891
imp 900 89
all 901
imp 902 89
* 5 112
* 127 1
+ 904 905
+ 891 906
= 907 133
spec 901 906 226
* 17 127
+ 910 64
+ 898 911
* 1 112
= 912 913
+ 366 5
= 1 366
+ 897 17
= 1 917
refl 915
law 919
subst 918 915 127 226 920
refl 127
law 922
subst 916 127 915 921 923
* 917 5
+ 910 925
+ 898 926
* 917 1
= 927 928
= 1 618
refl 113
law 931
subst 930 113 17 226 932
subst 596 17 113 933 603
= 927 1
* 1 366
* 112 366
+ 904 937
+ 936 938
+ 64 939
* 915 113
* 917 618
= 1 942
= 942 1
+ 5 366
* 945 607
+ 17 897
+ 5 127
* 947 948
= 949 1
+ 64 904
+ 936 937
+ 951 952
* 5 17
+ 954 910
* 5 897
* 127 897
+ 956 957
+ 955 958
= 959 1
+ 904 952
+ 64 961
+ 910 958
+ 954 963
+ 954 1
= 964 965
+ 956 1
+ 910 967
+ 910 1
+ 956 969
= 968 970
+ 937 8
+ 937 1
+ 5 973
= 972 974
all 975
spec 34 904 226
spec 976 936 977
spec 971 937 978
refl 962
law 980
subst 966 961 939 979 981
+ 955 1
+ 954 969
= 983 984
* 17 112
+ 986 5
+ 987 1
+ 986 8
= 988 989
all 990
spec 23 64 226
spec 991 904 992
spec 985 952 993
subst 960 962 940 982 994
* 5 607
* 366 607
+ 996 997
* 17 948
* 897 948
+ 999 1000
= 1001 1
+ 951 997
+ 955 1000
= 1004 983
= 1000 1
* 366 1
+ 1007 891
* 897 5
+ 1009 898
= 1010 1
+ 936 891
+ 956 898
= 1013 967
* 897 1
* 1 897
= 1015 1016
spec 66 366 226
spec 1017 112 1018
refl 1012
law 1020
subst 1014 891 937 1019 1021
+ 1 898
= 1010 1023
spec 1017 1 1018
refl 1008
law 1026
subst 1024 1007 936 1025 1027
subst 1011 1012 952 1022 1028
* 897 8
+ 1009 1015
= 1030 1031
v n7
* 1033 8
* 1033 5
* 1033 1
+ 1035 1036
= 1034 1037
all 1038
spec 74 366 226
spec 1039 1 1040
spec 1032 112 1041
subst 1006 1008 952 1029 1042
refl 1003
law 1044
subst 1005 997 952 1043 1045
+ 1 1000
= 1001 1047
= 999 1
+ 59 904
+ 69 910
+ 1 910
= 1051 1052
* 1 17
= 70 1054
spec 66 5 226
spec 1055 1 1056
refl 1050
law 1058
subst 1053 59 64 1057 1059
* 112 8
+ 135 260
= 1061 1062
all 1063
spec 74 5 226
spec 1064 1 1065
spec 72 112 1066
subst 1049 1050 951 1060 1067
refl 998
law 1069
subst 1048 996 951 1068 1070
subst 1002 1003 953 1046 1071
* 947 1
+ 70 1015
= 1073 1074
* 595 1
+ 260 59
= 1076 1077
all 1078
spec 80 5 226
spec 1079 366 1080
spec 1075 607 1081
subst 950 998 953 1072 1082
subst 950 953 940 995 1083
* 945 113
* 947 618
= 1086 1073
refl 1085
law 1088
subst 1087 113 607 624 1089
* 1 618
= 942 1091
+ 897 1
+ 1 897
= 1093 1094
spec 15 366 226
spec 1095 5 1096
refl 941
law 1098
subst 1092 915 945 1097 1099
subst 944 1085 946 1090 1100
subst 944 946 940 1084 1101
subst 943 941 940 1102 1099
+ 936 904
+ 64 1104
+ 937 1105
+ 956 910
+ 954 1107
+ 957 1108
= 1109 1
+ 937 1104
+ 64 1111
+ 957 1107
+ 954 1113
= 1114 965
= 1113 1
+ 937 904
+ 936 1117
+ 957 910
+ 956 1119
= 1120 967
+ 957 1
+ 1 957
= 1122 1123
spec 15 937 226
spec 1124 904 1125
refl 1118
law 1127
subst 1121 1117 938 1126 1128
+ 957 967
+ 956 1122
= 1130 1131
* 366 1033
+ 1133 8
+ 1133 1
+ 5 1135
= 1134 1136
all 1137
spec 34 937 226
spec 1138 936 1139
spec 1132 904 1140
subst 1116 1118 939 1129 1141
refl 1112
law 1143
subst 1115 1111 939 1142 1144
+ 957 965
+ 954 1122
= 1146 1147
spec 1138 64 1139
spec 1148 1104 1149
subst 1110 1112 940 1145 1150
* 915 1
+ 904 1152
+ 937 1153
+ 957 926
= 1155 1122
= 926 1
+ 64 936
+ 904 1158
+ 954 956
+ 910 1160
= 1161 1
+ 904 936
+ 64 1163
+ 910 956
+ 954 1165
= 1166 965
= 969 1052
spec 15 904 226
spec 1168 936 1169
refl 1164
law 1171
subst 1167 1163 1104 1170 1172
+ 910 965
= 1174 984
spec 976 64 977
spec 1175 936 1176
subst 1162 1164 1105 1173 1177
= 926 969
= 925 1
* 945 1
* 947 5
= 1182 1
+ 59 1007
+ 69 1009
= 1185 1
+ 64 1007
+ 954 1009
= 1188 965
refl 1187
law 1190
subst 1189 1007 936 1025 1191
+ 1 1009
= 1185 1193
refl 1184
law 1195
subst 1194 59 64 1057 1196
subst 1186 1187 1158 1192 1197
spec 1075 1 1081
subst 1183 1184 1158 1198 1199
= 925 64
refl 1152
law 1202
subst 1201 915 945 1097 1203
subst 1180 1181 1158 1200 1204
refl 1153
law 1206
subst 1179 1152 1158 1205 1207
subst 1157 1159 1105 1178 1208
refl 1154
law 1210
subst 1156 1153 1105 1209 1211
+ 1 926
= 927 1213
+ 891 1153
refl 1215
law 1216
subst 1214 891 937 1019 1217
subst 935 1154 1106 1212 1218
subst 935 1106 940 1151 1219
subst 935 940 941 1103 1220
subst 929 113 17 934 1221
subst 914 915 127 924 1222
mp 908 909 1223
intro 1224
mp 903 226 1225
intro 1226
gen 1227
mp 116 226 1228
intro 1229
dne 1230
mp 896 226 1231
intro 1232
gen 1233
mp 131 226 1234
intro 1235
dne 1236
intro 1237
intro 1238
gen 1239
gen 1240
gen 1241
gen 1242
mp 145 890 1243
intro 1244
+ 127 8
= 1246 17
spec 509 8 226
+ 366 18
= 1249 1
= 1249 13
= 1 127
+ 366 17
= 1 1253
refl 618
law 1255
subst 1254 618 112 226 1256
refl 112
law 1258
subst 1252 112 618 1257 1259
+ 1 948
+ 618 1
+ 1253 5
= 1 1263
= 1263 1
+ 948 1
+ 17 366
+ 1267 5
= 1268 1
+ 5 621
spec 867 1 868
spec 32 127 1271
+ 5 128
+ 17 915
= 1274 25
+ 1 366
= 367 1276
spec 15 127 226
spec 1277 1 1278
refl 1273
law 1280
subst 1275 128 621 1279 1281
+ 1267 1
+ 17 367
= 1283 1284
+ 595 1
= 1286 864
all 1287
spec 23 5 226
spec 1288 127 1289
spec 1285 1 1290
subst 1269 1273 1270 1282 1291
subst 1269 1270 1261 1272 1292
= 1263 13
spec 1277 5 1278
refl 1262
law 1296
subst 1294 618 948 1295 1297
subst 1265 1266 1261 1293 1298
subst 1264 1262 1261 1299 1297
+ 127 13
+ 5 17
+ 366 1302
= 1303 1
+ 1 618
+ 5 1253
= 1306 8
refl 1305
law 1308
subst 1307 618 948 1295 1309
+ 897 8
+ 5 1093
= 1311 1312
all 1313
spec 34 127 226
spec 1314 1 1315
spec 633 5 1316
subst 1304 1305 1261 1310 1317
= 1249 367
refl 1246
law 1320
subst 1319 8 13 826 1321
subst 1250 1301 1261 1318 1322
subst 1250 1261 1262 1300 1323
subst 1251 618 112 1260 1324
subst 1250 113 17 934 1325
mp 1247 1248 1326
intro 1327
mp 511 226 1328
intro 1329
gen 1330
mp 116 226 1331
intro 1332
dne 1333
mp 464 226 1334
intro 1335
gen 1336
mp 116 226 1337
intro 1338
dne 1339
intro 1340
intro 1341
gen 1342
gen 1343
gen 1344
mp 126 1245 1345
intro 1346
= 649 1
spec 106 0 226
= 728 1
subst 1350 5 1 226 812
mp 1348 1349 1351
intro 1352
intro 1353
gen 1354
gen 1355
mp 111 1347 1356
intro 1357
spec 100 1 226
spec 3 1 226
mp 3 1359 1360
intro 1361
gen 1362
mp 103 1358 1363
intro 1364
= 647 1
spec 95 0 226
mp 1366 1367 653
intro 1368
gen 1369
mp 98 1365 1370
intro 1371
spec 90 1 226
spec 56 1 226
mp 56 1373 1374
intro 1375
gen 1376
mp 93 1372 1377
intro 1378
* 69 154
* 5 154
* 17 1381
= 1380 1382
imp 84 1383
all 1384
* 59 0
* 1 0
* 5 1387
= 1386 1388
ind 84
* 69 0
= 1391 1
* 5 0
= 413 70
= 1 1393
mul0 1
law 1396
refl 1387
law 1398
subst 1395 1387 0 1397 1399
refl 1393
law 1401
subst 1394 0 1387 1400 1402
= 1 413
mul0 5
law 1405
subst 1404 1393 0 1406 1402
subst 390 1393 1388 1403 1407
mul0 59
law 1409
subst 1392 0 1388 1408 1410
mp 1389 1390 1411
* 112 17
* 1413 6
= 1414 1
+ 82 69
* 1413 5
+ 1417 1413
= 1418 1
+ 83 69
* 112 69
+ 1421 1413
= 1422 1
+ 59 5
* 17 1424
+ 69 17
* 112 1426
= 1427 260
* 17 6
= 1 1429
mulS 5 1
law 1431
refl 1381
law 1433
subst 1430 1381 1424 1432 1434
refl 1425
law 1436
subst 1428 1424 1381 1435 1437
= 1 1427
+ 69 1
* 112 1440
+ 1421 260
= 1441 1442
* 127 8
+ 382 905
= 1444 1445
all 1446
spec 74 17 226
spec 1447 59 1448
spec 1443 5 1449
subst 1439 1425 1420 1450 1437
subst 1423 1425 1382 1438 1451
+ 1 1413
= 1418 1453
refl 1416
law 1455
subst 1454 82 83 226 1456
subst 1419 1420 1382 1452 1457
mulS 69 1
law 1459
subst 1415 1416 1382 1458 1460
intro 1461
gen 1462
mp 1385 1412 1463
gen 1464
gen 1465
mp 87 1379 1466
intro 1467
+ 112 17
* 1469 5
= 1470 1
* 1 18
* 5 1469
= 1473 1
+ 1054 64
+ 904 954
= 1476 1
+ 70 64
+ 135 954
= 1479 343
spec 66 1 226
spec 65 5 1481
refl 1478
law 1483
subst 1480 64 59 1482 1484
+ 1 954
= 1476 1486
spec 65 17 1481
refl 1475
law 1489
subst 1487 1054 70 1488 1490
subst 1477 1478 77 1485 1491
* 5 113
+ 904 59
= 1493 1494
spec 74 1 226
spec 73 17 1496
spec 1495 5 1497
subst 1474 1475 77 1492 1498
* 1469 1
* 1 1469
= 1500 1501
spec 66 18 226
spec 1502 1 1503
subst 1471 1472 77 1499 1504
gen 1505
gen 1506
gen 1507
mp 81 1468 1508
intro 1509
* 17 792
* 17 154
+ 69 1512
= 1511 1513
imp 72 1514
all 1515
* 5 647
+ 59 1393
= 1517 1518
ind 72
* 17 649
= 1521 1
= 69 1
+ 59 0
+ 69 0
= 1525 1440
refl 1524
law 1527
subst 1526 0 1393 1407 1528
= 1 1525
add0 59
law 1531
subst 1530 1524 59 1532 1528
subst 1523 1524 1518 1529 1533
= 1521 70
refl 1517
law 1536
subst 1535 647 1 653 1537
subst 1522 59 1518 1534 1538
mp 1519 1520 1539
* 112 806
= 1541 1
* 17 9
s 18
* 112 1544
= 1545 1
+ 68 17
* 112 18
+ 1548 112
= 1549 1
+ 71 17
+ 1413 135
+ 1552 112
= 1553 1
+ 70 17
+ 69 1555
+ 135 112
+ 1413 1557
+ 1413 1
= 1558 1559
* 112 6
= 1 1561
mulS 17 1
law 1563
refl 1512
law 1565
subst 1562 1512 1555 1564 1566
refl 1556
law 1568
subst 1560 1555 1512 1567 1569
+ 1552 1
+ 1413 343
= 1571 1572
* 127 112
+ 1574 5
+ 1575 1
+ 1574 8
= 1576 1577
all 1578
spec 23 69 226
spec 1579 70 1580
spec 1573 17 1581
subst 1554 1556 1513 1570 1582
= 1549 607
refl 1547
law 1585
subst 1584 68 71 226 1586
subst 1550 1551 1513 1583 1587
mulS 17 8
law 1589
subst 1546 1547 1513 1588 1590
= 1541 260
addS 5 1
law 1593
refl 1511
law 1595
subst 1592 792 9 1594 1596
subst 1542 1543 1513 1591 1597
intro 1598
gen 1599
mp 1516 1540 1600
gen 1601
gen 1602
mp 75 1510 1603
intro 1604
* 154 5
= 1381 1606
imp 65 1607
all 1608
= 1387 48
ind 65
= 1393 1
subst 328 48 0 326 330
subst 1612 0 48 1613 1397
mp 1610 1611 1614
= 1429 1
= 1426 1
+ 64 5
* 6 17
= 1 1619
spec 62 1 226
spec 61 5 1621
refl 1606
law 1623
subst 1620 1606 1618 1622 1624
= 1426 42
refl 1424
law 1627
subst 1626 59 64 226 1628
subst 1617 1618 1606 1625 1629
subst 1616 1424 1606 1630 1432
intro 1631
gen 1632
mp 1609 1615 1633
gen 1634
mp 67 1605 1635
intro 1636
* 6 154
+ 1381 154
= 1638 1639
imp 61 1640
all 1641
* 154 0
+ 1387 0
= 1643 1644
ind 61
* 6 0
= 1647 1
+ 1393 0
= 1 1649
add0 1387
law 1651
refl 1644
law 1653
subst 1650 1644 1387 1652 1654
subst 390 1387 1644 1655 1400
mul0 154
law 1657
subst 1648 0 1644 1656 1658
mp 1645 1646 1659
* 162 6
= 1661 1
+ 58 6
* 162 5
+ 1664 162
= 1665 1
+ 60 6
+ 69 5
+ 1668 162
= 1669 1
+ 60 5
s 1671
+ 1668 17
s 1673
= 1674 1
+ 1424 1
s 1676
+ 1426 5
s 1678
= 1679 1
+ 1424 154
+ 1426 6
= 1682 794
refl 1681
law 1684
subst 1683 1424 1381 1435 1685
= 1 1682
addS 1424 1
law 1688
subst 1687 1681 1677 1689 1685
subst 1680 1681 1639 1686 1690
= 1674 154
+ 1668 1
+ 1440 5
= 1693 1694
+ 1413 5
+ 1696 1
+ 1559 5
= 1697 1698
all 1699
spec 29 59 226
spec 1700 1 1701
spec 1695 5 1702
refl 1672
law 1704
subst 1692 1671 1676 1703 1705
subst 1675 1677 1639 1691 1706
addS 60 5
law 1708
subst 1670 1672 1639 1707 1709
= 1665 798
refl 1663
law 1712
subst 1711 58 60 226 1713
subst 1666 1667 1639 1710 1714
mulS 6 1
law 1716
subst 1662 1663 1639 1715 1717
intro 1718
gen 1719
mp 1642 1660 1720
gen 1721
mp 63 1637 1722
intro 1723
* 51 154
= 1725 154
imp 56 1726
all 1727
* 51 0
= 1729 0
ind 56
mul0 51
law 1732
mp 1730 1731 1733
* 51 6
= 1735 1
+ 55 51
* 51 5
+ 1738 51
= 1739 1
+ 55 0
s 1741
+ 1738 0
s 1743
= 1744 1
s 55
s 1738
= 1747 154
refl 1746
law 1749
subst 1748 55 1 226 1750
= 1744 154
add0 55
law 1753
refl 1742
law 1755
subst 1752 1741 55 1754 1756
subst 1745 1746 154 1751 1757
addS 55 0
law 1759
subst 1740 1742 154 1758 1760
mulS 51 1
law 1762
subst 1736 1737 154 1761 1763
intro 1764
gen 1765
mp 1728 1734 1766
mp 57 1724 1767
intro 1768
= 468 1
+ 1387 1
+ 1393 5
= 1772 1
= 1772 13
refl 1771
law 1775
subst 1774 1387 0 1397 1776
subst 1773 2 1 1360 1777
mulS 1 0
law 1779
subst 1770 1771 1 1778 1780
gen 1781
mp 54 1769 1782
intro 1783
* 0 154
= 1785 0
imp 49 1786
all 1787
* 0 0
= 1789 0
ind 49
mul0 0
law 1792
mp 1790 1791 1793
* 0 6
= 1795 1
+ 48 0
+ 327 0
= 1798 1
add0 48
law 1800
subst 1799 48 0 226 1801
mulS 0 1
law 1803
subst 1796 1797 0 1802 1804
intro 1805
gen 1806
mp 1788 1794 1807
mp 50 1784 1808
intro 1809
= 113 25
= 112 17
imp 1811 1812
= 128 8
= 127 5
imp 1814 1815
all 1816
spec 40 17 226
spec 1817 5 1818
spec 1813 1 1819
= 595 1
+ 5 112
= 1822 1
spec 14 5 642
subst 1823 13 8 1824 226
= 113 607
spec 15 17 226
spec 1826 1 1827
subst 1821 42 8 1825 1828
mp 36 1820 1829
intro 1830
gen 1831
gen 1832
gen 1833
mp 47 1810 1834
intro 1835
+ 17 154
= 1837 792
imp 1838 37
imp 38 1839
all 1840
= 649 647
imp 1842 104
ind 38
subst 1350 647 1 653 226
subst 255 649 1 1845 815
intro 1846
mp 1843 1844 1847
s 25
= 1849 9
inj 25 8
law 1851
s 595
= 1853 1
+ 112 6
= 1855 1
subst 1856 792 9 1594 226
= 1 1855
addS 17 1
law 1859
refl 1837
law 1861
subst 1858 1837 1849 1860 1862
subst 1854 1837 9 1857 1863
mp 1850 1852 1864
mp 36 226 1865
intro 1866
intro 1867
gen 1868
mp 1841 1848 1869
gen 1870
gen 1871
mp 41 1836 1872
intro 1873
+ 112 18
= 1875 1
+ 1469 5
= 1877 1
+ 1302 1
+ 17 112
+ 1880 1
+ 17 113
= 1881 1882
spec 1288 17 1289
spec 1883 1 1884
= 1877 13
spec 1826 5 1827
refl 19
law 1888
subst 1886 18 1302 1887 1889
subst 1878 1879 31 1885 1890
= 1 1877
+ 1469 1
+ 112 25
= 1893 1894
= 1262 1246
all 1896
spec 23 17 226
spec 1897 5 1898
spec 1895 1 1899
subst 1892 19 20 1900 1889
subst 1876 19 31 1891 1901
gen 1902
gen 1903
gen 1904
mp 35 1874 1905
intro 1906
+ 17 13
+ 595 17
= 1 1909
spec 1897 1 1898
spec 1287 5 1911
refl 26
law 1913
subst 1910 26 1908 1912 1914
= 1875 113
refl 20
law 1917
subst 1916 8 13 826 1918
subst 1876 1908 26 1915 1919
subst 1878 20 26 1920 1900
gen 1921
gen 1922
gen 1923
mp 30 1907 1924
intro 1925
+ 18 154
+ 17 792
= 1927 1928
imp 21 1929
all 1930
+ 8 0
+ 5 647
= 1932 1933
ind 21
+ 18 0
= 1936 1
= 18 25
= 1 649
refl 647
law 1940
subst 1939 647 1 653 1941
refl 8
law 1943
subst 1938 1 647 1942 1944
add0 8
law 1946
subst 1937 8 1933 1945 1947
mp 1934 1935 1948
+ 1469 6
= 1950 1
s 19
s 1877
= 1953 1
s 20
s 1875
= 1956 1
+ 17 9
+ 112 1544
= 1959 113
= 1 806
subst 1961 792 9 1594 874
refl 1958
law 1963
subst 1960 9 792 1962 1964
= 1 1959
addS 17 8
law 1967
subst 1966 1958 1955 1968 1964
subst 1957 1958 1928 1965 1969
= 1953 154
refl 1952
law 1972
subst 1971 19 20 226 1973
subst 1954 1955 1928 1970 1974
addS 18 1
law 1976
subst 1951 1952 1928 1975 1977
intro 1978
gen 1979
mp 1931 1949 1980
gen 1981
gen 1982
mp 24 1926 1983
intro 1984
+ 154 5
= 792 1986
imp 14 1987
all 1988
= 647 2
ind 14
+ 0 5
= 1 1992
refl 2
law 1994
subst 1993 2 1 1360 1995
subst 1348 1 2 1996 653
mp 1990 1991 1997
= 1544 1
s 13
+ 6 17
= 1 2001
spec 11 1 226
spec 10 5 2003
refl 1986
law 2005
subst 2002 1986 2000 2004 2006
= 1544 154
refl 9
law 2009
subst 2008 8 13 226 2010
subst 1999 2000 1986 2007 2011
subst 807 9 1986 2012 1594
intro 2013
gen 2014
mp 1989 1998 2015
gen 2016
mp 16 1985 2017
intro 2018
+ 6 154
s 792
= 2020 2021
imp 10 2022
all 2023
+ 154 0
= 2025 648
ind 10
+ 6 0
= 2028 1
subst 758 1 647 1942 781
add0 154
law 2031
subst 2029 154 648 2030 2032
mp 2026 2027 2033
+ 162 6
= 2035 1
s 7
s 808
= 2038 1
s 9
s 1544
= 2041 154
refl 2040
law 2043
subst 2042 9 792 1962 2044
= 2038 154
refl 2037
law 2047
subst 2046 7 9 226 2048
subst 2039 2040 2021 2045 2049
addS 6 1
law 2051
subst 2036 2037 2021 2050 2052
intro 2053
gen 2054
mp 2024 2034 2055
gen 2056
mp 12 2019 2057
intro 2058
+ 0 154
= 2060 154
imp 3 2061
all 2062
+ 0 0
= 2064 0
ind 3
add0 0
law 2067
mp 2065 2066 2068
+ 0 6
= 2070 1
s 2
s 1992
= 2073 154
refl 2072
law 2075
subst 2074 2 1 226 2076
addS 0 1
law 2078
subst 2071 2072 154 2077 2079
intro 2080
gen 2081
mp 2063 2069 2082
mp 4 2059 2083"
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
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ 0)) → False)) → False) → (n1 = (Nat.succ 0))))) → (False → False)) → (((False → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ 0)) → False)) → False) → (n1 = (Nat.succ 0)))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ 0))) → (n1 = (Nat.succ 0))))) → (False → False)) ∧ ((False → False) → (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ 0))) → (n1 = (Nat.succ 0)))))))) :=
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
