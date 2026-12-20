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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
imp 34 18
imp 17 42
all 43
= 11 3
imp 45 7
imp 44 46
imp 46 44
imp 48 7
imp 47 49
imp 50 7
imp 41 51
imp 26 52
all 53
all 54"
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
= 7 5
imp 117 89
all 118
imp 119 89
imp 120 89
all 121
s 17
+ 123 1
= 124 5
imp 125 89
all 126
imp 127 89
imp 94 89
imp 128 129
all 130
all 131
= 59 102
imp 133 89
all 134
imp 135 89
= 59 17
imp 137 89
all 138
imp 139 89
= 1 51
imp 140 141
imp 136 142
all 143
imp 129 144
imp 144 129
hyp
= 70 5
imp 148 89
all 149
imp 150 89
= 5 51
= 51 5
s 51
+ 154 1
= 155 17
imp 156 89
all 157
imp 158 89
= 155 5
imp 160 89
all 161
imp 162 89
= 51 1
imp 164 89
imp 163 165
spec 131 51 147
spec 166 5 167
imp 141 89
= 1 17
imp 169 170
imp 136 171
all 172
imp 173 89
imp 159 174
mp 159 147 147
intro 176
intro 177
mp 175 147 178
intro 179
dne 180
mp 159 168 181
refl 5
law 183
subst 170 5 51 147 184
mp 153 182 185
intro 186
= 70 17
imp 188 89
all 189
imp 190 89
spec 143 5 147
spec 92 5 147
mp 191 192 193
mp 151 194 147
mp 152 187 195
intro 196
* 102 1
= 198 5
imp 199 89
all 200
imp 201 89
subst 202 5 1 147 193
mp 151 197 203
intro 204
intro 205
mp 146 147 206
= 198 17
imp 208 89
all 209
imp 210 89
= 17 51
imp 212 89
mp 173 147 147
intro 214
intro 215
mp 175 147 216
intro 217
dne 218
spec 172 17 219
mp 211 220 147
= 51 17
= 155 102
imp 223 89
all 224
imp 225 89
spec 166 17 167
v n4
= 59 228
imp 229 89
all 230
imp 231 89
= 1 102
imp 169 233
imp 232 234
all 235
imp 236 89
imp 226 237
mp 226 147 147
intro 239
intro 240
mp 238 147 241
intro 242
dne 243
mp 226 227 244
refl 17
law 246
subst 233 17 51 147 247
mp 222 245 248
intro 249
mp 213 221 250
mp 37 147 251
intro 252
mp 236 147 147
intro 254
intro 255
mp 238 147 256
intro 257
dne 258
spec 235 1 259
mp 136 260 147
mp 169 261 147
subst 136 1 17 262 147
mp 211 253 263
intro 264
dne 265
intro 266
intro 267
gen 268
intro 269
mp 145 207 270
intro 271
intro 272
intro 273
gen 274
gen 275
intro 276
= 124 17
imp 278 89
all 279
imp 280 89
spec 121 5 147
= 8 17
imp 283 89
all 284
imp 285 89
s 102
+ 287 1
= 288 17
imp 289 89
all 290
imp 291 89
= 288 5
imp 293 89
all 294
imp 295 89
imp 98 296
imp 292 297
s 228
+ 299 1
= 300 17
imp 301 89
all 302
imp 303 89
= 300 5
imp 305 89
all 306
imp 307 89
imp 98 308
imp 304 309
all 310
spec 115 6 147
spec 311 1 312
spec 298 5 313
mp 128 314 147
= 1 5
spec 100 1 147
spec 99 5 317
subst 170 5 1 147 184
mp 316 318 319
mp 286 315 320
mp 281 282 321
intro 322
intro 323
gen 324
gen 325
mp 132 277 326
intro 327
s 1
= 329 0
nz 1
law 331
+ 5 329
+ 5 0
= 333 334
+ 1 6
+ 1 0
= 336 337
= 6 0
imp 338 339
+ 1 123
= 341 13
= 123 5
imp 342 343
all 344
spec 46 329 147
spec 345 0 346
spec 340 5 347
+ 17 6
= 349 1
+ 123 5
= 351 1
+ 17 0
= 1 353
add0 5
law 355
refl 334
law 357
subst 354 334 5 356 358
subst 352 5 334 359 147
+ 51 13
= 1 351
+ 51 5
+ 363 1
+ 51 17
+ 365 5
= 366 1
+ 51 8
+ 51 18
+ 51 1
= 369 370
= 25 42
spec 15 5 147
spec 372 1 373
refl 368
law 375
subst 371 8 13 374 376
+ 365 1
+ 51 25
= 378 379
= 364 368
all 381
spec 23 51 147
spec 382 5 383
spec 380 1 384
subst 367 368 361 377 385
= 351 13
= 123 1
+ 5 51
spec 372 51 373
+ 17 51
= 1 391
= 391 1
s 334
s 353
= 395 329
refl 394
law 397
subst 396 334 5 356 398
addS 5 0
law 400
subst 393 394 6 399 401
refl 389
law 403
subst 392 389 6 402 404
subst 388 389 363 390 405
refl 7
law 407
subst 387 6 363 406 408
subst 352 364 361 386 409
subst 362 7 361 410 408
+ 5 370
+ 17 363
= 413 1
+ 17 370
= 415 379
+ 102 8
+ 5 103
= 417 418
all 419
spec 34 5 147
spec 420 51 421
spec 416 1 422
subst 414 368 361 377 423
= 349 25
= 6 1
+ 1 51
spec 15 1 147
spec 14 51 428
= 1 389
= 389 1
s 337
= 394 329
add0 1
law 434
refl 432
law 436
subst 433 337 1 435 437
addS 1 0
law 439
subst 431 432 329 438 440
refl 427
law 442
subst 430 427 329 441 443
subst 426 427 370 429 444
refl 333
law 446
subst 425 329 370 445 447
subst 350 412 361 424 448
subst 350 361 7 411 449
subst 350 7 334 360 450
mp 335 348 451
mp 330 332 452
mp 89 147 453
intro 454
gen 455
mp 119 147 456
intro 457
dne 458
intro 459
gen 460
mp 122 328 461
intro 462
+ 228 1
= 464 17
imp 465 89
all 466
imp 467 89
v n5
+ 469 1
= 470 102
imp 471 89
all 472
imp 473 89
+ 228 8
= 475 17
spec 472 8 147
+ 469 18
= 478 1
+ 228 5
= 1 480
refl 103
law 482
subst 481 103 17 147 483
subst 233 17 103 484 247
= 478 13
= 1 228
+ 469 17
= 1 488
refl 480
law 490
subst 489 480 102 147 491
refl 102
law 493
subst 487 102 480 492 494
+ 5 228
+ 1 496
+ 480 1
+ 488 5
= 1 499
= 499 1
+ 496 1
+ 17 469
+ 503 5
= 504 1
+ 1 228
+ 5 506
spec 420 1 421
spec 32 228 508
+ 5 464
+ 469 5
+ 17 511
= 512 25
+ 1 469
= 470 514
spec 15 228 147
spec 515 1 516
refl 510
law 518
subst 513 464 506 517 519
+ 503 1
+ 17 470
= 521 522
+ 102 5
+ 524 1
= 525 417
all 526
spec 23 5 147
spec 527 228 528
spec 523 1 529
subst 505 510 507 520 530
subst 505 507 497 509 531
= 499 13
spec 515 5 516
refl 498
law 535
subst 533 480 496 534 536
subst 501 502 497 532 537
subst 500 498 497 538 536
+ 228 13
+ 5 17
+ 469 541
= 542 1
+ 1 480
+ 5 488
= 545 8
refl 544
law 547
subst 546 480 496 534 548
+ 469 8
+ 5 470
= 550 551
v n6
+ 553 8
+ 553 1
+ 5 555
= 554 556
all 557
spec 34 228 147
spec 558 1 559
spec 552 5 560
subst 543 544 497 549 561
= 478 470
refl 475
law 564
subst 563 8 13 374 565
subst 479 540 497 562 566
subst 479 497 498 539 567
subst 486 480 102 495 568
subst 479 103 17 485 569
mp 476 477 570
intro 571
mp 474 147 572
intro 573
gen 574
mp 106 147 575
intro 576
dne 577
mp 468 147 578
intro 579
gen 580
mp 106 147 581
intro 582
dne 583
intro 584
intro 585
gen 586
gen 587
gen 588
mp 116 463 589
intro 590
= 334 1
spec 96 0 147
= 353 1
subst 594 5 1 147 356
mp 592 593 595
intro 596
intro 597
gen 598
gen 599
mp 101 591 600
intro 601
spec 90 51 147
spec 53 1 147
mp 53 603 604
intro 605
gen 606
mp 93 602 607
intro 608
* 69 329
* 5 329
* 17 611
= 610 612
imp 84 613
all 614
* 59 0
* 1 0
* 5 617
= 616 618
ind 84
* 69 0
= 621 1
= 0 1
* 5 0
* 17 0
= 625 70
= 1 624
mul0 1
law 628
refl 617
law 630
subst 627 617 0 629 631
refl 624
law 633
subst 626 0 617 632 634
= 1 625
mul0 5
law 637
subst 636 624 0 638 634
subst 623 624 618 635 639
mul0 59
law 641
subst 622 0 618 640 642
mp 619 620 643
* 102 17
* 645 6
= 646 1
+ 82 69
* 645 5
+ 649 645
= 650 1
+ 83 69
* 102 69
+ 653 645
= 654 1
+ 59 5
* 17 656
+ 69 17
* 102 658
= 659 198
* 17 6
= 1 661
mulS 5 1
law 663
refl 611
law 665
subst 662 611 656 664 666
refl 657
law 668
subst 660 656 611 667 669
= 1 659
+ 69 1
* 102 672
+ 653 198
= 673 674
* 228 8
* 228 5
* 228 1
+ 677 678
= 676 679
all 680
spec 74 17 147
spec 681 59 682
spec 675 5 683
subst 671 657 652 684 669
subst 655 657 612 670 685
+ 1 645
= 650 687
refl 648
law 689
subst 688 82 83 147 690
subst 651 652 612 686 691
mulS 69 1
law 693
subst 647 648 612 692 694
intro 695
gen 696
mp 615 644 697
gen 698
gen 699
mp 87 609 700
intro 701
+ 102 17
* 703 5
= 704 1
* 1 18
* 5 703
= 707 1
* 1 17
+ 709 64
* 5 102
* 5 17
+ 711 712
= 713 1
+ 70 64
* 102 5
+ 716 712
+ 716 1
= 717 718
spec 66 1 147
spec 65 5 720
refl 715
law 722
subst 719 64 59 721 723
+ 1 712
= 713 725
spec 65 17 720
refl 710
law 728
subst 726 709 70 727 729
subst 714 715 77 724 730
* 5 103
+ 711 59
= 732 733
spec 74 1 147
spec 73 17 735
spec 734 5 736
subst 708 710 77 731 737
* 703 1
* 1 703
= 739 740
spec 66 18 147
spec 741 1 742
subst 705 706 77 738 743
gen 744
gen 745
gen 746
mp 81 702 747
intro 748
* 17 333
* 17 329
+ 69 751
= 750 752
imp 72 753
all 754
* 5 337
+ 59 624
= 756 757
ind 72
* 17 334
= 760 1
= 69 1
+ 59 0
+ 69 0
= 764 672
refl 763
law 766
subst 765 0 624 639 767
= 1 764
add0 59
law 770
subst 769 763 59 771 767
subst 762 763 757 768 772
= 760 70
refl 756
law 775
subst 774 337 1 435 776
subst 761 59 757 773 777
mp 758 759 778
* 102 349
= 780 1
* 17 9
s 18
* 102 783
= 784 1
+ 68 17
* 102 18
+ 787 102
= 788 1
+ 71 17
+ 645 716
+ 791 102
= 792 1
+ 70 17
+ 69 794
+ 716 102
+ 645 796
+ 645 1
= 797 798
* 102 6
= 1 800
mulS 17 1
law 802
refl 751
law 804
subst 801 751 794 803 805
refl 795
law 807
subst 799 794 751 806 808
+ 791 1
+ 645 718
= 810 811
* 228 102
+ 813 5
+ 814 1
+ 813 8
= 815 816
all 817
spec 23 69 147
spec 818 70 819
spec 812 17 820
subst 793 795 752 809 821
+ 1 102
= 788 823
refl 786
law 825
subst 824 68 71 147 826
subst 789 790 752 822 827
mulS 17 8
law 829
subst 785 786 752 828 830
= 780 198
addS 5 1
law 833
refl 750
law 835
subst 832 333 9 834 836
subst 781 782 752 831 837
intro 838
gen 839
mp 755 779 840
gen 841
gen 842
mp 75 749 843
intro 844
* 329 5
= 611 846
imp 65 847
all 848
= 617 48
ind 65
= 624 1
* 0 5
= 1 853
spec 49 1 147
refl 48
law 856
subst 854 48 0 855 857
subst 852 0 48 858 629
mp 850 851 859
= 661 1
= 658 1
+ 64 5
* 6 17
= 1 864
spec 62 1 147
spec 61 5 866
refl 846
law 868
subst 865 846 863 867 869
= 658 42
refl 656
law 872
subst 871 59 64 147 873
subst 862 863 846 870 874
subst 861 656 846 875 664
intro 876
gen 877
mp 849 860 878
gen 879
mp 67 845 880
intro 881
* 6 329
+ 611 329
= 883 884
imp 61 885
all 886
* 329 0
+ 617 0
= 888 889
ind 61
* 6 0
= 892 1
+ 624 0
= 1 894
add0 617
law 896
refl 889
law 898
subst 895 889 617 897 899
subst 623 617 889 900 632
mul0 329
law 902
subst 893 0 889 901 903
mp 890 891 904
* 123 6
= 906 1
+ 58 6
* 123 5
+ 909 123
= 910 1
+ 60 6
+ 69 5
+ 913 123
= 914 1
+ 60 5
s 916
+ 913 17
s 918
= 919 1
+ 656 1
s 921
+ 658 5
s 923
= 924 1
+ 656 329
+ 658 6
= 927 336
refl 926
law 929
subst 928 656 611 667 930
= 1 927
addS 656 1
law 933
subst 932 926 922 934 930
subst 925 926 884 931 935
= 919 329
+ 913 1
+ 672 5
= 938 939
+ 645 5
+ 941 1
+ 798 5
= 942 943
all 944
spec 29 59 147
spec 945 1 946
spec 940 5 947
refl 917
law 949
subst 937 916 921 948 950
subst 920 922 884 936 951
addS 60 5
law 953
subst 915 917 884 952 954
= 910 341
refl 908
law 957
subst 956 58 60 147 958
subst 911 912 884 955 959
mulS 6 1
law 961
subst 907 908 884 960 962
intro 963
gen 964
mp 887 905 965
gen 966
mp 63 882 967
intro 968
* 51 329
= 970 329
imp 56 971
all 972
* 51 0
= 974 0
ind 56
mul0 51
law 977
mp 975 976 978
* 51 6
= 980 1
+ 55 51
* 51 5
+ 983 51
= 984 1
+ 55 0
s 986
+ 983 0
s 988
= 989 1
s 55
s 983
= 992 329
refl 991
law 994
subst 993 55 1 147 995
= 989 329
add0 55
law 998
refl 987
law 1000
subst 997 986 55 999 1001
subst 990 991 329 996 1002
addS 55 0
law 1004
subst 985 987 329 1003 1005
mulS 51 1
law 1007
subst 981 982 329 1006 1008
intro 1009
gen 1010
mp 973 979 1011
mp 57 969 1012
intro 1013
* 5 51
= 1015 1
+ 617 1
+ 624 5
= 1018 1
spec 3 1 147
= 1018 13
refl 1017
law 1022
subst 1021 617 0 629 1023
subst 1019 2 1 1020 1024
mulS 1 0
law 1026
subst 1016 1017 1 1025 1027
gen 1028
mp 54 1014 1029
intro 1030
* 0 329
= 1032 0
imp 49 1033
all 1034
* 0 0
= 1036 0
ind 49
mul0 0
law 1039
mp 1037 1038 1040
* 0 6
= 1042 1
+ 48 0
+ 853 0
= 1045 1
add0 48
law 1047
subst 1046 48 0 147 1048
mulS 0 1
law 1050
subst 1043 1044 0 1049 1051
intro 1052
gen 1053
mp 1035 1041 1054
mp 50 1031 1055
intro 1056
= 103 25
= 102 17
imp 1058 1059
= 464 8
= 228 5
imp 1061 1062
all 1063
spec 40 17 147
spec 1064 5 1065
spec 1060 1 1066
= 524 1
+ 5 102
= 1069 1
spec 14 5 428
subst 1070 13 8 1071 147
= 103 823
spec 15 17 147
spec 1073 1 1074
subst 1068 42 8 1072 1075
mp 36 1067 1076
intro 1077
gen 1078
gen 1079
gen 1080
mp 47 1057 1081
intro 1082
+ 17 329
= 1084 333
imp 1085 37
imp 38 1086
all 1087
= 334 337
imp 1089 94
ind 38
= 17 1
subst 594 337 1 435 147
subst 1092 334 1 1093 359
intro 1094
mp 1090 1091 1095
s 25
= 1097 9
inj 25 8
law 1099
s 524
= 1101 1
+ 102 6
= 1103 1
subst 1104 333 9 834 147
= 1 1103
addS 17 1
law 1107
refl 1084
law 1109
subst 1106 1084 1097 1108 1110
subst 1102 1084 9 1105 1111
mp 1098 1100 1112
mp 36 147 1113
intro 1114
intro 1115
gen 1116
mp 1088 1096 1117
gen 1118
gen 1119
mp 41 1083 1120
intro 1121
+ 102 18
= 1123 1
+ 703 5
= 1125 1
+ 541 1
+ 17 102
+ 1128 1
+ 17 103
= 1129 1130
spec 527 17 528
spec 1131 1 1132
= 1125 13
spec 1073 5 1074
refl 19
law 1136
subst 1134 18 541 1135 1137
subst 1126 1127 31 1133 1138
= 1 1125
+ 703 1
+ 102 25
= 1141 1142
= 498 475
all 1144
spec 23 17 147
spec 1145 5 1146
spec 1143 1 1147
subst 1140 19 20 1148 1137
subst 1124 19 31 1139 1149
gen 1150
gen 1151
gen 1152
mp 35 1122 1153
intro 1154
+ 17 13
+ 524 17
= 1 1157
spec 1145 1 1146
spec 526 5 1159
refl 26
law 1161
subst 1158 26 1156 1160 1162
= 1123 103
refl 20
law 1165
subst 1164 8 13 374 1166
subst 1124 1156 26 1163 1167
subst 1126 20 26 1168 1148
gen 1169
gen 1170
gen 1171
mp 30 1155 1172
intro 1173
+ 18 329
+ 17 333
= 1175 1176
imp 21 1177
all 1178
+ 8 0
+ 5 337
= 1180 1181
ind 21
+ 18 0
= 1184 1
= 18 25
= 1 334
refl 337
law 1188
subst 1187 337 1 435 1189
refl 8
law 1191
subst 1186 1 337 1190 1192
add0 8
law 1194
subst 1185 8 1181 1193 1195
mp 1182 1183 1196
+ 703 6
= 1198 1
s 19
s 1125
= 1201 1
s 20
s 1123
= 1204 1
+ 17 9
+ 102 783
= 1207 103
= 1 349
subst 1209 333 9 834 447
refl 1206
law 1211
subst 1208 9 333 1210 1212
= 1 1207
addS 17 8
law 1215
subst 1214 1206 1203 1216 1212
subst 1205 1206 1176 1213 1217
= 1201 329
refl 1200
law 1220
subst 1219 19 20 147 1221
subst 1202 1203 1176 1218 1222
addS 18 1
law 1224
subst 1199 1200 1176 1223 1225
intro 1226
gen 1227
mp 1179 1197 1228
gen 1229
gen 1230
mp 24 1174 1231
intro 1232
+ 329 5
= 333 1234
imp 14 1235
all 1236
= 337 2
ind 14
+ 0 5
= 1 1240
refl 2
law 1242
subst 1241 2 1 1020 1243
subst 592 1 2 1244 435
mp 1238 1239 1245
= 783 1
s 13
+ 6 17
= 1 1249
spec 11 1 147
spec 10 5 1251
refl 1234
law 1253
subst 1250 1234 1248 1252 1254
= 783 329
refl 9
law 1257
subst 1256 8 13 147 1258
subst 1247 1248 1234 1255 1259
subst 350 9 1234 1260 834
intro 1261
gen 1262
mp 1237 1246 1263
gen 1264
mp 16 1233 1265
intro 1266
+ 6 329
s 333
= 1268 1269
imp 10 1270
all 1271
+ 329 0
= 1273 432
ind 10
+ 6 0
= 1276 1
= 6 329
refl 329
law 1279
subst 1278 1 337 1190 1280
add0 329
law 1282
subst 1277 329 432 1281 1283
mp 1274 1275 1284
+ 123 6
= 1286 1
s 7
s 351
= 1289 1
s 9
s 783
= 1292 329
refl 1291
law 1294
subst 1293 9 333 1210 1295
= 1289 329
refl 1288
law 1298
subst 1297 7 9 147 1299
subst 1290 1291 1269 1296 1300
addS 6 1
law 1302
subst 1287 1288 1269 1301 1303
intro 1304
gen 1305
mp 1272 1285 1306
gen 1307
mp 12 1267 1308
intro 1309
+ 0 329
= 1311 329
imp 3 1312
all 1313
+ 0 0
= 1315 0
ind 3
add0 0
law 1318
mp 1316 1317 1319
+ 0 6
= 1321 1
s 2
s 1240
= 1324 329
refl 1323
law 1326
subst 1325 2 1 147 1327
addS 0 1
law 1329
subst 1322 1323 329 1328 1330
intro 1331
gen 1332
mp 1314 1320 1333
mp 4 1310 1334"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((n0 = n1) → False)) → ((((n0 = n1) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → ((n0 = n1) → False)) ∧ (((n0 = n1) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))))))) :=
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
