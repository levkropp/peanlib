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
v n3
v n2
+ 3 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
= 2 3
imp 11 7
all 12
imp 13 7
z
s 15
= 1 16
imp 14 17
imp 10 18
all 19
= 2 4
imp 21 7
all 22
imp 23 7
imp 24 18
all 25
imp 20 26
imp 26 20
imp 28 7
imp 27 29
imp 30 7
all 31
all 32"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
* 124 17
+ 130 1
* 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 1 0
imp 168 86
s 1
= 5 170
imp 171 86
all 172
imp 173 86
imp 169 174
all 175
imp 105 86
= 8 17
imp 178 86
all 179
imp 180 86
imp 177 181
all 182
all 183
imp 101 86
= 154 5
imp 186 86
all 187
imp 188 86
imp 185 189
imp 105 190
all 191
all 192
imp 181 101
imp 105 194
all 195
all 196
= 8 0
imp 198 86
all 199
imp 200 86
imp 201 168
all 202
* 109 1
= 204 17
imp 205 86
all 206
imp 207 86
= 204 18
imp 209 86
all 210
imp 211 86
= 204 5
imp 213 86
all 214
imp 215 86
imp 212 216
imp 208 217
all 218
all 219
all 220
imp 212 208
imp 216 222
all 223
all 224
all 225
+ 17 132
+ 0 204
= 227 228
imp 229 86
all 230
imp 231 86
imp 232 86
all 233
imp 234 86
= 67 5
imp 236 86
all 237
imp 238 86
imp 235 239
all 240
all 241
v n5
* 243 5
+ 124 244
* 243 1
+ 109 246
= 245 247
imp 248 86
all 249
imp 250 86
imp 251 86
all 252
imp 253 86
+ 109 244
+ 17 246
= 255 256
imp 257 86
all 258
imp 259 86
imp 260 86
all 261
imp 262 86
= 245 256
imp 264 86
all 265
imp 266 86
imp 267 86
all 268
imp 269 86
imp 263 270
imp 254 271
all 272
all 273
all 274
all 275
* 124 5
+ 109 277
* 124 1
+ 17 279
= 278 280
imp 281 86
all 282
imp 283 86
imp 284 86
all 285
imp 286 86
+ 17 277
+ 109 279
= 288 289
imp 290 86
all 291
imp 292 86
imp 293 86
all 294
imp 295 86
imp 287 296
all 297
all 298
all 299
= 279 109
imp 301 86
all 302
imp 303 86
imp 287 263
imp 304 305
all 306
all 307
all 308
all 309
imp 239 235
all 311
all 312
= 56 109
imp 314 86
all 315
imp 316 86
= 56 124
imp 318 86
all 319
imp 320 86
= 1 51
imp 321 322
imp 317 323
all 324
= 56 17
imp 326 86
all 327
imp 328 86
imp 329 323
all 330
imp 325 331
imp 287 332
all 333
all 334
all 335
imp 331 325
imp 337 86
imp 332 338
imp 339 86
imp 287 340
all 341
all 342
all 343
+ 109 17
+ 345 132
+ 17 204
= 346 347
imp 348 86
all 349
imp 350 86
imp 351 86
all 352
imp 353 86
+ 124 109
+ 355 277
= 356 280
imp 357 86
all 358
imp 359 86
imp 360 86
all 361
imp 362 86
= 56 355
imp 364 86
all 365
imp 366 86
imp 367 323
all 368
imp 369 331
imp 331 369
imp 371 86
imp 370 372
imp 373 86
imp 363 374
= 56 243
imp 376 86
all 377
imp 378 86
imp 379 322
imp 317 380
all 381
imp 329 380
all 383
imp 382 384
imp 384 382
imp 386 86
imp 385 387
imp 388 86
imp 263 389
all 390
hyp
spec 343 5 392
spec 391 8 393
spec 375 1 394
* 17 0
+ 18 396
+ 5 67
= 397 398
imp 399 86
all 400
imp 401 86
spec 352 0 392
* 5 0
+ 8 404
* 5 51
+ 1 406
= 405 407
spec 400 51 392
= 397 1
* 17 51
+ 5 411
= 1 412
= 412 8
spec 53 5 392
refl 407
law 416
subst 414 406 5 415 417
subst 413 407 13 418 417
+ 13 0
add0 13
law 421
+ 13 404
+ 5 17
+ 424 396
+ 424 1
= 425 426
mul0 5
law 428
refl 423
law 430
subst 427 404 0 429 431
+ 1 396
= 397 433
= 25 42
spec 15 5 392
spec 435 1 436
refl 405
law 438
subst 434 8 13 437 439
subst 410 423 420 432 440
subst 410 420 13 422 441
subst 410 13 407 419 442
mp 408 409 443
intro 444
mp 402 403 445
intro 446
mp 354 395 447
gen 448
gen 449
intro 450
imp 321 380
all 452
imp 453 384
imp 270 454
v n6
* 456 5
+ 109 457
* 456 1
+ 17 459
= 458 460
imp 461 86
all 462
imp 463 86
imp 464 86
all 465
imp 466 86
= 56 456
imp 468 86
all 469
imp 470 86
imp 471 322
imp 317 472
all 473
imp 329 472
all 475
imp 474 476
imp 467 477
all 478
spec 335 17 392
spec 479 5 480
spec 455 1 481
mp 287 482 392
mp 325 483 392
intro 484
mp 332 392 485
imp 263 385
spec 479 1 480
spec 487 5 488
+ 17 244
+ 124 246
= 490 491
imp 492 86
all 493
imp 494 86
imp 495 86
all 496
imp 497 86
imp 270 498
+ 17 457
+ 109 459
= 500 501
imp 502 86
all 503
imp 504 86
imp 505 86
all 506
imp 507 86
imp 467 508
all 509
spec 299 17 392
spec 510 5 511
spec 499 1 512
mp 287 513 392
mp 296 489 514
mp 331 515 392
intro 516
mp 337 486 517
intro 518
intro 519
gen 520
gen 521
gen 522
mp 344 451 523
intro 524
spec 452 1 392
+ 124 66
+ 0 67
= 527 528
imp 529 86
all 530
imp 531 86
imp 532 86
all 533
imp 534 86
spec 241 1 392
spec 240 17 536
+ 109 66
= 538 528
imp 539 86
all 540
imp 541 86
imp 542 86
all 543
imp 544 86
+ 109 67
= 527 546
imp 547 86
all 548
imp 549 86
imp 550 86
all 551
imp 552 86
+ 243 132
+ 124 204
= 554 555
imp 556 86
all 557
imp 558 86
imp 559 86
all 560
imp 561 86
+ 124 132
= 563 347
imp 564 86
all 565
imp 566 86
imp 567 86
all 568
imp 569 86
= 554 347
imp 571 86
all 572
imp 573 86
imp 574 86
all 575
imp 576 86
imp 570 577
imp 562 578
+ 456 277
= 580 289
imp 581 86
all 582
imp 583 86
imp 584 86
all 585
imp 586 86
= 580 280
imp 588 86
all 589
imp 590 86
imp 591 86
all 592
imp 593 86
imp 287 594
imp 587 595
all 596
spec 275 1 392
spec 274 17 598
spec 597 5 599
spec 579 0 600
+ 124 67
= 538 602
imp 603 86
all 604
imp 605 86
imp 606 86
all 607
imp 608 86
= 227 555
imp 610 86
all 611
imp 612 86
imp 613 86
all 614
imp 615 86
imp 570 616
spec 299 1 392
spec 298 5 618
spec 617 17 619
= 255 491
imp 621 86
all 622
imp 623 86
imp 624 86
all 625
imp 626 86
= 67 243
imp 628 86
all 629
imp 630 86
+ 124 457
= 632 460
imp 633 86
all 634
imp 635 86
imp 636 86
all 637
imp 638 86
imp 639 570
imp 631 640
= 204 456
imp 642 86
all 643
imp 644 86
v n7
* 646 5
+ 109 647
* 646 1
+ 17 649
= 648 650
imp 651 86
all 652
imp 653 86
imp 654 86
all 655
imp 656 86
imp 657 287
imp 645 658
all 659
spec 309 1 392
spec 308 109 661
spec 660 5 662
spec 641 17 663
mp 321 664 392
+ 243 457
= 666 460
imp 667 86
all 668
imp 669 86
imp 670 86
all 671
imp 672 86
+ 243 459
= 500 674
imp 675 86
all 676
imp 677 86
imp 678 86
all 679
imp 680 86
imp 673 681
+ 17 647
+ 109 649
= 683 684
imp 685 86
all 686
imp 687 86
imp 688 86
all 689
imp 690 86
imp 657 691
all 692
spec 299 109 392
spec 693 17 694
spec 682 5 695
mp 254 696 392
mp 627 665 697
mp 609 620 698
mp 553 601 699
spec 312 1 392
spec 311 5 701
mp 329 702 392
mp 545 700 703
mp 535 537 704
mp 317 526 705
mp 321 706 392
intro 707
intro 708
gen 709
intro 710
intro 711
gen 712
gen 713
gen 714
mp 336 525 715
intro 716
+ 0 279
= 278 718
imp 719 86
all 720
imp 721 86
imp 722 86
all 723
imp 724 86
* 109 0
+ 17 726
= 727 228
imp 728 86
all 729
imp 730 86
spec 723 0 392
+ 5 396
= 733 528
spec 729 1 392
= 727 1
= 17 1
= 132 1
* 1 17
+ 0 132
= 1 740
= 740 1
+ 0 739
spec 3 739 392
= 740 2
* 1 109
= 204 746
spec 63 17 392
spec 747 1 748
refl 528
law 750
subst 745 67 739 749 751
subst 742 743 739 744 752
subst 741 528 739 753 751
subst 738 739 528 754 749
= 1 132
refl 67
law 757
subst 756 67 5 392 758
subst 737 67 528 755 759
+ 5 0
add0 5
law 762
= 727 25
mul0 17
law 765
refl 733
law 767
subst 764 396 0 766 768
subst 736 761 5 763 769
subst 736 5 528 760 770
mp 734 735 771
intro 772
mp 731 732 773
intro 774
mp 725 392 775
intro 776
gen 777
mp 238 392 778
intro 779
dne 780
intro 781
gen 782
gen 783
mp 313 717 784
intro 785
= 632 501
imp 787 86
all 788
imp 789 86
imp 790 86
all 791
imp 792 86
+ 243 647
+ 124 649
= 794 795
imp 796 86
all 797
imp 798 86
imp 799 86
all 800
imp 801 86
v n8
* 803 5
+ 456 804
* 803 1
+ 243 806
= 805 807
imp 808 86
all 809
imp 810 86
imp 811 86
all 812
imp 813 86
* 109 17
* 646 815
+ 243 816
= 817 795
imp 818 86
all 819
imp 820 86
spec 812 66 392
* 456 66
+ 124 823
* 456 67
+ 109 825
= 824 826
spec 819 67 392
= 817 1
* 456 17
* 830 5
+ 124 831
* 646 109
* 833 17
+ 243 834
= 835 1
+ 243 830
= 837 1
= 632 1
* 830 1
+ 109 840
* 833 5
+ 124 842
= 843 1
* 17 456
* 1 845
+ 846 109
* 646 132
+ 124 848
= 1 849
= 849 1
+ 109 846
+ 1 124
= 125 853
spec 15 109 392
spec 854 846 855
= 849 125
= 848 1
* 456 739
* 5 109
* 646 860
= 861 1
* 1 830
* 5 833
= 864 56
* 1 646
= 649 866
spec 63 456 392
spec 867 17 868
refl 863
law 870
subst 865 830 845 869 871
* 1 456
* 873 17
* 5 646
* 875 1
* 5 649
= 876 877
spec 83 1 392
spec 82 456 879
spec 878 17 880
* 459 17
* 647 109
= 883 746
spec 867 1 868
refl 882
law 886
subst 884 459 873 885 887
= 1 883
* 647 1
* 646 56
= 890 891
* 804 1
* 803 56
= 893 894
all 895
spec 83 456 392
spec 896 1 897
spec 892 17 898
subst 889 882 859 899 887
subst 862 882 874 888 900
subst 862 874 863 881 901
subst 862 863 846 872 902
= 848 649
refl 825
law 905
subst 904 67 739 749 906
subst 858 859 846 903 907
refl 826
law 909
subst 857 825 846 908 910
subst 851 852 847 856 911
subst 850 826 847 912 910
= 843 125
= 842 1
* 845 1
* 109 646
* 917 5
= 918 1
* 17 873
* 109 875
= 921 1
* 739 456
* 860 1
* 5 204
= 924 925
spec 82 17 879
spec 926 456 927
* 67 456
* 132 646
= 930 866
refl 929
law 932
subst 931 67 739 749 933
= 1 930
* 132 1
* 109 56
= 936 937
* 277 1
* 124 56
= 939 940
all 941
spec 83 17 392
spec 942 1 943
spec 938 456 944
subst 935 929 920 945 933
subst 922 929 923 934 946
subst 922 923 846 928 947
* 17 459
* 109 647
= 950 204
refl 949
law 952
subst 951 459 873 885 953
* 917 1
* 109 649
= 955 956
spec 942 456 943
spec 957 1 958
subst 919 949 920 954 959
subst 919 920 846 948 960
= 842 61
refl 840
law 963
subst 962 830 845 869 964
subst 915 916 846 961 965
refl 841
law 967
subst 914 840 846 966 968
subst 844 852 847 856 969
subst 844 847 826 913 970
+ 124 61
= 632 972
= 1 833
refl 830
law 975
subst 974 830 243 392 976
refl 247
law 978
subst 973 243 830 977 979
subst 839 841 826 971 980
subst 838 247 826 981 392
+ 243 739
= 835 983
refl 832
law 985
subst 984 830 243 392 986
subst 836 245 826 982 987
* 5 845
+ 989 124
= 1 835
+ 124 989
+ 243 1
+ 1 243
= 993 994
spec 15 124 392
spec 995 989 996
= 835 993
= 834 1
* 845 5
* 917 17
= 1001 1
* 5 456
* 17 1003
* 17 646
* 109 1005
= 1006 1
* 5 17
* 1008 456
* 17 109
* 1010 1
* 17 204
= 1011 1012
all 938
spec 83 5 392
spec 1014 17 1015
spec 1013 456 1016
* 66 456
* 815 646
= 1019 866
spec 747 5 748
refl 1018
law 1022
subst 1020 66 1008 1021 1023
= 1 1019
* 815 1
* 109 67
= 1026 1027
spec 942 5 943
spec 1028 456 1029
subst 1025 1018 1004 1030 1023
subst 1007 1018 1009 1024 1031
subst 1007 1009 989 1017 1032
* 17 457
* 646 17
* 109 1035
= 1036 204
spec 867 5 868
refl 1034
law 1039
subst 1037 457 1003 1038 1040
spec 957 5 958
subst 1002 1034 1004 1041 1042
subst 1002 1004 989 1033 1043
= 834 739
refl 831
law 1046
subst 1045 830 845 869 1047
subst 999 1000 989 1044 1048
subst 998 831 989 1049 986
subst 836 992 990 997 1050
subst 991 832 990 1051 986
= 817 993
= 816 1
* 456 1008
* 646 1010
= 1056 1
* 5 830
* 17 833
= 1059 67
refl 1058
law 1061
subst 1060 830 845 869 1062
* 1003 17
* 1005 1
* 17 649
= 1065 1066
spec 1014 456 1015
spec 1067 17 1068
* 457 17
* 1035 109
= 1071 746
refl 1070
law 1073
subst 1072 457 1003 1038 1074
= 1 1071
* 1035 1
* 646 67
= 1077 1078
spec 896 5 897
spec 1079 17 1080
subst 1076 1070 1055 1081 1074
subst 1057 1070 1064 1075 1082
subst 1057 1064 1058 1069 1083
subst 1057 1058 989 1063 1084
= 816 649
refl 823
law 1087
subst 1086 66 1008 1021 1088
subst 1054 1055 989 1085 1089
refl 824
law 1091
subst 1053 823 989 1090 1092
subst 829 992 990 997 1093
subst 829 990 832 1052 1094
subst 829 832 826 988 1095
mp 827 828 1096
intro 1097
mp 821 822 1098
intro 1099
mp 814 392 1100
intro 1101
gen 1102
mp 250 392 1103
intro 1104
dne 1105
mp 802 392 1106
intro 1107
gen 1108
mp 253 392 1109
intro 1110
dne 1111
mp 793 392 1112
intro 1113
gen 1114
mp 303 392 1115
intro 1116
dne 1117
intro 1118
intro 1119
gen 1120
gen 1121
gen 1122
gen 1123
mp 310 786 1124
intro 1125
= 632 674
imp 1127 86
all 1128
imp 1129 86
imp 1130 86
all 1131
imp 1132 86
spec 1131 1 392
= 280 278
spec 622 5 392
* 243 17
+ 124 1137
= 1 1138
refl 278
law 1140
subst 1139 278 280 392 1141
mp 1135 1136 1142
intro 1143
mp 624 1134 1144
intro 1145
mp 1133 392 1146
intro 1147
gen 1148
mp 283 392 1149
intro 1150
dne 1151
mp 627 392 1152
intro 1153
gen 1154
mp 286 392 1155
intro 1156
dne 1157
intro 1158
gen 1159
gen 1160
gen 1161
mp 300 1126 1162
intro 1163
= 666 501
imp 1165 86
all 1166
imp 1167 86
imp 1168 86
all 1169
imp 1170 86
+ 456 647
= 1172 795
imp 1173 86
all 1174
imp 1175 86
imp 1176 86
all 1177
imp 1178 86
+ 646 804
= 1180 807
imp 1181 86
all 1182
imp 1183 86
imp 1184 86
all 1185
imp 1186 86
v n9
* 1188 5
+ 803 1189
* 1188 1
+ 456 1191
= 1190 1192
imp 1193 86
all 1194
imp 1195 86
imp 1196 86
all 1197
imp 1198 86
+ 124 17
* 803 1200
+ 646 1201
= 1202 807
imp 1203 86
all 1204
imp 1205 86
spec 1197 143 392
* 646 143
+ 456 1208
* 646 25
+ 124 1210
= 1209 1211
spec 1204 25 392
= 1202 1
+ 456 833
+ 1215 647
* 803 124
+ 646 1217
* 803 17
+ 1218 1219
= 1220 1
+ 243 1035
+ 1222 647
* 803 109
+ 456 1224
+ 1225 1219
= 1226 1
+ 794 1035
+ 456 1219
+ 1229 1224
= 1230 1
+ 795 1035
+ 243 804
+ 1233 1224
= 1234 1
+ 1005 124
+ 866 1236
* 803 143
+ 243 1238
= 1 1239
= 1239 1
+ 866 1005
+ 124 1242
* 5 803
* 109 803
+ 1244 1245
+ 243 1246
= 1247 1
+ 124 1005
+ 866 1249
+ 243 1245
+ 1244 1251
+ 1244 1
= 1252 1253
spec 995 1005 996
refl 1250
law 1256
subst 1254 1249 1236 1255 1257
+ 243 1253
+ 1244 993
= 1259 1260
+ 456 8
+ 456 1
+ 5 1263
= 1262 1264
all 1265
spec 34 124 392
spec 1266 866 1267
spec 1261 1005 1268
subst 1248 1250 1237 1258 1269
= 1239 993
= 1238 1
* 646 42
+ 5 109
* 803 1274
= 1275 1
+ 649 1035
+ 804 1224
= 1278 1
+ 866 1035
+ 1244 1224
= 1281 1253
* 1 803
= 806 1283
spec 63 646 392
spec 1284 17 1285
refl 1280
law 1287
subst 1282 1035 1005 1286 1288
+ 1 1224
= 1278 1290
spec 1284 1 1285
refl 1277
law 1293
subst 1291 649 866 1292 1294
subst 1279 1280 1242 1289 1295
* 803 8
+ 804 806
= 1297 1298
* 1188 8
+ 1189 1191
= 1300 1301
all 1302
spec 71 646 392
spec 1303 1 1304
spec 1299 17 1305
subst 1276 1277 1242 1296 1306
= 1238 806
+ 1 109
= 110 1309
spec 15 17 392
spec 1310 1 1311
refl 1210
law 1313
subst 1308 25 42 1312 1314
subst 1272 1273 1242 1307 1315
refl 1211
law 1317
subst 1271 1210 1242 1316 1318
subst 1241 1243 1237 1270 1319
subst 1240 1211 1237 1320 1318
+ 866 124
+ 1322 1005
+ 1244 243
+ 1324 1245
= 1325 1
+ 1324 1
= 1327 1260
* 17 1188
+ 1329 5
+ 1330 1
+ 1329 8
= 1331 1332
all 1333
spec 23 866 392
spec 1334 124 1335
spec 1328 1005 1336
subst 1326 1250 1237 1258 1337
+ 1322 1035
+ 1324 1224
= 1340 1327
refl 1339
law 1342
subst 1341 1035 1005 1286 1343
= 1234 1290
= 1233 1
+ 124 866
spec 995 866 996
= 1233 993
refl 795
law 1350
subst 1349 649 866 1292 1351
subst 1346 1347 1322 1348 1352
refl 1232
law 1354
subst 1345 795 1322 1353 1355
subst 1235 1339 1323 1344 1356
subst 1235 1323 1237 1338 1357
subst 1235 1237 1211 1321 1358
= 1230 1290
refl 1228
law 1361
subst 1360 794 795 392 1362
subst 1231 1232 1211 1359 1363
+ 1005 243
+ 875 1365
= 1 1230
+ 875 243
+ 1368 1005
* 17 803
+ 1370 456
+ 1371 1245
= 1372 1
+ 243 1005
+ 875 1374
+ 456 1245
+ 1370 1376
+ 1370 1
= 1377 1378
+ 1 456
= 1263 1380
spec 15 243 392
spec 1381 1005 1382
refl 1375
law 1384
subst 1379 1374 1365 1383 1385
+ 1371 1
+ 1370 1263
= 1387 1388
* 109 1188
+ 1390 5
+ 1391 1
+ 1390 8
= 1392 1393
all 1394
spec 23 875 392
spec 1395 243 1396
spec 1389 1005 1397
subst 1373 1375 1366 1386 1398
+ 1368 1035
+ 1371 1224
= 1401 1387
refl 1400
law 1403
subst 1402 1035 1005 1286 1404
= 1229 1
+ 243 875
spec 1381 875 1382
= 1229 1263
spec 1284 5 1285
refl 794
law 1411
subst 1409 647 875 1410 1412
subst 1406 1407 1368 1408 1413
subst 1360 794 1368 1414 1362
subst 1231 1400 1369 1405 1415
subst 1231 1369 1366 1399 1416
subst 1367 1228 1366 1417 1362
+ 1365 875
+ 1245 456
+ 1420 1370
= 1421 1
+ 1005 1368
+ 1245 1378
+ 1245 1
+ 1370 1425
= 1424 1426
* 124 1188
+ 1428 8
+ 1428 1
+ 5 1430
= 1429 1431
all 1432
spec 34 1005 392
spec 1433 875 1434
spec 1427 243 1435
+ 1005 1407
+ 456 1370
+ 1245 1438
= 1439 1425
refl 1437
law 1441
subst 1440 1407 1368 1408 1442
+ 1420 1
+ 1245 1263
= 1444 1445
+ 1428 5
+ 1447 1
= 1448 1429
all 1449
spec 23 1005 392
spec 1450 243 1451
spec 1446 875 1452
subst 1422 1437 1423 1443 1453
subst 1422 1423 1366 1436 1454
+ 1365 647
+ 1420 1219
= 1457 1444
refl 1456
law 1459
subst 1458 647 875 1410 1460
+ 1 1219
= 1226 1462
= 1225 1
= 1225 1263
refl 1222
law 1466
subst 1465 1035 1005 1286 1467
subst 1464 1374 1365 1383 1468
refl 1223
law 1470
subst 1463 1222 1365 1469 1471
subst 1227 1456 1419 1461 1472
subst 1227 1419 1366 1455 1473
subst 1227 1366 1228 1418 1474
subst 1227 1228 1211 1364 1475
= 1220 1462
refl 1216
law 1478
subst 1477 1215 1222 392 1479
subst 1221 1223 1211 1476 1480
+ 917 456
+ 875 1482
= 1 1220
+ 1482 875
* 124 803
+ 1486 646
+ 1487 1370
= 1488 1
+ 875 456
+ 917 1490
+ 1486 1378
+ 1486 1
+ 1370 1493
= 1492 1494
* 243 1188
+ 1496 8
+ 1496 1
+ 5 1498
= 1497 1499
all 1500
spec 34 917 392
spec 1501 875 1502
spec 1495 456 1503
+ 456 875
+ 917 1505
+ 646 1370
+ 1486 1507
= 1508 1493
+ 646 1
+ 1 646
= 1510 1511
spec 15 456 392
spec 1512 875 1513
refl 1506
law 1515
subst 1509 1505 1490 1514 1516
+ 1487 1
+ 1486 1510
= 1518 1519
+ 1496 5
+ 1521 1
= 1522 1497
all 1523
spec 23 917 392
spec 1524 456 1525
spec 1520 875 1526
subst 1489 1506 1491 1517 1527
subst 1489 1491 1483 1504 1528
+ 1482 647
+ 1487 1219
= 1531 1518
refl 1530
law 1533
subst 1532 647 875 1410 1534
= 1218 1
+ 456 917
spec 1512 917 1513
= 1218 1510
spec 1284 109 1285
refl 1215
law 1541
subst 1539 833 917 1540 1542
subst 1536 1537 1482 1538 1543
subst 1477 1215 1482 1544 1479
subst 1221 1530 1485 1535 1545
subst 1221 1485 1483 1529 1546
subst 1484 1216 1483 1547 1479
+ 875 917
+ 456 1549
+ 1370 1486
+ 646 1551
= 1552 1
+ 875 1537
+ 646 1486
+ 1370 1555
= 1556 1378
refl 1554
law 1558
subst 1557 1537 1482 1538 1559
+ 646 1378
+ 1370 1510
= 1561 1562
+ 803 8
+ 803 1
+ 5 1565
= 1564 1566
all 1567
spec 34 456 392
spec 1568 875 1569
spec 1563 917 1570
subst 1553 1554 1483 1560 1571
= 1202 1510
= 1201 1
* 646 1274
+ 17 124
* 803 1576
= 1577 1
+ 647 833
+ 1219 1217
= 1580 1
+ 875 833
+ 1370 1217
= 1583 1378
refl 1582
law 1585
subst 1584 833 917 1540 1586
+ 1 1217
= 1580 1588
refl 1579
law 1590
subst 1589 647 875 1410 1591
subst 1581 1582 1549 1587 1592
* 803 25
+ 1219 806
= 1594 1595
spec 1303 5 1304
spec 1596 109 1597
subst 1578 1579 1549 1593 1598
= 1201 806
spec 854 5 855
refl 1208
law 1602
subst 1600 143 1274 1601 1603
subst 1574 1575 1549 1599 1604
refl 1209
law 1606
subst 1573 1208 1549 1605 1607
subst 1214 1550 1483 1572 1608
subst 1214 1483 1216 1548 1609
subst 1214 1216 1211 1481 1610
mp 1212 1213 1611
intro 1612
mp 1206 1207 1613
intro 1614
mp 1199 392 1615
intro 1616
gen 1617
mp 798 392 1618
intro 1619
dne 1620
mp 1187 392 1621
intro 1622
gen 1623
mp 801 392 1624
intro 1625
dne 1626
mp 1179 392 1627
intro 1628
gen 1629
mp 250 392 1630
intro 1631
dne 1632
mp 1171 392 1633
intro 1634
gen 1635
mp 253 392 1636
intro 1637
dne 1638
intro 1639
intro 1640
gen 1641
gen 1642
gen 1643
gen 1644
mp 276 1164 1645
intro 1646
+ 109 130
= 279 1648
imp 1649 86
all 1650
imp 1651 86
= 279 130
imp 1653 86
all 1654
imp 1655 86
= 246 5
imp 1657 86
all 1658
imp 1659 86
+ 124 5
= 246 1661
imp 1662 86
all 1663
imp 1664 86
= 246 124
imp 1666 86
all 1667
imp 1668 86
imp 1665 1669
imp 1660 1670
= 459 5
imp 1672 86
all 1673
imp 1674 86
= 459 18
imp 1676 86
all 1677
imp 1678 86
= 459 17
imp 1680 86
all 1681
imp 1682 86
imp 1679 1683
imp 1675 1684
all 1685
spec 225 109 392
spec 1686 17 1687
spec 1671 132 1688
= 132 132
spec 1654 5 392
refl 132
law 1692
mp 1690 1691 1693
intro 1694
mp 1656 1689 1695
= 204 227
spec 1650 1 392
= 277 1
= 1 1648
refl 227
law 1701
subst 1700 227 228 392 1702
+ 0 277
= 1 1704
= 1704 1
+ 0 746
spec 3 746 392
= 1704 2
* 1 124
= 279 1710
spec 63 109 392
spec 1711 1 1712
refl 228
law 1714
subst 1709 204 746 1713 1715
subst 1706 1707 746 1708 1716
subst 1705 228 746 1717 1715
subst 1699 746 228 1718 1713
subst 1699 228 227 1703 1719
mp 1697 1698 1720
intro 1721
mp 1652 1696 1722
mp 304 392 1723
intro 1724
gen 1725
mp 231 392 1726
intro 1727
dne 1728
mp 208 392 1729
intro 1730
gen 1731
mp 234 392 1732
intro 1733
dne 1734
intro 1735
gen 1736
gen 1737
mp 242 1647 1738
intro 1739
= 204 424
imp 1741 86
all 1742
imp 1743 86
= 279 17
imp 1745 86
all 1746
imp 1747 86
= 279 18
imp 1749 86
all 1750
imp 1751 86
= 279 5
imp 1753 86
all 1754
imp 1755 86
imp 1752 1756
imp 1748 1757
= 246 17
imp 1759 86
all 1760
imp 1761 86
= 246 18
imp 1763 86
all 1764
imp 1765 86
imp 1766 1660
imp 1762 1767
all 1768
spec 220 17 392
spec 1769 1 1770
spec 1758 5 1771
mp 216 1772 392
subst 1756 8 13 437 392
mp 1744 1773 1774
intro 1775
intro 1776
gen 1777
gen 1778
gen 1779
mp 226 1740 1780
intro 1781
= 279 345
imp 1783 86
all 1784
= 246 109
imp 1786 86
all 1787
imp 1788 86
+ 355 1
= 1790 124
imp 1791 86
all 1792
imp 1793 86
= 17 0
= 1 109
refl 17
law 1797
subst 1796 17 0 392 1798
spec 89 124 392
subst 1675 0 17 1799 1800
intro 1801
= 110 0
imp 1803 86
all 1804
imp 1805 86
spec 202 17 392
+ 109 124
+ 1808 1
+ 0 124
= 1809 1810
imp 1811 86
all 1812
imp 1813 86
+ 1661 1
+ 0 5
= 1815 1816
imp 1817 86
all 1818
imp 1819 86
= 125 0
imp 1821 86
all 1822
imp 1823 86
imp 1820 1824
+ 243 5
+ 1826 1
= 1827 18
imp 1828 86
all 1829
imp 1830 86
= 993 17
imp 1832 86
all 1833
imp 1834 86
imp 1831 1835
all 1836
spec 151 17 392
spec 1837 0 1838
spec 1825 109 1839
= 1790 1810
imp 1841 86
all 1842
imp 1843 86
= 1809 355
imp 1845 86
all 1846
imp 1847 86
+ 124 243
+ 1849 1
+ 243 124
= 1850 1851
imp 1852 86
all 1853
imp 1854 86
+ 1851 1
= 1856 5
imp 1857 86
all 1858
imp 1859 86
= 1850 5
imp 1861 86
all 1862
imp 1863 86
imp 1860 1864
imp 1855 1865
+ 0 109
+ 243 456
+ 1868 1
= 1869 17
imp 1870 86
all 1871
imp 1872 86
= 1869 5
imp 1874 86
all 1875
imp 1876 86
imp 105 1877
imp 1873 1878
all 1879
+ 17 109
spec 122 1881 392
spec 1880 345 1882
spec 1866 1867 1883
= 1881 345
= 1808 1
imp 1886 1864
spec 107 1881 392
spec 1887 345 1888
= 1 355
spec 854 17 855
refl 345
law 1892
subst 1890 345 1881 1891 1893
mp 1885 1889 1894
mp 1848 1884 1895
= 125 1810
imp 1897 86
all 1898
imp 1899 86
= 1856 243
imp 1901 86
all 1902
imp 1903 86
= 993 5
imp 1905 86
all 1906
imp 1907 86
imp 1908 1860
imp 1904 1909
+ 456 243
+ 1911 1
= 1912 17
imp 1913 86
all 1914
imp 1915 86
= 1912 5
imp 1917 86
all 1918
imp 1919 86
imp 105 1920
imp 1916 1921
all 1922
spec 122 345 392
spec 1923 109 1924
spec 1910 1867 1925
mp 1794 1926 392
= 109 1867
= 124 1
imp 1929 1908
spec 107 109 392
spec 1930 1867 1931
= 1 1810
spec 3 109 392
refl 1867
law 1935
subst 1933 1867 109 1934 1936
mp 1928 1932 1937
mp 1900 1927 1938
mp 1844 1896 1939
mp 1814 1840 1940
mp 1806 1807 1941
mp 1795 1802 1942
intro 1943
+ 244 1
= 1945 124
imp 1946 86
all 1947
imp 1948 86
= 1790 244
imp 1950 86
all 1951
imp 1952 86
= 1856 830
imp 1954 86
all 1955
imp 1956 86
+ 830 1
= 1958 5
imp 1959 86
all 1960
imp 1961 86
imp 1962 1860
imp 1957 1963
spec 1923 279 1924
spec 1964 109 1965
= 345 279
= 355 1
imp 1968 1860
spec 107 345 392
spec 1969 279 1970
= 1 244
refl 279
law 1973
subst 1972 279 345 392 1974
mp 1967 1971 1975
mp 1953 1966 1976
+ 1137 1
= 1978 124
imp 1979 86
all 1980
imp 1981 86
= 1945 1137
imp 1983 86
all 1984
imp 1985 86
* 456 109
= 1958 1987
imp 1988 86
all 1989
imp 1990 86
+ 1987 1
= 1992 5
imp 1993 86
all 1994
imp 1995 86
imp 1996 1962
imp 1991 1997
+ 833 1
= 1999 17
imp 2000 86
all 2001
imp 2002 86
= 1999 5
imp 2004 86
all 2005
imp 2006 86
imp 105 2007
imp 2003 2008
all 2009
spec 122 279 392
spec 2010 277 2011
spec 1998 109 2012
= 993 243
imp 2014 86
all 2015
imp 2016 86
= 1263 456
imp 2018 86
all 2019
imp 2020 86
= 1958 457
imp 2022 86
all 2023
imp 2024 86
imp 105 2025
imp 2021 2026
= 1510 646
imp 2028 86
all 2029
imp 2030 86
+ 1035 1
= 2032 647
imp 2033 86
all 2034
imp 2035 86
imp 105 2036
imp 2031 2037
all 2038
= 1565 109
imp 2040 86
all 2041
imp 2042 86
+ 1219 1
= 2044 132
imp 2045 86
all 2046
imp 2047 86
imp 105 2048
imp 2043 2049
all 2050
all 2051
spec 141 124 392
spec 2052 124 2053
spec 2039 1 2054
spec 2027 5 2055
spec 94 124 392
mp 2017 2056 2057
imp 118 86
= 8 109
imp 2060 86
all 2061
imp 2062 86
imp 2059 2063
spec 183 5 392
spec 2064 1 2065
mp 177 2066 392
mp 181 2058 2067
mp 1986 2013 2068
= 277 109
= 1137 1
imp 2071 1996
spec 107 277 392
spec 2072 109 2073
mp 2070 2074 392
mp 1982 2069 2075
mp 1949 1977 2076
mp 1794 1944 2077
mp 1789 392 2078
intro 2079
= 459 124
imp 2081 86
all 2082
imp 2083 86
spec 2082 1 392
= 491 355
+ 1 457
= 2087 853
= 457 124
imp 2088 2089
+ 1 1035
= 2091 13
= 1035 5
imp 2092 2093
all 2094
spec 46 246 392
spec 2095 109 2096
spec 2090 124 2097
= 666 1
+ 1137 246
+ 1987 457
= 2101 1
* 243 25
* 456 143
= 2104 1
= 2104 459
refl 2103
law 2107
subst 2106 25 5 392 2108
subst 2105 244 355 392 2109
= 1 2104
* 456 110
+ 1987 459
= 2112 2113
* 646 8
+ 647 649
= 2115 2116
all 2117
spec 71 243 392
spec 2118 17 2119
spec 2114 1 2120
subst 2111 2103 2100 2121 2108
subst 2102 2103 355 2110 2122
= 666 2087
= 1 1987
refl 1137
law 2126
subst 2125 1137 124 392 2127
refl 491
law 2129
subst 2124 124 1137 2128 2130
subst 2099 2100 355 2123 2131
mp 2086 2098 2132
mp 1786 2085 2133
intro 2134
mp 2084 392 2135
intro 2136
gen 2137
mp 104 392 2138
intro 2139
dne 2140
mp 1789 392 2141
intro 2142
mp 177 2080 2143
intro 2144
dne 2145
mp 1789 392 2146
intro 2147
gen 2148
mp 1785 392 2149
intro 2150
dne 2151
mp 1748 392 2152
intro 2153
gen 2154
mp 207 392 2155
intro 2156
dne 2157
intro 2158
intro 2159
gen 2160
gen 2161
gen 2162
mp 221 1782 2163
intro 2164
spec 196 1 392
spec 195 0 2166
mp 201 2167 392
spec 99 1 392
mp 99 2168 2169
intro 2170
gen 2171
mp 203 2165 2172
intro 2173
= 154 17
imp 2175 86
all 2176
imp 2177 86
spec 166 5 392
s 109
+ 2180 1
= 2181 17
imp 2182 86
all 2183
imp 2184 86
= 2181 5
imp 2186 86
all 2187
imp 2188 86
imp 105 2189
imp 2185 2190
s 124
+ 2192 1
= 2193 17
imp 2194 86
all 2195
imp 2196 86
= 2193 5
imp 2198 86
all 2199
imp 2200 86
imp 105 2201
imp 2197 2202
all 2203
spec 122 6 392
spec 2204 1 2205
spec 2191 5 2206
imp 737 86
imp 2208 2189
imp 118 2209
spec 192 5 392
spec 2210 1 2211
mp 105 2212 392
mp 185 2213 392
mp 189 2207 2214
mp 181 2215 392
mp 2178 2179 2216
intro 2217
dne 2218
intro 2219
intro 2220
gen 2221
gen 2222
mp 197 2174 2223
intro 2224
spec 175 1 392
mp 169 2226 392
= 2193 109
imp 2228 86
all 2229
imp 2230 86
spec 2229 1 392
+ 2192 5
= 2233 1
= 1 1200
refl 143
law 2236
subst 2235 143 17 392 2237
subst 1796 17 143 2238 1798
= 2233 125
= 1 17
refl 5
law 2242
subst 2241 5 170 392 2243
+ 51 1309
+ 109 170
+ 124 6
= 1 2247
= 2247 1
+ 51 1
+ 109 2250
+ 51 5
+ 124 2252
= 2253 1
+ 51 110
+ 51 1661
= 2256 2250
spec 854 1 855
refl 2255
law 2259
subst 2257 110 1309 2258 2260
+ 124 2250
+ 51 125
= 2262 2263
+ 243 8
+ 5 993
= 2265 2266
all 2267
spec 34 109 392
spec 2268 51 2269
spec 2264 1 2270
subst 2254 2255 2245 2261 2271
= 2247 125
= 6 1
+ 1 51
spec 15 1 392
spec 14 51 2276
+ 5 51
= 1 2278
= 2278 1
+ 1 0
s 2281
s 761
= 2283 170
add0 1
law 2285
refl 2282
law 2287
subst 2284 2281 1 2286 2288
addS 1 0
law 2290
subst 2280 2282 170 2289 2291
refl 2275
law 2293
subst 2279 2275 170 2292 2294
subst 2274 2275 2250 2277 2295
refl 2246
law 2297
subst 2273 170 2250 2296 2298
subst 2249 2251 2245 2272 2299
subst 2248 2246 2245 2300 2298
+ 51 109
+ 2302 1
+ 51 124
+ 2304 5
= 2305 1
+ 2304 1
= 2307 2263
+ 2252 1
+ 51 8
= 2309 2310
all 2311
spec 23 51 392
spec 2312 109 2313
spec 2308 1 2314
subst 2306 2255 2245 2261 2315
= 2233 13
= 2192 1
+ 109 51
spec 854 51 855
+ 124 51
= 1 2321
= 2321 1
+ 109 0
s 2324
+ 124 0
s 2326
= 2327 170
add0 109
law 2329
refl 2325
law 2331
subst 2328 2324 109 2330 2332
addS 109 0
law 2334
subst 2323 2325 2180 2333 2335
refl 2319
law 2337
subst 2322 2319 2180 2336 2338
subst 2318 2319 2302 2320 2339
refl 2181
law 2341
subst 2317 2180 2302 2340 2342
subst 2234 2303 2245 2316 2343
subst 2234 2245 2246 2301 2344
subst 2240 170 5 2244 2345
subst 2234 143 17 2239 2346
mp 2182 2232 2347
intro 2348
mp 2231 392 2349
intro 2350
gen 2351
mp 173 2227 2352
intro 2353
dne 2354
mp 2185 392 2355
intro 2356
= 109 1
= 109 110
= 1 5
refl 1
law 2361
subst 2360 1 0 392 2362
= 1 2324
+ 17 0
add0 17
law 2366
refl 2365
law 2368
subst 2364 2365 17 2367 2369
subst 2359 0 1 2363 2370
subst 2358 25 5 392 2371
mp 37 392 2372
intro 2373
dne 2374
mp 2185 392 2375
intro 2376
mp 169 2357 2377
intro 2378
dne 2379
mp 2185 392 2380
intro 2381
gen 2382
mp 104 392 2383
intro 2384
dne 2385
intro 2386
intro 2387
gen 2388
gen 2389
mp 193 2225 2390
intro 2391
imp 189 86
= 8 153
imp 2394 86
all 2395
imp 2396 86
imp 2393 2397
all 2398
imp 183 2399
all 2400
imp 99 86
imp 2402 201
all 2403
ind 183
mp 99 392 2169
intro 2406
dne 2407
intro 2408
gen 2409
mp 2404 2405 2410
= 25 2180
imp 2412 86
all 2413
imp 2414 86
= 8 2192
imp 2416 86
all 2417
imp 2418 86
spec 160 1 392
spec 159 17 2420
= 125 5
imp 2422 86
all 2423
imp 2424 86
imp 2425 86
= 8 124
imp 2427 86
all 2428
imp 2429 86
imp 2426 2430
spec 2431 1 392
= 2193 6
imp 2433 86
all 2434
imp 2435 86
imp 2425 2436
spec 160 17 392
spec 2437 1 2438
mp 118 2439 392
subst 2201 170 5 2244 2440
mp 2185 392 2441
intro 2442
mp 2059 2432 2443
mp 2063 2421 2444
subst 2419 170 5 2244 2445
mp 2415 392 2446
intro 2447
gen 2448
mp 173 2227 2449
intro 2450
dne 2451
mp 2397 392 2452
intro 2453
= 8 2180
imp 2455 86
all 2456
imp 2457 86
spec 99 6 392
subst 2458 0 1 2363 2459
mp 2397 392 2460
intro 2461
mp 169 2454 2462
intro 2463
dne 2464
intro 2465
gen 2466
intro 2467
gen 2468
mp 2401 2411 2469
mp 184 2392 2470
intro 2471
= 170 0
imp 2473 86
= 6 170
imp 2475 86
all 2476
imp 2477 86
imp 2474 2478
imp 175 2479
all 2480
= 0 0
imp 2482 86
= 0 170
imp 2484 86
all 2485
imp 2486 86
imp 2483 2487
ind 175
refl 0
law 2490
mp 2482 392 2491
intro 2492
dne 2493
intro 2494
mp 2488 2489 2495
= 170 170
spec 2476 1 392
refl 170
law 2499
mp 2497 2498 2500
intro 2501
intro 2502
intro 2503
gen 2504
mp 2481 2496 2505
mp 176 2472 2506
intro 2507
nz 1
law 2509
+ 5 170
= 2511 761
+ 1 6
= 2513 2281
= 6 0
imp 2514 2515
+ 1 153
= 2517 13
= 153 5
imp 2518 2519
all 2520
spec 46 170 392
spec 2521 0 2522
spec 2516 5 2523
+ 17 6
= 2525 1
+ 153 5
= 2527 1
= 1 2365
refl 761
law 2530
subst 2529 761 5 763 2531
subst 2528 5 761 2532 392
+ 51 13
= 1 2527
+ 51 17
+ 2536 5
= 2537 1
+ 51 18
= 2539 2250
refl 2310
law 2541
subst 2540 8 13 437 2542
+ 2536 1
+ 51 25
= 2544 2545
spec 2312 5 2313
spec 2546 1 2547
subst 2538 2310 2534 2543 2548
= 2527 13
= 153 1
spec 435 51 436
+ 17 51
= 1 2553
= 2553 1
s 2365
= 2556 170
refl 2283
law 2558
subst 2557 761 5 763 2559
addS 5 0
law 2561
subst 2555 2283 6 2560 2562
refl 2278
law 2564
subst 2554 2278 6 2563 2565
subst 2551 2278 2252 2552 2566
refl 7
law 2568
subst 2550 6 2252 2567 2569
subst 2528 2309 2534 2549 2570
subst 2535 7 2534 2571 2569
+ 5 2250
+ 17 2252
= 2574 1
+ 17 2250
= 2576 2545
+ 109 8
+ 5 110
= 2578 2579
all 2580
spec 34 5 392
spec 2581 51 2582
spec 2577 1 2583
subst 2575 2310 2534 2543 2584
= 2525 25
refl 2511
law 2587
subst 2586 170 2250 2296 2588
subst 2526 2573 2534 2585 2589
subst 2526 2534 7 2572 2590
subst 2526 7 761 2533 2591
mp 2512 2524 2592
mp 2473 2510 2593
mp 86 392 2594
intro 2595
gen 2596
mp 164 392 2597
intro 2598
dne 2599
intro 2600
gen 2601
mp 167 2508 2602
intro 2603
= 2181 153
imp 2605 86
all 2606
imp 2607 86
spec 2606 1 392
+ 2180 5
= 2610 170
= 1 143
refl 25
law 2613
subst 2612 25 5 392 2614
subst 2241 5 25 2615 2243
= 2610 1
+ 51 42
s 25
s 143
= 1 2620
= 2620 1
+ 42 51
+ 1274 51
= 2624 1
+ 1 2536
= 2573 2310
spec 34 1 392
spec 33 51 2628
spec 2627 17 2629
+ 1 2553
+ 5 2319
= 2632 8
spec 1310 51 1311
refl 2631
law 2635
subst 2633 2553 2536 2634 2636
+ 1274 1
= 2638 2579
spec 23 1 392
spec 22 17 2640
spec 2639 51 2641
subst 2625 2631 2626 2637 2642
subst 2625 2626 2618 2630 2643
s 42
= 1 2624
+ 42 0
s 2647
+ 1274 0
s 2649
= 2650 170
add0 42
law 2652
refl 2648
law 2654
subst 2651 2647 42 2653 2655
addS 42 0
law 2657
subst 2625 2648 2645 2656 2658
refl 2623
law 2660
subst 2646 2623 2645 2659 2661
= 2620 170
refl 2619
law 2664
subst 2663 25 42 1312 2665
subst 2622 2645 2623 2662 2666
subst 2622 2623 2618 2644 2667
subst 2621 2619 2618 2668 2665
+ 2302 5
= 2670 1
+ 51 143
= 2672 2250
refl 2545
law 2674
subst 2673 25 42 1312 2675
= 2303 2255
spec 2312 17 2313
spec 2677 1 2678
subst 2671 2545 2618 2676 2679
= 2610 13
= 2180 1
= 1 2319
= 2319 1
= 2325 170
refl 2556
law 2686
subst 2685 2365 17 2367 2687
addS 17 0
law 2689
subst 2684 2556 153 2688 2690
refl 2553
law 2692
subst 2683 2553 153 2691 2693
subst 2682 2553 2536 2634 2694
refl 154
law 2696
subst 2681 153 2536 2695 2697
subst 2617 2544 2618 2680 2698
subst 2617 2618 2619 2669 2699
subst 2611 25 5 2616 2700
mp 155 2609 2701
intro 2702
mp 2608 392 2703
intro 2704
gen 2705
mp 104 392 2706
intro 2707
dne 2708
intro 2709
gen 2710
gen 2711
mp 161 2604 2712
intro 2713
spec 127 1 392
+ 110 5
= 2716 18
= 1815 110
= 1661 109
imp 2718 2719
+ 243 17
+ 2721 1
= 2722 8
= 2721 5
imp 2723 2724
all 2725
spec 40 110 392
spec 2726 17 2727
spec 2720 5 2728
+ 1661 17
= 2730 1
+ 1 1274
+ 1200 5
= 1 2733
= 2733 1
+ 1576 5
= 2736 1
+ 5 1309
spec 2581 1 2582
spec 32 109 2739
+ 17 1661
= 2741 25
refl 2579
law 2743
subst 2742 110 1309 2258 2744
+ 1576 1
+ 17 125
= 2746 2747
= 144 2578
all 2749
spec 23 5 392
spec 2750 109 2751
spec 2748 1 2752
subst 2737 2579 2738 2745 2753
subst 2737 2738 2732 2740 2754
= 2733 13
refl 144
law 2757
subst 2756 143 1274 1601 2758
subst 2735 2638 2732 2755 2759
subst 2734 144 2732 2760 2758
+ 1309 5
+ 5 124
+ 2763 17
= 2764 1
+ 1 143
+ 5 1200
= 2767 8
refl 2766
law 2769
subst 2768 143 1274 1601 2770
+ 2763 1
+ 5 125
= 2772 2773
spec 22 109 2640
spec 2774 5 2775
subst 2765 2766 2732 2771 2776
= 2730 42
refl 2716
law 2779
subst 2778 110 1309 2258 2780
subst 2731 2762 2732 2777 2781
subst 2731 2732 144 2761 2782
subst 2731 144 18 392 2783
mp 2717 2729 2784
mp 111 2715 2785
intro 2786
mp 129 392 2787
intro 2788
gen 2789
mp 147 392 2790
intro 2791
dne 2792
intro 2793
gen 2794
gen 2795
gen 2796
mp 152 2714 2797
intro 2798
* 243 109
+ 2800 1
= 2801 130
imp 2802 86
all 2803
imp 2804 86
* 456 124
+ 2806 1
= 2807 2800
imp 2808 86
all 2809
imp 2810 86
+ 860 279
+ 2800 2812
= 2813 130
spec 2809 2812 392
* 17 124
+ 2816 61
+ 2806 2817
= 2818 746
= 1 243
+ 456 17
= 1 2821
refl 1826
law 2823
subst 2822 1826 124 392 2824
refl 124
law 2826
subst 2820 124 1826 2825 2827
* 2821 5
+ 2816 2829
+ 2806 2830
* 2821 1
= 2831 2832
= 1 1661
refl 110
law 2835
subst 2834 110 17 392 2836
subst 1796 17 110 2837 1798
= 2831 1
* 1 243
* 109 243
+ 860 2841
+ 2840 2842
+ 61 2843
* 1826 110
* 2821 1661
= 1 2846
= 2846 1
+ 5 243
* 2849 1309
+ 17 456
* 2851 2763
= 2852 1
+ 61 860
+ 2840 2841
+ 2854 2855
+ 1008 2816
* 124 456
+ 1003 2858
+ 2857 2859
= 2860 1
+ 860 2855
+ 61 2862
+ 2816 2859
+ 1008 2864
+ 1008 1
= 2865 2866
+ 1003 1
+ 2816 2868
+ 2816 1
+ 1003 2870
= 2869 2871
+ 2841 8
+ 2841 1
+ 5 2874
= 2873 2875
all 2876
spec 34 860 392
spec 2877 2840 2878
spec 2872 2841 2879
refl 2863
law 2881
subst 2867 2862 2843 2880 2882
+ 2857 1
+ 1008 2870
= 2884 2885
+ 1010 5
+ 2887 1
+ 1010 8
= 2888 2889
all 2890
spec 23 61 392
spec 2891 860 2892
spec 2886 2855 2893
subst 2861 2863 2844 2883 2894
* 5 1309
* 243 1309
+ 2896 2897
* 17 2763
* 456 2763
+ 2899 2900
= 2901 1
+ 2854 2897
+ 2857 2900
= 2904 2884
= 2900 1
+ 246 2800
+ 457 2806
= 2908 1
+ 2840 2800
+ 1003 2806
= 2911 2868
= 459 873
spec 63 243 392
spec 2913 109 2914
refl 2910
law 2916
subst 2912 2800 2841 2915 2917
+ 1 2806
= 2908 2919
spec 2913 1 2914
refl 2907
law 2922
subst 2920 246 2840 2921 2923
subst 2909 2910 2855 2918 2924
* 456 8
+ 457 459
= 2926 2927
spec 2118 1 2119
spec 2928 109 2929
subst 2906 2907 2855 2925 2930
refl 2903
law 2932
subst 2905 2897 2855 2931 2933
+ 1 2900
= 2901 2935
= 2899 1
+ 56 860
+ 66 2816
+ 1 2816
= 2939 2940
= 67 739
spec 63 5 392
spec 2942 1 2943
refl 2938
law 2945
subst 2941 56 61 2944 2946
* 109 8
+ 132 204
= 2948 2949
all 2950
spec 71 5 392
spec 2951 1 2952
spec 69 109 2953
subst 2937 2938 2854 2947 2954
refl 2898
law 2956
subst 2936 2896 2854 2955 2957
subst 2902 2903 2856 2934 2958
* 2851 1
+ 67 459
= 2960 2961
* 143 1
+ 204 56
= 2963 2964
all 2965
spec 77 5 392
spec 2966 243 2967
spec 2962 1309 2968
subst 2853 2898 2856 2959 2969
subst 2853 2856 2844 2895 2970
* 2849 110
* 2851 1661
= 2973 2960
refl 2972
law 2975
subst 2974 110 1309 2258 2976
* 1 1661
= 2846 2978
spec 1381 5 1382
refl 2845
law 2981
subst 2979 1826 2849 2980 2982
subst 2848 2972 2850 2977 2983
subst 2848 2850 2844 2971 2984
subst 2847 2845 2844 2985 2982
+ 2840 860
+ 61 2987
+ 2841 2988
+ 1003 2816
+ 1008 2990
+ 2858 2991
= 2992 1
+ 2841 2987
+ 61 2994
+ 2858 2990
+ 1008 2996
= 2997 2866
= 2996 1
+ 2841 860
+ 2840 3000
+ 2858 2816
+ 1003 3002
= 3003 2868
+ 2858 1
+ 1 2858
= 3005 3006
spec 15 2841 392
spec 3007 860 3008
refl 3001
law 3010
subst 3004 3000 2842 3009 3011
+ 2858 2868
+ 1003 3005
= 3013 3014
* 243 646
+ 3016 8
+ 3016 1
+ 5 3018
= 3017 3019
all 3020
spec 34 2841 392
spec 3021 2840 3022
spec 3015 860 3023
subst 2999 3001 2843 3012 3024
refl 2995
law 3026
subst 2998 2994 2843 3025 3027
+ 2858 2866
+ 1008 3005
= 3029 3030
spec 3021 61 3022
spec 3031 2987 3032
subst 2993 2995 2844 3028 3033
* 1826 1
+ 860 3035
+ 2841 3036
+ 2858 2830
= 3038 3005
= 2830 1
+ 61 2840
+ 860 3041
+ 1008 1003
+ 2816 3043
= 3044 1
+ 860 2840
+ 61 3046
+ 2816 1003
+ 1008 3048
= 3049 2866
= 2870 2940
spec 15 860 392
spec 3051 2840 3052
refl 3047
law 3054
subst 3050 3046 2987 3053 3055
+ 2816 2866
= 3057 2885
spec 2877 61 2878
spec 3058 2840 3059
subst 3045 3047 2988 3056 3060
= 2830 2870
= 2829 1
* 2849 1
* 2851 5
= 3065 1
+ 56 246
+ 66 457
= 3068 1
+ 61 246
+ 1008 457
= 3071 2866
refl 3070
law 3073
subst 3072 246 2840 2921 3074
= 3068 2087
refl 3067
law 3077
subst 3076 56 61 2944 3078
subst 3069 3070 3041 3075 3079
spec 2962 1 2968
subst 3066 3067 3041 3080 3081
= 2829 61
refl 3035
law 3084
subst 3083 1826 2849 2980 3085
subst 3063 3064 3041 3082 3086
refl 3036
law 3088
subst 3062 3035 3041 3087 3089
subst 3040 3042 2988 3061 3090
refl 3037
law 3092
subst 3039 3036 2988 3091 3093
+ 1 2830
= 2831 3095
+ 2800 3036
refl 3097
law 3098
subst 3096 2800 2841 2915 3099
subst 2839 3037 2989 3094 3100
subst 2839 2989 2844 3034 3101
subst 2839 2844 2845 2986 3102
subst 2833 110 17 2838 3103
subst 2819 1826 124 2828 3104
mp 2814 2815 3105
intro 3106
mp 2811 392 3107
intro 3108
gen 3109
mp 113 392 3110
intro 3111
dne 3112
mp 2805 392 3113
intro 3114
gen 3115
mp 128 392 3116
intro 3117
dne 3118
intro 3119
intro 3120
gen 3121
gen 3122
gen 3123
gen 3124
mp 142 2799 3125
intro 3126
= 125 17
imp 3128 86
all 3129
imp 3130 86
= 993 109
imp 3132 86
all 3133
imp 3134 86
+ 124 8
= 3136 17
spec 3133 8 392
+ 243 18
= 3139 1
= 3139 13
= 1 124
= 1 2721
refl 1661
law 3144
subst 3143 1661 109 392 3145
refl 109
law 3147
subst 3142 109 1661 3146 3148
+ 1 2763
+ 2721 5
= 1 3151
= 3151 1
+ 17 243
+ 3154 5
= 3155 1
+ 5 853
spec 32 124 2739
+ 17 1826
= 3159 25
spec 995 1 996
refl 2773
law 3162
subst 3160 125 853 3161 3163
+ 3154 1
+ 17 993
= 3165 3166
spec 2750 124 2751
spec 3167 1 3168
subst 3156 2773 3157 3164 3169
subst 3156 3157 3150 3158 3170
= 3151 13
spec 995 5 996
refl 1815
law 3174
subst 3172 1661 2763 3173 3175
subst 3153 2772 3150 3171 3176
subst 3152 1815 3150 3177 3175
+ 124 13
+ 243 424
= 3180 1
+ 1 1661
+ 5 2721
= 3183 8
refl 3182
law 3185
subst 3184 1661 2763 3173 3186
spec 1266 1 1267
spec 2267 5 3188
subst 3181 3182 3150 3187 3189
= 3139 993
refl 3136
law 3192
subst 3191 8 13 437 3193
subst 3140 3179 3150 3190 3194
subst 3140 3150 1815 3178 3195
subst 3141 1661 109 3149 3196
subst 3140 110 17 2838 3197
mp 3137 3138 3198
intro 3199
mp 3135 392 3200
intro 3201
gen 3202
mp 113 392 3203
intro 3204
dne 3205
mp 3131 392 3206
intro 3207
gen 3208
mp 113 392 3209
intro 3210
dne 3211
intro 3212
intro 3213
gen 3214
gen 3215
gen 3216
mp 123 3127 3217
intro 3218
= 761 1
spec 103 0 392
= 2365 1
subst 3222 5 1 392 763
mp 3220 3221 3223
intro 3224
intro 3225
gen 3226
gen 3227
mp 108 3219 3228
intro 3229
spec 97 1 392
spec 3 1 392
mp 3 3231 3232
intro 3233
gen 3234
mp 100 3230 3235
intro 3236
= 2281 1
spec 92 0 392
mp 3238 3239 2286
intro 3240
gen 3241
mp 95 3237 3242
intro 3243
* 1 0
= 3245 0
spec 87 0 392
mul0 1
law 3248
mp 3246 3247 3249
intro 3250
gen 3251
mp 90 3244 3252
intro 3253
* 66 170
* 5 170
* 17 3256
= 3255 3257
imp 81 3258
all 3259
* 56 0
* 5 3245
= 3261 3262
ind 81
* 66 0
= 3265 1
= 0 1
= 396 67
= 1 404
refl 3245
law 3270
subst 3269 3245 0 3249 3271
refl 404
law 3273
subst 3268 0 3245 3272 3274
= 1 396
subst 3276 404 0 429 3274
subst 3267 404 3262 3275 3277
mul0 56
law 3279
subst 3266 0 3262 3278 3280
mp 3263 3264 3281
* 815 6
= 3283 1
+ 79 66
* 815 5
+ 3286 815
= 3287 1
+ 80 66
* 109 66
+ 3290 815
= 3291 1
+ 56 5
* 17 3293
+ 66 17
* 109 3295
= 3296 204
* 17 6
= 1 3298
mulS 5 1
law 3300
refl 3256
law 3302
subst 3299 3256 3293 3301 3303
refl 3294
law 3305
subst 3297 3293 3256 3304 3306
= 1 3296
+ 66 1
* 109 3309
+ 3290 204
= 3310 3311
* 124 8
+ 277 279
= 3313 3314
all 3315
spec 71 17 392
spec 3316 56 3317
spec 3312 5 3318
subst 3308 3294 3289 3319 3306
subst 3292 3294 3257 3307 3320
+ 1 815
= 3287 3322
refl 3285
law 3324
subst 3323 79 80 392 3325
subst 3288 3289 3257 3321 3326
mulS 66 1
law 3328
subst 3284 3285 3257 3327 3329
intro 3330
gen 3331
mp 3260 3282 3332
gen 3333
gen 3334
mp 84 3254 3335
intro 3336
* 345 5
= 3338 1
* 1 18
* 5 345
= 3341 1
+ 739 61
+ 860 1008
= 3344 1
+ 67 61
+ 132 1008
+ 132 1
= 3347 3348
spec 63 1 392
spec 62 5 3350
refl 3346
law 3352
subst 3349 61 56 3351 3353
+ 1 1008
= 3344 3355
spec 62 17 3350
refl 3343
law 3358
subst 3356 739 67 3357 3359
subst 3345 3346 74 3354 3360
* 5 110
+ 860 56
= 3362 3363
spec 71 1 392
spec 70 17 3365
spec 3364 5 3366
subst 3342 3343 74 3361 3367
* 345 1
* 1 345
= 3369 3370
spec 63 18 392
spec 3371 1 3372
subst 3339 3340 74 3368 3373
gen 3374
gen 3375
gen 3376
mp 78 3337 3377
intro 3378
* 17 2511
* 17 170
+ 66 3381
= 3380 3382
imp 69 3383
all 3384
* 5 2281
+ 56 404
= 3386 3387
ind 69
* 17 761
= 3390 1
= 66 1
+ 56 0
+ 66 0
= 3394 3309
refl 3393
law 3396
subst 3395 0 404 3277 3397
= 1 3394
add0 56
law 3400
subst 3399 3393 56 3401 3397
subst 3392 3393 3387 3398 3402
= 3390 67
refl 3386
law 3405
subst 3404 2281 1 2286 3406
subst 3391 56 3387 3403 3407
mp 3388 3389 3408
* 109 2525
= 3410 1
* 17 9
s 18
* 109 3413
= 3414 1
+ 65 17
* 109 18
+ 3417 109
= 3418 1
+ 68 17
+ 815 132
+ 3421 109
= 3422 1
+ 67 17
+ 66 3424
+ 132 109
+ 815 3426
+ 815 1
= 3427 3428
* 109 6
= 1 3430
mulS 17 1
law 3432
refl 3381
law 3434
subst 3431 3381 3424 3433 3435
refl 3425
law 3437
subst 3429 3424 3381 3436 3438
+ 3421 1
+ 815 3348
= 3440 3441
* 124 109
+ 3443 5
+ 3444 1
+ 3443 8
= 3445 3446
all 3447
spec 23 66 392
spec 3448 67 3449
spec 3442 17 3450
subst 3423 3425 3382 3439 3451
= 3418 1309
refl 3416
law 3454
subst 3453 65 68 392 3455
subst 3419 3420 3382 3452 3456
mulS 17 8
law 3458
subst 3415 3416 3382 3457 3459
= 3410 204
addS 5 1
law 3462
refl 3380
law 3464
subst 3461 2511 9 3463 3465
subst 3411 3412 3382 3460 3466
intro 3467
gen 3468
mp 3385 3409 3469
gen 3470
gen 3471
mp 72 3379 3472
intro 3473
* 170 5
= 3256 3475
imp 62 3476
all 3477
= 3245 48
ind 62
= 404 1
* 0 5
= 1 3482
spec 49 1 392
refl 48
law 3485
subst 3483 48 0 3484 3486
subst 3481 0 48 3487 3249
mp 3479 3480 3488
= 3298 1
= 3295 1
+ 61 5
* 6 17
= 1 3493
spec 59 1 392
spec 58 5 3495
refl 3475
law 3497
subst 3494 3475 3492 3496 3498
= 3295 42
refl 3293
law 3501
subst 3500 56 61 392 3502
subst 3491 3492 3475 3499 3503
subst 3490 3293 3475 3504 3301
intro 3505
gen 3506
mp 3478 3489 3507
gen 3508
mp 64 3474 3509
intro 3510
* 6 170
+ 3256 170
= 3512 3513
imp 58 3514
all 3515
* 170 0
+ 3245 0
= 3517 3518
ind 58
* 6 0
= 3521 1
+ 404 0
= 1 3523
add0 3245
law 3525
refl 3518
law 3527
subst 3524 3518 3245 3526 3528
subst 3267 3245 3518 3529 3272
mul0 170
law 3531
subst 3522 0 3518 3530 3532
mp 3519 3520 3533
* 153 6
= 3535 1
+ 55 6
* 153 5
+ 3538 153
= 3539 1
+ 57 6
+ 66 5
+ 3542 153
= 3543 1
+ 57 5
s 3545
+ 3542 17
s 3547
= 3548 1
+ 3293 1
s 3550
+ 3295 5
s 3552
= 3553 1
+ 3293 170
+ 3295 6
= 3556 2513
refl 3555
law 3558
subst 3557 3293 3256 3304 3559
= 1 3556
addS 3293 1
law 3562
subst 3561 3555 3551 3563 3559
subst 3554 3555 3513 3560 3564
= 3548 170
+ 3542 1
+ 3309 5
= 3567 3568
+ 815 5
+ 3570 1
+ 3428 5
= 3571 3572
all 3573
spec 29 56 392
spec 3574 1 3575
spec 3569 5 3576
refl 3546
law 3578
subst 3566 3545 3550 3577 3579
subst 3549 3551 3513 3565 3580
addS 57 5
law 3582
subst 3544 3546 3513 3581 3583
= 3539 2517
refl 3537
law 3586
subst 3585 55 57 392 3587
subst 3540 3541 3513 3584 3588
mulS 6 1
law 3590
subst 3536 3537 3513 3589 3591
intro 3592
gen 3593
mp 3516 3534 3594
gen 3595
mp 60 3511 3596
intro 3597
= 406 1
+ 3245 1
+ 404 5
= 3601 1
= 3601 13
refl 3600
law 3604
subst 3603 3245 0 3249 3605
subst 3602 2 1 3232 3606
mulS 1 0
law 3608
subst 3599 3600 1 3607 3609
gen 3610
mp 54 3598 3611
intro 3612
* 0 170
= 3614 0
imp 49 3615
all 3616
* 0 0
= 3618 0
ind 49
mul0 0
law 3621
mp 3619 3620 3622
* 0 6
= 3624 1
+ 48 0
+ 3482 0
= 3627 1
add0 48
law 3629
subst 3628 48 0 392 3630
mulS 0 1
law 3632
subst 3625 3626 0 3631 3633
intro 3634
gen 3635
mp 3617 3623 3636
mp 50 3613 3637
intro 3638
= 110 25
= 109 17
imp 3640 3641
= 125 8
= 124 5
imp 3643 3644
all 3645
spec 40 17 392
spec 3646 5 3647
spec 3642 1 3648
= 143 1
= 1274 1
spec 14 5 2276
subst 3651 13 8 3652 392
subst 3650 42 8 3653 1312
mp 36 3649 3654
intro 3655
gen 3656
gen 3657
gen 3658
mp 47 3639 3659
intro 3660
+ 17 170
= 3662 2511
imp 3663 37
imp 38 3664
all 3665
= 761 2281
imp 3667 101
ind 38
subst 3222 2281 1 2286 392
subst 737 761 1 3670 2532
intro 3671
mp 3668 3669 3672
= 2619 9
inj 25 8
law 3675
+ 109 6
= 3677 1
subst 3678 2511 9 3463 392
= 1 3677
addS 17 1
law 3681
refl 3662
law 3683
subst 3680 3662 2619 3682 3684
subst 2622 3662 9 3679 3685
mp 3674 3676 3686
mp 36 392 3687
intro 3688
intro 3689
gen 3690
mp 3666 3673 3691
gen 3692
gen 3693
mp 41 3661 3694
intro 3695
+ 109 18
= 3697 1
+ 345 5
= 3699 1
+ 1881 1
+ 17 110
= 3701 3702
spec 2750 17 2751
spec 3703 1 3704
= 3699 13
spec 1310 5 1311
refl 19
law 3708
subst 3706 18 424 3707 3709
subst 3700 426 31 3705 3710
= 1 3699
+ 345 1
+ 109 25
= 3713 3714
= 1815 3136
all 3716
spec 23 17 392
spec 3717 5 3718
spec 3715 1 3719
subst 3712 19 20 3720 3709
subst 3698 19 31 3711 3721
gen 3722
gen 3723
gen 3724
mp 35 3696 3725
intro 3726
+ 17 13
+ 143 17
= 1 3729
spec 3717 1 3718
spec 2749 5 3731
refl 26
law 3733
subst 3730 26 3728 3732 3734
= 3697 110
refl 20
law 3737
subst 3736 8 13 437 3738
subst 3698 3728 26 3735 3739
subst 3700 20 26 3740 3720
gen 3741
gen 3742
gen 3743
mp 30 3727 3744
intro 3745
+ 18 170
+ 17 2511
= 3747 3748
imp 21 3749
all 3750
+ 8 0
+ 5 2281
= 3752 3753
ind 21
+ 18 0
= 3756 1
= 18 25
= 1 761
refl 2281
law 3760
subst 3759 2281 1 2286 3761
refl 8
law 3763
subst 3758 1 2281 3762 3764
add0 8
law 3766
subst 3757 8 3753 3765 3767
mp 3754 3755 3768
+ 345 6
= 3770 1
s 19
s 3699
= 3773 1
s 20
s 3697
= 3776 1
+ 17 9
+ 109 3413
= 3779 110
= 1 2525
subst 3781 2511 9 3463 2588
refl 3778
law 3783
subst 3780 9 2511 3782 3784
= 1 3779
addS 17 8
law 3787
subst 3786 3778 3775 3788 3784
subst 3777 3778 3748 3785 3789
= 3773 170
refl 3772
law 3792
subst 3791 19 20 392 3793
subst 3774 3775 3748 3790 3794
addS 18 1
law 3796
subst 3771 3772 3748 3795 3797
intro 3798
gen 3799
mp 3751 3769 3800
gen 3801
gen 3802
mp 24 3746 3803
intro 3804
+ 170 5
= 2511 3806
imp 14 3807
all 3808
= 2281 2
ind 14
= 1 1816
refl 2
law 3813
subst 3812 2 1 3232 3814
subst 3220 1 2 3815 2286
mp 3810 3811 3816
= 3413 1
s 13
+ 6 17
= 1 3820
spec 11 1 392
spec 10 5 3822
refl 3806
law 3824
subst 3821 3806 3819 3823 3825
= 3413 170
refl 9
law 3828
subst 3827 8 13 392 3829
subst 3818 3819 3806 3826 3830
subst 2526 9 3806 3831 3463
intro 3832
gen 3833
mp 3809 3817 3834
gen 3835
mp 16 3805 3836
intro 3837
+ 6 170
s 2511
= 3839 3840
imp 10 3841
all 3842
+ 170 0
= 3844 2282
ind 10
+ 6 0
= 3847 1
subst 2475 1 2281 3762 2500
add0 170
law 3850
subst 3848 170 2282 3849 3851
mp 3845 3846 3852
+ 153 6
= 3854 1
s 7
s 2527
= 3857 1
s 9
s 3413
= 3860 170
refl 3859
law 3862
subst 3861 9 2511 3782 3863
= 3857 170
refl 3856
law 3866
subst 3865 7 9 392 3867
subst 3858 3859 3840 3864 3868
addS 6 1
law 3870
subst 3855 3856 3840 3869 3871
intro 3872
gen 3873
mp 3843 3853 3874
gen 3875
mp 12 3838 3876
intro 3877
+ 0 170
= 3879 170
imp 3 3880
all 3881
+ 0 0
= 3883 0
ind 3
add0 0
law 3886
mp 3884 3885 3887
+ 0 6
= 3889 1
s 2
s 1816
= 3892 170
refl 3891
law 3894
subst 3893 2 1 392 3895
addS 0 1
law 3897
subst 3890 3891 170 3896 3898
intro 3899
gen 3900
mp 3882 3888 3901
mp 4 3878 3902"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))))))) :=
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
