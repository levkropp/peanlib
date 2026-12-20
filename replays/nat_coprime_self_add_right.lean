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
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 3 9
= 2 10
imp 11 5
all 12
imp 13 5
z
s 15
= 1 16
imp 14 17
imp 8 18
all 19
= 2 9
imp 21 5
all 22
imp 23 5
imp 24 17
imp 8 25
all 26
imp 20 27
imp 27 20
imp 29 5
imp 28 30
imp 31 5
all 32
all 33"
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
= 56 109
imp 198 86
all 199
imp 200 86
= 56 17
imp 202 86
all 203
imp 204 86
= 1 51
imp 205 206
imp 201 207
all 208
imp 201 206
imp 205 210
all 211
imp 209 212
all 213
all 214
= 8 0
imp 216 86
all 217
imp 218 86
imp 219 168
all 220
* 109 1
= 222 17
imp 223 86
all 224
imp 225 86
= 222 18
imp 227 86
all 228
imp 229 86
= 222 5
imp 231 86
all 232
imp 233 86
imp 230 234
imp 226 235
all 236
all 237
all 238
imp 230 226
imp 234 240
all 241
all 242
all 243
+ 17 132
+ 0 222
= 245 246
imp 247 86
all 248
imp 249 86
imp 250 86
all 251
imp 252 86
= 67 5
imp 254 86
all 255
imp 256 86
imp 253 257
all 258
all 259
v n5
* 261 5
+ 124 262
* 261 1
+ 109 264
= 263 265
imp 266 86
all 267
imp 268 86
imp 269 86
all 270
imp 271 86
+ 109 262
+ 17 264
= 273 274
imp 275 86
all 276
imp 277 86
imp 278 86
all 279
imp 280 86
= 263 274
imp 282 86
all 283
imp 284 86
imp 285 86
all 286
imp 287 86
imp 281 288
imp 272 289
all 290
all 291
all 292
all 293
* 124 5
+ 109 295
* 124 1
+ 17 297
= 296 298
imp 299 86
all 300
imp 301 86
imp 302 86
all 303
imp 304 86
+ 17 295
+ 109 297
= 306 307
imp 308 86
all 309
imp 310 86
imp 311 86
all 312
imp 313 86
imp 305 314
all 315
all 316
all 317
= 297 109
imp 319 86
all 320
imp 321 86
imp 305 281
imp 322 323
all 324
all 325
all 326
all 327
imp 257 253
all 329
all 330
= 56 124
imp 332 86
all 333
imp 334 86
imp 335 206
imp 201 336
all 337
imp 205 336
all 339
imp 338 340
imp 305 341
all 342
all 343
all 344
imp 335 210
all 346
imp 335 207
all 348
imp 347 349
imp 349 347
imp 351 86
imp 350 352
imp 353 86
imp 305 354
all 355
all 356
all 357
+ 109 17
+ 359 132
+ 17 222
= 360 361
imp 362 86
all 363
imp 364 86
imp 365 86
all 366
imp 367 86
+ 124 109
+ 369 295
= 370 298
imp 371 86
all 372
imp 373 86
imp 374 86
all 375
imp 376 86
= 56 369
imp 378 86
all 379
imp 380 86
imp 381 206
imp 335 382
all 383
imp 384 349
imp 349 384
imp 386 86
imp 385 387
imp 388 86
imp 377 389
= 56 261
imp 391 86
all 392
imp 393 86
imp 394 210
all 395
imp 394 207
all 397
imp 396 398
imp 398 396
imp 400 86
imp 399 401
imp 402 86
imp 281 403
all 404
hyp
spec 357 5 406
spec 405 8 407
spec 390 1 408
* 17 0
+ 18 410
+ 5 67
= 411 412
imp 413 86
all 414
imp 415 86
spec 366 0 406
* 5 0
+ 8 418
* 5 51
+ 1 420
= 419 421
spec 414 51 406
= 411 1
* 17 51
+ 5 425
= 1 426
= 426 8
spec 53 5 406
refl 421
law 430
subst 428 420 5 429 431
subst 427 421 13 432 431
+ 13 0
add0 13
law 435
+ 13 418
+ 5 17
+ 438 410
+ 438 1
= 439 440
mul0 5
law 442
refl 437
law 444
subst 441 418 0 443 445
+ 1 410
= 411 447
= 25 42
spec 15 5 406
spec 449 1 450
refl 419
law 452
subst 448 8 13 451 453
subst 424 437 434 446 454
subst 424 434 13 436 455
subst 424 13 421 433 456
mp 422 423 457
intro 458
mp 416 417 459
intro 460
mp 368 409 461
gen 462
gen 463
intro 464
spec 214 1 406
spec 213 17 466
imp 394 206
imp 335 468
all 469
imp 205 468
all 471
imp 470 472
imp 288 473
v n6
* 475 5
+ 109 476
* 475 1
+ 17 478
= 477 479
imp 480 86
all 481
imp 482 86
imp 483 86
all 484
imp 485 86
= 56 475
imp 487 86
all 488
imp 489 86
imp 490 206
imp 201 491
all 492
imp 205 491
all 494
imp 493 495
imp 486 496
all 497
spec 344 17 406
spec 498 5 499
spec 474 1 500
mp 305 501 406
imp 398 472
spec 214 17 406
spec 503 5 504
mp 347 505 406
mp 338 502 506
mp 340 467 507
intro 508
mp 350 406 509
imp 349 340
spec 214 5 406
spec 511 17 512
imp 201 468
all 514
imp 515 472
imp 281 516
spec 498 1 499
spec 517 5 518
+ 17 262
+ 124 264
= 520 521
imp 522 86
all 523
imp 524 86
imp 525 86
all 526
imp 527 86
imp 288 528
+ 17 476
+ 109 478
= 530 531
imp 532 86
all 533
imp 534 86
imp 535 86
all 536
imp 537 86
imp 486 538
all 539
spec 317 17 406
spec 540 5 541
spec 529 1 542
mp 305 543 406
mp 314 519 544
spec 503 1 504
mp 349 546 406
mp 340 545 547
mp 338 513 548
intro 549
mp 351 510 550
intro 551
intro 552
gen 553
gen 554
gen 555
mp 358 465 556
intro 557
spec 469 1 406
+ 124 66
+ 0 67
= 560 561
imp 562 86
all 563
imp 564 86
imp 565 86
all 566
imp 567 86
spec 259 1 406
spec 258 17 569
+ 109 66
= 571 561
imp 572 86
all 573
imp 574 86
imp 575 86
all 576
imp 577 86
+ 109 67
= 560 579
imp 580 86
all 581
imp 582 86
imp 583 86
all 584
imp 585 86
+ 261 132
+ 124 222
= 587 588
imp 589 86
all 590
imp 591 86
imp 592 86
all 593
imp 594 86
+ 124 132
= 596 361
imp 597 86
all 598
imp 599 86
imp 600 86
all 601
imp 602 86
= 587 361
imp 604 86
all 605
imp 606 86
imp 607 86
all 608
imp 609 86
imp 603 610
imp 595 611
+ 475 295
= 613 307
imp 614 86
all 615
imp 616 86
imp 617 86
all 618
imp 619 86
= 613 298
imp 621 86
all 622
imp 623 86
imp 624 86
all 625
imp 626 86
imp 305 627
imp 620 628
all 629
spec 293 1 406
spec 292 17 631
spec 630 5 632
spec 612 0 633
+ 124 67
= 571 635
imp 636 86
all 637
imp 638 86
imp 639 86
all 640
imp 641 86
= 245 588
imp 643 86
all 644
imp 645 86
imp 646 86
all 647
imp 648 86
imp 603 649
spec 317 1 406
spec 316 5 651
spec 650 17 652
= 273 521
imp 654 86
all 655
imp 656 86
imp 657 86
all 658
imp 659 86
= 67 261
imp 661 86
all 662
imp 663 86
+ 124 476
= 665 479
imp 666 86
all 667
imp 668 86
imp 669 86
all 670
imp 671 86
imp 672 603
imp 664 673
= 222 475
imp 675 86
all 676
imp 677 86
v n7
* 679 5
+ 109 680
* 679 1
+ 17 682
= 681 683
imp 684 86
all 685
imp 686 86
imp 687 86
all 688
imp 689 86
imp 690 305
imp 678 691
all 692
spec 327 1 406
spec 326 109 694
spec 693 5 695
spec 674 17 696
mp 335 697 406
+ 261 476
= 699 479
imp 700 86
all 701
imp 702 86
imp 703 86
all 704
imp 705 86
+ 261 478
= 530 707
imp 708 86
all 709
imp 710 86
imp 711 86
all 712
imp 713 86
imp 706 714
+ 17 680
+ 109 682
= 716 717
imp 718 86
all 719
imp 720 86
imp 721 86
all 722
imp 723 86
imp 690 724
all 725
spec 317 109 406
spec 726 17 727
spec 715 5 728
mp 272 729 406
mp 660 698 730
mp 642 653 731
mp 586 634 732
spec 330 1 406
spec 329 5 734
mp 205 735 406
mp 578 733 736
mp 568 570 737
mp 201 559 738
mp 335 739 406
intro 740
intro 741
gen 742
intro 743
intro 744
gen 745
gen 746
gen 747
mp 345 558 748
intro 749
+ 0 297
= 296 751
imp 752 86
all 753
imp 754 86
imp 755 86
all 756
imp 757 86
* 109 0
+ 17 759
= 760 246
imp 761 86
all 762
imp 763 86
spec 756 0 406
+ 5 410
= 766 561
spec 762 1 406
= 760 1
= 17 1
= 132 1
* 1 17
+ 0 132
= 1 773
= 773 1
+ 0 772
spec 3 772 406
= 773 2
* 1 109
= 222 779
spec 63 17 406
spec 780 1 781
refl 561
law 783
subst 778 67 772 782 784
subst 775 776 772 777 785
subst 774 561 772 786 784
subst 771 772 561 787 782
= 1 132
refl 67
law 790
subst 789 67 5 406 791
subst 770 67 561 788 792
+ 5 0
add0 5
law 795
= 760 25
mul0 17
law 798
refl 766
law 800
subst 797 410 0 799 801
subst 769 794 5 796 802
subst 769 5 561 793 803
mp 767 768 804
intro 805
mp 764 765 806
intro 807
mp 758 406 808
intro 809
gen 810
mp 256 406 811
intro 812
dne 813
intro 814
gen 815
gen 816
mp 331 750 817
intro 818
= 665 531
imp 820 86
all 821
imp 822 86
imp 823 86
all 824
imp 825 86
+ 261 680
+ 124 682
= 827 828
imp 829 86
all 830
imp 831 86
imp 832 86
all 833
imp 834 86
v n8
* 836 5
+ 475 837
* 836 1
+ 261 839
= 838 840
imp 841 86
all 842
imp 843 86
imp 844 86
all 845
imp 846 86
* 109 17
* 679 848
+ 261 849
= 850 828
imp 851 86
all 852
imp 853 86
spec 845 66 406
* 475 66
+ 124 856
* 475 67
+ 109 858
= 857 859
spec 852 67 406
= 850 1
* 475 17
* 863 5
+ 124 864
* 679 109
* 866 17
+ 261 867
= 868 1
+ 261 863
= 870 1
= 665 1
* 863 1
+ 109 873
* 866 5
+ 124 875
= 876 1
* 17 475
* 1 878
+ 879 109
* 679 132
+ 124 881
= 1 882
= 882 1
+ 109 879
+ 1 124
= 125 886
spec 15 109 406
spec 887 879 888
= 882 125
= 881 1
* 475 772
* 5 109
* 679 893
= 894 1
* 1 863
* 5 866
= 897 56
* 1 679
= 682 899
spec 63 475 406
spec 900 17 901
refl 896
law 903
subst 898 863 878 902 904
* 1 475
* 906 17
* 5 679
* 908 1
* 5 682
= 909 910
spec 83 1 406
spec 82 475 912
spec 911 17 913
* 478 17
* 680 109
= 916 779
spec 900 1 901
refl 915
law 919
subst 917 478 906 918 920
= 1 916
* 680 1
* 679 56
= 923 924
* 837 1
* 836 56
= 926 927
all 928
spec 83 475 406
spec 929 1 930
spec 925 17 931
subst 922 915 892 932 920
subst 895 915 907 921 933
subst 895 907 896 914 934
subst 895 896 879 905 935
= 881 682
refl 858
law 938
subst 937 67 772 782 939
subst 891 892 879 936 940
refl 859
law 942
subst 890 858 879 941 943
subst 884 885 880 889 944
subst 883 859 880 945 943
= 876 125
= 875 1
* 878 1
* 109 679
* 950 5
= 951 1
* 17 906
* 109 908
= 954 1
* 772 475
* 893 1
* 5 222
= 957 958
spec 82 17 912
spec 959 475 960
* 67 475
* 132 679
= 963 899
refl 962
law 965
subst 964 67 772 782 966
= 1 963
* 132 1
* 109 56
= 969 970
* 295 1
* 124 56
= 972 973
all 974
spec 83 17 406
spec 975 1 976
spec 971 475 977
subst 968 962 953 978 966
subst 955 962 956 967 979
subst 955 956 879 961 980
* 17 478
* 109 680
= 983 222
refl 982
law 985
subst 984 478 906 918 986
* 950 1
* 109 682
= 988 989
spec 975 475 976
spec 990 1 991
subst 952 982 953 987 992
subst 952 953 879 981 993
= 875 61
refl 873
law 996
subst 995 863 878 902 997
subst 948 949 879 994 998
refl 874
law 1000
subst 947 873 879 999 1001
subst 877 885 880 889 1002
subst 877 880 859 946 1003
+ 124 61
= 665 1005
= 1 866
refl 863
law 1008
subst 1007 863 261 406 1009
refl 265
law 1011
subst 1006 261 863 1010 1012
subst 872 874 859 1004 1013
subst 871 265 859 1014 406
+ 261 772
= 868 1016
refl 865
law 1018
subst 1017 863 261 406 1019
subst 869 263 859 1015 1020
* 5 878
+ 1022 124
= 1 868
+ 124 1022
+ 261 1
+ 1 261
= 1026 1027
spec 15 124 406
spec 1028 1022 1029
= 868 1026
= 867 1
* 878 5
* 950 17
= 1034 1
* 5 475
* 17 1036
* 17 679
* 109 1038
= 1039 1
* 5 17
* 1041 475
* 17 109
* 1043 1
* 17 222
= 1044 1045
all 971
spec 83 5 406
spec 1047 17 1048
spec 1046 475 1049
* 66 475
* 848 679
= 1052 899
spec 780 5 781
refl 1051
law 1055
subst 1053 66 1041 1054 1056
= 1 1052
* 848 1
* 109 67
= 1059 1060
spec 975 5 976
spec 1061 475 1062
subst 1058 1051 1037 1063 1056
subst 1040 1051 1042 1057 1064
subst 1040 1042 1022 1050 1065
* 17 476
* 679 17
* 109 1068
= 1069 222
spec 900 5 901
refl 1067
law 1072
subst 1070 476 1036 1071 1073
spec 990 5 991
subst 1035 1067 1037 1074 1075
subst 1035 1037 1022 1066 1076
= 867 772
refl 864
law 1079
subst 1078 863 878 902 1080
subst 1032 1033 1022 1077 1081
subst 1031 864 1022 1082 1019
subst 869 1025 1023 1030 1083
subst 1024 865 1023 1084 1019
= 850 1026
= 849 1
* 475 1041
* 679 1043
= 1089 1
* 5 863
* 17 866
= 1092 67
refl 1091
law 1094
subst 1093 863 878 902 1095
* 1036 17
* 1038 1
* 17 682
= 1098 1099
spec 1047 475 1048
spec 1100 17 1101
* 476 17
* 1068 109
= 1104 779
refl 1103
law 1106
subst 1105 476 1036 1071 1107
= 1 1104
* 1068 1
* 679 67
= 1110 1111
spec 929 5 930
spec 1112 17 1113
subst 1109 1103 1088 1114 1107
subst 1090 1103 1097 1108 1115
subst 1090 1097 1091 1102 1116
subst 1090 1091 1022 1096 1117
= 849 682
refl 856
law 1120
subst 1119 66 1041 1054 1121
subst 1087 1088 1022 1118 1122
refl 857
law 1124
subst 1086 856 1022 1123 1125
subst 862 1025 1023 1030 1126
subst 862 1023 865 1085 1127
subst 862 865 859 1021 1128
mp 860 861 1129
intro 1130
mp 854 855 1131
intro 1132
mp 847 406 1133
intro 1134
gen 1135
mp 268 406 1136
intro 1137
dne 1138
mp 835 406 1139
intro 1140
gen 1141
mp 271 406 1142
intro 1143
dne 1144
mp 826 406 1145
intro 1146
gen 1147
mp 321 406 1148
intro 1149
dne 1150
intro 1151
intro 1152
gen 1153
gen 1154
gen 1155
gen 1156
mp 328 819 1157
intro 1158
= 665 707
imp 1160 86
all 1161
imp 1162 86
imp 1163 86
all 1164
imp 1165 86
spec 1164 1 406
= 298 296
spec 655 5 406
* 261 17
+ 124 1170
= 1 1171
refl 296
law 1173
subst 1172 296 298 406 1174
mp 1168 1169 1175
intro 1176
mp 657 1167 1177
intro 1178
mp 1166 406 1179
intro 1180
gen 1181
mp 301 406 1182
intro 1183
dne 1184
mp 660 406 1185
intro 1186
gen 1187
mp 304 406 1188
intro 1189
dne 1190
intro 1191
gen 1192
gen 1193
gen 1194
mp 318 1159 1195
intro 1196
= 699 531
imp 1198 86
all 1199
imp 1200 86
imp 1201 86
all 1202
imp 1203 86
+ 475 680
= 1205 828
imp 1206 86
all 1207
imp 1208 86
imp 1209 86
all 1210
imp 1211 86
+ 679 837
= 1213 840
imp 1214 86
all 1215
imp 1216 86
imp 1217 86
all 1218
imp 1219 86
v n9
* 1221 5
+ 836 1222
* 1221 1
+ 475 1224
= 1223 1225
imp 1226 86
all 1227
imp 1228 86
imp 1229 86
all 1230
imp 1231 86
+ 124 17
* 836 1233
+ 679 1234
= 1235 840
imp 1236 86
all 1237
imp 1238 86
spec 1230 143 406
* 679 143
+ 475 1241
* 679 25
+ 124 1243
= 1242 1244
spec 1237 25 406
= 1235 1
+ 475 866
+ 1248 680
* 836 124
+ 679 1250
* 836 17
+ 1251 1252
= 1253 1
+ 261 1068
+ 1255 680
* 836 109
+ 475 1257
+ 1258 1252
= 1259 1
+ 827 1068
+ 475 1252
+ 1262 1257
= 1263 1
+ 828 1068
+ 261 837
+ 1266 1257
= 1267 1
+ 1038 124
+ 899 1269
* 836 143
+ 261 1271
= 1 1272
= 1272 1
+ 899 1038
+ 124 1275
* 5 836
* 109 836
+ 1277 1278
+ 261 1279
= 1280 1
+ 124 1038
+ 899 1282
+ 261 1278
+ 1277 1284
+ 1277 1
= 1285 1286
spec 1028 1038 1029
refl 1283
law 1289
subst 1287 1282 1269 1288 1290
+ 261 1286
+ 1277 1026
= 1292 1293
+ 475 8
+ 475 1
+ 5 1296
= 1295 1297
all 1298
spec 34 124 406
spec 1299 899 1300
spec 1294 1038 1301
subst 1281 1283 1270 1291 1302
= 1272 1026
= 1271 1
* 679 42
+ 5 109
* 836 1307
= 1308 1
+ 682 1068
+ 837 1257
= 1311 1
+ 899 1068
+ 1277 1257
= 1314 1286
* 1 836
= 839 1316
spec 63 679 406
spec 1317 17 1318
refl 1313
law 1320
subst 1315 1068 1038 1319 1321
+ 1 1257
= 1311 1323
spec 1317 1 1318
refl 1310
law 1326
subst 1324 682 899 1325 1327
subst 1312 1313 1275 1322 1328
* 836 8
+ 837 839
= 1330 1331
* 1221 8
+ 1222 1224
= 1333 1334
all 1335
spec 71 679 406
spec 1336 1 1337
spec 1332 17 1338
subst 1309 1310 1275 1329 1339
= 1271 839
+ 1 109
= 110 1342
spec 15 17 406
spec 1343 1 1344
refl 1243
law 1346
subst 1341 25 42 1345 1347
subst 1305 1306 1275 1340 1348
refl 1244
law 1350
subst 1304 1243 1275 1349 1351
subst 1274 1276 1270 1303 1352
subst 1273 1244 1270 1353 1351
+ 899 124
+ 1355 1038
+ 1277 261
+ 1357 1278
= 1358 1
+ 1357 1
= 1360 1293
* 17 1221
+ 1362 5
+ 1363 1
+ 1362 8
= 1364 1365
all 1366
spec 23 899 406
spec 1367 124 1368
spec 1361 1038 1369
subst 1359 1283 1270 1291 1370
+ 1355 1068
+ 1357 1257
= 1373 1360
refl 1372
law 1375
subst 1374 1068 1038 1319 1376
= 1267 1323
= 1266 1
+ 124 899
spec 1028 899 1029
= 1266 1026
refl 828
law 1383
subst 1382 682 899 1325 1384
subst 1379 1380 1355 1381 1385
refl 1265
law 1387
subst 1378 828 1355 1386 1388
subst 1268 1372 1356 1377 1389
subst 1268 1356 1270 1371 1390
subst 1268 1270 1244 1354 1391
= 1263 1323
refl 1261
law 1394
subst 1393 827 828 406 1395
subst 1264 1265 1244 1392 1396
+ 1038 261
+ 908 1398
= 1 1263
+ 908 261
+ 1401 1038
* 17 836
+ 1403 475
+ 1404 1278
= 1405 1
+ 261 1038
+ 908 1407
+ 475 1278
+ 1403 1409
+ 1403 1
= 1410 1411
+ 1 475
= 1296 1413
spec 15 261 406
spec 1414 1038 1415
refl 1408
law 1417
subst 1412 1407 1398 1416 1418
+ 1404 1
+ 1403 1296
= 1420 1421
* 109 1221
+ 1423 5
+ 1424 1
+ 1423 8
= 1425 1426
all 1427
spec 23 908 406
spec 1428 261 1429
spec 1422 1038 1430
subst 1406 1408 1399 1419 1431
+ 1401 1068
+ 1404 1257
= 1434 1420
refl 1433
law 1436
subst 1435 1068 1038 1319 1437
= 1262 1
+ 261 908
spec 1414 908 1415
= 1262 1296
spec 1317 5 1318
refl 827
law 1444
subst 1442 680 908 1443 1445
subst 1439 1440 1401 1441 1446
subst 1393 827 1401 1447 1395
subst 1264 1433 1402 1438 1448
subst 1264 1402 1399 1432 1449
subst 1400 1261 1399 1450 1395
+ 1398 908
+ 1278 475
+ 1453 1403
= 1454 1
+ 1038 1401
+ 1278 1411
+ 1278 1
+ 1403 1458
= 1457 1459
* 124 1221
+ 1461 8
+ 1461 1
+ 5 1463
= 1462 1464
all 1465
spec 34 1038 406
spec 1466 908 1467
spec 1460 261 1468
+ 1038 1440
+ 475 1403
+ 1278 1471
= 1472 1458
refl 1470
law 1474
subst 1473 1440 1401 1441 1475
+ 1453 1
+ 1278 1296
= 1477 1478
+ 1461 5
+ 1480 1
= 1481 1462
all 1482
spec 23 1038 406
spec 1483 261 1484
spec 1479 908 1485
subst 1455 1470 1456 1476 1486
subst 1455 1456 1399 1469 1487
+ 1398 680
+ 1453 1252
= 1490 1477
refl 1489
law 1492
subst 1491 680 908 1443 1493
+ 1 1252
= 1259 1495
= 1258 1
= 1258 1296
refl 1255
law 1499
subst 1498 1068 1038 1319 1500
subst 1497 1407 1398 1416 1501
refl 1256
law 1503
subst 1496 1255 1398 1502 1504
subst 1260 1489 1452 1494 1505
subst 1260 1452 1399 1488 1506
subst 1260 1399 1261 1451 1507
subst 1260 1261 1244 1397 1508
= 1253 1495
refl 1249
law 1511
subst 1510 1248 1255 406 1512
subst 1254 1256 1244 1509 1513
+ 950 475
+ 908 1515
= 1 1253
+ 1515 908
* 124 836
+ 1519 679
+ 1520 1403
= 1521 1
+ 908 475
+ 950 1523
+ 1519 1411
+ 1519 1
+ 1403 1526
= 1525 1527
* 261 1221
+ 1529 8
+ 1529 1
+ 5 1531
= 1530 1532
all 1533
spec 34 950 406
spec 1534 908 1535
spec 1528 475 1536
+ 475 908
+ 950 1538
+ 679 1403
+ 1519 1540
= 1541 1526
+ 679 1
+ 1 679
= 1543 1544
spec 15 475 406
spec 1545 908 1546
refl 1539
law 1548
subst 1542 1538 1523 1547 1549
+ 1520 1
+ 1519 1543
= 1551 1552
+ 1529 5
+ 1554 1
= 1555 1530
all 1556
spec 23 950 406
spec 1557 475 1558
spec 1553 908 1559
subst 1522 1539 1524 1550 1560
subst 1522 1524 1516 1537 1561
+ 1515 680
+ 1520 1252
= 1564 1551
refl 1563
law 1566
subst 1565 680 908 1443 1567
= 1251 1
+ 475 950
spec 1545 950 1546
= 1251 1543
spec 1317 109 1318
refl 1248
law 1574
subst 1572 866 950 1573 1575
subst 1569 1570 1515 1571 1576
subst 1510 1248 1515 1577 1512
subst 1254 1563 1518 1568 1578
subst 1254 1518 1516 1562 1579
subst 1517 1249 1516 1580 1512
+ 908 950
+ 475 1582
+ 1403 1519
+ 679 1584
= 1585 1
+ 908 1570
+ 679 1519
+ 1403 1588
= 1589 1411
refl 1587
law 1591
subst 1590 1570 1515 1571 1592
+ 679 1411
+ 1403 1543
= 1594 1595
+ 836 8
+ 836 1
+ 5 1598
= 1597 1599
all 1600
spec 34 475 406
spec 1601 908 1602
spec 1596 950 1603
subst 1586 1587 1516 1593 1604
= 1235 1543
= 1234 1
* 679 1307
+ 17 124
* 836 1609
= 1610 1
+ 680 866
+ 1252 1250
= 1613 1
+ 908 866
+ 1403 1250
= 1616 1411
refl 1615
law 1618
subst 1617 866 950 1573 1619
+ 1 1250
= 1613 1621
refl 1612
law 1623
subst 1622 680 908 1443 1624
subst 1614 1615 1582 1620 1625
* 836 25
+ 1252 839
= 1627 1628
spec 1336 5 1337
spec 1629 109 1630
subst 1611 1612 1582 1626 1631
= 1234 839
spec 887 5 888
refl 1241
law 1635
subst 1633 143 1307 1634 1636
subst 1607 1608 1582 1632 1637
refl 1242
law 1639
subst 1606 1241 1582 1638 1640
subst 1247 1583 1516 1605 1641
subst 1247 1516 1249 1581 1642
subst 1247 1249 1244 1514 1643
mp 1245 1246 1644
intro 1645
mp 1239 1240 1646
intro 1647
mp 1232 406 1648
intro 1649
gen 1650
mp 831 406 1651
intro 1652
dne 1653
mp 1220 406 1654
intro 1655
gen 1656
mp 834 406 1657
intro 1658
dne 1659
mp 1212 406 1660
intro 1661
gen 1662
mp 268 406 1663
intro 1664
dne 1665
mp 1204 406 1666
intro 1667
gen 1668
mp 271 406 1669
intro 1670
dne 1671
intro 1672
intro 1673
gen 1674
gen 1675
gen 1676
gen 1677
mp 294 1197 1678
intro 1679
+ 109 130
= 297 1681
imp 1682 86
all 1683
imp 1684 86
= 297 130
imp 1686 86
all 1687
imp 1688 86
= 264 5
imp 1690 86
all 1691
imp 1692 86
+ 124 5
= 264 1694
imp 1695 86
all 1696
imp 1697 86
= 264 124
imp 1699 86
all 1700
imp 1701 86
imp 1698 1702
imp 1693 1703
= 478 5
imp 1705 86
all 1706
imp 1707 86
= 478 18
imp 1709 86
all 1710
imp 1711 86
= 478 17
imp 1713 86
all 1714
imp 1715 86
imp 1712 1716
imp 1708 1717
all 1718
spec 243 109 406
spec 1719 17 1720
spec 1704 132 1721
= 132 132
spec 1687 5 406
refl 132
law 1725
mp 1723 1724 1726
intro 1727
mp 1689 1722 1728
= 222 245
spec 1683 1 406
= 295 1
= 1 1681
refl 245
law 1734
subst 1733 245 246 406 1735
+ 0 295
= 1 1737
= 1737 1
+ 0 779
spec 3 779 406
= 1737 2
* 1 124
= 297 1743
spec 63 109 406
spec 1744 1 1745
refl 246
law 1747
subst 1742 222 779 1746 1748
subst 1739 1740 779 1741 1749
subst 1738 246 779 1750 1748
subst 1732 779 246 1751 1746
subst 1732 246 245 1736 1752
mp 1730 1731 1753
intro 1754
mp 1685 1729 1755
mp 322 406 1756
intro 1757
gen 1758
mp 249 406 1759
intro 1760
dne 1761
mp 226 406 1762
intro 1763
gen 1764
mp 252 406 1765
intro 1766
dne 1767
intro 1768
gen 1769
gen 1770
mp 260 1680 1771
intro 1772
= 222 438
imp 1774 86
all 1775
imp 1776 86
= 297 17
imp 1778 86
all 1779
imp 1780 86
= 297 18
imp 1782 86
all 1783
imp 1784 86
= 297 5
imp 1786 86
all 1787
imp 1788 86
imp 1785 1789
imp 1781 1790
= 264 17
imp 1792 86
all 1793
imp 1794 86
= 264 18
imp 1796 86
all 1797
imp 1798 86
imp 1799 1693
imp 1795 1800
all 1801
spec 238 17 406
spec 1802 1 1803
spec 1791 5 1804
mp 234 1805 406
subst 1789 8 13 451 406
mp 1777 1806 1807
intro 1808
intro 1809
gen 1810
gen 1811
gen 1812
mp 244 1773 1813
intro 1814
= 297 359
imp 1816 86
all 1817
= 264 109
imp 1819 86
all 1820
imp 1821 86
+ 369 1
= 1823 124
imp 1824 86
all 1825
imp 1826 86
= 17 0
= 1 109
refl 17
law 1830
subst 1829 17 0 406 1831
spec 89 124 406
subst 1708 0 17 1832 1833
intro 1834
= 110 0
imp 1836 86
all 1837
imp 1838 86
spec 220 17 406
+ 109 124
+ 1841 1
+ 0 124
= 1842 1843
imp 1844 86
all 1845
imp 1846 86
+ 1694 1
+ 0 5
= 1848 1849
imp 1850 86
all 1851
imp 1852 86
= 125 0
imp 1854 86
all 1855
imp 1856 86
imp 1853 1857
+ 261 5
+ 1859 1
= 1860 18
imp 1861 86
all 1862
imp 1863 86
= 1026 17
imp 1865 86
all 1866
imp 1867 86
imp 1864 1868
all 1869
spec 151 17 406
spec 1870 0 1871
spec 1858 109 1872
= 1823 1843
imp 1874 86
all 1875
imp 1876 86
= 1842 369
imp 1878 86
all 1879
imp 1880 86
+ 124 261
+ 1882 1
+ 261 124
= 1883 1884
imp 1885 86
all 1886
imp 1887 86
+ 1884 1
= 1889 5
imp 1890 86
all 1891
imp 1892 86
= 1883 5
imp 1894 86
all 1895
imp 1896 86
imp 1893 1897
imp 1888 1898
+ 0 109
+ 261 475
+ 1901 1
= 1902 17
imp 1903 86
all 1904
imp 1905 86
= 1902 5
imp 1907 86
all 1908
imp 1909 86
imp 105 1910
imp 1906 1911
all 1912
+ 17 109
spec 122 1914 406
spec 1913 359 1915
spec 1899 1900 1916
= 1914 359
= 1841 1
imp 1919 1897
spec 107 1914 406
spec 1920 359 1921
= 1 369
spec 887 17 888
refl 359
law 1925
subst 1923 359 1914 1924 1926
mp 1918 1922 1927
mp 1881 1917 1928
= 125 1843
imp 1930 86
all 1931
imp 1932 86
= 1889 261
imp 1934 86
all 1935
imp 1936 86
= 1026 5
imp 1938 86
all 1939
imp 1940 86
imp 1941 1893
imp 1937 1942
+ 475 261
+ 1944 1
= 1945 17
imp 1946 86
all 1947
imp 1948 86
= 1945 5
imp 1950 86
all 1951
imp 1952 86
imp 105 1953
imp 1949 1954
all 1955
spec 122 359 406
spec 1956 109 1957
spec 1943 1900 1958
mp 1827 1959 406
= 109 1900
= 124 1
imp 1962 1941
spec 107 109 406
spec 1963 1900 1964
= 1 1843
spec 3 109 406
refl 1900
law 1968
subst 1966 1900 109 1967 1969
mp 1961 1965 1970
mp 1933 1960 1971
mp 1877 1929 1972
mp 1847 1873 1973
mp 1839 1840 1974
mp 1828 1835 1975
intro 1976
+ 262 1
= 1978 124
imp 1979 86
all 1980
imp 1981 86
= 1823 262
imp 1983 86
all 1984
imp 1985 86
= 1889 863
imp 1987 86
all 1988
imp 1989 86
+ 863 1
= 1991 5
imp 1992 86
all 1993
imp 1994 86
imp 1995 1893
imp 1990 1996
spec 1956 297 1957
spec 1997 109 1998
= 359 297
= 369 1
imp 2001 1893
spec 107 359 406
spec 2002 297 2003
= 1 262
refl 297
law 2006
subst 2005 297 359 406 2007
mp 2000 2004 2008
mp 1986 1999 2009
+ 1170 1
= 2011 124
imp 2012 86
all 2013
imp 2014 86
= 1978 1170
imp 2016 86
all 2017
imp 2018 86
* 475 109
= 1991 2020
imp 2021 86
all 2022
imp 2023 86
+ 2020 1
= 2025 5
imp 2026 86
all 2027
imp 2028 86
imp 2029 1995
imp 2024 2030
+ 866 1
= 2032 17
imp 2033 86
all 2034
imp 2035 86
= 2032 5
imp 2037 86
all 2038
imp 2039 86
imp 105 2040
imp 2036 2041
all 2042
spec 122 297 406
spec 2043 295 2044
spec 2031 109 2045
= 1026 261
imp 2047 86
all 2048
imp 2049 86
= 1296 475
imp 2051 86
all 2052
imp 2053 86
= 1991 476
imp 2055 86
all 2056
imp 2057 86
imp 105 2058
imp 2054 2059
= 1543 679
imp 2061 86
all 2062
imp 2063 86
+ 1068 1
= 2065 680
imp 2066 86
all 2067
imp 2068 86
imp 105 2069
imp 2064 2070
all 2071
= 1598 109
imp 2073 86
all 2074
imp 2075 86
+ 1252 1
= 2077 132
imp 2078 86
all 2079
imp 2080 86
imp 105 2081
imp 2076 2082
all 2083
all 2084
spec 141 124 406
spec 2085 124 2086
spec 2072 1 2087
spec 2060 5 2088
spec 94 124 406
mp 2050 2089 2090
imp 118 86
= 8 109
imp 2093 86
all 2094
imp 2095 86
imp 2092 2096
spec 183 5 406
spec 2097 1 2098
mp 177 2099 406
mp 181 2091 2100
mp 2019 2046 2101
= 295 109
= 1170 1
imp 2104 2029
spec 107 295 406
spec 2105 109 2106
mp 2103 2107 406
mp 2015 2102 2108
mp 1982 2010 2109
mp 1827 1977 2110
mp 1822 406 2111
intro 2112
= 478 124
imp 2114 86
all 2115
imp 2116 86
spec 2115 1 406
= 521 369
+ 1 476
= 2120 886
= 476 124
imp 2121 2122
+ 1 1068
= 2124 13
= 1068 5
imp 2125 2126
all 2127
spec 46 264 406
spec 2128 109 2129
spec 2123 124 2130
= 699 1
+ 1170 264
+ 2020 476
= 2134 1
* 261 25
* 475 143
= 2137 1
= 2137 478
refl 2136
law 2140
subst 2139 25 5 406 2141
subst 2138 262 369 406 2142
= 1 2137
* 475 110
+ 2020 478
= 2145 2146
* 679 8
+ 680 682
= 2148 2149
all 2150
spec 71 261 406
spec 2151 17 2152
spec 2147 1 2153
subst 2144 2136 2133 2154 2141
subst 2135 2136 369 2143 2155
= 699 2120
= 1 2020
refl 1170
law 2159
subst 2158 1170 124 406 2160
refl 521
law 2162
subst 2157 124 1170 2161 2163
subst 2132 2133 369 2156 2164
mp 2119 2131 2165
mp 1819 2118 2166
intro 2167
mp 2117 406 2168
intro 2169
gen 2170
mp 104 406 2171
intro 2172
dne 2173
mp 1822 406 2174
intro 2175
mp 177 2113 2176
intro 2177
dne 2178
mp 1822 406 2179
intro 2180
gen 2181
mp 1818 406 2182
intro 2183
dne 2184
mp 1781 406 2185
intro 2186
gen 2187
mp 225 406 2188
intro 2189
dne 2190
intro 2191
intro 2192
gen 2193
gen 2194
gen 2195
mp 239 1815 2196
intro 2197
spec 196 1 406
spec 195 0 2199
mp 219 2200 406
spec 99 1 406
mp 99 2201 2202
intro 2203
gen 2204
mp 221 2198 2205
intro 2206
spec 346 1 406
mp 201 2208 406
mp 205 2209 406
intro 2210
intro 2211
gen 2212
intro 2213
gen 2214
gen 2215
mp 215 2207 2216
intro 2217
= 154 17
imp 2219 86
all 2220
imp 2221 86
spec 166 5 406
s 109
+ 2224 1
= 2225 17
imp 2226 86
all 2227
imp 2228 86
= 2225 5
imp 2230 86
all 2231
imp 2232 86
imp 105 2233
imp 2229 2234
s 124
+ 2236 1
= 2237 17
imp 2238 86
all 2239
imp 2240 86
= 2237 5
imp 2242 86
all 2243
imp 2244 86
imp 105 2245
imp 2241 2246
all 2247
spec 122 6 406
spec 2248 1 2249
spec 2235 5 2250
imp 770 86
imp 2252 2233
imp 118 2253
spec 192 5 406
spec 2254 1 2255
mp 105 2256 406
mp 185 2257 406
mp 189 2251 2258
mp 181 2259 406
mp 2222 2223 2260
intro 2261
dne 2262
intro 2263
intro 2264
gen 2265
gen 2266
mp 197 2218 2267
intro 2268
spec 175 1 406
mp 169 2270 406
= 2237 109
imp 2272 86
all 2273
imp 2274 86
spec 2273 1 406
+ 2236 5
= 2277 1
= 1 1233
refl 143
law 2280
subst 2279 143 17 406 2281
subst 1829 17 143 2282 1831
= 2277 125
= 1 17
refl 5
law 2286
subst 2285 5 170 406 2287
+ 51 1342
+ 109 170
+ 124 6
= 1 2291
= 2291 1
+ 51 1
+ 109 2294
+ 51 5
+ 124 2296
= 2297 1
+ 51 110
+ 51 1694
= 2300 2294
spec 887 1 888
refl 2299
law 2303
subst 2301 110 1342 2302 2304
+ 124 2294
+ 51 125
= 2306 2307
+ 261 8
+ 5 1026
= 2309 2310
all 2311
spec 34 109 406
spec 2312 51 2313
spec 2308 1 2314
subst 2298 2299 2289 2305 2315
= 2291 125
= 6 1
+ 1 51
spec 15 1 406
spec 14 51 2320
+ 5 51
= 1 2322
= 2322 1
+ 1 0
s 2325
s 794
= 2327 170
add0 1
law 2329
refl 2326
law 2331
subst 2328 2325 1 2330 2332
addS 1 0
law 2334
subst 2324 2326 170 2333 2335
refl 2319
law 2337
subst 2323 2319 170 2336 2338
subst 2318 2319 2294 2321 2339
refl 2290
law 2341
subst 2317 170 2294 2340 2342
subst 2293 2295 2289 2316 2343
subst 2292 2290 2289 2344 2342
+ 51 109
+ 2346 1
+ 51 124
+ 2348 5
= 2349 1
+ 2348 1
= 2351 2307
+ 2296 1
+ 51 8
= 2353 2354
all 2355
spec 23 51 406
spec 2356 109 2357
spec 2352 1 2358
subst 2350 2299 2289 2305 2359
= 2277 13
= 2236 1
+ 109 51
spec 887 51 888
+ 124 51
= 1 2365
= 2365 1
+ 109 0
s 2368
+ 124 0
s 2370
= 2371 170
add0 109
law 2373
refl 2369
law 2375
subst 2372 2368 109 2374 2376
addS 109 0
law 2378
subst 2367 2369 2224 2377 2379
refl 2363
law 2381
subst 2366 2363 2224 2380 2382
subst 2362 2363 2346 2364 2383
refl 2225
law 2385
subst 2361 2224 2346 2384 2386
subst 2278 2347 2289 2360 2387
subst 2278 2289 2290 2345 2388
subst 2284 170 5 2288 2389
subst 2278 143 17 2283 2390
mp 2226 2276 2391
intro 2392
mp 2275 406 2393
intro 2394
gen 2395
mp 173 2271 2396
intro 2397
dne 2398
mp 2229 406 2399
intro 2400
= 109 1
= 109 110
= 1 5
refl 1
law 2405
subst 2404 1 0 406 2406
= 1 2368
+ 17 0
add0 17
law 2410
refl 2409
law 2412
subst 2408 2409 17 2411 2413
subst 2403 0 1 2407 2414
subst 2402 25 5 406 2415
mp 37 406 2416
intro 2417
dne 2418
mp 2229 406 2419
intro 2420
mp 169 2401 2421
intro 2422
dne 2423
mp 2229 406 2424
intro 2425
gen 2426
mp 104 406 2427
intro 2428
dne 2429
intro 2430
intro 2431
gen 2432
gen 2433
mp 193 2269 2434
intro 2435
imp 189 86
= 8 153
imp 2438 86
all 2439
imp 2440 86
imp 2437 2441
all 2442
imp 183 2443
all 2444
imp 99 86
imp 2446 219
all 2447
ind 183
mp 99 406 2202
intro 2450
dne 2451
intro 2452
gen 2453
mp 2448 2449 2454
= 25 2224
imp 2456 86
all 2457
imp 2458 86
= 8 2236
imp 2460 86
all 2461
imp 2462 86
spec 160 1 406
spec 159 17 2464
= 125 5
imp 2466 86
all 2467
imp 2468 86
imp 2469 86
= 8 124
imp 2471 86
all 2472
imp 2473 86
imp 2470 2474
spec 2475 1 406
= 2237 6
imp 2477 86
all 2478
imp 2479 86
imp 2469 2480
spec 160 17 406
spec 2481 1 2482
mp 118 2483 406
subst 2245 170 5 2288 2484
mp 2229 406 2485
intro 2486
mp 2092 2476 2487
mp 2096 2465 2488
subst 2463 170 5 2288 2489
mp 2459 406 2490
intro 2491
gen 2492
mp 173 2271 2493
intro 2494
dne 2495
mp 2441 406 2496
intro 2497
= 8 2224
imp 2499 86
all 2500
imp 2501 86
spec 99 6 406
subst 2502 0 1 2407 2503
mp 2441 406 2504
intro 2505
mp 169 2498 2506
intro 2507
dne 2508
intro 2509
gen 2510
intro 2511
gen 2512
mp 2445 2455 2513
mp 184 2436 2514
intro 2515
= 170 0
imp 2517 86
= 6 170
imp 2519 86
all 2520
imp 2521 86
imp 2518 2522
imp 175 2523
all 2524
= 0 0
imp 2526 86
= 0 170
imp 2528 86
all 2529
imp 2530 86
imp 2527 2531
ind 175
refl 0
law 2534
mp 2526 406 2535
intro 2536
dne 2537
intro 2538
mp 2532 2533 2539
= 170 170
spec 2520 1 406
refl 170
law 2543
mp 2541 2542 2544
intro 2545
intro 2546
intro 2547
gen 2548
mp 2525 2540 2549
mp 176 2516 2550
intro 2551
nz 1
law 2553
+ 5 170
= 2555 794
+ 1 6
= 2557 2325
= 6 0
imp 2558 2559
+ 1 153
= 2561 13
= 153 5
imp 2562 2563
all 2564
spec 46 170 406
spec 2565 0 2566
spec 2560 5 2567
+ 17 6
= 2569 1
+ 153 5
= 2571 1
= 1 2409
refl 794
law 2574
subst 2573 794 5 796 2575
subst 2572 5 794 2576 406
+ 51 13
= 1 2571
+ 51 17
+ 2580 5
= 2581 1
+ 51 18
= 2583 2294
refl 2354
law 2585
subst 2584 8 13 451 2586
+ 2580 1
+ 51 25
= 2588 2589
spec 2356 5 2357
spec 2590 1 2591
subst 2582 2354 2578 2587 2592
= 2571 13
= 153 1
spec 449 51 450
+ 17 51
= 1 2597
= 2597 1
s 2409
= 2600 170
refl 2327
law 2602
subst 2601 794 5 796 2603
addS 5 0
law 2605
subst 2599 2327 6 2604 2606
refl 2322
law 2608
subst 2598 2322 6 2607 2609
subst 2595 2322 2296 2596 2610
refl 7
law 2612
subst 2594 6 2296 2611 2613
subst 2572 2353 2578 2593 2614
subst 2579 7 2578 2615 2613
+ 5 2294
+ 17 2296
= 2618 1
+ 17 2294
= 2620 2589
+ 109 8
+ 5 110
= 2622 2623
all 2624
spec 34 5 406
spec 2625 51 2626
spec 2621 1 2627
subst 2619 2354 2578 2587 2628
= 2569 25
refl 2555
law 2631
subst 2630 170 2294 2340 2632
subst 2570 2617 2578 2629 2633
subst 2570 2578 7 2616 2634
subst 2570 7 794 2577 2635
mp 2556 2568 2636
mp 2517 2554 2637
mp 86 406 2638
intro 2639
gen 2640
mp 164 406 2641
intro 2642
dne 2643
intro 2644
gen 2645
mp 167 2552 2646
intro 2647
= 2225 153
imp 2649 86
all 2650
imp 2651 86
spec 2650 1 406
+ 2224 5
= 2654 170
= 1 143
refl 25
law 2657
subst 2656 25 5 406 2658
subst 2285 5 25 2659 2287
= 2654 1
+ 51 42
s 25
s 143
= 1 2664
= 2664 1
+ 42 51
+ 1307 51
= 2668 1
+ 1 2580
= 2617 2354
spec 34 1 406
spec 33 51 2672
spec 2671 17 2673
+ 1 2597
+ 5 2363
= 2676 8
spec 1343 51 1344
refl 2675
law 2679
subst 2677 2597 2580 2678 2680
+ 1307 1
= 2682 2623
spec 23 1 406
spec 22 17 2684
spec 2683 51 2685
subst 2669 2675 2670 2681 2686
subst 2669 2670 2662 2674 2687
s 42
= 1 2668
+ 42 0
s 2691
+ 1307 0
s 2693
= 2694 170
add0 42
law 2696
refl 2692
law 2698
subst 2695 2691 42 2697 2699
addS 42 0
law 2701
subst 2669 2692 2689 2700 2702
refl 2667
law 2704
subst 2690 2667 2689 2703 2705
= 2664 170
refl 2663
law 2708
subst 2707 25 42 1345 2709
subst 2666 2689 2667 2706 2710
subst 2666 2667 2662 2688 2711
subst 2665 2663 2662 2712 2709
+ 2346 5
= 2714 1
+ 51 143
= 2716 2294
refl 2589
law 2718
subst 2717 25 42 1345 2719
= 2347 2299
spec 2356 17 2357
spec 2721 1 2722
subst 2715 2589 2662 2720 2723
= 2654 13
= 2224 1
= 1 2363
= 2363 1
= 2369 170
refl 2600
law 2730
subst 2729 2409 17 2411 2731
addS 17 0
law 2733
subst 2728 2600 153 2732 2734
refl 2597
law 2736
subst 2727 2597 153 2735 2737
subst 2726 2597 2580 2678 2738
refl 154
law 2740
subst 2725 153 2580 2739 2741
subst 2661 2588 2662 2724 2742
subst 2661 2662 2663 2713 2743
subst 2655 25 5 2660 2744
mp 155 2653 2745
intro 2746
mp 2652 406 2747
intro 2748
gen 2749
mp 104 406 2750
intro 2751
dne 2752
intro 2753
gen 2754
gen 2755
mp 161 2648 2756
intro 2757
spec 127 1 406
+ 110 5
= 2760 18
= 1848 110
= 1694 109
imp 2762 2763
+ 261 17
+ 2765 1
= 2766 8
= 2765 5
imp 2767 2768
all 2769
spec 40 110 406
spec 2770 17 2771
spec 2764 5 2772
+ 1694 17
= 2774 1
+ 1 1307
+ 1233 5
= 1 2777
= 2777 1
+ 1609 5
= 2780 1
+ 5 1342
spec 2625 1 2626
spec 32 109 2783
+ 17 1694
= 2785 25
refl 2623
law 2787
subst 2786 110 1342 2302 2788
+ 1609 1
+ 17 125
= 2790 2791
= 144 2622
all 2793
spec 23 5 406
spec 2794 109 2795
spec 2792 1 2796
subst 2781 2623 2782 2789 2797
subst 2781 2782 2776 2784 2798
= 2777 13
refl 144
law 2801
subst 2800 143 1307 1634 2802
subst 2779 2682 2776 2799 2803
subst 2778 144 2776 2804 2802
+ 1342 5
+ 5 124
+ 2807 17
= 2808 1
+ 1 143
+ 5 1233
= 2811 8
refl 2810
law 2813
subst 2812 143 1307 1634 2814
+ 2807 1
+ 5 125
= 2816 2817
spec 22 109 2684
spec 2818 5 2819
subst 2809 2810 2776 2815 2820
= 2774 42
refl 2760
law 2823
subst 2822 110 1342 2302 2824
subst 2775 2806 2776 2821 2825
subst 2775 2776 144 2805 2826
subst 2775 144 18 406 2827
mp 2761 2773 2828
mp 111 2759 2829
intro 2830
mp 129 406 2831
intro 2832
gen 2833
mp 147 406 2834
intro 2835
dne 2836
intro 2837
gen 2838
gen 2839
gen 2840
mp 152 2758 2841
intro 2842
* 261 109
+ 2844 1
= 2845 130
imp 2846 86
all 2847
imp 2848 86
* 475 124
+ 2850 1
= 2851 2844
imp 2852 86
all 2853
imp 2854 86
+ 893 297
+ 2844 2856
= 2857 130
spec 2853 2856 406
* 17 124
+ 2860 61
+ 2850 2861
= 2862 779
= 1 261
+ 475 17
= 1 2865
refl 1859
law 2867
subst 2866 1859 124 406 2868
refl 124
law 2870
subst 2864 124 1859 2869 2871
* 2865 5
+ 2860 2873
+ 2850 2874
* 2865 1
= 2875 2876
= 1 1694
refl 110
law 2879
subst 2878 110 17 406 2880
subst 1829 17 110 2881 1831
= 2875 1
* 1 261
* 109 261
+ 893 2885
+ 2884 2886
+ 61 2887
* 1859 110
* 2865 1694
= 1 2890
= 2890 1
+ 5 261
* 2893 1342
+ 17 475
* 2895 2807
= 2896 1
+ 61 893
+ 2884 2885
+ 2898 2899
+ 1041 2860
* 124 475
+ 1036 2902
+ 2901 2903
= 2904 1
+ 893 2899
+ 61 2906
+ 2860 2903
+ 1041 2908
+ 1041 1
= 2909 2910
+ 1036 1
+ 2860 2912
+ 2860 1
+ 1036 2914
= 2913 2915
+ 2885 8
+ 2885 1
+ 5 2918
= 2917 2919
all 2920
spec 34 893 406
spec 2921 2884 2922
spec 2916 2885 2923
refl 2907
law 2925
subst 2911 2906 2887 2924 2926
+ 2901 1
+ 1041 2914
= 2928 2929
+ 1043 5
+ 2931 1
+ 1043 8
= 2932 2933
all 2934
spec 23 61 406
spec 2935 893 2936
spec 2930 2899 2937
subst 2905 2907 2888 2927 2938
* 5 1342
* 261 1342
+ 2940 2941
* 17 2807
* 475 2807
+ 2943 2944
= 2945 1
+ 2898 2941
+ 2901 2944
= 2948 2928
= 2944 1
+ 264 2844
+ 476 2850
= 2952 1
+ 2884 2844
+ 1036 2850
= 2955 2912
= 478 906
spec 63 261 406
spec 2957 109 2958
refl 2954
law 2960
subst 2956 2844 2885 2959 2961
+ 1 2850
= 2952 2963
spec 2957 1 2958
refl 2951
law 2966
subst 2964 264 2884 2965 2967
subst 2953 2954 2899 2962 2968
* 475 8
+ 476 478
= 2970 2971
spec 2151 1 2152
spec 2972 109 2973
subst 2950 2951 2899 2969 2974
refl 2947
law 2976
subst 2949 2941 2899 2975 2977
+ 1 2944
= 2945 2979
= 2943 1
+ 56 893
+ 66 2860
+ 1 2860
= 2983 2984
= 67 772
spec 63 5 406
spec 2986 1 2987
refl 2982
law 2989
subst 2985 56 61 2988 2990
* 109 8
+ 132 222
= 2992 2993
all 2994
spec 71 5 406
spec 2995 1 2996
spec 69 109 2997
subst 2981 2982 2898 2991 2998
refl 2942
law 3000
subst 2980 2940 2898 2999 3001
subst 2946 2947 2900 2978 3002
* 2895 1
+ 67 478
= 3004 3005
* 143 1
+ 222 56
= 3007 3008
all 3009
spec 77 5 406
spec 3010 261 3011
spec 3006 1342 3012
subst 2897 2942 2900 3003 3013
subst 2897 2900 2888 2939 3014
* 2893 110
* 2895 1694
= 3017 3004
refl 3016
law 3019
subst 3018 110 1342 2302 3020
* 1 1694
= 2890 3022
spec 1414 5 1415
refl 2889
law 3025
subst 3023 1859 2893 3024 3026
subst 2892 3016 2894 3021 3027
subst 2892 2894 2888 3015 3028
subst 2891 2889 2888 3029 3026
+ 2884 893
+ 61 3031
+ 2885 3032
+ 1036 2860
+ 1041 3034
+ 2902 3035
= 3036 1
+ 2885 3031
+ 61 3038
+ 2902 3034
+ 1041 3040
= 3041 2910
= 3040 1
+ 2885 893
+ 2884 3044
+ 2902 2860
+ 1036 3046
= 3047 2912
+ 2902 1
+ 1 2902
= 3049 3050
spec 15 2885 406
spec 3051 893 3052
refl 3045
law 3054
subst 3048 3044 2886 3053 3055
+ 2902 2912
+ 1036 3049
= 3057 3058
* 261 679
+ 3060 8
+ 3060 1
+ 5 3062
= 3061 3063
all 3064
spec 34 2885 406
spec 3065 2884 3066
spec 3059 893 3067
subst 3043 3045 2887 3056 3068
refl 3039
law 3070
subst 3042 3038 2887 3069 3071
+ 2902 2910
+ 1041 3049
= 3073 3074
spec 3065 61 3066
spec 3075 3031 3076
subst 3037 3039 2888 3072 3077
* 1859 1
+ 893 3079
+ 2885 3080
+ 2902 2874
= 3082 3049
= 2874 1
+ 61 2884
+ 893 3085
+ 1041 1036
+ 2860 3087
= 3088 1
+ 893 2884
+ 61 3090
+ 2860 1036
+ 1041 3092
= 3093 2910
= 2914 2984
spec 15 893 406
spec 3095 2884 3096
refl 3091
law 3098
subst 3094 3090 3031 3097 3099
+ 2860 2910
= 3101 2929
spec 2921 61 2922
spec 3102 2884 3103
subst 3089 3091 3032 3100 3104
= 2874 2914
= 2873 1
* 2893 1
* 2895 5
= 3109 1
+ 56 264
+ 66 476
= 3112 1
+ 61 264
+ 1041 476
= 3115 2910
refl 3114
law 3117
subst 3116 264 2884 2965 3118
= 3112 2120
refl 3111
law 3121
subst 3120 56 61 2988 3122
subst 3113 3114 3085 3119 3123
spec 3006 1 3012
subst 3110 3111 3085 3124 3125
= 2873 61
refl 3079
law 3128
subst 3127 1859 2893 3024 3129
subst 3107 3108 3085 3126 3130
refl 3080
law 3132
subst 3106 3079 3085 3131 3133
subst 3084 3086 3032 3105 3134
refl 3081
law 3136
subst 3083 3080 3032 3135 3137
+ 1 2874
= 2875 3139
+ 2844 3080
refl 3141
law 3142
subst 3140 2844 2885 2959 3143
subst 2883 3081 3033 3138 3144
subst 2883 3033 2888 3078 3145
subst 2883 2888 2889 3030 3146
subst 2877 110 17 2882 3147
subst 2863 1859 124 2872 3148
mp 2858 2859 3149
intro 3150
mp 2855 406 3151
intro 3152
gen 3153
mp 113 406 3154
intro 3155
dne 3156
mp 2849 406 3157
intro 3158
gen 3159
mp 128 406 3160
intro 3161
dne 3162
intro 3163
intro 3164
gen 3165
gen 3166
gen 3167
gen 3168
mp 142 2843 3169
intro 3170
= 125 17
imp 3172 86
all 3173
imp 3174 86
= 1026 109
imp 3176 86
all 3177
imp 3178 86
+ 124 8
= 3180 17
spec 3177 8 406
+ 261 18
= 3183 1
= 3183 13
= 1 124
= 1 2765
refl 1694
law 3188
subst 3187 1694 109 406 3189
refl 109
law 3191
subst 3186 109 1694 3190 3192
+ 1 2807
+ 2765 5
= 1 3195
= 3195 1
+ 17 261
+ 3198 5
= 3199 1
+ 5 886
spec 32 124 2783
+ 17 1859
= 3203 25
spec 1028 1 1029
refl 2817
law 3206
subst 3204 125 886 3205 3207
+ 3198 1
+ 17 1026
= 3209 3210
spec 2794 124 2795
spec 3211 1 3212
subst 3200 2817 3201 3208 3213
subst 3200 3201 3194 3202 3214
= 3195 13
spec 1028 5 1029
refl 1848
law 3218
subst 3216 1694 2807 3217 3219
subst 3197 2816 3194 3215 3220
subst 3196 1848 3194 3221 3219
+ 124 13
+ 261 438
= 3224 1
+ 1 1694
+ 5 2765
= 3227 8
refl 3226
law 3229
subst 3228 1694 2807 3217 3230
spec 1299 1 1300
spec 2311 5 3232
subst 3225 3226 3194 3231 3233
= 3183 1026
refl 3180
law 3236
subst 3235 8 13 451 3237
subst 3184 3223 3194 3234 3238
subst 3184 3194 1848 3222 3239
subst 3185 1694 109 3193 3240
subst 3184 110 17 2882 3241
mp 3181 3182 3242
intro 3243
mp 3179 406 3244
intro 3245
gen 3246
mp 113 406 3247
intro 3248
dne 3249
mp 3175 406 3250
intro 3251
gen 3252
mp 113 406 3253
intro 3254
dne 3255
intro 3256
intro 3257
gen 3258
gen 3259
gen 3260
mp 123 3171 3261
intro 3262
= 794 1
spec 103 0 406
= 2409 1
subst 3266 5 1 406 796
mp 3264 3265 3267
intro 3268
intro 3269
gen 3270
gen 3271
mp 108 3263 3272
intro 3273
spec 97 1 406
spec 3 1 406
mp 3 3275 3276
intro 3277
gen 3278
mp 100 3274 3279
intro 3280
= 2325 1
spec 92 0 406
mp 3282 3283 2330
intro 3284
gen 3285
mp 95 3281 3286
intro 3287
* 1 0
= 3289 0
spec 87 0 406
mul0 1
law 3292
mp 3290 3291 3293
intro 3294
gen 3295
mp 90 3288 3296
intro 3297
* 66 170
* 5 170
* 17 3300
= 3299 3301
imp 81 3302
all 3303
* 56 0
* 5 3289
= 3305 3306
ind 81
* 66 0
= 3309 1
= 0 1
= 410 67
= 1 418
refl 3289
law 3314
subst 3313 3289 0 3293 3315
refl 418
law 3317
subst 3312 0 3289 3316 3318
= 1 410
subst 3320 418 0 443 3318
subst 3311 418 3306 3319 3321
mul0 56
law 3323
subst 3310 0 3306 3322 3324
mp 3307 3308 3325
* 848 6
= 3327 1
+ 79 66
* 848 5
+ 3330 848
= 3331 1
+ 80 66
* 109 66
+ 3334 848
= 3335 1
+ 56 5
* 17 3337
+ 66 17
* 109 3339
= 3340 222
* 17 6
= 1 3342
mulS 5 1
law 3344
refl 3300
law 3346
subst 3343 3300 3337 3345 3347
refl 3338
law 3349
subst 3341 3337 3300 3348 3350
= 1 3340
+ 66 1
* 109 3353
+ 3334 222
= 3354 3355
* 124 8
+ 295 297
= 3357 3358
all 3359
spec 71 17 406
spec 3360 56 3361
spec 3356 5 3362
subst 3352 3338 3333 3363 3350
subst 3336 3338 3301 3351 3364
+ 1 848
= 3331 3366
refl 3329
law 3368
subst 3367 79 80 406 3369
subst 3332 3333 3301 3365 3370
mulS 66 1
law 3372
subst 3328 3329 3301 3371 3373
intro 3374
gen 3375
mp 3304 3326 3376
gen 3377
gen 3378
mp 84 3298 3379
intro 3380
* 359 5
= 3382 1
* 1 18
* 5 359
= 3385 1
+ 772 61
+ 893 1041
= 3388 1
+ 67 61
+ 132 1041
+ 132 1
= 3391 3392
spec 63 1 406
spec 62 5 3394
refl 3390
law 3396
subst 3393 61 56 3395 3397
+ 1 1041
= 3388 3399
spec 62 17 3394
refl 3387
law 3402
subst 3400 772 67 3401 3403
subst 3389 3390 74 3398 3404
* 5 110
+ 893 56
= 3406 3407
spec 71 1 406
spec 70 17 3409
spec 3408 5 3410
subst 3386 3387 74 3405 3411
* 359 1
* 1 359
= 3413 3414
spec 63 18 406
spec 3415 1 3416
subst 3383 3384 74 3412 3417
gen 3418
gen 3419
gen 3420
mp 78 3381 3421
intro 3422
* 17 2555
* 17 170
+ 66 3425
= 3424 3426
imp 69 3427
all 3428
* 5 2325
+ 56 418
= 3430 3431
ind 69
* 17 794
= 3434 1
= 66 1
+ 56 0
+ 66 0
= 3438 3353
refl 3437
law 3440
subst 3439 0 418 3321 3441
= 1 3438
add0 56
law 3444
subst 3443 3437 56 3445 3441
subst 3436 3437 3431 3442 3446
= 3434 67
refl 3430
law 3449
subst 3448 2325 1 2330 3450
subst 3435 56 3431 3447 3451
mp 3432 3433 3452
* 109 2569
= 3454 1
* 17 9
s 18
* 109 3457
= 3458 1
+ 65 17
* 109 18
+ 3461 109
= 3462 1
+ 68 17
+ 848 132
+ 3465 109
= 3466 1
+ 67 17
+ 66 3468
+ 132 109
+ 848 3470
+ 848 1
= 3471 3472
* 109 6
= 1 3474
mulS 17 1
law 3476
refl 3425
law 3478
subst 3475 3425 3468 3477 3479
refl 3469
law 3481
subst 3473 3468 3425 3480 3482
+ 3465 1
+ 848 3392
= 3484 3485
* 124 109
+ 3487 5
+ 3488 1
+ 3487 8
= 3489 3490
all 3491
spec 23 66 406
spec 3492 67 3493
spec 3486 17 3494
subst 3467 3469 3426 3483 3495
= 3462 1342
refl 3460
law 3498
subst 3497 65 68 406 3499
subst 3463 3464 3426 3496 3500
mulS 17 8
law 3502
subst 3459 3460 3426 3501 3503
= 3454 222
addS 5 1
law 3506
refl 3424
law 3508
subst 3505 2555 9 3507 3509
subst 3455 3456 3426 3504 3510
intro 3511
gen 3512
mp 3429 3453 3513
gen 3514
gen 3515
mp 72 3423 3516
intro 3517
* 170 5
= 3300 3519
imp 62 3520
all 3521
= 3289 48
ind 62
= 418 1
* 0 5
= 1 3526
spec 49 1 406
refl 48
law 3529
subst 3527 48 0 3528 3530
subst 3525 0 48 3531 3293
mp 3523 3524 3532
= 3342 1
= 3339 1
+ 61 5
* 6 17
= 1 3537
spec 59 1 406
spec 58 5 3539
refl 3519
law 3541
subst 3538 3519 3536 3540 3542
= 3339 42
refl 3337
law 3545
subst 3544 56 61 406 3546
subst 3535 3536 3519 3543 3547
subst 3534 3337 3519 3548 3345
intro 3549
gen 3550
mp 3522 3533 3551
gen 3552
mp 64 3518 3553
intro 3554
* 6 170
+ 3300 170
= 3556 3557
imp 58 3558
all 3559
* 170 0
+ 3289 0
= 3561 3562
ind 58
* 6 0
= 3565 1
+ 418 0
= 1 3567
add0 3289
law 3569
refl 3562
law 3571
subst 3568 3562 3289 3570 3572
subst 3311 3289 3562 3573 3316
mul0 170
law 3575
subst 3566 0 3562 3574 3576
mp 3563 3564 3577
* 153 6
= 3579 1
+ 55 6
* 153 5
+ 3582 153
= 3583 1
+ 57 6
+ 66 5
+ 3586 153
= 3587 1
+ 57 5
s 3589
+ 3586 17
s 3591
= 3592 1
+ 3337 1
s 3594
+ 3339 5
s 3596
= 3597 1
+ 3337 170
+ 3339 6
= 3600 2557
refl 3599
law 3602
subst 3601 3337 3300 3348 3603
= 1 3600
addS 3337 1
law 3606
subst 3605 3599 3595 3607 3603
subst 3598 3599 3557 3604 3608
= 3592 170
+ 3586 1
+ 3353 5
= 3611 3612
+ 848 5
+ 3614 1
+ 3472 5
= 3615 3616
all 3617
spec 29 56 406
spec 3618 1 3619
spec 3613 5 3620
refl 3590
law 3622
subst 3610 3589 3594 3621 3623
subst 3593 3595 3557 3609 3624
addS 57 5
law 3626
subst 3588 3590 3557 3625 3627
= 3583 2561
refl 3581
law 3630
subst 3629 55 57 406 3631
subst 3584 3585 3557 3628 3632
mulS 6 1
law 3634
subst 3580 3581 3557 3633 3635
intro 3636
gen 3637
mp 3560 3578 3638
gen 3639
mp 60 3555 3640
intro 3641
= 420 1
+ 3289 1
+ 418 5
= 3645 1
= 3645 13
refl 3644
law 3648
subst 3647 3289 0 3293 3649
subst 3646 2 1 3276 3650
mulS 1 0
law 3652
subst 3643 3644 1 3651 3653
gen 3654
mp 54 3642 3655
intro 3656
* 0 170
= 3658 0
imp 49 3659
all 3660
* 0 0
= 3662 0
ind 49
mul0 0
law 3665
mp 3663 3664 3666
* 0 6
= 3668 1
+ 48 0
+ 3526 0
= 3671 1
add0 48
law 3673
subst 3672 48 0 406 3674
mulS 0 1
law 3676
subst 3669 3670 0 3675 3677
intro 3678
gen 3679
mp 3661 3667 3680
mp 50 3657 3681
intro 3682
= 110 25
= 109 17
imp 3684 3685
= 125 8
= 124 5
imp 3687 3688
all 3689
spec 40 17 406
spec 3690 5 3691
spec 3686 1 3692
= 143 1
= 1307 1
spec 14 5 2320
subst 3695 13 8 3696 406
subst 3694 42 8 3697 1345
mp 36 3693 3698
intro 3699
gen 3700
gen 3701
gen 3702
mp 47 3683 3703
intro 3704
+ 17 170
= 3706 2555
imp 3707 37
imp 38 3708
all 3709
= 794 2325
imp 3711 101
ind 38
subst 3266 2325 1 2330 406
subst 770 794 1 3714 2576
intro 3715
mp 3712 3713 3716
= 2663 9
inj 25 8
law 3719
+ 109 6
= 3721 1
subst 3722 2555 9 3507 406
= 1 3721
addS 17 1
law 3725
refl 3706
law 3727
subst 3724 3706 2663 3726 3728
subst 2666 3706 9 3723 3729
mp 3718 3720 3730
mp 36 406 3731
intro 3732
intro 3733
gen 3734
mp 3710 3717 3735
gen 3736
gen 3737
mp 41 3705 3738
intro 3739
+ 109 18
= 3741 1
+ 359 5
= 3743 1
+ 1914 1
+ 17 110
= 3745 3746
spec 2794 17 2795
spec 3747 1 3748
= 3743 13
spec 1343 5 1344
refl 19
law 3752
subst 3750 18 438 3751 3753
subst 3744 440 31 3749 3754
= 1 3743
+ 359 1
+ 109 25
= 3757 3758
= 1848 3180
all 3760
spec 23 17 406
spec 3761 5 3762
spec 3759 1 3763
subst 3756 19 20 3764 3753
subst 3742 19 31 3755 3765
gen 3766
gen 3767
gen 3768
mp 35 3740 3769
intro 3770
+ 17 13
+ 143 17
= 1 3773
spec 3761 1 3762
spec 2793 5 3775
refl 26
law 3777
subst 3774 26 3772 3776 3778
= 3741 110
refl 20
law 3781
subst 3780 8 13 451 3782
subst 3742 3772 26 3779 3783
subst 3744 20 26 3784 3764
gen 3785
gen 3786
gen 3787
mp 30 3771 3788
intro 3789
+ 18 170
+ 17 2555
= 3791 3792
imp 21 3793
all 3794
+ 8 0
+ 5 2325
= 3796 3797
ind 21
+ 18 0
= 3800 1
= 18 25
= 1 794
refl 2325
law 3804
subst 3803 2325 1 2330 3805
refl 8
law 3807
subst 3802 1 2325 3806 3808
add0 8
law 3810
subst 3801 8 3797 3809 3811
mp 3798 3799 3812
+ 359 6
= 3814 1
s 19
s 3743
= 3817 1
s 20
s 3741
= 3820 1
+ 17 9
+ 109 3457
= 3823 110
= 1 2569
subst 3825 2555 9 3507 2632
refl 3822
law 3827
subst 3824 9 2555 3826 3828
= 1 3823
addS 17 8
law 3831
subst 3830 3822 3819 3832 3828
subst 3821 3822 3792 3829 3833
= 3817 170
refl 3816
law 3836
subst 3835 19 20 406 3837
subst 3818 3819 3792 3834 3838
addS 18 1
law 3840
subst 3815 3816 3792 3839 3841
intro 3842
gen 3843
mp 3795 3813 3844
gen 3845
gen 3846
mp 24 3790 3847
intro 3848
+ 170 5
= 2555 3850
imp 14 3851
all 3852
= 2325 2
ind 14
= 1 1849
refl 2
law 3857
subst 3856 2 1 3276 3858
subst 3264 1 2 3859 2330
mp 3854 3855 3860
= 3457 1
s 13
+ 6 17
= 1 3864
spec 11 1 406
spec 10 5 3866
refl 3850
law 3868
subst 3865 3850 3863 3867 3869
= 3457 170
refl 9
law 3872
subst 3871 8 13 406 3873
subst 3862 3863 3850 3870 3874
subst 2570 9 3850 3875 3507
intro 3876
gen 3877
mp 3853 3861 3878
gen 3879
mp 16 3849 3880
intro 3881
+ 6 170
s 2555
= 3883 3884
imp 10 3885
all 3886
+ 170 0
= 3888 2326
ind 10
+ 6 0
= 3891 1
subst 2519 1 2325 3806 2544
add0 170
law 3894
subst 3892 170 2326 3893 3895
mp 3889 3890 3896
+ 153 6
= 3898 1
s 7
s 2571
= 3901 1
s 9
s 3457
= 3904 170
refl 3903
law 3906
subst 3905 9 2555 3826 3907
= 3901 170
refl 3900
law 3910
subst 3909 7 9 406 3911
subst 3902 3903 3884 3908 3912
addS 6 1
law 3914
subst 3899 3900 3884 3913 3915
intro 3916
gen 3917
mp 3887 3897 3918
gen 3919
mp 12 3882 3920
intro 3921
+ 0 170
= 3923 170
imp 3 3924
all 3925
+ 0 0
= 3927 0
ind 3
add0 0
law 3930
mp 3928 3929 3931
+ 0 6
= 3933 1
s 2
s 1849
= 3936 170
refl 3935
law 3938
subst 3937 2 1 406 3939
addS 0 1
law 3941
subst 3934 3935 170 3940 3942
intro 3943
gen 3944
mp 3926 3932 3945
mp 4 3922 3946"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → (n2 = (Nat.succ 0))))))))) :=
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
