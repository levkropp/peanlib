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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 9 1
= 10 0
imp 11 5
all 12
imp 13 5
imp 14 4
= 2 9
imp 16 5
all 17
imp 18 5
z
= 1 20
imp 19 21
imp 22 5
imp 15 23
imp 24 5
* 3 1
= 26 0
imp 27 5
all 28
imp 29 5
= 26 9
imp 31 5
all 32
imp 33 5
s 20
= 1 35
imp 34 36
imp 30 37
all 38
imp 25 39
all 40
imp 30 36
imp 34 42
all 43
imp 41 44
imp 44 41
imp 46 5
imp 45 47
imp 48 5
imp 8 49
all 50
all 51"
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
= 52 0
bot
imp 75 76
all 77
imp 78 76
all 79
= 8 5
imp 81 76
all 82
imp 83 76
all 84
= 2 5
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
* 114 17
+ 120 1
* 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
+ 99 5
+ 133 1
= 134 18
imp 135 76
all 136
imp 137 76
imp 138 104
all 139
all 140
all 141
s 17
+ 143 1
= 144 6
imp 145 76
all 146
imp 147 76
imp 95 148
all 149
all 150
= 7 5
imp 152 76
all 153
imp 154 76
imp 155 76
all 156
= 1 0
imp 158 76
s 1
= 5 160
imp 161 76
all 162
imp 163 76
imp 159 164
all 165
imp 95 76
= 8 17
imp 168 76
all 169
imp 170 76
imp 167 171
all 172
all 173
imp 91 76
= 144 5
imp 176 76
all 177
imp 178 76
imp 175 179
imp 95 180
all 181
all 182
imp 171 91
imp 95 184
all 185
all 186
= 25 99
imp 188 76
all 189
imp 190 76
imp 191 168
imp 104 158
imp 193 76
imp 192 194
imp 195 76
imp 196 76
all 197
imp 198 76
all 199
all 200
= 8 0
imp 202 76
all 203
imp 204 76
imp 205 158
all 206
* 99 1
= 208 17
imp 209 76
all 210
imp 211 76
= 208 18
imp 213 76
all 214
imp 215 76
= 208 5
imp 217 76
all 218
imp 219 76
imp 216 220
imp 212 221
all 222
all 223
all 224
= 52 17
imp 226 76
all 227
imp 228 76
= 52 99
imp 230 76
all 231
imp 232 76
s 0
= 1 234
imp 233 235
imp 229 236
all 237
= 52 114
imp 239 76
all 240
imp 241 76
imp 242 236
all 243
imp 238 244
imp 92 245
all 246
all 247
all 248
imp 216 212
imp 220 250
all 251
all 252
all 253
imp 244 238
imp 92 255
all 256
all 257
all 258
imp 229 235
imp 233 260
all 261
imp 104 92
imp 191 158
imp 264 76
imp 263 265
imp 266 76
imp 267 238
all 268
imp 262 269
imp 269 262
hyp
imp 267 76
all 273
spec 200 1 272
spec 199 5 275
imp 242 235
imp 229 277
all 278
v n5
= 52 280
imp 281 76
all 282
imp 283 76
imp 284 277
all 285
imp 279 286
imp 101 287
= 115 5
v n6
= 52 290
imp 291 76
all 292
imp 293 76
imp 294 236
all 295
imp 238 296
imp 289 297
all 298
spec 248 17 272
spec 299 5 300
spec 288 1 301
mp 92 302 272
imp 119 101
= 100 114
imp 305 76
all 306
imp 307 76
imp 308 158
imp 309 76
imp 304 310
imp 311 76
imp 312 279
spec 313 1 272
mp 267 314 272
mp 238 303 315
intro 316
mp 263 272 272
intro 318
intro 319
mp 266 272 320
intro 321
dne 322
mp 104 323 272
mp 92 317 324
mp 244 272 325
intro 326
gen 327
mp 274 276 328
intro 329
dne 330
intro 331
mp 271 272 332
imp 286 279
imp 101 334
imp 296 238
imp 289 336
all 337
spec 258 17 272
spec 338 5 339
spec 335 1 340
mp 92 341 272
mp 244 342 272
intro 343
mp 92 344 324
intro 345
gen 346
intro 347
mp 270 333 348
intro 349
intro 350
gen 351
gen 352
intro 353
spec 285 1 272
+ 114 17
= 52 356
imp 357 76
all 358
imp 359 76
= 63 5
imp 361 76
all 362
imp 363 76
+ 280 5
= 63 365
imp 366 76
all 367
imp 368 76
= 63 280
imp 370 76
all 371
imp 372 76
imp 369 373
imp 364 374
spec 253 1 272
spec 252 99 376
spec 375 5 377
mp 229 378 272
= 1 356
refl 133
law 381
subst 380 133 17 272 382
subst 364 17 133 383 272
mp 360 379 384
mp 242 355 385
mp 233 386 272
intro 387
intro 388
gen 389
intro 390
intro 391
gen 392
gen 393
gen 394
mp 259 354 395
intro 396
+ 5 17
= 208 398
imp 399 76
all 400
imp 401 76
* 114 1
= 403 17
imp 404 76
all 405
imp 406 76
= 403 18
imp 408 76
all 409
imp 410 76
= 403 5
imp 412 76
all 413
imp 414 76
imp 411 415
imp 407 416
* 280 1
= 418 17
imp 419 76
all 420
imp 421 76
= 418 18
imp 423 76
all 424
imp 425 76
= 418 5
imp 427 76
all 428
imp 429 76
imp 426 430
imp 422 431
all 432
spec 224 17 272
spec 433 1 434
spec 417 5 435
mp 220 436 272
= 25 42
spec 15 5 272
spec 438 1 439
subst 415 8 13 440 272
mp 402 437 441
intro 442
intro 443
gen 444
gen 445
gen 446
mp 254 397 447
intro 448
imp 233 277
spec 450 1 272
imp 369 364
imp 373 452
spec 224 1 272
spec 223 99 454
spec 453 5 455
mp 242 456 272
mp 360 457 384
mp 229 451 458
mp 233 459 272
intro 460
intro 461
gen 462
intro 463
intro 464
gen 465
gen 466
gen 467
mp 249 449 468
intro 469
+ 99 17
= 403 471
imp 472 76
all 473
= 418 99
imp 475 76
all 476
imp 477 76
+ 114 99
+ 479 1
= 480 114
imp 481 76
all 482
imp 483 76
= 17 0
* 290 1
= 486 5
imp 487 76
all 488
imp 489 76
= 1 99
refl 17
law 492
subst 491 17 0 272 493
spec 79 114 272
subst 490 0 17 494 495
intro 496
= 100 0
imp 498 76
all 499
imp 500 76
spec 206 17 272
+ 99 114
+ 503 1
+ 0 114
= 504 505
imp 506 76
all 507
imp 508 76
+ 114 5
+ 510 1
+ 0 5
= 511 512
imp 513 76
all 514
imp 515 76
= 115 0
imp 517 76
all 518
imp 519 76
imp 516 520
+ 365 1
= 522 18
imp 523 76
all 524
imp 525 76
+ 280 1
= 527 17
imp 528 76
all 529
imp 530 76
imp 526 531
all 532
spec 141 17 272
spec 533 0 534
spec 521 99 535
= 480 505
imp 537 76
all 538
imp 539 76
= 504 479
imp 541 76
all 542
imp 543 76
+ 114 280
+ 545 1
+ 280 114
= 546 547
imp 548 76
all 549
imp 550 76
+ 547 1
= 552 5
imp 553 76
all 554
imp 555 76
= 546 5
imp 557 76
all 558
imp 559 76
imp 556 560
imp 551 561
+ 0 99
+ 280 290
+ 564 1
= 565 17
imp 566 76
all 567
imp 568 76
= 565 5
imp 570 76
all 571
imp 572 76
imp 95 573
imp 569 574
all 575
+ 17 99
spec 112 577 272
spec 576 471 578
spec 562 563 579
= 577 471
= 503 1
imp 582 560
spec 97 577 272
spec 583 471 584
= 1 479
+ 1 114
= 115 587
spec 15 99 272
spec 588 17 589
refl 471
law 591
subst 586 471 577 590 592
mp 581 585 593
mp 544 580 594
= 115 505
imp 596 76
all 597
imp 598 76
= 552 280
imp 600 76
all 601
imp 602 76
= 527 5
imp 604 76
all 605
imp 606 76
imp 607 556
imp 603 608
+ 290 280
+ 610 1
= 611 17
imp 612 76
all 613
imp 614 76
= 611 5
imp 616 76
all 617
imp 618 76
imp 95 619
imp 615 620
all 621
spec 112 471 272
spec 622 99 623
spec 609 563 624
mp 484 625 272
= 99 563
= 114 1
imp 628 607
spec 97 99 272
spec 629 563 630
= 1 505
spec 3 99 272
refl 563
law 634
subst 632 563 99 633 635
mp 627 631 636
mp 599 626 637
mp 540 595 638
mp 509 536 639
mp 501 502 640
mp 485 497 641
intro 642
* 280 5
+ 644 1
= 645 114
imp 646 76
all 647
imp 648 76
= 480 644
imp 650 76
all 651
imp 652 76
* 290 17
= 552 654
imp 655 76
all 656
imp 657 76
+ 654 1
= 659 5
imp 660 76
all 661
imp 662 76
imp 663 556
imp 658 664
spec 622 403 623
spec 665 99 666
= 471 403
= 479 1
imp 669 556
spec 97 471 272
spec 670 403 671
= 1 644
refl 403
law 674
subst 673 403 471 272 675
mp 668 672 676
mp 653 667 677
* 280 17
+ 679 1
= 680 114
imp 681 76
all 682
imp 683 76
= 645 679
imp 685 76
all 686
imp 687 76
* 290 99
= 659 689
imp 690 76
all 691
imp 692 76
+ 689 1
= 694 5
imp 695 76
all 696
imp 697 76
imp 698 663
imp 693 699
v n7
* 701 99
+ 702 1
= 703 17
imp 704 76
all 705
imp 706 76
= 703 5
imp 708 76
all 709
imp 710 76
imp 95 711
imp 707 712
all 713
* 114 5
spec 112 403 272
spec 714 715 716
spec 700 99 717
= 527 280
imp 719 76
all 720
imp 721 76
+ 290 1
= 723 290
imp 724 76
all 725
imp 726 76
* 290 5
= 659 728
imp 729 76
all 730
imp 731 76
imp 95 732
imp 727 733
+ 701 1
= 735 701
imp 736 76
all 737
imp 738 76
* 701 17
+ 740 1
* 701 5
= 741 742
imp 743 76
all 744
imp 745 76
imp 95 746
imp 739 747
all 748
v n8
+ 750 1
= 751 99
imp 752 76
all 753
imp 754 76
* 750 17
+ 756 1
= 757 122
imp 758 76
all 759
imp 760 76
imp 95 761
imp 755 762
all 763
all 764
spec 131 114 272
spec 765 114 766
spec 749 1 767
spec 734 5 768
spec 84 114 272
mp 722 769 770
imp 108 76
= 8 99
imp 773 76
all 774
imp 775 76
imp 772 776
spec 173 5 272
spec 777 1 778
mp 167 779 272
mp 171 771 780
mp 688 718 781
= 715 99
= 679 1
imp 784 698
spec 97 715 272
spec 785 99 786
mp 783 787 272
mp 684 782 788
mp 649 678 789
mp 484 643 790
mp 478 272 791
intro 792
= 486 114
imp 794 76
all 795
imp 796 76
spec 795 1 272
+ 114 418
= 799 479
+ 1 728
= 801 587
= 728 114
imp 802 803
+ 1 740
= 805 13
= 740 5
imp 806 807
all 808
spec 46 418 272
spec 809 99 810
spec 804 114 811
+ 280 728
= 813 1
+ 679 418
+ 689 728
= 816 1
* 280 25
* 290 133
= 819 1
= 819 486
refl 818
law 822
subst 821 25 5 272 823
subst 820 644 479 272 824
= 1 819
* 290 100
+ 689 486
= 827 828
* 701 8
* 701 1
+ 742 831
= 830 832
all 833
spec 67 280 272
spec 834 17 835
spec 829 1 836
subst 826 818 815 837 823
subst 817 818 479 825 838
= 813 801
= 1 689
refl 679
law 842
subst 841 679 114 272 843
refl 799
law 845
subst 840 114 679 844 846
subst 814 815 479 839 847
mp 800 812 848
mp 475 798 849
intro 850
mp 797 272 851
intro 852
gen 853
mp 94 272 854
intro 855
dne 856
mp 478 272 857
intro 858
mp 167 793 859
intro 860
dne 861
mp 478 272 862
intro 863
gen 864
mp 474 272 865
intro 866
dne 867
mp 407 272 868
intro 869
gen 870
mp 211 272 871
intro 872
dne 873
intro 874
intro 875
gen 876
gen 877
gen 878
mp 225 470 879
intro 880
spec 186 1 272
spec 185 0 882
mp 205 883 272
spec 89 1 272
mp 89 884 885
intro 886
gen 887
mp 207 881 888
intro 889
imp 308 188
imp 119 158
imp 892 76
imp 891 893
imp 894 76
imp 895 76
all 896
imp 897 76
spec 896 1 272
intro 272
mp 192 272 900
mp 104 272 272
intro 902
dne 903
intro 904
mp 193 901 905
intro 906
mp 196 899 907
intro 908
mp 898 272 909
intro 910
gen 911
mp 170 780 912
intro 913
dne 914
mp 199 272 915
intro 916
+ 1 0
= 918 5
imp 171 919
= 0 0
imp 95 921
imp 922 76
imp 920 923
imp 924 76
spec 197 0 272
+ 5 0
= 927 1
spec 185 5 882
mp 171 929 272
mp 95 930 272
add0 1
law 932
subst 928 1 5 931 933
intro 934
mp 920 272 935
refl 0
law 937
intro 938
mp 922 936 939
intro 940
mp 925 926 941
intro 942
mp 199 272 943
intro 944
mp 167 917 945
intro 946
dne 947
gen 948
gen 949
mp 201 890 950
intro 951
= 144 17
imp 953 76
all 954
imp 955 76
spec 156 5 272
s 99
+ 958 1
= 959 17
imp 960 76
all 961
imp 962 76
= 959 5
imp 964 76
all 965
imp 966 76
imp 95 967
imp 963 968
s 114
+ 970 1
= 971 17
imp 972 76
all 973
imp 974 76
= 971 5
imp 976 76
all 977
imp 978 76
imp 95 979
imp 975 980
all 981
spec 112 6 272
spec 982 1 983
spec 969 5 984
= 17 1
imp 986 76
imp 987 967
imp 108 988
spec 182 5 272
spec 989 1 990
mp 95 991 272
mp 175 992 272
mp 179 985 993
mp 171 994 272
mp 956 957 995
intro 996
dne 997
intro 998
intro 999
gen 1000
gen 1001
mp 187 952 1002
intro 1003
spec 165 1 272
mp 159 1005 272
= 971 99
imp 1007 76
all 1008
imp 1009 76
spec 1008 1 272
+ 970 5
= 1012 1
subst 491 17 133 383 493
= 1012 115
= 1 17
refl 5
law 1017
subst 1016 5 160 272 1018
+ 1 99
+ 234 1020
+ 99 160
+ 114 6
= 1 1023
= 1023 1
+ 234 1
+ 99 1026
+ 234 5
+ 114 1028
= 1029 1
+ 234 100
+ 234 510
= 1032 1026
spec 588 1 589
refl 1031
law 1035
subst 1033 100 1020 1034 1036
+ 114 1026
+ 234 115
= 1038 1039
+ 280 8
+ 5 527
= 1041 1042
all 1043
spec 34 99 272
spec 1044 234 1045
spec 1040 1 1046
subst 1030 1031 1021 1037 1047
= 1023 115
= 6 1
+ 1 234
spec 15 1 272
spec 14 234 1052
+ 5 234
= 1 1054
= 1054 1
s 918
s 927
= 1058 160
refl 1057
law 1060
subst 1059 918 1 933 1061
addS 1 0
law 1063
subst 1056 1057 160 1062 1064
refl 1051
law 1066
subst 1055 1051 160 1065 1067
subst 1050 1051 1026 1053 1068
refl 1022
law 1070
subst 1049 160 1026 1069 1071
subst 1025 1027 1021 1048 1072
subst 1024 1022 1021 1073 1071
+ 234 99
+ 1075 1
+ 234 114
+ 1077 5
= 1078 1
+ 1077 1
= 1080 1039
+ 1028 1
+ 234 8
= 1082 1083
all 1084
spec 23 234 272
spec 1085 99 1086
spec 1081 1 1087
subst 1079 1031 1021 1037 1088
= 1012 13
= 970 1
+ 99 234
spec 588 234 589
+ 114 234
= 1 1094
= 1094 1
+ 99 0
s 1097
+ 114 0
s 1099
= 1100 160
add0 99
law 1102
refl 1098
law 1104
subst 1101 1097 99 1103 1105
addS 99 0
law 1107
subst 1096 1098 958 1106 1108
refl 1092
law 1110
subst 1095 1092 958 1109 1111
subst 1091 1092 1075 1093 1112
refl 959
law 1114
subst 1090 958 1075 1113 1115
subst 1013 1076 1021 1089 1116
subst 1013 1021 1022 1074 1117
subst 1015 160 5 1019 1118
subst 1013 133 17 1014 1119
mp 960 1011 1120
intro 1121
mp 1010 272 1122
intro 1123
gen 1124
mp 163 1006 1125
intro 1126
dne 1127
mp 963 272 1128
intro 1129
= 99 1
= 99 100
= 1 5
refl 1
law 1134
subst 1133 1 0 272 1135
= 1 1097
+ 17 0
add0 17
law 1139
refl 1138
law 1141
subst 1137 1138 17 1140 1142
subst 1132 0 1 1136 1143
subst 1131 25 5 272 1144
mp 37 272 1145
intro 1146
dne 1147
mp 963 272 1148
intro 1149
mp 159 1130 1150
intro 1151
dne 1152
mp 963 272 1153
intro 1154
gen 1155
mp 94 272 1156
intro 1157
dne 1158
intro 1159
intro 1160
gen 1161
gen 1162
mp 183 1004 1163
intro 1164
imp 179 76
= 8 143
imp 1167 76
all 1168
imp 1169 76
imp 1166 1170
all 1171
imp 173 1172
all 1173
imp 89 76
imp 1175 205
all 1176
ind 173
mp 89 272 885
intro 1179
dne 1180
intro 1181
gen 1182
mp 1177 1178 1183
= 25 958
imp 1185 76
all 1186
imp 1187 76
= 8 970
imp 1189 76
all 1190
imp 1191 76
spec 150 1 272
spec 149 17 1193
imp 289 76
all 1195
imp 1196 76
imp 1197 76
= 8 114
imp 1199 76
all 1200
imp 1201 76
imp 1198 1202
spec 1203 1 272
= 971 6
imp 1205 76
all 1206
imp 1207 76
imp 1197 1208
spec 150 17 272
spec 1209 1 1210
mp 108 1211 272
subst 979 160 5 1019 1212
mp 963 272 1213
intro 1214
mp 772 1204 1215
mp 776 1194 1216
subst 1192 160 5 1019 1217
mp 1188 272 1218
intro 1219
gen 1220
mp 163 1006 1221
intro 1222
dne 1223
mp 1170 272 1224
intro 1225
= 8 958
imp 1227 76
all 1228
imp 1229 76
spec 89 6 272
subst 1230 0 1 1136 1231
mp 1170 272 1232
intro 1233
mp 159 1226 1234
intro 1235
dne 1236
intro 1237
gen 1238
intro 1239
gen 1240
mp 1174 1184 1241
mp 174 1165 1242
intro 1243
= 160 0
imp 1245 76
= 6 160
imp 1247 76
all 1248
imp 1249 76
imp 1246 1250
imp 165 1251
all 1252
imp 921 76
= 0 160
imp 1255 76
all 1256
imp 1257 76
imp 1254 1258
ind 165
mp 921 272 938
intro 1261
dne 1262
intro 1263
mp 1259 1260 1264
= 160 160
spec 1248 1 272
refl 160
law 1268
mp 1266 1267 1269
intro 1270
intro 1271
intro 1272
gen 1273
mp 1253 1265 1274
mp 166 1244 1275
intro 1276
nz 1
law 1278
+ 5 160
= 1280 927
+ 1 6
= 1282 918
= 6 0
imp 1283 1284
+ 1 143
= 1286 13
= 143 5
imp 1287 1288
all 1289
spec 46 160 272
spec 1290 0 1291
spec 1285 5 1292
+ 17 6
= 1294 1
+ 143 5
= 1296 1
= 1 1138
add0 5
law 1299
refl 927
law 1301
subst 1298 927 5 1300 1302
subst 1297 5 927 1303 272
+ 234 13
= 1 1296
+ 234 17
+ 1307 5
= 1308 1
+ 234 18
= 1310 1026
refl 1083
law 1312
subst 1311 8 13 440 1313
+ 1307 1
+ 234 25
= 1315 1316
spec 1085 5 1086
spec 1317 1 1318
subst 1309 1083 1305 1314 1319
= 1296 13
= 143 1
spec 438 234 439
+ 17 234
= 1 1324
= 1324 1
s 1138
= 1327 160
refl 1058
law 1329
subst 1328 927 5 1300 1330
addS 5 0
law 1332
subst 1326 1058 6 1331 1333
refl 1054
law 1335
subst 1325 1054 6 1334 1336
subst 1322 1054 1028 1323 1337
refl 7
law 1339
subst 1321 6 1028 1338 1340
subst 1297 1082 1305 1320 1341
subst 1306 7 1305 1342 1340
+ 5 1026
+ 17 1028
= 1345 1
+ 17 1026
= 1347 1316
+ 99 8
+ 5 100
= 1349 1350
all 1351
spec 34 5 272
spec 1352 234 1353
spec 1348 1 1354
subst 1346 1083 1305 1314 1355
= 1294 25
refl 1280
law 1358
subst 1357 160 1026 1069 1359
subst 1295 1344 1305 1356 1360
subst 1295 1305 7 1343 1361
subst 1295 7 927 1304 1362
mp 1281 1293 1363
mp 1245 1279 1364
mp 76 272 1365
intro 1366
gen 1367
mp 154 272 1368
intro 1369
dne 1370
intro 1371
gen 1372
mp 157 1277 1373
intro 1374
= 959 143
imp 1376 76
all 1377
imp 1378 76
spec 1377 1 272
+ 958 5
= 1381 160
= 1 133
refl 25
law 1384
subst 1383 25 5 272 1385
subst 1016 5 25 1386 1018
= 1381 1
+ 234 42
s 25
s 133
= 1 1391
= 1391 1
+ 42 234
+ 5 99
+ 1395 234
= 1396 1
+ 1 1307
= 1344 1083
spec 34 1 272
spec 33 234 1400
spec 1399 17 1401
+ 1 1324
+ 5 1092
= 1404 8
= 100 1020
spec 15 17 272
spec 1406 234 1407
refl 1403
law 1409
subst 1405 1324 1307 1408 1410
+ 1395 1
= 1412 1350
spec 23 1 272
spec 22 17 1414
spec 1413 234 1415
subst 1397 1403 1398 1411 1416
subst 1397 1398 1389 1402 1417
s 42
= 1 1396
+ 42 0
s 1421
+ 1395 0
s 1423
= 1424 160
add0 42
law 1426
refl 1422
law 1428
subst 1425 1421 42 1427 1429
addS 42 0
law 1431
subst 1397 1422 1419 1430 1432
refl 1394
law 1434
subst 1420 1394 1419 1433 1435
= 1391 160
spec 1406 1 1407
refl 1390
law 1439
subst 1437 25 42 1438 1440
subst 1393 1419 1394 1436 1441
subst 1393 1394 1389 1418 1442
subst 1392 1390 1389 1443 1440
+ 1075 5
= 1445 1
+ 234 133
= 1447 1026
refl 1316
law 1449
subst 1448 25 42 1438 1450
= 1076 1031
spec 1085 17 1086
spec 1452 1 1453
subst 1446 1316 1389 1451 1454
= 1381 13
= 958 1
= 1 1092
= 1092 1
= 1098 160
refl 1327
law 1461
subst 1460 1138 17 1140 1462
addS 17 0
law 1464
subst 1459 1327 143 1463 1465
refl 1324
law 1467
subst 1458 1324 143 1466 1468
subst 1457 1324 1307 1408 1469
refl 144
law 1471
subst 1456 143 1307 1470 1472
subst 1388 1315 1389 1455 1473
subst 1388 1389 1390 1444 1474
subst 1382 25 5 1387 1475
mp 145 1380 1476
intro 1477
mp 1379 272 1478
intro 1479
gen 1480
mp 94 272 1481
intro 1482
dne 1483
intro 1484
gen 1485
gen 1486
mp 151 1375 1487
intro 1488
spec 117 1 272
+ 100 5
= 1491 18
= 511 100
= 510 99
imp 1493 1494
+ 280 17
+ 1496 1
= 1497 8
= 1496 5
imp 1498 1499
all 1500
spec 40 100 272
spec 1501 17 1502
spec 1495 5 1503
+ 510 17
= 1505 1
+ 1 1395
+ 356 5
= 1 1508
= 1508 1
+ 17 114
+ 1511 5
= 1512 1
+ 5 1020
spec 1352 1 1353
spec 32 99 1515
+ 17 510
= 1517 25
refl 1350
law 1519
subst 1518 100 1020 1034 1520
+ 1511 1
+ 17 115
= 1522 1523
= 134 1349
all 1525
spec 23 5 272
spec 1526 99 1527
spec 1524 1 1528
subst 1513 1350 1514 1521 1529
subst 1513 1514 1507 1516 1530
= 1508 13
spec 588 5 589
refl 134
law 1534
subst 1532 133 1395 1533 1535
subst 1510 1412 1507 1531 1536
subst 1509 134 1507 1537 1535
+ 1020 5
+ 5 114
+ 1540 17
= 1541 1
+ 1 133
+ 5 356
= 1544 8
refl 1543
law 1546
subst 1545 133 1395 1533 1547
+ 1540 1
+ 5 115
= 1549 1550
spec 22 99 1414
spec 1551 5 1552
subst 1542 1543 1507 1548 1553
= 1505 42
refl 1491
law 1556
subst 1555 100 1020 1034 1557
subst 1506 1539 1507 1554 1558
subst 1506 1507 134 1538 1559
subst 1506 134 18 272 1560
mp 1492 1504 1561
mp 101 1490 1562
intro 1563
mp 119 272 1564
intro 1565
gen 1566
mp 137 272 1567
intro 1568
dne 1569
intro 1570
gen 1571
gen 1572
gen 1573
mp 142 1489 1574
intro 1575
* 280 99
+ 1577 1
= 1578 120
imp 1579 76
all 1580
imp 1581 76
* 290 114
+ 1583 1
= 1584 1577
imp 1585 76
all 1586
imp 1587 76
* 5 99
+ 1589 403
+ 1577 1590
= 1591 120
spec 1586 1590 272
* 17 114
+ 1594 57
+ 1583 1595
* 1 99
= 1596 1597
= 1 280
+ 290 17
= 1 1600
refl 365
law 1602
subst 1601 365 114 272 1603
refl 114
law 1605
subst 1599 114 365 1604 1606
* 1600 5
+ 1594 1608
+ 1583 1609
* 1600 1
= 1610 1611
= 1 510
refl 100
law 1614
subst 1613 100 17 272 1615
subst 491 17 100 1616 493
= 1610 1
* 1 280
* 99 280
+ 1589 1620
+ 1619 1621
+ 57 1622
* 365 100
* 1600 510
= 1 1625
= 1625 1
+ 5 280
* 1628 1020
+ 17 290
* 1630 1540
= 1631 1
+ 57 1589
+ 1619 1620
+ 1633 1634
* 5 17
+ 1636 1594
* 5 290
* 114 290
+ 1638 1639
+ 1637 1640
= 1641 1
+ 1589 1634
+ 57 1643
+ 1594 1640
+ 1636 1645
+ 1636 1
= 1646 1647
+ 1638 1
+ 1594 1649
+ 1594 1
+ 1638 1651
= 1650 1652
+ 1620 8
+ 1620 1
+ 5 1655
= 1654 1656
all 1657
spec 34 1589 272
spec 1658 1619 1659
spec 1653 1620 1660
refl 1644
law 1662
subst 1648 1643 1622 1661 1663
+ 1637 1
+ 1636 1651
= 1665 1666
* 17 99
+ 1668 5
+ 1669 1
+ 1668 8
= 1670 1671
all 1672
spec 23 57 272
spec 1673 1589 1674
spec 1667 1634 1675
subst 1642 1644 1623 1664 1676
* 5 1020
* 280 1020
+ 1678 1679
* 17 1540
* 290 1540
+ 1681 1682
= 1683 1
+ 1633 1679
+ 1637 1682
= 1686 1665
= 1682 1
+ 418 1577
+ 728 1583
= 1690 1
+ 1619 1577
+ 1638 1583
= 1693 1649
* 1 290
= 486 1695
spec 59 280 272
spec 1696 99 1697
refl 1692
law 1699
subst 1694 1577 1620 1698 1700
+ 1 1583
= 1690 1702
spec 1696 1 1697
refl 1689
law 1705
subst 1703 418 1619 1704 1706
subst 1691 1692 1634 1701 1707
* 290 8
+ 728 486
= 1709 1710
spec 834 1 835
spec 1711 99 1712
subst 1688 1689 1634 1708 1713
refl 1685
law 1715
subst 1687 1679 1634 1714 1716
+ 1 1682
= 1683 1718
= 1681 1
+ 52 1589
+ 62 1594
+ 1 1594
= 1722 1723
* 1 17
= 63 1725
spec 59 5 272
spec 1726 1 1727
refl 1721
law 1729
subst 1724 52 57 1728 1730
* 99 8
+ 122 208
= 1732 1733
all 1734
spec 67 5 272
spec 1735 1 1736
spec 65 99 1737
subst 1720 1721 1633 1731 1738
refl 1680
law 1740
subst 1719 1678 1633 1739 1741
subst 1684 1685 1635 1717 1742
* 1630 1
+ 63 486
= 1744 1745
* 133 1
+ 208 52
= 1747 1748
all 1749
spec 73 5 272
spec 1750 280 1751
spec 1746 1020 1752
subst 1632 1680 1635 1743 1753
subst 1632 1635 1623 1677 1754
* 1628 100
* 1630 510
= 1757 1744
refl 1756
law 1759
subst 1758 100 1020 1034 1760
* 1 510
= 1625 1762
+ 1 290
= 723 1764
spec 15 280 272
spec 1765 5 1766
refl 1624
law 1768
subst 1763 365 1628 1767 1769
subst 1627 1756 1629 1761 1770
subst 1627 1629 1623 1755 1771
subst 1626 1624 1623 1772 1769
+ 1619 1589
+ 57 1774
+ 1620 1775
+ 1638 1594
+ 1636 1777
+ 1639 1778
= 1779 1
+ 1620 1774
+ 57 1781
+ 1639 1777
+ 1636 1783
= 1784 1647
= 1783 1
+ 1620 1589
+ 1619 1787
+ 1639 1594
+ 1638 1789
= 1790 1649
+ 1639 1
+ 1 1639
= 1792 1793
spec 15 1620 272
spec 1794 1589 1795
refl 1788
law 1797
subst 1791 1787 1621 1796 1798
+ 1639 1649
+ 1638 1792
= 1800 1801
* 280 701
+ 1803 8
+ 1803 1
+ 5 1805
= 1804 1806
all 1807
spec 34 1620 272
spec 1808 1619 1809
spec 1802 1589 1810
subst 1786 1788 1622 1799 1811
refl 1782
law 1813
subst 1785 1781 1622 1812 1814
+ 1639 1647
+ 1636 1792
= 1816 1817
spec 1808 57 1809
spec 1818 1774 1819
subst 1780 1782 1623 1815 1820
* 365 1
+ 1589 1822
+ 1620 1823
+ 1639 1609
= 1825 1792
= 1609 1
+ 57 1619
+ 1589 1828
+ 1636 1638
+ 1594 1830
= 1831 1
+ 1589 1619
+ 57 1833
+ 1594 1638
+ 1636 1835
= 1836 1647
= 1651 1723
spec 15 1589 272
spec 1838 1619 1839
refl 1834
law 1841
subst 1837 1833 1774 1840 1842
+ 1594 1647
= 1844 1666
spec 1658 57 1659
spec 1845 1619 1846
subst 1832 1834 1775 1843 1847
= 1609 1651
= 1608 1
* 1628 1
* 1630 5
= 1852 1
+ 52 418
+ 62 728
= 1855 1
+ 57 418
+ 1636 728
= 1858 1647
refl 1857
law 1860
subst 1859 418 1619 1704 1861
= 1855 801
refl 1854
law 1864
subst 1863 52 57 1728 1865
subst 1856 1857 1828 1862 1866
spec 1746 1 1752
subst 1853 1854 1828 1867 1868
= 1608 57
refl 1822
law 1871
subst 1870 365 1628 1767 1872
subst 1850 1851 1828 1869 1873
refl 1823
law 1875
subst 1849 1822 1828 1874 1876
subst 1827 1829 1775 1848 1877
refl 1824
law 1879
subst 1826 1823 1775 1878 1880
+ 1 1609
= 1610 1882
+ 1577 1823
refl 1884
law 1885
subst 1883 1577 1620 1698 1886
subst 1618 1824 1776 1881 1887
subst 1618 1776 1623 1821 1888
subst 1618 1623 1624 1773 1889
subst 1612 100 17 1617 1890
subst 1598 365 114 1607 1891
mp 1592 1593 1892
intro 1893
mp 1588 272 1894
intro 1895
gen 1896
mp 103 272 1897
intro 1898
dne 1899
mp 1582 272 1900
intro 1901
gen 1902
mp 118 272 1903
intro 1904
dne 1905
intro 1906
intro 1907
gen 1908
gen 1909
gen 1910
gen 1911
mp 132 1576 1912
intro 1913
= 115 17
imp 1915 76
all 1916
imp 1917 76
= 527 99
imp 1919 76
all 1920
imp 1921 76
+ 114 8
= 1923 17
spec 1920 8 272
+ 280 18
= 1926 1
= 1926 13
= 1 114
= 1 1496
refl 510
law 1931
subst 1930 510 99 272 1932
refl 99
law 1934
subst 1929 99 510 1933 1935
+ 1 1540
+ 1496 5
= 1 1938
= 1938 1
+ 17 280
+ 1941 5
= 1942 1
+ 5 587
spec 32 114 1515
+ 17 365
= 1946 25
+ 1 280
= 527 1948
spec 15 114 272
spec 1949 1 1950
refl 1550
law 1952
subst 1947 115 587 1951 1953
+ 1941 1
+ 17 527
= 1955 1956
spec 1526 114 1527
spec 1957 1 1958
subst 1943 1550 1944 1954 1959
subst 1943 1944 1937 1945 1960
= 1938 13
spec 1949 5 1950
refl 511
law 1964
subst 1962 510 1540 1963 1965
subst 1940 1549 1937 1961 1966
subst 1939 511 1937 1967 1965
+ 114 13
+ 280 398
= 1970 1
+ 1 510
+ 5 1496
= 1973 8
refl 1972
law 1975
subst 1974 510 1540 1963 1976
+ 290 8
+ 5 723
= 1978 1979
all 1980
spec 34 114 272
spec 1981 1 1982
spec 1043 5 1983
subst 1971 1972 1937 1977 1984
= 1926 527
refl 1923
law 1987
subst 1986 8 13 440 1988
subst 1927 1969 1937 1985 1989
subst 1927 1937 511 1968 1990
subst 1928 510 99 1936 1991
subst 1927 100 17 1617 1992
mp 1924 1925 1993
intro 1994
mp 1922 272 1995
intro 1996
gen 1997
mp 103 272 1998
intro 1999
dne 2000
mp 1918 272 2001
intro 2002
gen 2003
mp 103 272 2004
intro 2005
dne 2006
intro 2007
intro 2008
gen 2009
gen 2010
gen 2011
mp 113 1914 2012
intro 2013
spec 93 0 272
= 1138 1
subst 2016 5 1 272 1300
mp 928 2015 2017
intro 2018
intro 2019
gen 2020
gen 2021
mp 98 2014 2022
intro 2023
spec 87 1 272
spec 3 1 272
mp 3 2025 2026
intro 2027
gen 2028
mp 90 2024 2029
intro 2030
= 918 1
spec 82 0 272
mp 2032 2033 933
intro 2034
gen 2035
mp 85 2031 2036
intro 2037
* 1 0
= 2039 0
spec 77 0 272
mul0 1
law 2042
mp 2040 2041 2043
intro 2044
gen 2045
mp 80 2038 2046
intro 2047
* 471 5
= 2049 1
* 1 18
* 5 471
= 2052 1
+ 1725 57
+ 1589 1636
= 2055 1
+ 63 57
+ 122 1636
+ 122 1
= 2058 2059
spec 59 1 272
spec 58 5 2061
refl 2057
law 2063
subst 2060 57 52 2062 2064
+ 1 1636
= 2055 2066
spec 58 17 2061
refl 2054
law 2069
subst 2067 1725 63 2068 2070
subst 2056 2057 70 2065 2071
* 5 100
+ 1589 52
= 2073 2074
spec 67 1 272
spec 66 17 2076
spec 2075 5 2077
subst 2053 2054 70 2072 2078
* 471 1
* 1 471
= 2080 2081
spec 59 18 272
spec 2082 1 2083
subst 2050 2051 70 2079 2084
gen 2085
gen 2086
gen 2087
mp 74 2048 2088
intro 2089
* 17 1280
* 17 160
+ 62 2092
= 2091 2093
imp 65 2094
all 2095
* 5 918
* 5 0
+ 52 2098
= 2097 2099
ind 65
* 17 927
= 2102 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2106 2107
* 17 0
= 1 2109
mul0 5
law 2111
refl 2098
law 2113
subst 2110 2098 0 2112 2114
refl 2105
law 2116
subst 2108 0 2098 2115 2117
= 1 2106
add0 52
law 2120
subst 2119 2105 52 2121 2117
subst 2104 2105 2099 2118 2122
= 2102 63
refl 2097
law 2125
subst 2124 918 1 933 2126
subst 2103 52 2099 2123 2127
mp 2100 2101 2128
* 99 1294
= 2130 1
* 17 9
s 18
* 99 2133
= 2134 1
+ 61 17
* 99 18
+ 2137 99
= 2138 1
+ 64 17
* 99 17
+ 2141 122
+ 2142 99
= 2143 1
+ 63 17
+ 62 2145
+ 122 99
+ 2141 2147
+ 2141 1
= 2148 2149
* 99 6
= 1 2151
mulS 17 1
law 2153
refl 2092
law 2155
subst 2152 2092 2145 2154 2156
refl 2146
law 2158
subst 2150 2145 2092 2157 2159
+ 2142 1
+ 2141 2059
= 2161 2162
* 114 99
+ 2164 5
+ 2165 1
+ 2164 8
= 2166 2167
all 2168
spec 23 62 272
spec 2169 63 2170
spec 2163 17 2171
subst 2144 2146 2093 2160 2172
= 2138 1020
refl 2136
law 2175
subst 2174 61 64 272 2176
subst 2139 2140 2093 2173 2177
mulS 17 8
law 2179
subst 2135 2136 2093 2178 2180
= 2130 208
addS 5 1
law 2183
refl 2091
law 2185
subst 2182 1280 9 2184 2186
subst 2131 2132 2093 2181 2187
intro 2188
gen 2189
mp 2096 2129 2190
gen 2191
gen 2192
mp 68 2090 2193
intro 2194
* 5 160
* 160 5
= 2196 2197
imp 58 2198
all 2199
= 2039 48
ind 58
= 2098 1
* 0 5
= 1 2204
spec 49 1 272
refl 48
law 2207
subst 2205 48 0 2206 2208
subst 2203 0 48 2209 2043
mp 2201 2202 2210
* 17 6
= 2212 1
+ 52 5
+ 62 17
= 2215 1
+ 57 5
* 6 17
= 1 2218
spec 55 1 272
spec 54 5 2220
refl 2197
law 2222
subst 2219 2197 2217 2221 2223
= 2215 42
refl 2214
law 2226
subst 2225 52 57 272 2227
subst 2216 2217 2197 2224 2228
mulS 5 1
law 2230
subst 2213 2214 2197 2229 2231
intro 2232
gen 2233
mp 2200 2211 2234
gen 2235
mp 60 2195 2236
intro 2237
* 6 160
+ 2196 160
= 2239 2240
imp 54 2241
all 2242
* 160 0
+ 2039 0
= 2244 2245
ind 54
* 6 0
= 2248 1
= 0 1
+ 2098 0
= 1 2251
add0 2039
law 2253
refl 2245
law 2255
subst 2252 2245 2039 2254 2256
= 1 2098
refl 2039
law 2259
subst 2258 2039 0 2043 2260
subst 2250 2039 2245 2257 2261
mul0 160
law 2263
subst 2249 0 2245 2262 2264
mp 2246 2247 2265
* 143 6
= 2267 1
+ 51 6
* 143 5
+ 2270 143
= 2271 1
+ 53 6
+ 62 5
+ 2274 143
= 2275 1
+ 53 5
s 2277
+ 2274 17
s 2279
= 2280 1
+ 2214 1
s 2282
+ 2215 5
s 2284
= 2285 1
+ 2214 160
+ 2215 6
= 2288 1282
= 1 2212
refl 2196
law 2291
subst 2290 2196 2214 2231 2292
refl 2287
law 2294
subst 2289 2214 2196 2293 2295
= 1 2288
addS 2214 1
law 2298
subst 2297 2287 2283 2299 2295
subst 2286 2287 2240 2296 2300
= 2280 160
+ 2274 1
+ 2107 5
= 2303 2304
+ 2141 5
+ 2306 1
+ 2149 5
= 2307 2308
all 2309
spec 29 52 272
spec 2310 1 2311
spec 2305 5 2312
refl 2278
law 2314
subst 2302 2277 2282 2313 2315
subst 2281 2283 2240 2301 2316
addS 53 5
law 2318
subst 2276 2278 2240 2317 2319
= 2271 1286
refl 2269
law 2322
subst 2321 51 53 272 2323
subst 2272 2273 2240 2320 2324
mulS 6 1
law 2326
subst 2268 2269 2240 2325 2327
intro 2328
gen 2329
mp 2243 2266 2330
gen 2331
mp 56 2238 2332
intro 2333
* 0 160
= 2335 0
imp 49 2336
all 2337
* 0 0
= 2339 0
ind 49
mul0 0
law 2342
mp 2340 2341 2343
* 0 6
= 2345 1
+ 48 0
+ 2204 0
= 2348 1
add0 48
law 2350
subst 2349 48 0 272 2351
mulS 0 1
law 2353
subst 2346 2347 0 2352 2354
intro 2355
gen 2356
mp 2338 2344 2357
mp 50 2334 2358
intro 2359
= 100 25
= 99 17
imp 2361 2362
= 115 8
= 114 5
imp 2364 2365
all 2366
spec 40 17 272
spec 2367 5 2368
spec 2363 1 2369
= 133 1
= 1395 1
spec 14 5 1052
subst 2372 13 8 2373 272
subst 2371 42 8 2374 1438
mp 36 2370 2375
intro 2376
gen 2377
gen 2378
gen 2379
mp 47 2360 2380
intro 2381
+ 17 160
= 2383 1280
imp 2384 37
imp 38 2385
all 2386
= 927 918
imp 2388 91
ind 38
subst 2016 918 1 933 272
subst 986 927 1 2391 1303
intro 2392
mp 2389 2390 2393
= 1390 9
inj 25 8
law 2396
+ 99 6
= 2398 1
subst 2399 1280 9 2184 272
= 1 2398
addS 17 1
law 2402
refl 2383
law 2404
subst 2401 2383 1390 2403 2405
subst 1393 2383 9 2400 2406
mp 2395 2397 2407
mp 36 272 2408
intro 2409
intro 2410
gen 2411
mp 2387 2394 2412
gen 2413
gen 2414
mp 41 2382 2415
intro 2416
+ 99 18
= 2418 1
+ 471 5
= 2420 1
+ 398 1
+ 577 1
+ 17 100
= 2423 2424
spec 1526 17 1527
spec 2425 1 2426
= 2420 13
spec 1406 5 1407
refl 19
law 2430
subst 2428 18 398 2429 2431
subst 2421 2422 31 2427 2432
= 1 2420
+ 471 1
+ 99 25
= 2435 2436
= 511 1923
all 2438
spec 23 17 272
spec 2439 5 2440
spec 2437 1 2441
subst 2434 19 20 2442 2431
subst 2419 19 31 2433 2443
gen 2444
gen 2445
gen 2446
mp 35 2417 2447
intro 2448
+ 17 13
+ 133 17
= 1 2451
spec 2439 1 2440
spec 1525 5 2453
refl 26
law 2455
subst 2452 26 2450 2454 2456
= 2418 100
refl 20
law 2459
subst 2458 8 13 440 2460
subst 2419 2450 26 2457 2461
subst 2421 20 26 2462 2442
gen 2463
gen 2464
gen 2465
mp 30 2449 2466
intro 2467
+ 18 160
+ 17 1280
= 2469 2470
imp 21 2471
all 2472
+ 8 0
+ 5 918
= 2474 2475
ind 21
+ 18 0
= 2478 1
= 18 25
= 1 927
refl 918
law 2482
subst 2481 918 1 933 2483
refl 8
law 2485
subst 2480 1 918 2484 2486
add0 8
law 2488
subst 2479 8 2475 2487 2489
mp 2476 2477 2490
+ 471 6
= 2492 1
s 19
s 2420
= 2495 1
s 20
s 2418
= 2498 1
+ 17 9
+ 99 2133
= 2501 100
= 1 1294
subst 2503 1280 9 2184 1359
refl 2500
law 2505
subst 2502 9 1280 2504 2506
= 1 2501
addS 17 8
law 2509
subst 2508 2500 2497 2510 2506
subst 2499 2500 2470 2507 2511
= 2495 160
refl 2494
law 2514
subst 2513 19 20 272 2515
subst 2496 2497 2470 2512 2516
addS 18 1
law 2518
subst 2493 2494 2470 2517 2519
intro 2520
gen 2521
mp 2473 2491 2522
gen 2523
gen 2524
mp 24 2468 2525
intro 2526
+ 160 5
= 1280 2528
imp 14 2529
all 2530
= 918 2
ind 14
= 1 512
refl 2
law 2535
subst 2534 2 1 2026 2536
subst 928 1 2 2537 933
mp 2532 2533 2538
= 2133 1
s 13
+ 6 17
= 1 2542
spec 11 1 272
spec 10 5 2544
refl 2528
law 2546
subst 2543 2528 2541 2545 2547
= 2133 160
refl 9
law 2550
subst 2549 8 13 272 2551
subst 2540 2541 2528 2548 2552
subst 1295 9 2528 2553 2184
intro 2554
gen 2555
mp 2531 2539 2556
gen 2557
mp 16 2527 2558
intro 2559
+ 6 160
s 1280
= 2561 2562
imp 10 2563
all 2564
+ 160 0
= 2566 1057
ind 10
+ 6 0
= 2569 1
subst 1247 1 918 2484 1269
add0 160
law 2572
subst 2570 160 1057 2571 2573
mp 2567 2568 2574
+ 143 6
= 2576 1
s 7
s 1296
= 2579 1
s 9
s 2133
= 2582 160
refl 2581
law 2584
subst 2583 9 1280 2504 2585
= 2579 160
refl 2578
law 2588
subst 2587 7 9 272 2589
subst 2580 2581 2562 2586 2590
addS 6 1
law 2592
subst 2577 2578 2562 2591 2593
intro 2594
gen 2595
mp 2565 2575 2596
gen 2597
mp 12 2560 2598
intro 2599
+ 0 160
= 2601 160
imp 3 2602
all 2603
+ 0 0
= 2605 0
ind 3
add0 0
law 2608
mp 2606 2607 2609
+ 0 6
= 2611 1
s 2
s 512
= 2614 160
refl 2613
law 2616
subst 2615 2 1 272 2617
addS 0 1
law 2619
subst 2612 2613 160 2618 2620
intro 2621
gen 2622
mp 2604 2610 2623
mp 4 2600 2624"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))))) :=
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
