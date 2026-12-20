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
= 26 9
imp 27 5
all 28
imp 29 5
= 26 0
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
= 52 99
imp 202 76
all 203
imp 204 76
= 52 17
imp 206 76
all 207
imp 208 76
s 0
= 1 210
imp 209 211
imp 205 212
all 213
imp 205 211
imp 209 215
all 216
imp 214 217
all 218
all 219
= 8 0
imp 221 76
all 222
imp 223 76
imp 224 158
all 225
* 99 1
= 227 17
imp 228 76
all 229
imp 230 76
= 227 18
imp 232 76
all 233
imp 234 76
= 227 5
imp 236 76
all 237
imp 238 76
imp 235 239
imp 231 240
all 241
all 242
all 243
= 52 114
imp 245 76
all 246
imp 247 76
imp 248 215
all 249
imp 217 250
imp 92 251
all 252
all 253
all 254
imp 235 231
imp 239 256
all 257
all 258
all 259
imp 250 217
imp 92 261
all 262
all 263
all 264
imp 104 92
imp 191 158
imp 267 76
imp 266 268
imp 269 76
imp 270 214
all 271
imp 217 272
imp 272 217
hyp
imp 270 76
all 276
spec 200 1 275
spec 199 5 278
imp 248 211
imp 205 280
all 281
v n5
= 52 283
imp 284 76
all 285
imp 286 76
imp 287 212
all 288
imp 287 211
imp 209 290
all 291
imp 289 292
spec 219 17 275
spec 293 5 294
imp 209 280
all 296
imp 287 280
all 298
imp 297 299
imp 101 300
= 115 5
v n6
= 52 303
imp 304 76
all 305
imp 306 76
imp 307 215
all 308
imp 217 309
imp 302 310
all 311
spec 254 17 275
spec 312 5 313
spec 301 1 314
mp 92 315 275
imp 248 212
all 317
imp 318 297
spec 219 5 275
spec 319 1 320
imp 119 101
= 100 114
imp 323 76
all 324
imp 325 76
imp 326 158
imp 327 76
imp 322 328
imp 329 76
imp 330 318
spec 331 1 275
mp 270 332 275
mp 214 321 333
mp 217 316 334
mp 250 295 335
intro 336
mp 266 275 275
intro 338
intro 339
mp 269 275 340
intro 341
dne 342
mp 104 343 275
mp 92 337 344
mp 282 275 345
intro 346
gen 347
mp 277 279 348
intro 349
dne 350
intro 351
mp 274 275 352
spec 219 1 275
spec 218 5 354
imp 299 297
imp 101 356
imp 309 217
imp 302 358
all 359
spec 264 17 275
spec 360 5 361
spec 357 1 362
mp 92 363 275
spec 319 17 320
mp 282 365 275
mp 250 364 366
mp 217 355 367
intro 368
mp 92 369 344
intro 370
gen 371
intro 372
mp 273 353 373
intro 374
intro 375
gen 376
gen 377
intro 378
spec 298 1 275
+ 114 17
= 52 381
imp 382 76
all 383
imp 384 76
= 63 5
imp 386 76
all 387
imp 388 76
+ 283 5
= 63 390
imp 391 76
all 392
imp 393 76
= 63 283
imp 395 76
all 396
imp 397 76
imp 394 398
imp 389 399
spec 259 1 275
spec 258 99 401
spec 400 5 402
mp 209 403 275
= 1 381
refl 133
law 406
subst 405 133 17 275 407
subst 389 17 133 408 275
mp 385 404 409
mp 248 380 410
mp 205 411 275
intro 412
intro 413
gen 414
intro 415
intro 416
gen 417
gen 418
gen 419
mp 265 379 420
intro 421
+ 5 17
= 227 423
imp 424 76
all 425
imp 426 76
* 114 1
= 428 17
imp 429 76
all 430
imp 431 76
= 428 18
imp 433 76
all 434
imp 435 76
= 428 5
imp 437 76
all 438
imp 439 76
imp 436 440
imp 432 441
* 283 1
= 443 17
imp 444 76
all 445
imp 446 76
= 443 18
imp 448 76
all 449
imp 450 76
= 443 5
imp 452 76
all 453
imp 454 76
imp 451 455
imp 447 456
all 457
spec 243 17 275
spec 458 1 459
spec 442 5 460
mp 239 461 275
= 25 42
spec 15 5 275
spec 463 1 464
subst 440 8 13 465 275
mp 427 462 466
intro 467
intro 468
gen 469
gen 470
gen 471
mp 260 422 472
intro 473
spec 281 1 275
imp 394 389
imp 398 476
spec 243 1 275
spec 242 99 478
spec 477 5 479
mp 248 480 275
mp 385 481 409
mp 209 475 482
mp 205 483 275
intro 484
intro 485
gen 486
intro 487
intro 488
gen 489
gen 490
gen 491
mp 255 474 492
intro 493
+ 99 17
= 428 495
imp 496 76
all 497
= 443 99
imp 499 76
all 500
imp 501 76
+ 114 99
+ 503 1
= 504 114
imp 505 76
all 506
imp 507 76
= 17 0
* 303 1
= 510 5
imp 511 76
all 512
imp 513 76
= 1 99
refl 17
law 516
subst 515 17 0 275 517
spec 79 114 275
subst 514 0 17 518 519
intro 520
= 100 0
imp 522 76
all 523
imp 524 76
spec 225 17 275
+ 99 114
+ 527 1
+ 0 114
= 528 529
imp 530 76
all 531
imp 532 76
+ 114 5
+ 534 1
+ 0 5
= 535 536
imp 537 76
all 538
imp 539 76
= 115 0
imp 541 76
all 542
imp 543 76
imp 540 544
+ 390 1
= 546 18
imp 547 76
all 548
imp 549 76
+ 283 1
= 551 17
imp 552 76
all 553
imp 554 76
imp 550 555
all 556
spec 141 17 275
spec 557 0 558
spec 545 99 559
= 504 529
imp 561 76
all 562
imp 563 76
= 528 503
imp 565 76
all 566
imp 567 76
+ 114 283
+ 569 1
+ 283 114
= 570 571
imp 572 76
all 573
imp 574 76
+ 571 1
= 576 5
imp 577 76
all 578
imp 579 76
= 570 5
imp 581 76
all 582
imp 583 76
imp 580 584
imp 575 585
+ 0 99
+ 283 303
+ 588 1
= 589 17
imp 590 76
all 591
imp 592 76
= 589 5
imp 594 76
all 595
imp 596 76
imp 95 597
imp 593 598
all 599
+ 17 99
spec 112 601 275
spec 600 495 602
spec 586 587 603
= 601 495
= 527 1
imp 606 584
spec 97 601 275
spec 607 495 608
= 1 503
+ 1 114
= 115 611
spec 15 99 275
spec 612 17 613
refl 495
law 615
subst 610 495 601 614 616
mp 605 609 617
mp 568 604 618
= 115 529
imp 620 76
all 621
imp 622 76
= 576 283
imp 624 76
all 625
imp 626 76
= 551 5
imp 628 76
all 629
imp 630 76
imp 631 580
imp 627 632
+ 303 283
+ 634 1
= 635 17
imp 636 76
all 637
imp 638 76
= 635 5
imp 640 76
all 641
imp 642 76
imp 95 643
imp 639 644
all 645
spec 112 495 275
spec 646 99 647
spec 633 587 648
mp 508 649 275
= 99 587
= 114 1
imp 652 631
spec 97 99 275
spec 653 587 654
= 1 529
spec 3 99 275
refl 587
law 658
subst 656 587 99 657 659
mp 651 655 660
mp 623 650 661
mp 564 619 662
mp 533 560 663
mp 525 526 664
mp 509 521 665
intro 666
* 283 5
+ 668 1
= 669 114
imp 670 76
all 671
imp 672 76
= 504 668
imp 674 76
all 675
imp 676 76
* 303 17
= 576 678
imp 679 76
all 680
imp 681 76
+ 678 1
= 683 5
imp 684 76
all 685
imp 686 76
imp 687 580
imp 682 688
spec 646 428 647
spec 689 99 690
= 495 428
= 503 1
imp 693 580
spec 97 495 275
spec 694 428 695
= 1 668
refl 428
law 698
subst 697 428 495 275 699
mp 692 696 700
mp 677 691 701
* 283 17
+ 703 1
= 704 114
imp 705 76
all 706
imp 707 76
= 669 703
imp 709 76
all 710
imp 711 76
* 303 99
= 683 713
imp 714 76
all 715
imp 716 76
+ 713 1
= 718 5
imp 719 76
all 720
imp 721 76
imp 722 687
imp 717 723
v n7
* 725 99
+ 726 1
= 727 17
imp 728 76
all 729
imp 730 76
= 727 5
imp 732 76
all 733
imp 734 76
imp 95 735
imp 731 736
all 737
* 114 5
spec 112 428 275
spec 738 739 740
spec 724 99 741
= 551 283
imp 743 76
all 744
imp 745 76
+ 303 1
= 747 303
imp 748 76
all 749
imp 750 76
* 303 5
= 683 752
imp 753 76
all 754
imp 755 76
imp 95 756
imp 751 757
+ 725 1
= 759 725
imp 760 76
all 761
imp 762 76
* 725 17
+ 764 1
* 725 5
= 765 766
imp 767 76
all 768
imp 769 76
imp 95 770
imp 763 771
all 772
v n8
+ 774 1
= 775 99
imp 776 76
all 777
imp 778 76
* 774 17
+ 780 1
= 781 122
imp 782 76
all 783
imp 784 76
imp 95 785
imp 779 786
all 787
all 788
spec 131 114 275
spec 789 114 790
spec 773 1 791
spec 758 5 792
spec 84 114 275
mp 746 793 794
imp 108 76
= 8 99
imp 797 76
all 798
imp 799 76
imp 796 800
spec 173 5 275
spec 801 1 802
mp 167 803 275
mp 171 795 804
mp 712 742 805
= 739 99
= 703 1
imp 808 722
spec 97 739 275
spec 809 99 810
mp 807 811 275
mp 708 806 812
mp 673 702 813
mp 508 667 814
mp 502 275 815
intro 816
= 510 114
imp 818 76
all 819
imp 820 76
spec 819 1 275
+ 114 443
= 823 503
+ 1 752
= 825 611
= 752 114
imp 826 827
+ 1 764
= 829 13
= 764 5
imp 830 831
all 832
spec 46 443 275
spec 833 99 834
spec 828 114 835
+ 283 752
= 837 1
+ 703 443
+ 713 752
= 840 1
* 283 25
* 303 133
= 843 1
= 843 510
refl 842
law 846
subst 845 25 5 275 847
subst 844 668 503 275 848
= 1 843
* 303 100
+ 713 510
= 851 852
* 725 8
* 725 1
+ 766 855
= 854 856
all 857
spec 67 283 275
spec 858 17 859
spec 853 1 860
subst 850 842 839 861 847
subst 841 842 503 849 862
= 837 825
= 1 713
refl 703
law 866
subst 865 703 114 275 867
refl 823
law 869
subst 864 114 703 868 870
subst 838 839 503 863 871
mp 824 836 872
mp 499 822 873
intro 874
mp 821 275 875
intro 876
gen 877
mp 94 275 878
intro 879
dne 880
mp 502 275 881
intro 882
mp 167 817 883
intro 884
dne 885
mp 502 275 886
intro 887
gen 888
mp 498 275 889
intro 890
dne 891
mp 432 275 892
intro 893
gen 894
mp 230 275 895
intro 896
dne 897
intro 898
intro 899
gen 900
gen 901
gen 902
mp 244 494 903
intro 904
spec 186 1 275
spec 185 0 906
mp 224 907 275
spec 89 1 275
mp 89 908 909
intro 910
gen 911
mp 226 905 912
intro 913
spec 249 1 275
mp 205 915 275
mp 209 916 275
intro 917
intro 918
gen 919
intro 920
gen 921
gen 922
mp 220 914 923
intro 924
imp 326 188
imp 119 158
imp 927 76
imp 926 928
imp 929 76
imp 930 76
all 931
imp 932 76
spec 931 1 275
intro 275
mp 192 275 935
mp 104 275 275
intro 937
dne 938
intro 939
mp 193 936 940
intro 941
mp 196 934 942
intro 943
mp 933 275 944
intro 945
gen 946
mp 170 804 947
intro 948
dne 949
mp 199 275 950
intro 951
+ 1 0
= 953 5
imp 171 954
= 0 0
imp 95 956
imp 957 76
imp 955 958
imp 959 76
spec 197 0 275
+ 5 0
= 962 1
spec 185 5 906
mp 171 964 275
mp 95 965 275
add0 1
law 967
subst 963 1 5 966 968
intro 969
mp 955 275 970
refl 0
law 972
intro 973
mp 957 971 974
intro 975
mp 960 961 976
intro 977
mp 199 275 978
intro 979
mp 167 952 980
intro 981
dne 982
gen 983
gen 984
mp 201 925 985
intro 986
= 144 17
imp 988 76
all 989
imp 990 76
spec 156 5 275
s 99
+ 993 1
= 994 17
imp 995 76
all 996
imp 997 76
= 994 5
imp 999 76
all 1000
imp 1001 76
imp 95 1002
imp 998 1003
s 114
+ 1005 1
= 1006 17
imp 1007 76
all 1008
imp 1009 76
= 1006 5
imp 1011 76
all 1012
imp 1013 76
imp 95 1014
imp 1010 1015
all 1016
spec 112 6 275
spec 1017 1 1018
spec 1004 5 1019
= 17 1
imp 1021 76
imp 1022 1002
imp 108 1023
spec 182 5 275
spec 1024 1 1025
mp 95 1026 275
mp 175 1027 275
mp 179 1020 1028
mp 171 1029 275
mp 991 992 1030
intro 1031
dne 1032
intro 1033
intro 1034
gen 1035
gen 1036
mp 187 987 1037
intro 1038
spec 165 1 275
mp 159 1040 275
= 1006 99
imp 1042 76
all 1043
imp 1044 76
spec 1043 1 275
+ 1005 5
= 1047 1
subst 515 17 133 408 517
= 1047 115
= 1 17
refl 5
law 1052
subst 1051 5 160 275 1053
+ 1 99
+ 210 1055
+ 99 160
+ 114 6
= 1 1058
= 1058 1
+ 210 1
+ 99 1061
+ 210 5
+ 114 1063
= 1064 1
+ 210 100
+ 210 534
= 1067 1061
spec 612 1 613
refl 1066
law 1070
subst 1068 100 1055 1069 1071
+ 114 1061
+ 210 115
= 1073 1074
+ 283 8
+ 5 551
= 1076 1077
all 1078
spec 34 99 275
spec 1079 210 1080
spec 1075 1 1081
subst 1065 1066 1056 1072 1082
= 1058 115
= 6 1
+ 1 210
spec 15 1 275
spec 14 210 1087
+ 5 210
= 1 1089
= 1089 1
s 953
s 962
= 1093 160
refl 1092
law 1095
subst 1094 953 1 968 1096
addS 1 0
law 1098
subst 1091 1092 160 1097 1099
refl 1086
law 1101
subst 1090 1086 160 1100 1102
subst 1085 1086 1061 1088 1103
refl 1057
law 1105
subst 1084 160 1061 1104 1106
subst 1060 1062 1056 1083 1107
subst 1059 1057 1056 1108 1106
+ 210 99
+ 1110 1
+ 210 114
+ 1112 5
= 1113 1
+ 1112 1
= 1115 1074
+ 1063 1
+ 210 8
= 1117 1118
all 1119
spec 23 210 275
spec 1120 99 1121
spec 1116 1 1122
subst 1114 1066 1056 1072 1123
= 1047 13
= 1005 1
+ 99 210
spec 612 210 613
+ 114 210
= 1 1129
= 1129 1
+ 99 0
s 1132
+ 114 0
s 1134
= 1135 160
add0 99
law 1137
refl 1133
law 1139
subst 1136 1132 99 1138 1140
addS 99 0
law 1142
subst 1131 1133 993 1141 1143
refl 1127
law 1145
subst 1130 1127 993 1144 1146
subst 1126 1127 1110 1128 1147
refl 994
law 1149
subst 1125 993 1110 1148 1150
subst 1048 1111 1056 1124 1151
subst 1048 1056 1057 1109 1152
subst 1050 160 5 1054 1153
subst 1048 133 17 1049 1154
mp 995 1046 1155
intro 1156
mp 1045 275 1157
intro 1158
gen 1159
mp 163 1041 1160
intro 1161
dne 1162
mp 998 275 1163
intro 1164
= 99 1
= 99 100
= 1 5
refl 1
law 1169
subst 1168 1 0 275 1170
= 1 1132
+ 17 0
add0 17
law 1174
refl 1173
law 1176
subst 1172 1173 17 1175 1177
subst 1167 0 1 1171 1178
subst 1166 25 5 275 1179
mp 37 275 1180
intro 1181
dne 1182
mp 998 275 1183
intro 1184
mp 159 1165 1185
intro 1186
dne 1187
mp 998 275 1188
intro 1189
gen 1190
mp 94 275 1191
intro 1192
dne 1193
intro 1194
intro 1195
gen 1196
gen 1197
mp 183 1039 1198
intro 1199
imp 179 76
= 8 143
imp 1202 76
all 1203
imp 1204 76
imp 1201 1205
all 1206
imp 173 1207
all 1208
imp 89 76
imp 1210 224
all 1211
ind 173
mp 89 275 909
intro 1214
dne 1215
intro 1216
gen 1217
mp 1212 1213 1218
= 25 993
imp 1220 76
all 1221
imp 1222 76
= 8 1005
imp 1224 76
all 1225
imp 1226 76
spec 150 1 275
spec 149 17 1228
imp 302 76
all 1230
imp 1231 76
imp 1232 76
= 8 114
imp 1234 76
all 1235
imp 1236 76
imp 1233 1237
spec 1238 1 275
= 1006 6
imp 1240 76
all 1241
imp 1242 76
imp 1232 1243
spec 150 17 275
spec 1244 1 1245
mp 108 1246 275
subst 1014 160 5 1054 1247
mp 998 275 1248
intro 1249
mp 796 1239 1250
mp 800 1229 1251
subst 1227 160 5 1054 1252
mp 1223 275 1253
intro 1254
gen 1255
mp 163 1041 1256
intro 1257
dne 1258
mp 1205 275 1259
intro 1260
= 8 993
imp 1262 76
all 1263
imp 1264 76
spec 89 6 275
subst 1265 0 1 1171 1266
mp 1205 275 1267
intro 1268
mp 159 1261 1269
intro 1270
dne 1271
intro 1272
gen 1273
intro 1274
gen 1275
mp 1209 1219 1276
mp 174 1200 1277
intro 1278
= 160 0
imp 1280 76
= 6 160
imp 1282 76
all 1283
imp 1284 76
imp 1281 1285
imp 165 1286
all 1287
imp 956 76
= 0 160
imp 1290 76
all 1291
imp 1292 76
imp 1289 1293
ind 165
mp 956 275 973
intro 1296
dne 1297
intro 1298
mp 1294 1295 1299
= 160 160
spec 1283 1 275
refl 160
law 1303
mp 1301 1302 1304
intro 1305
intro 1306
intro 1307
gen 1308
mp 1288 1300 1309
mp 166 1279 1310
intro 1311
nz 1
law 1313
+ 5 160
= 1315 962
+ 1 6
= 1317 953
= 6 0
imp 1318 1319
+ 1 143
= 1321 13
= 143 5
imp 1322 1323
all 1324
spec 46 160 275
spec 1325 0 1326
spec 1320 5 1327
+ 17 6
= 1329 1
+ 143 5
= 1331 1
= 1 1173
add0 5
law 1334
refl 962
law 1336
subst 1333 962 5 1335 1337
subst 1332 5 962 1338 275
+ 210 13
= 1 1331
+ 210 17
+ 1342 5
= 1343 1
+ 210 18
= 1345 1061
refl 1118
law 1347
subst 1346 8 13 465 1348
+ 1342 1
+ 210 25
= 1350 1351
spec 1120 5 1121
spec 1352 1 1353
subst 1344 1118 1340 1349 1354
= 1331 13
= 143 1
spec 463 210 464
+ 17 210
= 1 1359
= 1359 1
s 1173
= 1362 160
refl 1093
law 1364
subst 1363 962 5 1335 1365
addS 5 0
law 1367
subst 1361 1093 6 1366 1368
refl 1089
law 1370
subst 1360 1089 6 1369 1371
subst 1357 1089 1063 1358 1372
refl 7
law 1374
subst 1356 6 1063 1373 1375
subst 1332 1117 1340 1355 1376
subst 1341 7 1340 1377 1375
+ 5 1061
+ 17 1063
= 1380 1
+ 17 1061
= 1382 1351
+ 99 8
+ 5 100
= 1384 1385
all 1386
spec 34 5 275
spec 1387 210 1388
spec 1383 1 1389
subst 1381 1118 1340 1349 1390
= 1329 25
refl 1315
law 1393
subst 1392 160 1061 1104 1394
subst 1330 1379 1340 1391 1395
subst 1330 1340 7 1378 1396
subst 1330 7 962 1339 1397
mp 1316 1328 1398
mp 1280 1314 1399
mp 76 275 1400
intro 1401
gen 1402
mp 154 275 1403
intro 1404
dne 1405
intro 1406
gen 1407
mp 157 1312 1408
intro 1409
= 994 143
imp 1411 76
all 1412
imp 1413 76
spec 1412 1 275
+ 993 5
= 1416 160
= 1 133
refl 25
law 1419
subst 1418 25 5 275 1420
subst 1051 5 25 1421 1053
= 1416 1
+ 210 42
s 25
s 133
= 1 1426
= 1426 1
+ 42 210
+ 5 99
+ 1430 210
= 1431 1
+ 1 1342
= 1379 1118
spec 34 1 275
spec 33 210 1435
spec 1434 17 1436
+ 1 1359
+ 5 1127
= 1439 8
= 100 1055
spec 15 17 275
spec 1441 210 1442
refl 1438
law 1444
subst 1440 1359 1342 1443 1445
+ 1430 1
= 1447 1385
spec 23 1 275
spec 22 17 1449
spec 1448 210 1450
subst 1432 1438 1433 1446 1451
subst 1432 1433 1424 1437 1452
s 42
= 1 1431
+ 42 0
s 1456
+ 1430 0
s 1458
= 1459 160
add0 42
law 1461
refl 1457
law 1463
subst 1460 1456 42 1462 1464
addS 42 0
law 1466
subst 1432 1457 1454 1465 1467
refl 1429
law 1469
subst 1455 1429 1454 1468 1470
= 1426 160
spec 1441 1 1442
refl 1425
law 1474
subst 1472 25 42 1473 1475
subst 1428 1454 1429 1471 1476
subst 1428 1429 1424 1453 1477
subst 1427 1425 1424 1478 1475
+ 1110 5
= 1480 1
+ 210 133
= 1482 1061
refl 1351
law 1484
subst 1483 25 42 1473 1485
= 1111 1066
spec 1120 17 1121
spec 1487 1 1488
subst 1481 1351 1424 1486 1489
= 1416 13
= 993 1
= 1 1127
= 1127 1
= 1133 160
refl 1362
law 1496
subst 1495 1173 17 1175 1497
addS 17 0
law 1499
subst 1494 1362 143 1498 1500
refl 1359
law 1502
subst 1493 1359 143 1501 1503
subst 1492 1359 1342 1443 1504
refl 144
law 1506
subst 1491 143 1342 1505 1507
subst 1423 1350 1424 1490 1508
subst 1423 1424 1425 1479 1509
subst 1417 25 5 1422 1510
mp 145 1415 1511
intro 1512
mp 1414 275 1513
intro 1514
gen 1515
mp 94 275 1516
intro 1517
dne 1518
intro 1519
gen 1520
gen 1521
mp 151 1410 1522
intro 1523
spec 117 1 275
+ 100 5
= 1526 18
= 535 100
= 534 99
imp 1528 1529
+ 283 17
+ 1531 1
= 1532 8
= 1531 5
imp 1533 1534
all 1535
spec 40 100 275
spec 1536 17 1537
spec 1530 5 1538
+ 534 17
= 1540 1
+ 1 1430
+ 381 5
= 1 1543
= 1543 1
+ 17 114
+ 1546 5
= 1547 1
+ 5 1055
spec 1387 1 1388
spec 32 99 1550
+ 17 534
= 1552 25
refl 1385
law 1554
subst 1553 100 1055 1069 1555
+ 1546 1
+ 17 115
= 1557 1558
= 134 1384
all 1560
spec 23 5 275
spec 1561 99 1562
spec 1559 1 1563
subst 1548 1385 1549 1556 1564
subst 1548 1549 1542 1551 1565
= 1543 13
spec 612 5 613
refl 134
law 1569
subst 1567 133 1430 1568 1570
subst 1545 1447 1542 1566 1571
subst 1544 134 1542 1572 1570
+ 1055 5
+ 5 114
+ 1575 17
= 1576 1
+ 1 133
+ 5 381
= 1579 8
refl 1578
law 1581
subst 1580 133 1430 1568 1582
+ 1575 1
+ 5 115
= 1584 1585
spec 22 99 1449
spec 1586 5 1587
subst 1577 1578 1542 1583 1588
= 1540 42
refl 1526
law 1591
subst 1590 100 1055 1069 1592
subst 1541 1574 1542 1589 1593
subst 1541 1542 134 1573 1594
subst 1541 134 18 275 1595
mp 1527 1539 1596
mp 101 1525 1597
intro 1598
mp 119 275 1599
intro 1600
gen 1601
mp 137 275 1602
intro 1603
dne 1604
intro 1605
gen 1606
gen 1607
gen 1608
mp 142 1524 1609
intro 1610
* 283 99
+ 1612 1
= 1613 120
imp 1614 76
all 1615
imp 1616 76
* 303 114
+ 1618 1
= 1619 1612
imp 1620 76
all 1621
imp 1622 76
* 5 99
+ 1624 428
+ 1612 1625
= 1626 120
spec 1621 1625 275
* 17 114
+ 1629 57
+ 1618 1630
* 1 99
= 1631 1632
= 1 283
+ 303 17
= 1 1635
refl 390
law 1637
subst 1636 390 114 275 1638
refl 114
law 1640
subst 1634 114 390 1639 1641
* 1635 5
+ 1629 1643
+ 1618 1644
* 1635 1
= 1645 1646
= 1 534
refl 100
law 1649
subst 1648 100 17 275 1650
subst 515 17 100 1651 517
= 1645 1
* 1 283
* 99 283
+ 1624 1655
+ 1654 1656
+ 57 1657
* 390 100
* 1635 534
= 1 1660
= 1660 1
+ 5 283
* 1663 1055
+ 17 303
* 1665 1575
= 1666 1
+ 57 1624
+ 1654 1655
+ 1668 1669
* 5 17
+ 1671 1629
* 5 303
* 114 303
+ 1673 1674
+ 1672 1675
= 1676 1
+ 1624 1669
+ 57 1678
+ 1629 1675
+ 1671 1680
+ 1671 1
= 1681 1682
+ 1673 1
+ 1629 1684
+ 1629 1
+ 1673 1686
= 1685 1687
+ 1655 8
+ 1655 1
+ 5 1690
= 1689 1691
all 1692
spec 34 1624 275
spec 1693 1654 1694
spec 1688 1655 1695
refl 1679
law 1697
subst 1683 1678 1657 1696 1698
+ 1672 1
+ 1671 1686
= 1700 1701
* 17 99
+ 1703 5
+ 1704 1
+ 1703 8
= 1705 1706
all 1707
spec 23 57 275
spec 1708 1624 1709
spec 1702 1669 1710
subst 1677 1679 1658 1699 1711
* 5 1055
* 283 1055
+ 1713 1714
* 17 1575
* 303 1575
+ 1716 1717
= 1718 1
+ 1668 1714
+ 1672 1717
= 1721 1700
= 1717 1
+ 443 1612
+ 752 1618
= 1725 1
+ 1654 1612
+ 1673 1618
= 1728 1684
* 1 303
= 510 1730
spec 59 283 275
spec 1731 99 1732
refl 1727
law 1734
subst 1729 1612 1655 1733 1735
+ 1 1618
= 1725 1737
spec 1731 1 1732
refl 1724
law 1740
subst 1738 443 1654 1739 1741
subst 1726 1727 1669 1736 1742
* 303 8
+ 752 510
= 1744 1745
spec 858 1 859
spec 1746 99 1747
subst 1723 1724 1669 1743 1748
refl 1720
law 1750
subst 1722 1714 1669 1749 1751
+ 1 1717
= 1718 1753
= 1716 1
+ 52 1624
+ 62 1629
+ 1 1629
= 1757 1758
* 1 17
= 63 1760
spec 59 5 275
spec 1761 1 1762
refl 1756
law 1764
subst 1759 52 57 1763 1765
* 99 8
+ 122 227
= 1767 1768
all 1769
spec 67 5 275
spec 1770 1 1771
spec 65 99 1772
subst 1755 1756 1668 1766 1773
refl 1715
law 1775
subst 1754 1713 1668 1774 1776
subst 1719 1720 1670 1752 1777
* 1665 1
+ 63 510
= 1779 1780
* 133 1
+ 227 52
= 1782 1783
all 1784
spec 73 5 275
spec 1785 283 1786
spec 1781 1055 1787
subst 1667 1715 1670 1778 1788
subst 1667 1670 1658 1712 1789
* 1663 100
* 1665 534
= 1792 1779
refl 1791
law 1794
subst 1793 100 1055 1069 1795
* 1 534
= 1660 1797
+ 1 303
= 747 1799
spec 15 283 275
spec 1800 5 1801
refl 1659
law 1803
subst 1798 390 1663 1802 1804
subst 1662 1791 1664 1796 1805
subst 1662 1664 1658 1790 1806
subst 1661 1659 1658 1807 1804
+ 1654 1624
+ 57 1809
+ 1655 1810
+ 1673 1629
+ 1671 1812
+ 1674 1813
= 1814 1
+ 1655 1809
+ 57 1816
+ 1674 1812
+ 1671 1818
= 1819 1682
= 1818 1
+ 1655 1624
+ 1654 1822
+ 1674 1629
+ 1673 1824
= 1825 1684
+ 1674 1
+ 1 1674
= 1827 1828
spec 15 1655 275
spec 1829 1624 1830
refl 1823
law 1832
subst 1826 1822 1656 1831 1833
+ 1674 1684
+ 1673 1827
= 1835 1836
* 283 725
+ 1838 8
+ 1838 1
+ 5 1840
= 1839 1841
all 1842
spec 34 1655 275
spec 1843 1654 1844
spec 1837 1624 1845
subst 1821 1823 1657 1834 1846
refl 1817
law 1848
subst 1820 1816 1657 1847 1849
+ 1674 1682
+ 1671 1827
= 1851 1852
spec 1843 57 1844
spec 1853 1809 1854
subst 1815 1817 1658 1850 1855
* 390 1
+ 1624 1857
+ 1655 1858
+ 1674 1644
= 1860 1827
= 1644 1
+ 57 1654
+ 1624 1863
+ 1671 1673
+ 1629 1865
= 1866 1
+ 1624 1654
+ 57 1868
+ 1629 1673
+ 1671 1870
= 1871 1682
= 1686 1758
spec 15 1624 275
spec 1873 1654 1874
refl 1869
law 1876
subst 1872 1868 1809 1875 1877
+ 1629 1682
= 1879 1701
spec 1693 57 1694
spec 1880 1654 1881
subst 1867 1869 1810 1878 1882
= 1644 1686
= 1643 1
* 1663 1
* 1665 5
= 1887 1
+ 52 443
+ 62 752
= 1890 1
+ 57 443
+ 1671 752
= 1893 1682
refl 1892
law 1895
subst 1894 443 1654 1739 1896
= 1890 825
refl 1889
law 1899
subst 1898 52 57 1763 1900
subst 1891 1892 1863 1897 1901
spec 1781 1 1787
subst 1888 1889 1863 1902 1903
= 1643 57
refl 1857
law 1906
subst 1905 390 1663 1802 1907
subst 1885 1886 1863 1904 1908
refl 1858
law 1910
subst 1884 1857 1863 1909 1911
subst 1862 1864 1810 1883 1912
refl 1859
law 1914
subst 1861 1858 1810 1913 1915
+ 1 1644
= 1645 1917
+ 1612 1858
refl 1919
law 1920
subst 1918 1612 1655 1733 1921
subst 1653 1859 1811 1916 1922
subst 1653 1811 1658 1856 1923
subst 1653 1658 1659 1808 1924
subst 1647 100 17 1652 1925
subst 1633 390 114 1642 1926
mp 1627 1628 1927
intro 1928
mp 1623 275 1929
intro 1930
gen 1931
mp 103 275 1932
intro 1933
dne 1934
mp 1617 275 1935
intro 1936
gen 1937
mp 118 275 1938
intro 1939
dne 1940
intro 1941
intro 1942
gen 1943
gen 1944
gen 1945
gen 1946
mp 132 1611 1947
intro 1948
= 115 17
imp 1950 76
all 1951
imp 1952 76
= 551 99
imp 1954 76
all 1955
imp 1956 76
+ 114 8
= 1958 17
spec 1955 8 275
+ 283 18
= 1961 1
= 1961 13
= 1 114
= 1 1531
refl 534
law 1966
subst 1965 534 99 275 1967
refl 99
law 1969
subst 1964 99 534 1968 1970
+ 1 1575
+ 1531 5
= 1 1973
= 1973 1
+ 17 283
+ 1976 5
= 1977 1
+ 5 611
spec 32 114 1550
+ 17 390
= 1981 25
+ 1 283
= 551 1983
spec 15 114 275
spec 1984 1 1985
refl 1585
law 1987
subst 1982 115 611 1986 1988
+ 1976 1
+ 17 551
= 1990 1991
spec 1561 114 1562
spec 1992 1 1993
subst 1978 1585 1979 1989 1994
subst 1978 1979 1972 1980 1995
= 1973 13
spec 1984 5 1985
refl 535
law 1999
subst 1997 534 1575 1998 2000
subst 1975 1584 1972 1996 2001
subst 1974 535 1972 2002 2000
+ 114 13
+ 283 423
= 2005 1
+ 1 534
+ 5 1531
= 2008 8
refl 2007
law 2010
subst 2009 534 1575 1998 2011
+ 303 8
+ 5 747
= 2013 2014
all 2015
spec 34 114 275
spec 2016 1 2017
spec 1078 5 2018
subst 2006 2007 1972 2012 2019
= 1961 551
refl 1958
law 2022
subst 2021 8 13 465 2023
subst 1962 2004 1972 2020 2024
subst 1962 1972 535 2003 2025
subst 1963 534 99 1971 2026
subst 1962 100 17 1652 2027
mp 1959 1960 2028
intro 2029
mp 1957 275 2030
intro 2031
gen 2032
mp 103 275 2033
intro 2034
dne 2035
mp 1953 275 2036
intro 2037
gen 2038
mp 103 275 2039
intro 2040
dne 2041
intro 2042
intro 2043
gen 2044
gen 2045
gen 2046
mp 113 1949 2047
intro 2048
spec 93 0 275
= 1173 1
subst 2051 5 1 275 1335
mp 963 2050 2052
intro 2053
intro 2054
gen 2055
gen 2056
mp 98 2049 2057
intro 2058
spec 87 1 275
spec 3 1 275
mp 3 2060 2061
intro 2062
gen 2063
mp 90 2059 2064
intro 2065
= 953 1
spec 82 0 275
mp 2067 2068 968
intro 2069
gen 2070
mp 85 2066 2071
intro 2072
* 1 0
= 2074 0
spec 77 0 275
mul0 1
law 2077
mp 2075 2076 2078
intro 2079
gen 2080
mp 80 2073 2081
intro 2082
* 495 5
= 2084 1
* 1 18
* 5 495
= 2087 1
+ 1760 57
+ 1624 1671
= 2090 1
+ 63 57
+ 122 1671
+ 122 1
= 2093 2094
spec 59 1 275
spec 58 5 2096
refl 2092
law 2098
subst 2095 57 52 2097 2099
+ 1 1671
= 2090 2101
spec 58 17 2096
refl 2089
law 2104
subst 2102 1760 63 2103 2105
subst 2091 2092 70 2100 2106
* 5 100
+ 1624 52
= 2108 2109
spec 67 1 275
spec 66 17 2111
spec 2110 5 2112
subst 2088 2089 70 2107 2113
* 495 1
* 1 495
= 2115 2116
spec 59 18 275
spec 2117 1 2118
subst 2085 2086 70 2114 2119
gen 2120
gen 2121
gen 2122
mp 74 2083 2123
intro 2124
* 17 1315
* 17 160
+ 62 2127
= 2126 2128
imp 65 2129
all 2130
* 5 953
* 5 0
+ 52 2133
= 2132 2134
ind 65
* 17 962
= 2137 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2141 2142
* 17 0
= 1 2144
mul0 5
law 2146
refl 2133
law 2148
subst 2145 2133 0 2147 2149
refl 2140
law 2151
subst 2143 0 2133 2150 2152
= 1 2141
add0 52
law 2155
subst 2154 2140 52 2156 2152
subst 2139 2140 2134 2153 2157
= 2137 63
refl 2132
law 2160
subst 2159 953 1 968 2161
subst 2138 52 2134 2158 2162
mp 2135 2136 2163
* 99 1329
= 2165 1
* 17 9
s 18
* 99 2168
= 2169 1
+ 61 17
* 99 18
+ 2172 99
= 2173 1
+ 64 17
* 99 17
+ 2176 122
+ 2177 99
= 2178 1
+ 63 17
+ 62 2180
+ 122 99
+ 2176 2182
+ 2176 1
= 2183 2184
* 99 6
= 1 2186
mulS 17 1
law 2188
refl 2127
law 2190
subst 2187 2127 2180 2189 2191
refl 2181
law 2193
subst 2185 2180 2127 2192 2194
+ 2177 1
+ 2176 2094
= 2196 2197
* 114 99
+ 2199 5
+ 2200 1
+ 2199 8
= 2201 2202
all 2203
spec 23 62 275
spec 2204 63 2205
spec 2198 17 2206
subst 2179 2181 2128 2195 2207
= 2173 1055
refl 2171
law 2210
subst 2209 61 64 275 2211
subst 2174 2175 2128 2208 2212
mulS 17 8
law 2214
subst 2170 2171 2128 2213 2215
= 2165 227
addS 5 1
law 2218
refl 2126
law 2220
subst 2217 1315 9 2219 2221
subst 2166 2167 2128 2216 2222
intro 2223
gen 2224
mp 2131 2164 2225
gen 2226
gen 2227
mp 68 2125 2228
intro 2229
* 5 160
* 160 5
= 2231 2232
imp 58 2233
all 2234
= 2074 48
ind 58
= 2133 1
* 0 5
= 1 2239
spec 49 1 275
refl 48
law 2242
subst 2240 48 0 2241 2243
subst 2238 0 48 2244 2078
mp 2236 2237 2245
* 17 6
= 2247 1
+ 52 5
+ 62 17
= 2250 1
+ 57 5
* 6 17
= 1 2253
spec 55 1 275
spec 54 5 2255
refl 2232
law 2257
subst 2254 2232 2252 2256 2258
= 2250 42
refl 2249
law 2261
subst 2260 52 57 275 2262
subst 2251 2252 2232 2259 2263
mulS 5 1
law 2265
subst 2248 2249 2232 2264 2266
intro 2267
gen 2268
mp 2235 2246 2269
gen 2270
mp 60 2230 2271
intro 2272
* 6 160
+ 2231 160
= 2274 2275
imp 54 2276
all 2277
* 160 0
+ 2074 0
= 2279 2280
ind 54
* 6 0
= 2283 1
= 0 1
+ 2133 0
= 1 2286
add0 2074
law 2288
refl 2280
law 2290
subst 2287 2280 2074 2289 2291
= 1 2133
refl 2074
law 2294
subst 2293 2074 0 2078 2295
subst 2285 2074 2280 2292 2296
mul0 160
law 2298
subst 2284 0 2280 2297 2299
mp 2281 2282 2300
* 143 6
= 2302 1
+ 51 6
* 143 5
+ 2305 143
= 2306 1
+ 53 6
+ 62 5
+ 2309 143
= 2310 1
+ 53 5
s 2312
+ 2309 17
s 2314
= 2315 1
+ 2249 1
s 2317
+ 2250 5
s 2319
= 2320 1
+ 2249 160
+ 2250 6
= 2323 1317
= 1 2247
refl 2231
law 2326
subst 2325 2231 2249 2266 2327
refl 2322
law 2329
subst 2324 2249 2231 2328 2330
= 1 2323
addS 2249 1
law 2333
subst 2332 2322 2318 2334 2330
subst 2321 2322 2275 2331 2335
= 2315 160
+ 2309 1
+ 2142 5
= 2338 2339
+ 2176 5
+ 2341 1
+ 2184 5
= 2342 2343
all 2344
spec 29 52 275
spec 2345 1 2346
spec 2340 5 2347
refl 2313
law 2349
subst 2337 2312 2317 2348 2350
subst 2316 2318 2275 2336 2351
addS 53 5
law 2353
subst 2311 2313 2275 2352 2354
= 2306 1321
refl 2304
law 2357
subst 2356 51 53 275 2358
subst 2307 2308 2275 2355 2359
mulS 6 1
law 2361
subst 2303 2304 2275 2360 2362
intro 2363
gen 2364
mp 2278 2301 2365
gen 2366
mp 56 2273 2367
intro 2368
* 0 160
= 2370 0
imp 49 2371
all 2372
* 0 0
= 2374 0
ind 49
mul0 0
law 2377
mp 2375 2376 2378
* 0 6
= 2380 1
+ 48 0
+ 2239 0
= 2383 1
add0 48
law 2385
subst 2384 48 0 275 2386
mulS 0 1
law 2388
subst 2381 2382 0 2387 2389
intro 2390
gen 2391
mp 2373 2379 2392
mp 50 2369 2393
intro 2394
= 100 25
= 99 17
imp 2396 2397
= 115 8
= 114 5
imp 2399 2400
all 2401
spec 40 17 275
spec 2402 5 2403
spec 2398 1 2404
= 133 1
= 1430 1
spec 14 5 1087
subst 2407 13 8 2408 275
subst 2406 42 8 2409 1473
mp 36 2405 2410
intro 2411
gen 2412
gen 2413
gen 2414
mp 47 2395 2415
intro 2416
+ 17 160
= 2418 1315
imp 2419 37
imp 38 2420
all 2421
= 962 953
imp 2423 91
ind 38
subst 2051 953 1 968 275
subst 1021 962 1 2426 1338
intro 2427
mp 2424 2425 2428
= 1425 9
inj 25 8
law 2431
+ 99 6
= 2433 1
subst 2434 1315 9 2219 275
= 1 2433
addS 17 1
law 2437
refl 2418
law 2439
subst 2436 2418 1425 2438 2440
subst 1428 2418 9 2435 2441
mp 2430 2432 2442
mp 36 275 2443
intro 2444
intro 2445
gen 2446
mp 2422 2429 2447
gen 2448
gen 2449
mp 41 2417 2450
intro 2451
+ 99 18
= 2453 1
+ 495 5
= 2455 1
+ 423 1
+ 601 1
+ 17 100
= 2458 2459
spec 1561 17 1562
spec 2460 1 2461
= 2455 13
spec 1441 5 1442
refl 19
law 2465
subst 2463 18 423 2464 2466
subst 2456 2457 31 2462 2467
= 1 2455
+ 495 1
+ 99 25
= 2470 2471
= 535 1958
all 2473
spec 23 17 275
spec 2474 5 2475
spec 2472 1 2476
subst 2469 19 20 2477 2466
subst 2454 19 31 2468 2478
gen 2479
gen 2480
gen 2481
mp 35 2452 2482
intro 2483
+ 17 13
+ 133 17
= 1 2486
spec 2474 1 2475
spec 1560 5 2488
refl 26
law 2490
subst 2487 26 2485 2489 2491
= 2453 100
refl 20
law 2494
subst 2493 8 13 465 2495
subst 2454 2485 26 2492 2496
subst 2456 20 26 2497 2477
gen 2498
gen 2499
gen 2500
mp 30 2484 2501
intro 2502
+ 18 160
+ 17 1315
= 2504 2505
imp 21 2506
all 2507
+ 8 0
+ 5 953
= 2509 2510
ind 21
+ 18 0
= 2513 1
= 18 25
= 1 962
refl 953
law 2517
subst 2516 953 1 968 2518
refl 8
law 2520
subst 2515 1 953 2519 2521
add0 8
law 2523
subst 2514 8 2510 2522 2524
mp 2511 2512 2525
+ 495 6
= 2527 1
s 19
s 2455
= 2530 1
s 20
s 2453
= 2533 1
+ 17 9
+ 99 2168
= 2536 100
= 1 1329
subst 2538 1315 9 2219 1394
refl 2535
law 2540
subst 2537 9 1315 2539 2541
= 1 2536
addS 17 8
law 2544
subst 2543 2535 2532 2545 2541
subst 2534 2535 2505 2542 2546
= 2530 160
refl 2529
law 2549
subst 2548 19 20 275 2550
subst 2531 2532 2505 2547 2551
addS 18 1
law 2553
subst 2528 2529 2505 2552 2554
intro 2555
gen 2556
mp 2508 2526 2557
gen 2558
gen 2559
mp 24 2503 2560
intro 2561
+ 160 5
= 1315 2563
imp 14 2564
all 2565
= 953 2
ind 14
= 1 536
refl 2
law 2570
subst 2569 2 1 2061 2571
subst 963 1 2 2572 968
mp 2567 2568 2573
= 2168 1
s 13
+ 6 17
= 1 2577
spec 11 1 275
spec 10 5 2579
refl 2563
law 2581
subst 2578 2563 2576 2580 2582
= 2168 160
refl 9
law 2585
subst 2584 8 13 275 2586
subst 2575 2576 2563 2583 2587
subst 1330 9 2563 2588 2219
intro 2589
gen 2590
mp 2566 2574 2591
gen 2592
mp 16 2562 2593
intro 2594
+ 6 160
s 1315
= 2596 2597
imp 10 2598
all 2599
+ 160 0
= 2601 1092
ind 10
+ 6 0
= 2604 1
subst 1282 1 953 2519 1304
add0 160
law 2607
subst 2605 160 1092 2606 2608
mp 2602 2603 2609
+ 143 6
= 2611 1
s 7
s 1331
= 2614 1
s 9
s 2168
= 2617 160
refl 2616
law 2619
subst 2618 9 1315 2539 2620
= 2614 160
refl 2613
law 2623
subst 2622 7 9 275 2624
subst 2615 2616 2597 2621 2625
addS 6 1
law 2627
subst 2612 2613 2597 2626 2628
intro 2629
gen 2630
mp 2600 2610 2631
gen 2632
mp 12 2595 2633
intro 2634
+ 0 160
= 2636 160
imp 3 2637
all 2638
+ 0 0
= 2640 0
ind 3
add0 0
law 2643
mp 2641 2642 2644
+ 0 6
= 2646 1
s 2
s 536
= 2649 160
refl 2648
law 2651
subst 2650 2 1 275 2652
addS 0 1
law 2654
subst 2647 2648 160 2653 2655
intro 2656
gen 2657
mp 2639 2645 2658
mp 4 2635 2659"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))))) :=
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
