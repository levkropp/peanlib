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
v n4
= 26 31
imp 32 5
all 33
imp 34 5
s 20
= 1 36
imp 35 37
imp 30 38
all 39
imp 25 40
all 41
= 26 9
imp 43 5
all 44
imp 45 5
imp 46 37
imp 30 47
all 48
imp 42 49
imp 49 42
imp 51 5
imp 50 52
imp 53 5
imp 8 54
all 55
all 56"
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
= 25 109
imp 198 86
all 199
imp 200 86
imp 201 178
imp 114 168
imp 203 86
imp 202 204
imp 205 86
imp 206 86
all 207
imp 208 86
all 209
all 210
= 8 0
imp 212 86
all 213
imp 214 86
imp 215 168
all 216
* 109 1
= 218 17
imp 219 86
all 220
imp 221 86
= 218 18
imp 223 86
all 224
imp 225 86
= 218 5
imp 227 86
all 228
imp 229 86
imp 226 230
imp 222 231
all 232
all 233
all 234
imp 226 222
imp 230 236
all 237
all 238
all 239
+ 17 132
+ 0 218
= 241 242
imp 243 86
all 244
imp 245 86
imp 246 86
all 247
imp 248 86
= 67 5
imp 250 86
all 251
imp 252 86
imp 249 253
all 254
all 255
v n5
* 257 5
+ 124 258
* 257 1
+ 109 260
= 259 261
imp 262 86
all 263
imp 264 86
imp 265 86
all 266
imp 267 86
+ 109 258
+ 17 260
= 269 270
imp 271 86
all 272
imp 273 86
imp 274 86
all 275
imp 276 86
= 259 270
imp 278 86
all 279
imp 280 86
imp 281 86
all 282
imp 283 86
imp 277 284
imp 268 285
all 286
all 287
all 288
all 289
* 124 5
+ 109 291
* 124 1
+ 17 293
= 292 294
imp 295 86
all 296
imp 297 86
imp 298 86
all 299
imp 300 86
+ 17 291
+ 109 293
= 302 303
imp 304 86
all 305
imp 306 86
imp 307 86
all 308
imp 309 86
imp 301 310
all 311
all 312
all 313
= 293 109
imp 315 86
all 316
imp 317 86
imp 301 277
imp 318 319
all 320
all 321
all 322
all 323
imp 253 249
all 325
all 326
= 56 109
imp 328 86
all 329
imp 330 86
= 56 124
imp 332 86
all 333
imp 334 86
= 1 51
imp 335 336
imp 331 337
all 338
= 56 17
imp 340 86
all 341
imp 342 86
imp 343 337
all 344
imp 339 345
imp 301 346
all 347
all 348
all 349
imp 331 336
imp 343 351
all 352
imp 114 102
imp 201 168
imp 355 86
imp 354 356
imp 357 86
imp 358 345
all 359
imp 353 360
imp 360 353
hyp
imp 358 86
all 364
spec 210 1 363
spec 209 5 366
= 56 257
imp 368 86
all 369
imp 370 86
imp 371 336
imp 331 372
all 373
imp 343 372
all 375
imp 374 376
imp 277 377
v n6
* 379 5
+ 109 380
* 379 1
+ 17 382
= 381 383
imp 384 86
all 385
imp 386 86
imp 387 86
all 388
imp 389 86
= 56 379
imp 391 86
all 392
imp 393 86
imp 394 336
imp 331 395
all 396
imp 343 395
all 398
imp 397 399
imp 390 400
all 401
spec 349 17 363
spec 402 1 403
spec 378 5 404
* 109 51
+ 5 406
+ 17 218
= 407 408
imp 409 86
all 410
imp 411 86
spec 308 51 363
* 17 51
+ 1 414
* 17 0
+ 5 416
= 415 417
spec 410 0 363
= 407 1
= 143 1
* 109 0
+ 17 422
= 1 423
= 423 1
+ 5 0
add0 5
law 427
= 423 25
mul0 17
law 430
refl 417
law 432
subst 429 416 0 431 433
subst 425 426 5 428 434
subst 424 417 5 435 433
mp 354 363 363
intro 437
intro 438
mp 357 363 439
intro 440
dne 441
mp 114 442 363
subst 421 5 417 436 443
= 1 143
+ 1 109
= 110 446
spec 15 17 363
spec 447 1 448
refl 25
law 450
subst 445 25 42 449 451
= 407 8
spec 53 17 363
refl 415
law 455
subst 453 414 17 454 456
subst 420 42 25 452 457
subst 420 25 417 444 458
mp 418 419 459
intro 460
mp 412 413 461
intro 462
mp 310 405 463
imp 129 111
= 110 124
imp 466 86
all 467
imp 468 86
imp 469 168
imp 470 86
imp 465 471
imp 472 86
imp 473 376
spec 474 1 363
mp 358 475 363
mp 345 464 476
mp 339 363 477
intro 478
gen 479
mp 365 367 480
intro 481
dne 482
intro 483
mp 362 363 484
imp 335 372
all 486
imp 487 376
imp 284 488
spec 402 5 403
spec 489 1 490
+ 17 258
= 492 261
imp 493 86
all 494
imp 495 86
imp 496 86
all 497
imp 498 86
imp 277 499
+ 17 380
+ 109 382
= 501 502
imp 503 86
all 504
imp 505 86
imp 506 86
all 507
imp 508 86
imp 390 509
all 510
spec 313 17 363
spec 511 1 512
spec 500 5 513
mp 310 514 463
mp 301 491 515
mp 339 516 363
intro 517
gen 518
intro 519
mp 361 485 520
intro 521
intro 522
gen 523
gen 524
intro 525
spec 486 1 363
+ 124 66
+ 0 67
= 528 529
imp 530 86
all 531
imp 532 86
imp 533 86
all 534
imp 535 86
spec 255 1 363
spec 254 17 537
+ 109 66
= 539 529
imp 540 86
all 541
imp 542 86
imp 543 86
all 544
imp 545 86
+ 109 67
= 528 547
imp 548 86
all 549
imp 550 86
imp 551 86
all 552
imp 553 86
+ 257 132
+ 124 218
= 555 556
imp 557 86
all 558
imp 559 86
imp 560 86
all 561
imp 562 86
+ 124 132
= 564 408
imp 565 86
all 566
imp 567 86
imp 568 86
all 569
imp 570 86
= 555 408
imp 572 86
all 573
imp 574 86
imp 575 86
all 576
imp 577 86
imp 571 578
imp 563 579
+ 379 291
= 581 303
imp 582 86
all 583
imp 584 86
imp 585 86
all 586
imp 587 86
= 581 294
imp 589 86
all 590
imp 591 86
imp 592 86
all 593
imp 594 86
imp 301 595
imp 588 596
all 597
spec 289 1 363
spec 288 17 599
spec 598 5 600
spec 580 0 601
+ 124 67
= 539 603
imp 604 86
all 605
imp 606 86
imp 607 86
all 608
imp 609 86
= 241 556
imp 611 86
all 612
imp 613 86
imp 614 86
all 615
imp 616 86
imp 571 617
spec 313 1 363
spec 312 5 619
spec 618 17 620
+ 124 260
= 269 622
imp 623 86
all 624
imp 625 86
imp 626 86
all 627
imp 628 86
= 67 257
imp 630 86
all 631
imp 632 86
+ 124 380
= 634 383
imp 635 86
all 636
imp 637 86
imp 638 86
all 639
imp 640 86
imp 641 571
imp 633 642
= 218 379
imp 644 86
all 645
imp 646 86
v n7
* 648 5
+ 109 649
* 648 1
+ 17 651
= 650 652
imp 653 86
all 654
imp 655 86
imp 656 86
all 657
imp 658 86
imp 659 301
imp 647 660
all 661
spec 323 1 363
spec 322 109 663
spec 662 5 664
spec 643 17 665
mp 335 666 363
+ 257 380
= 668 383
imp 669 86
all 670
imp 671 86
imp 672 86
all 673
imp 674 86
+ 257 382
= 501 676
imp 677 86
all 678
imp 679 86
imp 680 86
all 681
imp 682 86
imp 675 683
+ 17 649
+ 109 651
= 685 686
imp 687 86
all 688
imp 689 86
imp 690 86
all 691
imp 692 86
imp 659 693
all 694
spec 313 109 363
spec 695 17 696
spec 684 5 697
mp 268 698 363
mp 629 667 699
mp 610 621 700
mp 554 602 701
spec 326 1 363
spec 325 5 703
mp 343 704 363
mp 546 702 705
mp 536 538 706
mp 331 527 707
mp 335 708 363
intro 709
intro 710
gen 711
intro 712
intro 713
gen 714
gen 715
gen 716
mp 350 526 717
intro 718
+ 0 293
= 292 720
imp 721 86
all 722
imp 723 86
imp 724 86
all 725
imp 726 86
= 423 242
imp 728 86
all 729
imp 730 86
spec 725 0 363
= 417 529
spec 729 1 363
= 17 1
= 132 1
* 1 17
+ 0 132
= 1 738
= 738 1
+ 0 737
spec 3 737 363
= 738 2
* 1 109
= 218 744
spec 63 17 363
spec 745 1 746
refl 529
law 748
subst 743 67 737 747 749
subst 740 741 737 742 750
subst 739 529 737 751 749
subst 736 737 529 752 747
= 1 132
refl 67
law 755
subst 754 67 5 363 756
subst 735 67 529 753 757
subst 425 5 529 758 435
mp 733 734 759
intro 760
mp 731 732 761
intro 762
mp 727 363 763
intro 764
gen 765
mp 252 363 766
intro 767
dne 768
intro 769
gen 770
gen 771
mp 327 719 772
intro 773
= 634 502
imp 775 86
all 776
imp 777 86
imp 778 86
all 779
imp 780 86
+ 257 649
+ 124 651
= 782 783
imp 784 86
all 785
imp 786 86
imp 787 86
all 788
imp 789 86
v n8
* 791 5
+ 379 792
* 791 1
+ 257 794
= 793 795
imp 796 86
all 797
imp 798 86
imp 799 86
all 800
imp 801 86
* 109 17
* 648 803
+ 257 804
= 805 783
imp 806 86
all 807
imp 808 86
spec 800 66 363
* 379 66
+ 124 811
* 379 67
+ 109 813
= 812 814
spec 807 67 363
= 805 1
* 379 17
* 818 5
+ 124 819
* 648 109
* 821 17
+ 257 822
= 823 1
+ 257 818
= 825 1
= 634 1
* 818 1
+ 109 828
* 821 5
+ 124 830
= 831 1
* 17 379
* 1 833
+ 834 109
* 648 132
+ 124 836
= 1 837
= 837 1
+ 109 834
+ 1 124
= 125 841
spec 15 109 363
spec 842 834 843
= 837 125
= 836 1
* 379 737
* 5 109
* 648 848
= 849 1
* 1 818
* 5 821
= 852 56
* 1 648
= 651 854
spec 63 379 363
spec 855 17 856
refl 851
law 858
subst 853 818 833 857 859
* 1 379
* 861 17
* 5 648
* 863 1
* 5 651
= 864 865
spec 83 1 363
spec 82 379 867
spec 866 17 868
* 382 17
* 649 109
= 871 744
spec 855 1 856
refl 870
law 874
subst 872 382 861 873 875
= 1 871
* 649 1
* 648 56
= 878 879
* 792 1
* 791 56
= 881 882
all 883
spec 83 379 363
spec 884 1 885
spec 880 17 886
subst 877 870 847 887 875
subst 850 870 862 876 888
subst 850 862 851 869 889
subst 850 851 834 860 890
= 836 651
refl 813
law 893
subst 892 67 737 747 894
subst 846 847 834 891 895
refl 814
law 897
subst 845 813 834 896 898
subst 839 840 835 844 899
subst 838 814 835 900 898
= 831 125
= 830 1
* 833 1
* 109 648
* 905 5
= 906 1
* 17 861
* 109 863
= 909 1
* 737 379
* 848 1
* 5 218
= 912 913
spec 82 17 867
spec 914 379 915
* 67 379
* 132 648
= 918 854
refl 917
law 920
subst 919 67 737 747 921
= 1 918
* 132 1
* 109 56
= 924 925
* 291 1
* 124 56
= 927 928
all 929
spec 83 17 363
spec 930 1 931
spec 926 379 932
subst 923 917 908 933 921
subst 910 917 911 922 934
subst 910 911 834 916 935
* 17 382
* 109 649
= 938 218
refl 937
law 940
subst 939 382 861 873 941
* 905 1
* 109 651
= 943 944
spec 930 379 931
spec 945 1 946
subst 907 937 908 942 947
subst 907 908 834 936 948
= 830 61
refl 828
law 951
subst 950 818 833 857 952
subst 903 904 834 949 953
refl 829
law 955
subst 902 828 834 954 956
subst 832 840 835 844 957
subst 832 835 814 901 958
+ 124 61
= 634 960
= 1 821
refl 818
law 963
subst 962 818 257 363 964
refl 261
law 966
subst 961 257 818 965 967
subst 827 829 814 959 968
subst 826 261 814 969 363
+ 257 737
= 823 971
refl 820
law 973
subst 972 818 257 363 974
subst 824 259 814 970 975
* 5 833
+ 977 124
= 1 823
+ 124 977
+ 257 1
+ 1 257
= 981 982
spec 15 124 363
spec 983 977 984
= 823 981
= 822 1
* 833 5
* 905 17
= 989 1
* 5 379
* 17 991
* 17 648
* 109 993
= 994 1
* 5 17
* 996 379
* 17 109
* 998 1
* 17 218
= 999 1000
all 926
spec 83 5 363
spec 1002 17 1003
spec 1001 379 1004
* 66 379
* 803 648
= 1007 854
spec 745 5 746
refl 1006
law 1010
subst 1008 66 996 1009 1011
= 1 1007
* 803 1
* 109 67
= 1014 1015
spec 930 5 931
spec 1016 379 1017
subst 1013 1006 992 1018 1011
subst 995 1006 997 1012 1019
subst 995 997 977 1005 1020
* 17 380
* 648 17
* 109 1023
= 1024 218
spec 855 5 856
refl 1022
law 1027
subst 1025 380 991 1026 1028
spec 945 5 946
subst 990 1022 992 1029 1030
subst 990 992 977 1021 1031
= 822 737
refl 819
law 1034
subst 1033 818 833 857 1035
subst 987 988 977 1032 1036
subst 986 819 977 1037 974
subst 824 980 978 985 1038
subst 979 820 978 1039 974
= 805 981
= 804 1
* 379 996
* 648 998
= 1044 1
* 5 818
* 17 821
= 1047 67
refl 1046
law 1049
subst 1048 818 833 857 1050
* 991 17
* 993 1
* 17 651
= 1053 1054
spec 1002 379 1003
spec 1055 17 1056
* 380 17
* 1023 109
= 1059 744
refl 1058
law 1061
subst 1060 380 991 1026 1062
= 1 1059
* 1023 1
* 648 67
= 1065 1066
spec 884 5 885
spec 1067 17 1068
subst 1064 1058 1043 1069 1062
subst 1045 1058 1052 1063 1070
subst 1045 1052 1046 1057 1071
subst 1045 1046 977 1051 1072
= 804 651
refl 811
law 1075
subst 1074 66 996 1009 1076
subst 1042 1043 977 1073 1077
refl 812
law 1079
subst 1041 811 977 1078 1080
subst 817 980 978 985 1081
subst 817 978 820 1040 1082
subst 817 820 814 976 1083
mp 815 816 1084
intro 1085
mp 809 810 1086
intro 1087
mp 802 363 1088
intro 1089
gen 1090
mp 264 363 1091
intro 1092
dne 1093
mp 790 363 1094
intro 1095
gen 1096
mp 267 363 1097
intro 1098
dne 1099
mp 781 363 1100
intro 1101
gen 1102
mp 317 363 1103
intro 1104
dne 1105
intro 1106
intro 1107
gen 1108
gen 1109
gen 1110
gen 1111
mp 324 774 1112
intro 1113
= 634 676
imp 1115 86
all 1116
imp 1117 86
imp 1118 86
all 1119
imp 1120 86
spec 1119 1 363
= 294 292
spec 624 5 363
* 257 17
+ 124 1125
= 1 1126
refl 292
law 1128
subst 1127 292 294 363 1129
mp 1123 1124 1130
intro 1131
mp 626 1122 1132
intro 1133
mp 1121 363 1134
intro 1135
gen 1136
mp 297 363 1137
intro 1138
dne 1139
mp 629 363 1140
intro 1141
gen 1142
mp 300 363 1143
intro 1144
dne 1145
intro 1146
gen 1147
gen 1148
gen 1149
mp 314 1114 1150
intro 1151
= 668 502
imp 1153 86
all 1154
imp 1155 86
imp 1156 86
all 1157
imp 1158 86
+ 379 649
= 1160 783
imp 1161 86
all 1162
imp 1163 86
imp 1164 86
all 1165
imp 1166 86
+ 648 792
= 1168 795
imp 1169 86
all 1170
imp 1171 86
imp 1172 86
all 1173
imp 1174 86
v n9
* 1176 5
+ 791 1177
* 1176 1
+ 379 1179
= 1178 1180
imp 1181 86
all 1182
imp 1183 86
imp 1184 86
all 1185
imp 1186 86
+ 124 17
* 791 1188
+ 648 1189
= 1190 795
imp 1191 86
all 1192
imp 1193 86
spec 1185 143 363
* 648 143
+ 379 1196
* 648 25
+ 124 1198
= 1197 1199
spec 1192 25 363
= 1190 1
+ 379 821
+ 1203 649
* 791 124
+ 648 1205
* 791 17
+ 1206 1207
= 1208 1
+ 257 1023
+ 1210 649
* 791 109
+ 379 1212
+ 1213 1207
= 1214 1
+ 782 1023
+ 379 1207
+ 1217 1212
= 1218 1
+ 783 1023
+ 257 792
+ 1221 1212
= 1222 1
+ 993 124
+ 854 1224
* 791 143
+ 257 1226
= 1 1227
= 1227 1
+ 854 993
+ 124 1230
* 5 791
* 109 791
+ 1232 1233
+ 257 1234
= 1235 1
+ 124 993
+ 854 1237
+ 257 1233
+ 1232 1239
+ 1232 1
= 1240 1241
spec 983 993 984
refl 1238
law 1244
subst 1242 1237 1224 1243 1245
+ 257 1241
+ 1232 981
= 1247 1248
+ 379 8
+ 379 1
+ 5 1251
= 1250 1252
all 1253
spec 34 124 363
spec 1254 854 1255
spec 1249 993 1256
subst 1236 1238 1225 1246 1257
= 1227 981
= 1226 1
* 648 42
+ 5 109
* 791 1262
= 1263 1
+ 651 1023
+ 792 1212
= 1266 1
+ 854 1023
+ 1232 1212
= 1269 1241
* 1 791
= 794 1271
spec 63 648 363
spec 1272 17 1273
refl 1268
law 1275
subst 1270 1023 993 1274 1276
+ 1 1212
= 1266 1278
spec 1272 1 1273
refl 1265
law 1281
subst 1279 651 854 1280 1282
subst 1267 1268 1230 1277 1283
* 791 8
+ 792 794
= 1285 1286
* 1176 8
+ 1177 1179
= 1288 1289
all 1290
spec 71 648 363
spec 1291 1 1292
spec 1287 17 1293
subst 1264 1265 1230 1284 1294
= 1226 794
refl 1198
law 1297
subst 1296 25 42 449 1298
subst 1260 1261 1230 1295 1299
refl 1199
law 1301
subst 1259 1198 1230 1300 1302
subst 1229 1231 1225 1258 1303
subst 1228 1199 1225 1304 1302
+ 854 124
+ 1306 993
+ 1232 257
+ 1308 1233
= 1309 1
+ 1308 1
= 1311 1248
* 17 1176
+ 1313 5
+ 1314 1
+ 1313 8
= 1315 1316
all 1317
spec 23 854 363
spec 1318 124 1319
spec 1312 993 1320
subst 1310 1238 1225 1246 1321
+ 1306 1023
+ 1308 1212
= 1324 1311
refl 1323
law 1326
subst 1325 1023 993 1274 1327
= 1222 1278
= 1221 1
+ 124 854
spec 983 854 984
= 1221 981
refl 783
law 1334
subst 1333 651 854 1280 1335
subst 1330 1331 1306 1332 1336
refl 1220
law 1338
subst 1329 783 1306 1337 1339
subst 1223 1323 1307 1328 1340
subst 1223 1307 1225 1322 1341
subst 1223 1225 1199 1305 1342
= 1218 1278
refl 1216
law 1345
subst 1344 782 783 363 1346
subst 1219 1220 1199 1343 1347
+ 993 257
+ 863 1349
= 1 1218
+ 863 257
+ 1352 993
* 17 791
+ 1354 379
+ 1355 1233
= 1356 1
+ 257 993
+ 863 1358
+ 379 1233
+ 1354 1360
+ 1354 1
= 1361 1362
+ 1 379
= 1251 1364
spec 15 257 363
spec 1365 993 1366
refl 1359
law 1368
subst 1363 1358 1349 1367 1369
+ 1355 1
+ 1354 1251
= 1371 1372
* 109 1176
+ 1374 5
+ 1375 1
+ 1374 8
= 1376 1377
all 1378
spec 23 863 363
spec 1379 257 1380
spec 1373 993 1381
subst 1357 1359 1350 1370 1382
+ 1352 1023
+ 1355 1212
= 1385 1371
refl 1384
law 1387
subst 1386 1023 993 1274 1388
= 1217 1
+ 257 863
spec 1365 863 1366
= 1217 1251
spec 1272 5 1273
refl 782
law 1395
subst 1393 649 863 1394 1396
subst 1390 1391 1352 1392 1397
subst 1344 782 1352 1398 1346
subst 1219 1384 1353 1389 1399
subst 1219 1353 1350 1383 1400
subst 1351 1216 1350 1401 1346
+ 1349 863
+ 1233 379
+ 1404 1354
= 1405 1
+ 993 1352
+ 1233 1362
+ 1233 1
+ 1354 1409
= 1408 1410
* 124 1176
+ 1412 8
+ 1412 1
+ 5 1414
= 1413 1415
all 1416
spec 34 993 363
spec 1417 863 1418
spec 1411 257 1419
+ 993 1391
+ 379 1354
+ 1233 1422
= 1423 1409
refl 1421
law 1425
subst 1424 1391 1352 1392 1426
+ 1404 1
+ 1233 1251
= 1428 1429
+ 1412 5
+ 1431 1
= 1432 1413
all 1433
spec 23 993 363
spec 1434 257 1435
spec 1430 863 1436
subst 1406 1421 1407 1427 1437
subst 1406 1407 1350 1420 1438
+ 1349 649
+ 1404 1207
= 1441 1428
refl 1440
law 1443
subst 1442 649 863 1394 1444
+ 1 1207
= 1214 1446
= 1213 1
= 1213 1251
refl 1210
law 1450
subst 1449 1023 993 1274 1451
subst 1448 1358 1349 1367 1452
refl 1211
law 1454
subst 1447 1210 1349 1453 1455
subst 1215 1440 1403 1445 1456
subst 1215 1403 1350 1439 1457
subst 1215 1350 1216 1402 1458
subst 1215 1216 1199 1348 1459
= 1208 1446
refl 1204
law 1462
subst 1461 1203 1210 363 1463
subst 1209 1211 1199 1460 1464
+ 905 379
+ 863 1466
= 1 1208
+ 1466 863
* 124 791
+ 1470 648
+ 1471 1354
= 1472 1
+ 863 379
+ 905 1474
+ 1470 1362
+ 1470 1
+ 1354 1477
= 1476 1478
* 257 1176
+ 1480 8
+ 1480 1
+ 5 1482
= 1481 1483
all 1484
spec 34 905 363
spec 1485 863 1486
spec 1479 379 1487
+ 379 863
+ 905 1489
+ 648 1354
+ 1470 1491
= 1492 1477
+ 648 1
+ 1 648
= 1494 1495
spec 15 379 363
spec 1496 863 1497
refl 1490
law 1499
subst 1493 1489 1474 1498 1500
+ 1471 1
+ 1470 1494
= 1502 1503
+ 1480 5
+ 1505 1
= 1506 1481
all 1507
spec 23 905 363
spec 1508 379 1509
spec 1504 863 1510
subst 1473 1490 1475 1501 1511
subst 1473 1475 1467 1488 1512
+ 1466 649
+ 1471 1207
= 1515 1502
refl 1514
law 1517
subst 1516 649 863 1394 1518
= 1206 1
+ 379 905
spec 1496 905 1497
= 1206 1494
spec 1272 109 1273
refl 1203
law 1525
subst 1523 821 905 1524 1526
subst 1520 1521 1466 1522 1527
subst 1461 1203 1466 1528 1463
subst 1209 1514 1469 1519 1529
subst 1209 1469 1467 1513 1530
subst 1468 1204 1467 1531 1463
+ 863 905
+ 379 1533
+ 1354 1470
+ 648 1535
= 1536 1
+ 863 1521
+ 648 1470
+ 1354 1539
= 1540 1362
refl 1538
law 1542
subst 1541 1521 1466 1522 1543
+ 648 1362
+ 1354 1494
= 1545 1546
+ 791 8
+ 791 1
+ 5 1549
= 1548 1550
all 1551
spec 34 379 363
spec 1552 863 1553
spec 1547 905 1554
subst 1537 1538 1467 1544 1555
= 1190 1494
= 1189 1
* 648 1262
+ 17 124
* 791 1560
= 1561 1
+ 649 821
+ 1207 1205
= 1564 1
+ 863 821
+ 1354 1205
= 1567 1362
refl 1566
law 1569
subst 1568 821 905 1524 1570
+ 1 1205
= 1564 1572
refl 1563
law 1574
subst 1573 649 863 1394 1575
subst 1565 1566 1533 1571 1576
* 791 25
+ 1207 794
= 1578 1579
spec 1291 5 1292
spec 1580 109 1581
subst 1562 1563 1533 1577 1582
= 1189 794
spec 842 5 843
refl 1196
law 1586
subst 1584 143 1262 1585 1587
subst 1558 1559 1533 1583 1588
refl 1197
law 1590
subst 1557 1196 1533 1589 1591
subst 1202 1534 1467 1556 1592
subst 1202 1467 1204 1532 1593
subst 1202 1204 1199 1465 1594
mp 1200 1201 1595
intro 1596
mp 1194 1195 1597
intro 1598
mp 1187 363 1599
intro 1600
gen 1601
mp 786 363 1602
intro 1603
dne 1604
mp 1175 363 1605
intro 1606
gen 1607
mp 789 363 1608
intro 1609
dne 1610
mp 1167 363 1611
intro 1612
gen 1613
mp 264 363 1614
intro 1615
dne 1616
mp 1159 363 1617
intro 1618
gen 1619
mp 267 363 1620
intro 1621
dne 1622
intro 1623
intro 1624
gen 1625
gen 1626
gen 1627
gen 1628
mp 290 1152 1629
intro 1630
+ 109 130
= 293 1632
imp 1633 86
all 1634
imp 1635 86
= 293 130
imp 1637 86
all 1638
imp 1639 86
= 260 5
imp 1641 86
all 1642
imp 1643 86
+ 124 5
= 260 1645
imp 1646 86
all 1647
imp 1648 86
= 260 124
imp 1650 86
all 1651
imp 1652 86
imp 1649 1653
imp 1644 1654
= 382 5
imp 1656 86
all 1657
imp 1658 86
= 382 18
imp 1660 86
all 1661
imp 1662 86
= 382 17
imp 1664 86
all 1665
imp 1666 86
imp 1663 1667
imp 1659 1668
all 1669
spec 239 109 363
spec 1670 17 1671
spec 1655 132 1672
= 132 132
spec 1638 5 363
refl 132
law 1676
mp 1674 1675 1677
intro 1678
mp 1640 1673 1679
= 218 241
spec 1634 1 363
= 291 1
= 1 1632
refl 241
law 1685
subst 1684 241 242 363 1686
+ 0 291
= 1 1688
= 1688 1
+ 0 744
spec 3 744 363
= 1688 2
* 1 124
= 293 1694
spec 63 109 363
spec 1695 1 1696
refl 242
law 1698
subst 1693 218 744 1697 1699
subst 1690 1691 744 1692 1700
subst 1689 242 744 1701 1699
subst 1683 744 242 1702 1697
subst 1683 242 241 1687 1703
mp 1681 1682 1704
intro 1705
mp 1636 1680 1706
mp 318 363 1707
intro 1708
gen 1709
mp 245 363 1710
intro 1711
dne 1712
mp 222 363 1713
intro 1714
gen 1715
mp 248 363 1716
intro 1717
dne 1718
intro 1719
gen 1720
gen 1721
mp 256 1631 1722
intro 1723
+ 5 17
= 218 1725
imp 1726 86
all 1727
imp 1728 86
= 293 17
imp 1730 86
all 1731
imp 1732 86
= 293 18
imp 1734 86
all 1735
imp 1736 86
= 293 5
imp 1738 86
all 1739
imp 1740 86
imp 1737 1741
imp 1733 1742
= 260 17
imp 1744 86
all 1745
imp 1746 86
= 260 18
imp 1748 86
all 1749
imp 1750 86
imp 1751 1644
imp 1747 1752
all 1753
spec 234 17 363
spec 1754 1 1755
spec 1743 5 1756
mp 230 1757 363
= 25 42
spec 15 5 363
spec 1759 1 1760
subst 1741 8 13 1761 363
mp 1729 1758 1762
intro 1763
intro 1764
gen 1765
gen 1766
gen 1767
mp 240 1724 1768
intro 1769
+ 109 17
= 293 1771
imp 1772 86
all 1773
= 260 109
imp 1775 86
all 1776
imp 1777 86
+ 124 109
+ 1779 1
= 1780 124
imp 1781 86
all 1782
imp 1783 86
= 17 0
= 1 109
refl 17
law 1787
subst 1786 17 0 363 1788
spec 89 124 363
subst 1659 0 17 1789 1790
intro 1791
= 110 0
imp 1793 86
all 1794
imp 1795 86
spec 216 17 363
+ 109 124
+ 1798 1
+ 0 124
= 1799 1800
imp 1801 86
all 1802
imp 1803 86
+ 1645 1
+ 0 5
= 1805 1806
imp 1807 86
all 1808
imp 1809 86
= 125 0
imp 1811 86
all 1812
imp 1813 86
imp 1810 1814
+ 257 5
+ 1816 1
= 1817 18
imp 1818 86
all 1819
imp 1820 86
= 981 17
imp 1822 86
all 1823
imp 1824 86
imp 1821 1825
all 1826
spec 151 17 363
spec 1827 0 1828
spec 1815 109 1829
= 1780 1800
imp 1831 86
all 1832
imp 1833 86
= 1799 1779
imp 1835 86
all 1836
imp 1837 86
+ 124 257
+ 1839 1
+ 257 124
= 1840 1841
imp 1842 86
all 1843
imp 1844 86
+ 1841 1
= 1846 5
imp 1847 86
all 1848
imp 1849 86
= 1840 5
imp 1851 86
all 1852
imp 1853 86
imp 1850 1854
imp 1845 1855
+ 0 109
+ 257 379
+ 1858 1
= 1859 17
imp 1860 86
all 1861
imp 1862 86
= 1859 5
imp 1864 86
all 1865
imp 1866 86
imp 105 1867
imp 1863 1868
all 1869
+ 17 109
spec 122 1871 363
spec 1870 1771 1872
spec 1856 1857 1873
= 1871 1771
= 1798 1
imp 1876 1854
spec 107 1871 363
spec 1877 1771 1878
= 1 1779
spec 842 17 843
refl 1771
law 1882
subst 1880 1771 1871 1881 1883
mp 1875 1879 1884
mp 1838 1874 1885
= 125 1800
imp 1887 86
all 1888
imp 1889 86
= 1846 257
imp 1891 86
all 1892
imp 1893 86
= 981 5
imp 1895 86
all 1896
imp 1897 86
imp 1898 1850
imp 1894 1899
+ 379 257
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
spec 122 1771 363
spec 1913 109 1914
spec 1900 1857 1915
mp 1784 1916 363
= 109 1857
= 124 1
imp 1919 1898
spec 107 109 363
spec 1920 1857 1921
= 1 1800
spec 3 109 363
refl 1857
law 1925
subst 1923 1857 109 1924 1926
mp 1918 1922 1927
mp 1890 1917 1928
mp 1834 1886 1929
mp 1804 1830 1930
mp 1796 1797 1931
mp 1785 1792 1932
intro 1933
+ 258 1
= 1935 124
imp 1936 86
all 1937
imp 1938 86
= 1780 258
imp 1940 86
all 1941
imp 1942 86
= 1846 818
imp 1944 86
all 1945
imp 1946 86
+ 818 1
= 1948 5
imp 1949 86
all 1950
imp 1951 86
imp 1952 1850
imp 1947 1953
spec 1913 293 1914
spec 1954 109 1955
= 1771 293
= 1779 1
imp 1958 1850
spec 107 1771 363
spec 1959 293 1960
= 1 258
refl 293
law 1963
subst 1962 293 1771 363 1964
mp 1957 1961 1965
mp 1943 1956 1966
+ 1125 1
= 1968 124
imp 1969 86
all 1970
imp 1971 86
= 1935 1125
imp 1973 86
all 1974
imp 1975 86
* 379 109
= 1948 1977
imp 1978 86
all 1979
imp 1980 86
+ 1977 1
= 1982 5
imp 1983 86
all 1984
imp 1985 86
imp 1986 1952
imp 1981 1987
+ 821 1
= 1989 17
imp 1990 86
all 1991
imp 1992 86
= 1989 5
imp 1994 86
all 1995
imp 1996 86
imp 105 1997
imp 1993 1998
all 1999
spec 122 293 363
spec 2000 291 2001
spec 1988 109 2002
= 981 257
imp 2004 86
all 2005
imp 2006 86
= 1251 379
imp 2008 86
all 2009
imp 2010 86
= 1948 380
imp 2012 86
all 2013
imp 2014 86
imp 105 2015
imp 2011 2016
= 1494 648
imp 2018 86
all 2019
imp 2020 86
+ 1023 1
= 2022 649
imp 2023 86
all 2024
imp 2025 86
imp 105 2026
imp 2021 2027
all 2028
= 1549 109
imp 2030 86
all 2031
imp 2032 86
+ 1207 1
= 2034 132
imp 2035 86
all 2036
imp 2037 86
imp 105 2038
imp 2033 2039
all 2040
all 2041
spec 141 124 363
spec 2042 124 2043
spec 2029 1 2044
spec 2017 5 2045
spec 94 124 363
mp 2007 2046 2047
imp 118 86
= 8 109
imp 2050 86
all 2051
imp 2052 86
imp 2049 2053
spec 183 5 363
spec 2054 1 2055
mp 177 2056 363
mp 181 2048 2057
mp 1976 2003 2058
= 291 109
= 1125 1
imp 2061 1986
spec 107 291 363
spec 2062 109 2063
mp 2060 2064 363
mp 1972 2059 2065
mp 1939 1967 2066
mp 1784 1934 2067
mp 1778 363 2068
intro 2069
= 382 124
imp 2071 86
all 2072
imp 2073 86
spec 2072 1 363
= 622 1779
+ 1 380
= 2077 841
= 380 124
imp 2078 2079
+ 1 1023
= 2081 13
= 1023 5
imp 2082 2083
all 2084
spec 46 260 363
spec 2085 109 2086
spec 2080 124 2087
= 668 1
+ 1125 260
+ 1977 380
= 2091 1
* 257 25
* 379 143
= 2094 1
= 2094 382
refl 2093
law 2097
subst 2096 25 5 363 2098
subst 2095 258 1779 363 2099
= 1 2094
* 379 110
+ 1977 382
= 2102 2103
* 648 8
+ 649 651
= 2105 2106
all 2107
spec 71 257 363
spec 2108 17 2109
spec 2104 1 2110
subst 2101 2093 2090 2111 2098
subst 2092 2093 1779 2100 2112
= 668 2077
= 1 1977
refl 1125
law 2116
subst 2115 1125 124 363 2117
refl 622
law 2119
subst 2114 124 1125 2118 2120
subst 2089 2090 1779 2113 2121
mp 2076 2088 2122
mp 1775 2075 2123
intro 2124
mp 2074 363 2125
intro 2126
gen 2127
mp 104 363 2128
intro 2129
dne 2130
mp 1778 363 2131
intro 2132
mp 177 2070 2133
intro 2134
dne 2135
mp 1778 363 2136
intro 2137
gen 2138
mp 1774 363 2139
intro 2140
dne 2141
mp 1733 363 2142
intro 2143
gen 2144
mp 221 363 2145
intro 2146
dne 2147
intro 2148
intro 2149
gen 2150
gen 2151
gen 2152
mp 235 1770 2153
intro 2154
spec 196 1 363
spec 195 0 2156
mp 215 2157 363
spec 99 1 363
mp 99 2158 2159
intro 2160
gen 2161
mp 217 2155 2162
intro 2163
imp 469 198
imp 129 168
imp 2166 86
imp 2165 2167
imp 2168 86
imp 2169 86
all 2170
imp 2171 86
spec 2170 1 363
intro 363
mp 202 363 2174
mp 114 363 363
intro 2176
dne 2177
intro 2178
mp 203 2175 2179
intro 2180
mp 206 2173 2181
intro 2182
mp 2172 363 2183
intro 2184
gen 2185
mp 180 2057 2186
intro 2187
dne 2188
mp 209 363 2189
intro 2190
+ 1 0
= 2192 5
imp 181 2193
= 0 0
imp 105 2195
imp 2196 86
imp 2194 2197
imp 2198 86
spec 207 0 363
= 426 1
spec 195 5 2156
mp 181 2202 363
mp 105 2203 363
add0 1
law 2205
subst 2201 1 5 2204 2206
intro 2207
mp 2194 363 2208
refl 0
law 2210
intro 2211
mp 2196 2209 2212
intro 2213
mp 2199 2200 2214
intro 2215
mp 209 363 2216
intro 2217
mp 177 2191 2218
intro 2219
dne 2220
gen 2221
gen 2222
mp 211 2164 2223
intro 2224
= 154 17
imp 2226 86
all 2227
imp 2228 86
spec 166 5 363
s 109
+ 2231 1
= 2232 17
imp 2233 86
all 2234
imp 2235 86
= 2232 5
imp 2237 86
all 2238
imp 2239 86
imp 105 2240
imp 2236 2241
s 124
+ 2243 1
= 2244 17
imp 2245 86
all 2246
imp 2247 86
= 2244 5
imp 2249 86
all 2250
imp 2251 86
imp 105 2252
imp 2248 2253
all 2254
spec 122 6 363
spec 2255 1 2256
spec 2242 5 2257
imp 735 86
imp 2259 2240
imp 118 2260
spec 192 5 363
spec 2261 1 2262
mp 105 2263 363
mp 185 2264 363
mp 189 2258 2265
mp 181 2266 363
mp 2229 2230 2267
intro 2268
dne 2269
intro 2270
intro 2271
gen 2272
gen 2273
mp 197 2225 2274
intro 2275
spec 175 1 363
mp 169 2277 363
= 2244 109
imp 2279 86
all 2280
imp 2281 86
spec 2280 1 363
+ 2243 5
= 2284 1
= 1 1188
refl 143
law 2287
subst 2286 143 17 363 2288
subst 1786 17 143 2289 1788
= 2284 125
= 1 17
refl 5
law 2293
subst 2292 5 170 363 2294
+ 51 446
+ 109 170
+ 124 6
= 1 2298
= 2298 1
+ 51 1
+ 109 2301
+ 51 5
+ 124 2303
= 2304 1
+ 51 110
+ 51 1645
= 2307 2301
spec 842 1 843
refl 2306
law 2310
subst 2308 110 446 2309 2311
+ 124 2301
+ 51 125
= 2313 2314
+ 257 8
+ 5 981
= 2316 2317
all 2318
spec 34 109 363
spec 2319 51 2320
spec 2315 1 2321
subst 2305 2306 2296 2312 2322
= 2298 125
= 6 1
+ 1 51
spec 15 1 363
spec 14 51 2327
+ 5 51
= 1 2329
= 2329 1
s 2192
s 426
= 2333 170
refl 2332
law 2335
subst 2334 2192 1 2206 2336
addS 1 0
law 2338
subst 2331 2332 170 2337 2339
refl 2326
law 2341
subst 2330 2326 170 2340 2342
subst 2325 2326 2301 2328 2343
refl 2297
law 2345
subst 2324 170 2301 2344 2346
subst 2300 2302 2296 2323 2347
subst 2299 2297 2296 2348 2346
+ 51 109
+ 2350 1
+ 51 124
+ 2352 5
= 2353 1
+ 2352 1
= 2355 2314
+ 2303 1
+ 51 8
= 2357 2358
all 2359
spec 23 51 363
spec 2360 109 2361
spec 2356 1 2362
subst 2354 2306 2296 2312 2363
= 2284 13
= 2243 1
+ 109 51
spec 842 51 843
+ 124 51
= 1 2369
= 2369 1
+ 109 0
s 2372
+ 124 0
s 2374
= 2375 170
add0 109
law 2377
refl 2373
law 2379
subst 2376 2372 109 2378 2380
addS 109 0
law 2382
subst 2371 2373 2231 2381 2383
refl 2367
law 2385
subst 2370 2367 2231 2384 2386
subst 2366 2367 2350 2368 2387
refl 2232
law 2389
subst 2365 2231 2350 2388 2390
subst 2285 2351 2296 2364 2391
subst 2285 2296 2297 2349 2392
subst 2291 170 5 2295 2393
subst 2285 143 17 2290 2394
mp 2233 2283 2395
intro 2396
mp 2282 363 2397
intro 2398
gen 2399
mp 173 2278 2400
intro 2401
dne 2402
mp 2236 363 2403
intro 2404
= 109 1
= 109 110
= 1 5
refl 1
law 2409
subst 2408 1 0 363 2410
= 1 2372
+ 17 0
add0 17
law 2414
refl 2413
law 2416
subst 2412 2413 17 2415 2417
subst 2407 0 1 2411 2418
subst 2406 25 5 363 2419
mp 37 363 2420
intro 2421
dne 2422
mp 2236 363 2423
intro 2424
mp 169 2405 2425
intro 2426
dne 2427
mp 2236 363 2428
intro 2429
gen 2430
mp 104 363 2431
intro 2432
dne 2433
intro 2434
intro 2435
gen 2436
gen 2437
mp 193 2276 2438
intro 2439
imp 189 86
= 8 153
imp 2442 86
all 2443
imp 2444 86
imp 2441 2445
all 2446
imp 183 2447
all 2448
imp 99 86
imp 2450 215
all 2451
ind 183
mp 99 363 2159
intro 2454
dne 2455
intro 2456
gen 2457
mp 2452 2453 2458
= 25 2231
imp 2460 86
all 2461
imp 2462 86
= 8 2243
imp 2464 86
all 2465
imp 2466 86
spec 160 1 363
spec 159 17 2468
= 125 5
imp 2470 86
all 2471
imp 2472 86
imp 2473 86
= 8 124
imp 2475 86
all 2476
imp 2477 86
imp 2474 2478
spec 2479 1 363
= 2244 6
imp 2481 86
all 2482
imp 2483 86
imp 2473 2484
spec 160 17 363
spec 2485 1 2486
mp 118 2487 363
subst 2252 170 5 2295 2488
mp 2236 363 2489
intro 2490
mp 2049 2480 2491
mp 2053 2469 2492
subst 2467 170 5 2295 2493
mp 2463 363 2494
intro 2495
gen 2496
mp 173 2278 2497
intro 2498
dne 2499
mp 2445 363 2500
intro 2501
= 8 2231
imp 2503 86
all 2504
imp 2505 86
spec 99 6 363
subst 2506 0 1 2411 2507
mp 2445 363 2508
intro 2509
mp 169 2502 2510
intro 2511
dne 2512
intro 2513
gen 2514
intro 2515
gen 2516
mp 2449 2459 2517
mp 184 2440 2518
intro 2519
= 170 0
imp 2521 86
= 6 170
imp 2523 86
all 2524
imp 2525 86
imp 2522 2526
imp 175 2527
all 2528
imp 2195 86
= 0 170
imp 2531 86
all 2532
imp 2533 86
imp 2530 2534
ind 175
mp 2195 363 2211
intro 2537
dne 2538
intro 2539
mp 2535 2536 2540
= 170 170
spec 2524 1 363
refl 170
law 2544
mp 2542 2543 2545
intro 2546
intro 2547
intro 2548
gen 2549
mp 2529 2541 2550
mp 176 2520 2551
intro 2552
nz 1
law 2554
+ 5 170
= 2556 426
+ 1 6
= 2558 2192
= 6 0
imp 2559 2560
+ 1 153
= 2562 13
= 153 5
imp 2563 2564
all 2565
spec 46 170 363
spec 2566 0 2567
spec 2561 5 2568
+ 17 6
= 2570 1
+ 153 5
= 2572 1
= 1 2413
refl 426
law 2575
subst 2574 426 5 428 2576
subst 2573 5 426 2577 363
+ 51 13
= 1 2572
+ 51 17
+ 2581 5
= 2582 1
+ 51 18
= 2584 2301
refl 2358
law 2586
subst 2585 8 13 1761 2587
+ 2581 1
+ 51 25
= 2589 2590
spec 2360 5 2361
spec 2591 1 2592
subst 2583 2358 2579 2588 2593
= 2572 13
= 153 1
spec 1759 51 1760
+ 17 51
= 1 2598
= 2598 1
s 2413
= 2601 170
refl 2333
law 2603
subst 2602 426 5 428 2604
addS 5 0
law 2606
subst 2600 2333 6 2605 2607
refl 2329
law 2609
subst 2599 2329 6 2608 2610
subst 2596 2329 2303 2597 2611
refl 7
law 2613
subst 2595 6 2303 2612 2614
subst 2573 2357 2579 2594 2615
subst 2580 7 2579 2616 2614
+ 5 2301
+ 17 2303
= 2619 1
+ 17 2301
= 2621 2590
+ 109 8
+ 5 110
= 2623 2624
all 2625
spec 34 5 363
spec 2626 51 2627
spec 2622 1 2628
subst 2620 2358 2579 2588 2629
= 2570 25
refl 2556
law 2632
subst 2631 170 2301 2344 2633
subst 2571 2618 2579 2630 2634
subst 2571 2579 7 2617 2635
subst 2571 7 426 2578 2636
mp 2557 2569 2637
mp 2521 2555 2638
mp 86 363 2639
intro 2640
gen 2641
mp 164 363 2642
intro 2643
dne 2644
intro 2645
gen 2646
mp 167 2553 2647
intro 2648
= 2232 153
imp 2650 86
all 2651
imp 2652 86
spec 2651 1 363
+ 2231 5
= 2655 170
subst 445 25 5 363 451
subst 2292 5 25 2657 2294
= 2655 1
+ 51 42
s 25
s 143
= 1 2662
= 2662 1
+ 42 51
+ 1262 51
= 2666 1
+ 1 2581
= 2618 2358
spec 34 1 363
spec 33 51 2670
spec 2669 17 2671
+ 1 2598
+ 5 2367
= 2674 8
spec 447 51 448
refl 2673
law 2677
subst 2675 2598 2581 2676 2678
+ 1262 1
= 2680 2624
spec 23 1 363
spec 22 17 2682
spec 2681 51 2683
subst 2667 2673 2668 2679 2684
subst 2667 2668 2660 2672 2685
s 42
= 1 2666
+ 42 0
s 2689
+ 1262 0
s 2691
= 2692 170
add0 42
law 2694
refl 2690
law 2696
subst 2693 2689 42 2695 2697
addS 42 0
law 2699
subst 2667 2690 2687 2698 2700
refl 2665
law 2702
subst 2688 2665 2687 2701 2703
= 2662 170
refl 2661
law 2706
subst 2705 25 42 449 2707
subst 2664 2687 2665 2704 2708
subst 2664 2665 2660 2686 2709
subst 2663 2661 2660 2710 2707
+ 2350 5
= 2712 1
+ 51 143
= 2714 2301
refl 2590
law 2716
subst 2715 25 42 449 2717
= 2351 2306
spec 2360 17 2361
spec 2719 1 2720
subst 2713 2590 2660 2718 2721
= 2655 13
= 2231 1
= 1 2367
= 2367 1
= 2373 170
refl 2601
law 2728
subst 2727 2413 17 2415 2729
addS 17 0
law 2731
subst 2726 2601 153 2730 2732
refl 2598
law 2734
subst 2725 2598 153 2733 2735
subst 2724 2598 2581 2676 2736
refl 154
law 2738
subst 2723 153 2581 2737 2739
subst 2659 2589 2660 2722 2740
subst 2659 2660 2661 2711 2741
subst 2656 25 5 2658 2742
mp 155 2654 2743
intro 2744
mp 2653 363 2745
intro 2746
gen 2747
mp 104 363 2748
intro 2749
dne 2750
intro 2751
gen 2752
gen 2753
mp 161 2649 2754
intro 2755
spec 127 1 363
+ 110 5
= 2758 18
= 1805 110
= 1645 109
imp 2760 2761
+ 257 17
+ 2763 1
= 2764 8
= 2763 5
imp 2765 2766
all 2767
spec 40 110 363
spec 2768 17 2769
spec 2762 5 2770
+ 1645 17
= 2772 1
+ 1 1262
+ 1188 5
= 1 2775
= 2775 1
+ 1560 5
= 2778 1
+ 5 446
spec 2626 1 2627
spec 32 109 2781
+ 17 1645
= 2783 25
refl 2624
law 2785
subst 2784 110 446 2309 2786
+ 1560 1
+ 17 125
= 2788 2789
= 144 2623
all 2791
spec 23 5 363
spec 2792 109 2793
spec 2790 1 2794
subst 2779 2624 2780 2787 2795
subst 2779 2780 2774 2782 2796
= 2775 13
refl 144
law 2799
subst 2798 143 1262 1585 2800
subst 2777 2680 2774 2797 2801
subst 2776 144 2774 2802 2800
+ 446 5
+ 5 124
+ 2805 17
= 2806 1
+ 1 143
+ 5 1188
= 2809 8
refl 2808
law 2811
subst 2810 143 1262 1585 2812
+ 2805 1
+ 5 125
= 2814 2815
spec 22 109 2682
spec 2816 5 2817
subst 2807 2808 2774 2813 2818
= 2772 42
refl 2758
law 2821
subst 2820 110 446 2309 2822
subst 2773 2804 2774 2819 2823
subst 2773 2774 144 2803 2824
subst 2773 144 18 363 2825
mp 2759 2771 2826
mp 111 2757 2827
intro 2828
mp 129 363 2829
intro 2830
gen 2831
mp 147 363 2832
intro 2833
dne 2834
intro 2835
gen 2836
gen 2837
gen 2838
mp 152 2756 2839
intro 2840
* 257 109
+ 2842 1
= 2843 130
imp 2844 86
all 2845
imp 2846 86
* 379 124
+ 2848 1
= 2849 2842
imp 2850 86
all 2851
imp 2852 86
+ 848 293
+ 2842 2854
= 2855 130
spec 2851 2854 363
* 17 124
+ 2858 61
+ 2848 2859
= 2860 744
= 1 257
+ 379 17
= 1 2863
refl 1816
law 2865
subst 2864 1816 124 363 2866
refl 124
law 2868
subst 2862 124 1816 2867 2869
* 2863 5
+ 2858 2871
+ 2848 2872
* 2863 1
= 2873 2874
= 1 1645
refl 110
law 2877
subst 2876 110 17 363 2878
subst 1786 17 110 2879 1788
= 2873 1
* 1 257
* 109 257
+ 848 2883
+ 2882 2884
+ 61 2885
* 1816 110
* 2863 1645
= 1 2888
= 2888 1
+ 5 257
* 2891 446
+ 17 379
* 2893 2805
= 2894 1
+ 61 848
+ 2882 2883
+ 2896 2897
+ 996 2858
* 124 379
+ 991 2900
+ 2899 2901
= 2902 1
+ 848 2897
+ 61 2904
+ 2858 2901
+ 996 2906
+ 996 1
= 2907 2908
+ 991 1
+ 2858 2910
+ 2858 1
+ 991 2912
= 2911 2913
+ 2883 8
+ 2883 1
+ 5 2916
= 2915 2917
all 2918
spec 34 848 363
spec 2919 2882 2920
spec 2914 2883 2921
refl 2905
law 2923
subst 2909 2904 2885 2922 2924
+ 2899 1
+ 996 2912
= 2926 2927
+ 998 5
+ 2929 1
+ 998 8
= 2930 2931
all 2932
spec 23 61 363
spec 2933 848 2934
spec 2928 2897 2935
subst 2903 2905 2886 2925 2936
* 5 446
* 257 446
+ 2938 2939
* 17 2805
* 379 2805
+ 2941 2942
= 2943 1
+ 2896 2939
+ 2899 2942
= 2946 2926
= 2942 1
+ 260 2842
+ 380 2848
= 2950 1
+ 2882 2842
+ 991 2848
= 2953 2910
= 382 861
spec 63 257 363
spec 2955 109 2956
refl 2952
law 2958
subst 2954 2842 2883 2957 2959
+ 1 2848
= 2950 2961
spec 2955 1 2956
refl 2949
law 2964
subst 2962 260 2882 2963 2965
subst 2951 2952 2897 2960 2966
* 379 8
+ 380 382
= 2968 2969
spec 2108 1 2109
spec 2970 109 2971
subst 2948 2949 2897 2967 2972
refl 2945
law 2974
subst 2947 2939 2897 2973 2975
+ 1 2942
= 2943 2977
= 2941 1
+ 56 848
+ 66 2858
+ 1 2858
= 2981 2982
= 67 737
spec 63 5 363
spec 2984 1 2985
refl 2980
law 2987
subst 2983 56 61 2986 2988
* 109 8
+ 132 218
= 2990 2991
all 2992
spec 71 5 363
spec 2993 1 2994
spec 69 109 2995
subst 2979 2980 2896 2989 2996
refl 2940
law 2998
subst 2978 2938 2896 2997 2999
subst 2944 2945 2898 2976 3000
* 2893 1
+ 67 382
= 3002 3003
* 143 1
+ 218 56
= 3005 3006
all 3007
spec 77 5 363
spec 3008 257 3009
spec 3004 446 3010
subst 2895 2940 2898 3001 3011
subst 2895 2898 2886 2937 3012
* 2891 110
* 2893 1645
= 3015 3002
refl 3014
law 3017
subst 3016 110 446 2309 3018
* 1 1645
= 2888 3020
spec 1365 5 1366
refl 2887
law 3023
subst 3021 1816 2891 3022 3024
subst 2890 3014 2892 3019 3025
subst 2890 2892 2886 3013 3026
subst 2889 2887 2886 3027 3024
+ 2882 848
+ 61 3029
+ 2883 3030
+ 991 2858
+ 996 3032
+ 2900 3033
= 3034 1
+ 2883 3029
+ 61 3036
+ 2900 3032
+ 996 3038
= 3039 2908
= 3038 1
+ 2883 848
+ 2882 3042
+ 2900 2858
+ 991 3044
= 3045 2910
+ 2900 1
+ 1 2900
= 3047 3048
spec 15 2883 363
spec 3049 848 3050
refl 3043
law 3052
subst 3046 3042 2884 3051 3053
+ 2900 2910
+ 991 3047
= 3055 3056
* 257 648
+ 3058 8
+ 3058 1
+ 5 3060
= 3059 3061
all 3062
spec 34 2883 363
spec 3063 2882 3064
spec 3057 848 3065
subst 3041 3043 2885 3054 3066
refl 3037
law 3068
subst 3040 3036 2885 3067 3069
+ 2900 2908
+ 996 3047
= 3071 3072
spec 3063 61 3064
spec 3073 3029 3074
subst 3035 3037 2886 3070 3075
* 1816 1
+ 848 3077
+ 2883 3078
+ 2900 2872
= 3080 3047
= 2872 1
+ 61 2882
+ 848 3083
+ 996 991
+ 2858 3085
= 3086 1
+ 848 2882
+ 61 3088
+ 2858 991
+ 996 3090
= 3091 2908
= 2912 2982
spec 15 848 363
spec 3093 2882 3094
refl 3089
law 3096
subst 3092 3088 3029 3095 3097
+ 2858 2908
= 3099 2927
spec 2919 61 2920
spec 3100 2882 3101
subst 3087 3089 3030 3098 3102
= 2872 2912
= 2871 1
* 2891 1
* 2893 5
= 3107 1
+ 56 260
+ 66 380
= 3110 1
+ 61 260
+ 996 380
= 3113 2908
refl 3112
law 3115
subst 3114 260 2882 2963 3116
= 3110 2077
refl 3109
law 3119
subst 3118 56 61 2986 3120
subst 3111 3112 3083 3117 3121
spec 3004 1 3010
subst 3108 3109 3083 3122 3123
= 2871 61
refl 3077
law 3126
subst 3125 1816 2891 3022 3127
subst 3105 3106 3083 3124 3128
refl 3078
law 3130
subst 3104 3077 3083 3129 3131
subst 3082 3084 3030 3103 3132
refl 3079
law 3134
subst 3081 3078 3030 3133 3135
+ 1 2872
= 2873 3137
+ 2842 3078
refl 3139
law 3140
subst 3138 2842 2883 2957 3141
subst 2881 3079 3031 3136 3142
subst 2881 3031 2886 3076 3143
subst 2881 2886 2887 3028 3144
subst 2875 110 17 2880 3145
subst 2861 1816 124 2870 3146
mp 2856 2857 3147
intro 3148
mp 2853 363 3149
intro 3150
gen 3151
mp 113 363 3152
intro 3153
dne 3154
mp 2847 363 3155
intro 3156
gen 3157
mp 128 363 3158
intro 3159
dne 3160
intro 3161
intro 3162
gen 3163
gen 3164
gen 3165
gen 3166
mp 142 2841 3167
intro 3168
= 125 17
imp 3170 86
all 3171
imp 3172 86
= 981 109
imp 3174 86
all 3175
imp 3176 86
+ 124 8
= 3178 17
spec 3175 8 363
+ 257 18
= 3181 1
= 3181 13
= 1 124
= 1 2763
refl 1645
law 3186
subst 3185 1645 109 363 3187
refl 109
law 3189
subst 3184 109 1645 3188 3190
+ 1 2805
+ 2763 5
= 1 3193
= 3193 1
+ 17 257
+ 3196 5
= 3197 1
+ 5 841
spec 32 124 2781
+ 17 1816
= 3201 25
spec 983 1 984
refl 2815
law 3204
subst 3202 125 841 3203 3205
+ 3196 1
+ 17 981
= 3207 3208
spec 2792 124 2793
spec 3209 1 3210
subst 3198 2815 3199 3206 3211
subst 3198 3199 3192 3200 3212
= 3193 13
spec 983 5 984
refl 1805
law 3216
subst 3214 1645 2805 3215 3217
subst 3195 2814 3192 3213 3218
subst 3194 1805 3192 3219 3217
+ 124 13
+ 257 1725
= 3222 1
+ 1 1645
+ 5 2763
= 3225 8
refl 3224
law 3227
subst 3226 1645 2805 3215 3228
spec 1254 1 1255
spec 2318 5 3230
subst 3223 3224 3192 3229 3231
= 3181 981
refl 3178
law 3234
subst 3233 8 13 1761 3235
subst 3182 3221 3192 3232 3236
subst 3182 3192 1805 3220 3237
subst 3183 1645 109 3191 3238
subst 3182 110 17 2880 3239
mp 3179 3180 3240
intro 3241
mp 3177 363 3242
intro 3243
gen 3244
mp 113 363 3245
intro 3246
dne 3247
mp 3173 363 3248
intro 3249
gen 3250
mp 113 363 3251
intro 3252
dne 3253
intro 3254
intro 3255
gen 3256
gen 3257
gen 3258
mp 123 3169 3259
intro 3260
spec 103 0 363
= 2413 1
subst 3263 5 1 363 428
mp 2201 3262 3264
intro 3265
intro 3266
gen 3267
gen 3268
mp 108 3261 3269
intro 3270
spec 97 1 363
spec 3 1 363
mp 3 3272 3273
intro 3274
gen 3275
mp 100 3271 3276
intro 3277
= 2192 1
spec 92 0 363
mp 3279 3280 2206
intro 3281
gen 3282
mp 95 3278 3283
intro 3284
* 1 0
= 3286 0
spec 87 0 363
mul0 1
law 3289
mp 3287 3288 3290
intro 3291
gen 3292
mp 90 3285 3293
intro 3294
* 66 170
* 5 170
* 17 3297
= 3296 3298
imp 81 3299
all 3300
* 56 0
* 5 3286
= 3302 3303
ind 81
* 66 0
= 3306 1
= 0 1
* 5 0
= 416 67
= 1 3309
refl 3286
law 3312
subst 3311 3286 0 3290 3313
refl 3309
law 3315
subst 3310 0 3286 3314 3316
= 1 416
mul0 5
law 3319
subst 3318 3309 0 3320 3316
subst 3308 3309 3303 3317 3321
mul0 56
law 3323
subst 3307 0 3303 3322 3324
mp 3304 3305 3325
* 803 6
= 3327 1
+ 79 66
* 803 5
+ 3330 803
= 3331 1
+ 80 66
* 109 66
+ 3334 803
= 3335 1
+ 56 5
* 17 3337
+ 66 17
* 109 3339
= 3340 218
* 17 6
= 1 3342
mulS 5 1
law 3344
refl 3297
law 3346
subst 3343 3297 3337 3345 3347
refl 3338
law 3349
subst 3341 3337 3297 3348 3350
= 1 3340
+ 66 1
* 109 3353
+ 3334 218
= 3354 3355
* 124 8
+ 291 293
= 3357 3358
all 3359
spec 71 17 363
spec 3360 56 3361
spec 3356 5 3362
subst 3352 3338 3333 3363 3350
subst 3336 3338 3298 3351 3364
+ 1 803
= 3331 3366
refl 3329
law 3368
subst 3367 79 80 363 3369
subst 3332 3333 3298 3365 3370
mulS 66 1
law 3372
subst 3328 3329 3298 3371 3373
intro 3374
gen 3375
mp 3301 3326 3376
gen 3377
gen 3378
mp 84 3295 3379
intro 3380
* 1771 5
= 3382 1
* 1 18
* 5 1771
= 3385 1
+ 737 61
+ 848 996
= 3388 1
+ 67 61
+ 132 996
+ 132 1
= 3391 3392
spec 63 1 363
spec 62 5 3394
refl 3390
law 3396
subst 3393 61 56 3395 3397
+ 1 996
= 3388 3399
spec 62 17 3394
refl 3387
law 3402
subst 3400 737 67 3401 3403
subst 3389 3390 74 3398 3404
* 5 110
+ 848 56
= 3406 3407
spec 71 1 363
spec 70 17 3409
spec 3408 5 3410
subst 3386 3387 74 3405 3411
* 1771 1
* 1 1771
= 3413 3414
spec 63 18 363
spec 3415 1 3416
subst 3383 3384 74 3412 3417
gen 3418
gen 3419
gen 3420
mp 78 3381 3421
intro 3422
* 17 2556
* 17 170
+ 66 3425
= 3424 3426
imp 69 3427
all 3428
* 5 2192
+ 56 3309
= 3430 3431
ind 69
* 17 426
= 3434 1
= 66 1
+ 56 0
+ 66 0
= 3438 3353
refl 3437
law 3440
subst 3439 0 3309 3321 3441
= 1 3438
add0 56
law 3444
subst 3443 3437 56 3445 3441
subst 3436 3437 3431 3442 3446
= 3434 67
refl 3430
law 3449
subst 3448 2192 1 2206 3450
subst 3435 56 3431 3447 3451
mp 3432 3433 3452
* 109 2570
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
+ 803 132
+ 3465 109
= 3466 1
+ 67 17
+ 66 3468
+ 132 109
+ 803 3470
+ 803 1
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
+ 803 3392
= 3484 3485
* 124 109
+ 3487 5
+ 3488 1
+ 3487 8
= 3489 3490
all 3491
spec 23 66 363
spec 3492 67 3493
spec 3486 17 3494
subst 3467 3469 3426 3483 3495
= 3462 446
refl 3460
law 3498
subst 3497 65 68 363 3499
subst 3463 3464 3426 3496 3500
mulS 17 8
law 3502
subst 3459 3460 3426 3501 3503
= 3454 218
addS 5 1
law 3506
refl 3424
law 3508
subst 3505 2556 9 3507 3509
subst 3455 3456 3426 3504 3510
intro 3511
gen 3512
mp 3429 3453 3513
gen 3514
gen 3515
mp 72 3423 3516
intro 3517
* 170 5
= 3297 3519
imp 62 3520
all 3521
= 3286 48
ind 62
= 3309 1
* 0 5
= 1 3526
spec 49 1 363
refl 48
law 3529
subst 3527 48 0 3528 3530
subst 3525 0 48 3531 3290
mp 3523 3524 3532
= 3342 1
= 3339 1
+ 61 5
* 6 17
= 1 3537
spec 59 1 363
spec 58 5 3539
refl 3519
law 3541
subst 3538 3519 3536 3540 3542
= 3339 42
refl 3337
law 3545
subst 3544 56 61 363 3546
subst 3535 3536 3519 3543 3547
subst 3534 3337 3519 3548 3345
intro 3549
gen 3550
mp 3522 3533 3551
gen 3552
mp 64 3518 3553
intro 3554
* 6 170
+ 3297 170
= 3556 3557
imp 58 3558
all 3559
* 170 0
+ 3286 0
= 3561 3562
ind 58
* 6 0
= 3565 1
+ 3309 0
= 1 3567
add0 3286
law 3569
refl 3562
law 3571
subst 3568 3562 3286 3570 3572
subst 3308 3286 3562 3573 3314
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
= 3600 2558
refl 3599
law 3602
subst 3601 3337 3297 3348 3603
= 1 3600
addS 3337 1
law 3606
subst 3605 3599 3595 3607 3603
subst 3598 3599 3557 3604 3608
= 3592 170
+ 3586 1
+ 3353 5
= 3611 3612
+ 803 5
+ 3614 1
+ 3472 5
= 3615 3616
all 3617
spec 29 56 363
spec 3618 1 3619
spec 3613 5 3620
refl 3590
law 3622
subst 3610 3589 3594 3621 3623
subst 3593 3595 3557 3609 3624
addS 57 5
law 3626
subst 3588 3590 3557 3625 3627
= 3583 2562
refl 3581
law 3630
subst 3629 55 57 363 3631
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
* 5 51
= 3643 1
+ 3286 1
+ 3309 5
= 3646 1
= 3646 13
refl 3645
law 3649
subst 3648 3286 0 3290 3650
subst 3647 2 1 3273 3651
mulS 1 0
law 3653
subst 3644 3645 1 3652 3654
gen 3655
mp 54 3642 3656
intro 3657
* 0 170
= 3659 0
imp 49 3660
all 3661
* 0 0
= 3663 0
ind 49
mul0 0
law 3666
mp 3664 3665 3667
* 0 6
= 3669 1
+ 48 0
+ 3526 0
= 3672 1
add0 48
law 3674
subst 3673 48 0 363 3675
mulS 0 1
law 3677
subst 3670 3671 0 3676 3678
intro 3679
gen 3680
mp 3662 3668 3681
mp 50 3658 3682
intro 3683
= 110 25
= 109 17
imp 3685 3686
= 125 8
= 124 5
imp 3688 3689
all 3690
spec 40 17 363
spec 3691 5 3692
spec 3687 1 3693
= 1262 1
spec 14 5 2327
subst 3695 13 8 3696 363
subst 421 42 8 3697 449
mp 36 3694 3698
intro 3699
gen 3700
gen 3701
gen 3702
mp 47 3684 3703
intro 3704
+ 17 170
= 3706 2556
imp 3707 37
imp 38 3708
all 3709
= 426 2192
imp 3711 101
ind 38
subst 3263 2192 1 2206 363
subst 735 426 1 3714 2577
intro 3715
mp 3712 3713 3716
= 2661 9
inj 25 8
law 3719
+ 109 6
= 3721 1
subst 3722 2556 9 3507 363
= 1 3721
addS 17 1
law 3725
refl 3706
law 3727
subst 3724 3706 2661 3726 3728
subst 2664 3706 9 3723 3729
mp 3718 3720 3730
mp 36 363 3731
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
+ 1771 5
= 3743 1
+ 1725 1
+ 1871 1
+ 17 110
= 3746 3747
spec 2792 17 2793
spec 3748 1 3749
= 3743 13
spec 447 5 448
refl 19
law 3753
subst 3751 18 1725 3752 3754
subst 3744 3745 31 3750 3755
= 1 3743
+ 1771 1
+ 109 25
= 3758 3759
= 1805 3178
all 3761
spec 23 17 363
spec 3762 5 3763
spec 3760 1 3764
subst 3757 19 20 3765 3754
subst 3742 19 31 3756 3766
gen 3767
gen 3768
gen 3769
mp 35 3740 3770
intro 3771
+ 17 13
+ 143 17
= 1 3774
spec 3762 1 3763
spec 2791 5 3776
refl 26
law 3778
subst 3775 26 3773 3777 3779
= 3741 110
refl 20
law 3782
subst 3781 8 13 1761 3783
subst 3742 3773 26 3780 3784
subst 3744 20 26 3785 3765
gen 3786
gen 3787
gen 3788
mp 30 3772 3789
intro 3790
+ 18 170
+ 17 2556
= 3792 3793
imp 21 3794
all 3795
+ 8 0
+ 5 2192
= 3797 3798
ind 21
+ 18 0
= 3801 1
= 18 25
= 1 426
refl 2192
law 3805
subst 3804 2192 1 2206 3806
refl 8
law 3808
subst 3803 1 2192 3807 3809
add0 8
law 3811
subst 3802 8 3798 3810 3812
mp 3799 3800 3813
+ 1771 6
= 3815 1
s 19
s 3743
= 3818 1
s 20
s 3741
= 3821 1
+ 17 9
+ 109 3457
= 3824 110
= 1 2570
subst 3826 2556 9 3507 2633
refl 3823
law 3828
subst 3825 9 2556 3827 3829
= 1 3824
addS 17 8
law 3832
subst 3831 3823 3820 3833 3829
subst 3822 3823 3793 3830 3834
= 3818 170
refl 3817
law 3837
subst 3836 19 20 363 3838
subst 3819 3820 3793 3835 3839
addS 18 1
law 3841
subst 3816 3817 3793 3840 3842
intro 3843
gen 3844
mp 3796 3814 3845
gen 3846
gen 3847
mp 24 3791 3848
intro 3849
+ 170 5
= 2556 3851
imp 14 3852
all 3853
= 2192 2
ind 14
= 1 1806
refl 2
law 3858
subst 3857 2 1 3273 3859
subst 2201 1 2 3860 2206
mp 3855 3856 3861
= 3457 1
s 13
+ 6 17
= 1 3865
spec 11 1 363
spec 10 5 3867
refl 3851
law 3869
subst 3866 3851 3864 3868 3870
= 3457 170
refl 9
law 3873
subst 3872 8 13 363 3874
subst 3863 3864 3851 3871 3875
subst 2571 9 3851 3876 3507
intro 3877
gen 3878
mp 3854 3862 3879
gen 3880
mp 16 3850 3881
intro 3882
+ 6 170
s 2556
= 3884 3885
imp 10 3886
all 3887
+ 170 0
= 3889 2332
ind 10
+ 6 0
= 3892 1
subst 2523 1 2192 3807 2545
add0 170
law 3895
subst 3893 170 2332 3894 3896
mp 3890 3891 3897
+ 153 6
= 3899 1
s 7
s 2572
= 3902 1
s 9
s 3457
= 3905 170
refl 3904
law 3907
subst 3906 9 2556 3827 3908
= 3902 170
refl 3901
law 3911
subst 3910 7 9 363 3912
subst 3903 3904 3885 3909 3913
addS 6 1
law 3915
subst 3900 3901 3885 3914 3916
intro 3917
gen 3918
mp 3888 3898 3919
gen 3920
mp 12 3883 3921
intro 3922
+ 0 170
= 3924 170
imp 3 3925
all 3926
+ 0 0
= 3928 0
ind 3
add0 0
law 3931
mp 3929 3930 3932
+ 0 6
= 3934 1
s 2
s 1806
= 3937 170
refl 3936
law 3939
subst 3938 2 1 363 3940
addS 0 1
law 3942
subst 3935 3936 170 3941 3943
intro 3944
gen 3945
mp 3927 3933 3946
mp 4 3923 3947"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0)))))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0)))))))))))) :=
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
