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
v n4
= 26 27
imp 28 5
all 29
imp 30 5
= 26 0
imp 32 5
all 33
imp 34 5
s 20
= 1 36
imp 35 37
imp 31 38
all 39
imp 25 40
all 41
= 26 9
imp 43 5
all 44
imp 45 5
imp 46 38
all 47
imp 42 48
imp 48 42
imp 50 5
imp 49 51
imp 52 5
imp 8 53
all 54
all 55"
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
= 56 109
imp 212 86
all 213
imp 214 86
= 56 17
imp 216 86
all 217
imp 218 86
= 1 51
imp 219 220
imp 215 221
all 222
imp 215 220
imp 219 224
all 225
imp 223 226
all 227
all 228
= 8 0
imp 230 86
all 231
imp 232 86
imp 233 168
all 234
* 109 1
= 236 17
imp 237 86
all 238
imp 239 86
= 236 18
imp 241 86
all 242
imp 243 86
= 236 5
imp 245 86
all 246
imp 247 86
imp 244 248
imp 240 249
all 250
all 251
all 252
imp 244 240
imp 248 254
all 255
all 256
all 257
+ 17 132
+ 0 236
= 259 260
imp 261 86
all 262
imp 263 86
imp 264 86
all 265
imp 266 86
= 67 5
imp 268 86
all 269
imp 270 86
imp 267 271
all 272
all 273
v n5
* 275 5
+ 124 276
* 275 1
+ 109 278
= 277 279
imp 280 86
all 281
imp 282 86
imp 283 86
all 284
imp 285 86
+ 109 276
+ 17 278
= 287 288
imp 289 86
all 290
imp 291 86
imp 292 86
all 293
imp 294 86
= 277 288
imp 296 86
all 297
imp 298 86
imp 299 86
all 300
imp 301 86
imp 295 302
imp 286 303
all 304
all 305
all 306
all 307
* 124 5
+ 109 309
* 124 1
+ 17 311
= 310 312
imp 313 86
all 314
imp 315 86
imp 316 86
all 317
imp 318 86
+ 17 309
+ 109 311
= 320 321
imp 322 86
all 323
imp 324 86
imp 325 86
all 326
imp 327 86
imp 319 328
all 329
all 330
all 331
= 311 109
imp 333 86
all 334
imp 335 86
imp 319 295
imp 336 337
all 338
all 339
all 340
all 341
imp 271 267
all 343
all 344
= 56 124
imp 346 86
all 347
imp 348 86
imp 349 220
imp 215 350
all 351
imp 219 350
all 353
imp 352 354
imp 319 355
all 356
all 357
all 358
imp 114 102
imp 201 168
imp 361 86
imp 360 362
imp 363 86
imp 349 221
all 365
imp 364 366
all 367
imp 223 368
imp 368 223
hyp
imp 364 86
all 372
spec 210 1 371
spec 209 5 374
imp 349 224
all 376
imp 366 354
spec 228 5 371
spec 378 17 379
= 56 275
imp 381 86
all 382
imp 383 86
imp 384 220
imp 215 385
all 386
imp 219 385
all 388
imp 387 389
imp 295 390
v n6
* 392 5
+ 109 393
* 392 1
+ 17 395
= 394 396
imp 397 86
all 398
imp 399 86
imp 400 86
all 401
imp 402 86
= 56 392
imp 404 86
all 405
imp 406 86
imp 407 220
imp 215 408
all 409
imp 219 408
all 411
imp 410 412
imp 403 413
all 414
spec 358 17 371
spec 415 1 416
spec 391 5 417
* 109 51
+ 5 419
+ 17 236
= 420 421
imp 422 86
all 423
imp 424 86
spec 326 51 371
* 17 51
+ 1 427
* 17 0
+ 5 429
= 428 430
spec 423 0 371
= 420 1
= 143 1
* 109 0
+ 17 435
= 1 436
= 436 1
+ 5 0
add0 5
law 440
= 436 25
mul0 17
law 443
refl 430
law 445
subst 442 429 0 444 446
subst 438 439 5 441 447
subst 437 430 5 448 446
mp 360 371 371
intro 450
intro 451
mp 363 371 452
intro 453
dne 454
mp 114 455 371
subst 434 5 430 449 456
= 1 143
+ 1 109
= 110 459
spec 15 17 371
spec 460 1 461
refl 25
law 463
subst 458 25 42 462 464
= 420 8
spec 53 17 371
refl 428
law 468
subst 466 427 17 467 469
subst 433 42 25 465 470
subst 433 25 430 457 471
mp 431 432 472
intro 473
mp 425 426 474
intro 475
mp 328 418 476
imp 384 221
all 478
imp 479 389
spec 228 17 371
spec 480 1 481
imp 129 111
= 110 124
imp 484 86
all 485
imp 486 86
imp 487 168
imp 488 86
imp 483 489
imp 490 86
imp 491 479
spec 492 1 371
mp 364 493 371
mp 366 482 494
mp 354 477 495
mp 352 380 496
mp 377 371 497
intro 498
gen 499
mp 373 375 500
intro 501
dne 502
intro 503
mp 370 371 504
spec 228 1 371
spec 227 17 506
imp 349 385
all 508
imp 509 389
imp 302 510
spec 415 5 416
spec 511 1 512
+ 17 276
= 514 279
imp 515 86
all 516
imp 517 86
imp 518 86
all 519
imp 520 86
imp 295 521
+ 17 393
+ 109 395
= 523 524
imp 525 86
all 526
imp 527 86
imp 528 86
all 529
imp 530 86
imp 403 531
all 532
spec 331 17 371
spec 533 1 534
spec 522 5 535
mp 328 536 476
mp 319 513 537
spec 480 5 481
mp 377 539 371
mp 352 538 540
mp 354 507 541
intro 542
gen 543
intro 544
mp 369 505 545
intro 546
intro 547
gen 548
gen 549
intro 550
spec 508 1 371
+ 124 66
+ 0 67
= 553 554
imp 555 86
all 556
imp 557 86
imp 558 86
all 559
imp 560 86
spec 273 1 371
spec 272 17 562
+ 109 66
= 564 554
imp 565 86
all 566
imp 567 86
imp 568 86
all 569
imp 570 86
+ 109 67
= 553 572
imp 573 86
all 574
imp 575 86
imp 576 86
all 577
imp 578 86
+ 275 132
+ 124 236
= 580 581
imp 582 86
all 583
imp 584 86
imp 585 86
all 586
imp 587 86
+ 124 132
= 589 421
imp 590 86
all 591
imp 592 86
imp 593 86
all 594
imp 595 86
= 580 421
imp 597 86
all 598
imp 599 86
imp 600 86
all 601
imp 602 86
imp 596 603
imp 588 604
+ 392 309
= 606 321
imp 607 86
all 608
imp 609 86
imp 610 86
all 611
imp 612 86
= 606 312
imp 614 86
all 615
imp 616 86
imp 617 86
all 618
imp 619 86
imp 319 620
imp 613 621
all 622
spec 307 1 371
spec 306 17 624
spec 623 5 625
spec 605 0 626
+ 124 67
= 564 628
imp 629 86
all 630
imp 631 86
imp 632 86
all 633
imp 634 86
= 259 581
imp 636 86
all 637
imp 638 86
imp 639 86
all 640
imp 641 86
imp 596 642
spec 331 1 371
spec 330 5 644
spec 643 17 645
+ 124 278
= 287 647
imp 648 86
all 649
imp 650 86
imp 651 86
all 652
imp 653 86
= 67 275
imp 655 86
all 656
imp 657 86
+ 124 393
= 659 396
imp 660 86
all 661
imp 662 86
imp 663 86
all 664
imp 665 86
imp 666 596
imp 658 667
= 236 392
imp 669 86
all 670
imp 671 86
v n7
* 673 5
+ 109 674
* 673 1
+ 17 676
= 675 677
imp 678 86
all 679
imp 680 86
imp 681 86
all 682
imp 683 86
imp 684 319
imp 672 685
all 686
spec 341 1 371
spec 340 109 688
spec 687 5 689
spec 668 17 690
mp 349 691 371
+ 275 393
= 693 396
imp 694 86
all 695
imp 696 86
imp 697 86
all 698
imp 699 86
+ 275 395
= 523 701
imp 702 86
all 703
imp 704 86
imp 705 86
all 706
imp 707 86
imp 700 708
+ 17 674
+ 109 676
= 710 711
imp 712 86
all 713
imp 714 86
imp 715 86
all 716
imp 717 86
imp 684 718
all 719
spec 331 109 371
spec 720 17 721
spec 709 5 722
mp 286 723 371
mp 654 692 724
mp 635 646 725
mp 579 627 726
spec 344 1 371
spec 343 5 728
mp 219 729 371
mp 571 727 730
mp 561 563 731
mp 215 552 732
mp 349 733 371
intro 734
intro 735
gen 736
intro 737
intro 738
gen 739
gen 740
gen 741
mp 359 551 742
intro 743
+ 0 311
= 310 745
imp 746 86
all 747
imp 748 86
imp 749 86
all 750
imp 751 86
= 436 260
imp 753 86
all 754
imp 755 86
spec 750 0 371
= 430 554
spec 754 1 371
= 17 1
= 132 1
* 1 17
+ 0 132
= 1 763
= 763 1
+ 0 762
spec 3 762 371
= 763 2
* 1 109
= 236 769
spec 63 17 371
spec 770 1 771
refl 554
law 773
subst 768 67 762 772 774
subst 765 766 762 767 775
subst 764 554 762 776 774
subst 761 762 554 777 772
= 1 132
refl 67
law 780
subst 779 67 5 371 781
subst 760 67 554 778 782
subst 438 5 554 783 448
mp 758 759 784
intro 785
mp 756 757 786
intro 787
mp 752 371 788
intro 789
gen 790
mp 270 371 791
intro 792
dne 793
intro 794
gen 795
gen 796
mp 345 744 797
intro 798
= 659 524
imp 800 86
all 801
imp 802 86
imp 803 86
all 804
imp 805 86
+ 275 674
+ 124 676
= 807 808
imp 809 86
all 810
imp 811 86
imp 812 86
all 813
imp 814 86
v n8
* 816 5
+ 392 817
* 816 1
+ 275 819
= 818 820
imp 821 86
all 822
imp 823 86
imp 824 86
all 825
imp 826 86
* 109 17
* 673 828
+ 275 829
= 830 808
imp 831 86
all 832
imp 833 86
spec 825 66 371
* 392 66
+ 124 836
* 392 67
+ 109 838
= 837 839
spec 832 67 371
= 830 1
* 392 17
* 843 5
+ 124 844
* 673 109
* 846 17
+ 275 847
= 848 1
+ 275 843
= 850 1
= 659 1
* 843 1
+ 109 853
* 846 5
+ 124 855
= 856 1
* 17 392
* 1 858
+ 859 109
* 673 132
+ 124 861
= 1 862
= 862 1
+ 109 859
+ 1 124
= 125 866
spec 15 109 371
spec 867 859 868
= 862 125
= 861 1
* 392 762
* 5 109
* 673 873
= 874 1
* 1 843
* 5 846
= 877 56
* 1 673
= 676 879
spec 63 392 371
spec 880 17 881
refl 876
law 883
subst 878 843 858 882 884
* 1 392
* 886 17
* 5 673
* 888 1
* 5 676
= 889 890
spec 83 1 371
spec 82 392 892
spec 891 17 893
* 395 17
* 674 109
= 896 769
spec 880 1 881
refl 895
law 899
subst 897 395 886 898 900
= 1 896
* 674 1
* 673 56
= 903 904
* 817 1
* 816 56
= 906 907
all 908
spec 83 392 371
spec 909 1 910
spec 905 17 911
subst 902 895 872 912 900
subst 875 895 887 901 913
subst 875 887 876 894 914
subst 875 876 859 885 915
= 861 676
refl 838
law 918
subst 917 67 762 772 919
subst 871 872 859 916 920
refl 839
law 922
subst 870 838 859 921 923
subst 864 865 860 869 924
subst 863 839 860 925 923
= 856 125
= 855 1
* 858 1
* 109 673
* 930 5
= 931 1
* 17 886
* 109 888
= 934 1
* 762 392
* 873 1
* 5 236
= 937 938
spec 82 17 892
spec 939 392 940
* 67 392
* 132 673
= 943 879
refl 942
law 945
subst 944 67 762 772 946
= 1 943
* 132 1
* 109 56
= 949 950
* 309 1
* 124 56
= 952 953
all 954
spec 83 17 371
spec 955 1 956
spec 951 392 957
subst 948 942 933 958 946
subst 935 942 936 947 959
subst 935 936 859 941 960
* 17 395
* 109 674
= 963 236
refl 962
law 965
subst 964 395 886 898 966
* 930 1
* 109 676
= 968 969
spec 955 392 956
spec 970 1 971
subst 932 962 933 967 972
subst 932 933 859 961 973
= 855 61
refl 853
law 976
subst 975 843 858 882 977
subst 928 929 859 974 978
refl 854
law 980
subst 927 853 859 979 981
subst 857 865 860 869 982
subst 857 860 839 926 983
+ 124 61
= 659 985
= 1 846
refl 843
law 988
subst 987 843 275 371 989
refl 279
law 991
subst 986 275 843 990 992
subst 852 854 839 984 993
subst 851 279 839 994 371
+ 275 762
= 848 996
refl 845
law 998
subst 997 843 275 371 999
subst 849 277 839 995 1000
* 5 858
+ 1002 124
= 1 848
+ 124 1002
+ 275 1
+ 1 275
= 1006 1007
spec 15 124 371
spec 1008 1002 1009
= 848 1006
= 847 1
* 858 5
* 930 17
= 1014 1
* 5 392
* 17 1016
* 17 673
* 109 1018
= 1019 1
* 5 17
* 1021 392
* 17 109
* 1023 1
* 17 236
= 1024 1025
all 951
spec 83 5 371
spec 1027 17 1028
spec 1026 392 1029
* 66 392
* 828 673
= 1032 879
spec 770 5 771
refl 1031
law 1035
subst 1033 66 1021 1034 1036
= 1 1032
* 828 1
* 109 67
= 1039 1040
spec 955 5 956
spec 1041 392 1042
subst 1038 1031 1017 1043 1036
subst 1020 1031 1022 1037 1044
subst 1020 1022 1002 1030 1045
* 17 393
* 673 17
* 109 1048
= 1049 236
spec 880 5 881
refl 1047
law 1052
subst 1050 393 1016 1051 1053
spec 970 5 971
subst 1015 1047 1017 1054 1055
subst 1015 1017 1002 1046 1056
= 847 762
refl 844
law 1059
subst 1058 843 858 882 1060
subst 1012 1013 1002 1057 1061
subst 1011 844 1002 1062 999
subst 849 1005 1003 1010 1063
subst 1004 845 1003 1064 999
= 830 1006
= 829 1
* 392 1021
* 673 1023
= 1069 1
* 5 843
* 17 846
= 1072 67
refl 1071
law 1074
subst 1073 843 858 882 1075
* 1016 17
* 1018 1
* 17 676
= 1078 1079
spec 1027 392 1028
spec 1080 17 1081
* 393 17
* 1048 109
= 1084 769
refl 1083
law 1086
subst 1085 393 1016 1051 1087
= 1 1084
* 1048 1
* 673 67
= 1090 1091
spec 909 5 910
spec 1092 17 1093
subst 1089 1083 1068 1094 1087
subst 1070 1083 1077 1088 1095
subst 1070 1077 1071 1082 1096
subst 1070 1071 1002 1076 1097
= 829 676
refl 836
law 1100
subst 1099 66 1021 1034 1101
subst 1067 1068 1002 1098 1102
refl 837
law 1104
subst 1066 836 1002 1103 1105
subst 842 1005 1003 1010 1106
subst 842 1003 845 1065 1107
subst 842 845 839 1001 1108
mp 840 841 1109
intro 1110
mp 834 835 1111
intro 1112
mp 827 371 1113
intro 1114
gen 1115
mp 282 371 1116
intro 1117
dne 1118
mp 815 371 1119
intro 1120
gen 1121
mp 285 371 1122
intro 1123
dne 1124
mp 806 371 1125
intro 1126
gen 1127
mp 335 371 1128
intro 1129
dne 1130
intro 1131
intro 1132
gen 1133
gen 1134
gen 1135
gen 1136
mp 342 799 1137
intro 1138
= 659 701
imp 1140 86
all 1141
imp 1142 86
imp 1143 86
all 1144
imp 1145 86
spec 1144 1 371
= 312 310
spec 649 5 371
* 275 17
+ 124 1150
= 1 1151
refl 310
law 1153
subst 1152 310 312 371 1154
mp 1148 1149 1155
intro 1156
mp 651 1147 1157
intro 1158
mp 1146 371 1159
intro 1160
gen 1161
mp 315 371 1162
intro 1163
dne 1164
mp 654 371 1165
intro 1166
gen 1167
mp 318 371 1168
intro 1169
dne 1170
intro 1171
gen 1172
gen 1173
gen 1174
mp 332 1139 1175
intro 1176
= 693 524
imp 1178 86
all 1179
imp 1180 86
imp 1181 86
all 1182
imp 1183 86
+ 392 674
= 1185 808
imp 1186 86
all 1187
imp 1188 86
imp 1189 86
all 1190
imp 1191 86
+ 673 817
= 1193 820
imp 1194 86
all 1195
imp 1196 86
imp 1197 86
all 1198
imp 1199 86
v n9
* 1201 5
+ 816 1202
* 1201 1
+ 392 1204
= 1203 1205
imp 1206 86
all 1207
imp 1208 86
imp 1209 86
all 1210
imp 1211 86
+ 124 17
* 816 1213
+ 673 1214
= 1215 820
imp 1216 86
all 1217
imp 1218 86
spec 1210 143 371
* 673 143
+ 392 1221
* 673 25
+ 124 1223
= 1222 1224
spec 1217 25 371
= 1215 1
+ 392 846
+ 1228 674
* 816 124
+ 673 1230
* 816 17
+ 1231 1232
= 1233 1
+ 275 1048
+ 1235 674
* 816 109
+ 392 1237
+ 1238 1232
= 1239 1
+ 807 1048
+ 392 1232
+ 1242 1237
= 1243 1
+ 808 1048
+ 275 817
+ 1246 1237
= 1247 1
+ 1018 124
+ 879 1249
* 816 143
+ 275 1251
= 1 1252
= 1252 1
+ 879 1018
+ 124 1255
* 5 816
* 109 816
+ 1257 1258
+ 275 1259
= 1260 1
+ 124 1018
+ 879 1262
+ 275 1258
+ 1257 1264
+ 1257 1
= 1265 1266
spec 1008 1018 1009
refl 1263
law 1269
subst 1267 1262 1249 1268 1270
+ 275 1266
+ 1257 1006
= 1272 1273
+ 392 8
+ 392 1
+ 5 1276
= 1275 1277
all 1278
spec 34 124 371
spec 1279 879 1280
spec 1274 1018 1281
subst 1261 1263 1250 1271 1282
= 1252 1006
= 1251 1
* 673 42
+ 5 109
* 816 1287
= 1288 1
+ 676 1048
+ 817 1237
= 1291 1
+ 879 1048
+ 1257 1237
= 1294 1266
* 1 816
= 819 1296
spec 63 673 371
spec 1297 17 1298
refl 1293
law 1300
subst 1295 1048 1018 1299 1301
+ 1 1237
= 1291 1303
spec 1297 1 1298
refl 1290
law 1306
subst 1304 676 879 1305 1307
subst 1292 1293 1255 1302 1308
* 816 8
+ 817 819
= 1310 1311
* 1201 8
+ 1202 1204
= 1313 1314
all 1315
spec 71 673 371
spec 1316 1 1317
spec 1312 17 1318
subst 1289 1290 1255 1309 1319
= 1251 819
refl 1223
law 1322
subst 1321 25 42 462 1323
subst 1285 1286 1255 1320 1324
refl 1224
law 1326
subst 1284 1223 1255 1325 1327
subst 1254 1256 1250 1283 1328
subst 1253 1224 1250 1329 1327
+ 879 124
+ 1331 1018
+ 1257 275
+ 1333 1258
= 1334 1
+ 1333 1
= 1336 1273
* 17 1201
+ 1338 5
+ 1339 1
+ 1338 8
= 1340 1341
all 1342
spec 23 879 371
spec 1343 124 1344
spec 1337 1018 1345
subst 1335 1263 1250 1271 1346
+ 1331 1048
+ 1333 1237
= 1349 1336
refl 1348
law 1351
subst 1350 1048 1018 1299 1352
= 1247 1303
= 1246 1
+ 124 879
spec 1008 879 1009
= 1246 1006
refl 808
law 1359
subst 1358 676 879 1305 1360
subst 1355 1356 1331 1357 1361
refl 1245
law 1363
subst 1354 808 1331 1362 1364
subst 1248 1348 1332 1353 1365
subst 1248 1332 1250 1347 1366
subst 1248 1250 1224 1330 1367
= 1243 1303
refl 1241
law 1370
subst 1369 807 808 371 1371
subst 1244 1245 1224 1368 1372
+ 1018 275
+ 888 1374
= 1 1243
+ 888 275
+ 1377 1018
* 17 816
+ 1379 392
+ 1380 1258
= 1381 1
+ 275 1018
+ 888 1383
+ 392 1258
+ 1379 1385
+ 1379 1
= 1386 1387
+ 1 392
= 1276 1389
spec 15 275 371
spec 1390 1018 1391
refl 1384
law 1393
subst 1388 1383 1374 1392 1394
+ 1380 1
+ 1379 1276
= 1396 1397
* 109 1201
+ 1399 5
+ 1400 1
+ 1399 8
= 1401 1402
all 1403
spec 23 888 371
spec 1404 275 1405
spec 1398 1018 1406
subst 1382 1384 1375 1395 1407
+ 1377 1048
+ 1380 1237
= 1410 1396
refl 1409
law 1412
subst 1411 1048 1018 1299 1413
= 1242 1
+ 275 888
spec 1390 888 1391
= 1242 1276
spec 1297 5 1298
refl 807
law 1420
subst 1418 674 888 1419 1421
subst 1415 1416 1377 1417 1422
subst 1369 807 1377 1423 1371
subst 1244 1409 1378 1414 1424
subst 1244 1378 1375 1408 1425
subst 1376 1241 1375 1426 1371
+ 1374 888
+ 1258 392
+ 1429 1379
= 1430 1
+ 1018 1377
+ 1258 1387
+ 1258 1
+ 1379 1434
= 1433 1435
* 124 1201
+ 1437 8
+ 1437 1
+ 5 1439
= 1438 1440
all 1441
spec 34 1018 371
spec 1442 888 1443
spec 1436 275 1444
+ 1018 1416
+ 392 1379
+ 1258 1447
= 1448 1434
refl 1446
law 1450
subst 1449 1416 1377 1417 1451
+ 1429 1
+ 1258 1276
= 1453 1454
+ 1437 5
+ 1456 1
= 1457 1438
all 1458
spec 23 1018 371
spec 1459 275 1460
spec 1455 888 1461
subst 1431 1446 1432 1452 1462
subst 1431 1432 1375 1445 1463
+ 1374 674
+ 1429 1232
= 1466 1453
refl 1465
law 1468
subst 1467 674 888 1419 1469
+ 1 1232
= 1239 1471
= 1238 1
= 1238 1276
refl 1235
law 1475
subst 1474 1048 1018 1299 1476
subst 1473 1383 1374 1392 1477
refl 1236
law 1479
subst 1472 1235 1374 1478 1480
subst 1240 1465 1428 1470 1481
subst 1240 1428 1375 1464 1482
subst 1240 1375 1241 1427 1483
subst 1240 1241 1224 1373 1484
= 1233 1471
refl 1229
law 1487
subst 1486 1228 1235 371 1488
subst 1234 1236 1224 1485 1489
+ 930 392
+ 888 1491
= 1 1233
+ 1491 888
* 124 816
+ 1495 673
+ 1496 1379
= 1497 1
+ 888 392
+ 930 1499
+ 1495 1387
+ 1495 1
+ 1379 1502
= 1501 1503
* 275 1201
+ 1505 8
+ 1505 1
+ 5 1507
= 1506 1508
all 1509
spec 34 930 371
spec 1510 888 1511
spec 1504 392 1512
+ 392 888
+ 930 1514
+ 673 1379
+ 1495 1516
= 1517 1502
+ 673 1
+ 1 673
= 1519 1520
spec 15 392 371
spec 1521 888 1522
refl 1515
law 1524
subst 1518 1514 1499 1523 1525
+ 1496 1
+ 1495 1519
= 1527 1528
+ 1505 5
+ 1530 1
= 1531 1506
all 1532
spec 23 930 371
spec 1533 392 1534
spec 1529 888 1535
subst 1498 1515 1500 1526 1536
subst 1498 1500 1492 1513 1537
+ 1491 674
+ 1496 1232
= 1540 1527
refl 1539
law 1542
subst 1541 674 888 1419 1543
= 1231 1
+ 392 930
spec 1521 930 1522
= 1231 1519
spec 1297 109 1298
refl 1228
law 1550
subst 1548 846 930 1549 1551
subst 1545 1546 1491 1547 1552
subst 1486 1228 1491 1553 1488
subst 1234 1539 1494 1544 1554
subst 1234 1494 1492 1538 1555
subst 1493 1229 1492 1556 1488
+ 888 930
+ 392 1558
+ 1379 1495
+ 673 1560
= 1561 1
+ 888 1546
+ 673 1495
+ 1379 1564
= 1565 1387
refl 1563
law 1567
subst 1566 1546 1491 1547 1568
+ 673 1387
+ 1379 1519
= 1570 1571
+ 816 8
+ 816 1
+ 5 1574
= 1573 1575
all 1576
spec 34 392 371
spec 1577 888 1578
spec 1572 930 1579
subst 1562 1563 1492 1569 1580
= 1215 1519
= 1214 1
* 673 1287
+ 17 124
* 816 1585
= 1586 1
+ 674 846
+ 1232 1230
= 1589 1
+ 888 846
+ 1379 1230
= 1592 1387
refl 1591
law 1594
subst 1593 846 930 1549 1595
+ 1 1230
= 1589 1597
refl 1588
law 1599
subst 1598 674 888 1419 1600
subst 1590 1591 1558 1596 1601
* 816 25
+ 1232 819
= 1603 1604
spec 1316 5 1317
spec 1605 109 1606
subst 1587 1588 1558 1602 1607
= 1214 819
spec 867 5 868
refl 1221
law 1611
subst 1609 143 1287 1610 1612
subst 1583 1584 1558 1608 1613
refl 1222
law 1615
subst 1582 1221 1558 1614 1616
subst 1227 1559 1492 1581 1617
subst 1227 1492 1229 1557 1618
subst 1227 1229 1224 1490 1619
mp 1225 1226 1620
intro 1621
mp 1219 1220 1622
intro 1623
mp 1212 371 1624
intro 1625
gen 1626
mp 811 371 1627
intro 1628
dne 1629
mp 1200 371 1630
intro 1631
gen 1632
mp 814 371 1633
intro 1634
dne 1635
mp 1192 371 1636
intro 1637
gen 1638
mp 282 371 1639
intro 1640
dne 1641
mp 1184 371 1642
intro 1643
gen 1644
mp 285 371 1645
intro 1646
dne 1647
intro 1648
intro 1649
gen 1650
gen 1651
gen 1652
gen 1653
mp 308 1177 1654
intro 1655
+ 109 130
= 311 1657
imp 1658 86
all 1659
imp 1660 86
= 311 130
imp 1662 86
all 1663
imp 1664 86
= 278 5
imp 1666 86
all 1667
imp 1668 86
+ 124 5
= 278 1670
imp 1671 86
all 1672
imp 1673 86
= 278 124
imp 1675 86
all 1676
imp 1677 86
imp 1674 1678
imp 1669 1679
= 395 5
imp 1681 86
all 1682
imp 1683 86
= 395 18
imp 1685 86
all 1686
imp 1687 86
= 395 17
imp 1689 86
all 1690
imp 1691 86
imp 1688 1692
imp 1684 1693
all 1694
spec 257 109 371
spec 1695 17 1696
spec 1680 132 1697
= 132 132
spec 1663 5 371
refl 132
law 1701
mp 1699 1700 1702
intro 1703
mp 1665 1698 1704
= 236 259
spec 1659 1 371
= 309 1
= 1 1657
refl 259
law 1710
subst 1709 259 260 371 1711
+ 0 309
= 1 1713
= 1713 1
+ 0 769
spec 3 769 371
= 1713 2
* 1 124
= 311 1719
spec 63 109 371
spec 1720 1 1721
refl 260
law 1723
subst 1718 236 769 1722 1724
subst 1715 1716 769 1717 1725
subst 1714 260 769 1726 1724
subst 1708 769 260 1727 1722
subst 1708 260 259 1712 1728
mp 1706 1707 1729
intro 1730
mp 1661 1705 1731
mp 336 371 1732
intro 1733
gen 1734
mp 263 371 1735
intro 1736
dne 1737
mp 240 371 1738
intro 1739
gen 1740
mp 266 371 1741
intro 1742
dne 1743
intro 1744
gen 1745
gen 1746
mp 274 1656 1747
intro 1748
+ 5 17
= 236 1750
imp 1751 86
all 1752
imp 1753 86
= 311 17
imp 1755 86
all 1756
imp 1757 86
= 311 18
imp 1759 86
all 1760
imp 1761 86
= 311 5
imp 1763 86
all 1764
imp 1765 86
imp 1762 1766
imp 1758 1767
= 278 17
imp 1769 86
all 1770
imp 1771 86
= 278 18
imp 1773 86
all 1774
imp 1775 86
imp 1776 1669
imp 1772 1777
all 1778
spec 252 17 371
spec 1779 1 1780
spec 1768 5 1781
mp 248 1782 371
= 25 42
spec 15 5 371
spec 1784 1 1785
subst 1766 8 13 1786 371
mp 1754 1783 1787
intro 1788
intro 1789
gen 1790
gen 1791
gen 1792
mp 258 1749 1793
intro 1794
+ 109 17
= 311 1796
imp 1797 86
all 1798
= 278 109
imp 1800 86
all 1801
imp 1802 86
+ 124 109
+ 1804 1
= 1805 124
imp 1806 86
all 1807
imp 1808 86
= 17 0
= 1 109
refl 17
law 1812
subst 1811 17 0 371 1813
spec 89 124 371
subst 1684 0 17 1814 1815
intro 1816
= 110 0
imp 1818 86
all 1819
imp 1820 86
spec 234 17 371
+ 109 124
+ 1823 1
+ 0 124
= 1824 1825
imp 1826 86
all 1827
imp 1828 86
+ 1670 1
+ 0 5
= 1830 1831
imp 1832 86
all 1833
imp 1834 86
= 125 0
imp 1836 86
all 1837
imp 1838 86
imp 1835 1839
+ 275 5
+ 1841 1
= 1842 18
imp 1843 86
all 1844
imp 1845 86
= 1006 17
imp 1847 86
all 1848
imp 1849 86
imp 1846 1850
all 1851
spec 151 17 371
spec 1852 0 1853
spec 1840 109 1854
= 1805 1825
imp 1856 86
all 1857
imp 1858 86
= 1824 1804
imp 1860 86
all 1861
imp 1862 86
+ 124 275
+ 1864 1
+ 275 124
= 1865 1866
imp 1867 86
all 1868
imp 1869 86
+ 1866 1
= 1871 5
imp 1872 86
all 1873
imp 1874 86
= 1865 5
imp 1876 86
all 1877
imp 1878 86
imp 1875 1879
imp 1870 1880
+ 0 109
+ 275 392
+ 1883 1
= 1884 17
imp 1885 86
all 1886
imp 1887 86
= 1884 5
imp 1889 86
all 1890
imp 1891 86
imp 105 1892
imp 1888 1893
all 1894
+ 17 109
spec 122 1896 371
spec 1895 1796 1897
spec 1881 1882 1898
= 1896 1796
= 1823 1
imp 1901 1879
spec 107 1896 371
spec 1902 1796 1903
= 1 1804
spec 867 17 868
refl 1796
law 1907
subst 1905 1796 1896 1906 1908
mp 1900 1904 1909
mp 1863 1899 1910
= 125 1825
imp 1912 86
all 1913
imp 1914 86
= 1871 275
imp 1916 86
all 1917
imp 1918 86
= 1006 5
imp 1920 86
all 1921
imp 1922 86
imp 1923 1875
imp 1919 1924
+ 392 275
+ 1926 1
= 1927 17
imp 1928 86
all 1929
imp 1930 86
= 1927 5
imp 1932 86
all 1933
imp 1934 86
imp 105 1935
imp 1931 1936
all 1937
spec 122 1796 371
spec 1938 109 1939
spec 1925 1882 1940
mp 1809 1941 371
= 109 1882
= 124 1
imp 1944 1923
spec 107 109 371
spec 1945 1882 1946
= 1 1825
spec 3 109 371
refl 1882
law 1950
subst 1948 1882 109 1949 1951
mp 1943 1947 1952
mp 1915 1942 1953
mp 1859 1911 1954
mp 1829 1855 1955
mp 1821 1822 1956
mp 1810 1817 1957
intro 1958
+ 276 1
= 1960 124
imp 1961 86
all 1962
imp 1963 86
= 1805 276
imp 1965 86
all 1966
imp 1967 86
= 1871 843
imp 1969 86
all 1970
imp 1971 86
+ 843 1
= 1973 5
imp 1974 86
all 1975
imp 1976 86
imp 1977 1875
imp 1972 1978
spec 1938 311 1939
spec 1979 109 1980
= 1796 311
= 1804 1
imp 1983 1875
spec 107 1796 371
spec 1984 311 1985
= 1 276
refl 311
law 1988
subst 1987 311 1796 371 1989
mp 1982 1986 1990
mp 1968 1981 1991
+ 1150 1
= 1993 124
imp 1994 86
all 1995
imp 1996 86
= 1960 1150
imp 1998 86
all 1999
imp 2000 86
* 392 109
= 1973 2002
imp 2003 86
all 2004
imp 2005 86
+ 2002 1
= 2007 5
imp 2008 86
all 2009
imp 2010 86
imp 2011 1977
imp 2006 2012
+ 846 1
= 2014 17
imp 2015 86
all 2016
imp 2017 86
= 2014 5
imp 2019 86
all 2020
imp 2021 86
imp 105 2022
imp 2018 2023
all 2024
spec 122 311 371
spec 2025 309 2026
spec 2013 109 2027
= 1006 275
imp 2029 86
all 2030
imp 2031 86
= 1276 392
imp 2033 86
all 2034
imp 2035 86
= 1973 393
imp 2037 86
all 2038
imp 2039 86
imp 105 2040
imp 2036 2041
= 1519 673
imp 2043 86
all 2044
imp 2045 86
+ 1048 1
= 2047 674
imp 2048 86
all 2049
imp 2050 86
imp 105 2051
imp 2046 2052
all 2053
= 1574 109
imp 2055 86
all 2056
imp 2057 86
+ 1232 1
= 2059 132
imp 2060 86
all 2061
imp 2062 86
imp 105 2063
imp 2058 2064
all 2065
all 2066
spec 141 124 371
spec 2067 124 2068
spec 2054 1 2069
spec 2042 5 2070
spec 94 124 371
mp 2032 2071 2072
imp 118 86
= 8 109
imp 2075 86
all 2076
imp 2077 86
imp 2074 2078
spec 183 5 371
spec 2079 1 2080
mp 177 2081 371
mp 181 2073 2082
mp 2001 2028 2083
= 309 109
= 1150 1
imp 2086 2011
spec 107 309 371
spec 2087 109 2088
mp 2085 2089 371
mp 1997 2084 2090
mp 1964 1992 2091
mp 1809 1959 2092
mp 1803 371 2093
intro 2094
= 395 124
imp 2096 86
all 2097
imp 2098 86
spec 2097 1 371
= 647 1804
+ 1 393
= 2102 866
= 393 124
imp 2103 2104
+ 1 1048
= 2106 13
= 1048 5
imp 2107 2108
all 2109
spec 46 278 371
spec 2110 109 2111
spec 2105 124 2112
= 693 1
+ 1150 278
+ 2002 393
= 2116 1
* 275 25
* 392 143
= 2119 1
= 2119 395
refl 2118
law 2122
subst 2121 25 5 371 2123
subst 2120 276 1804 371 2124
= 1 2119
* 392 110
+ 2002 395
= 2127 2128
* 673 8
+ 674 676
= 2130 2131
all 2132
spec 71 275 371
spec 2133 17 2134
spec 2129 1 2135
subst 2126 2118 2115 2136 2123
subst 2117 2118 1804 2125 2137
= 693 2102
= 1 2002
refl 1150
law 2141
subst 2140 1150 124 371 2142
refl 647
law 2144
subst 2139 124 1150 2143 2145
subst 2114 2115 1804 2138 2146
mp 2101 2113 2147
mp 1800 2100 2148
intro 2149
mp 2099 371 2150
intro 2151
gen 2152
mp 104 371 2153
intro 2154
dne 2155
mp 1803 371 2156
intro 2157
mp 177 2095 2158
intro 2159
dne 2160
mp 1803 371 2161
intro 2162
gen 2163
mp 1799 371 2164
intro 2165
dne 2166
mp 1758 371 2167
intro 2168
gen 2169
mp 239 371 2170
intro 2171
dne 2172
intro 2173
intro 2174
gen 2175
gen 2176
gen 2177
mp 253 1795 2178
intro 2179
spec 196 1 371
spec 195 0 2181
mp 233 2182 371
spec 99 1 371
mp 99 2183 2184
intro 2185
gen 2186
mp 235 2180 2187
intro 2188
spec 376 1 371
mp 215 2190 371
mp 219 2191 371
intro 2192
intro 2193
gen 2194
intro 2195
gen 2196
gen 2197
mp 229 2189 2198
intro 2199
imp 487 198
imp 129 168
imp 2202 86
imp 2201 2203
imp 2204 86
imp 2205 86
all 2206
imp 2207 86
spec 2206 1 371
intro 371
mp 202 371 2210
mp 114 371 371
intro 2212
dne 2213
intro 2214
mp 203 2211 2215
intro 2216
mp 206 2209 2217
intro 2218
mp 2208 371 2219
intro 2220
gen 2221
mp 180 2082 2222
intro 2223
dne 2224
mp 209 371 2225
intro 2226
+ 1 0
= 2228 5
imp 181 2229
= 0 0
imp 105 2231
imp 2232 86
imp 2230 2233
imp 2234 86
spec 207 0 371
= 439 1
spec 195 5 2181
mp 181 2238 371
mp 105 2239 371
add0 1
law 2241
subst 2237 1 5 2240 2242
intro 2243
mp 2230 371 2244
refl 0
law 2246
intro 2247
mp 2232 2245 2248
intro 2249
mp 2235 2236 2250
intro 2251
mp 209 371 2252
intro 2253
mp 177 2227 2254
intro 2255
dne 2256
gen 2257
gen 2258
mp 211 2200 2259
intro 2260
= 154 17
imp 2262 86
all 2263
imp 2264 86
spec 166 5 371
s 109
+ 2267 1
= 2268 17
imp 2269 86
all 2270
imp 2271 86
= 2268 5
imp 2273 86
all 2274
imp 2275 86
imp 105 2276
imp 2272 2277
s 124
+ 2279 1
= 2280 17
imp 2281 86
all 2282
imp 2283 86
= 2280 5
imp 2285 86
all 2286
imp 2287 86
imp 105 2288
imp 2284 2289
all 2290
spec 122 6 371
spec 2291 1 2292
spec 2278 5 2293
imp 760 86
imp 2295 2276
imp 118 2296
spec 192 5 371
spec 2297 1 2298
mp 105 2299 371
mp 185 2300 371
mp 189 2294 2301
mp 181 2302 371
mp 2265 2266 2303
intro 2304
dne 2305
intro 2306
intro 2307
gen 2308
gen 2309
mp 197 2261 2310
intro 2311
spec 175 1 371
mp 169 2313 371
= 2280 109
imp 2315 86
all 2316
imp 2317 86
spec 2316 1 371
+ 2279 5
= 2320 1
= 1 1213
refl 143
law 2323
subst 2322 143 17 371 2324
subst 1811 17 143 2325 1813
= 2320 125
= 1 17
refl 5
law 2329
subst 2328 5 170 371 2330
+ 51 459
+ 109 170
+ 124 6
= 1 2334
= 2334 1
+ 51 1
+ 109 2337
+ 51 5
+ 124 2339
= 2340 1
+ 51 110
+ 51 1670
= 2343 2337
spec 867 1 868
refl 2342
law 2346
subst 2344 110 459 2345 2347
+ 124 2337
+ 51 125
= 2349 2350
+ 275 8
+ 5 1006
= 2352 2353
all 2354
spec 34 109 371
spec 2355 51 2356
spec 2351 1 2357
subst 2341 2342 2332 2348 2358
= 2334 125
= 6 1
+ 1 51
spec 15 1 371
spec 14 51 2363
+ 5 51
= 1 2365
= 2365 1
s 2228
s 439
= 2369 170
refl 2368
law 2371
subst 2370 2228 1 2242 2372
addS 1 0
law 2374
subst 2367 2368 170 2373 2375
refl 2362
law 2377
subst 2366 2362 170 2376 2378
subst 2361 2362 2337 2364 2379
refl 2333
law 2381
subst 2360 170 2337 2380 2382
subst 2336 2338 2332 2359 2383
subst 2335 2333 2332 2384 2382
+ 51 109
+ 2386 1
+ 51 124
+ 2388 5
= 2389 1
+ 2388 1
= 2391 2350
+ 2339 1
+ 51 8
= 2393 2394
all 2395
spec 23 51 371
spec 2396 109 2397
spec 2392 1 2398
subst 2390 2342 2332 2348 2399
= 2320 13
= 2279 1
+ 109 51
spec 867 51 868
+ 124 51
= 1 2405
= 2405 1
+ 109 0
s 2408
+ 124 0
s 2410
= 2411 170
add0 109
law 2413
refl 2409
law 2415
subst 2412 2408 109 2414 2416
addS 109 0
law 2418
subst 2407 2409 2267 2417 2419
refl 2403
law 2421
subst 2406 2403 2267 2420 2422
subst 2402 2403 2386 2404 2423
refl 2268
law 2425
subst 2401 2267 2386 2424 2426
subst 2321 2387 2332 2400 2427
subst 2321 2332 2333 2385 2428
subst 2327 170 5 2331 2429
subst 2321 143 17 2326 2430
mp 2269 2319 2431
intro 2432
mp 2318 371 2433
intro 2434
gen 2435
mp 173 2314 2436
intro 2437
dne 2438
mp 2272 371 2439
intro 2440
= 109 1
= 109 110
= 1 5
refl 1
law 2445
subst 2444 1 0 371 2446
= 1 2408
+ 17 0
add0 17
law 2450
refl 2449
law 2452
subst 2448 2449 17 2451 2453
subst 2443 0 1 2447 2454
subst 2442 25 5 371 2455
mp 37 371 2456
intro 2457
dne 2458
mp 2272 371 2459
intro 2460
mp 169 2441 2461
intro 2462
dne 2463
mp 2272 371 2464
intro 2465
gen 2466
mp 104 371 2467
intro 2468
dne 2469
intro 2470
intro 2471
gen 2472
gen 2473
mp 193 2312 2474
intro 2475
imp 189 86
= 8 153
imp 2478 86
all 2479
imp 2480 86
imp 2477 2481
all 2482
imp 183 2483
all 2484
imp 99 86
imp 2486 233
all 2487
ind 183
mp 99 371 2184
intro 2490
dne 2491
intro 2492
gen 2493
mp 2488 2489 2494
= 25 2267
imp 2496 86
all 2497
imp 2498 86
= 8 2279
imp 2500 86
all 2501
imp 2502 86
spec 160 1 371
spec 159 17 2504
= 125 5
imp 2506 86
all 2507
imp 2508 86
imp 2509 86
= 8 124
imp 2511 86
all 2512
imp 2513 86
imp 2510 2514
spec 2515 1 371
= 2280 6
imp 2517 86
all 2518
imp 2519 86
imp 2509 2520
spec 160 17 371
spec 2521 1 2522
mp 118 2523 371
subst 2288 170 5 2331 2524
mp 2272 371 2525
intro 2526
mp 2074 2516 2527
mp 2078 2505 2528
subst 2503 170 5 2331 2529
mp 2499 371 2530
intro 2531
gen 2532
mp 173 2314 2533
intro 2534
dne 2535
mp 2481 371 2536
intro 2537
= 8 2267
imp 2539 86
all 2540
imp 2541 86
spec 99 6 371
subst 2542 0 1 2447 2543
mp 2481 371 2544
intro 2545
mp 169 2538 2546
intro 2547
dne 2548
intro 2549
gen 2550
intro 2551
gen 2552
mp 2485 2495 2553
mp 184 2476 2554
intro 2555
= 170 0
imp 2557 86
= 6 170
imp 2559 86
all 2560
imp 2561 86
imp 2558 2562
imp 175 2563
all 2564
imp 2231 86
= 0 170
imp 2567 86
all 2568
imp 2569 86
imp 2566 2570
ind 175
mp 2231 371 2247
intro 2573
dne 2574
intro 2575
mp 2571 2572 2576
= 170 170
spec 2560 1 371
refl 170
law 2580
mp 2578 2579 2581
intro 2582
intro 2583
intro 2584
gen 2585
mp 2565 2577 2586
mp 176 2556 2587
intro 2588
nz 1
law 2590
+ 5 170
= 2592 439
+ 1 6
= 2594 2228
= 6 0
imp 2595 2596
+ 1 153
= 2598 13
= 153 5
imp 2599 2600
all 2601
spec 46 170 371
spec 2602 0 2603
spec 2597 5 2604
+ 17 6
= 2606 1
+ 153 5
= 2608 1
= 1 2449
refl 439
law 2611
subst 2610 439 5 441 2612
subst 2609 5 439 2613 371
+ 51 13
= 1 2608
+ 51 17
+ 2617 5
= 2618 1
+ 51 18
= 2620 2337
refl 2394
law 2622
subst 2621 8 13 1786 2623
+ 2617 1
+ 51 25
= 2625 2626
spec 2396 5 2397
spec 2627 1 2628
subst 2619 2394 2615 2624 2629
= 2608 13
= 153 1
spec 1784 51 1785
+ 17 51
= 1 2634
= 2634 1
s 2449
= 2637 170
refl 2369
law 2639
subst 2638 439 5 441 2640
addS 5 0
law 2642
subst 2636 2369 6 2641 2643
refl 2365
law 2645
subst 2635 2365 6 2644 2646
subst 2632 2365 2339 2633 2647
refl 7
law 2649
subst 2631 6 2339 2648 2650
subst 2609 2393 2615 2630 2651
subst 2616 7 2615 2652 2650
+ 5 2337
+ 17 2339
= 2655 1
+ 17 2337
= 2657 2626
+ 109 8
+ 5 110
= 2659 2660
all 2661
spec 34 5 371
spec 2662 51 2663
spec 2658 1 2664
subst 2656 2394 2615 2624 2665
= 2606 25
refl 2592
law 2668
subst 2667 170 2337 2380 2669
subst 2607 2654 2615 2666 2670
subst 2607 2615 7 2653 2671
subst 2607 7 439 2614 2672
mp 2593 2605 2673
mp 2557 2591 2674
mp 86 371 2675
intro 2676
gen 2677
mp 164 371 2678
intro 2679
dne 2680
intro 2681
gen 2682
mp 167 2589 2683
intro 2684
= 2268 153
imp 2686 86
all 2687
imp 2688 86
spec 2687 1 371
+ 2267 5
= 2691 170
subst 458 25 5 371 464
subst 2328 5 25 2693 2330
= 2691 1
+ 51 42
s 25
s 143
= 1 2698
= 2698 1
+ 42 51
+ 1287 51
= 2702 1
+ 1 2617
= 2654 2394
spec 34 1 371
spec 33 51 2706
spec 2705 17 2707
+ 1 2634
+ 5 2403
= 2710 8
spec 460 51 461
refl 2709
law 2713
subst 2711 2634 2617 2712 2714
+ 1287 1
= 2716 2660
spec 23 1 371
spec 22 17 2718
spec 2717 51 2719
subst 2703 2709 2704 2715 2720
subst 2703 2704 2696 2708 2721
s 42
= 1 2702
+ 42 0
s 2725
+ 1287 0
s 2727
= 2728 170
add0 42
law 2730
refl 2726
law 2732
subst 2729 2725 42 2731 2733
addS 42 0
law 2735
subst 2703 2726 2723 2734 2736
refl 2701
law 2738
subst 2724 2701 2723 2737 2739
= 2698 170
refl 2697
law 2742
subst 2741 25 42 462 2743
subst 2700 2723 2701 2740 2744
subst 2700 2701 2696 2722 2745
subst 2699 2697 2696 2746 2743
+ 2386 5
= 2748 1
+ 51 143
= 2750 2337
refl 2626
law 2752
subst 2751 25 42 462 2753
= 2387 2342
spec 2396 17 2397
spec 2755 1 2756
subst 2749 2626 2696 2754 2757
= 2691 13
= 2267 1
= 1 2403
= 2403 1
= 2409 170
refl 2637
law 2764
subst 2763 2449 17 2451 2765
addS 17 0
law 2767
subst 2762 2637 153 2766 2768
refl 2634
law 2770
subst 2761 2634 153 2769 2771
subst 2760 2634 2617 2712 2772
refl 154
law 2774
subst 2759 153 2617 2773 2775
subst 2695 2625 2696 2758 2776
subst 2695 2696 2697 2747 2777
subst 2692 25 5 2694 2778
mp 155 2690 2779
intro 2780
mp 2689 371 2781
intro 2782
gen 2783
mp 104 371 2784
intro 2785
dne 2786
intro 2787
gen 2788
gen 2789
mp 161 2685 2790
intro 2791
spec 127 1 371
+ 110 5
= 2794 18
= 1830 110
= 1670 109
imp 2796 2797
+ 275 17
+ 2799 1
= 2800 8
= 2799 5
imp 2801 2802
all 2803
spec 40 110 371
spec 2804 17 2805
spec 2798 5 2806
+ 1670 17
= 2808 1
+ 1 1287
+ 1213 5
= 1 2811
= 2811 1
+ 1585 5
= 2814 1
+ 5 459
spec 2662 1 2663
spec 32 109 2817
+ 17 1670
= 2819 25
refl 2660
law 2821
subst 2820 110 459 2345 2822
+ 1585 1
+ 17 125
= 2824 2825
= 144 2659
all 2827
spec 23 5 371
spec 2828 109 2829
spec 2826 1 2830
subst 2815 2660 2816 2823 2831
subst 2815 2816 2810 2818 2832
= 2811 13
refl 144
law 2835
subst 2834 143 1287 1610 2836
subst 2813 2716 2810 2833 2837
subst 2812 144 2810 2838 2836
+ 459 5
+ 5 124
+ 2841 17
= 2842 1
+ 1 143
+ 5 1213
= 2845 8
refl 2844
law 2847
subst 2846 143 1287 1610 2848
+ 2841 1
+ 5 125
= 2850 2851
spec 22 109 2718
spec 2852 5 2853
subst 2843 2844 2810 2849 2854
= 2808 42
refl 2794
law 2857
subst 2856 110 459 2345 2858
subst 2809 2840 2810 2855 2859
subst 2809 2810 144 2839 2860
subst 2809 144 18 371 2861
mp 2795 2807 2862
mp 111 2793 2863
intro 2864
mp 129 371 2865
intro 2866
gen 2867
mp 147 371 2868
intro 2869
dne 2870
intro 2871
gen 2872
gen 2873
gen 2874
mp 152 2792 2875
intro 2876
* 275 109
+ 2878 1
= 2879 130
imp 2880 86
all 2881
imp 2882 86
* 392 124
+ 2884 1
= 2885 2878
imp 2886 86
all 2887
imp 2888 86
+ 873 311
+ 2878 2890
= 2891 130
spec 2887 2890 371
* 17 124
+ 2894 61
+ 2884 2895
= 2896 769
= 1 275
+ 392 17
= 1 2899
refl 1841
law 2901
subst 2900 1841 124 371 2902
refl 124
law 2904
subst 2898 124 1841 2903 2905
* 2899 5
+ 2894 2907
+ 2884 2908
* 2899 1
= 2909 2910
= 1 1670
refl 110
law 2913
subst 2912 110 17 371 2914
subst 1811 17 110 2915 1813
= 2909 1
* 1 275
* 109 275
+ 873 2919
+ 2918 2920
+ 61 2921
* 1841 110
* 2899 1670
= 1 2924
= 2924 1
+ 5 275
* 2927 459
+ 17 392
* 2929 2841
= 2930 1
+ 61 873
+ 2918 2919
+ 2932 2933
+ 1021 2894
* 124 392
+ 1016 2936
+ 2935 2937
= 2938 1
+ 873 2933
+ 61 2940
+ 2894 2937
+ 1021 2942
+ 1021 1
= 2943 2944
+ 1016 1
+ 2894 2946
+ 2894 1
+ 1016 2948
= 2947 2949
+ 2919 8
+ 2919 1
+ 5 2952
= 2951 2953
all 2954
spec 34 873 371
spec 2955 2918 2956
spec 2950 2919 2957
refl 2941
law 2959
subst 2945 2940 2921 2958 2960
+ 2935 1
+ 1021 2948
= 2962 2963
+ 1023 5
+ 2965 1
+ 1023 8
= 2966 2967
all 2968
spec 23 61 371
spec 2969 873 2970
spec 2964 2933 2971
subst 2939 2941 2922 2961 2972
* 5 459
* 275 459
+ 2974 2975
* 17 2841
* 392 2841
+ 2977 2978
= 2979 1
+ 2932 2975
+ 2935 2978
= 2982 2962
= 2978 1
+ 278 2878
+ 393 2884
= 2986 1
+ 2918 2878
+ 1016 2884
= 2989 2946
= 395 886
spec 63 275 371
spec 2991 109 2992
refl 2988
law 2994
subst 2990 2878 2919 2993 2995
+ 1 2884
= 2986 2997
spec 2991 1 2992
refl 2985
law 3000
subst 2998 278 2918 2999 3001
subst 2987 2988 2933 2996 3002
* 392 8
+ 393 395
= 3004 3005
spec 2133 1 2134
spec 3006 109 3007
subst 2984 2985 2933 3003 3008
refl 2981
law 3010
subst 2983 2975 2933 3009 3011
+ 1 2978
= 2979 3013
= 2977 1
+ 56 873
+ 66 2894
+ 1 2894
= 3017 3018
= 67 762
spec 63 5 371
spec 3020 1 3021
refl 3016
law 3023
subst 3019 56 61 3022 3024
* 109 8
+ 132 236
= 3026 3027
all 3028
spec 71 5 371
spec 3029 1 3030
spec 69 109 3031
subst 3015 3016 2932 3025 3032
refl 2976
law 3034
subst 3014 2974 2932 3033 3035
subst 2980 2981 2934 3012 3036
* 2929 1
+ 67 395
= 3038 3039
* 143 1
+ 236 56
= 3041 3042
all 3043
spec 77 5 371
spec 3044 275 3045
spec 3040 459 3046
subst 2931 2976 2934 3037 3047
subst 2931 2934 2922 2973 3048
* 2927 110
* 2929 1670
= 3051 3038
refl 3050
law 3053
subst 3052 110 459 2345 3054
* 1 1670
= 2924 3056
spec 1390 5 1391
refl 2923
law 3059
subst 3057 1841 2927 3058 3060
subst 2926 3050 2928 3055 3061
subst 2926 2928 2922 3049 3062
subst 2925 2923 2922 3063 3060
+ 2918 873
+ 61 3065
+ 2919 3066
+ 1016 2894
+ 1021 3068
+ 2936 3069
= 3070 1
+ 2919 3065
+ 61 3072
+ 2936 3068
+ 1021 3074
= 3075 2944
= 3074 1
+ 2919 873
+ 2918 3078
+ 2936 2894
+ 1016 3080
= 3081 2946
+ 2936 1
+ 1 2936
= 3083 3084
spec 15 2919 371
spec 3085 873 3086
refl 3079
law 3088
subst 3082 3078 2920 3087 3089
+ 2936 2946
+ 1016 3083
= 3091 3092
* 275 673
+ 3094 8
+ 3094 1
+ 5 3096
= 3095 3097
all 3098
spec 34 2919 371
spec 3099 2918 3100
spec 3093 873 3101
subst 3077 3079 2921 3090 3102
refl 3073
law 3104
subst 3076 3072 2921 3103 3105
+ 2936 2944
+ 1021 3083
= 3107 3108
spec 3099 61 3100
spec 3109 3065 3110
subst 3071 3073 2922 3106 3111
* 1841 1
+ 873 3113
+ 2919 3114
+ 2936 2908
= 3116 3083
= 2908 1
+ 61 2918
+ 873 3119
+ 1021 1016
+ 2894 3121
= 3122 1
+ 873 2918
+ 61 3124
+ 2894 1016
+ 1021 3126
= 3127 2944
= 2948 3018
spec 15 873 371
spec 3129 2918 3130
refl 3125
law 3132
subst 3128 3124 3065 3131 3133
+ 2894 2944
= 3135 2963
spec 2955 61 2956
spec 3136 2918 3137
subst 3123 3125 3066 3134 3138
= 2908 2948
= 2907 1
* 2927 1
* 2929 5
= 3143 1
+ 56 278
+ 66 393
= 3146 1
+ 61 278
+ 1021 393
= 3149 2944
refl 3148
law 3151
subst 3150 278 2918 2999 3152
= 3146 2102
refl 3145
law 3155
subst 3154 56 61 3022 3156
subst 3147 3148 3119 3153 3157
spec 3040 1 3046
subst 3144 3145 3119 3158 3159
= 2907 61
refl 3113
law 3162
subst 3161 1841 2927 3058 3163
subst 3141 3142 3119 3160 3164
refl 3114
law 3166
subst 3140 3113 3119 3165 3167
subst 3118 3120 3066 3139 3168
refl 3115
law 3170
subst 3117 3114 3066 3169 3171
+ 1 2908
= 2909 3173
+ 2878 3114
refl 3175
law 3176
subst 3174 2878 2919 2993 3177
subst 2917 3115 3067 3172 3178
subst 2917 3067 2922 3112 3179
subst 2917 2922 2923 3064 3180
subst 2911 110 17 2916 3181
subst 2897 1841 124 2906 3182
mp 2892 2893 3183
intro 3184
mp 2889 371 3185
intro 3186
gen 3187
mp 113 371 3188
intro 3189
dne 3190
mp 2883 371 3191
intro 3192
gen 3193
mp 128 371 3194
intro 3195
dne 3196
intro 3197
intro 3198
gen 3199
gen 3200
gen 3201
gen 3202
mp 142 2877 3203
intro 3204
= 125 17
imp 3206 86
all 3207
imp 3208 86
= 1006 109
imp 3210 86
all 3211
imp 3212 86
+ 124 8
= 3214 17
spec 3211 8 371
+ 275 18
= 3217 1
= 3217 13
= 1 124
= 1 2799
refl 1670
law 3222
subst 3221 1670 109 371 3223
refl 109
law 3225
subst 3220 109 1670 3224 3226
+ 1 2841
+ 2799 5
= 1 3229
= 3229 1
+ 17 275
+ 3232 5
= 3233 1
+ 5 866
spec 32 124 2817
+ 17 1841
= 3237 25
spec 1008 1 1009
refl 2851
law 3240
subst 3238 125 866 3239 3241
+ 3232 1
+ 17 1006
= 3243 3244
spec 2828 124 2829
spec 3245 1 3246
subst 3234 2851 3235 3242 3247
subst 3234 3235 3228 3236 3248
= 3229 13
spec 1008 5 1009
refl 1830
law 3252
subst 3250 1670 2841 3251 3253
subst 3231 2850 3228 3249 3254
subst 3230 1830 3228 3255 3253
+ 124 13
+ 275 1750
= 3258 1
+ 1 1670
+ 5 2799
= 3261 8
refl 3260
law 3263
subst 3262 1670 2841 3251 3264
spec 1279 1 1280
spec 2354 5 3266
subst 3259 3260 3228 3265 3267
= 3217 1006
refl 3214
law 3270
subst 3269 8 13 1786 3271
subst 3218 3257 3228 3268 3272
subst 3218 3228 1830 3256 3273
subst 3219 1670 109 3227 3274
subst 3218 110 17 2916 3275
mp 3215 3216 3276
intro 3277
mp 3213 371 3278
intro 3279
gen 3280
mp 113 371 3281
intro 3282
dne 3283
mp 3209 371 3284
intro 3285
gen 3286
mp 113 371 3287
intro 3288
dne 3289
intro 3290
intro 3291
gen 3292
gen 3293
gen 3294
mp 123 3205 3295
intro 3296
spec 103 0 371
= 2449 1
subst 3299 5 1 371 441
mp 2237 3298 3300
intro 3301
intro 3302
gen 3303
gen 3304
mp 108 3297 3305
intro 3306
spec 97 1 371
spec 3 1 371
mp 3 3308 3309
intro 3310
gen 3311
mp 100 3307 3312
intro 3313
= 2228 1
spec 92 0 371
mp 3315 3316 2242
intro 3317
gen 3318
mp 95 3314 3319
intro 3320
* 1 0
= 3322 0
spec 87 0 371
mul0 1
law 3325
mp 3323 3324 3326
intro 3327
gen 3328
mp 90 3321 3329
intro 3330
* 66 170
* 5 170
* 17 3333
= 3332 3334
imp 81 3335
all 3336
* 56 0
* 5 3322
= 3338 3339
ind 81
* 66 0
= 3342 1
= 0 1
* 5 0
= 429 67
= 1 3345
refl 3322
law 3348
subst 3347 3322 0 3326 3349
refl 3345
law 3351
subst 3346 0 3322 3350 3352
= 1 429
mul0 5
law 3355
subst 3354 3345 0 3356 3352
subst 3344 3345 3339 3353 3357
mul0 56
law 3359
subst 3343 0 3339 3358 3360
mp 3340 3341 3361
* 828 6
= 3363 1
+ 79 66
* 828 5
+ 3366 828
= 3367 1
+ 80 66
* 109 66
+ 3370 828
= 3371 1
+ 56 5
* 17 3373
+ 66 17
* 109 3375
= 3376 236
* 17 6
= 1 3378
mulS 5 1
law 3380
refl 3333
law 3382
subst 3379 3333 3373 3381 3383
refl 3374
law 3385
subst 3377 3373 3333 3384 3386
= 1 3376
+ 66 1
* 109 3389
+ 3370 236
= 3390 3391
* 124 8
+ 309 311
= 3393 3394
all 3395
spec 71 17 371
spec 3396 56 3397
spec 3392 5 3398
subst 3388 3374 3369 3399 3386
subst 3372 3374 3334 3387 3400
+ 1 828
= 3367 3402
refl 3365
law 3404
subst 3403 79 80 371 3405
subst 3368 3369 3334 3401 3406
mulS 66 1
law 3408
subst 3364 3365 3334 3407 3409
intro 3410
gen 3411
mp 3337 3362 3412
gen 3413
gen 3414
mp 84 3331 3415
intro 3416
* 1796 5
= 3418 1
* 1 18
* 5 1796
= 3421 1
+ 762 61
+ 873 1021
= 3424 1
+ 67 61
+ 132 1021
+ 132 1
= 3427 3428
spec 63 1 371
spec 62 5 3430
refl 3426
law 3432
subst 3429 61 56 3431 3433
+ 1 1021
= 3424 3435
spec 62 17 3430
refl 3423
law 3438
subst 3436 762 67 3437 3439
subst 3425 3426 74 3434 3440
* 5 110
+ 873 56
= 3442 3443
spec 71 1 371
spec 70 17 3445
spec 3444 5 3446
subst 3422 3423 74 3441 3447
* 1796 1
* 1 1796
= 3449 3450
spec 63 18 371
spec 3451 1 3452
subst 3419 3420 74 3448 3453
gen 3454
gen 3455
gen 3456
mp 78 3417 3457
intro 3458
* 17 2592
* 17 170
+ 66 3461
= 3460 3462
imp 69 3463
all 3464
* 5 2228
+ 56 3345
= 3466 3467
ind 69
* 17 439
= 3470 1
= 66 1
+ 56 0
+ 66 0
= 3474 3389
refl 3473
law 3476
subst 3475 0 3345 3357 3477
= 1 3474
add0 56
law 3480
subst 3479 3473 56 3481 3477
subst 3472 3473 3467 3478 3482
= 3470 67
refl 3466
law 3485
subst 3484 2228 1 2242 3486
subst 3471 56 3467 3483 3487
mp 3468 3469 3488
* 109 2606
= 3490 1
* 17 9
s 18
* 109 3493
= 3494 1
+ 65 17
* 109 18
+ 3497 109
= 3498 1
+ 68 17
+ 828 132
+ 3501 109
= 3502 1
+ 67 17
+ 66 3504
+ 132 109
+ 828 3506
+ 828 1
= 3507 3508
* 109 6
= 1 3510
mulS 17 1
law 3512
refl 3461
law 3514
subst 3511 3461 3504 3513 3515
refl 3505
law 3517
subst 3509 3504 3461 3516 3518
+ 3501 1
+ 828 3428
= 3520 3521
* 124 109
+ 3523 5
+ 3524 1
+ 3523 8
= 3525 3526
all 3527
spec 23 66 371
spec 3528 67 3529
spec 3522 17 3530
subst 3503 3505 3462 3519 3531
= 3498 459
refl 3496
law 3534
subst 3533 65 68 371 3535
subst 3499 3500 3462 3532 3536
mulS 17 8
law 3538
subst 3495 3496 3462 3537 3539
= 3490 236
addS 5 1
law 3542
refl 3460
law 3544
subst 3541 2592 9 3543 3545
subst 3491 3492 3462 3540 3546
intro 3547
gen 3548
mp 3465 3489 3549
gen 3550
gen 3551
mp 72 3459 3552
intro 3553
* 170 5
= 3333 3555
imp 62 3556
all 3557
= 3322 48
ind 62
= 3345 1
* 0 5
= 1 3562
spec 49 1 371
refl 48
law 3565
subst 3563 48 0 3564 3566
subst 3561 0 48 3567 3326
mp 3559 3560 3568
= 3378 1
= 3375 1
+ 61 5
* 6 17
= 1 3573
spec 59 1 371
spec 58 5 3575
refl 3555
law 3577
subst 3574 3555 3572 3576 3578
= 3375 42
refl 3373
law 3581
subst 3580 56 61 371 3582
subst 3571 3572 3555 3579 3583
subst 3570 3373 3555 3584 3381
intro 3585
gen 3586
mp 3558 3569 3587
gen 3588
mp 64 3554 3589
intro 3590
* 6 170
+ 3333 170
= 3592 3593
imp 58 3594
all 3595
* 170 0
+ 3322 0
= 3597 3598
ind 58
* 6 0
= 3601 1
+ 3345 0
= 1 3603
add0 3322
law 3605
refl 3598
law 3607
subst 3604 3598 3322 3606 3608
subst 3344 3322 3598 3609 3350
mul0 170
law 3611
subst 3602 0 3598 3610 3612
mp 3599 3600 3613
* 153 6
= 3615 1
+ 55 6
* 153 5
+ 3618 153
= 3619 1
+ 57 6
+ 66 5
+ 3622 153
= 3623 1
+ 57 5
s 3625
+ 3622 17
s 3627
= 3628 1
+ 3373 1
s 3630
+ 3375 5
s 3632
= 3633 1
+ 3373 170
+ 3375 6
= 3636 2594
refl 3635
law 3638
subst 3637 3373 3333 3384 3639
= 1 3636
addS 3373 1
law 3642
subst 3641 3635 3631 3643 3639
subst 3634 3635 3593 3640 3644
= 3628 170
+ 3622 1
+ 3389 5
= 3647 3648
+ 828 5
+ 3650 1
+ 3508 5
= 3651 3652
all 3653
spec 29 56 371
spec 3654 1 3655
spec 3649 5 3656
refl 3626
law 3658
subst 3646 3625 3630 3657 3659
subst 3629 3631 3593 3645 3660
addS 57 5
law 3662
subst 3624 3626 3593 3661 3663
= 3619 2598
refl 3617
law 3666
subst 3665 55 57 371 3667
subst 3620 3621 3593 3664 3668
mulS 6 1
law 3670
subst 3616 3617 3593 3669 3671
intro 3672
gen 3673
mp 3596 3614 3674
gen 3675
mp 60 3591 3676
intro 3677
* 5 51
= 3679 1
+ 3322 1
+ 3345 5
= 3682 1
= 3682 13
refl 3681
law 3685
subst 3684 3322 0 3326 3686
subst 3683 2 1 3309 3687
mulS 1 0
law 3689
subst 3680 3681 1 3688 3690
gen 3691
mp 54 3678 3692
intro 3693
* 0 170
= 3695 0
imp 49 3696
all 3697
* 0 0
= 3699 0
ind 49
mul0 0
law 3702
mp 3700 3701 3703
* 0 6
= 3705 1
+ 48 0
+ 3562 0
= 3708 1
add0 48
law 3710
subst 3709 48 0 371 3711
mulS 0 1
law 3713
subst 3706 3707 0 3712 3714
intro 3715
gen 3716
mp 3698 3704 3717
mp 50 3694 3718
intro 3719
= 110 25
= 109 17
imp 3721 3722
= 125 8
= 124 5
imp 3724 3725
all 3726
spec 40 17 371
spec 3727 5 3728
spec 3723 1 3729
= 1287 1
spec 14 5 2363
subst 3731 13 8 3732 371
subst 434 42 8 3733 462
mp 36 3730 3734
intro 3735
gen 3736
gen 3737
gen 3738
mp 47 3720 3739
intro 3740
+ 17 170
= 3742 2592
imp 3743 37
imp 38 3744
all 3745
= 439 2228
imp 3747 101
ind 38
subst 3299 2228 1 2242 371
subst 760 439 1 3750 2613
intro 3751
mp 3748 3749 3752
= 2697 9
inj 25 8
law 3755
+ 109 6
= 3757 1
subst 3758 2592 9 3543 371
= 1 3757
addS 17 1
law 3761
refl 3742
law 3763
subst 3760 3742 2697 3762 3764
subst 2700 3742 9 3759 3765
mp 3754 3756 3766
mp 36 371 3767
intro 3768
intro 3769
gen 3770
mp 3746 3753 3771
gen 3772
gen 3773
mp 41 3741 3774
intro 3775
+ 109 18
= 3777 1
+ 1796 5
= 3779 1
+ 1750 1
+ 1896 1
+ 17 110
= 3782 3783
spec 2828 17 2829
spec 3784 1 3785
= 3779 13
spec 460 5 461
refl 19
law 3789
subst 3787 18 1750 3788 3790
subst 3780 3781 31 3786 3791
= 1 3779
+ 1796 1
+ 109 25
= 3794 3795
= 1830 3214
all 3797
spec 23 17 371
spec 3798 5 3799
spec 3796 1 3800
subst 3793 19 20 3801 3790
subst 3778 19 31 3792 3802
gen 3803
gen 3804
gen 3805
mp 35 3776 3806
intro 3807
+ 17 13
+ 143 17
= 1 3810
spec 3798 1 3799
spec 2827 5 3812
refl 26
law 3814
subst 3811 26 3809 3813 3815
= 3777 110
refl 20
law 3818
subst 3817 8 13 1786 3819
subst 3778 3809 26 3816 3820
subst 3780 20 26 3821 3801
gen 3822
gen 3823
gen 3824
mp 30 3808 3825
intro 3826
+ 18 170
+ 17 2592
= 3828 3829
imp 21 3830
all 3831
+ 8 0
+ 5 2228
= 3833 3834
ind 21
+ 18 0
= 3837 1
= 18 25
= 1 439
refl 2228
law 3841
subst 3840 2228 1 2242 3842
refl 8
law 3844
subst 3839 1 2228 3843 3845
add0 8
law 3847
subst 3838 8 3834 3846 3848
mp 3835 3836 3849
+ 1796 6
= 3851 1
s 19
s 3779
= 3854 1
s 20
s 3777
= 3857 1
+ 17 9
+ 109 3493
= 3860 110
= 1 2606
subst 3862 2592 9 3543 2669
refl 3859
law 3864
subst 3861 9 2592 3863 3865
= 1 3860
addS 17 8
law 3868
subst 3867 3859 3856 3869 3865
subst 3858 3859 3829 3866 3870
= 3854 170
refl 3853
law 3873
subst 3872 19 20 371 3874
subst 3855 3856 3829 3871 3875
addS 18 1
law 3877
subst 3852 3853 3829 3876 3878
intro 3879
gen 3880
mp 3832 3850 3881
gen 3882
gen 3883
mp 24 3827 3884
intro 3885
+ 170 5
= 2592 3887
imp 14 3888
all 3889
= 2228 2
ind 14
= 1 1831
refl 2
law 3894
subst 3893 2 1 3309 3895
subst 2237 1 2 3896 2242
mp 3891 3892 3897
= 3493 1
s 13
+ 6 17
= 1 3901
spec 11 1 371
spec 10 5 3903
refl 3887
law 3905
subst 3902 3887 3900 3904 3906
= 3493 170
refl 9
law 3909
subst 3908 8 13 371 3910
subst 3899 3900 3887 3907 3911
subst 2607 9 3887 3912 3543
intro 3913
gen 3914
mp 3890 3898 3915
gen 3916
mp 16 3886 3917
intro 3918
+ 6 170
s 2592
= 3920 3921
imp 10 3922
all 3923
+ 170 0
= 3925 2368
ind 10
+ 6 0
= 3928 1
subst 2559 1 2228 3843 2581
add0 170
law 3931
subst 3929 170 2368 3930 3932
mp 3926 3927 3933
+ 153 6
= 3935 1
s 7
s 2608
= 3938 1
s 9
s 3493
= 3941 170
refl 3940
law 3943
subst 3942 9 2592 3863 3944
= 3938 170
refl 3937
law 3947
subst 3946 7 9 371 3948
subst 3939 3940 3921 3945 3949
addS 6 1
law 3951
subst 3936 3937 3921 3950 3952
intro 3953
gen 3954
mp 3924 3934 3955
gen 3956
mp 12 3919 3957
intro 3958
+ 0 170
= 3960 170
imp 3 3961
all 3962
+ 0 0
= 3964 0
ind 3
add0 0
law 3967
mp 3965 3966 3968
+ 0 6
= 3970 1
s 2
s 1831
= 3973 170
refl 3972
law 3975
subst 3974 2 1 371 3976
addS 0 1
law 3978
subst 3971 3972 170 3977 3979
intro 3980
gen 3981
mp 3963 3969 3982
mp 4 3959 3983"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))))) :=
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
