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
s 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
v n2
= 2 11
imp 12 7
all 13
imp 14 7
= 1 4
imp 15 16
imp 10 17
all 18
* 5 1
+ 20 4
= 0 21
imp 22 7
all 23
imp 24 7
imp 19 25
imp 25 19
imp 27 7
imp 26 28
imp 29 7
all 30"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 212
all 236
= 231 6
imp 238 89
all 239
imp 240 89
all 241
s 127
= 7 243
imp 244 89
all 245
imp 246 89
* 243 1
+ 248 5
= 249 17
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
imp 256 89
all 257
imp 258 89
all 259
all 260
= 7 127
imp 262 89
all 263
imp 264 89
+ 69 1
= 266 127
imp 267 89
imp 265 268
imp 269 89
imp 270 89
all 271
imp 272 89
imp 273 89
all 274
imp 275 89
imp 235 276
all 277
all 278
= 17 0
= 5 0
imp 280 281
= 231 127
imp 283 89
all 284
imp 285 89
= 7 142
imp 287 89
all 288
imp 289 89
* 127 17
+ 291 1
= 292 142
imp 293 89
imp 290 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 286 299
imp 300 89
imp 282 301
imp 302 89
imp 270 303
all 304
all 305
all 306
all 307
imp 281 206
= 231 17
imp 310 89
all 311
imp 312 89
imp 313 273
imp 314 89
imp 309 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
all 321
= 1 127
imp 280 323
* 127 1
+ 325 5
= 326 142
imp 327 89
all 328
imp 329 89
imp 330 89
imp 265 331
imp 332 89
imp 286 333
imp 334 89
imp 324 335
imp 336 89
imp 270 337
all 338
all 339
all 340
all 341
= 1 17
imp 281 343
= 7 17
imp 345 89
all 346
imp 347 89
+ 70 5
= 349 127
imp 350 89
all 351
imp 352 89
imp 353 89
imp 348 354
imp 355 89
imp 313 356
imp 357 89
imp 344 358
imp 359 89
imp 360 89
all 361
imp 362 89
all 363
all 364
imp 188 123
all 366
all 367
s 51
= 369 0
= 1 5
imp 370 371
= 231 369
imp 373 89
all 374
imp 375 89
= 7 369
imp 377 89
all 378
imp 379 89
* 369 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 376 389
imp 390 89
imp 372 391
imp 392 89
= 1 51
imp 207 394
imp 393 395
all 396
all 397
+ 1 1
= 5 399
imp 400 89
all 401
imp 402 89
= 381 5
imp 404 89
all 405
imp 406 89
imp 403 407
imp 407 403
imp 409 89
imp 408 410
imp 411 89
all 412
= 8 0
imp 414 89
all 415
imp 416 89
imp 417 206
all 418
= 325 17
imp 420 89
all 421
imp 422 89
= 325 18
imp 424 89
all 425
imp 426 89
= 325 5
imp 428 89
all 429
imp 430 89
imp 427 431
imp 423 432
all 433
all 434
all 435
imp 427 423
imp 431 437
all 438
all 439
all 440
+ 17 163
+ 0 325
= 442 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
= 70 5
imp 451 89
all 452
imp 453 89
imp 450 454
all 455
all 456
* 142 5
+ 127 458
* 142 1
+ 17 460
= 459 461
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
+ 17 458
+ 127 460
= 469 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 468 477
all 478
all 479
all 480
imp 215 348
all 482
all 483
s 142
+ 485 1
v n5
s 487
= 486 488
imp 489 89
all 490
imp 491 89
* 485 5
+ 493 127
= 494 487
* 485 1
+ 496 17
= 497 487
imp 498 219
imp 495 499
imp 492 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 243 1
= 508 487
imp 509 89
all 510
imp 511 89
* 142 127
+ 513 17
= 514 487
imp 515 89
imp 512 516
imp 517 89
= 7 487
imp 519 89
all 520
imp 521 89
+ 458 1
= 523 487
imp 524 89
imp 522 525
imp 526 89
= 127 5
= 17 1
imp 529 89
imp 528 530
imp 531 89
imp 527 532
imp 518 533
all 534
all 535
all 536
all 537
all 538
all 539
imp 337 270
imp 303 541
imp 286 542
all 543
all 544
all 545
all 546
imp 337 267
imp 303 548
all 549
all 550
all 551
all 552
+ 142 325
= 442 554
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 360 561
all 562
all 563
all 564
= 25 69
imp 566 89
all 567
imp 568 89
imp 235 569
all 570
all 571
imp 207 123
imp 454 573
all 574
all 575
+ 17 142
* 487 5
+ 577 578
+ 17 127
* 487 1
+ 580 581
= 579 582
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
+ 142 578
+ 127 581
= 590 591
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 589 598
all 599
all 600
all 601
all 602
imp 598 589
all 604
all 605
all 606
all 607
imp 454 450
all 609
all 610
+ 127 17
+ 612 460
= 459 613
imp 614 89
all 615
imp 616 89
imp 617 89
all 618
imp 619 89
imp 620 431
imp 431 620
imp 622 89
imp 621 623
imp 624 89
all 625
all 626
all 627
+ 580 1
= 629 5
imp 630 89
all 631
imp 632 89
imp 201 633
imp 468 634
all 635
all 636
all 637
+ 5 127
= 184 639
imp 640 89
all 641
imp 642 89
imp 643 123
imp 468 644
all 645
all 646
all 647
= 184 127
imp 649 89
all 650
imp 651 89
imp 265 119
imp 652 653
imp 468 654
all 655
all 656
all 657
+ 127 578
+ 17 581
= 659 660
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
= 590 660
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
imp 667 674
imp 598 675
all 676
all 677
all 678
all 679
+ 17 325
= 442 681
imp 682 89
all 683
imp 684 89
imp 685 89
all 686
imp 687 89
all 688
all 689
* 0 5
+ 127 691
+ 17 48
= 692 693
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 119
imp 119 700
imp 702 89
imp 701 703
imp 704 89
all 705
all 706
= 142 0
= 5 127
imp 708 709
= 231 487
imp 711 89
all 712
imp 713 89
= 184 487
imp 715 89
all 716
imp 717 89
+ 581 17
= 719 142
imp 720 89
all 721
imp 722 89
imp 723 89
imp 718 724
imp 725 89
imp 714 726
imp 727 89
imp 710 728
imp 729 89
imp 708 343
+ 581 5
= 732 127
imp 733 89
all 734
imp 735 89
imp 736 89
imp 522 737
imp 738 89
imp 714 739
imp 740 89
imp 731 741
imp 742 89
v n6
* 744 5
+ 487 745
* 744 1
+ 142 747
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
imp 755 119
imp 119 755
imp 757 89
imp 756 758
imp 759 89
imp 743 760
imp 730 761
all 762
all 763
all 764
all 765
all 766
imp 280 709
+ 325 17
= 769 142
imp 770 89
all 771
imp 772 89
imp 773 89
imp 652 774
imp 775 89
imp 286 776
imp 777 89
imp 768 778
imp 779 89
imp 337 119
imp 780 781
all 782
all 783
all 784
all 785
= 349 0
imp 787 89
all 788
imp 789 89
imp 790 89
imp 348 791
imp 792 89
imp 313 793
imp 794 89
imp 309 795
imp 796 89
imp 797 206
all 798
all 799
= 70 127
imp 801 89
all 802
imp 803 89
imp 206 804
imp 804 206
imp 806 89
imp 805 807
imp 808 89
imp 360 809
all 810
all 811
all 812
+ 142 69
+ 127 70
= 814 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
imp 281 323
= 349 142
imp 824 89
all 825
imp 826 89
imp 827 89
imp 348 828
imp 829 89
imp 313 830
imp 831 89
imp 823 832
imp 833 89
imp 834 343
all 835
imp 201 836
imp 822 837
all 838
all 839
all 840
imp 393 206
all 842
imp 403 843
imp 843 403
imp 845 89
imp 844 846
imp 847 89
all 848
imp 403 89
imp 393 394
all 851
imp 850 852
imp 852 850
imp 854 89
imp 853 855
imp 856 89
all 857
* 369 5
+ 859 51
= 381 860
imp 861 89
all 862
all 863
imp 863 89
imp 865 89
all 866
= 860 399
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
+ 381 51
= 5 874
imp 875 89
all 876
imp 877 89
imp 850 878
imp 878 850
imp 880 89
imp 879 881
imp 882 89
all 883
= 59 127
imp 885 89
all 886
imp 887 89
= 59 17
imp 889 89
all 890
imp 891 89
imp 892 394
imp 888 893
all 894
imp 888 394
imp 892 896
all 897
imp 895 898
all 899
all 900
= 48 5
imp 902 89
all 903
imp 904 89
imp 905 206
all 906
imp 892 119
imp 454 908
all 909
all 910
= 59 51
imp 912 89
all 913
imp 914 89
imp 915 394
all 916
= 325 69
imp 918 89
all 919
imp 920 89
imp 423 921
all 922
all 923
all 924
+ 291 51
= 59 926
imp 927 89
all 928
imp 929 89
imp 930 893
all 931
all 932
all 933
= 59 369
imp 935 89
all 936
imp 937 89
imp 938 893
all 939
imp 878 940
imp 940 878
hyp
spec 883 1 943
mp 879 943 943
intro 945
intro 946
mp 882 944 947
intro 948
dne 949
= 51 369
+ 369 1
= 952 369
imp 953 89
all 954
imp 955 89
= 952 5
imp 957 89
all 958
imp 959 89
= 51 1
imp 961 89
imp 960 962
spec 204 51 943
spec 963 369 964
+ 369 0
= 966 369
spec 954 0 943
= 966 1
+ 51 51
= 1 369
= 1 970
= 970 1
+ 51 0
s 974
= 975 208
add0 51
law 977
refl 975
law 979
subst 976 974 51 978 980
addS 51 0
law 982
subst 973 975 369 981 983
refl 970
law 985
subst 972 970 369 984 986
refl 369
law 988
subst 971 369 970 987 989
+ 970 0
add0 970
law 992
+ 1 0
= 966 994
refl 966
law 996
subst 995 369 970 987 997
subst 969 991 970 993 998
subst 969 970 369 990 999
mp 967 968 1000
intro 1001
mp 956 965 1002
= 381 369
imp 1004 89
all 1005
imp 1006 89
spec 939 369 943
spec 92 369 943
mp 1007 1008 1009
spec 412 1 943
mp 408 943 943
intro 1012
intro 1013
mp 411 1011 1014
intro 1015
dne 1016
mp 403 1017 943
mp 407 1010 1018
subst 971 369 51 1019 989
mp 951 1003 1020
intro 1021
mp 850 950 1022
intro 1023
mp 942 943 1024
imp 938 896
all 1026
* 1 369
+ 1028 51
* 5 369
+ 1030 51
= 1031 1
refl 5
law 1033
subst 343 5 874 943 1034
+ 51 399
= 1 860
= 860 1
+ 399 51
+ 5 5
+ 1040 51
= 1041 1
+ 1 231
+ 5 231
+ 51 8
= 1044 1045
spec 34 1 943
spec 33 51 1047
spec 1046 1 1048
+ 1 51
+ 1 1050
+ 5 51
+ 5 1052
= 1053 8
spec 15 1 943
spec 14 51 1055
refl 1051
law 1057
subst 1054 1050 231 1056 1058
+ 1040 1
+ 5 8
= 1060 1061
spec 23 1 943
spec 22 1 1063
spec 1062 51 1064
subst 1042 1051 1043 1059 1065
subst 1042 1043 1036 1049 1066
= 860 1050
= 859 1
* 970 1
* 970 5
= 1071 1
+ 55 55
* 51 5
+ 1074 1074
= 1075 1
+ 1 55
+ 5 1074
= 1078 8
spec 56 1 943
refl 1077
law 1081
subst 1079 55 1 1080 1082
+ 1 1074
= 1075 1084
refl 1073
law 1086
subst 1085 55 1 1080 1087
subst 1076 1077 399 1083 1088
= 1070 1073
+ 51 5
* 1091 1
+ 55 59
= 1092 1093
all 1094
spec 80 51 943
spec 1095 51 1096
spec 1090 1 1097
subst 1072 1073 399 1089 1098
= 859 64
refl 381
law 1101
subst 1100 369 970 987 1102
subst 1069 1070 399 1099 1103
refl 874
law 1105
subst 1068 381 399 1104 1106
subst 1038 1039 1036 1067 1107
subst 1037 874 1036 1108 1106
= 1031 1050
= 1030 1
* 1 970
* 5 970
= 1113 1
+ 52 52
* 5 51
+ 1116 1116
= 1117 1
+ 1 52
+ 5 1116
= 1120 8
spec 53 1 943
refl 1119
law 1123
subst 1121 52 1 1122 1124
+ 1 1116
= 1117 1126
refl 1115
law 1128
subst 1127 52 1 1122 1129
subst 1118 1119 399 1125 1130
* 5 231
+ 1116 59
= 1132 1133
spec 74 1 943
spec 73 51 1135
spec 1134 51 1136
subst 1114 1115 399 1131 1137
= 1030 59
refl 1028
law 1140
subst 1139 369 970 987 1141
subst 1111 1112 399 1138 1142
refl 1029
law 1144
subst 1110 1028 399 1143 1145
subst 1032 1039 1036 1067 1146
subst 1032 1036 874 1109 1147
subst 1032 874 5 1035 1148
* 17 369
+ 1150 51
= 59 1151
imp 1152 89
all 1153
imp 1154 89
imp 938 394
imp 1155 1156
all 1157
* 127 369
+ 1159 51
= 59 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 893
all 1165
imp 1164 394
imp 892 1167
all 1168
imp 1166 1169
spec 900 1029 943
spec 1170 369 1171
spec 933 1 943
spec 932 369 1173
mp 1158 1172 1174
subst 940 1029 5 1149 1175
mp 1027 943 1176
intro 1177
gen 1178
mp 877 943 1179
intro 1180
dne 1181
intro 1182
mp 941 1025 1183
intro 1184
gen 1185
intro 1186
spec 916 1 943
= 59 291
imp 1189 89
all 1190
imp 1191 89
= 70 513
imp 1193 89
all 1194
imp 1195 89
+ 513 5
= 70 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 454
imp 1196 1202
spec 435 1 943
spec 434 69 1204
spec 1203 51 1205
* 5 17
= 1 291
* 1 127
= 325 1209
spec 66 17 943
spec 1210 5 1211
refl 69
law 1213
subst 1208 69 1207 1212 1214
= 70 163
imp 1216 89
all 1217
imp 1218 89
imp 804 1219
spec 924 1 943
spec 923 5 1221
spec 1220 17 1222
mp 892 1223 943
subst 454 1207 69 1215 1224
mp 1192 1206 1225
mp 930 1226 943
mp 915 1188 1227
intro 1228
intro 1229
gen 1230
gen 1231
gen 1232
mp 934 1187 1233
intro 1234
= 460 291
imp 1236 89
all 1237
imp 1238 89
* 127 64
= 1240 69
spec 1237 64 943
* 142 1207
= 1243 1
* 325 5
* 458 17
* 1 17
= 1246 1247
refl 1245
law 1249
subst 1248 325 17 943 1250
= 1 1246
* 458 1
* 142 59
= 1253 1254
* 578 1
* 487 59
= 1256 1257
all 1258
spec 86 127 943
spec 1259 1 1260
spec 1255 5 1261
subst 1252 1245 1240 1262 1250
subst 1244 1245 69 1251 1263
mp 1241 1242 1264
intro 1265
mp 1239 943 1266
intro 1267
gen 1268
mp 422 943 1269
intro 1270
dne 1271
intro 1272
gen 1273
gen 1274
gen 1275
mp 925 1235 1276
intro 1277
spec 910 1 943
spec 909 51 1279
mp 915 1280 943
spec 97 1 943
mp 97 1281 1282
intro 1283
gen 1284
mp 917 1278 1285
intro 1286
imp 281 89
= 8 127
imp 1289 89
all 1290
imp 1291 89
imp 1292 529
imp 136 1293
spec 229 5 943
spec 1294 1 1295
imp 207 136
imp 431 1297
spec 575 5 943
spec 1298 1 1299
mp 454 1300 943
mp 207 1301 943
mp 123 1296 1302
spec 575 1 943
spec 574 5 1304
mp 892 1305 943
mp 1288 1306 943
mp 219 1303 1307
mp 119 943 1308
intro 1309
subst 343 5 0 943 1034
subst 119 0 5 1311 943
intro 1312
= 48 17
imp 1314 89
all 1315
imp 1316 89
spec 906 5 943
subst 888 1 0 943 943
mp 1317 1318 1319
mp 281 1313 1320
refl 1
law 1322
subst 371 1 5 1321 1323
mp 119 943 1324
intro 1325
mp 207 1310 1326
intro 1327
dne 1328
mp 119 943 1329
intro 1330
subst 371 1 0 943 1323
subst 529 0 1 1332 943
intro 1333
spec 906 1 943
subst 892 5 0 943 943
mp 905 1335 1336
mp 206 1334 1337
mp 119 943 1338
intro 1339
mp 1288 1331 1340
intro 1341
dne 1342
intro 1343
intro 1344
gen 1345
gen 1346
mp 911 1287 1347
intro 1348
spec 49 1 943
= 1 691
refl 48
law 1352
subst 1351 48 5 943 1353
subst 529 48 0 1350 1354
mp 281 943 1355
intro 1356
gen 1357
mp 904 943 1358
intro 1359
dne 1360
intro 1361
gen 1362
mp 907 1349 1363
intro 1364
= 59 142
imp 1366 89
all 1367
imp 1368 89
imp 1369 896
spec 1370 1 943
mp 888 1371 943
mp 892 1372 943
intro 1373
intro 1374
gen 1375
intro 1376
gen 1377
gen 1378
mp 901 1365 1379
intro 1380
imp 370 206
+ 859 1
= 1383 17
imp 1384 89
imp 380 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 376 1390
imp 1391 89
imp 1382 1392
imp 1393 89
imp 1394 89
all 1395
spec 321 1 943
spec 320 369 1397
= 17 874
imp 1399 89
all 1400
imp 1401 89
imp 370 343
= 382 127
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 380 1408
imp 1409 89
imp 376 1410
imp 1411 89
imp 1403 1412
imp 1413 89
imp 1414 89
all 1415
imp 834 89
all 1417
imp 1418 89
spec 364 5 943
spec 1419 369 1420
= 127 874
imp 1422 89
all 1423
imp 1424 89
= 17 860
spec 1423 5 943
* 369 17
+ 1428 51
= 1 1429
= 1429 1
imp 370 281
+ 1428 1
= 1433 127
imp 1434 89
imp 380 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 376 1440
imp 1441 89
imp 1432 1442
imp 1443 89
imp 370 280
* 369 127
+ 1446 1
= 1447 142
imp 1448 89
imp 380 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 376 1454
imp 1455 89
imp 1445 1456
imp 1457 89
imp 370 323
= 382 142
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 380 1464
imp 1465 89
imp 376 1466
imp 1467 89
imp 1459 1468
imp 1469 89
imp 1470 1434
imp 1458 1471
= 1433 487
imp 1473 89
imp 380 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 376 1479
imp 1480 89
imp 1432 1481
imp 1482 89
= 1 142
imp 370 1484
= 382 487
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 380 1490
imp 1491 89
imp 376 1492
imp 1493 89
imp 1485 1494
imp 1495 89
= 1383 142
imp 1496 1497
imp 1483 1498
all 1499
= 292 744
imp 1501 89
imp 290 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 286 1507
imp 1508 89
imp 282 1509
imp 1510 89
= 1 487
imp 280 1512
= 326 744
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 265 1518
imp 1519 89
imp 286 1520
imp 1521 89
imp 1513 1522
imp 1523 89
= 266 487
imp 1524 1525
imp 1511 1526
all 1527
all 1528
spec 552 17 943
spec 1529 369 1530
spec 1500 5 1531
spec 1472 1 1532
mp 1444 1533 943
mp 1414 1534 943
= 1429 1433
imp 1470 394
= 127 399
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1537
imp 1542 1543
imp 1543 1542
imp 1545 89
imp 1544 1546
spec 857 17 943
mp 1544 943 943
intro 1549
intro 1550
mp 1547 1548 1551
intro 1552
dne 1553
mp 1542 1554 943
spec 1537 1 1555
mp 1414 1556 943
subst 371 1 51 1557 1323
refl 860
law 1559
subst 1536 51 1 1558 1560
subst 1431 1383 17 1535 1561
subst 1430 860 17 1562 1560
mp 1426 1427 1563
intro 1564
mp 1425 943 1565
intro 1566
gen 1567
mp 1416 1421 1568
intro 1569
dne 1570
mp 1402 943 1571
intro 1572
gen 1573
mp 1396 1398 1574
intro 1575
dne 1576
intro 1577
mp 879 943 1578
= 17 399
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
spec 872 1 943
subst 850 874 5 1035 1585
mp 1584 943 1586
intro 1587
gen 1588
mp 877 943 1589
intro 1590
dne 1591
intro 1592
mp 880 1579 1593
intro 1594
gen 1595
mp 884 1381 1596
intro 1597
spec 866 1 943
imp 871 865
imp 865 871
imp 1601 89
imp 1600 1602
spec 412 874 943
mp 1600 943 943
intro 1605
intro 1606
mp 1603 1604 1607
intro 1608
dne 1609
mp 871 1610 943
mp 865 1599 1611
intro 1612
gen 1613
mp 873 1598 1614
intro 1615
= 381 1429
imp 1617 89
spec 863 5 943
spec 1618 1 1619
mp 861 1620 943
mp 89 943 1621
intro 1622
gen 1623
mp 863 943 1624
intro 1625
dne 1626
intro 1627
gen 1628
mp 867 1616 1629
intro 1630
imp 219 89
s 1429
+ 1633 1
= 1634 1429
imp 1635 89
all 1636
imp 1637 89
spec 196 860 943
+ 1429 1
= 1640 1429
imp 1641 89
all 1642
imp 1643 89
+ 1446 51
s 1645
+ 1646 1
= 1647 1645
imp 1648 89
all 1649
imp 1650 89
+ 1645 1
= 1652 5
imp 1653 89
all 1654
imp 1655 89
= 1647 5
imp 1657 89
all 1658
imp 1659 89
imp 1656 1660
imp 1651 1661
* 369 142
+ 1663 51
s 1664
+ 1665 1
= 1666 17
imp 1667 89
all 1668
imp 1669 89
= 1666 5
imp 1671 89
all 1672
imp 1673 89
imp 123 1674
imp 1670 1675
all 1676
s 860
spec 140 1678 943
spec 1677 860 1679
spec 1662 860 1680
* 369 183
+ 1682 1
= 1683 1429
imp 1684 89
all 1685
imp 1686 89
= 1634 1682
imp 1688 89
all 1689
imp 1690 89
* 369 243
= 1647 1692
imp 1693 89
all 1694
imp 1695 89
+ 1692 1
= 1697 5
imp 1698 89
all 1699
imp 1700 89
imp 1701 1660
imp 1696 1702
* 369 6
spec 1677 1704 1679
spec 1703 860 1705
= 1678 1704
= 1633 1
imp 1708 1660
spec 125 1678 943
spec 1709 1704 1710
+ 51 1040
+ 51 1712
= 1 1682
= 1682 1
* 970 1091
+ 51 17
* 970 1717
= 1718 1
+ 1091 1091
+ 1717 1717
= 1721 1
+ 5 1091
+ 51 1723
+ 17 1717
+ 51 1725
= 1726 231
+ 17 231
+ 51 25
= 1728 1729
+ 127 8
+ 5 128
= 1731 1732
all 1733
spec 34 5 943
spec 1734 51 1735
spec 1730 5 1736
refl 1724
law 1738
subst 1727 1723 1712 1737 1739
+ 1717 1
= 1741 1729
+ 1091 1
= 1743 1045
all 1744
spec 23 51 943
spec 1745 5 1746
spec 1742 1091 1747
subst 1722 1724 1713 1740 1748
* 51 1091
+ 1750 1750
* 51 1717
+ 1752 1752
= 1753 1
+ 1091 1750
+ 1717 1752
= 1756 1741
= 1752 1
* 51 51
+ 1759 1074
* 51 17
+ 1759 1761
= 1762 1
+ 51 1074
+ 51 1761
= 1765 231
spec 56 5 943
refl 1764
law 1768
subst 1766 1074 5 1767 1769
+ 1 1761
= 1762 1771
spec 56 51 943
refl 1760
law 1774
subst 1772 1759 51 1773 1775
subst 1763 1764 1091 1770 1776
* 51 231
+ 1759 55
= 1778 1779
* 51 8
+ 1074 55
= 1781 1782
all 1783
spec 74 51 943
spec 1784 51 1785
spec 1780 5 1786
subst 1758 1760 1091 1777 1787
refl 1755
law 1789
subst 1757 1750 1091 1788 1790
+ 1 1752
= 1753 1792
refl 1751
law 1794
subst 1793 1750 1091 1788 1795
subst 1754 1755 1720 1791 1796
spec 1090 1091 1097
subst 1719 1751 1720 1797 1798
subst 1719 1720 1713 1749 1799
* 970 6
* 970 183
= 1802 1070
= 183 1
= 25 42
spec 15 5 943
spec 1805 51 1806
+ 17 51
= 1 1808
= 1808 1
+ 5 0
s 1811
+ 17 0
s 1813
= 1814 208
add0 5
law 1816
refl 1812
law 1818
subst 1815 1811 5 1817 1819
addS 5 0
law 1821
subst 1810 1812 6 1820 1822
refl 1052
law 1824
subst 1809 1052 6 1823 1825
subst 1804 1052 1091 1807 1826
refl 1801
law 1828
subst 1803 6 1091 1827 1829
* 1 183
= 1682 1831
refl 1704
law 1833
subst 1832 369 970 987 1834
subst 1715 1801 1716 1830 1835
subst 1715 1716 1713 1800 1836
subst 1714 1704 1713 1837 1834
+ 1712 51
+ 17 17
+ 51 1840
+ 1841 51
= 1842 1
+ 51 1041
+ 1840 51
+ 51 1845
= 1846 231
= 1845 1
+ 17 1808
= 1849 25
refl 1053
law 1851
subst 1850 1052 1091 1807 1852
+ 1840 1
+ 17 25
= 1854 1855
= 174 1731
all 1857
spec 23 5 943
spec 1858 5 1859
spec 1856 51 1860
subst 1848 1053 1723 1853 1861
subst 1848 1723 1712 1737 1862
refl 1844
law 1864
subst 1847 1041 1712 1863 1865
+ 1841 1
+ 51 1854
= 1867 1868
spec 1745 1040 1746
spec 1869 51 1870
subst 1843 1844 1713 1866 1871
s 1712
= 1 1842
+ 1712 0
s 1875
+ 1841 0
s 1877
= 1878 208
add0 1712
law 1880
refl 1876
law 1882
subst 1879 1875 1712 1881 1883
addS 1712 0
law 1885
subst 1843 1876 1873 1884 1886
refl 1839
law 1888
subst 1874 1839 1873 1887 1889
= 1633 208
= 1429 1050
= 1428 1
* 970 17
= 1894 1
+ 1761 1761
= 1896 1
+ 17 1761
= 1898 25
refl 1078
law 1900
subst 1899 1074 5 1767 1901
= 1896 1771
refl 1075
law 1904
subst 1903 1074 5 1767 1905
subst 1897 1078 1040 1902 1906
spec 1090 5 1097
subst 1895 1075 1040 1907 1908
= 1428 1247
refl 859
law 1911
subst 1910 369 970 987 1912
subst 1893 1071 1040 1909 1913
subst 1892 859 1040 1914 1560
subst 1431 1041 1712 1863 1915
refl 1678
law 1917
subst 1891 860 1712 1916 1918
subst 1708 1873 1839 1890 1919
subst 1708 1839 1713 1872 1920
subst 1708 1713 1704 1838 1921
mp 1707 1711 1922
mp 1691 1706 1923
= 1383 1429
imp 1925 89
all 1926
imp 1927 89
= 1683 859
imp 1929 89
all 1930
imp 1931 89
= 1697 1428
imp 1933 89
all 1934
imp 1935 89
= 1433 5
imp 1937 89
all 1938
imp 1939 89
imp 1940 1701
imp 1936 1941
* 369 485
+ 1943 1
= 1944 17
imp 1945 89
all 1946
imp 1947 89
= 1944 5
imp 1949 89
all 1950
imp 1951 89
imp 123 1952
imp 1948 1953
all 1954
spec 140 1704 943
spec 1955 381 1956
spec 1942 860 1957
= 508 5
imp 1959 89
all 1960
imp 1961 89
= 1697 859
imp 1963 89
all 1964
imp 1965 89
imp 1962 1966
imp 956 1967
= 1433 859
imp 1969 89
all 1970
imp 1971 89
imp 123 1972
imp 956 1973
all 1974
= 952 127
imp 1976 89
all 1977
imp 1978 89
= 1433 163
imp 1980 89
all 1981
imp 1982 89
imp 123 1983
imp 1979 1984
all 1985
all 1986
spec 172 369 943
spec 1987 369 1988
spec 1975 6 1989
spec 1968 1 1990
spec 107 369 943
mp 956 1991 1992
spec 483 1 943
spec 482 5 1994
mp 1632 1995 943
mp 201 1993 1996
mp 1932 1958 1997
imp 1069 1940
spec 125 381 943
spec 1999 860 2000
mp 861 2001 943
mp 1928 1998 2002
mp 1687 1924 2003
mp 1638 1681 2004
spec 107 860 943
mp 1644 2005 2006
mp 1638 1639 2007
mp 89 943 2008
intro 2009
s 1428
+ 2011 1
= 2012 1428
imp 2013 89
all 2014
imp 2015 89
spec 196 859 943
= 1433 1428
imp 2018 89
all 2019
imp 2020 89
s 1446
+ 2022 1
= 2023 1446
imp 2024 89
all 2025
imp 2026 89
= 1447 5
imp 2028 89
all 2029
imp 2030 89
= 2023 5
imp 2032 89
all 2033
imp 2034 89
imp 2031 2035
imp 2027 2036
s 1663
+ 2038 1
= 2039 17
imp 2040 89
all 2041
imp 2042 89
= 2039 5
imp 2044 89
all 2045
imp 2046 89
imp 123 2047
imp 2043 2048
all 2049
s 859
spec 140 2051 943
spec 2050 859 2052
spec 2037 859 2053
= 1383 1428
imp 2055 89
all 2056
imp 2057 89
= 2012 859
imp 2059 89
all 2060
imp 2061 89
= 2023 1428
imp 2063 89
all 2064
imp 2065 89
imp 1940 2035
imp 2066 2067
spec 2050 381 2052
spec 2068 859 2069
= 2051 381
= 2011 1
imp 2072 2035
spec 125 2051 943
spec 2073 381 2074
= 1 859
subst 2076 381 860 943 1102
subst 1430 860 1712 1916 1560
s 1040
= 1 1845
+ 1040 0
s 2081
+ 1840 0
s 2083
= 2084 208
add0 1040
law 2086
refl 2082
law 2088
subst 2085 2081 1040 2087 2089
addS 1040 0
law 2091
subst 1848 2082 2079 2090 2092
refl 1041
law 2094
subst 2080 1041 2079 2093 2095
= 2011 208
refl 2051
law 2098
subst 2097 859 1040 1914 2099
subst 2072 2079 1041 2096 2100
subst 2072 1041 1712 1863 2101
subst 2072 1712 860 2078 2102
subst 2072 860 381 2077 2103
mp 2071 2075 2104
mp 2062 2070 2105
spec 1975 1 1989
spec 1974 5 2107
mp 956 2108 1992
mp 219 2109 943
mp 2058 2106 2110
mp 2016 2054 2111
spec 107 859 943
mp 2021 2112 2113
mp 2016 2017 2114
mp 89 943 2115
intro 2116
mp 1632 2010 2117
intro 2118
dne 2119
intro 2120
gen 2121
gen 2122
mp 864 1631 2123
intro 2124
imp 1414 395
spec 397 5 943
spec 2126 1 2127
mp 393 2128 943
= 381 17
imp 2130 89
all 2131
imp 2132 89
imp 1583 2133
imp 2133 1583
imp 2135 89
imp 2134 2136
spec 412 5 943
mp 2135 943 943
intro 2139
intro 2140
mp 2137 2138 2141
intro 2142
dne 2143
imp 206 2133
imp 2133 206
imp 2146 89
imp 2145 2147
= 381 127
imp 2149 89
all 2150
imp 2151 89
imp 206 2152
imp 2152 206
imp 2154 89
imp 2153 2155
imp 2156 89
imp 1414 2157
= 70 142
imp 2159 89
all 2160
imp 2161 89
imp 206 2162
imp 2162 206
imp 2164 89
imp 2163 2165
imp 2166 89
imp 834 2167
all 2168
spec 812 5 943
spec 2169 369 2170
spec 2158 1 2171
mp 393 2172 943
mp 2145 943 943
intro 2174
intro 2175
mp 2148 2173 2176
intro 2177
dne 2178
mp 206 2179 943
mp 2133 2144 2180
mp 1583 943 2181
intro 2182
mp 207 2129 2183
intro 2184
gen 2185
intro 2186
mp 853 943 2187
imp 393 89
all 2189
spec 364 1 943
spec 363 369 2191
= 0 51
= 231 51
imp 2194 89
all 2195
imp 2196 89
= 0 1
imp 2198 89
imp 235 2199
spec 204 0 943
spec 2200 51 2201
spec 241 0 943
mp 2197 2202 2203
imp 1414 394
spec 2205 1 943
mp 393 2206 943
imp 1414 206
all 2208
imp 1583 2209
imp 2209 1583
imp 2211 89
imp 2210 2212
spec 848 5 943
mp 2210 943 943
intro 2215
intro 2216
mp 2213 2214 2217
intro 2218
dne 2219
mp 1583 2220 943
spec 2208 1 2221
mp 393 2222 943
subst 371 1 0 2223 1323
subst 2198 1 51 2207 2224
mp 2193 2204 2225
mp 89 943 2226
intro 2227
gen 2228
mp 2190 2192 2229
intro 2230
dne 2231
intro 2232
intro 2233
mp 854 2188 2234
intro 2235
gen 2236
mp 858 2125 2237
intro 2238
+ 17 859
+ 0 381
= 2240 2241
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
+ 127 69
+ 0 70
= 2249 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 360 206
all 2258
imp 235 2259
imp 2257 2260
spec 840 1 943
spec 839 0 2262
spec 2261 369 2263
imp 407 2248
spec 610 369 943
spec 2265 1 2266
mp 407 2267 1018
mp 2248 2264 2268
= 970 369
spec 374 51 943
mp 2270 2271 990
intro 2272
mp 376 2269 2273
intro 2274
mp 844 943 2275
mp 409 943 943
intro 2277
intro 2278
mp 411 1011 2279
intro 2280
dne 2281
imp 2248 407
spec 456 369 943
spec 2283 1 2284
+ 127 859
= 2286 2241
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
+ 142 859
+ 17 381
= 2294 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
spec 2208 1 943
mp 393 2303 943
+ 127 381
= 2240 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 2286 2295
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 2312
all 2320
spec 480 369 943
spec 2321 1 2322
spec 2320 5 2323
+ 142 381
= 2240 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 1414 2332
+ 487 325
= 442 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 834 2341
all 2342
spec 564 5 943
spec 2343 369 2344
spec 2333 1 2345
mp 393 2346 943
mp 2312 2324 2347
subst 2302 1 0 2304 2348
mp 2293 943 2349
intro 2350
gen 2351
mp 2190 2192 2352
intro 2353
dne 2354
mp 2248 2285 2355
mp 407 2282 2356
intro 2357
mp 845 2276 2358
intro 2359
gen 2360
mp 849 2239 2361
intro 2362
= 508 17
imp 2364 89
all 2365
imp 2366 89
= 184 142
imp 2368 89
all 2369
imp 2370 89
imp 290 119
imp 2371 2372
imp 667 2373
all 2374
spec 657 5 943
spec 2375 1 2376
spec 655 17 2377
+ 487 163
= 2379 554
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
+ 744 460
= 459 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
+ 744 458
= 2395 461
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 468
imp 2394 2403
+ 142 745
+ 127 747
= 2405 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
+ 127 745
+ 17 747
= 2414 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
= 2405 2415
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2422 2429
imp 2413 2430
all 2431
all 2432
spec 679 5 943
spec 2433 1 2434
spec 677 127 2435
spec 2404 17 2436
imp 280 1484
= 326 487
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 265 2443
imp 2444 89
imp 286 2445
imp 2446 89
imp 2438 2447
imp 2448 89
= 469 2387
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2449 2456
imp 281 1512
= 349 744
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 348 2463
imp 2464 89
imp 313 2465
imp 2466 89
imp 2458 2467
imp 2468 89
v n7
+ 2470 325
= 442 2471
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2469 2478
all 2479
spec 564 127 943
spec 2480 5 2481
spec 2457 1 2482
mp 834 2483 943
mp 2341 2437 2484
mp 2386 2485 943
mp 561 2378 2486
mp 831 943 943
intro 2488
intro 2489
mp 833 943 2490
intro 2491
dne 2492
= 231 243
imp 2494 89
all 2495
imp 2496 89
= 231 485
imp 2498 89
all 2499
imp 2500 89
= 486 5
imp 2502 89
all 2503
imp 2504 89
imp 2505 235
imp 2501 2506
imp 123 235
imp 313 2508
all 2509
spec 140 51 943
spec 2510 183 2511
spec 2507 5 2512
= 2 127
imp 2514 89
all 2515
imp 2516 89
imp 112 241
spec 190 0 943
spec 2518 17 2519
spec 112 17 943
mp 2517 2520 2521
mp 2497 2513 2522
mp 2367 2523 943
mp 313 2493 2524
mp 348 943 943
intro 2526
intro 2527
mp 829 2525 2528
intro 2529
dne 2530
mp 348 2487 2531
mp 2367 2532 943
intro 2533
gen 2534
intro 2535
intro 2536
gen 2537
gen 2538
gen 2539
mp 841 2363 2540
intro 2541
+ 142 163
= 2543 443
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
+ 0 460
= 469 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 431
spec 456 5 943
spec 2559 17 2560
+ 487 458
= 2562 461
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
+ 17 578
= 2570 591
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 667 2577
all 2578
spec 480 5 943
spec 2579 1 2580
spec 478 17 2581
+ 487 460
= 469 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 337 2590
imp 281 1484
= 349 487
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 348 2597
imp 2598 89
imp 313 2599
imp 2600 89
imp 2592 2601
imp 2602 89
+ 744 325
= 442 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2603 2611
all 2612
spec 564 17 943
spec 2613 5 2614
spec 2591 1 2615
mp 360 2616 943
mp 561 2582 2617
subst 2569 1 0 943 2618
mp 2550 2561 2619
intro 2620
mp 805 943 2621
imp 280 206
= 326 0
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 265 2628
imp 2629 89
imp 286 2630
imp 2631 89
imp 2623 2632
imp 2633 89
imp 2634 89
all 2635
imp 797 89
all 2637
imp 2638 89
spec 364 0 943
spec 2639 5 2640
= 127 0
imp 2642 206
= 231 142
imp 2644 89
all 2645
imp 2646 89
+ 460 5
= 2648 0
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 290 2653
imp 2654 89
imp 2647 2655
imp 2656 89
imp 2643 2657
imp 2658 89
imp 2659 206
spec 799 17 943
spec 2660 1 2661
mp 2634 2662 943
= 2562 2551
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 119
imp 119 2670
imp 2672 89
imp 2671 2673
= 17 142
imp 2642 2675
= 508 142
imp 2677 89
all 2678
imp 2679 89
+ 460 127
= 2681 487
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2687 89
imp 2647 2688
imp 2689 89
imp 2676 2690
imp 2691 89
+ 744 578
+ 0 581
= 2693 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 529
imp 529 2701
imp 2703 89
imp 2702 2704
imp 2705 89
imp 2659 2706
imp 2692 2707
= 5 487
imp 708 2709
= 719 744
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 718 2715
imp 2716 89
imp 714 2717
imp 2718 89
imp 2710 2719
imp 2720 89
imp 708 206
= 732 0
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 522 2727
imp 2728 89
imp 714 2729
imp 2730 89
imp 2722 2731
imp 2732 89
+ 2470 745
+ 0 747
= 2734 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 119
imp 119 2742
imp 2744 89
imp 2743 2745
imp 2746 89
imp 2733 2747
imp 2721 2748
all 2749
= 487 0
= 5 744
imp 2751 2752
= 231 744
imp 2754 89
all 2755
imp 2756 89
= 184 744
imp 2758 89
all 2759
imp 2760 89
+ 747 17
= 2762 2470
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2757 2769
imp 2770 89
imp 2753 2771
imp 2772 89
imp 2751 343
= 7 744
imp 2775 89
all 2776
imp 2777 89
+ 747 5
= 2779 127
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2778 2784
imp 2785 89
imp 2757 2786
imp 2787 89
imp 2774 2788
imp 2789 89
v n8
* 2470 5
+ 2791 2792
* 2470 1
+ 142 2794
= 2793 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 119
imp 119 2802
imp 2804 89
imp 2803 2805
imp 2806 89
imp 2790 2807
imp 2773 2808
all 2809
all 2810
= 744 0
imp 2812 709
= 231 2470
imp 2814 89
all 2815
imp 2816 89
= 184 2470
imp 2818 89
all 2819
imp 2820 89
+ 2794 17
= 2822 142
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2817 2829
imp 2830 89
imp 2813 2831
imp 2832 89
imp 2812 343
= 7 2470
imp 2835 89
all 2836
imp 2837 89
+ 2794 5
= 2839 127
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2838 2844
imp 2845 89
imp 2817 2846
imp 2847 89
imp 2834 2848
imp 2849 89
* 2791 5
+ 487 2851
* 2791 1
+ 142 2853
= 2852 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 119
imp 119 2861
imp 2863 89
imp 2862 2864
imp 2865 89
imp 2850 2866
imp 2833 2867
all 2868
all 2869
all 2870
spec 766 17 943
spec 2871 127 2872
spec 2811 0 2873
spec 2750 5 2874
spec 2708 1 2875
mp 780 2876 943
mp 2634 2877 943
mp 2671 943 943
intro 2879
intro 2880
mp 2674 2878 2881
intro 2882
dne 2883
= 325 142
imp 2885 89
all 2886
imp 2887 89
= 460 5
imp 2889 89
all 2890
imp 2891 89
= 2570 2694
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2892 2899
spec 610 17 943
spec 2900 127 2901
mp 2888 2902 943
mp 2670 2884 2903
subst 529 1 0 2663 2904
mp 281 943 2905
intro 2906
gen 2907
mp 2636 2641 2908
intro 2909
dne 2910
intro 2911
mp 806 2622 2912
intro 2913
intro 2914
gen 2915
gen 2916
gen 2917
mp 813 2542 2918
intro 2919
= 0 0
imp 281 2921
+ 70 0
= 2923 0
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 313 2928
imp 2929 89
imp 313 2930
imp 2931 89
imp 2922 2932
imp 2933 89
= 769 0
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 652 2939
imp 2940 89
imp 286 2941
imp 2942 89
imp 282 2943
imp 2944 89
imp 2634 119
imp 2945 2946
imp 2642 281
+ 460 17
= 2949 0
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
imp 2371 2954
imp 2955 89
imp 2647 2956
imp 2957 89
imp 2948 2958
imp 2959 89
imp 2659 119
imp 2960 2961
all 2962
all 2947
all 2964
spec 785 0 943
spec 2965 5 2966
spec 2963 1 2967
spec 2947 0 2968
mp 797 2969 943
refl 0
law 2971
intro 2972
mp 2922 943 2973
mp 313 943 943
* 5 0
+ 2976 0
= 2977 0
spec 2925 0 943
* 17 0
+ 2980 0
= 2981 1
+ 0 0
add0 0
law 2984
= 2981 994
mul0 5
law 2987
refl 2977
law 2989
subst 2986 2976 0 2988 2990
subst 2982 2983 0 2985 2991
mp 2978 2979 2992
intro 2993
mp 2927 2975 2994
intro 2995
intro 2996
mp 2931 2974 2997
intro 2998
mp 2934 2970 2999
intro 3000
gen 3001
gen 3002
mp 800 2920 3003
intro 3004
imp 280 89
imp 2680 771
imp 3007 89
= 2949 487
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 2371 3013
imp 3014 89
= 127 17
imp 512 3010
imp 3017 89
imp 3016 89
imp 119 3019
= 486 487
imp 3021 89
all 3022
imp 3023 89
+ 458 127
= 3025 487
imp 3026 89
imp 3024 3027
imp 3028 89
+ 488 1
= 3030 744
imp 3031 89
all 3032
imp 3033 89
* 487 17
+ 3035 142
= 3036 744
imp 3037 89
imp 3034 3038
imp 3039 89
+ 578 1
= 3041 744
imp 3042 89
imp 2778 3043
imp 3044 89
= 142 1
imp 3046 89
imp 37 3047
imp 3048 89
imp 3045 3049
imp 3040 3050
s 744
+ 3052 1
= 3053 2470
imp 3054 89
all 3055
imp 3056 89
* 744 127
+ 3058 487
= 3059 2470
imp 3060 89
imp 3057 3061
imp 3062 89
+ 745 1
= 3064 2470
imp 3065 89
imp 2838 3066
imp 3067 89
= 487 1
imp 3069 89
imp 528 3070
imp 3071 89
imp 3068 3072
imp 3063 3073
all 3074
= 508 2791
imp 3076 89
all 3077
imp 3078 89
* 2470 142
+ 3080 17
= 3081 2791
imp 3082 89
imp 3079 3083
imp 3084 89
= 7 2791
imp 3086 89
all 3087
imp 3088 89
+ 2792 1
= 3090 2791
imp 3091 89
imp 3089 3092
imp 3093 89
= 142 5
imp 3095 530
imp 3096 89
imp 3094 3097
imp 3085 3098
all 3099
all 3100
v n9
= 508 3102
imp 3103 89
all 3104
imp 3105 89
* 2791 127
+ 3107 17
= 3108 3102
imp 3109 89
imp 3106 3110
imp 3111 89
= 7 3102
imp 3113 89
all 3114
imp 3115 89
+ 2851 1
= 3117 3102
imp 3118 89
imp 3116 3119
imp 3120 89
imp 3121 532
imp 3112 3122
all 3123
all 3124
all 3125
v n10
= 514 3127
imp 3128 89
imp 512 3129
imp 3130 89
= 523 3127
imp 3132 89
imp 522 3133
imp 3134 89
imp 3135 532
imp 3131 3136
all 3137
all 3138
all 3139
all 3140
spec 539 487 943
spec 3141 142 3142
spec 3126 5 3143
spec 3101 127 3144
spec 3075 1 3145
spec 3051 17 3146
mp 3029 3147 943
mp 3018 3148 943
mp 3016 943 943
intro 3150
intro 3151
mp 3020 3149 3152
intro 3153
dne 3154
intro 3155
mp 512 943 943
mp 3009 3157 943
intro 3158
mp 3018 3156 3159
mp 3016 943 3160
intro 3161
gen 3162
mp 3011 943 3163
intro 3164
dne 3165
intro 3166
mp 3012 943 943
intro 3168
intro 3169
mp 3014 943 3170
intro 3171
dne 3172
mp 3012 3167 3173
intro 3174
mp 2371 943 943
intro 3176
intro 3177
mp 3014 943 3178
intro 3179
dne 3180
mp 2371 3175 3181
intro 3182
= 5 142
imp 2642 3184
imp 2647 3015
imp 3186 89
imp 3185 3187
mp 3186 943 943
intro 3189
intro 3190
mp 3188 943 3191
intro 3192
dne 3193
= 0 127
imp 3195 89
= 2 142
imp 3197 89
all 3198
imp 3199 89
imp 2199 235
imp 112 3201
spec 225 0 943
spec 3202 127 3203
spec 112 127 943
mp 3200 3204 3205
subst 206 0 127 943 2972
mp 2642 943 3207
intro 3208
mp 3196 3206 3209
mp 2647 3194 3210
mp 3015 3183 3211
intro 3212
mp 2680 943 943
mp 770 3214 943
intro 3215
mp 3008 3213 3216
mp 37 943 3217
intro 3218
gen 3219
mp 772 943 3220
intro 3221
dne 3222
intro 3223
mp 773 943 943
intro 3225
intro 3226
mp 775 943 3227
intro 3228
dne 3229
mp 773 3224 3230
intro 3231
mp 652 943 943
intro 3233
intro 3234
mp 775 943 3235
intro 3236
dne 3237
mp 652 3232 3238
intro 3239
mp 777 943 943
intro 3241
intro 3242
mp 779 943 3243
intro 3244
dne 3245
= 0 17
imp 3247 89
spec 3202 17 3203
mp 2517 3249 2521
subst 206 0 17 943 2972
mp 280 943 3251
intro 3252
mp 3248 3250 3253
mp 286 3246 3254
mp 776 3240 3255
mp 119 943 3256
intro 3257
mp 324 943 943
intro 3259
intro 3260
mp 336 943 3261
intro 3262
dne 3263
mp 280 3264 943
subst 371 1 127 3265 1323
mp 768 943 943
intro 3267
intro 3268
mp 779 943 3269
intro 3270
dne 3271
mp 280 3272 943
subst 529 127 1 3266 3273
mp 119 943 3274
intro 3275
mp 3006 3258 3276
intro 3277
dne 3278
intro 3279
intro 3280
gen 3281
gen 3282
gen 3283
gen 3284
mp 786 3005 3285
intro 3286
imp 708 89
+ 142 2792
+ 17 2794
= 3289 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
= 508 744
imp 3298 89
all 3299
imp 3300 89
imp 2778 529
imp 3301 3302
imp 3297 3303
+ 127 2851
+ 17 2853
= 3305 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 2838 119
imp 2821 3314
imp 3313 3315
all 3316
spec 657 142 943
spec 3317 5 3318
spec 3304 1 3319
= 746 2415
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
+ 487 747
= 2414 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
+ 744 2794
= 3289 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
+ 744 2792
= 3344 3290
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 3297
imp 3343 3352
+ 127 2853
= 2852 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
= 2852 3306
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3313 3368
imp 3361 3369
all 3370
* 3102 5
+ 142 3372
* 3102 1
+ 127 3374
= 3373 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
+ 127 3372
+ 17 3374
= 3383 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
= 3373 3384
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3391 3398
imp 3382 3399
all 3400
all 3401
spec 679 142 943
spec 3402 5 3403
spec 3371 127 3404
spec 3353 1 3405
imp 2751 1484
= 2779 487
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 2778 3412
imp 3413 89
imp 2757 3414
imp 3415 89
imp 3407 3416
imp 3417 89
+ 17 2792
= 3419 3336
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3418 3426
spec 2480 142 2481
spec 3427 5 3428
mp 730 3429 943
mp 3335 3406 3430
+ 487 2794
= 3344 3432
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
+ 487 2792
= 3440 3290
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 3351
imp 3439 3448
+ 2470 2851
= 3450 3354
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
= 3450 3306
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3313 3464
imp 3457 3465
all 3466
spec 3402 127 3403
spec 3467 17 3468
spec 3449 1 3469
mp 755 3470 943
+ 17 745
= 3472 748
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
+ 127 2792
= 3480 3290
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
+ 127 2794
= 3419 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3487 3495
+ 17 2851
= 3497 3354
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3313 3504
all 3505
spec 480 142 943
spec 3506 1 3507
spec 3496 17 3508
imp 2751 323
= 2779 142
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 2778 3515
imp 3516 89
imp 2757 3517
imp 3518 89
imp 3510 3519
imp 3520 89
= 3419 3432
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3521 3528
spec 2613 142 2614
spec 3529 1 3530
mp 743 3531 943
mp 3479 3509 3532
mp 2429 3471 3533
mp 3327 3431 3534
mp 2422 3320 3535
mp 727 943 943
intro 3537
intro 3538
mp 729 943 3539
intro 3540
dne 3541
= 0 142
imp 3543 89
= 2 487
imp 3545 89
all 3546
imp 3547 89
spec 3202 142 3203
spec 112 142 943
mp 3548 3549 3550
subst 206 0 142 943 2972
mp 708 943 3552
intro 3553
mp 3544 3551 3554
mp 714 3542 3555
mp 718 943 943
intro 3557
intro 3558
mp 725 3556 3559
intro 3560
dne 3561
mp 718 3536 3562
mp 740 943 943
intro 3564
intro 3565
mp 742 943 3566
intro 3567
dne 3568
mp 714 3569 3555
mp 522 943 943
intro 3571
intro 3572
mp 738 3570 3573
intro 3574
dne 3575
mp 522 3563 3576
mp 119 943 3577
intro 3578
mp 731 943 943
intro 3580
intro 3581
mp 742 943 3582
intro 3583
dne 3584
mp 708 3585 943
subst 371 1 17 3586 1323
+ 487 691
+ 142 48
= 3588 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 3016
imp 3016 3596
imp 3598 89
imp 3597 3599
+ 744 691
= 3601 693
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 3046
imp 3046 3608
imp 3610 89
imp 3609 3611
imp 3612 89
spec 706 127 943
spec 3613 17 3614
mp 3597 943 943
intro 3616
intro 3617
mp 3600 3615 3618
intro 3619
dne 3620
+ 744 69
+ 487 70
= 3622 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
subst 3630 142 0 943 943
mp 3596 3621 3631
subst 3046 17 1 3587 3632
mp 710 943 943
intro 3634
intro 3635
mp 729 943 3636
intro 3637
dne 3638
mp 708 3639 943
subst 529 127 1 3633 3640
mp 119 943 3641
intro 3642
mp 3288 3579 3643
intro 3644
dne 3645
intro 3646
mp 756 943 3647
= 2414 748
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
= 746 2406
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 3344 2795
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3297 3351
imp 3669 3670
spec 3467 5 3468
spec 3671 17 3672
= 3419 2795
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3297 3680
spec 3506 5 3507
spec 3681 127 3682
mp 3335 3683 3430
mp 3662 3673 3684
subst 343 5 1 943 1034
subst 3528 1 5 3686 3532
mp 3655 3685 3687
intro 3688
mp 757 3648 3689
intro 3690
intro 3691
intro 3692
gen 3693
gen 3694
gen 3695
gen 3696
gen 3697
mp 767 3287 3698
intro 3699
* 0 17
+ 142 3701
= 3702 1
= 692 1
add0 17
law 3705
= 692 128
refl 693
law 3708
subst 3707 48 0 1350 3709
subst 3704 1813 17 3706 3710
subst 3703 693 17 3711 943
= 1 3702
+ 127 0
add0 127
law 3715
= 3702 143
spec 49 5 943
refl 692
law 3719
subst 3717 691 0 3718 3720
subst 3703 3714 127 3716 3721
subst 3713 692 127 3722 3720
subst 3046 692 17 3712 3723
mp 3016 943 3724
intro 3725
gen 3726
mp 696 943 3727
intro 3728
dne 3729
mp 37 943 3730
intro 3731
gen 3732
mp 699 943 3733
intro 3734
dne 3735
intro 3736
mp 701 943 3737
+ 142 691
= 3739 693
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
+ 17 691
= 3747 693
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
spec 689 0 943
spec 3754 5 3755
subst 3746 5 1 943 3756
intro 3757
mp 702 3738 3758
intro 3759
gen 3760
gen 3761
mp 707 3700 3762
intro 3763
+ 5 2980
+ 5 70
= 3765 3766
imp 3767 89
all 3768
imp 3769 89
spec 686 0 943
+ 1 2976
= 3772 3772
spec 3768 0 943
refl 3772
law 3775
mp 3773 3774 3776
intro 3777
mp 3770 3771 3778
intro 3779
gen 3780
gen 3781
mp 690 3764 3782
intro 3783
= 3440 2795
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
+ 487 2853
= 3450 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
+ 2791 3372
+ 744 3374
= 3799 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
* 2791 148
+ 2470 3808
= 3809 3791
imp 3810 89
all 3811
imp 3812 89
spec 3805 150 943
* 2470 150
+ 744 3815
* 2470 25
+ 142 3817
= 3816 3818
spec 3811 25 943
= 3809 1
* 2470 127
+ 744 3822
+ 3823 2792
* 2791 142
+ 2470 3825
* 2791 17
+ 3826 3827
= 3828 1
* 2470 17
+ 487 3830
+ 3831 2792
+ 744 3107
+ 3833 3827
= 3834 1
+ 3440 3830
+ 744 3827
+ 3837 3107
= 3838 1
+ 2795 3830
+ 2852 3107
= 3841 1
* 1 2470
* 17 2470
+ 3844 142
+ 3843 3845
* 2791 150
+ 487 3847
= 1 3848
= 3848 1
+ 3843 3844
+ 142 3851
* 5 2791
* 127 2791
+ 3853 3854
+ 487 3855
= 3856 1
+ 142 3844
+ 3843 3858
+ 487 3854
+ 3853 3860
+ 3853 1
= 3861 3862
+ 487 1
+ 1 487
= 3864 3865
spec 15 142 943
spec 3866 3844 3867
refl 3859
law 3869
subst 3863 3858 3845 3868 3870
+ 487 3862
+ 3853 3864
= 3872 3873
+ 744 8
+ 744 1
+ 5 3876
= 3875 3877
all 3878
spec 34 142 943
spec 3879 3843 3880
spec 3874 3844 3881
subst 3857 3859 3846 3871 3882
= 3848 3864
= 3847 1
* 2470 42
* 2791 639
= 3887 1
+ 2794 3830
+ 2851 3107
= 3890 1
+ 3843 3830
+ 3853 3107
= 3893 3862
* 1 2791
= 2853 3895
spec 66 2470 943
spec 3896 17 3897
refl 3892
law 3899
subst 3894 3830 3844 3898 3900
+ 1 3107
= 3890 3902
spec 3896 1 3897
refl 3889
law 3905
subst 3903 2794 3843 3904 3906
subst 3891 3892 3851 3901 3907
* 2791 8
+ 2851 2853
= 3909 3910
* 3102 8
+ 3372 3374
= 3912 3913
all 3914
spec 74 2470 943
spec 3915 1 3916
spec 3911 17 3917
subst 3888 3889 3851 3908 3918
= 3847 2853
+ 1 127
= 128 3921
spec 15 17 943
spec 3922 1 3923
refl 3817
law 3925
subst 3920 25 42 3924 3926
subst 3885 3886 3851 3919 3927
refl 3818
law 3929
subst 3884 3817 3851 3928 3930
subst 3850 3852 3846 3883 3931
subst 3849 3818 3846 3932 3930
+ 3843 142
+ 3934 3844
+ 3853 487
+ 3936 3854
= 3937 1
+ 3936 1
= 3939 3873
* 17 3102
+ 3941 5
+ 3942 1
+ 3941 8
= 3943 3944
all 3945
spec 23 3843 943
spec 3946 142 3947
spec 3940 3844 3948
subst 3938 3859 3846 3871 3949
+ 3934 3830
+ 3936 3107
= 3952 3939
refl 3951
law 3954
subst 3953 3830 3844 3898 3955
= 3841 3902
= 2852 1
+ 142 3843
spec 3866 3843 3867
= 2852 3864
refl 2795
law 3962
subst 3961 2794 3843 3904 3963
subst 3958 3959 3934 3960 3964
refl 3840
law 3966
subst 3957 2795 3934 3965 3967
subst 3842 3951 3935 3956 3968
subst 3842 3935 3846 3950 3969
subst 3842 3846 3818 3933 3970
= 3838 3902
refl 3836
law 3973
subst 3972 3440 2795 943 3974
subst 3839 3840 3818 3971 3975
* 5 2470
+ 3844 487
+ 3977 3978
= 1 3838
+ 3977 487
+ 3981 3844
* 17 2791
+ 3983 744
+ 3984 3854
= 3985 1
+ 487 3844
+ 3977 3987
+ 744 3854
+ 3983 3989
+ 3983 1
= 3990 3991
+ 1 744
= 3876 3993
spec 15 487 943
spec 3994 3844 3995
refl 3988
law 3997
subst 3992 3987 3978 3996 3998
+ 3984 1
+ 3983 3876
= 4000 4001
* 127 3102
+ 4003 5
+ 4004 1
+ 4003 8
= 4005 4006
all 4007
spec 23 3977 943
spec 4008 487 4009
spec 4002 3844 4010
subst 3986 3988 3979 3999 4011
+ 3981 3830
+ 3984 3107
= 4014 4000
refl 4013
law 4016
subst 4015 3830 3844 3898 4017
= 3837 1
+ 487 3977
spec 3994 3977 3995
= 3837 3876
spec 3896 5 3897
refl 3440
law 4024
subst 4022 2792 3977 4023 4025
subst 4019 4020 3981 4021 4026
subst 3972 3440 3981 4027 3974
subst 3839 4013 3982 4018 4028
subst 3839 3982 3979 4012 4029
subst 3980 3836 3979 4030 3974
+ 3978 3977
+ 3854 744
+ 4033 3983
= 4034 1
+ 3844 3981
+ 3854 3991
+ 3854 1
+ 3983 4038
= 4037 4039
* 142 3102
+ 4041 8
+ 4041 1
+ 5 4043
= 4042 4044
all 4045
spec 34 3844 943
spec 4046 3977 4047
spec 4040 487 4048
+ 3844 4020
+ 744 3983
+ 3854 4051
= 4052 4038
refl 4050
law 4054
subst 4053 4020 3981 4021 4055
+ 4033 1
+ 3854 3876
= 4057 4058
+ 4041 5
+ 4060 1
= 4061 4042
all 4062
spec 23 3844 943
spec 4063 487 4064
spec 4059 3977 4065
subst 4035 4050 4036 4056 4066
subst 4035 4036 3979 4049 4067
+ 3978 2792
+ 4033 3827
= 4070 4057
refl 4069
law 4072
subst 4071 2792 3977 4023 4073
+ 1 3827
= 3834 4075
= 3833 1
= 3833 3876
refl 3831
law 4079
subst 4078 3830 3844 3898 4080
subst 4077 3987 3978 3996 4081
refl 3832
law 4083
subst 4076 3831 3978 4082 4084
subst 3835 4069 4032 4074 4085
subst 3835 4032 3979 4068 4086
subst 3835 3979 3836 4031 4087
subst 3835 3836 3818 3976 4088
= 3828 4075
refl 3824
law 4091
subst 4090 3823 3831 943 4092
subst 3829 3832 3818 4089 4093
* 127 2470
+ 4095 744
+ 3977 4096
= 1 3828
+ 4096 3977
* 142 2791
+ 4100 2470
+ 4101 3983
= 4102 1
+ 3977 744
+ 4095 4104
+ 4100 3991
+ 4100 1
+ 3983 4107
= 4106 4108
* 487 3102
+ 4110 8
+ 4110 1
+ 5 4112
= 4111 4113
all 4114
spec 34 4095 943
spec 4115 3977 4116
spec 4109 744 4117
+ 744 3977
+ 4095 4119
+ 2470 3983
+ 4100 4121
= 4122 4107
+ 2470 1
+ 1 2470
= 4124 4125
spec 15 744 943
spec 4126 3977 4127
refl 4120
law 4129
subst 4123 4119 4104 4128 4130
+ 4101 1
+ 4100 4124
= 4132 4133
+ 4110 5
+ 4135 1
= 4136 4111
all 4137
spec 23 4095 943
spec 4138 744 4139
spec 4134 3977 4140
subst 4103 4120 4105 4131 4141
subst 4103 4105 4097 4118 4142
+ 4096 2792
+ 4101 3827
= 4145 4132
refl 4144
law 4147
subst 4146 2792 3977 4023 4148
= 3826 1
+ 744 4095
spec 4126 4095 4127
= 3826 4124
spec 3896 127 3897
refl 3823
law 4155
subst 4153 3822 4095 4154 4156
subst 4150 4151 4096 4152 4157
subst 4090 3823 4096 4158 4092
subst 3829 4144 4099 4149 4159
subst 3829 4099 4097 4143 4160
subst 4098 3824 4097 4161 4092
+ 3977 4095
+ 744 4163
+ 3983 4100
+ 2470 4165
= 4166 1
+ 3977 4151
+ 2470 4100
+ 3983 4169
= 4170 3991
refl 4168
law 4172
subst 4171 4151 4096 4152 4173
+ 2470 3991
+ 3983 4124
= 4175 4176
+ 2791 8
+ 2791 1
+ 5 4179
= 4178 4180
all 4181
spec 34 744 943
spec 4182 3977 4183
spec 4177 4095 4184
subst 4167 4168 4097 4174 4185
= 3809 4124
= 3808 1
* 2470 639
* 2791 577
= 4190 1
+ 2792 3822
+ 3827 3825
= 4193 1
+ 3977 3822
+ 3983 3825
= 4196 3991
refl 4195
law 4198
subst 4197 3822 4095 4154 4199
+ 1 3825
= 4193 4201
refl 4192
law 4203
subst 4202 2792 3977 4023 4204
subst 4194 4195 4163 4200 4205
* 2791 25
+ 3827 2853
= 4207 4208
spec 3915 5 3916
spec 4209 127 4210
subst 4191 4192 4163 4206 4211
= 3808 2853
+ 1 142
= 143 4214
spec 15 127 943
spec 4215 5 4216
refl 3815
law 4218
subst 4213 150 639 4217 4219
subst 4188 4189 4163 4212 4220
refl 3816
law 4222
subst 4187 3815 4163 4221 4223
subst 3821 4164 4097 4186 4224
subst 3821 4097 3824 4162 4225
subst 3821 3824 3818 4094 4226
mp 3819 3820 4227
intro 4228
mp 3813 3814 4229
intro 4230
mp 3807 943 4231
intro 4232
gen 4233
mp 3787 943 4234
intro 4235
dne 4236
mp 3798 943 4237
intro 4238
gen 4239
mp 3790 943 4240
intro 4241
dne 4242
mp 3669 943 4243
intro 4244
gen 4245
mp 594 943 4246
intro 4247
dne 4248
mp 3662 943 4249
intro 4250
gen 4251
mp 597 943 4252
intro 4253
dne 4254
intro 4255
intro 4256
gen 4257
gen 4258
gen 4259
gen 4260
mp 680 3784 4261
intro 4262
+ 5 142
= 508 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 136
imp 674 4269
+ 5 487
= 184 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 123
imp 2422 4276
all 4277
spec 647 17 943
spec 4278 5 4279
spec 4270 1 4280
mp 468 4281 943
= 128 639
imp 4283 89
all 4284
imp 4285 89
= 143 5
imp 4287 89
all 4288
imp 4289 89
imp 4290 1962
imp 2680 4291
= 486 17
imp 4293 89
all 4294
imp 4295 89
imp 123 2505
imp 4296 4297
all 4298
spec 140 6 943
spec 4299 17 4300
spec 4292 42 4301
mp 652 4302 943
spec 4284 1 943
mp 1805 4304 3924
intro 4305
mp 4286 4303 4306
mp 643 4282 4307
mp 123 1296 4308
= 7 580
imp 4310 89
all 4311
imp 4312 89
= 184 4264
imp 4314 89
all 4315
imp 4316 89
imp 4317 123
imp 667 4318
spec 4278 1 4279
spec 4319 5 4320
+ 142 581
= 2570 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 674 4329
= 3472 2406
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 2422 4337
all 4338
spec 480 17 943
spec 4339 5 4340
spec 4330 1 4341
mp 468 4342 943
mp 477 4321 4343
= 128 580
imp 4345 89
all 4346
imp 4347 89
imp 4290 201
imp 2371 4349
+ 5 17
imp 123 1962
imp 2367 4352
all 4353
spec 140 208 943
spec 4354 17 4355
spec 4350 4351 4356
mp 265 4357 943
= 18 4351
spec 4346 5 943
spec 3922 5 3923
mp 4359 4360 4361
intro 4362
mp 4348 4358 4363
mp 4313 4344 4364
mp 219 4309 4365
intro 4366
intro 4367
intro 4368
gen 4369
gen 4370
gen 4371
mp 658 4263 4372
intro 4373
= 184 17
imp 4375 89
all 4376
imp 4377 89
spec 196 5 943
+ 639 1
= 4380 17
imp 4381 89
all 4382
imp 4383 89
= 508 577
imp 4385 89
all 4386
imp 4387 89
+ 577 1
= 4389 5
imp 4390 89
all 4391
imp 4392 89
imp 4393 1962
imp 4388 4394
spec 4299 42 4300
spec 4395 5 4396
mp 643 4397 943
imp 201 4393
imp 667 4399
+ 17 487
+ 4401 1
= 4402 5
imp 4403 89
all 4404
imp 4405 89
imp 201 4406
imp 2422 4407
all 4408
spec 637 17 943
spec 4409 1 4410
spec 4400 5 4411
mp 477 4412 4343
imp 136 89
imp 4414 265
spec 483 5 943
spec 4415 1 4416
mp 215 4417 943
mp 348 4413 4418
mp 4384 4398 4419
mp 4378 4379 4420
intro 4421
dne 4422
intro 4423
intro 4424
gen 4425
gen 4426
gen 4427
mp 648 4374 4428
intro 4429
= 25 183
imp 4431 89
all 4432
imp 4433 89
= 128 243
imp 4435 89
all 4436
imp 4437 89
imp 1962 136
imp 4438 4439
= 143 17
imp 4441 89
all 4442
imp 4443 89
imp 123 4290
imp 4444 4445
all 4446
spec 140 5 943
spec 4447 6 4448
spec 4440 1 4449
spec 117 5 943
mp 4434 4450 4451
mp 201 4452 943
+ 127 142
+ 4454 1
= 4455 17
imp 4456 89
all 4457
imp 4458 89
= 174 17
imp 4460 89
all 4461
imp 4462 89
= 4455 150
imp 4464 89
all 4465
imp 4466 89
+ 142 487
+ 4468 1
= 4469 148
imp 4470 89
all 4471
imp 4472 89
= 149 5
imp 4474 89
all 4475
imp 4476 89
= 4469 5
imp 4478 89
all 4479
imp 4480 89
imp 4477 4481
imp 4473 4482
+ 487 744
+ 4484 1
= 4485 17
imp 4486 89
all 4487
imp 4488 89
= 4485 5
imp 4490 89
all 4491
imp 4492 89
imp 123 4493
imp 4489 4494
all 4495
spec 140 580 943
spec 4496 25 4497
spec 4483 5 4498
= 128 127
imp 4500 89
all 4501
imp 4502 89
= 143 142
imp 4504 89
all 4505
imp 4506 89
= 3864 5
imp 4508 89
all 4509
imp 4510 89
+ 142 5
= 4469 4512
imp 4513 89
all 4514
imp 4515 89
imp 4511 4516
imp 4507 4517
= 3864 487
imp 4519 89
all 4520
imp 4521 89
+ 487 17
+ 4523 1
+ 487 5
= 4524 4525
imp 4526 89
all 4527
imp 4528 89
imp 123 4529
imp 4522 4530
all 4531
= 3876 127
imp 4533 89
all 4534
imp 4535 89
+ 744 17
+ 4537 1
= 4538 150
imp 4539 89
all 4540
imp 4541 89
imp 123 4542
imp 4536 4543
all 4544
all 4545
spec 159 17 943
spec 4546 17 4547
spec 4532 127 4548
spec 4518 1 4549
spec 107 17 943
mp 4503 4550 4551
= 581 5
imp 4553 89
all 4554
imp 4555 89
imp 207 4511
imp 4556 4557
spec 575 127 943
spec 4558 1 4559
+ 148 581
= 590 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 2892
imp 2892 4568
imp 4570 89
imp 4569 4571
+ 4523 747
= 746 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 4556
imp 4556 4580
imp 4582 89
imp 4581 4583
imp 4584 89
+ 612 2794
= 3480 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
= 747 5
imp 4594 89
all 4595
imp 4596 89
imp 4593 4597
imp 4597 4593
imp 4599 89
imp 4598 4600
imp 4601 89
all 4602
spec 627 127 943
spec 4603 17 4604
spec 4585 1 4605
mp 4569 943 943
intro 4607
intro 4608
mp 4572 4606 4609
intro 4610
dne 4611
= 1 150
refl 25
law 4614
subst 4613 25 5 943 4615
subst 3327 5 25 4616 943
mp 4568 4612 4617
mp 2892 4560 4618
mp 207 4619 943
mp 4290 4552 4620
mp 4467 4499 4621
= 150 1
imp 4623 4477
spec 125 25 943
spec 4624 5 4625
mp 120 4626 943
mp 4463 4622 4627
intro 4628
= 127 1
imp 4630 89
imp 2505 4631
spec 204 17 943
spec 4632 5 4633
mp 2367 4634 943
= 3714 1
= 3714 128
refl 1813
law 4638
subst 4637 0 1 1332 4639
subst 4636 25 5 943 4640
= 1 3714
subst 4642 1813 17 3706 4639
subst 4630 1813 5 4641 4643
mp 37 4635 4644
intro 4645
mp 207 4629 4646
mp 4459 943 4647
intro 4648
gen 4649
mp 122 4453 4650
intro 4651
dne 4652
intro 4653
intro 4654
gen 4655
gen 4656
gen 4657
mp 638 4430 4658
intro 4659
imp 2899 2892
spec 456 17 943
spec 4661 1 4662
+ 612 458
+ 3714 460
= 4664 4665
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
+ 580 578
+ 1813 581
= 4673 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
= 659 2694
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4681 4688
+ 577 745
+ 580 747
= 4690 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 2413
all 4699
+ 577 2792
+ 580 2794
= 4701 4702
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
= 3289 3488
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4709 4716
all 4717
all 4718
spec 602 17 943
spec 4719 1 4720
spec 4700 0 4721
spec 4689 5 4722
+ 142 127
+ 4724 578
= 4725 660
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
= 1 1813
refl 1811
law 4734
subst 4733 1811 5 1817 4735
refl 8
law 4737
spec 4330 8 4341
mp 620 4739 943
subst 4329 8 8 4738 4740
subst 4732 5 1811 4736 4741
mp 4672 4723 4742
mp 2558 4663 4743
intro 4744
mp 621 943 4745
= 4664 470
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
+ 4724 581
= 2570 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4732 4761
spec 4339 8 4340
spec 4762 5 4763
+ 142 0
+ 4765 581
= 2570 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4688 4681
imp 2413 4698
all 4775
imp 4716 4709
all 4777
all 4778
spec 607 17 943
spec 4779 1 4780
spec 4776 0 4781
spec 4774 5 4782
spec 2900 1 2901
mp 431 4784 943
mp 2558 4783 4785
subst 4773 8 8 4738 4786
subst 4732 1811 5 1817 4787
mp 4753 4764 4788
intro 4789
mp 622 4746 4790
intro 4791
gen 4792
gen 4793
gen 4794
mp 628 4660 4795
intro 4796
= 459 2551
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
* 127 0
+ 17 4805
= 4806 443
imp 4807 89
all 4808
imp 4809 89
spec 4802 0 943
= 3765 2250
spec 4808 1 943
= 4806 1
= 163 1
+ 0 163
= 1 4816
= 4816 1
+ 0 1247
spec 3 1247 943
= 4816 2
spec 1210 1 1211
refl 2250
law 4823
subst 4821 70 1247 4822 4824
subst 4818 4819 1247 4820 4825
subst 4817 2250 1247 4826 4824
subst 4815 1247 2250 4827 4822
= 1 163
refl 70
law 4830
subst 4829 70 5 943 4831
subst 529 70 2250 4828 4832
= 4806 25
mul0 17
law 4835
refl 3765
law 4837
subst 4834 2980 0 4836 4838
subst 4814 1811 5 1817 4839
subst 4814 5 2250 4833 4840
mp 4812 4813 4841
intro 4842
mp 4810 4811 4843
intro 4844
mp 4804 943 4845
intro 4846
gen 4847
mp 453 943 4848
intro 4849
dne 4850
intro 4851
gen 4852
gen 4853
mp 611 4797 4854
intro 4855
+ 127 487
+ 4857 745
+ 4454 747
= 4858 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
+ 142 744
+ 4867 2792
+ 4468 2794
= 4868 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
* 744 17
+ 4857 4877
= 4878 4859
imp 4879 89
all 4880
imp 4881 89
spec 4874 5 943
spec 4880 1 943
= 4878 1
+ 17 590
+ 487 4877
+ 127 4887
= 4888 1
+ 17 591
+ 127 2405
= 4891 1
* 1 487
+ 4893 580
+ 4454 745
= 1 4895
= 4895 1
+ 580 4893
* 5 744
+ 4454 4899
= 4900 1
+ 4893 127
+ 17 4902
+ 4899 1
+ 127 4904
+ 4899 128
= 4905 4906
+ 142 8
+ 5 143
= 4908 4909
all 4910
spec 34 17 943
spec 4911 4893 4912
spec 4907 127 4913
+ 127 4893
+ 17 4915
+ 142 4899
+ 127 4917
= 4918 128
spec 4215 4893 4216
refl 4916
law 4921
subst 4919 4915 4902 4920 4922
+ 127 143
= 4455 4924
+ 4512 1
= 4926 4908
all 4927
spec 23 17 943
spec 4928 127 4929
spec 4925 4893 4930
subst 4901 4916 4903 4923 4931
subst 4901 4903 4894 4914 4932
= 4895 4455
* 1 744
= 747 4935
spec 66 487 943
spec 4936 1 4937
refl 582
law 4939
subst 4934 581 4893 4938 4940
subst 4897 4898 4894 4933 4941
subst 4896 582 4894 4942 4940
= 4891 128
= 2405 1
= 2405 143
refl 591
law 4947
subst 4946 581 4893 4938 4948
subst 4945 4915 4902 4920 4949
refl 4890
law 4951
subst 4944 591 4902 4950 4952
subst 4892 4903 4894 4914 4953
subst 4892 4894 582 4943 4954
= 4888 128
refl 4886
law 4957
subst 4956 590 591 943 4958
subst 4889 4890 582 4955 4959
* 5 487
+ 4961 577
= 1 4888
+ 4961 142
+ 17 4964
* 17 744
+ 4966 1
+ 127 4967
+ 4966 128
= 4968 4969
spec 4911 4961 4912
spec 4970 142 4971
= 4887 1
+ 142 4961
spec 3866 4961 3867
= 4887 3864
spec 4936 5 4937
refl 590
law 4978
subst 4976 578 4961 4977 4979
subst 4973 4974 4964 4975 4980
subst 4956 590 4964 4981 4958
subst 4889 4965 4962 4972 4982
subst 4963 4886 4962 4983 4958
+ 577 4961
+ 4857 4966
= 4986 1
+ 17 4974
+ 487 4966
+ 127 4989
= 4990 128
refl 4988
law 4992
subst 4991 4974 4964 4975 4993
+ 4857 1
+ 127 3864
= 4995 4996
spec 4928 142 4929
spec 4997 4961 4998
subst 4987 4988 4965 4994 4999
subst 4987 4965 4962 4972 5000
= 4878 4995
refl 579
law 5003
subst 5002 578 4961 4977 5004
subst 4885 4985 4962 5001 5005
subst 4885 4962 4886 4984 5006
subst 4885 4886 582 4960 5007
mp 583 4884 5008
intro 5009
mp 4882 4883 5010
intro 5011
mp 4876 943 5012
intro 5013
gen 5014
mp 594 943 5015
intro 5016
dne 5017
mp 4866 943 5018
intro 5019
gen 5020
mp 597 943 5021
intro 5022
dne 5023
intro 5024
gen 5025
gen 5026
gen 5027
gen 5028
mp 608 4856 5029
intro 5030
= 4887 748
imp 5032 89
all 5033
imp 5034 89
spec 3437 5 943
spec 5033 1 943
= 4886 4890
+ 1 4887
+ 1 2405
= 5039 5040
= 4887 2405
imp 5041 5042
+ 1 3823
= 5044 13
= 3823 5
imp 5045 5046
all 5047
spec 46 590 943
spec 5048 591 5049
spec 5043 17 5050
= 1 4891
subst 5052 4890 4894 4954 4952
subst 4897 4894 4890 5053 4942
subst 4885 582 4890 5054 943
= 1 4878
subst 5056 579 4962 5006 5004
subst 4889 4962 579 5057 4983
subst 4889 579 4890 5055 5058
mp 5038 5051 5059
mp 592 5037 5060
intro 5061
mp 5035 5036 5062
intro 5063
mp 3439 943 5064
intro 5065
gen 5066
mp 585 943 5067
intro 5068
dne 5069
mp 755 943 5070
intro 5071
gen 5072
mp 588 943 5073
intro 5074
dne 5075
intro 5076
gen 5077
gen 5078
gen 5079
gen 5080
mp 603 5031 5081
intro 5082
+ 163 1
= 5084 17
imp 5085 89
all 5086
imp 5087 89
= 128 163
imp 5089 89
all 5090
imp 5091 89
= 143 161
imp 5093 89
all 5094
imp 5095 89
= 162 5
imp 5097 89
all 5098
imp 5099 89
imp 5100 4290
imp 5096 5101
= 3864 17
imp 5103 89
all 5104
imp 5105 89
imp 123 4511
imp 5106 5107
all 5108
spec 140 17 943
spec 5109 70 5110
spec 5102 5 5111
= 143 458
imp 5113 89
all 5114
imp 5115 89
imp 235 5116
spec 571 17 943
spec 5117 1 5118
spec 3202 1 3203
spec 112 1 943
mp 112 5120 5121
subst 206 0 1 943 2972
mp 206 943 5123
intro 5124
mp 2199 5122 5125
mp 235 5119 5126
mp 5092 5112 5127
imp 4815 5100
spec 125 70 943
spec 5129 5 5130
mp 451 5131 943
mp 5088 5128 5132
intro 5133
= 163 325
subst 5135 1 0 943 4831
subst 4815 2980 0 4836 5136
subst 529 70 0 5137 4832
mp 281 943 5138
intro 5139
mp 207 5134 5140
mp 132 943 5141
intro 5142
gen 5143
mp 453 943 5144
intro 5145
dne 5146
intro 5147
intro 5148
gen 5149
gen 5150
mp 576 5083 5151
intro 5152
* 17 51
+ 5154 1
= 5155 69
imp 5156 89
all 5157
imp 5158 89
= 25 5154
imp 5160 89
all 5161
imp 5162 89
* 127 51
= 128 5164
imp 5165 89
all 5166
imp 5167 89
+ 5164 1
= 5169 5
imp 5170 89
all 5171
imp 5172 89
imp 5173 136
imp 5168 5174
spec 4447 1116 4448
spec 5175 59 5176
= 5 1116
imp 529 136
spec 125 5 943
spec 5179 1116 5180
= 1 5154
spec 53 5 943
refl 1116
law 5184
subst 5182 1116 5 5183 5185
mp 5178 5181 5186
mp 5163 5177 5187
= 25 17
imp 5189 89
all 5190
imp 5191 89
= 5169 163
imp 5193 89
all 5194
imp 5195 89
imp 235 5196
imp 4503 5197
= 162 458
imp 5199 89
all 5200
imp 5201 89
imp 123 5202
imp 4507 5203
all 5204
= 3864 127
imp 5206 89
all 5207
imp 5208 89
+ 3035 1
= 5210 163
imp 5211 89
all 5212
imp 5213 89
imp 123 5214
imp 5209 5215
all 5216
all 5217
spec 172 5 943
spec 5218 5 5219
spec 5205 51 5220
spec 5198 1 5221
spec 107 5 943
mp 5192 5222 5223
mp 235 5224 943
mp 5159 5188 5225
intro 5226
gen 5227
gen 5228
mp 572 5153 5229
intro 5230
= 5084 142
imp 5232 89
imp 290 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 286 5238
imp 5239 89
imp 2623 5240
imp 5241 89
imp 5242 89
all 5243
imp 1525 89
imp 265 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 313 5250
imp 5251 89
imp 309 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
spec 321 17 943
spec 5257 5 5258
= 459 2583
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
spec 5264 1 943
+ 127 2980
= 3766 5268
spec 556 0 943
= 442 1
+ 163 17
= 5272 1
+ 142 4805
= 1 5274
= 5274 1
= 5274 143
refl 5268
law 5278
subst 5277 2980 0 4836 5279
subst 5276 3714 127 3716 5280
subst 5275 5268 127 5281 5279
= 162 487
imp 5283 89
imp 522 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 2647 5289
imp 5290 89
imp 2948 5291
imp 5292 89
imp 2642 1484
= 2648 487
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 290 5299
imp 5300 89
imp 2647 5301
imp 5302 89
imp 5294 5303
imp 5304 89
imp 5305 5232
imp 5293 5306
imp 708 281
= 5210 744
imp 5309 89
imp 2778 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 714 5315
imp 5316 89
imp 5308 5317
imp 5318 89
imp 708 1512
= 732 744
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 522 5325
imp 5326 89
imp 714 5327
imp 5328 89
imp 5320 5329
imp 5330 89
imp 5331 524
imp 5319 5332
all 5333
= 292 2470
imp 5335 89
imp 290 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 286 5341
imp 5342 89
imp 282 5343
imp 5344 89
= 1 744
imp 280 5346
= 326 2470
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 265 5352
imp 5353 89
imp 286 5354
imp 5355 89
imp 5347 5356
imp 5357 89
= 266 744
imp 5358 5359
imp 5345 5360
all 5361
all 5362
spec 552 127 943
spec 5363 17 5364
spec 5334 1 5365
spec 5307 5 5366
mp 5242 5367 943
mp 780 5368 943
subst 5273 127 5268 5282 5369
+ 1247 5
= 1 5272
= 5272 42
refl 349
law 5374
subst 5373 70 1247 4822 5375
subst 5372 349 5371 5376 5375
+ 5 1247
spec 1805 1247 1806
= 442 25
refl 3766
law 5381
subst 5380 70 1247 4822 5382
subst 5271 5378 5371 5379 5383
subst 5271 5371 349 5377 5384
subst 5271 349 5268 5370 5385
mp 5269 5270 5386
intro 5387
mp 558 5267 5388
intro 5389
mp 5266 943 5390
intro 5391
gen 5392
mp 5244 5259 5393
intro 5394
dne 5395
intro 5396
gen 5397
gen 5398
gen 5399
mp 565 5231 5400
intro 5401
imp 2642 280
+ 513 1
= 5404 487
imp 5405 89
imp 522 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 2647 5411
imp 5412 89
imp 5403 5413
imp 5414 89
imp 5305 296
imp 5415 5416
imp 2647 5417
imp 5331 527
imp 5319 5419
imp 714 5420
all 5421
imp 5359 89
imp 265 5423
imp 5424 89
imp 5358 5425
imp 5345 5426
imp 286 5427
all 5428
all 5429
spec 546 127 943
spec 5430 17 5431
spec 5422 5 5432
spec 5418 1 5433
mp 286 5434 3254
mp 303 5435 943
mp 337 5436 943
mp 267 943 943
intro 5438
intro 5439
mp 269 5437 5440
intro 5441
dne 5442
mp 267 943 5443
intro 5444
+ 291 5
= 5446 1
spec 3 1 943
= 5446 13
= 291 1
= 291 1247
subst 5451 17 0 943 1214
subst 5450 691 0 3718 5452
refl 266
law 5454
subst 5449 69 0 5453 5455
subst 5447 2 1 5448 5456
subst 5447 1 127 3265 5457
mp 267 943 5458
intro 5459
mp 3006 5445 5460
intro 5461
dne 5462
intro 5463
intro 5464
gen 5465
gen 5466
gen 5467
gen 5468
mp 553 5402 5469
intro 5470
mp 300 943 943
intro 5472
intro 5473
mp 302 943 5474
intro 5475
dne 5476
mp 286 5477 943
= 5446 142
imp 5479 89
imp 2371 5480
imp 5481 89
* 487 142
+ 5483 1
= 5484 744
imp 5485 89
imp 2778 5486
imp 5487 89
= 5 17
imp 5489 89
imp 4630 5490
= 1197 487
imp 5492 89
imp 718 5493
imp 5494 89
+ 5483 17
= 5496 744
imp 5497 89
imp 3301 5498
imp 5499 89
imp 3045 3097
imp 5500 5501
= 486 2470
imp 5503 89
all 5504
imp 5505 89
* 744 487
+ 5507 127
= 5508 2470
imp 5509 89
imp 5506 5510
imp 5511 89
= 487 5
imp 5513 4631
imp 5514 89
imp 3068 5515
imp 5512 5516
all 5517
* 2470 744
+ 5519 17
= 5520 2791
imp 5521 89
imp 3079 5522
imp 5523 89
= 744 5
imp 5525 530
imp 5526 89
imp 3094 5527
imp 5524 5528
all 5529
all 5530
spec 3126 127 3143
spec 5531 5 5532
spec 5518 1 5533
spec 5502 17 5534
mp 5495 5535 943
mp 3018 5536 943
mp 5489 943 943
intro 5538
intro 5539
mp 5491 5537 5540
intro 5541
dne 5542
subst 5488 5 17 5543 943
intro 5544
mp 3018 5545 3159
mp 518 943 5546
intro 5547
gen 5548
mp 3011 943 5549
intro 5550
dne 5551
intro 5552
mp 3012 5553 3173
intro 5554
mp 2371 5555 3181
intro 5556
mp 2647 3194 943
mp 3015 5557 5558
intro 5559
mp 293 943 943
intro 5561
intro 5562
mp 295 943 5563
intro 5564
dne 5565
mp 293 5560 5566
intro 5567
mp 290 943 943
intro 5569
intro 5570
mp 295 943 5571
intro 5572
dne 5573
mp 290 5568 5574
intro 5575
mp 296 5576 943
mp 5482 943 5577
intro 5578
gen 5579
mp 298 5478 5580
intro 5581
dne 5582
intro 5583
intro 5584
intro 5585
gen 5586
gen 5587
gen 5588
gen 5589
mp 547 5471 5590
intro 5591
= 487 208
imp 5593 89
all 5594
spec 236 142 943
spec 2507 142 2512
mp 2497 5597 2522
intro 3157
intro 5599
mp 517 943 5600
intro 5601
dne 5602
mp 512 5598 5603
mp 714 5596 5604
= 142 17
imp 528 89
imp 5606 5607
imp 5608 89
= 486 6
imp 5610 89
all 5611
imp 5612 89
* 208 142
+ 5614 127
= 5615 744
imp 5616 89
imp 5613 5617
imp 5618 89
* 208 17
+ 5620 5
= 5621 744
imp 5622 89
imp 188 5623
imp 5624 89
= 128 487
imp 5626 89
all 5627
imp 5628 89
= 3876 5
imp 5630 89
all 5631
imp 5632 89
= 8 744
imp 5634 89
all 5635
imp 5636 89
imp 5637 3069
imp 5633 5638
spec 229 142 943
spec 5639 17 5640
= 508 183
imp 5642 89
all 5643
imp 5644 89
* 6 127
+ 5646 17
= 5647 2470
+ 58 142
= 5649 2470
= 8 142
imp 5651 89
all 5652
imp 5653 89
imp 5650 5654
imp 5648 5655
imp 5645 5656
= 486 243
imp 5658 89
all 5659
imp 5660 89
* 183 5
+ 5662 127
= 5663 2791
* 183 1
+ 5665 487
= 5666 2791
imp 5667 219
imp 5664 5668
imp 5661 5669
all 5670
= 3030 485
imp 5672 89
all 5673
imp 5674 89
* 243 5
+ 5676 142
= 5677 3102
+ 248 17
= 5679 3102
imp 5680 219
imp 5678 5681
imp 5675 5682
all 5683
all 5684
= 494 3127
= 497 3127
imp 5687 219
imp 5686 5688
imp 492 5689
all 5690
all 5691
all 5692
v n11
= 494 5694
= 497 5694
imp 5696 219
imp 5695 5697
imp 492 5698
all 5699
all 5700
all 5701
all 5702
spec 506 744 943
spec 5703 1 5704
spec 5693 5 5705
spec 5685 127 5706
spec 5671 17 5707
spec 5657 142 5708
mp 188 5709 943
mp 5622 5710 943
mp 5616 5711 943
mp 5209 5641 5712
= 3030 183
imp 5714 89
all 5715
imp 5716 89
* 6 487
+ 5718 142
= 5719 2470
+ 58 17
= 5721 2470
imp 5722 5637
imp 5720 5723
imp 5717 5724
= 3053 243
imp 5726 89
all 5727
imp 5728 89
+ 5662 487
= 5730 2791
+ 5665 127
= 5732 2791
imp 5733 219
imp 5731 5734
imp 5729 5735
all 5736
s 2470
+ 5738 1
= 5739 485
imp 5740 89
all 5741
imp 5742 89
+ 5676 744
= 5744 3102
imp 5745 5681
imp 5743 5746
all 5747
all 5748
spec 5693 127 5705
spec 5749 5 5750
spec 5737 142 5751
spec 5725 17 5752
mp 5613 5753 943
mp 5616 5754 943
mp 5622 5755 943
mp 5629 5713 5756
mp 5606 943 5757
+ 5614 5
= 5615 5759
= 4214 42
imp 5761 5606
= 3865 13
imp 5763 5513
all 5764
spec 46 127 943
spec 5765 5 5766
spec 5762 5614 5767
= 5719 1
= 2470 1
= 5647 5721
refl 142
law 5772
subst 1512 142 17 5757 5773
refl 5621
law 5775
subst 5771 17 142 5774 5776
= 1 5647
subst 5778 5621 744 943 5776
subst 5770 5621 5759 5777 5779
subst 5769 744 5759 5780 943
mp 5760 5768 5781
mp 528 5758 5782
intro 5783
intro 5784
mp 5622 943 943
intro 5786
intro 5787
mp 5624 943 5788
intro 5789
dne 5790
mp 5622 5785 5791
intro 5792
mp 188 943 943
intro 5794
intro 5795
mp 5624 943 5796
intro 5797
dne 5798
mp 188 5793 5799
intro 5800
+ 1209 17
= 5802 2470
imp 5803 89
imp 1962 5804
imp 5805 89
subst 5806 487 208 943 943
mp 5625 5801 5807
intro 5808
mp 5616 943 943
intro 5810
intro 5811
mp 5618 943 5812
intro 5813
dne 5814
mp 5616 5809 5815
intro 5816
mp 5613 943 943
intro 5818
intro 5819
mp 5618 943 5820
intro 5821
dne 5822
mp 5613 5817 5823
intro 5824
= 3030 5
imp 5826 89
all 5827
imp 5828 89
+ 4893 142
= 5830 2470
imp 5831 89
imp 5829 5832
imp 5833 89
subst 5834 487 208 943 943
mp 5619 5825 5835
mp 5609 943 5836
intro 5837
gen 5838
mp 5595 5605 5839
intro 5840
dne 5841
intro 5842
intro 5843
gen 5844
gen 5845
gen 5846
gen 5847
gen 5848
gen 5849
mp 540 5592 5850
intro 5851
* 488 17
+ 5853 142
s 5854
+ 5855 1
= 5856 5854
imp 5857 89
all 5858
imp 5859 89
spec 196 494 943
* 488 5
+ 5862 127
+ 5863 1
= 5864 5854
imp 5865 89
all 5866
imp 5867 89
= 5856 5863
imp 5869 89
all 5870
imp 5871 89
* 3052 127
+ 5873 487
s 5874
+ 5875 1
* 3052 17
+ 5877 142
= 5876 5878
imp 5879 89
all 5880
imp 5881 89
+ 5878 1
= 5883 5
imp 5884 89
all 5885
imp 5886 89
= 5876 5
imp 5888 89
all 5889
imp 5890 89
imp 5887 5891
imp 5882 5892
* 5738 142
+ 5894 744
s 5895
+ 5896 1
= 5897 17
imp 5898 89
all 5899
imp 5900 89
= 5897 5
imp 5902 89
all 5903
imp 5904 89
imp 123 5905
imp 5901 5906
all 5907
s 494
spec 140 5909 943
spec 5908 497 5910
spec 5893 494 5911
+ 5853 488
+ 5913 1
= 5914 5863
imp 5915 89
all 5916
imp 5917 89
= 5856 5913
imp 5919 89
all 5920
imp 5921 89
+ 5873 3052
= 5876 5923
imp 5924 89
all 5925
imp 5926 89
+ 5923 1
= 5928 5
imp 5929 89
all 5930
imp 5931 89
imp 5932 5891
imp 5927 5933
+ 493 485
spec 5908 5935 5910
spec 5934 497 5936
+ 5853 485
+ 5938 1
= 5939 5913
imp 5940 89
all 5941
imp 5942 89
= 5856 5938
imp 5944 89
all 5945
imp 5946 89
+ 5873 488
= 5876 5948
imp 5949 89
all 5950
imp 5951 89
+ 5948 1
= 5953 5
imp 5954 89
all 5955
imp 5956 89
imp 5957 5891
imp 5952 5958
+ 493 243
spec 5908 5960 5910
spec 5959 5935 5961
= 5909 5960
= 5855 1
imp 5964 5891
spec 125 5909 943
spec 5965 5960 5966
= 1 5938
addS 493 127
law 5969
refl 5960
law 5971
subst 5968 5960 5909 5970 5972
mp 5963 5967 5973
mp 5947 5962 5974
+ 5853 1
= 5976 5853
imp 5977 89
all 5978
imp 5979 89
+ 5873 1
= 5981 5873
imp 5982 89
all 5983
imp 5984 89
+ 5873 5
= 5953 5986
imp 5987 89
all 5988
imp 5989 89
imp 5829 5990
imp 5985 5991
+ 5894 1
= 5993 5894
imp 5994 89
all 5995
imp 5996 89
+ 5894 17
+ 5998 1
+ 5894 5
= 5999 6000
imp 6001 89
all 6002
imp 6003 89
imp 123 6004
imp 5997 6005
all 6006
s 2791
* 6008 487
+ 6009 1
= 6010 127
imp 6011 89
all 6012
imp 6013 89
+ 6009 17
+ 6015 1
= 6016 150
imp 6017 89
all 6018
imp 6019 89
imp 123 6020
imp 6014 6021
all 6022
all 6023
spec 159 493 943
spec 6024 493 6025
spec 6007 243 6026
spec 5992 485 6027
spec 107 493 943
mp 5980 6028 6029
mp 492 6030 943
mp 5943 5975 6031
mp 5922 5937 6032
+ 5862 1
= 6034 5863
imp 6035 89
all 6036
imp 6037 89
= 5914 5862
imp 6039 89
all 6040
imp 6041 89
= 5928 5877
imp 6043 89
all 6044
imp 6045 89
+ 5877 1
= 6047 5
imp 6048 89
all 6049
imp 6050 89
imp 6051 5932
imp 6046 6052
+ 5894 5738
+ 6054 1
= 6055 17
imp 6056 89
all 6057
imp 6058 89
= 6055 5
imp 6060 89
all 6061
imp 6062 89
imp 123 6063
imp 6059 6064
all 6065
spec 140 5935 943
spec 6066 496 6067
spec 6053 497 6068
* 488 183
+ 6070 1
= 6071 5862
imp 6072 89
all 6073
imp 6074 89
= 5914 6070
imp 6076 89
all 6077
imp 6078 89
* 3052 243
= 5928 6080
imp 6081 89
all 6082
imp 6083 89
+ 6080 1
= 6085 5
imp 6086 89
all 6087
imp 6088 89
imp 6089 5932
imp 6084 6090
* 485 6
spec 6066 6092 6067
spec 6091 496 6093
= 5935 6092
= 5913 1
imp 6096 5932
spec 125 5935 943
spec 6097 6092 6098
= 1 6070
mulS 485 5
law 6101
refl 6092
law 6103
subst 6100 6092 5935 6102 6104
mp 6095 6099 6105
mp 6079 6094 6106
= 3030 488
imp 6108 89
all 6109
imp 6110 89
= 3053 3052
imp 6112 89
all 6113
imp 6114 89
* 3052 5
= 6085 6116
imp 6117 89
all 6118
imp 6119 89
imp 1962 6120
imp 6115 6121
= 5739 5738
imp 6123 89
all 6124
imp 6125 89
* 5738 17
+ 6127 1
* 5738 5
= 6128 6129
imp 6130 89
all 6131
imp 6132 89
imp 123 6133
imp 6126 6134
all 6135
+ 6008 1
= 6137 127
imp 6138 89
all 6139
imp 6140 89
* 6008 17
+ 6142 1
= 6143 163
imp 6144 89
all 6145
imp 6146 89
imp 123 6147
imp 6141 6148
all 6149
all 6150
spec 172 485 943
spec 6151 485 6152
spec 6136 6 6153
spec 6122 1 6154
spec 107 485 943
mp 6111 6155 6156
mp 201 6157 943
mp 6075 6107 6158
mp 6042 6069 6159
= 497 497
spec 6036 17 943
refl 497
law 6163
mp 6161 6162 6164
intro 6165
mp 6038 6160 6166
mp 5918 6033 6167
mp 5872 5912 6168
= 497 494
= 5863 1
imp 6171 5887
spec 125 497 943
spec 6172 494 6173
= 1 5854
refl 494
law 6176
subst 6175 494 487 943 6177
subst 6171 487 494 6178 943
mp 6170 6174 6179
mp 5868 6169 6180
mp 5860 5861 6181
intro 6182
mp 201 6183 1996
intro 6184
dne 6185
intro 6186
intro 6187
intro 6188
gen 6189
gen 6190
gen 6191
gen 6192
gen 6193
gen 6194
mp 507 5852 6195
intro 6196
imp 371 89
spec 225 1 943
spec 224 5 6199
imp 4414 1292
spec 221 5 943
spec 6201 1 6202
mp 215 6203 943
mp 219 6200 6204
spec 5179 1 5180
subst 371 1 5 943 1323
mp 119 6206 6207
mp 123 943 6208
intro 6209
mp 6198 6205 6210
intro 6211
gen 6212
gen 6213
mp 484 6197 6214
intro 6215
= 659 4322
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
= 2405 3328
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
spec 6228 1 943
= 461 459
spec 6218 5 943
+ 142 3035
= 1 6234
refl 459
law 6236
subst 6235 459 461 943 6237
mp 6232 6233 6238
intro 6239
mp 6220 6231 6240
intro 6241
mp 6230 943 6242
intro 6243
gen 6244
mp 464 943 6245
intro 6246
dne 6247
mp 6223 943 6248
intro 6249
gen 6250
mp 467 943 6251
intro 6252
dne 6253
intro 6254
gen 6255
gen 6256
gen 6257
mp 481 6216 6258
intro 6259
= 460 127
imp 6261 89
all 6262
imp 6263 89
+ 127 161
= 460 6265
imp 6266 89
all 6267
imp 6268 89
= 460 161
imp 6270 89
all 6271
imp 6272 89
= 581 4512
imp 6274 89
all 6275
imp 6276 89
= 581 142
imp 6278 89
all 6279
imp 6280 89
imp 6277 6281
imp 4556 6282
= 747 18
imp 6284 89
all 6285
imp 6286 89
= 747 17
imp 6288 89
all 6289
imp 6290 89
imp 6287 6291
imp 4597 6292
all 6293
spec 440 127 943
spec 6294 17 6295
spec 6283 163 6296
= 163 163
spec 6271 5 943
refl 163
law 6300
mp 6298 6299 6301
intro 6302
mp 6273 6297 6303
= 325 442
spec 6267 1 943
= 458 1
= 1 6265
refl 442
law 6309
subst 6308 442 443 943 6310
+ 0 458
= 1 6312
= 6312 1
+ 0 1209
spec 3 1209 943
= 6312 2
* 1 142
= 460 6318
spec 66 127 943
spec 6319 1 6320
refl 443
law 6322
subst 6317 325 1209 6321 6323
subst 6314 6315 1209 6316 6324
subst 6313 443 1209 6325 6323
subst 6307 1209 443 6326 6321
subst 6307 443 442 6311 6327
mp 6305 6306 6328
intro 6329
mp 6269 6304 6330
mp 6264 943 6331
intro 6332
gen 6333
mp 446 943 6334
intro 6335
dne 6336
mp 423 943 6337
intro 6338
gen 6339
mp 449 943 6340
intro 6341
dne 6342
intro 6343
gen 6344
gen 6345
mp 457 6260 6346
intro 6347
= 325 4351
imp 6349 89
all 6350
imp 6351 89
= 460 17
imp 6353 89
all 6354
imp 6355 89
= 460 18
imp 6357 89
all 6358
imp 6359 89
imp 6360 2892
imp 6356 6361
= 581 17
imp 6363 89
all 6364
imp 6365 89
= 581 18
imp 6367 89
all 6368
imp 6369 89
imp 6370 4556
imp 6366 6371
all 6372
spec 435 17 943
spec 6373 1 6374
spec 6362 5 6375
mp 431 6376 943
spec 1805 1 1806
subst 2892 8 13 6378 943
mp 6352 6377 6379
intro 6380
intro 6381
gen 6382
gen 6383
gen 6384
mp 441 6348 6385
intro 6386
= 460 612
imp 6388 89
all 6389
= 581 127
imp 6391 89
all 6392
imp 6393 89
+ 4724 1
= 6395 142
imp 6396 89
all 6397
imp 6398 89
refl 17
law 6400
subst 323 17 0 943 6401
spec 102 142 943
subst 4597 0 17 6402 6403
intro 6404
= 128 0
imp 6406 89
all 6407
imp 6408 89
spec 418 17 943
+ 0 142
= 4455 6411
imp 6412 89
all 6413
imp 6414 89
+ 0 5
= 4926 6416
imp 6417 89
all 6418
imp 6419 89
= 143 0
imp 6421 89
all 6422
imp 6423 89
imp 6420 6424
+ 4525 1
= 6426 18
imp 6427 89
all 6428
imp 6429 89
imp 6430 5106
all 6431
spec 181 17 943
spec 6432 0 6433
spec 6425 127 6434
= 6395 6411
imp 6436 89
all 6437
imp 6438 89
= 4455 4724
imp 6440 89
all 6441
imp 6442 89
+ 487 142
= 4469 6444
imp 6445 89
all 6446
imp 6447 89
+ 6444 1
= 6449 5
imp 6450 89
all 6451
imp 6452 89
imp 6453 4481
imp 6448 6454
+ 0 127
spec 4496 612 4497
spec 6455 6456 6457
= 580 612
= 4454 1
imp 6460 4481
spec 125 580 943
spec 6461 612 6462
= 1 4724
spec 4215 17 4216
refl 612
law 6466
subst 6464 612 580 6465 6467
mp 6459 6463 6468
mp 6443 6458 6469
= 143 6411
imp 6471 89
all 6472
imp 6473 89
= 6449 487
imp 6475 89
all 6476
imp 6477 89
imp 4511 6453
imp 6478 6479
+ 744 487
+ 6481 1
= 6482 17
imp 6483 89
all 6484
imp 6485 89
= 6482 5
imp 6487 89
all 6488
imp 6489 89
imp 123 6490
imp 6486 6491
all 6492
spec 140 612 943
spec 6493 127 6494
spec 6480 6456 6495
mp 6399 6496 943
= 127 6456
imp 3046 4511
spec 125 127 943
spec 6499 6456 6500
= 1 6411
spec 3 127 943
refl 6456
law 6504
subst 6502 6456 127 6503 6505
mp 6498 6501 6506
mp 6474 6497 6507
mp 6439 6470 6508
mp 6415 6435 6509
mp 6409 6410 6510
mp 280 6405 6511
intro 6512
= 3041 142
imp 6514 89
all 6515
imp 6516 89
= 6395 578
imp 6518 89
all 6519
imp 6520 89
= 6449 4877
imp 6522 89
all 6523
imp 6524 89
+ 4877 1
= 6526 5
imp 6527 89
all 6528
imp 6529 89
imp 6530 6453
imp 6525 6531
spec 6493 460 6494
spec 6532 127 6533
= 612 460
= 4724 1
imp 6536 6453
spec 125 612 943
spec 6537 460 6538
= 1 578
refl 460
law 6541
subst 6540 460 612 943 6542
mp 6535 6539 6543
mp 6521 6534 6544
= 5210 142
imp 6546 89
all 6547
imp 6548 89
= 3041 3035
imp 6550 89
all 6551
imp 6552 89
= 6526 3058
imp 6554 89
all 6555
imp 6556 89
+ 3058 1
= 6558 5
imp 6559 89
all 6560
imp 6561 89
imp 6562 6530
imp 6557 6563
+ 3822 1
= 6565 17
imp 6566 89
all 6567
imp 6568 89
= 6565 5
imp 6570 89
all 6571
imp 6572 89
imp 123 6573
imp 6569 6574
all 6575
spec 140 460 943
spec 6576 458 6577
spec 6564 127 6578
= 3876 744
imp 6580 89
all 6581
imp 6582 89
= 6526 745
imp 6584 89
all 6585
imp 6586 89
imp 123 6587
imp 6583 6588
= 4124 2470
imp 6590 89
all 6591
imp 6592 89
+ 3830 1
= 6594 2792
imp 6595 89
all 6596
imp 6597 89
imp 123 6598
imp 6593 6599
all 6600
= 4179 127
imp 6602 89
all 6603
imp 6604 89
+ 3827 1
= 6606 163
imp 6607 89
all 6608
imp 6609 89
imp 123 6610
imp 6605 6611
all 6612
all 6613
spec 172 142 943
spec 6614 142 6615
spec 6601 1 6616
spec 6589 5 6617
spec 107 142 943
mp 4522 6618 6619
mp 219 6620 6204
mp 6553 6579 6621
= 458 127
= 3035 1
imp 6624 6562
spec 125 458 943
spec 6625 127 6626
mp 6623 6627 943
mp 6549 6622 6628
mp 6517 6545 6629
mp 6399 6513 6630
mp 6394 943 6631
intro 6632
= 747 142
imp 6634 89
all 6635
imp 6636 89
spec 6635 1 943
= 4322 4724
+ 1 745
= 6640 4214
= 745 142
imp 6641 6642
+ 1 3830
= 6644 13
= 3830 5
imp 6645 6646
all 6647
spec 46 581 943
spec 6648 127 6649
spec 6643 142 6650
= 746 1
+ 3035 581
+ 3058 745
= 6654 1
* 487 25
* 744 150
= 6657 1
= 6657 747
refl 6656
law 6660
subst 6659 25 5 943 6661
subst 6658 578 4724 943 6662
= 1 6657
* 744 128
+ 3058 747
= 6665 6666
* 2470 8
+ 2792 2794
= 6668 6669
all 6670
spec 74 487 943
spec 6671 17 6672
spec 6667 1 6673
subst 6664 6656 6653 6674 6661
subst 6655 6656 4724 6663 6675
= 746 6640
= 1 3058
refl 3035
law 6679
subst 6678 3035 142 943 6680
refl 4322
law 6682
subst 6677 142 3035 6681 6683
subst 6652 6653 4724 6676 6684
mp 6639 6651 6685
mp 6391 6638 6686
intro 6687
mp 6637 943 6688
intro 6689
gen 6690
mp 122 943 6691
intro 6692
dne 6693
mp 6394 943 6694
intro 6695
mp 215 6633 6696
intro 6697
dne 6698
mp 6394 943 6699
intro 6700
gen 6701
mp 6390 943 6702
intro 6703
dne 6704
mp 6356 943 6705
intro 6706
gen 6707
mp 422 943 6708
intro 6709
dne 6710
intro 6711
intro 6712
gen 6713
gen 6714
gen 6715
mp 436 6387 6716
intro 6717
spec 229 1 943
spec 228 0 6719
mp 417 6720 943
mp 112 6721 5121
intro 6722
gen 6723
mp 419 6718 6724
intro 6725
spec 2131 1 943
subst 343 5 399 943 1034
subst 1069 399 5 6728 1104
mp 404 6727 6729
intro 6730
mp 2133 943 6731
intro 6732
gen 6733
mp 402 943 6734
intro 6735
dne 6736
intro 6737
mp 408 943 6738
spec 1581 1 943
subst 2076 381 5 943 1102
subst 529 381 399 1104 6741
mp 400 6740 6742
intro 6743
mp 1583 943 6744
intro 6745
gen 6746
mp 406 943 6747
intro 6748
dne 6749
intro 6750
mp 409 6739 6751
intro 6752
gen 6753
mp 413 6726 6754
intro 6755
= 8 51
imp 6757 89
all 6758
imp 6759 89
spec 228 51 6719
spec 367 1 943
spec 366 51 6762
mp 390 943 943
intro 6764
intro 6765
mp 392 943 6766
intro 6767
dne 6768
spec 241 51 943
mp 376 6769 6770
mp 380 943 943
intro 6772
intro 6773
mp 388 6771 6774
intro 6775
dne 6776
mp 380 6763 6777
mp 6760 6761 6778
mp 235 6779 5126
intro 6780
intro 6781
gen 6782
gen 6783
mp 398 6756 6784
intro 6785
+ 1808 1
= 6787 1052
imp 6788 89
all 6789
imp 6790 89
= 4926 18
imp 6792 89
all 6793
imp 6794 89
imp 6795 4444
all 6796
spec 181 5 943
spec 6797 1 6798
spec 179 51 6799
= 184 1052
imp 6801 89
all 6802
imp 6803 89
= 6787 183
imp 6805 89
all 6806
imp 6807 89
+ 127 51
+ 6809 1
= 6810 243
imp 6811 89
all 6812
imp 6813 89
= 6810 5
imp 6815 89
all 6816
imp 6817 89
imp 1962 6818
imp 6814 6819
+ 142 51
+ 6821 1
= 6822 17
imp 6823 89
all 6824
imp 6825 89
= 6822 5
imp 6827 89
all 6828
imp 6829 89
imp 123 6830
imp 6826 6831
all 6832
spec 140 1052 943
spec 6833 6 6834
spec 6820 1050 6835
= 1052 6
imp 1810 6818
spec 125 1052 943
spec 6838 6 6839
= 1 183
refl 6
law 6842
subst 6841 6 1091 1827 6843
subst 1810 1091 6 6844 1807
mp 6837 6840 6845
mp 6808 6836 6846
= 7 1052
imp 6848 89
all 6849
imp 6850 89
imp 201 1962
imp 5645 6852
spec 4299 208 4300
spec 6853 1050 6854
mp 188 6855 943
= 208 1050
= 6 1
imp 6858 201
spec 125 208 943
spec 6859 1050 6860
= 1 1052
refl 1050
law 6863
subst 6862 1050 231 1056 6864
= 1052 1
s 994
= 1812 208
add0 1
law 6869
refl 6867
law 6871
subst 6868 994 1 6870 6872
addS 1 0
law 6874
subst 6866 6867 208 6873 6875
subst 6862 1050 208 6876 6864
subst 6858 1050 231 1056 6877
subst 6858 231 1050 6865 6878
mp 6857 6861 6879
mp 6851 6856 6880
mp 6804 6847 6881
mp 6791 6800 6882
intro 6883
gen 6884
gen 6885
mp 368 6786 6886
intro 6887
= 266 142
imp 6889 89
imp 265 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 235 6898
spec 278 5 943
spec 6899 1 6900
mp 235 6901 5126
imp 337 89
all 6903
imp 6904 89
imp 5305 89
all 6906
imp 6907 89
spec 6906 1 943
imp 296 5305
imp 527 5331
all 6911
imp 5425 5358
all 6913
all 6914
spec 341 127 943
spec 6915 17 6916
spec 6912 5 6917
spec 6910 1 6918
mp 270 6919 943
mp 337 6909 6920
intro 6921
mp 6908 943 6922
intro 6923
gen 6924
mp 272 943 6925
intro 6926
dne 6927
mp 6905 943 6928
intro 6929
gen 6930
mp 275 6902 6931
intro 6932
dne 6933
mp 363 943 6934
intro 6935
= 5 5
imp 206 6937
+ 59 17
= 6939 17
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 201 6944
imp 6945 89
imp 235 6946
imp 6947 89
imp 6938 6948
imp 6949 89
spec 361 5 943
intro 1034
mp 6938 943 6952
spec 2200 1 2201
mp 235 6954 943
mp 2198 6955 1332
intro 6956
dne 6957
intro 6958
mp 6947 6953 6959
intro 6960
mp 6950 6951 6961
intro 6962
mp 363 943 6963
intro 6964
mp 207 6936 6965
intro 6966
dne 6967
gen 6968
gen 6969
mp 365 6888 6970
intro 6971
spec 2200 17 2201
= 231 183
imp 6974 89
all 6975
imp 6976 89
imp 201 235
imp 6977 6978
spec 2510 208 2511
spec 6979 17 6980
spec 2518 1 2519
mp 112 6982 5121
mp 241 6981 6983
mp 265 943 943
intro 6985
intro 6986
mp 269 943 6987
intro 6988
dne 6989
mp 265 6984 6990
mp 286 6973 6991
mp 3247 6992 6402
intro 6993
dne 6994
intro 6995
mp 324 943 6996
mp 265 943 6990
spec 328 5 943
mp 269 943 5440
intro 7000
dne 7001
mp 267 6999 7002
intro 7003
mp 330 6998 7004
intro 7005
intro 7006
mp 334 6997 7007
intro 7008
intro 7009
gen 7010
gen 7011
gen 7012
gen 7013
mp 342 6972 7014
intro 7015
imp 5244 89
imp 527 89
all 7018
imp 7019 89
imp 2647 7020
imp 7021 89
imp 2643 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
spec 7025 5 943
imp 296 5415
imp 527 5319
all 7030
imp 5425 5345
all 7032
all 7033
spec 307 127 943
spec 7034 17 7035
spec 7031 5 7036
spec 7029 1 7037
mp 270 7038 943
mp 303 7028 7039
intro 7040
mp 7027 943 7041
intro 7042
gen 7043
mp 272 943 7044
intro 7045
dne 7046
mp 7017 943 7047
intro 7048
gen 7049
mp 275 6902 7050
intro 7051
dne 7052
mp 320 943 7053
intro 7054
imp 206 2921
+ 2976 1
= 7057 17
imp 7058 89
imp 348 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 235 7064
imp 7065 89
imp 7056 7066
imp 7067 89
spec 318 0 943
mp 7056 943 2973
mp 7065 7070 6959
intro 7071
mp 7068 7069 7072
intro 7073
mp 320 943 7074
intro 7075
mp 207 7055 7076
intro 7077
dne 7078
gen 7079
gen 7080
mp 322 7016 7081
intro 7082
mp 282 943 6996
spec 297 1 943
mp 270 7085 943
intro 7086
intro 7087
mp 300 7084 7088
intro 7089
intro 7090
gen 7091
gen 7092
gen 7093
gen 7094
mp 308 7083 7095
intro 7096
spec 236 1 943
mp 235 7098 943
imp 5238 89
all 7100
imp 7101 89
imp 5250 89
all 7103
imp 7104 89
subst 343 5 208 943 1034
= 7 183
imp 7107 89
all 7108
imp 7109 89
+ 5665 5
= 7111 142
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7110 7116
imp 7117 89
imp 7118 89
all 7119
spec 260 1 943
spec 259 17 7121
= 7 485
imp 7123 89
all 7124
imp 7125 89
+ 5676 1
= 7127 487
imp 7128 89
imp 7126 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
= 7 488
imp 7138 89
all 7139
imp 7140 89
+ 493 1
= 7142 744
imp 7143 89
imp 7141 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
spec 7150 1 943
= 184 243
imp 7154 89
all 7155
imp 7156 89
imp 7157 7113
imp 7158 89
spec 7132 5 943
mp 7157 943 943
mp 7112 7161 943
intro 7162
mp 7159 7160 7163
intro 7164
mp 7134 7153 7165
intro 7166
mp 7152 943 7167
intro 7168
gen 7169
mp 7114 943 7170
intro 7171
dne 7172
intro 7173
mp 7115 943 943
intro 7175
intro 7176
mp 7117 943 7177
intro 7178
dne 7179
mp 7115 7174 7180
intro 7181
mp 7110 943 943
intro 7183
intro 7184
mp 7117 943 7185
intro 7186
dne 7187
mp 7110 7182 7188
intro 7189
mp 7118 7190 943
mp 7137 943 7191
intro 7192
gen 7193
mp 7120 7122 7194
intro 7195
dne 7196
subst 7105 208 5 7106 7197
mp 7102 943 7198
intro 7199
gen 7200
mp 211 7099 7201
intro 7202
dne 7203
intro 7204
gen 7205
gen 7206
mp 279 7097 7207
intro 7208
= 249 183
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 247 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 259 7219
all 7220
= 7111 0
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7110 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
ind 259
+ 58 0
= 7233 0
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 241 7238
imp 7239 89
spec 7229 0 943
spec 241 1 943
mp 241 943 7242
* 208 0
+ 7244 0
= 7245 0
spec 7235 0 943
* 6 0
+ 7248 0
= 7249 1
mul0 208
law 7251
add0 7244
law 7253
subst 7250 7244 0 7252 7254
mp 7246 7247 7255
intro 7256
mp 7237 7243 7257
intro 7258
mp 7240 7241 7259
intro 7260
mp 7231 7232 7261
+ 496 5
= 7263 243
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7126 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
mp 253 943 943
intro 7274
intro 7275
mp 255 943 7276
intro 7277
dne 7278
* 488 1
+ 7280 5
= 7281 485
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7141 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
= 6 243
imp 7292 89
s 183
+ 7294 1
= 7295 485
imp 7296 89
all 7297
imp 7298 89
+ 496 183
= 7300 243
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7299 7305
imp 7306 89
spec 7289 6 943
= 184 485
imp 7309 89
all 7310
imp 7311 89
imp 1804 89
s 243
+ 7314 1
= 7315 5
imp 7316 89
all 7317
imp 7318 89
imp 7313 7319
imp 1962 7320
spec 225 6 943
spec 7321 243 7322
mp 7312 7323 943
mp 7293 7324 943
mp 7299 943 7325
+ 248 6
= 7327 183
spec 7302 1 943
+ 493 183
= 7330 1
s 249
+ 493 17
s 7333
= 7334 208
refl 7332
law 7336
subst 7335 249 17 943 7337
addS 248 5
law 7339
subst 7331 7332 183 7338 7340
mp 7328 7329 7341
intro 7342
mp 7304 7326 7343
intro 7344
mp 7307 7308 7345
intro 7346
mp 7291 943 7347
intro 7348
+ 496 0
= 7350 243
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 2501 7355
imp 7356 89
spec 7289 0 943
spec 241 127 943
mp 2501 943 7359
* 243 208
+ 7361 0
= 7362 183
spec 7352 208 943
+ 6092 0
= 7365 1
+ 248 243
= 5935 1
+ 64 1
+ 64 183
= 7369 7370
= 1 485
subst 6841 6 243 943 6843
refl 243
law 7374
subst 7372 243 6 7373 7375
+ 58 6
refl 7377
law 7378
subst 7371 6 243 7376 7379
subst 7368 7327 183 7341 7380
mulS 243 1
law 7382
add0 7361
law 7384
subst 7366 7361 7367 7383 7385
subst 7366 7367 183 7381 7386
mp 7363 7364 7387
intro 7388
mp 7354 7360 7389
intro 7390
mp 7357 7358 7391
intro 7392
mp 7291 943 7393
intro 7394
mp 7293 7349 7395
intro 7396
dne 7397
mp 7291 943 7398
intro 7399
gen 7400
mp 252 7279 7401
intro 7402
dne 7403
intro 7404
mp 247 943 943
intro 7406
intro 7407
mp 255 943 7408
intro 7409
dne 7410
mp 247 7405 7411
mp 7273 943 7412
intro 7413
gen 7414
mp 258 943 7415
intro 7416
dne 7417
intro 7418
gen 7419
mp 7221 7262 7420
gen 7421
mp 261 7209 7422
intro 7423
gen 6983
mp 242 7424 7425
intro 7426
spec 213 1 943
mp 207 7428 6957
intro 7429
gen 7430
mp 237 7427 7431
intro 7432
spec 4299 1 4300
spec 4353 5 7434
imp 530 1962
imp 136 7436
spec 225 5 943
spec 7437 1 7438
mp 123 7439 943
mp 202 7440 943
mp 201 7435 7441
mp 219 7442 943
mp 4378 4379 7443
intro 7444
dne 7445
intro 7446
intro 7447
gen 7448
gen 7449
mp 230 7433 7450
intro 7451
mp 207 7428 943
= 486 127
imp 7454 89
all 7455
imp 7456 89
spec 7455 1 943
+ 485 5
= 7459 1
= 1 148
refl 150
law 7462
subst 7461 150 17 943 7463
subst 323 17 150 7464 6401
= 7459 143
+ 51 3921
+ 127 208
+ 142 6
= 1 7469
= 7469 1
+ 127 231
+ 142 1091
= 7473 1
+ 51 128
+ 51 4512
= 7476 231
spec 4215 1 4216
refl 7475
law 7479
subst 7477 128 3921 7478 7480
+ 142 231
+ 51 143
= 7482 7483
+ 487 8
+ 5 3864
= 7485 7486
all 7487
spec 34 127 943
spec 7488 51 7489
spec 7484 1 7490
subst 7474 7475 7467 7481 7491
= 7469 143
refl 7468
law 7494
subst 7493 208 231 6878 7495
subst 7471 7472 7467 7492 7496
subst 7470 7468 7467 7497 7495
+ 51 127
+ 7499 1
+ 51 142
+ 7501 5
= 7502 1
+ 7501 1
= 7504 7483
spec 1745 127 1746
spec 7505 1 7506
subst 7503 7475 7467 7481 7507
= 7459 13
= 485 1
spec 4215 51 4216
= 1 6821
= 6821 1
s 3714
s 4765
= 7515 208
refl 7514
law 7517
subst 7516 3714 127 3716 7518
addS 127 0
law 7520
subst 7513 7514 243 7519 7521
refl 6809
law 7523
subst 7512 6809 243 7522 7524
subst 7510 6809 7499 7511 7525
refl 508
law 7527
subst 7509 243 7499 7526 7528
subst 7460 7500 7467 7508 7529
subst 7460 7467 7468 7498 7530
subst 7466 208 5 7106 7531
subst 7460 150 17 7465 7532
mp 2364 7458 7533
intro 7534
mp 7457 943 7535
intro 7536
gen 7537
mp 211 7453 7538
intro 7539
dne 7540
mp 2367 943 7541
intro 7542
= 127 128
subst 7544 0 1 1332 4643
subst 4630 25 5 943 7545
mp 37 943 7546
intro 7547
dne 7548
mp 2367 943 7549
intro 7550
mp 207 7543 7551
intro 7552
dne 7553
mp 2367 943 7554
intro 7555
gen 7556
mp 122 943 7557
intro 7558
dne 7559
intro 7560
intro 7561
gen 7562
gen 7563
mp 226 7452 7564
intro 7565
imp 201 89
= 8 183
imp 7568 89
all 7569
imp 7570 89
imp 7567 7571
all 7572
imp 221 7573
all 7574
imp 112 89
imp 7576 417
all 7577
ind 221
mp 112 943 5121
intro 7580
dne 7581
intro 7582
gen 7583
mp 7578 7579 7584
= 25 243
imp 7586 89
all 7587
imp 7588 89
= 8 485
imp 7590 89
all 7591
imp 7592 89
spec 190 1 943
spec 189 17 7594
imp 4290 89
imp 7596 5654
spec 7597 1 943
imp 4290 5613
spec 190 17 943
spec 7599 1 7600
mp 136 7601 943
subst 2505 208 5 7106 7602
mp 2367 943 7603
intro 7604
mp 4414 7598 7605
mp 1292 7595 7606
subst 7593 208 5 7106 7607
mp 7589 943 7608
intro 7609
gen 7610
mp 211 7453 7611
intro 7612
dne 7613
mp 7571 943 7614
intro 7615
= 8 243
imp 7617 89
all 7618
imp 7619 89
spec 112 6 943
subst 7620 0 1 1332 7621
mp 7571 943 7622
intro 7623
mp 207 7616 7624
intro 7625
dne 7626
intro 7627
gen 7628
intro 7629
gen 7630
mp 7575 7585 7631
mp 222 7566 7632
intro 7633
= 208 0
imp 7635 89
= 6 208
imp 7637 89
all 7638
imp 7639 89
imp 7636 7640
imp 213 7641
all 7642
imp 2921 89
= 0 208
imp 7645 89
all 7646
imp 7647 89
imp 7644 7648
ind 213
mp 2921 943 2972
intro 7651
dne 7652
intro 7653
mp 7649 7650 7654
= 208 208
spec 7638 1 943
refl 208
law 7658
mp 7656 7657 7659
intro 7660
intro 7661
intro 7662
gen 7663
mp 7643 7655 7664
mp 214 7634 7665
intro 7666
mp 201 7435 943
spec 125 1 943
spec 124 5 7669
mp 371 7670 3686
mp 219 7668 7671
mp 4378 4379 7672
intro 7673
intro 7674
gen 7675
gen 7676
mp 205 7667 7677
intro 7678
nz 1
law 7680
+ 5 208
= 7682 1811
+ 1 6
= 7684 994
= 6 0
imp 7685 7686
+ 1 183
= 7688 13
= 183 5
imp 7689 7690
all 7691
spec 46 208 943
spec 7692 0 7693
spec 7687 5 7694
+ 17 6
= 7696 1
+ 183 5
= 7698 1
subst 7699 5 1811 4736 943
+ 51 13
= 1 7698
+ 1717 5
= 7703 1
+ 51 18
= 7705 231
refl 1045
law 7707
subst 7706 8 13 6378 7708
spec 1742 1 1747
subst 7704 1045 7701 7709 7710
= 7698 13
refl 7
law 7713
subst 7712 6 1091 1827 7714
subst 7699 1743 7701 7711 7715
subst 7702 7 7701 7716 7714
+ 17 1091
= 7718 1
spec 1730 1 1736
subst 7719 1045 7701 7709 7720
= 7696 25
refl 7682
law 7723
subst 7722 208 231 6878 7724
subst 7697 1044 7701 7721 7725
subst 7697 7701 7 7717 7726
subst 7697 7 1811 7700 7727
mp 7683 7695 7728
mp 7635 7681 7729
mp 89 943 7730
intro 7731
gen 7732
mp 194 943 7733
intro 7734
dne 7735
intro 7736
gen 7737
mp 197 7679 7738
intro 7739
spec 5643 1 943
+ 243 5
= 7742 208
subst 343 5 25 4616 1034
= 7742 1
+ 51 42
s 25
s 150
= 1 7748
= 7748 1
+ 42 51
+ 639 51
= 7752 1
+ 1 1717
spec 1046 17 1048
+ 1 1808
+ 5 6809
= 7757 8
spec 3922 51 3923
refl 7756
law 7760
subst 7758 1808 1717 7759 7761
= 4380 1732
spec 22 17 1063
spec 7763 51 7764
subst 7753 7756 7754 7762 7765
subst 7753 7754 7746 7755 7766
s 42
= 1 7752
+ 42 0
s 7770
+ 639 0
s 7772
= 7773 208
add0 42
law 7775
refl 7771
law 7777
subst 7774 7770 42 7776 7778
addS 42 0
law 7780
subst 7753 7771 7768 7779 7781
refl 7751
law 7783
subst 7769 7751 7768 7782 7784
= 7748 208
refl 7747
law 7787
subst 7786 25 42 3924 7788
subst 7750 7768 7751 7785 7789
subst 7750 7751 7746 7767 7790
subst 7749 7747 7746 7791 7788
+ 7499 5
= 7793 1
+ 51 150
= 7795 231
refl 1729
law 7797
subst 7796 25 42 3924 7798
= 7500 7475
spec 1745 17 1746
spec 7800 1 7801
subst 7794 1729 7746 7799 7802
= 7742 13
= 243 1
= 1 6809
= 6809 1
= 7514 208
refl 1814
law 7809
subst 7808 1813 17 3706 7810
addS 17 0
law 7812
subst 7807 1814 183 7811 7813
refl 1808
law 7815
subst 7806 1808 183 7814 7816
subst 7805 1808 1717 7759 7817
refl 184
law 7819
subst 7804 183 1717 7818 7820
subst 7745 1741 7746 7803 7821
subst 7745 7746 7747 7792 7822
subst 7743 25 5 7744 7823
mp 185 7741 7824
intro 7825
mp 5645 943 7826
intro 7827
gen 7828
mp 122 943 7829
intro 7830
dne 7831
intro 7832
gen 7833
gen 7834
mp 191 7740 7835
intro 7836
spec 145 1 943
+ 128 5
= 7839 18
= 4926 128
= 4512 127
imp 7841 7842
= 4524 8
= 4523 5
imp 7844 7845
all 7846
spec 40 128 943
spec 7847 17 7848
spec 7843 5 7849
+ 4512 17
= 7851 1
+ 1 639
+ 148 5
= 1 7854
= 7854 1
+ 577 5
= 7857 1
+ 5 3921
spec 1734 1 1735
spec 32 127 7860
+ 17 4512
= 7862 25
refl 1732
law 7864
subst 7863 128 3921 7478 7865
+ 17 143
= 4389 7867
spec 1858 127 1859
spec 7868 1 7869
subst 7858 1732 7859 7866 7870
subst 7858 7859 7853 7861 7871
= 7854 13
refl 174
law 7874
subst 7873 150 639 4217 7875
subst 7856 4380 7853 7872 7876
subst 7855 174 7853 7877 7875
+ 3921 5
+ 4264 17
= 7880 1
+ 1 150
+ 5 148
= 7883 8
refl 7882
law 7885
subst 7884 150 639 4217 7886
+ 4264 1
= 7888 4909
spec 22 127 1063
spec 7889 5 7890
subst 7881 7882 7853 7887 7891
= 7851 42
refl 7839
law 7894
subst 7893 128 3921 7478 7895
subst 7852 7879 7853 7892 7896
subst 7852 7853 174 7878 7897
subst 7852 174 18 943 7898
mp 7840 7850 7899
mp 129 7838 7900
intro 7901
mp 147 943 7902
intro 7903
gen 7904
mp 177 943 7905
intro 7906
dne 7907
intro 7908
gen 7909
gen 7910
gen 7911
mp 182 7837 7912
intro 7913
* 487 127
+ 7915 1
= 7916 161
imp 7917 89
all 7918
imp 7919 89
* 744 142
+ 7921 1
= 7922 7915
imp 7923 89
all 7924
imp 7925 89
* 5 127
+ 7927 460
+ 7915 7928
= 7929 161
spec 7924 7928 943
* 17 142
+ 7932 64
+ 7921 7933
= 7934 1209
= 1 4537
refl 4525
law 7937
subst 7936 4525 142 943 7938
subst 1512 142 4525 7939 5773
* 4537 5
+ 7932 7941
+ 7921 7942
* 4537 1
= 7943 7944
= 1 4512
refl 128
law 7947
subst 7946 128 17 943 7948
subst 323 17 128 7949 6401
= 7943 1
* 127 487
+ 7927 7952
+ 4893 7953
+ 64 7954
* 4525 128
* 4537 4512
= 1 7957
= 7957 1
* 4271 3921
+ 17 744
* 7961 4264
= 7962 1
+ 64 7927
+ 4893 7952
+ 7964 7965
+ 1207 7932
* 142 744
+ 4899 7968
+ 7967 7969
= 7970 1
+ 7927 7965
+ 64 7972
+ 7932 7969
+ 1207 7974
+ 1207 1
= 7975 7976
+ 7932 4904
+ 7932 1
+ 4899 7979
= 7978 7980
+ 7952 8
+ 7952 1
+ 5 7983
= 7982 7984
all 7985
spec 34 7927 943
spec 7986 4893 7987
spec 7981 7952 7988
refl 7973
law 7990
subst 7977 7972 7954 7989 7991
+ 7967 1
+ 1207 7979
= 7993 7994
* 17 127
+ 7996 5
+ 7997 1
+ 7996 8
= 7998 7999
all 8000
spec 23 64 943
spec 8001 7927 8002
spec 7995 7965 8003
subst 7971 7973 7955 7992 8004
* 5 3921
* 487 3921
+ 8006 8007
* 17 4264
* 744 4264
+ 8009 8010
= 8011 1
+ 7964 8007
+ 7967 8010
= 8014 7993
= 8010 1
+ 581 7915
+ 745 7921
= 8018 1
+ 4893 7915
+ 4899 7921
= 8021 4904
spec 4936 127 4937
refl 8020
law 8024
subst 8022 7915 7952 8023 8025
+ 1 7921
= 8018 8027
refl 8017
law 8029
subst 8028 581 4893 4938 8030
subst 8019 8020 7965 8026 8031
* 744 8
+ 745 747
= 8033 8034
spec 6671 1 6672
spec 8035 127 8036
subst 8016 8017 7965 8032 8037
refl 8013
law 8039
subst 8015 8007 7965 8038 8040
+ 1 8010
= 8011 8042
= 8009 1
+ 59 7927
+ 69 7932
+ 1 7932
= 8046 8047
= 70 1247
spec 66 5 943
spec 8049 1 8050
refl 8045
law 8052
subst 8048 59 64 8051 8053
* 127 8
+ 163 325
= 8055 8056
all 8057
spec 74 5 943
spec 8058 1 8059
spec 72 127 8060
subst 8044 8045 7964 8054 8061
refl 8008
law 8063
subst 8043 8006 7964 8062 8064
subst 8012 8013 7966 8041 8065
* 7961 1
+ 70 747
= 8067 8068
* 150 1
+ 325 59
= 8070 8071
all 8072
spec 80 5 943
spec 8073 487 8074
spec 8069 3921 8075
subst 7963 8008 7966 8066 8076
subst 7963 7966 7955 8005 8077
* 4271 128
* 7961 4512
= 8080 8067
refl 8079
law 8082
subst 8081 128 3921 7478 8083
* 1 4512
= 7957 8085
spec 3994 5 3995
refl 7956
law 8088
subst 8086 4525 4271 8087 8089
subst 7959 8079 7960 8084 8090
subst 7959 7960 7955 8078 8091
subst 7958 7956 7955 8092 8089
+ 4893 7927
+ 64 8094
+ 7952 8095
+ 4899 7932
+ 1207 8097
+ 7968 8098
= 8099 1
+ 7952 8094
+ 64 8101
+ 7968 8097
+ 1207 8103
= 8104 7976
= 8103 1
+ 7952 7927
+ 4893 8107
+ 7968 7932
+ 4899 8109
= 8110 4904
+ 7968 1
+ 1 7968
= 8112 8113
spec 15 7952 943
spec 8114 7927 8115
refl 8108
law 8117
subst 8111 8107 7953 8116 8118
+ 7968 4904
+ 4899 8112
= 8120 8121
* 487 2470
+ 8123 8
+ 8123 1
+ 5 8125
= 8124 8126
all 8127
spec 34 7952 943
spec 8128 4893 8129
spec 8122 7927 8130
subst 8106 8108 7954 8119 8131
refl 8102
law 8133
subst 8105 8101 7954 8132 8134
+ 7968 7976
+ 1207 8112
= 8136 8137
spec 8128 64 8129
spec 8138 8094 8139
subst 8100 8102 7955 8135 8140
* 4525 1
+ 7927 8142
+ 7952 8143
+ 7968 7942
= 8145 8112
= 7942 1
+ 64 4893
+ 7927 8148
+ 1207 4899
+ 7932 8150
= 8151 1
+ 7927 4893
+ 64 8153
+ 7932 4899
+ 1207 8155
= 8156 7976
= 7979 8047
spec 15 7927 943
spec 8158 4893 8159
refl 8154
law 8161
subst 8157 8153 8094 8160 8162
+ 7932 7976
= 8164 7994
spec 7986 64 7987
spec 8165 4893 8166
subst 8152 8154 8095 8163 8167
= 7942 7979
= 7941 1
* 4271 1
* 7961 5
= 8172 1
+ 59 581
+ 69 745
= 8175 1
+ 64 581
+ 1207 745
= 8178 7976
refl 8177
law 8180
subst 8179 581 4893 4938 8181
= 8175 6640
refl 8174
law 8184
subst 8183 59 64 8051 8185
subst 8176 8177 8148 8182 8186
spec 8069 1 8075
subst 8173 8174 8148 8187 8188
= 7941 64
refl 8142
law 8191
subst 8190 4525 4271 8087 8192
subst 8170 8171 8148 8189 8193
refl 8143
law 8195
subst 8169 8142 8148 8194 8196
subst 8147 8149 8095 8168 8197
refl 8144
law 8199
subst 8146 8143 8095 8198 8200
+ 1 7942
= 7943 8202
+ 7915 8143
refl 8204
law 8205
subst 8203 7915 7952 8023 8206
subst 7951 8144 8096 8201 8207
subst 7951 8096 7955 8141 8208
subst 7951 7955 7956 8093 8209
subst 7945 128 17 7950 8210
subst 7935 4525 142 7940 8211
mp 7930 7931 8212
intro 8213
mp 7926 943 8214
intro 8215
gen 8216
mp 131 943 8217
intro 8218
dne 8219
mp 7920 943 8220
intro 8221
gen 8222
mp 146 943 8223
intro 8224
dne 8225
intro 8226
intro 8227
gen 8228
gen 8229
gen 8230
gen 8231
mp 173 7914 8232
intro 8233
+ 487 127
+ 8235 1
= 8236 148
imp 8237 89
all 8238
imp 8239 89
+ 744 142
+ 8241 1
= 8242 8235
imp 8243 89
all 8244
imp 8245 89
+ 8235 8
= 8247 148
spec 8244 8 943
+ 8241 18
= 8250 3921
= 8250 4538
= 8250 1
+ 5 4857
+ 1 8254
+ 4525 128
+ 4537 4512
= 1 8257
= 8257 1
+ 4271 3921
+ 7961 4264
= 8261 1
+ 1 4857
+ 5 8263
spec 32 4857 7860
+ 487 3921
+ 5 8266
+ 744 4264
+ 17 8268
= 8269 25
= 8268 1
+ 1 8235
+ 5 8241
= 8273 8
spec 3994 127 3995
refl 8272
law 8276
subst 8274 8235 4857 8275 8277
+ 2470 8
+ 5 4124
= 8279 8280
all 8281
spec 34 487 943
spec 8282 1 8283
spec 3878 127 8284
subst 8271 8272 8263 8278 8285
refl 8267
law 8287
subst 8270 8266 8263 8286 8288
+ 7961 1
+ 17 3876
= 8290 8291
spec 1858 487 1859
spec 8292 3921 8293
subst 8262 8267 8264 8289 8294
subst 8262 8264 8255 8265 8295
+ 4271 128
+ 7961 4512
= 8298 8290
refl 8297
law 8300
subst 8299 128 3921 7478 8301
+ 1 4512
= 8257 8303
refl 8256
law 8305
subst 8304 4525 4271 8087 8306
subst 8259 8297 8260 8302 8307
subst 8259 8260 8255 8296 8308
subst 8258 8256 8255 8309 8306
+ 4857 13
+ 4867 4351
= 8312 1
+ 1 4271
+ 127 8314
+ 5 7961
+ 142 8316
= 8317 1
+ 127 4271
+ 1 8319
+ 142 7961
+ 5 8321
= 8322 8
+ 142 25
= 8324 7867
spec 7488 5 7489
spec 8325 487 8326
refl 8320
law 8328
subst 8323 8319 8254 8327 8329
spec 7488 1 7489
spec 4910 4271 8331
subst 8318 8320 8255 8330 8332
+ 487 13
+ 127 8334
+ 744 4351
+ 142 8336
= 8337 143
= 8336 1
+ 1 4525
+ 5 4537
= 8341 8
refl 8340
law 8343
subst 8342 4525 4271 8087 8344
spec 3878 5 8284
subst 8339 8340 8314 8345 8346
refl 8335
law 8348
subst 8338 8334 8314 8347 8349
+ 4867 1
+ 142 3876
= 8351 8352
= 6426 7485
all 8354
spec 23 127 943
spec 8355 487 8356
spec 8353 13 8357
subst 8313 8335 8315 8350 8358
subst 8313 8315 8255 8333 8359
+ 4857 8
+ 4867 18
= 8362 8351
refl 8361
law 8364
subst 8363 8 13 6378 8365
+ 1 18
= 8250 8367
refl 8247
law 8369
subst 8368 8235 4857 8275 8370
subst 8253 8361 8311 8366 8371
subst 8253 8311 8255 8360 8372
subst 8253 8255 8256 8310 8373
subst 8252 128 17 7950 8374
subst 8251 4525 142 7940 8375
mp 8248 8249 8376
intro 8377
mp 8246 943 8378
intro 8379
gen 8380
mp 131 943 8381
intro 8382
dne 8383
mp 8240 943 8384
intro 8385
gen 8386
mp 146 943 8387
intro 8388
dne 8389
intro 8390
intro 8391
gen 8392
gen 8393
gen 8394
gen 8395
mp 160 8234 8396
intro 8397
= 4908 17
spec 5207 8 943
+ 487 18
= 8401 1
= 8401 13
= 1 4523
refl 4512
law 8405
subst 8404 4512 127 943 8406
refl 127
law 8408
subst 1484 127 4512 8407 8409
+ 1 4264
+ 4523 5
= 1 8412
= 8412 1
+ 4401 5
= 8415 1
+ 5 4214
spec 32 142 7860
+ 17 4525
= 8419 25
spec 3866 1 3867
refl 4909
law 8422
subst 8420 143 4214 8421 8423
+ 17 3864
= 4402 8425
spec 1858 142 1859
spec 8426 1 8427
subst 8416 4909 8417 8424 8428
subst 8416 8417 8411 8418 8429
= 8412 13
spec 3866 5 3867
refl 4926
law 8433
subst 8431 4512 4264 8432 8434
subst 8414 7888 8411 8430 8435
subst 8413 4926 8411 8436 8434
+ 142 13
+ 487 4351
= 8439 1
+ 5 4523
= 8441 8
refl 8303
law 8443
subst 8442 4512 4264 8432 8444
spec 3879 1 3880
spec 7487 5 8446
subst 8440 8303 8411 8445 8447
= 8401 3864
refl 4908
law 8450
subst 8449 8 13 6378 8451
subst 8402 8438 8411 8448 8452
subst 8402 8411 4926 8437 8453
subst 8403 4512 127 8410 8454
subst 8402 128 17 7950 8455
mp 8399 8400 8456
intro 8457
mp 5209 943 8458
intro 8459
gen 8460
mp 131 943 8461
intro 8462
dne 8463
mp 4444 943 8464
intro 8465
gen 8466
mp 131 943 8467
intro 8468
dne 8469
intro 8470
intro 8471
gen 8472
gen 8473
gen 8474
mp 141 8398 8475
intro 8476
= 1811 1
spec 121 0 943
= 1813 1
subst 8480 5 1 943 1817
mp 8478 8479 8481
intro 8482
intro 8483
gen 8484
gen 8485
mp 126 8477 8486
intro 8487
= 1050 208
spec 115 51 943
= 1 6
subst 8491 208 231 6878 7659
subst 6866 231 208 8492 1056
mp 8489 8490 8493
intro 8494
gen 8495
mp 118 8488 8496
intro 8497
spec 110 1 943
mp 3 8499 5448
intro 8500
gen 8501
mp 113 8498 8502
intro 8503
= 994 1
spec 105 0 943
mp 8505 8506 6870
intro 8507
gen 8508
mp 108 8504 8509
intro 8510
* 1 0
= 8512 0
spec 100 0 943
mul0 1
law 8515
mp 8513 8514 8516
intro 8517
gen 8518
mp 103 8511 8519
intro 8520
spec 95 1 943
mp 56 8522 1080
intro 8523
gen 8524
mp 98 8521 8525
intro 8526
spec 90 51 943
mp 53 8528 1122
intro 8529
gen 8530
mp 93 8527 8531
intro 8532
* 69 208
* 5 208
* 17 8535
= 8534 8536
imp 84 8537
all 8538
* 59 0
* 5 8512
= 8540 8541
ind 84
* 69 0
= 8544 1
= 2980 70
= 1 2976
refl 8512
law 8548
subst 8547 8512 0 8516 8549
refl 2976
law 8551
subst 8546 0 8512 8550 8552
= 1 2980
subst 8554 2976 0 2988 8552
subst 2198 2976 8541 8553 8555
mul0 59
law 8557
subst 8545 0 8541 8556 8558
mp 8542 8543 8559
* 291 6
= 8561 1
+ 82 69
* 291 5
+ 8564 291
= 8565 1
+ 83 69
* 127 69
+ 8568 291
= 8569 1
+ 59 5
* 17 8571
+ 69 17
* 127 8573
= 8574 325
* 17 6
= 1 8576
mulS 5 1
law 8578
refl 8535
law 8580
subst 8577 8535 8571 8579 8581
refl 8572
law 8583
subst 8575 8571 8535 8582 8584
= 1 8574
* 127 266
+ 8568 325
= 8587 8588
* 142 8
+ 458 460
= 8590 8591
all 8592
spec 74 17 943
spec 8593 59 8594
spec 8589 5 8595
subst 8586 8572 8567 8596 8584
subst 8570 8572 8536 8585 8597
+ 1 291
= 8565 8599
refl 8563
law 8601
subst 8600 82 83 943 8602
subst 8566 8567 8536 8598 8603
mulS 69 1
law 8605
subst 8562 8563 8536 8604 8606
intro 8607
gen 8608
mp 8539 8560 8609
gen 8610
gen 8611
mp 87 8533 8612
intro 8613
* 612 5
= 8615 1
* 1 18
* 5 612
= 8618 1
+ 1247 64
+ 7927 1207
= 8621 1
+ 70 64
+ 163 1207
= 8624 5084
spec 66 1 943
spec 65 5 8626
refl 8623
law 8628
subst 8625 64 59 8627 8629
+ 1 1207
= 8621 8631
spec 65 17 8626
refl 8620
law 8634
subst 8632 1247 70 8633 8635
subst 8622 8623 77 8630 8636
* 5 128
+ 7927 59
= 8638 8639
spec 73 17 1135
spec 8640 5 8641
subst 8619 8620 77 8637 8642
* 612 1
* 1 612
= 8644 8645
spec 66 18 943
spec 8646 1 8647
subst 8616 8617 77 8643 8648
gen 8649
gen 8650
gen 8651
mp 81 8614 8652
intro 8653
* 17 7682
* 17 208
+ 69 8656
= 8655 8657
imp 72 8658
all 8659
* 5 994
+ 59 2976
= 8661 8662
ind 72
* 17 1811
= 8665 1
= 69 1
+ 59 0
+ 69 0
= 8669 266
refl 8668
law 8671
subst 8670 0 2976 8555 8672
= 1 8669
add0 59
law 8675
subst 8674 8668 59 8676 8672
subst 8667 8668 8662 8673 8677
= 8665 70
refl 8661
law 8680
subst 8679 994 1 6870 8681
subst 8666 59 8662 8678 8682
mp 8663 8664 8683
* 127 7696
= 8685 1
* 17 9
s 18
* 127 8688
= 8689 1
+ 68 17
* 127 18
+ 8692 127
= 8693 1
+ 71 17
+ 291 163
+ 8696 127
= 8697 1
+ 70 17
+ 69 8699
+ 163 127
+ 291 8701
= 8702 292
* 127 6
= 1 8704
mulS 17 1
law 8706
refl 8656
law 8708
subst 8705 8656 8699 8707 8709
refl 8700
law 8711
subst 8703 8699 8656 8710 8712
+ 8696 1
+ 291 5084
= 8714 8715
+ 1197 1
+ 513 8
= 8717 8718
all 8719
spec 23 69 943
spec 8720 70 8721
spec 8716 17 8722
subst 8698 8700 8657 8713 8723
= 8693 3921
refl 8691
law 8726
subst 8725 68 71 943 8727
subst 8694 8695 8657 8724 8728
mulS 17 8
law 8730
subst 8690 8691 8657 8729 8731
= 8685 325
addS 5 1
law 8734
refl 8655
law 8736
subst 8733 7682 9 8735 8737
subst 8686 8687 8657 8732 8738
intro 8739
gen 8740
mp 8660 8684 8741
gen 8742
gen 8743
mp 75 8654 8744
intro 8745
* 208 5
= 8535 8747
imp 65 8748
all 8749
= 8512 48
ind 65
= 2976 1
subst 1351 48 0 1350 1353
subst 8753 0 48 8754 8516
mp 8751 8752 8755
= 8576 1
= 8573 1
+ 64 5
* 6 17
= 1 8760
spec 62 1 943
spec 61 5 8762
refl 8747
law 8764
subst 8761 8747 8759 8763 8765
= 8573 42
refl 8571
law 8768
subst 8767 59 64 943 8769
subst 8758 8759 8747 8766 8770
subst 8757 8571 8747 8771 8579
intro 8772
gen 8773
mp 8750 8756 8774
gen 8775
mp 67 8746 8776
intro 8777
* 6 208
+ 8535 208
= 8779 8780
imp 61 8781
all 8782
+ 8512 0
= 7244 8784
ind 61
= 7248 1
= 1 2977
add0 8512
law 8789
refl 8784
law 8791
subst 8788 8784 8512 8790 8792
subst 2198 8512 8784 8793 8550
subst 8787 0 8784 8794 7252
mp 8785 8786 8795
* 183 6
= 8797 1
+ 5662 183
= 8799 1
+ 60 6
+ 69 5
+ 8802 183
= 8803 1
+ 60 5
s 8805
+ 8802 17
s 8807
= 8808 1
+ 8571 1
s 8810
+ 8573 5
s 8812
= 8813 1
+ 8571 208
+ 8573 6
= 8816 7684
refl 8815
law 8818
subst 8817 8571 8535 8582 8819
= 1 8816
addS 8571 1
law 8822
subst 8821 8815 8811 8823 8819
subst 8814 8815 8780 8820 8824
= 8808 208
+ 8802 1
+ 266 5
= 8827 8828
+ 5446 1
+ 292 5
= 8830 8831
all 8832
spec 29 59 943
spec 8833 1 8834
spec 8829 5 8835
refl 8806
law 8837
subst 8826 8805 8810 8836 8838
subst 8809 8811 8780 8825 8839
addS 60 5
law 8841
subst 8804 8806 8780 8840 8842
= 8799 7688
subst 8844 58 60 943 7379
subst 8800 8801 8780 8843 8845
mulS 6 1
law 8847
subst 8798 7377 8780 8846 8848
intro 8849
gen 8850
mp 8783 8796 8851
gen 8852
mp 63 8778 8853
intro 8854
* 51 208
= 8856 208
imp 56 8857
all 8858
* 51 0
= 8860 0
ind 56
mul0 51
law 8863
mp 8861 8862 8864
* 51 6
= 8866 1
+ 55 51
+ 1074 51
= 8869 1
+ 55 0
s 8871
+ 1074 0
s 8873
= 8874 1
s 55
s 1074
= 8877 208
refl 8876
law 8879
subst 8878 55 1 943 8880
= 8874 208
add0 55
law 8883
refl 8872
law 8885
subst 8882 8871 55 8884 8886
subst 8875 8876 208 8881 8887
addS 55 0
law 8889
subst 8870 8872 208 8888 8890
mulS 51 1
law 8892
subst 8867 8868 208 8891 8893
intro 8894
gen 8895
mp 8859 8865 8896
mp 57 8855 8897
intro 8898
= 1116 1
+ 8512 1
+ 2976 5
= 8902 1
= 8902 13
refl 8901
law 8905
subst 8904 8512 0 8516 8906
subst 8903 2 1 5448 8907
mulS 1 0
law 8909
subst 8900 8901 1 8908 8910
gen 8911
mp 54 8899 8912
intro 8913
* 0 208
= 8915 0
imp 49 8916
all 8917
* 0 0
= 8919 0
ind 49
mul0 0
law 8922
mp 8920 8921 8923
* 0 6
= 8925 1
+ 48 0
+ 691 0
= 8928 1
add0 48
law 8930
subst 8929 48 0 943 8931
mulS 0 1
law 8933
subst 8926 8927 0 8932 8934
intro 8935
gen 8936
mp 8918 8924 8937
mp 50 8914 8938
intro 8939
= 128 25
imp 8941 3016
= 143 8
imp 8943 3095
all 8944
spec 40 17 943
spec 8945 5 8946
spec 8942 1 8947
= 639 1
spec 14 5 1055
subst 8949 13 8 8950 943
subst 4623 42 8 8951 3924
mp 36 8948 8952
intro 8953
gen 8954
gen 8955
gen 8956
mp 47 8940 8957
intro 8958
+ 17 208
= 8960 7682
imp 8961 37
imp 38 8962
all 8963
= 1811 994
imp 8965 119
ind 38
subst 8480 994 1 6870 943
subst 529 1811 1 8968 4736
intro 8969
mp 8966 8967 8970
= 7747 9
inj 25 8
law 8973
+ 127 6
= 8975 1
subst 8976 7682 9 8735 943
= 1 8975
addS 17 1
law 8979
refl 8960
law 8981
subst 8978 8960 7747 8980 8982
subst 7750 8960 9 8977 8983
mp 8972 8974 8984
mp 36 943 8985
intro 8986
intro 8987
gen 8988
mp 8964 8971 8989
gen 8990
gen 8991
mp 41 8959 8992
intro 8993
+ 127 18
= 8995 1
+ 612 5
= 8997 1
+ 4351 1
+ 17 128
= 629 9000
spec 1858 17 1859
spec 9001 1 9002
= 8997 13
refl 19
law 9005
subst 9004 18 4351 4361 9006
subst 8998 8999 31 9003 9007
= 1 8997
+ 612 1
+ 127 25
= 9010 9011
spec 4928 5 4929
spec 9012 1 9013
subst 9009 19 20 9014 9006
subst 8996 19 31 9008 9015
gen 9016
gen 9017
gen 9018
mp 35 8994 9019
intro 9020
+ 17 13
+ 150 17
= 1 9023
spec 4928 1 4929
spec 1857 5 9025
refl 26
law 9027
subst 9024 26 9022 9026 9028
= 8995 128
refl 20
law 9031
subst 9030 8 13 6378 9032
subst 8996 9022 26 9029 9033
subst 8998 20 26 9034 9014
gen 9035
gen 9036
gen 9037
mp 30 9021 9038
intro 9039
+ 18 208
+ 17 7682
= 9041 9042
imp 21 9043
all 9044
+ 8 0
+ 5 994
= 9046 9047
ind 21
+ 18 0
= 9050 1
= 18 25
= 1 1811
refl 994
law 9054
subst 9053 994 1 6870 9055
subst 9052 1 994 9056 4738
add0 8
law 9058
subst 9051 8 9047 9057 9059
mp 9048 9049 9060
+ 612 6
= 9062 1
s 19
s 8997
= 9065 1
s 20
s 8995
= 9068 1
+ 17 9
+ 127 8688
= 9071 128
= 1 7696
subst 9073 7682 9 8735 7724
refl 9070
law 9075
subst 9072 9 7682 9074 9076
= 1 9071
addS 17 8
law 9079
subst 9078 9070 9067 9080 9076
subst 9069 9070 9042 9077 9081
= 9065 208
refl 9064
law 9084
subst 9083 19 20 943 9085
subst 9066 9067 9042 9082 9086
addS 18 1
law 9088
subst 9063 9064 9042 9087 9089
intro 9090
gen 9091
mp 9045 9061 9092
gen 9093
gen 9094
mp 24 9040 9095
intro 9096
+ 208 5
= 7682 9098
imp 14 9099
all 9100
= 994 2
ind 14
= 1 6416
refl 2
law 9105
subst 9104 2 1 5448 9106
subst 8478 1 2 9107 6870
mp 9102 9103 9108
= 8688 1
s 13
+ 6 17
= 1 9112
spec 11 1 943
spec 10 5 9114
refl 9098
law 9116
subst 9113 9098 9111 9115 9117
= 8688 208
refl 9
law 9120
subst 9119 8 13 943 9121
subst 9110 9111 9098 9118 9122
subst 7697 9 9098 9123 8735
intro 9124
gen 9125
mp 9101 9109 9126
gen 9127
mp 16 9097 9128
intro 9129
+ 6 208
s 7682
= 9131 9132
imp 10 9133
all 9134
+ 208 0
= 9136 6867
ind 10
+ 6 0
= 9139 1
subst 7637 1 994 9056 7659
add0 208
law 9142
subst 9140 208 6867 9141 9143
mp 9137 9138 9144
+ 183 6
= 9146 1
s 7
s 7698
= 9149 1
s 9
s 8688
= 9152 208
refl 9151
law 9154
subst 9153 9 7682 9074 9155
= 9149 208
refl 9148
law 9158
subst 9157 7 9 943 9159
subst 9150 9151 9132 9156 9160
addS 6 1
law 9162
subst 9147 9148 9132 9161 9163
intro 9164
gen 9165
mp 9135 9145 9166
gen 9167
mp 12 9130 9168
intro 9169
+ 0 208
= 9171 208
imp 3 9172
all 9173
= 2983 0
ind 3
mp 9175 9176 2985
+ 0 6
= 9178 1
s 2
s 6416
= 9181 208
refl 9180
law 9183
subst 9182 2 1 943 9184
addS 0 1
law 9186
subst 9179 9180 208 9185 9187
intro 9188
gen 9189
mp 9174 9177 9190
mp 4 9170 9191"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 9
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 11
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 9 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 11 result6
    (link Peanis.Theory.pa target part6.rest 2 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → ((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = (Nat.succ 0)))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0))))) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) ∧ ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = (Nat.succ 0)))))))) :=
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
