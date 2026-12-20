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
s 10
= 2 11
imp 12 5
all 13
imp 14 5
= 1 10
imp 15 16
imp 8 17
all 18
* 11 1
+ 20 10
= 0 21
imp 22 5
all 23
imp 24 5
imp 19 25
imp 25 19
imp 27 5
imp 26 28
imp 29 5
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
imp 940 878
imp 878 940
imp 942 89
imp 941 943
imp 944 89
all 945
imp 938 394
imp 892 947
all 948
imp 878 949
imp 949 878
hyp
spec 945 1 952
mp 941 952 952
intro 954
intro 955
mp 944 953 956
intro 957
dne 958
spec 900 1 952
spec 899 369 960
mp 949 961 952
mp 940 959 962
intro 963
mp 951 952 964
imp 940 949
spec 900 369 952
spec 966 1 967
mp 942 952 952
intro 969
intro 970
mp 944 953 971
intro 972
dne 973
mp 878 974 952
mp 940 968 975
intro 976
mp 950 965 977
intro 978
gen 979
intro 980
spec 883 1 952
mp 879 952 952
intro 983
intro 984
mp 882 982 985
intro 986
dne 987
= 51 369
+ 369 1
= 990 369
imp 991 89
all 992
imp 993 89
= 990 5
imp 995 89
all 996
imp 997 89
= 51 1
imp 999 89
imp 998 1000
spec 204 51 952
spec 1001 369 1002
+ 369 0
= 1004 369
spec 992 0 952
= 1004 1
+ 51 51
= 1 369
= 1 1008
= 1008 1
+ 51 0
s 1012
= 1013 208
add0 51
law 1015
refl 1013
law 1017
subst 1014 1012 51 1016 1018
addS 51 0
law 1020
subst 1011 1013 369 1019 1021
refl 1008
law 1023
subst 1010 1008 369 1022 1024
refl 369
law 1026
subst 1009 369 1008 1025 1027
+ 1008 0
add0 1008
law 1030
+ 1 0
= 1004 1032
refl 1004
law 1034
subst 1033 369 1008 1025 1035
subst 1007 1029 1008 1031 1036
subst 1007 1008 369 1028 1037
mp 1005 1006 1038
intro 1039
mp 994 1003 1040
= 381 369
imp 1042 89
all 1043
imp 1044 89
spec 939 369 952
spec 92 369 952
mp 1045 1046 1047
spec 412 1 952
mp 408 952 952
intro 1050
intro 1051
mp 411 1049 1052
intro 1053
dne 1054
mp 403 1055 952
mp 407 1048 1056
subst 1009 369 51 1057 1027
mp 989 1041 1058
intro 1059
mp 850 988 1060
intro 1061
mp 941 952 1062
imp 938 896
all 1064
* 1 369
+ 1066 51
* 5 369
+ 1068 51
= 1069 1
refl 5
law 1071
subst 343 5 874 952 1072
+ 51 399
= 1 860
= 860 1
+ 399 51
+ 5 5
+ 1078 51
= 1079 1
+ 1 231
+ 5 231
+ 51 8
= 1082 1083
spec 34 1 952
spec 33 51 1085
spec 1084 1 1086
+ 1 51
+ 1 1088
+ 5 51
+ 5 1090
= 1091 8
spec 15 1 952
spec 14 51 1093
refl 1089
law 1095
subst 1092 1088 231 1094 1096
+ 1078 1
+ 5 8
= 1098 1099
spec 23 1 952
spec 22 1 1101
spec 1100 51 1102
subst 1080 1089 1081 1097 1103
subst 1080 1081 1074 1087 1104
= 860 1088
= 859 1
* 1008 1
* 1008 5
= 1109 1
+ 55 55
* 51 5
+ 1112 1112
= 1113 1
+ 1 55
+ 5 1112
= 1116 8
spec 56 1 952
refl 1115
law 1119
subst 1117 55 1 1118 1120
+ 1 1112
= 1113 1122
refl 1111
law 1124
subst 1123 55 1 1118 1125
subst 1114 1115 399 1121 1126
= 1108 1111
+ 51 5
* 1129 1
+ 55 59
= 1130 1131
all 1132
spec 80 51 952
spec 1133 51 1134
spec 1128 1 1135
subst 1110 1111 399 1127 1136
= 859 64
refl 381
law 1139
subst 1138 369 1008 1025 1140
subst 1107 1108 399 1137 1141
refl 874
law 1143
subst 1106 381 399 1142 1144
subst 1076 1077 1074 1105 1145
subst 1075 874 1074 1146 1144
= 1069 1088
= 1068 1
* 1 1008
* 5 1008
= 1151 1
+ 52 52
* 5 51
+ 1154 1154
= 1155 1
+ 1 52
+ 5 1154
= 1158 8
spec 53 1 952
refl 1157
law 1161
subst 1159 52 1 1160 1162
+ 1 1154
= 1155 1164
refl 1153
law 1166
subst 1165 52 1 1160 1167
subst 1156 1157 399 1163 1168
* 5 231
+ 1154 59
= 1170 1171
spec 74 1 952
spec 73 51 1173
spec 1172 51 1174
subst 1152 1153 399 1169 1175
= 1068 59
refl 1066
law 1178
subst 1177 369 1008 1025 1179
subst 1149 1150 399 1176 1180
refl 1067
law 1182
subst 1148 1066 399 1181 1183
subst 1070 1077 1074 1105 1184
subst 1070 1074 874 1147 1185
subst 1070 874 5 1073 1186
* 17 369
+ 1188 51
= 59 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 947
all 1194
* 127 369
+ 1196 51
= 59 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 893
all 1202
imp 1201 394
imp 892 1204
all 1205
imp 1203 1206
spec 900 1067 952
spec 1207 369 1208
spec 933 1 952
spec 932 369 1210
mp 1195 1209 1211
subst 940 1067 5 1187 1212
mp 1065 952 1213
intro 1214
gen 1215
mp 877 952 1216
intro 1217
dne 1218
intro 1219
mp 942 1063 1220
intro 1221
gen 1222
mp 946 981 1223
intro 1224
spec 916 1 952
= 59 291
imp 1227 89
all 1228
imp 1229 89
= 70 513
imp 1231 89
all 1232
imp 1233 89
+ 513 5
= 70 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 454
imp 1234 1240
spec 435 1 952
spec 434 69 1242
spec 1241 51 1243
* 5 17
= 1 291
* 1 127
= 325 1247
spec 66 17 952
spec 1248 5 1249
refl 69
law 1251
subst 1246 69 1245 1250 1252
= 70 163
imp 1254 89
all 1255
imp 1256 89
imp 804 1257
spec 924 1 952
spec 923 5 1259
spec 1258 17 1260
mp 892 1261 952
subst 454 1245 69 1253 1262
mp 1230 1244 1263
mp 930 1264 952
mp 915 1226 1265
intro 1266
intro 1267
gen 1268
gen 1269
gen 1270
mp 934 1225 1271
intro 1272
= 460 291
imp 1274 89
all 1275
imp 1276 89
* 127 64
= 1278 69
spec 1275 64 952
* 142 1245
= 1281 1
* 325 5
* 458 17
* 1 17
= 1284 1285
refl 1283
law 1287
subst 1286 325 17 952 1288
= 1 1284
* 458 1
* 142 59
= 1291 1292
* 578 1
* 487 59
= 1294 1295
all 1296
spec 86 127 952
spec 1297 1 1298
spec 1293 5 1299
subst 1290 1283 1278 1300 1288
subst 1282 1283 69 1289 1301
mp 1279 1280 1302
intro 1303
mp 1277 952 1304
intro 1305
gen 1306
mp 422 952 1307
intro 1308
dne 1309
intro 1310
gen 1311
gen 1312
gen 1313
mp 925 1273 1314
intro 1315
spec 910 1 952
spec 909 51 1317
mp 915 1318 952
spec 97 1 952
mp 97 1319 1320
intro 1321
gen 1322
mp 917 1316 1323
intro 1324
imp 281 89
= 8 127
imp 1327 89
all 1328
imp 1329 89
imp 1330 529
imp 136 1331
spec 229 5 952
spec 1332 1 1333
imp 207 136
imp 431 1335
spec 575 5 952
spec 1336 1 1337
mp 454 1338 952
mp 207 1339 952
mp 123 1334 1340
spec 575 1 952
spec 574 5 1342
mp 892 1343 952
mp 1326 1344 952
mp 219 1341 1345
mp 119 952 1346
intro 1347
subst 343 5 0 952 1072
subst 119 0 5 1349 952
intro 1350
= 48 17
imp 1352 89
all 1353
imp 1354 89
spec 906 5 952
subst 888 1 0 952 952
mp 1355 1356 1357
mp 281 1351 1358
refl 1
law 1360
subst 371 1 5 1359 1361
mp 119 952 1362
intro 1363
mp 207 1348 1364
intro 1365
dne 1366
mp 119 952 1367
intro 1368
subst 371 1 0 952 1361
subst 529 0 1 1370 952
intro 1371
spec 906 1 952
subst 892 5 0 952 952
mp 905 1373 1374
mp 206 1372 1375
mp 119 952 1376
intro 1377
mp 1326 1369 1378
intro 1379
dne 1380
intro 1381
intro 1382
gen 1383
gen 1384
mp 911 1325 1385
intro 1386
spec 49 1 952
= 1 691
refl 48
law 1390
subst 1389 48 5 952 1391
subst 529 48 0 1388 1392
mp 281 952 1393
intro 1394
gen 1395
mp 904 952 1396
intro 1397
dne 1398
intro 1399
gen 1400
mp 907 1387 1401
intro 1402
= 59 142
imp 1404 89
all 1405
imp 1406 89
imp 1407 896
spec 1408 1 952
mp 888 1409 952
mp 892 1410 952
intro 1411
intro 1412
gen 1413
intro 1414
gen 1415
gen 1416
mp 901 1403 1417
intro 1418
imp 370 206
+ 859 1
= 1421 17
imp 1422 89
imp 380 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 376 1428
imp 1429 89
imp 1420 1430
imp 1431 89
imp 1432 89
all 1433
spec 321 1 952
spec 320 369 1435
= 17 874
imp 1437 89
all 1438
imp 1439 89
imp 370 343
= 382 127
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 380 1446
imp 1447 89
imp 376 1448
imp 1449 89
imp 1441 1450
imp 1451 89
imp 1452 89
all 1453
imp 834 89
all 1455
imp 1456 89
spec 364 5 952
spec 1457 369 1458
= 127 874
imp 1460 89
all 1461
imp 1462 89
= 17 860
spec 1461 5 952
* 369 17
+ 1466 51
= 1 1467
= 1467 1
imp 370 281
+ 1466 1
= 1471 127
imp 1472 89
imp 380 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 376 1478
imp 1479 89
imp 1470 1480
imp 1481 89
imp 370 280
* 369 127
+ 1484 1
= 1485 142
imp 1486 89
imp 380 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 376 1492
imp 1493 89
imp 1483 1494
imp 1495 89
imp 370 323
= 382 142
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 380 1502
imp 1503 89
imp 376 1504
imp 1505 89
imp 1497 1506
imp 1507 89
imp 1508 1472
imp 1496 1509
= 1471 487
imp 1511 89
imp 380 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 376 1517
imp 1518 89
imp 1470 1519
imp 1520 89
= 1 142
imp 370 1522
= 382 487
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 380 1528
imp 1529 89
imp 376 1530
imp 1531 89
imp 1523 1532
imp 1533 89
= 1421 142
imp 1534 1535
imp 1521 1536
all 1537
= 292 744
imp 1539 89
imp 290 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 286 1545
imp 1546 89
imp 282 1547
imp 1548 89
= 1 487
imp 280 1550
= 326 744
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 265 1556
imp 1557 89
imp 286 1558
imp 1559 89
imp 1551 1560
imp 1561 89
= 266 487
imp 1562 1563
imp 1549 1564
all 1565
all 1566
spec 552 17 952
spec 1567 369 1568
spec 1538 5 1569
spec 1510 1 1570
mp 1482 1571 952
mp 1452 1572 952
= 1467 1471
imp 1508 394
= 127 399
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1575
imp 1580 1581
imp 1581 1580
imp 1583 89
imp 1582 1584
spec 857 17 952
mp 1582 952 952
intro 1587
intro 1588
mp 1585 1586 1589
intro 1590
dne 1591
mp 1580 1592 952
spec 1575 1 1593
mp 1452 1594 952
subst 371 1 51 1595 1361
refl 860
law 1597
subst 1574 51 1 1596 1598
subst 1469 1421 17 1573 1599
subst 1468 860 17 1600 1598
mp 1464 1465 1601
intro 1602
mp 1463 952 1603
intro 1604
gen 1605
mp 1454 1459 1606
intro 1607
dne 1608
mp 1440 952 1609
intro 1610
gen 1611
mp 1434 1436 1612
intro 1613
dne 1614
intro 1615
mp 879 952 1616
= 17 399
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
spec 872 1 952
subst 850 874 5 1073 1623
mp 1622 952 1624
intro 1625
gen 1626
mp 877 952 1627
intro 1628
dne 1629
intro 1630
mp 880 1617 1631
intro 1632
gen 1633
mp 884 1419 1634
intro 1635
spec 866 1 952
imp 871 865
imp 865 871
imp 1639 89
imp 1638 1640
spec 412 874 952
mp 1638 952 952
intro 1643
intro 1644
mp 1641 1642 1645
intro 1646
dne 1647
mp 871 1648 952
mp 865 1637 1649
intro 1650
gen 1651
mp 873 1636 1652
intro 1653
= 381 1467
imp 1655 89
spec 863 5 952
spec 1656 1 1657
mp 861 1658 952
mp 89 952 1659
intro 1660
gen 1661
mp 863 952 1662
intro 1663
dne 1664
intro 1665
gen 1666
mp 867 1654 1667
intro 1668
imp 219 89
s 1467
+ 1671 1
= 1672 1467
imp 1673 89
all 1674
imp 1675 89
spec 196 860 952
+ 1467 1
= 1678 1467
imp 1679 89
all 1680
imp 1681 89
+ 1484 51
s 1683
+ 1684 1
= 1685 1683
imp 1686 89
all 1687
imp 1688 89
+ 1683 1
= 1690 5
imp 1691 89
all 1692
imp 1693 89
= 1685 5
imp 1695 89
all 1696
imp 1697 89
imp 1694 1698
imp 1689 1699
* 369 142
+ 1701 51
s 1702
+ 1703 1
= 1704 17
imp 1705 89
all 1706
imp 1707 89
= 1704 5
imp 1709 89
all 1710
imp 1711 89
imp 123 1712
imp 1708 1713
all 1714
s 860
spec 140 1716 952
spec 1715 860 1717
spec 1700 860 1718
* 369 183
+ 1720 1
= 1721 1467
imp 1722 89
all 1723
imp 1724 89
= 1672 1720
imp 1726 89
all 1727
imp 1728 89
* 369 243
= 1685 1730
imp 1731 89
all 1732
imp 1733 89
+ 1730 1
= 1735 5
imp 1736 89
all 1737
imp 1738 89
imp 1739 1698
imp 1734 1740
* 369 6
spec 1715 1742 1717
spec 1741 860 1743
= 1716 1742
= 1671 1
imp 1746 1698
spec 125 1716 952
spec 1747 1742 1748
+ 51 1078
+ 51 1750
= 1 1720
= 1720 1
* 1008 1129
+ 51 17
* 1008 1755
= 1756 1
+ 1129 1129
+ 1755 1755
= 1759 1
+ 5 1129
+ 51 1761
+ 17 1755
+ 51 1763
= 1764 231
+ 17 231
+ 51 25
= 1766 1767
+ 127 8
+ 5 128
= 1769 1770
all 1771
spec 34 5 952
spec 1772 51 1773
spec 1768 5 1774
refl 1762
law 1776
subst 1765 1761 1750 1775 1777
+ 1755 1
= 1779 1767
+ 1129 1
= 1781 1083
all 1782
spec 23 51 952
spec 1783 5 1784
spec 1780 1129 1785
subst 1760 1762 1751 1778 1786
* 51 1129
+ 1788 1788
* 51 1755
+ 1790 1790
= 1791 1
+ 1129 1788
+ 1755 1790
= 1794 1779
= 1790 1
* 51 51
+ 1797 1112
* 51 17
+ 1797 1799
= 1800 1
+ 51 1112
+ 51 1799
= 1803 231
spec 56 5 952
refl 1802
law 1806
subst 1804 1112 5 1805 1807
+ 1 1799
= 1800 1809
spec 56 51 952
refl 1798
law 1812
subst 1810 1797 51 1811 1813
subst 1801 1802 1129 1808 1814
* 51 231
+ 1797 55
= 1816 1817
* 51 8
+ 1112 55
= 1819 1820
all 1821
spec 74 51 952
spec 1822 51 1823
spec 1818 5 1824
subst 1796 1798 1129 1815 1825
refl 1793
law 1827
subst 1795 1788 1129 1826 1828
+ 1 1790
= 1791 1830
refl 1789
law 1832
subst 1831 1788 1129 1826 1833
subst 1792 1793 1758 1829 1834
spec 1128 1129 1135
subst 1757 1789 1758 1835 1836
subst 1757 1758 1751 1787 1837
* 1008 6
* 1008 183
= 1840 1108
= 183 1
= 25 42
spec 15 5 952
spec 1843 51 1844
+ 17 51
= 1 1846
= 1846 1
+ 5 0
s 1849
+ 17 0
s 1851
= 1852 208
add0 5
law 1854
refl 1850
law 1856
subst 1853 1849 5 1855 1857
addS 5 0
law 1859
subst 1848 1850 6 1858 1860
refl 1090
law 1862
subst 1847 1090 6 1861 1863
subst 1842 1090 1129 1845 1864
refl 1839
law 1866
subst 1841 6 1129 1865 1867
* 1 183
= 1720 1869
refl 1742
law 1871
subst 1870 369 1008 1025 1872
subst 1753 1839 1754 1868 1873
subst 1753 1754 1751 1838 1874
subst 1752 1742 1751 1875 1872
+ 1750 51
+ 17 17
+ 51 1878
+ 1879 51
= 1880 1
+ 51 1079
+ 1878 51
+ 51 1883
= 1884 231
= 1883 1
+ 17 1846
= 1887 25
refl 1091
law 1889
subst 1888 1090 1129 1845 1890
+ 1878 1
+ 17 25
= 1892 1893
= 174 1769
all 1895
spec 23 5 952
spec 1896 5 1897
spec 1894 51 1898
subst 1886 1091 1761 1891 1899
subst 1886 1761 1750 1775 1900
refl 1882
law 1902
subst 1885 1079 1750 1901 1903
+ 1879 1
+ 51 1892
= 1905 1906
spec 1783 1078 1784
spec 1907 51 1908
subst 1881 1882 1751 1904 1909
s 1750
= 1 1880
+ 1750 0
s 1913
+ 1879 0
s 1915
= 1916 208
add0 1750
law 1918
refl 1914
law 1920
subst 1917 1913 1750 1919 1921
addS 1750 0
law 1923
subst 1881 1914 1911 1922 1924
refl 1877
law 1926
subst 1912 1877 1911 1925 1927
= 1671 208
= 1467 1088
= 1466 1
* 1008 17
= 1932 1
+ 1799 1799
= 1934 1
+ 17 1799
= 1936 25
refl 1116
law 1938
subst 1937 1112 5 1805 1939
= 1934 1809
refl 1113
law 1942
subst 1941 1112 5 1805 1943
subst 1935 1116 1078 1940 1944
spec 1128 5 1135
subst 1933 1113 1078 1945 1946
= 1466 1285
refl 859
law 1949
subst 1948 369 1008 1025 1950
subst 1931 1109 1078 1947 1951
subst 1930 859 1078 1952 1598
subst 1469 1079 1750 1901 1953
refl 1716
law 1955
subst 1929 860 1750 1954 1956
subst 1746 1911 1877 1928 1957
subst 1746 1877 1751 1910 1958
subst 1746 1751 1742 1876 1959
mp 1745 1749 1960
mp 1729 1744 1961
= 1421 1467
imp 1963 89
all 1964
imp 1965 89
= 1721 859
imp 1967 89
all 1968
imp 1969 89
= 1735 1466
imp 1971 89
all 1972
imp 1973 89
= 1471 5
imp 1975 89
all 1976
imp 1977 89
imp 1978 1739
imp 1974 1979
* 369 485
+ 1981 1
= 1982 17
imp 1983 89
all 1984
imp 1985 89
= 1982 5
imp 1987 89
all 1988
imp 1989 89
imp 123 1990
imp 1986 1991
all 1992
spec 140 1742 952
spec 1993 381 1994
spec 1980 860 1995
= 508 5
imp 1997 89
all 1998
imp 1999 89
= 1735 859
imp 2001 89
all 2002
imp 2003 89
imp 2000 2004
imp 994 2005
= 1471 859
imp 2007 89
all 2008
imp 2009 89
imp 123 2010
imp 994 2011
all 2012
= 990 127
imp 2014 89
all 2015
imp 2016 89
= 1471 163
imp 2018 89
all 2019
imp 2020 89
imp 123 2021
imp 2017 2022
all 2023
all 2024
spec 172 369 952
spec 2025 369 2026
spec 2013 6 2027
spec 2006 1 2028
spec 107 369 952
mp 994 2029 2030
spec 483 1 952
spec 482 5 2032
mp 1670 2033 952
mp 201 2031 2034
mp 1970 1996 2035
imp 1107 1978
spec 125 381 952
spec 2037 860 2038
mp 861 2039 952
mp 1966 2036 2040
mp 1725 1962 2041
mp 1676 1719 2042
spec 107 860 952
mp 1682 2043 2044
mp 1676 1677 2045
mp 89 952 2046
intro 2047
s 1466
+ 2049 1
= 2050 1466
imp 2051 89
all 2052
imp 2053 89
spec 196 859 952
= 1471 1466
imp 2056 89
all 2057
imp 2058 89
s 1484
+ 2060 1
= 2061 1484
imp 2062 89
all 2063
imp 2064 89
= 1485 5
imp 2066 89
all 2067
imp 2068 89
= 2061 5
imp 2070 89
all 2071
imp 2072 89
imp 2069 2073
imp 2065 2074
s 1701
+ 2076 1
= 2077 17
imp 2078 89
all 2079
imp 2080 89
= 2077 5
imp 2082 89
all 2083
imp 2084 89
imp 123 2085
imp 2081 2086
all 2087
s 859
spec 140 2089 952
spec 2088 859 2090
spec 2075 859 2091
= 1421 1466
imp 2093 89
all 2094
imp 2095 89
= 2050 859
imp 2097 89
all 2098
imp 2099 89
= 2061 1466
imp 2101 89
all 2102
imp 2103 89
imp 1978 2073
imp 2104 2105
spec 2088 381 2090
spec 2106 859 2107
= 2089 381
= 2049 1
imp 2110 2073
spec 125 2089 952
spec 2111 381 2112
= 1 859
subst 2114 381 860 952 1140
subst 1468 860 1750 1954 1598
s 1078
= 1 1883
+ 1078 0
s 2119
+ 1878 0
s 2121
= 2122 208
add0 1078
law 2124
refl 2120
law 2126
subst 2123 2119 1078 2125 2127
addS 1078 0
law 2129
subst 1886 2120 2117 2128 2130
refl 1079
law 2132
subst 2118 1079 2117 2131 2133
= 2049 208
refl 2089
law 2136
subst 2135 859 1078 1952 2137
subst 2110 2117 1079 2134 2138
subst 2110 1079 1750 1901 2139
subst 2110 1750 860 2116 2140
subst 2110 860 381 2115 2141
mp 2109 2113 2142
mp 2100 2108 2143
spec 2013 1 2027
spec 2012 5 2145
mp 994 2146 2030
mp 219 2147 952
mp 2096 2144 2148
mp 2054 2092 2149
spec 107 859 952
mp 2059 2150 2151
mp 2054 2055 2152
mp 89 952 2153
intro 2154
mp 1670 2048 2155
intro 2156
dne 2157
intro 2158
gen 2159
gen 2160
mp 864 1669 2161
intro 2162
imp 1452 395
spec 397 5 952
spec 2164 1 2165
mp 393 2166 952
= 381 17
imp 2168 89
all 2169
imp 2170 89
imp 1621 2171
imp 2171 1621
imp 2173 89
imp 2172 2174
spec 412 5 952
mp 2173 952 952
intro 2177
intro 2178
mp 2175 2176 2179
intro 2180
dne 2181
imp 206 2171
imp 2171 206
imp 2184 89
imp 2183 2185
= 381 127
imp 2187 89
all 2188
imp 2189 89
imp 206 2190
imp 2190 206
imp 2192 89
imp 2191 2193
imp 2194 89
imp 1452 2195
= 70 142
imp 2197 89
all 2198
imp 2199 89
imp 206 2200
imp 2200 206
imp 2202 89
imp 2201 2203
imp 2204 89
imp 834 2205
all 2206
spec 812 5 952
spec 2207 369 2208
spec 2196 1 2209
mp 393 2210 952
mp 2183 952 952
intro 2212
intro 2213
mp 2186 2211 2214
intro 2215
dne 2216
mp 206 2217 952
mp 2171 2182 2218
mp 1621 952 2219
intro 2220
mp 207 2167 2221
intro 2222
gen 2223
intro 2224
mp 853 952 2225
imp 393 89
all 2227
spec 364 1 952
spec 363 369 2229
= 0 51
= 231 51
imp 2232 89
all 2233
imp 2234 89
= 0 1
imp 2236 89
imp 235 2237
spec 204 0 952
spec 2238 51 2239
spec 241 0 952
mp 2235 2240 2241
imp 1452 394
spec 2243 1 952
mp 393 2244 952
imp 1452 206
all 2246
imp 1621 2247
imp 2247 1621
imp 2249 89
imp 2248 2250
spec 848 5 952
mp 2248 952 952
intro 2253
intro 2254
mp 2251 2252 2255
intro 2256
dne 2257
mp 1621 2258 952
spec 2246 1 2259
mp 393 2260 952
subst 371 1 0 2261 1361
subst 2236 1 51 2245 2262
mp 2231 2242 2263
mp 89 952 2264
intro 2265
gen 2266
mp 2228 2230 2267
intro 2268
dne 2269
intro 2270
intro 2271
mp 854 2226 2272
intro 2273
gen 2274
mp 858 2163 2275
intro 2276
+ 17 859
+ 0 381
= 2278 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
+ 127 69
+ 0 70
= 2287 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 360 206
all 2296
imp 235 2297
imp 2295 2298
spec 840 1 952
spec 839 0 2300
spec 2299 369 2301
imp 407 2286
spec 610 369 952
spec 2303 1 2304
mp 407 2305 1056
mp 2286 2302 2306
= 1008 369
spec 374 51 952
mp 2308 2309 1028
intro 2310
mp 376 2307 2311
intro 2312
mp 844 952 2313
mp 409 952 952
intro 2315
intro 2316
mp 411 1049 2317
intro 2318
dne 2319
imp 2286 407
spec 456 369 952
spec 2321 1 2322
+ 127 859
= 2324 2279
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
+ 142 859
+ 17 381
= 2332 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
spec 2246 1 952
mp 393 2341 952
+ 127 381
= 2278 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 2324 2333
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 2350
all 2358
spec 480 369 952
spec 2359 1 2360
spec 2358 5 2361
+ 142 381
= 2278 2363
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 1452 2370
+ 487 325
= 442 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 834 2379
all 2380
spec 564 5 952
spec 2381 369 2382
spec 2371 1 2383
mp 393 2384 952
mp 2350 2362 2385
subst 2340 1 0 2342 2386
mp 2331 952 2387
intro 2388
gen 2389
mp 2228 2230 2390
intro 2391
dne 2392
mp 2286 2323 2393
mp 407 2320 2394
intro 2395
mp 845 2314 2396
intro 2397
gen 2398
mp 849 2277 2399
intro 2400
= 508 17
imp 2402 89
all 2403
imp 2404 89
= 184 142
imp 2406 89
all 2407
imp 2408 89
imp 290 119
imp 2409 2410
imp 667 2411
all 2412
spec 657 5 952
spec 2413 1 2414
spec 655 17 2415
+ 487 163
= 2417 554
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
+ 744 460
= 459 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
+ 744 458
= 2433 461
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 468
imp 2432 2441
+ 142 745
+ 127 747
= 2443 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
+ 127 745
+ 17 747
= 2452 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
= 2443 2453
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2460 2467
imp 2451 2468
all 2469
all 2470
spec 679 5 952
spec 2471 1 2472
spec 677 127 2473
spec 2442 17 2474
imp 280 1522
= 326 487
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 265 2481
imp 2482 89
imp 286 2483
imp 2484 89
imp 2476 2485
imp 2486 89
= 469 2425
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2487 2494
imp 281 1550
= 349 744
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 348 2501
imp 2502 89
imp 313 2503
imp 2504 89
imp 2496 2505
imp 2506 89
v n7
+ 2508 325
= 442 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2507 2516
all 2517
spec 564 127 952
spec 2518 5 2519
spec 2495 1 2520
mp 834 2521 952
mp 2379 2475 2522
mp 2424 2523 952
mp 561 2416 2524
mp 831 952 952
intro 2526
intro 2527
mp 833 952 2528
intro 2529
dne 2530
= 231 243
imp 2532 89
all 2533
imp 2534 89
= 231 485
imp 2536 89
all 2537
imp 2538 89
= 486 5
imp 2540 89
all 2541
imp 2542 89
imp 2543 235
imp 2539 2544
imp 123 235
imp 313 2546
all 2547
spec 140 51 952
spec 2548 183 2549
spec 2545 5 2550
= 2 127
imp 2552 89
all 2553
imp 2554 89
imp 112 241
spec 190 0 952
spec 2556 17 2557
spec 112 17 952
mp 2555 2558 2559
mp 2535 2551 2560
mp 2405 2561 952
mp 313 2531 2562
mp 348 952 952
intro 2564
intro 2565
mp 829 2563 2566
intro 2567
dne 2568
mp 348 2525 2569
mp 2405 2570 952
intro 2571
gen 2572
intro 2573
intro 2574
gen 2575
gen 2576
gen 2577
mp 841 2401 2578
intro 2579
+ 142 163
= 2581 443
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
+ 0 460
= 469 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 431
spec 456 5 952
spec 2597 17 2598
+ 487 458
= 2600 461
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
+ 17 578
= 2608 591
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 667 2615
all 2616
spec 480 5 952
spec 2617 1 2618
spec 478 17 2619
+ 487 460
= 469 2621
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 337 2628
imp 281 1522
= 349 487
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 348 2635
imp 2636 89
imp 313 2637
imp 2638 89
imp 2630 2639
imp 2640 89
+ 744 325
= 442 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2641 2649
all 2650
spec 564 17 952
spec 2651 5 2652
spec 2629 1 2653
mp 360 2654 952
mp 561 2620 2655
subst 2607 1 0 952 2656
mp 2588 2599 2657
intro 2658
mp 805 952 2659
imp 280 206
= 326 0
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 265 2666
imp 2667 89
imp 286 2668
imp 2669 89
imp 2661 2670
imp 2671 89
imp 2672 89
all 2673
imp 797 89
all 2675
imp 2676 89
spec 364 0 952
spec 2677 5 2678
= 127 0
imp 2680 206
= 231 142
imp 2682 89
all 2683
imp 2684 89
+ 460 5
= 2686 0
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 290 2691
imp 2692 89
imp 2685 2693
imp 2694 89
imp 2681 2695
imp 2696 89
imp 2697 206
spec 799 17 952
spec 2698 1 2699
mp 2672 2700 952
= 2600 2589
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 119
imp 119 2708
imp 2710 89
imp 2709 2711
= 17 142
imp 2680 2713
= 508 142
imp 2715 89
all 2716
imp 2717 89
+ 460 127
= 2719 487
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2725 89
imp 2685 2726
imp 2727 89
imp 2714 2728
imp 2729 89
+ 744 578
+ 0 581
= 2731 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 529
imp 529 2739
imp 2741 89
imp 2740 2742
imp 2743 89
imp 2697 2744
imp 2730 2745
= 5 487
imp 708 2747
= 719 744
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 718 2753
imp 2754 89
imp 714 2755
imp 2756 89
imp 2748 2757
imp 2758 89
imp 708 206
= 732 0
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 522 2765
imp 2766 89
imp 714 2767
imp 2768 89
imp 2760 2769
imp 2770 89
+ 2508 745
+ 0 747
= 2772 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 119
imp 119 2780
imp 2782 89
imp 2781 2783
imp 2784 89
imp 2771 2785
imp 2759 2786
all 2787
= 487 0
= 5 744
imp 2789 2790
= 231 744
imp 2792 89
all 2793
imp 2794 89
= 184 744
imp 2796 89
all 2797
imp 2798 89
+ 747 17
= 2800 2508
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2799 2805
imp 2806 89
imp 2795 2807
imp 2808 89
imp 2791 2809
imp 2810 89
imp 2789 343
= 7 744
imp 2813 89
all 2814
imp 2815 89
+ 747 5
= 2817 127
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2795 2824
imp 2825 89
imp 2812 2826
imp 2827 89
v n8
* 2508 5
+ 2829 2830
* 2508 1
+ 142 2832
= 2831 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 119
imp 119 2840
imp 2842 89
imp 2841 2843
imp 2844 89
imp 2828 2845
imp 2811 2846
all 2847
all 2848
= 744 0
imp 2850 709
= 231 2508
imp 2852 89
all 2853
imp 2854 89
= 184 2508
imp 2856 89
all 2857
imp 2858 89
+ 2832 17
= 2860 142
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
imp 2855 2867
imp 2868 89
imp 2851 2869
imp 2870 89
imp 2850 343
= 7 2508
imp 2873 89
all 2874
imp 2875 89
+ 2832 5
= 2877 127
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2855 2884
imp 2885 89
imp 2872 2886
imp 2887 89
* 2829 5
+ 487 2889
* 2829 1
+ 142 2891
= 2890 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
imp 2899 119
imp 119 2899
imp 2901 89
imp 2900 2902
imp 2903 89
imp 2888 2904
imp 2871 2905
all 2906
all 2907
all 2908
spec 766 17 952
spec 2909 127 2910
spec 2849 0 2911
spec 2788 5 2912
spec 2746 1 2913
mp 780 2914 952
mp 2672 2915 952
mp 2709 952 952
intro 2917
intro 2918
mp 2712 2916 2919
intro 2920
dne 2921
= 325 142
imp 2923 89
all 2924
imp 2925 89
= 460 5
imp 2927 89
all 2928
imp 2929 89
= 2608 2732
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2930 2937
spec 610 17 952
spec 2938 127 2939
mp 2926 2940 952
mp 2708 2922 2941
subst 529 1 0 2701 2942
mp 281 952 2943
intro 2944
gen 2945
mp 2674 2679 2946
intro 2947
dne 2948
intro 2949
mp 806 2660 2950
intro 2951
intro 2952
gen 2953
gen 2954
gen 2955
mp 813 2580 2956
intro 2957
= 0 0
imp 281 2959
+ 70 0
= 2961 0
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 313 2966
imp 2967 89
imp 313 2968
imp 2969 89
imp 2960 2970
imp 2971 89
= 769 0
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 652 2977
imp 2978 89
imp 286 2979
imp 2980 89
imp 282 2981
imp 2982 89
imp 2672 119
imp 2983 2984
imp 2680 281
+ 460 17
= 2987 0
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2409 2992
imp 2993 89
imp 2685 2994
imp 2995 89
imp 2986 2996
imp 2997 89
imp 2697 119
imp 2998 2999
all 3000
all 2985
all 3002
spec 785 0 952
spec 3003 5 3004
spec 3001 1 3005
spec 2985 0 3006
mp 797 3007 952
refl 0
law 3009
intro 3010
mp 2960 952 3011
mp 313 952 952
* 5 0
+ 3014 0
= 3015 0
spec 2963 0 952
* 17 0
+ 3018 0
= 3019 1
+ 0 0
add0 0
law 3022
= 3019 1032
mul0 5
law 3025
refl 3015
law 3027
subst 3024 3014 0 3026 3028
subst 3020 3021 0 3023 3029
mp 3016 3017 3030
intro 3031
mp 2965 3013 3032
intro 3033
intro 3034
mp 2969 3012 3035
intro 3036
mp 2972 3008 3037
intro 3038
gen 3039
gen 3040
mp 800 2958 3041
intro 3042
imp 280 89
imp 2718 771
imp 3045 89
= 2987 487
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 2409 3051
imp 3052 89
= 127 17
imp 512 3048
imp 3055 89
imp 3054 89
imp 119 3057
= 486 487
imp 3059 89
all 3060
imp 3061 89
+ 458 127
= 3063 487
imp 3064 89
imp 3062 3065
imp 3066 89
+ 488 1
= 3068 744
imp 3069 89
all 3070
imp 3071 89
* 487 17
+ 3073 142
= 3074 744
imp 3075 89
imp 3072 3076
imp 3077 89
+ 578 1
= 3079 744
imp 3080 89
imp 2816 3081
imp 3082 89
= 142 1
imp 3084 89
imp 37 3085
imp 3086 89
imp 3083 3087
imp 3078 3088
s 744
+ 3090 1
= 3091 2508
imp 3092 89
all 3093
imp 3094 89
* 744 127
+ 3096 487
= 3097 2508
imp 3098 89
imp 3095 3099
imp 3100 89
+ 745 1
= 3102 2508
imp 3103 89
imp 2876 3104
imp 3105 89
= 487 1
imp 3107 89
imp 528 3108
imp 3109 89
imp 3106 3110
imp 3101 3111
all 3112
= 508 2829
imp 3114 89
all 3115
imp 3116 89
* 2508 142
+ 3118 17
= 3119 2829
imp 3120 89
imp 3117 3121
imp 3122 89
= 7 2829
imp 3124 89
all 3125
imp 3126 89
+ 2830 1
= 3128 2829
imp 3129 89
imp 3127 3130
imp 3131 89
= 142 5
imp 3133 530
imp 3134 89
imp 3132 3135
imp 3123 3136
all 3137
all 3138
v n9
= 508 3140
imp 3141 89
all 3142
imp 3143 89
* 2829 127
+ 3145 17
= 3146 3140
imp 3147 89
imp 3144 3148
imp 3149 89
= 7 3140
imp 3151 89
all 3152
imp 3153 89
+ 2889 1
= 3155 3140
imp 3156 89
imp 3154 3157
imp 3158 89
imp 3159 532
imp 3150 3160
all 3161
all 3162
all 3163
v n10
= 514 3165
imp 3166 89
imp 512 3167
imp 3168 89
= 523 3165
imp 3170 89
imp 522 3171
imp 3172 89
imp 3173 532
imp 3169 3174
all 3175
all 3176
all 3177
all 3178
spec 539 487 952
spec 3179 142 3180
spec 3164 5 3181
spec 3139 127 3182
spec 3113 1 3183
spec 3089 17 3184
mp 3067 3185 952
mp 3056 3186 952
mp 3054 952 952
intro 3188
intro 3189
mp 3058 3187 3190
intro 3191
dne 3192
intro 3193
mp 512 952 952
mp 3047 3195 952
intro 3196
mp 3056 3194 3197
mp 3054 952 3198
intro 3199
gen 3200
mp 3049 952 3201
intro 3202
dne 3203
intro 3204
mp 3050 952 952
intro 3206
intro 3207
mp 3052 952 3208
intro 3209
dne 3210
mp 3050 3205 3211
intro 3212
mp 2409 952 952
intro 3214
intro 3215
mp 3052 952 3216
intro 3217
dne 3218
mp 2409 3213 3219
intro 3220
= 5 142
imp 2680 3222
imp 2685 3053
imp 3224 89
imp 3223 3225
mp 3224 952 952
intro 3227
intro 3228
mp 3226 952 3229
intro 3230
dne 3231
= 0 127
imp 3233 89
= 2 142
imp 3235 89
all 3236
imp 3237 89
imp 2237 235
imp 112 3239
spec 225 0 952
spec 3240 127 3241
spec 112 127 952
mp 3238 3242 3243
subst 206 0 127 952 3010
mp 2680 952 3245
intro 3246
mp 3234 3244 3247
mp 2685 3232 3248
mp 3053 3221 3249
intro 3250
mp 2718 952 952
mp 770 3252 952
intro 3253
mp 3046 3251 3254
mp 37 952 3255
intro 3256
gen 3257
mp 772 952 3258
intro 3259
dne 3260
intro 3261
mp 773 952 952
intro 3263
intro 3264
mp 775 952 3265
intro 3266
dne 3267
mp 773 3262 3268
intro 3269
mp 652 952 952
intro 3271
intro 3272
mp 775 952 3273
intro 3274
dne 3275
mp 652 3270 3276
intro 3277
mp 777 952 952
intro 3279
intro 3280
mp 779 952 3281
intro 3282
dne 3283
= 0 17
imp 3285 89
spec 3240 17 3241
mp 2555 3287 2559
subst 206 0 17 952 3010
mp 280 952 3289
intro 3290
mp 3286 3288 3291
mp 286 3284 3292
mp 776 3278 3293
mp 119 952 3294
intro 3295
mp 324 952 952
intro 3297
intro 3298
mp 336 952 3299
intro 3300
dne 3301
mp 280 3302 952
subst 371 1 127 3303 1361
mp 768 952 952
intro 3305
intro 3306
mp 779 952 3307
intro 3308
dne 3309
mp 280 3310 952
subst 529 127 1 3304 3311
mp 119 952 3312
intro 3313
mp 3044 3296 3314
intro 3315
dne 3316
intro 3317
intro 3318
gen 3319
gen 3320
gen 3321
gen 3322
mp 786 3043 3323
intro 3324
imp 708 89
+ 142 2830
+ 17 2832
= 3327 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
= 508 744
imp 3336 89
all 3337
imp 3338 89
imp 2816 529
imp 3339 3340
imp 3335 3341
+ 127 2889
+ 17 2891
= 3343 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 2876 119
imp 2859 3352
imp 3351 3353
all 3354
spec 657 142 952
spec 3355 5 3356
spec 3342 1 3357
= 746 2453
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
+ 487 747
= 2452 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
+ 744 2832
= 3327 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
+ 744 2830
= 3382 3328
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 3335
imp 3381 3390
+ 127 2891
= 2890 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
= 2890 3344
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3351 3406
imp 3399 3407
all 3408
* 3140 5
+ 142 3410
* 3140 1
+ 127 3412
= 3411 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
+ 127 3410
+ 17 3412
= 3421 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
= 3411 3422
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3429 3436
imp 3420 3437
all 3438
all 3439
spec 679 142 952
spec 3440 5 3441
spec 3409 127 3442
spec 3391 1 3443
imp 2789 1522
= 2817 487
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 2816 3450
imp 3451 89
imp 2795 3452
imp 3453 89
imp 3445 3454
imp 3455 89
+ 17 2830
= 3457 3374
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3456 3464
spec 2518 142 2519
spec 3465 5 3466
mp 730 3467 952
mp 3373 3444 3468
+ 487 2832
= 3382 3470
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
+ 487 2830
= 3478 3328
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 3389
imp 3477 3486
+ 2508 2889
= 3488 3392
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
= 3488 3344
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3351 3502
imp 3495 3503
all 3504
spec 3440 127 3441
spec 3505 17 3506
spec 3487 1 3507
mp 755 3508 952
+ 17 745
= 3510 748
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
+ 127 2830
= 3518 3328
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
+ 127 2832
= 3457 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3525 3533
+ 17 2889
= 3535 3392
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3351 3542
all 3543
spec 480 142 952
spec 3544 1 3545
spec 3534 17 3546
imp 2789 323
= 2817 142
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 2816 3553
imp 3554 89
imp 2795 3555
imp 3556 89
imp 3548 3557
imp 3558 89
= 3457 3470
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3559 3566
spec 2651 142 2652
spec 3567 1 3568
mp 743 3569 952
mp 3517 3547 3570
mp 2467 3509 3571
mp 3365 3469 3572
mp 2460 3358 3573
mp 727 952 952
intro 3575
intro 3576
mp 729 952 3577
intro 3578
dne 3579
= 0 142
imp 3581 89
= 2 487
imp 3583 89
all 3584
imp 3585 89
spec 3240 142 3241
spec 112 142 952
mp 3586 3587 3588
subst 206 0 142 952 3010
mp 708 952 3590
intro 3591
mp 3582 3589 3592
mp 714 3580 3593
mp 718 952 952
intro 3595
intro 3596
mp 725 3594 3597
intro 3598
dne 3599
mp 718 3574 3600
mp 740 952 952
intro 3602
intro 3603
mp 742 952 3604
intro 3605
dne 3606
mp 714 3607 3593
mp 522 952 952
intro 3609
intro 3610
mp 738 3608 3611
intro 3612
dne 3613
mp 522 3601 3614
mp 119 952 3615
intro 3616
mp 731 952 952
intro 3618
intro 3619
mp 742 952 3620
intro 3621
dne 3622
mp 708 3623 952
subst 371 1 17 3624 1361
+ 487 691
+ 142 48
= 3626 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 3054
imp 3054 3634
imp 3636 89
imp 3635 3637
+ 744 691
= 3639 693
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 3084
imp 3084 3646
imp 3648 89
imp 3647 3649
imp 3650 89
spec 706 127 952
spec 3651 17 3652
mp 3635 952 952
intro 3654
intro 3655
mp 3638 3653 3656
intro 3657
dne 3658
+ 744 69
+ 487 70
= 3660 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
subst 3668 142 0 952 952
mp 3634 3659 3669
subst 3084 17 1 3625 3670
mp 710 952 952
intro 3672
intro 3673
mp 729 952 3674
intro 3675
dne 3676
mp 708 3677 952
subst 529 127 1 3671 3678
mp 119 952 3679
intro 3680
mp 3326 3617 3681
intro 3682
dne 3683
intro 3684
mp 756 952 3685
= 2452 748
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
= 746 2444
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
= 3382 2833
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3335 3389
imp 3707 3708
spec 3505 5 3506
spec 3709 17 3710
= 3457 2833
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3335 3718
spec 3544 5 3545
spec 3719 127 3720
mp 3373 3721 3468
mp 3700 3711 3722
subst 343 5 1 952 1072
subst 3566 1 5 3724 3570
mp 3693 3723 3725
intro 3726
mp 757 3686 3727
intro 3728
intro 3729
intro 3730
gen 3731
gen 3732
gen 3733
gen 3734
gen 3735
mp 767 3325 3736
intro 3737
* 0 17
+ 142 3739
= 3740 1
= 692 1
add0 17
law 3743
= 692 128
refl 693
law 3746
subst 3745 48 0 1388 3747
subst 3742 1851 17 3744 3748
subst 3741 693 17 3749 952
= 1 3740
+ 127 0
add0 127
law 3753
= 3740 143
spec 49 5 952
refl 692
law 3757
subst 3755 691 0 3756 3758
subst 3741 3752 127 3754 3759
subst 3751 692 127 3760 3758
subst 3084 692 17 3750 3761
mp 3054 952 3762
intro 3763
gen 3764
mp 696 952 3765
intro 3766
dne 3767
mp 37 952 3768
intro 3769
gen 3770
mp 699 952 3771
intro 3772
dne 3773
intro 3774
mp 701 952 3775
+ 142 691
= 3777 693
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
+ 17 691
= 3785 693
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
spec 689 0 952
spec 3792 5 3793
subst 3784 5 1 952 3794
intro 3795
mp 702 3776 3796
intro 3797
gen 3798
gen 3799
mp 707 3738 3800
intro 3801
+ 5 3018
+ 5 70
= 3803 3804
imp 3805 89
all 3806
imp 3807 89
spec 686 0 952
+ 1 3014
= 3810 3810
spec 3806 0 952
refl 3810
law 3813
mp 3811 3812 3814
intro 3815
mp 3808 3809 3816
intro 3817
gen 3818
gen 3819
mp 690 3802 3820
intro 3821
= 3478 2833
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
+ 487 2891
= 3488 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
+ 2829 3410
+ 744 3412
= 3837 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
* 2829 148
+ 2508 3846
= 3847 3829
imp 3848 89
all 3849
imp 3850 89
spec 3843 150 952
* 2508 150
+ 744 3853
* 2508 25
+ 142 3855
= 3854 3856
spec 3849 25 952
= 3847 1
* 2508 127
+ 744 3860
+ 3861 2830
* 2829 142
+ 2508 3863
* 2829 17
+ 3864 3865
= 3866 1
* 2508 17
+ 487 3868
+ 3869 2830
+ 744 3145
+ 3871 3865
= 3872 1
+ 3478 3868
+ 744 3865
+ 3875 3145
= 3876 1
+ 2833 3868
+ 2890 3145
= 3879 1
* 1 2508
* 17 2508
+ 3882 142
+ 3881 3883
* 2829 150
+ 487 3885
= 1 3886
= 3886 1
+ 3881 3882
+ 142 3889
* 5 2829
* 127 2829
+ 3891 3892
+ 487 3893
= 3894 1
+ 142 3882
+ 3881 3896
+ 487 3892
+ 3891 3898
+ 3891 1
= 3899 3900
+ 487 1
+ 1 487
= 3902 3903
spec 15 142 952
spec 3904 3882 3905
refl 3897
law 3907
subst 3901 3896 3883 3906 3908
+ 487 3900
+ 3891 3902
= 3910 3911
+ 744 8
+ 744 1
+ 5 3914
= 3913 3915
all 3916
spec 34 142 952
spec 3917 3881 3918
spec 3912 3882 3919
subst 3895 3897 3884 3909 3920
= 3886 3902
= 3885 1
* 2508 42
* 2829 639
= 3925 1
+ 2832 3868
+ 2889 3145
= 3928 1
+ 3881 3868
+ 3891 3145
= 3931 3900
* 1 2829
= 2891 3933
spec 66 2508 952
spec 3934 17 3935
refl 3930
law 3937
subst 3932 3868 3882 3936 3938
+ 1 3145
= 3928 3940
spec 3934 1 3935
refl 3927
law 3943
subst 3941 2832 3881 3942 3944
subst 3929 3930 3889 3939 3945
* 2829 8
+ 2889 2891
= 3947 3948
* 3140 8
+ 3410 3412
= 3950 3951
all 3952
spec 74 2508 952
spec 3953 1 3954
spec 3949 17 3955
subst 3926 3927 3889 3946 3956
= 3885 2891
+ 1 127
= 128 3959
spec 15 17 952
spec 3960 1 3961
refl 3855
law 3963
subst 3958 25 42 3962 3964
subst 3923 3924 3889 3957 3965
refl 3856
law 3967
subst 3922 3855 3889 3966 3968
subst 3888 3890 3884 3921 3969
subst 3887 3856 3884 3970 3968
+ 3881 142
+ 3972 3882
+ 3891 487
+ 3974 3892
= 3975 1
+ 3974 1
= 3977 3911
* 17 3140
+ 3979 5
+ 3980 1
+ 3979 8
= 3981 3982
all 3983
spec 23 3881 952
spec 3984 142 3985
spec 3978 3882 3986
subst 3976 3897 3884 3909 3987
+ 3972 3868
+ 3974 3145
= 3990 3977
refl 3989
law 3992
subst 3991 3868 3882 3936 3993
= 3879 3940
= 2890 1
+ 142 3881
spec 3904 3881 3905
= 2890 3902
refl 2833
law 4000
subst 3999 2832 3881 3942 4001
subst 3996 3997 3972 3998 4002
refl 3878
law 4004
subst 3995 2833 3972 4003 4005
subst 3880 3989 3973 3994 4006
subst 3880 3973 3884 3988 4007
subst 3880 3884 3856 3971 4008
= 3876 3940
refl 3874
law 4011
subst 4010 3478 2833 952 4012
subst 3877 3878 3856 4009 4013
* 5 2508
+ 3882 487
+ 4015 4016
= 1 3876
+ 4015 487
+ 4019 3882
* 17 2829
+ 4021 744
+ 4022 3892
= 4023 1
+ 487 3882
+ 4015 4025
+ 744 3892
+ 4021 4027
+ 4021 1
= 4028 4029
+ 1 744
= 3914 4031
spec 15 487 952
spec 4032 3882 4033
refl 4026
law 4035
subst 4030 4025 4016 4034 4036
+ 4022 1
+ 4021 3914
= 4038 4039
* 127 3140
+ 4041 5
+ 4042 1
+ 4041 8
= 4043 4044
all 4045
spec 23 4015 952
spec 4046 487 4047
spec 4040 3882 4048
subst 4024 4026 4017 4037 4049
+ 4019 3868
+ 4022 3145
= 4052 4038
refl 4051
law 4054
subst 4053 3868 3882 3936 4055
= 3875 1
+ 487 4015
spec 4032 4015 4033
= 3875 3914
spec 3934 5 3935
refl 3478
law 4062
subst 4060 2830 4015 4061 4063
subst 4057 4058 4019 4059 4064
subst 4010 3478 4019 4065 4012
subst 3877 4051 4020 4056 4066
subst 3877 4020 4017 4050 4067
subst 4018 3874 4017 4068 4012
+ 4016 4015
+ 3892 744
+ 4071 4021
= 4072 1
+ 3882 4019
+ 3892 4029
+ 3892 1
+ 4021 4076
= 4075 4077
* 142 3140
+ 4079 8
+ 4079 1
+ 5 4081
= 4080 4082
all 4083
spec 34 3882 952
spec 4084 4015 4085
spec 4078 487 4086
+ 3882 4058
+ 744 4021
+ 3892 4089
= 4090 4076
refl 4088
law 4092
subst 4091 4058 4019 4059 4093
+ 4071 1
+ 3892 3914
= 4095 4096
+ 4079 5
+ 4098 1
= 4099 4080
all 4100
spec 23 3882 952
spec 4101 487 4102
spec 4097 4015 4103
subst 4073 4088 4074 4094 4104
subst 4073 4074 4017 4087 4105
+ 4016 2830
+ 4071 3865
= 4108 4095
refl 4107
law 4110
subst 4109 2830 4015 4061 4111
+ 1 3865
= 3872 4113
= 3871 1
= 3871 3914
refl 3869
law 4117
subst 4116 3868 3882 3936 4118
subst 4115 4025 4016 4034 4119
refl 3870
law 4121
subst 4114 3869 4016 4120 4122
subst 3873 4107 4070 4112 4123
subst 3873 4070 4017 4106 4124
subst 3873 4017 3874 4069 4125
subst 3873 3874 3856 4014 4126
= 3866 4113
refl 3862
law 4129
subst 4128 3861 3869 952 4130
subst 3867 3870 3856 4127 4131
* 127 2508
+ 4133 744
+ 4015 4134
= 1 3866
+ 4134 4015
* 142 2829
+ 4138 2508
+ 4139 4021
= 4140 1
+ 4015 744
+ 4133 4142
+ 4138 4029
+ 4138 1
+ 4021 4145
= 4144 4146
* 487 3140
+ 4148 8
+ 4148 1
+ 5 4150
= 4149 4151
all 4152
spec 34 4133 952
spec 4153 4015 4154
spec 4147 744 4155
+ 744 4015
+ 4133 4157
+ 2508 4021
+ 4138 4159
= 4160 4145
+ 2508 1
+ 1 2508
= 4162 4163
spec 15 744 952
spec 4164 4015 4165
refl 4158
law 4167
subst 4161 4157 4142 4166 4168
+ 4139 1
+ 4138 4162
= 4170 4171
+ 4148 5
+ 4173 1
= 4174 4149
all 4175
spec 23 4133 952
spec 4176 744 4177
spec 4172 4015 4178
subst 4141 4158 4143 4169 4179
subst 4141 4143 4135 4156 4180
+ 4134 2830
+ 4139 3865
= 4183 4170
refl 4182
law 4185
subst 4184 2830 4015 4061 4186
= 3864 1
+ 744 4133
spec 4164 4133 4165
= 3864 4162
spec 3934 127 3935
refl 3861
law 4193
subst 4191 3860 4133 4192 4194
subst 4188 4189 4134 4190 4195
subst 4128 3861 4134 4196 4130
subst 3867 4182 4137 4187 4197
subst 3867 4137 4135 4181 4198
subst 4136 3862 4135 4199 4130
+ 4015 4133
+ 744 4201
+ 4021 4138
+ 2508 4203
= 4204 1
+ 4015 4189
+ 2508 4138
+ 4021 4207
= 4208 4029
refl 4206
law 4210
subst 4209 4189 4134 4190 4211
+ 2508 4029
+ 4021 4162
= 4213 4214
+ 2829 8
+ 2829 1
+ 5 4217
= 4216 4218
all 4219
spec 34 744 952
spec 4220 4015 4221
spec 4215 4133 4222
subst 4205 4206 4135 4212 4223
= 3847 4162
= 3846 1
* 2508 639
* 2829 577
= 4228 1
+ 2830 3860
+ 3865 3863
= 4231 1
+ 4015 3860
+ 4021 3863
= 4234 4029
refl 4233
law 4236
subst 4235 3860 4133 4192 4237
+ 1 3863
= 4231 4239
refl 4230
law 4241
subst 4240 2830 4015 4061 4242
subst 4232 4233 4201 4238 4243
* 2829 25
+ 3865 2891
= 4245 4246
spec 3953 5 3954
spec 4247 127 4248
subst 4229 4230 4201 4244 4249
= 3846 2891
+ 1 142
= 143 4252
spec 15 127 952
spec 4253 5 4254
refl 3853
law 4256
subst 4251 150 639 4255 4257
subst 4226 4227 4201 4250 4258
refl 3854
law 4260
subst 4225 3853 4201 4259 4261
subst 3859 4202 4135 4224 4262
subst 3859 4135 3862 4200 4263
subst 3859 3862 3856 4132 4264
mp 3857 3858 4265
intro 4266
mp 3851 3852 4267
intro 4268
mp 3845 952 4269
intro 4270
gen 4271
mp 3825 952 4272
intro 4273
dne 4274
mp 3836 952 4275
intro 4276
gen 4277
mp 3828 952 4278
intro 4279
dne 4280
mp 3707 952 4281
intro 4282
gen 4283
mp 594 952 4284
intro 4285
dne 4286
mp 3700 952 4287
intro 4288
gen 4289
mp 597 952 4290
intro 4291
dne 4292
intro 4293
intro 4294
gen 4295
gen 4296
gen 4297
gen 4298
mp 680 3822 4299
intro 4300
+ 5 142
= 508 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 136
imp 674 4307
+ 5 487
= 184 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 123
imp 2460 4314
all 4315
spec 647 17 952
spec 4316 5 4317
spec 4308 1 4318
mp 468 4319 952
= 128 639
imp 4321 89
all 4322
imp 4323 89
= 143 5
imp 4325 89
all 4326
imp 4327 89
imp 4328 2000
imp 2718 4329
= 486 17
imp 4331 89
all 4332
imp 4333 89
imp 123 2543
imp 4334 4335
all 4336
spec 140 6 952
spec 4337 17 4338
spec 4330 42 4339
mp 652 4340 952
spec 4322 1 952
mp 1843 4342 3962
intro 4343
mp 4324 4341 4344
mp 643 4320 4345
mp 123 1334 4346
= 7 580
imp 4348 89
all 4349
imp 4350 89
= 184 4302
imp 4352 89
all 4353
imp 4354 89
imp 4355 123
imp 667 4356
spec 4316 1 4317
spec 4357 5 4358
+ 142 581
= 2608 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 674 4367
= 3510 2444
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 2460 4375
all 4376
spec 480 17 952
spec 4377 5 4378
spec 4368 1 4379
mp 468 4380 952
mp 477 4359 4381
= 128 580
imp 4383 89
all 4384
imp 4385 89
imp 4328 201
imp 2409 4387
+ 5 17
imp 123 2000
imp 2405 4390
all 4391
spec 140 208 952
spec 4392 17 4393
spec 4388 4389 4394
mp 265 4395 952
= 18 4389
spec 4384 5 952
spec 3960 5 3961
mp 4397 4398 4399
intro 4400
mp 4386 4396 4401
mp 4351 4382 4402
mp 219 4347 4403
intro 4404
intro 4405
intro 4406
gen 4407
gen 4408
gen 4409
mp 658 4301 4410
intro 4411
= 184 17
imp 4413 89
all 4414
imp 4415 89
spec 196 5 952
+ 639 1
= 4418 17
imp 4419 89
all 4420
imp 4421 89
= 508 577
imp 4423 89
all 4424
imp 4425 89
+ 577 1
= 4427 5
imp 4428 89
all 4429
imp 4430 89
imp 4431 2000
imp 4426 4432
spec 4337 42 4338
spec 4433 5 4434
mp 643 4435 952
imp 201 4431
imp 667 4437
+ 17 487
+ 4439 1
= 4440 5
imp 4441 89
all 4442
imp 4443 89
imp 201 4444
imp 2460 4445
all 4446
spec 637 17 952
spec 4447 1 4448
spec 4438 5 4449
mp 477 4450 4381
imp 136 89
imp 4452 265
spec 483 5 952
spec 4453 1 4454
mp 215 4455 952
mp 348 4451 4456
mp 4422 4436 4457
mp 4416 4417 4458
intro 4459
dne 4460
intro 4461
intro 4462
gen 4463
gen 4464
gen 4465
mp 648 4412 4466
intro 4467
= 25 183
imp 4469 89
all 4470
imp 4471 89
= 128 243
imp 4473 89
all 4474
imp 4475 89
imp 2000 136
imp 4476 4477
= 143 17
imp 4479 89
all 4480
imp 4481 89
imp 123 4328
imp 4482 4483
all 4484
spec 140 5 952
spec 4485 6 4486
spec 4478 1 4487
spec 117 5 952
mp 4472 4488 4489
mp 201 4490 952
+ 127 142
+ 4492 1
= 4493 17
imp 4494 89
all 4495
imp 4496 89
= 174 17
imp 4498 89
all 4499
imp 4500 89
= 4493 150
imp 4502 89
all 4503
imp 4504 89
+ 142 487
+ 4506 1
= 4507 148
imp 4508 89
all 4509
imp 4510 89
= 149 5
imp 4512 89
all 4513
imp 4514 89
= 4507 5
imp 4516 89
all 4517
imp 4518 89
imp 4515 4519
imp 4511 4520
+ 487 744
+ 4522 1
= 4523 17
imp 4524 89
all 4525
imp 4526 89
= 4523 5
imp 4528 89
all 4529
imp 4530 89
imp 123 4531
imp 4527 4532
all 4533
spec 140 580 952
spec 4534 25 4535
spec 4521 5 4536
= 128 127
imp 4538 89
all 4539
imp 4540 89
= 143 142
imp 4542 89
all 4543
imp 4544 89
= 3902 5
imp 4546 89
all 4547
imp 4548 89
+ 142 5
= 4507 4550
imp 4551 89
all 4552
imp 4553 89
imp 4549 4554
imp 4545 4555
= 3902 487
imp 4557 89
all 4558
imp 4559 89
+ 487 17
+ 4561 1
+ 487 5
= 4562 4563
imp 4564 89
all 4565
imp 4566 89
imp 123 4567
imp 4560 4568
all 4569
= 3914 127
imp 4571 89
all 4572
imp 4573 89
+ 744 17
+ 4575 1
= 4576 150
imp 4577 89
all 4578
imp 4579 89
imp 123 4580
imp 4574 4581
all 4582
all 4583
spec 159 17 952
spec 4584 17 4585
spec 4570 127 4586
spec 4556 1 4587
spec 107 17 952
mp 4541 4588 4589
= 581 5
imp 4591 89
all 4592
imp 4593 89
imp 207 4549
imp 4594 4595
spec 575 127 952
spec 4596 1 4597
+ 148 581
= 590 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 2930
imp 2930 4606
imp 4608 89
imp 4607 4609
+ 4561 747
= 746 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 4594
imp 4594 4618
imp 4620 89
imp 4619 4621
imp 4622 89
+ 612 2832
= 3518 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
= 747 5
imp 4632 89
all 4633
imp 4634 89
imp 4631 4635
imp 4635 4631
imp 4637 89
imp 4636 4638
imp 4639 89
all 4640
spec 627 127 952
spec 4641 17 4642
spec 4623 1 4643
mp 4607 952 952
intro 4645
intro 4646
mp 4610 4644 4647
intro 4648
dne 4649
= 1 150
refl 25
law 4652
subst 4651 25 5 952 4653
subst 3365 5 25 4654 952
mp 4606 4650 4655
mp 2930 4598 4656
mp 207 4657 952
mp 4328 4590 4658
mp 4505 4537 4659
= 150 1
imp 4661 4515
spec 125 25 952
spec 4662 5 4663
mp 120 4664 952
mp 4501 4660 4665
intro 4666
= 127 1
imp 4668 89
imp 2543 4669
spec 204 17 952
spec 4670 5 4671
mp 2405 4672 952
= 3752 1
= 3752 128
refl 1851
law 4676
subst 4675 0 1 1370 4677
subst 4674 25 5 952 4678
= 1 3752
subst 4680 1851 17 3744 4677
subst 4668 1851 5 4679 4681
mp 37 4673 4682
intro 4683
mp 207 4667 4684
mp 4497 952 4685
intro 4686
gen 4687
mp 122 4491 4688
intro 4689
dne 4690
intro 4691
intro 4692
gen 4693
gen 4694
gen 4695
mp 638 4468 4696
intro 4697
imp 2937 2930
spec 456 17 952
spec 4699 1 4700
+ 612 458
+ 3752 460
= 4702 4703
imp 4704 89
all 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
+ 580 578
+ 1851 581
= 4711 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
= 659 2732
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4719 4726
+ 577 745
+ 580 747
= 4728 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 2451
all 4737
+ 577 2830
+ 580 2832
= 4739 4740
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
= 3327 3526
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4747 4754
all 4755
all 4756
spec 602 17 952
spec 4757 1 4758
spec 4738 0 4759
spec 4727 5 4760
+ 142 127
+ 4762 578
= 4763 660
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
= 1 1851
refl 1849
law 4772
subst 4771 1849 5 1855 4773
refl 8
law 4775
spec 4368 8 4379
mp 620 4777 952
subst 4367 8 8 4776 4778
subst 4770 5 1849 4774 4779
mp 4710 4761 4780
mp 2596 4701 4781
intro 4782
mp 621 952 4783
= 4702 470
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
+ 4762 581
= 2608 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4770 4799
spec 4377 8 4378
spec 4800 5 4801
+ 142 0
+ 4803 581
= 2608 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4726 4719
imp 2451 4736
all 4813
imp 4754 4747
all 4815
all 4816
spec 607 17 952
spec 4817 1 4818
spec 4814 0 4819
spec 4812 5 4820
spec 2938 1 2939
mp 431 4822 952
mp 2596 4821 4823
subst 4811 8 8 4776 4824
subst 4770 1849 5 1855 4825
mp 4791 4802 4826
intro 4827
mp 622 4784 4828
intro 4829
gen 4830
gen 4831
gen 4832
mp 628 4698 4833
intro 4834
= 459 2589
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
* 127 0
+ 17 4843
= 4844 443
imp 4845 89
all 4846
imp 4847 89
spec 4840 0 952
= 3803 2288
spec 4846 1 952
= 4844 1
= 163 1
+ 0 163
= 1 4854
= 4854 1
+ 0 1285
spec 3 1285 952
= 4854 2
spec 1248 1 1249
refl 2288
law 4861
subst 4859 70 1285 4860 4862
subst 4856 4857 1285 4858 4863
subst 4855 2288 1285 4864 4862
subst 4853 1285 2288 4865 4860
= 1 163
refl 70
law 4868
subst 4867 70 5 952 4869
subst 529 70 2288 4866 4870
= 4844 25
mul0 17
law 4873
refl 3803
law 4875
subst 4872 3018 0 4874 4876
subst 4852 1849 5 1855 4877
subst 4852 5 2288 4871 4878
mp 4850 4851 4879
intro 4880
mp 4848 4849 4881
intro 4882
mp 4842 952 4883
intro 4884
gen 4885
mp 453 952 4886
intro 4887
dne 4888
intro 4889
gen 4890
gen 4891
mp 611 4835 4892
intro 4893
+ 127 487
+ 4895 745
+ 4492 747
= 4896 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
+ 142 744
+ 4905 2830
+ 4506 2832
= 4906 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
* 744 17
+ 4895 4915
= 4916 4897
imp 4917 89
all 4918
imp 4919 89
spec 4912 5 952
spec 4918 1 952
= 4916 1
+ 17 590
+ 487 4915
+ 127 4925
= 4926 1
+ 17 591
+ 127 2443
= 4929 1
* 1 487
+ 4931 580
+ 4492 745
= 1 4933
= 4933 1
+ 580 4931
* 5 744
+ 4492 4937
= 4938 1
+ 4931 127
+ 17 4940
+ 4937 1
+ 127 4942
+ 4937 128
= 4943 4944
+ 142 8
+ 5 143
= 4946 4947
all 4948
spec 34 17 952
spec 4949 4931 4950
spec 4945 127 4951
+ 127 4931
+ 17 4953
+ 142 4937
+ 127 4955
= 4956 128
spec 4253 4931 4254
refl 4954
law 4959
subst 4957 4953 4940 4958 4960
+ 127 143
= 4493 4962
+ 4550 1
= 4964 4946
all 4965
spec 23 17 952
spec 4966 127 4967
spec 4963 4931 4968
subst 4939 4954 4941 4961 4969
subst 4939 4941 4932 4952 4970
= 4933 4493
* 1 744
= 747 4973
spec 66 487 952
spec 4974 1 4975
refl 582
law 4977
subst 4972 581 4931 4976 4978
subst 4935 4936 4932 4971 4979
subst 4934 582 4932 4980 4978
= 4929 128
= 2443 1
= 2443 143
refl 591
law 4985
subst 4984 581 4931 4976 4986
subst 4983 4953 4940 4958 4987
refl 4928
law 4989
subst 4982 591 4940 4988 4990
subst 4930 4941 4932 4952 4991
subst 4930 4932 582 4981 4992
= 4926 128
refl 4924
law 4995
subst 4994 590 591 952 4996
subst 4927 4928 582 4993 4997
* 5 487
+ 4999 577
= 1 4926
+ 4999 142
+ 17 5002
* 17 744
+ 5004 1
+ 127 5005
+ 5004 128
= 5006 5007
spec 4949 4999 4950
spec 5008 142 5009
= 4925 1
+ 142 4999
spec 3904 4999 3905
= 4925 3902
spec 4974 5 4975
refl 590
law 5016
subst 5014 578 4999 5015 5017
subst 5011 5012 5002 5013 5018
subst 4994 590 5002 5019 4996
subst 4927 5003 5000 5010 5020
subst 5001 4924 5000 5021 4996
+ 577 4999
+ 4895 5004
= 5024 1
+ 17 5012
+ 487 5004
+ 127 5027
= 5028 128
refl 5026
law 5030
subst 5029 5012 5002 5013 5031
+ 4895 1
+ 127 3902
= 5033 5034
spec 4966 142 4967
spec 5035 4999 5036
subst 5025 5026 5003 5032 5037
subst 5025 5003 5000 5010 5038
= 4916 5033
refl 579
law 5041
subst 5040 578 4999 5015 5042
subst 4923 5023 5000 5039 5043
subst 4923 5000 4924 5022 5044
subst 4923 4924 582 4998 5045
mp 583 4922 5046
intro 5047
mp 4920 4921 5048
intro 5049
mp 4914 952 5050
intro 5051
gen 5052
mp 594 952 5053
intro 5054
dne 5055
mp 4904 952 5056
intro 5057
gen 5058
mp 597 952 5059
intro 5060
dne 5061
intro 5062
gen 5063
gen 5064
gen 5065
gen 5066
mp 608 4894 5067
intro 5068
= 4925 748
imp 5070 89
all 5071
imp 5072 89
spec 3475 5 952
spec 5071 1 952
= 4924 4928
+ 1 4925
+ 1 2443
= 5077 5078
= 4925 2443
imp 5079 5080
+ 1 3861
= 5082 13
= 3861 5
imp 5083 5084
all 5085
spec 46 590 952
spec 5086 591 5087
spec 5081 17 5088
= 1 4929
subst 5090 4928 4932 4992 4990
subst 4935 4932 4928 5091 4980
subst 4923 582 4928 5092 952
= 1 4916
subst 5094 579 5000 5044 5042
subst 4927 5000 579 5095 5021
subst 4927 579 4928 5093 5096
mp 5076 5089 5097
mp 592 5075 5098
intro 5099
mp 5073 5074 5100
intro 5101
mp 3477 952 5102
intro 5103
gen 5104
mp 585 952 5105
intro 5106
dne 5107
mp 755 952 5108
intro 5109
gen 5110
mp 588 952 5111
intro 5112
dne 5113
intro 5114
gen 5115
gen 5116
gen 5117
gen 5118
mp 603 5069 5119
intro 5120
+ 163 1
= 5122 17
imp 5123 89
all 5124
imp 5125 89
= 128 163
imp 5127 89
all 5128
imp 5129 89
= 143 161
imp 5131 89
all 5132
imp 5133 89
= 162 5
imp 5135 89
all 5136
imp 5137 89
imp 5138 4328
imp 5134 5139
= 3902 17
imp 5141 89
all 5142
imp 5143 89
imp 123 4549
imp 5144 5145
all 5146
spec 140 17 952
spec 5147 70 5148
spec 5140 5 5149
= 143 458
imp 5151 89
all 5152
imp 5153 89
imp 235 5154
spec 571 17 952
spec 5155 1 5156
spec 3240 1 3241
spec 112 1 952
mp 112 5158 5159
subst 206 0 1 952 3010
mp 206 952 5161
intro 5162
mp 2237 5160 5163
mp 235 5157 5164
mp 5130 5150 5165
imp 4853 5138
spec 125 70 952
spec 5167 5 5168
mp 451 5169 952
mp 5126 5166 5170
intro 5171
= 163 325
subst 5173 1 0 952 4869
subst 4853 3018 0 4874 5174
subst 529 70 0 5175 4870
mp 281 952 5176
intro 5177
mp 207 5172 5178
mp 132 952 5179
intro 5180
gen 5181
mp 453 952 5182
intro 5183
dne 5184
intro 5185
intro 5186
gen 5187
gen 5188
mp 576 5121 5189
intro 5190
* 17 51
+ 5192 1
= 5193 69
imp 5194 89
all 5195
imp 5196 89
= 25 5192
imp 5198 89
all 5199
imp 5200 89
* 127 51
= 128 5202
imp 5203 89
all 5204
imp 5205 89
+ 5202 1
= 5207 5
imp 5208 89
all 5209
imp 5210 89
imp 5211 136
imp 5206 5212
spec 4485 1154 4486
spec 5213 59 5214
= 5 1154
imp 529 136
spec 125 5 952
spec 5217 1154 5218
= 1 5192
spec 53 5 952
refl 1154
law 5222
subst 5220 1154 5 5221 5223
mp 5216 5219 5224
mp 5201 5215 5225
= 25 17
imp 5227 89
all 5228
imp 5229 89
= 5207 163
imp 5231 89
all 5232
imp 5233 89
imp 235 5234
imp 4541 5235
= 162 458
imp 5237 89
all 5238
imp 5239 89
imp 123 5240
imp 4545 5241
all 5242
= 3902 127
imp 5244 89
all 5245
imp 5246 89
+ 3073 1
= 5248 163
imp 5249 89
all 5250
imp 5251 89
imp 123 5252
imp 5247 5253
all 5254
all 5255
spec 172 5 952
spec 5256 5 5257
spec 5243 51 5258
spec 5236 1 5259
spec 107 5 952
mp 5230 5260 5261
mp 235 5262 952
mp 5197 5226 5263
intro 5264
gen 5265
gen 5266
mp 572 5191 5267
intro 5268
= 5122 142
imp 5270 89
imp 290 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 286 5276
imp 5277 89
imp 2661 5278
imp 5279 89
imp 5280 89
all 5281
imp 1563 89
imp 265 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 313 5288
imp 5289 89
imp 309 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
spec 321 17 952
spec 5295 5 5296
= 459 2621
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
spec 5302 1 952
+ 127 3018
= 3804 5306
spec 556 0 952
= 442 1
+ 163 17
= 5310 1
+ 142 4843
= 1 5312
= 5312 1
= 5312 143
refl 5306
law 5316
subst 5315 3018 0 4874 5317
subst 5314 3752 127 3754 5318
subst 5313 5306 127 5319 5317
= 162 487
imp 5321 89
imp 522 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 2685 5327
imp 5328 89
imp 2986 5329
imp 5330 89
imp 2680 1522
= 2686 487
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 290 5337
imp 5338 89
imp 2685 5339
imp 5340 89
imp 5332 5341
imp 5342 89
imp 5343 5270
imp 5331 5344
imp 708 281
= 5248 744
imp 5347 89
imp 2816 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 714 5353
imp 5354 89
imp 5346 5355
imp 5356 89
imp 708 1550
= 732 744
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 522 5363
imp 5364 89
imp 714 5365
imp 5366 89
imp 5358 5367
imp 5368 89
imp 5369 524
imp 5357 5370
all 5371
= 292 2508
imp 5373 89
imp 290 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 286 5379
imp 5380 89
imp 282 5381
imp 5382 89
= 1 744
imp 280 5384
= 326 2508
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 265 5390
imp 5391 89
imp 286 5392
imp 5393 89
imp 5385 5394
imp 5395 89
= 266 744
imp 5396 5397
imp 5383 5398
all 5399
all 5400
spec 552 127 952
spec 5401 17 5402
spec 5372 1 5403
spec 5345 5 5404
mp 5280 5405 952
mp 780 5406 952
subst 5311 127 5306 5320 5407
+ 1285 5
= 1 5310
= 5310 42
refl 349
law 5412
subst 5411 70 1285 4860 5413
subst 5410 349 5409 5414 5413
+ 5 1285
spec 1843 1285 1844
= 442 25
refl 3804
law 5419
subst 5418 70 1285 4860 5420
subst 5309 5416 5409 5417 5421
subst 5309 5409 349 5415 5422
subst 5309 349 5306 5408 5423
mp 5307 5308 5424
intro 5425
mp 558 5305 5426
intro 5427
mp 5304 952 5428
intro 5429
gen 5430
mp 5282 5297 5431
intro 5432
dne 5433
intro 5434
gen 5435
gen 5436
gen 5437
mp 565 5269 5438
intro 5439
imp 2680 280
+ 513 1
= 5442 487
imp 5443 89
imp 522 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 2685 5449
imp 5450 89
imp 5441 5451
imp 5452 89
imp 5343 296
imp 5453 5454
imp 2685 5455
imp 5369 527
imp 5357 5457
imp 714 5458
all 5459
imp 5397 89
imp 265 5461
imp 5462 89
imp 5396 5463
imp 5383 5464
imp 286 5465
all 5466
all 5467
spec 546 127 952
spec 5468 17 5469
spec 5460 5 5470
spec 5456 1 5471
mp 286 5472 3292
mp 303 5473 952
mp 337 5474 952
mp 267 952 952
intro 5476
intro 5477
mp 269 5475 5478
intro 5479
dne 5480
mp 267 952 5481
intro 5482
+ 291 5
= 5484 1
spec 3 1 952
= 5484 13
= 291 1
= 291 1285
subst 5489 17 0 952 1252
subst 5488 691 0 3756 5490
refl 266
law 5492
subst 5487 69 0 5491 5493
subst 5485 2 1 5486 5494
subst 5485 1 127 3303 5495
mp 267 952 5496
intro 5497
mp 3044 5483 5498
intro 5499
dne 5500
intro 5501
intro 5502
gen 5503
gen 5504
gen 5505
gen 5506
mp 553 5440 5507
intro 5508
mp 300 952 952
intro 5510
intro 5511
mp 302 952 5512
intro 5513
dne 5514
mp 286 5515 952
= 5484 142
imp 5517 89
imp 2409 5518
imp 5519 89
* 487 142
+ 5521 1
= 5522 744
imp 5523 89
imp 2816 5524
imp 5525 89
= 5 17
imp 5527 89
imp 4668 5528
= 1235 487
imp 5530 89
imp 718 5531
imp 5532 89
+ 5521 17
= 5534 744
imp 5535 89
imp 3339 5536
imp 5537 89
imp 3083 3135
imp 5538 5539
= 486 2508
imp 5541 89
all 5542
imp 5543 89
* 744 487
+ 5545 127
= 5546 2508
imp 5547 89
imp 5544 5548
imp 5549 89
= 487 5
imp 5551 4669
imp 5552 89
imp 3106 5553
imp 5550 5554
all 5555
* 2508 744
+ 5557 17
= 5558 2829
imp 5559 89
imp 3117 5560
imp 5561 89
= 744 5
imp 5563 530
imp 5564 89
imp 3132 5565
imp 5562 5566
all 5567
all 5568
spec 3164 127 3181
spec 5569 5 5570
spec 5556 1 5571
spec 5540 17 5572
mp 5533 5573 952
mp 3056 5574 952
mp 5527 952 952
intro 5576
intro 5577
mp 5529 5575 5578
intro 5579
dne 5580
subst 5526 5 17 5581 952
intro 5582
mp 3056 5583 3197
mp 518 952 5584
intro 5585
gen 5586
mp 3049 952 5587
intro 5588
dne 5589
intro 5590
mp 3050 5591 3211
intro 5592
mp 2409 5593 3219
intro 5594
mp 2685 3232 952
mp 3053 5595 5596
intro 5597
mp 293 952 952
intro 5599
intro 5600
mp 295 952 5601
intro 5602
dne 5603
mp 293 5598 5604
intro 5605
mp 290 952 952
intro 5607
intro 5608
mp 295 952 5609
intro 5610
dne 5611
mp 290 5606 5612
intro 5613
mp 296 5614 952
mp 5520 952 5615
intro 5616
gen 5617
mp 298 5516 5618
intro 5619
dne 5620
intro 5621
intro 5622
intro 5623
gen 5624
gen 5625
gen 5626
gen 5627
mp 547 5509 5628
intro 5629
= 487 208
imp 5631 89
all 5632
spec 236 142 952
spec 2545 142 2550
mp 2535 5635 2560
intro 3195
intro 5637
mp 517 952 5638
intro 5639
dne 5640
mp 512 5636 5641
mp 714 5634 5642
= 142 17
imp 528 89
imp 5644 5645
imp 5646 89
= 486 6
imp 5648 89
all 5649
imp 5650 89
* 208 142
+ 5652 127
= 5653 744
imp 5654 89
imp 5651 5655
imp 5656 89
* 208 17
+ 5658 5
= 5659 744
imp 5660 89
imp 188 5661
imp 5662 89
= 128 487
imp 5664 89
all 5665
imp 5666 89
= 3914 5
imp 5668 89
all 5669
imp 5670 89
= 8 744
imp 5672 89
all 5673
imp 5674 89
imp 5675 3107
imp 5671 5676
spec 229 142 952
spec 5677 17 5678
= 508 183
imp 5680 89
all 5681
imp 5682 89
* 6 127
+ 5684 17
= 5685 2508
+ 58 142
= 5687 2508
= 8 142
imp 5689 89
all 5690
imp 5691 89
imp 5688 5692
imp 5686 5693
imp 5683 5694
= 486 243
imp 5696 89
all 5697
imp 5698 89
* 183 5
+ 5700 127
= 5701 2829
* 183 1
+ 5703 487
= 5704 2829
imp 5705 219
imp 5702 5706
imp 5699 5707
all 5708
= 3068 485
imp 5710 89
all 5711
imp 5712 89
* 243 5
+ 5714 142
= 5715 3140
+ 248 17
= 5717 3140
imp 5718 219
imp 5716 5719
imp 5713 5720
all 5721
all 5722
= 494 3165
= 497 3165
imp 5725 219
imp 5724 5726
imp 492 5727
all 5728
all 5729
all 5730
v n11
= 494 5732
= 497 5732
imp 5734 219
imp 5733 5735
imp 492 5736
all 5737
all 5738
all 5739
all 5740
spec 506 744 952
spec 5741 1 5742
spec 5731 5 5743
spec 5723 127 5744
spec 5709 17 5745
spec 5695 142 5746
mp 188 5747 952
mp 5660 5748 952
mp 5654 5749 952
mp 5247 5679 5750
= 3068 183
imp 5752 89
all 5753
imp 5754 89
* 6 487
+ 5756 142
= 5757 2508
+ 58 17
= 5759 2508
imp 5760 5675
imp 5758 5761
imp 5755 5762
= 3091 243
imp 5764 89
all 5765
imp 5766 89
+ 5700 487
= 5768 2829
+ 5703 127
= 5770 2829
imp 5771 219
imp 5769 5772
imp 5767 5773
all 5774
s 2508
+ 5776 1
= 5777 485
imp 5778 89
all 5779
imp 5780 89
+ 5714 744
= 5782 3140
imp 5783 5719
imp 5781 5784
all 5785
all 5786
spec 5731 127 5743
spec 5787 5 5788
spec 5775 142 5789
spec 5763 17 5790
mp 5651 5791 952
mp 5654 5792 952
mp 5660 5793 952
mp 5667 5751 5794
mp 5644 952 5795
+ 5652 5
= 5653 5797
= 4252 42
imp 5799 5644
= 3903 13
imp 5801 5551
all 5802
spec 46 127 952
spec 5803 5 5804
spec 5800 5652 5805
= 5757 1
= 2508 1
= 5685 5759
refl 142
law 5810
subst 1550 142 17 5795 5811
refl 5659
law 5813
subst 5809 17 142 5812 5814
= 1 5685
subst 5816 5659 744 952 5814
subst 5808 5659 5797 5815 5817
subst 5807 744 5797 5818 952
mp 5798 5806 5819
mp 528 5796 5820
intro 5821
intro 5822
mp 5660 952 952
intro 5824
intro 5825
mp 5662 952 5826
intro 5827
dne 5828
mp 5660 5823 5829
intro 5830
mp 188 952 952
intro 5832
intro 5833
mp 5662 952 5834
intro 5835
dne 5836
mp 188 5831 5837
intro 5838
+ 1247 17
= 5840 2508
imp 5841 89
imp 2000 5842
imp 5843 89
subst 5844 487 208 952 952
mp 5663 5839 5845
intro 5846
mp 5654 952 952
intro 5848
intro 5849
mp 5656 952 5850
intro 5851
dne 5852
mp 5654 5847 5853
intro 5854
mp 5651 952 952
intro 5856
intro 5857
mp 5656 952 5858
intro 5859
dne 5860
mp 5651 5855 5861
intro 5862
= 3068 5
imp 5864 89
all 5865
imp 5866 89
+ 4931 142
= 5868 2508
imp 5869 89
imp 5867 5870
imp 5871 89
subst 5872 487 208 952 952
mp 5657 5863 5873
mp 5647 952 5874
intro 5875
gen 5876
mp 5633 5643 5877
intro 5878
dne 5879
intro 5880
intro 5881
gen 5882
gen 5883
gen 5884
gen 5885
gen 5886
gen 5887
mp 540 5630 5888
intro 5889
* 488 17
+ 5891 142
s 5892
+ 5893 1
= 5894 5892
imp 5895 89
all 5896
imp 5897 89
spec 196 494 952
* 488 5
+ 5900 127
+ 5901 1
= 5902 5892
imp 5903 89
all 5904
imp 5905 89
= 5894 5901
imp 5907 89
all 5908
imp 5909 89
* 3090 127
+ 5911 487
s 5912
+ 5913 1
* 3090 17
+ 5915 142
= 5914 5916
imp 5917 89
all 5918
imp 5919 89
+ 5916 1
= 5921 5
imp 5922 89
all 5923
imp 5924 89
= 5914 5
imp 5926 89
all 5927
imp 5928 89
imp 5925 5929
imp 5920 5930
* 5776 142
+ 5932 744
s 5933
+ 5934 1
= 5935 17
imp 5936 89
all 5937
imp 5938 89
= 5935 5
imp 5940 89
all 5941
imp 5942 89
imp 123 5943
imp 5939 5944
all 5945
s 494
spec 140 5947 952
spec 5946 497 5948
spec 5931 494 5949
+ 5891 488
+ 5951 1
= 5952 5901
imp 5953 89
all 5954
imp 5955 89
= 5894 5951
imp 5957 89
all 5958
imp 5959 89
+ 5911 3090
= 5914 5961
imp 5962 89
all 5963
imp 5964 89
+ 5961 1
= 5966 5
imp 5967 89
all 5968
imp 5969 89
imp 5970 5929
imp 5965 5971
+ 493 485
spec 5946 5973 5948
spec 5972 497 5974
+ 5891 485
+ 5976 1
= 5977 5951
imp 5978 89
all 5979
imp 5980 89
= 5894 5976
imp 5982 89
all 5983
imp 5984 89
+ 5911 488
= 5914 5986
imp 5987 89
all 5988
imp 5989 89
+ 5986 1
= 5991 5
imp 5992 89
all 5993
imp 5994 89
imp 5995 5929
imp 5990 5996
+ 493 243
spec 5946 5998 5948
spec 5997 5973 5999
= 5947 5998
= 5893 1
imp 6002 5929
spec 125 5947 952
spec 6003 5998 6004
= 1 5976
addS 493 127
law 6007
refl 5998
law 6009
subst 6006 5998 5947 6008 6010
mp 6001 6005 6011
mp 5985 6000 6012
+ 5891 1
= 6014 5891
imp 6015 89
all 6016
imp 6017 89
+ 5911 1
= 6019 5911
imp 6020 89
all 6021
imp 6022 89
+ 5911 5
= 5991 6024
imp 6025 89
all 6026
imp 6027 89
imp 5867 6028
imp 6023 6029
+ 5932 1
= 6031 5932
imp 6032 89
all 6033
imp 6034 89
+ 5932 17
+ 6036 1
+ 5932 5
= 6037 6038
imp 6039 89
all 6040
imp 6041 89
imp 123 6042
imp 6035 6043
all 6044
s 2829
* 6046 487
+ 6047 1
= 6048 127
imp 6049 89
all 6050
imp 6051 89
+ 6047 17
+ 6053 1
= 6054 150
imp 6055 89
all 6056
imp 6057 89
imp 123 6058
imp 6052 6059
all 6060
all 6061
spec 159 493 952
spec 6062 493 6063
spec 6045 243 6064
spec 6030 485 6065
spec 107 493 952
mp 6018 6066 6067
mp 492 6068 952
mp 5981 6013 6069
mp 5960 5975 6070
+ 5900 1
= 6072 5901
imp 6073 89
all 6074
imp 6075 89
= 5952 5900
imp 6077 89
all 6078
imp 6079 89
= 5966 5915
imp 6081 89
all 6082
imp 6083 89
+ 5915 1
= 6085 5
imp 6086 89
all 6087
imp 6088 89
imp 6089 5970
imp 6084 6090
+ 5932 5776
+ 6092 1
= 6093 17
imp 6094 89
all 6095
imp 6096 89
= 6093 5
imp 6098 89
all 6099
imp 6100 89
imp 123 6101
imp 6097 6102
all 6103
spec 140 5973 952
spec 6104 496 6105
spec 6091 497 6106
* 488 183
+ 6108 1
= 6109 5900
imp 6110 89
all 6111
imp 6112 89
= 5952 6108
imp 6114 89
all 6115
imp 6116 89
* 3090 243
= 5966 6118
imp 6119 89
all 6120
imp 6121 89
+ 6118 1
= 6123 5
imp 6124 89
all 6125
imp 6126 89
imp 6127 5970
imp 6122 6128
* 485 6
spec 6104 6130 6105
spec 6129 496 6131
= 5973 6130
= 5951 1
imp 6134 5970
spec 125 5973 952
spec 6135 6130 6136
= 1 6108
mulS 485 5
law 6139
refl 6130
law 6141
subst 6138 6130 5973 6140 6142
mp 6133 6137 6143
mp 6117 6132 6144
= 3068 488
imp 6146 89
all 6147
imp 6148 89
= 3091 3090
imp 6150 89
all 6151
imp 6152 89
* 3090 5
= 6123 6154
imp 6155 89
all 6156
imp 6157 89
imp 2000 6158
imp 6153 6159
= 5777 5776
imp 6161 89
all 6162
imp 6163 89
* 5776 17
+ 6165 1
* 5776 5
= 6166 6167
imp 6168 89
all 6169
imp 6170 89
imp 123 6171
imp 6164 6172
all 6173
+ 6046 1
= 6175 127
imp 6176 89
all 6177
imp 6178 89
* 6046 17
+ 6180 1
= 6181 163
imp 6182 89
all 6183
imp 6184 89
imp 123 6185
imp 6179 6186
all 6187
all 6188
spec 172 485 952
spec 6189 485 6190
spec 6174 6 6191
spec 6160 1 6192
spec 107 485 952
mp 6149 6193 6194
mp 201 6195 952
mp 6113 6145 6196
mp 6080 6107 6197
= 497 497
spec 6074 17 952
refl 497
law 6201
mp 6199 6200 6202
intro 6203
mp 6076 6198 6204
mp 5956 6071 6205
mp 5910 5950 6206
= 497 494
= 5901 1
imp 6209 5925
spec 125 497 952
spec 6210 494 6211
= 1 5892
refl 494
law 6214
subst 6213 494 487 952 6215
subst 6209 487 494 6216 952
mp 6208 6212 6217
mp 5906 6207 6218
mp 5898 5899 6219
intro 6220
mp 201 6221 2034
intro 6222
dne 6223
intro 6224
intro 6225
intro 6226
gen 6227
gen 6228
gen 6229
gen 6230
gen 6231
gen 6232
mp 507 5890 6233
intro 6234
imp 371 89
spec 225 1 952
spec 224 5 6237
imp 4452 1330
spec 221 5 952
spec 6239 1 6240
mp 215 6241 952
mp 219 6238 6242
spec 5217 1 5218
subst 371 1 5 952 1361
mp 119 6244 6245
mp 123 952 6246
intro 6247
mp 6236 6243 6248
intro 6249
gen 6250
gen 6251
mp 484 6235 6252
intro 6253
= 659 4360
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
= 2443 3366
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
spec 6266 1 952
= 461 459
spec 6256 5 952
+ 142 3073
= 1 6272
refl 459
law 6274
subst 6273 459 461 952 6275
mp 6270 6271 6276
intro 6277
mp 6258 6269 6278
intro 6279
mp 6268 952 6280
intro 6281
gen 6282
mp 464 952 6283
intro 6284
dne 6285
mp 6261 952 6286
intro 6287
gen 6288
mp 467 952 6289
intro 6290
dne 6291
intro 6292
gen 6293
gen 6294
gen 6295
mp 481 6254 6296
intro 6297
= 460 127
imp 6299 89
all 6300
imp 6301 89
+ 127 161
= 460 6303
imp 6304 89
all 6305
imp 6306 89
= 460 161
imp 6308 89
all 6309
imp 6310 89
= 581 4550
imp 6312 89
all 6313
imp 6314 89
= 581 142
imp 6316 89
all 6317
imp 6318 89
imp 6315 6319
imp 4594 6320
= 747 18
imp 6322 89
all 6323
imp 6324 89
= 747 17
imp 6326 89
all 6327
imp 6328 89
imp 6325 6329
imp 4635 6330
all 6331
spec 440 127 952
spec 6332 17 6333
spec 6321 163 6334
= 163 163
spec 6309 5 952
refl 163
law 6338
mp 6336 6337 6339
intro 6340
mp 6311 6335 6341
= 325 442
spec 6305 1 952
= 458 1
= 1 6303
refl 442
law 6347
subst 6346 442 443 952 6348
+ 0 458
= 1 6350
= 6350 1
+ 0 1247
spec 3 1247 952
= 6350 2
* 1 142
= 460 6356
spec 66 127 952
spec 6357 1 6358
refl 443
law 6360
subst 6355 325 1247 6359 6361
subst 6352 6353 1247 6354 6362
subst 6351 443 1247 6363 6361
subst 6345 1247 443 6364 6359
subst 6345 443 442 6349 6365
mp 6343 6344 6366
intro 6367
mp 6307 6342 6368
mp 6302 952 6369
intro 6370
gen 6371
mp 446 952 6372
intro 6373
dne 6374
mp 423 952 6375
intro 6376
gen 6377
mp 449 952 6378
intro 6379
dne 6380
intro 6381
gen 6382
gen 6383
mp 457 6298 6384
intro 6385
= 325 4389
imp 6387 89
all 6388
imp 6389 89
= 460 17
imp 6391 89
all 6392
imp 6393 89
= 460 18
imp 6395 89
all 6396
imp 6397 89
imp 6398 2930
imp 6394 6399
= 581 17
imp 6401 89
all 6402
imp 6403 89
= 581 18
imp 6405 89
all 6406
imp 6407 89
imp 6408 4594
imp 6404 6409
all 6410
spec 435 17 952
spec 6411 1 6412
spec 6400 5 6413
mp 431 6414 952
spec 1843 1 1844
subst 2930 8 13 6416 952
mp 6390 6415 6417
intro 6418
intro 6419
gen 6420
gen 6421
gen 6422
mp 441 6386 6423
intro 6424
= 460 612
imp 6426 89
all 6427
= 581 127
imp 6429 89
all 6430
imp 6431 89
+ 4762 1
= 6433 142
imp 6434 89
all 6435
imp 6436 89
refl 17
law 6438
subst 323 17 0 952 6439
spec 102 142 952
subst 4635 0 17 6440 6441
intro 6442
= 128 0
imp 6444 89
all 6445
imp 6446 89
spec 418 17 952
+ 0 142
= 4493 6449
imp 6450 89
all 6451
imp 6452 89
+ 0 5
= 4964 6454
imp 6455 89
all 6456
imp 6457 89
= 143 0
imp 6459 89
all 6460
imp 6461 89
imp 6458 6462
+ 4563 1
= 6464 18
imp 6465 89
all 6466
imp 6467 89
imp 6468 5144
all 6469
spec 181 17 952
spec 6470 0 6471
spec 6463 127 6472
= 6433 6449
imp 6474 89
all 6475
imp 6476 89
= 4493 4762
imp 6478 89
all 6479
imp 6480 89
+ 487 142
= 4507 6482
imp 6483 89
all 6484
imp 6485 89
+ 6482 1
= 6487 5
imp 6488 89
all 6489
imp 6490 89
imp 6491 4519
imp 6486 6492
+ 0 127
spec 4534 612 4535
spec 6493 6494 6495
= 580 612
= 4492 1
imp 6498 4519
spec 125 580 952
spec 6499 612 6500
= 1 4762
spec 4253 17 4254
refl 612
law 6504
subst 6502 612 580 6503 6505
mp 6497 6501 6506
mp 6481 6496 6507
= 143 6449
imp 6509 89
all 6510
imp 6511 89
= 6487 487
imp 6513 89
all 6514
imp 6515 89
imp 4549 6491
imp 6516 6517
+ 744 487
+ 6519 1
= 6520 17
imp 6521 89
all 6522
imp 6523 89
= 6520 5
imp 6525 89
all 6526
imp 6527 89
imp 123 6528
imp 6524 6529
all 6530
spec 140 612 952
spec 6531 127 6532
spec 6518 6494 6533
mp 6437 6534 952
= 127 6494
imp 3084 4549
spec 125 127 952
spec 6537 6494 6538
= 1 6449
spec 3 127 952
refl 6494
law 6542
subst 6540 6494 127 6541 6543
mp 6536 6539 6544
mp 6512 6535 6545
mp 6477 6508 6546
mp 6453 6473 6547
mp 6447 6448 6548
mp 280 6443 6549
intro 6550
= 3079 142
imp 6552 89
all 6553
imp 6554 89
= 6433 578
imp 6556 89
all 6557
imp 6558 89
= 6487 4915
imp 6560 89
all 6561
imp 6562 89
+ 4915 1
= 6564 5
imp 6565 89
all 6566
imp 6567 89
imp 6568 6491
imp 6563 6569
spec 6531 460 6532
spec 6570 127 6571
= 612 460
= 4762 1
imp 6574 6491
spec 125 612 952
spec 6575 460 6576
= 1 578
refl 460
law 6579
subst 6578 460 612 952 6580
mp 6573 6577 6581
mp 6559 6572 6582
= 5248 142
imp 6584 89
all 6585
imp 6586 89
= 3079 3073
imp 6588 89
all 6589
imp 6590 89
= 6564 3096
imp 6592 89
all 6593
imp 6594 89
+ 3096 1
= 6596 5
imp 6597 89
all 6598
imp 6599 89
imp 6600 6568
imp 6595 6601
+ 3860 1
= 6603 17
imp 6604 89
all 6605
imp 6606 89
= 6603 5
imp 6608 89
all 6609
imp 6610 89
imp 123 6611
imp 6607 6612
all 6613
spec 140 460 952
spec 6614 458 6615
spec 6602 127 6616
= 3914 744
imp 6618 89
all 6619
imp 6620 89
= 6564 745
imp 6622 89
all 6623
imp 6624 89
imp 123 6625
imp 6621 6626
= 4162 2508
imp 6628 89
all 6629
imp 6630 89
+ 3868 1
= 6632 2830
imp 6633 89
all 6634
imp 6635 89
imp 123 6636
imp 6631 6637
all 6638
= 4217 127
imp 6640 89
all 6641
imp 6642 89
+ 3865 1
= 6644 163
imp 6645 89
all 6646
imp 6647 89
imp 123 6648
imp 6643 6649
all 6650
all 6651
spec 172 142 952
spec 6652 142 6653
spec 6639 1 6654
spec 6627 5 6655
spec 107 142 952
mp 4560 6656 6657
mp 219 6658 6242
mp 6591 6617 6659
= 458 127
= 3073 1
imp 6662 6600
spec 125 458 952
spec 6663 127 6664
mp 6661 6665 952
mp 6587 6660 6666
mp 6555 6583 6667
mp 6437 6551 6668
mp 6432 952 6669
intro 6670
= 747 142
imp 6672 89
all 6673
imp 6674 89
spec 6673 1 952
= 4360 4762
+ 1 745
= 6678 4252
= 745 142
imp 6679 6680
+ 1 3868
= 6682 13
= 3868 5
imp 6683 6684
all 6685
spec 46 581 952
spec 6686 127 6687
spec 6681 142 6688
= 746 1
+ 3073 581
+ 3096 745
= 6692 1
* 487 25
* 744 150
= 6695 1
= 6695 747
refl 6694
law 6698
subst 6697 25 5 952 6699
subst 6696 578 4762 952 6700
= 1 6695
* 744 128
+ 3096 747
= 6703 6704
* 2508 8
+ 2830 2832
= 6706 6707
all 6708
spec 74 487 952
spec 6709 17 6710
spec 6705 1 6711
subst 6702 6694 6691 6712 6699
subst 6693 6694 4762 6701 6713
= 746 6678
= 1 3096
refl 3073
law 6717
subst 6716 3073 142 952 6718
refl 4360
law 6720
subst 6715 142 3073 6719 6721
subst 6690 6691 4762 6714 6722
mp 6677 6689 6723
mp 6429 6676 6724
intro 6725
mp 6675 952 6726
intro 6727
gen 6728
mp 122 952 6729
intro 6730
dne 6731
mp 6432 952 6732
intro 6733
mp 215 6671 6734
intro 6735
dne 6736
mp 6432 952 6737
intro 6738
gen 6739
mp 6428 952 6740
intro 6741
dne 6742
mp 6394 952 6743
intro 6744
gen 6745
mp 422 952 6746
intro 6747
dne 6748
intro 6749
intro 6750
gen 6751
gen 6752
gen 6753
mp 436 6425 6754
intro 6755
spec 229 1 952
spec 228 0 6757
mp 417 6758 952
mp 112 6759 5159
intro 6760
gen 6761
mp 419 6756 6762
intro 6763
spec 2169 1 952
subst 343 5 399 952 1072
subst 1107 399 5 6766 1142
mp 404 6765 6767
intro 6768
mp 2171 952 6769
intro 6770
gen 6771
mp 402 952 6772
intro 6773
dne 6774
intro 6775
mp 408 952 6776
spec 1619 1 952
subst 2114 381 5 952 1140
subst 529 381 399 1142 6779
mp 400 6778 6780
intro 6781
mp 1621 952 6782
intro 6783
gen 6784
mp 406 952 6785
intro 6786
dne 6787
intro 6788
mp 409 6777 6789
intro 6790
gen 6791
mp 413 6764 6792
intro 6793
= 8 51
imp 6795 89
all 6796
imp 6797 89
spec 228 51 6757
spec 367 1 952
spec 366 51 6800
mp 390 952 952
intro 6802
intro 6803
mp 392 952 6804
intro 6805
dne 6806
spec 241 51 952
mp 376 6807 6808
mp 380 952 952
intro 6810
intro 6811
mp 388 6809 6812
intro 6813
dne 6814
mp 380 6801 6815
mp 6798 6799 6816
mp 235 6817 5164
intro 6818
intro 6819
gen 6820
gen 6821
mp 398 6794 6822
intro 6823
+ 1846 1
= 6825 1090
imp 6826 89
all 6827
imp 6828 89
= 4964 18
imp 6830 89
all 6831
imp 6832 89
imp 6833 4482
all 6834
spec 181 5 952
spec 6835 1 6836
spec 179 51 6837
= 184 1090
imp 6839 89
all 6840
imp 6841 89
= 6825 183
imp 6843 89
all 6844
imp 6845 89
+ 127 51
+ 6847 1
= 6848 243
imp 6849 89
all 6850
imp 6851 89
= 6848 5
imp 6853 89
all 6854
imp 6855 89
imp 2000 6856
imp 6852 6857
+ 142 51
+ 6859 1
= 6860 17
imp 6861 89
all 6862
imp 6863 89
= 6860 5
imp 6865 89
all 6866
imp 6867 89
imp 123 6868
imp 6864 6869
all 6870
spec 140 1090 952
spec 6871 6 6872
spec 6858 1088 6873
= 1090 6
imp 1848 6856
spec 125 1090 952
spec 6876 6 6877
= 1 183
refl 6
law 6880
subst 6879 6 1129 1865 6881
subst 1848 1129 6 6882 1845
mp 6875 6878 6883
mp 6846 6874 6884
= 7 1090
imp 6886 89
all 6887
imp 6888 89
imp 201 2000
imp 5683 6890
spec 4337 208 4338
spec 6891 1088 6892
mp 188 6893 952
= 208 1088
= 6 1
imp 6896 201
spec 125 208 952
spec 6897 1088 6898
= 1 1090
refl 1088
law 6901
subst 6900 1088 231 1094 6902
= 1090 1
s 1032
= 1850 208
add0 1
law 6907
refl 6905
law 6909
subst 6906 1032 1 6908 6910
addS 1 0
law 6912
subst 6904 6905 208 6911 6913
subst 6900 1088 208 6914 6902
subst 6896 1088 231 1094 6915
subst 6896 231 1088 6903 6916
mp 6895 6899 6917
mp 6889 6894 6918
mp 6842 6885 6919
mp 6829 6838 6920
intro 6921
gen 6922
gen 6923
mp 368 6824 6924
intro 6925
= 266 142
imp 6927 89
imp 265 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 235 6936
spec 278 5 952
spec 6937 1 6938
mp 235 6939 5164
imp 337 89
all 6941
imp 6942 89
imp 5343 89
all 6944
imp 6945 89
spec 6944 1 952
imp 296 5343
imp 527 5369
all 6949
imp 5463 5396
all 6951
all 6952
spec 341 127 952
spec 6953 17 6954
spec 6950 5 6955
spec 6948 1 6956
mp 270 6957 952
mp 337 6947 6958
intro 6959
mp 6946 952 6960
intro 6961
gen 6962
mp 272 952 6963
intro 6964
dne 6965
mp 6943 952 6966
intro 6967
gen 6968
mp 275 6940 6969
intro 6970
dne 6971
mp 363 952 6972
intro 6973
= 5 5
imp 206 6975
+ 59 17
= 6977 17
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 201 6982
imp 6983 89
imp 235 6984
imp 6985 89
imp 6976 6986
imp 6987 89
spec 361 5 952
intro 1072
mp 6976 952 6990
spec 2238 1 2239
mp 235 6992 952
mp 2236 6993 1370
intro 6994
dne 6995
intro 6996
mp 6985 6991 6997
intro 6998
mp 6988 6989 6999
intro 7000
mp 363 952 7001
intro 7002
mp 207 6974 7003
intro 7004
dne 7005
gen 7006
gen 7007
mp 365 6926 7008
intro 7009
spec 2238 17 2239
= 231 183
imp 7012 89
all 7013
imp 7014 89
imp 201 235
imp 7015 7016
spec 2548 208 2549
spec 7017 17 7018
spec 2556 1 2557
mp 112 7020 5159
mp 241 7019 7021
mp 265 952 952
intro 7023
intro 7024
mp 269 952 7025
intro 7026
dne 7027
mp 265 7022 7028
mp 286 7011 7029
mp 3285 7030 6440
intro 7031
dne 7032
intro 7033
mp 324 952 7034
mp 265 952 7028
spec 328 5 952
mp 269 952 5478
intro 7038
dne 7039
mp 267 7037 7040
intro 7041
mp 330 7036 7042
intro 7043
intro 7044
mp 334 7035 7045
intro 7046
intro 7047
gen 7048
gen 7049
gen 7050
gen 7051
mp 342 7010 7052
intro 7053
imp 5282 89
imp 527 89
all 7056
imp 7057 89
imp 2685 7058
imp 7059 89
imp 2681 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
spec 7063 5 952
imp 296 5453
imp 527 5357
all 7068
imp 5463 5383
all 7070
all 7071
spec 307 127 952
spec 7072 17 7073
spec 7069 5 7074
spec 7067 1 7075
mp 270 7076 952
mp 303 7066 7077
intro 7078
mp 7065 952 7079
intro 7080
gen 7081
mp 272 952 7082
intro 7083
dne 7084
mp 7055 952 7085
intro 7086
gen 7087
mp 275 6940 7088
intro 7089
dne 7090
mp 320 952 7091
intro 7092
imp 206 2959
+ 3014 1
= 7095 17
imp 7096 89
imp 348 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 235 7102
imp 7103 89
imp 7094 7104
imp 7105 89
spec 318 0 952
mp 7094 952 3011
mp 7103 7108 6997
intro 7109
mp 7106 7107 7110
intro 7111
mp 320 952 7112
intro 7113
mp 207 7093 7114
intro 7115
dne 7116
gen 7117
gen 7118
mp 322 7054 7119
intro 7120
mp 282 952 7034
spec 297 1 952
mp 270 7123 952
intro 7124
intro 7125
mp 300 7122 7126
intro 7127
intro 7128
gen 7129
gen 7130
gen 7131
gen 7132
mp 308 7121 7133
intro 7134
spec 236 1 952
mp 235 7136 952
imp 5276 89
all 7138
imp 7139 89
imp 5288 89
all 7141
imp 7142 89
subst 343 5 208 952 1072
= 7 183
imp 7145 89
all 7146
imp 7147 89
+ 5703 5
= 7149 142
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7148 7154
imp 7155 89
imp 7156 89
all 7157
spec 260 1 952
spec 259 17 7159
= 7 485
imp 7161 89
all 7162
imp 7163 89
+ 5714 1
= 7165 487
imp 7166 89
imp 7164 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
= 7 488
imp 7176 89
all 7177
imp 7178 89
+ 493 1
= 7180 744
imp 7181 89
imp 7179 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
spec 7188 1 952
= 184 243
imp 7192 89
all 7193
imp 7194 89
imp 7195 7151
imp 7196 89
spec 7170 5 952
mp 7195 952 952
mp 7150 7199 952
intro 7200
mp 7197 7198 7201
intro 7202
mp 7172 7191 7203
intro 7204
mp 7190 952 7205
intro 7206
gen 7207
mp 7152 952 7208
intro 7209
dne 7210
intro 7211
mp 7153 952 952
intro 7213
intro 7214
mp 7155 952 7215
intro 7216
dne 7217
mp 7153 7212 7218
intro 7219
mp 7148 952 952
intro 7221
intro 7222
mp 7155 952 7223
intro 7224
dne 7225
mp 7148 7220 7226
intro 7227
mp 7156 7228 952
mp 7175 952 7229
intro 7230
gen 7231
mp 7158 7160 7232
intro 7233
dne 7234
subst 7143 208 5 7144 7235
mp 7140 952 7236
intro 7237
gen 7238
mp 211 7137 7239
intro 7240
dne 7241
intro 7242
gen 7243
gen 7244
mp 279 7135 7245
intro 7246
= 249 183
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 247 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 259 7257
all 7258
= 7149 0
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7148 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
ind 259
+ 58 0
= 7271 0
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 241 7276
imp 7277 89
spec 7267 0 952
spec 241 1 952
mp 241 952 7280
* 208 0
+ 7282 0
= 7283 0
spec 7273 0 952
* 6 0
+ 7286 0
= 7287 1
mul0 208
law 7289
add0 7282
law 7291
subst 7288 7282 0 7290 7292
mp 7284 7285 7293
intro 7294
mp 7275 7281 7295
intro 7296
mp 7278 7279 7297
intro 7298
mp 7269 7270 7299
+ 496 5
= 7301 243
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
imp 7164 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
mp 253 952 952
intro 7312
intro 7313
mp 255 952 7314
intro 7315
dne 7316
* 488 1
+ 7318 5
= 7319 485
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7179 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
= 6 243
imp 7330 89
s 183
+ 7332 1
= 7333 485
imp 7334 89
all 7335
imp 7336 89
+ 496 183
= 7338 243
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
spec 7327 6 952
= 184 485
imp 7347 89
all 7348
imp 7349 89
imp 1842 89
s 243
+ 7352 1
= 7353 5
imp 7354 89
all 7355
imp 7356 89
imp 7351 7357
imp 2000 7358
spec 225 6 952
spec 7359 243 7360
mp 7350 7361 952
mp 7331 7362 952
mp 7337 952 7363
+ 248 6
= 7365 183
spec 7340 1 952
+ 493 183
= 7368 1
s 249
+ 493 17
s 7371
= 7372 208
refl 7370
law 7374
subst 7373 249 17 952 7375
addS 248 5
law 7377
subst 7369 7370 183 7376 7378
mp 7366 7367 7379
intro 7380
mp 7342 7364 7381
intro 7382
mp 7345 7346 7383
intro 7384
mp 7329 952 7385
intro 7386
+ 496 0
= 7388 243
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
imp 2539 7393
imp 7394 89
spec 7327 0 952
spec 241 127 952
mp 2539 952 7397
* 243 208
+ 7399 0
= 7400 183
spec 7390 208 952
+ 6130 0
= 7403 1
+ 248 243
= 5973 1
+ 64 1
+ 64 183
= 7407 7408
= 1 485
subst 6879 6 243 952 6881
refl 243
law 7412
subst 7410 243 6 7411 7413
+ 58 6
refl 7415
law 7416
subst 7409 6 243 7414 7417
subst 7406 7365 183 7379 7418
mulS 243 1
law 7420
add0 7399
law 7422
subst 7404 7399 7405 7421 7423
subst 7404 7405 183 7419 7424
mp 7401 7402 7425
intro 7426
mp 7392 7398 7427
intro 7428
mp 7395 7396 7429
intro 7430
mp 7329 952 7431
intro 7432
mp 7331 7387 7433
intro 7434
dne 7435
mp 7329 952 7436
intro 7437
gen 7438
mp 252 7317 7439
intro 7440
dne 7441
intro 7442
mp 247 952 952
intro 7444
intro 7445
mp 255 952 7446
intro 7447
dne 7448
mp 247 7443 7449
mp 7311 952 7450
intro 7451
gen 7452
mp 258 952 7453
intro 7454
dne 7455
intro 7456
gen 7457
mp 7259 7300 7458
gen 7459
mp 261 7247 7460
intro 7461
gen 7021
mp 242 7462 7463
intro 7464
spec 213 1 952
mp 207 7466 6995
intro 7467
gen 7468
mp 237 7465 7469
intro 7470
spec 4337 1 4338
spec 4391 5 7472
imp 530 2000
imp 136 7474
spec 225 5 952
spec 7475 1 7476
mp 123 7477 952
mp 202 7478 952
mp 201 7473 7479
mp 219 7480 952
mp 4416 4417 7481
intro 7482
dne 7483
intro 7484
intro 7485
gen 7486
gen 7487
mp 230 7471 7488
intro 7489
mp 207 7466 952
= 486 127
imp 7492 89
all 7493
imp 7494 89
spec 7493 1 952
+ 485 5
= 7497 1
= 1 148
refl 150
law 7500
subst 7499 150 17 952 7501
subst 323 17 150 7502 6439
= 7497 143
+ 51 3959
+ 127 208
+ 142 6
= 1 7507
= 7507 1
+ 127 231
+ 142 1129
= 7511 1
+ 51 128
+ 51 4550
= 7514 231
spec 4253 1 4254
refl 7513
law 7517
subst 7515 128 3959 7516 7518
+ 142 231
+ 51 143
= 7520 7521
+ 487 8
+ 5 3902
= 7523 7524
all 7525
spec 34 127 952
spec 7526 51 7527
spec 7522 1 7528
subst 7512 7513 7505 7519 7529
= 7507 143
refl 7506
law 7532
subst 7531 208 231 6916 7533
subst 7509 7510 7505 7530 7534
subst 7508 7506 7505 7535 7533
+ 51 127
+ 7537 1
+ 51 142
+ 7539 5
= 7540 1
+ 7539 1
= 7542 7521
spec 1783 127 1784
spec 7543 1 7544
subst 7541 7513 7505 7519 7545
= 7497 13
= 485 1
spec 4253 51 4254
= 1 6859
= 6859 1
s 3752
s 4803
= 7553 208
refl 7552
law 7555
subst 7554 3752 127 3754 7556
addS 127 0
law 7558
subst 7551 7552 243 7557 7559
refl 6847
law 7561
subst 7550 6847 243 7560 7562
subst 7548 6847 7537 7549 7563
refl 508
law 7565
subst 7547 243 7537 7564 7566
subst 7498 7538 7505 7546 7567
subst 7498 7505 7506 7536 7568
subst 7504 208 5 7144 7569
subst 7498 150 17 7503 7570
mp 2402 7496 7571
intro 7572
mp 7495 952 7573
intro 7574
gen 7575
mp 211 7491 7576
intro 7577
dne 7578
mp 2405 952 7579
intro 7580
= 127 128
subst 7582 0 1 1370 4681
subst 4668 25 5 952 7583
mp 37 952 7584
intro 7585
dne 7586
mp 2405 952 7587
intro 7588
mp 207 7581 7589
intro 7590
dne 7591
mp 2405 952 7592
intro 7593
gen 7594
mp 122 952 7595
intro 7596
dne 7597
intro 7598
intro 7599
gen 7600
gen 7601
mp 226 7490 7602
intro 7603
imp 201 89
= 8 183
imp 7606 89
all 7607
imp 7608 89
imp 7605 7609
all 7610
imp 221 7611
all 7612
imp 112 89
imp 7614 417
all 7615
ind 221
mp 112 952 5159
intro 7618
dne 7619
intro 7620
gen 7621
mp 7616 7617 7622
= 25 243
imp 7624 89
all 7625
imp 7626 89
= 8 485
imp 7628 89
all 7629
imp 7630 89
spec 190 1 952
spec 189 17 7632
imp 4328 89
imp 7634 5692
spec 7635 1 952
imp 4328 5651
spec 190 17 952
spec 7637 1 7638
mp 136 7639 952
subst 2543 208 5 7144 7640
mp 2405 952 7641
intro 7642
mp 4452 7636 7643
mp 1330 7633 7644
subst 7631 208 5 7144 7645
mp 7627 952 7646
intro 7647
gen 7648
mp 211 7491 7649
intro 7650
dne 7651
mp 7609 952 7652
intro 7653
= 8 243
imp 7655 89
all 7656
imp 7657 89
spec 112 6 952
subst 7658 0 1 1370 7659
mp 7609 952 7660
intro 7661
mp 207 7654 7662
intro 7663
dne 7664
intro 7665
gen 7666
intro 7667
gen 7668
mp 7613 7623 7669
mp 222 7604 7670
intro 7671
= 208 0
imp 7673 89
= 6 208
imp 7675 89
all 7676
imp 7677 89
imp 7674 7678
imp 213 7679
all 7680
imp 2959 89
= 0 208
imp 7683 89
all 7684
imp 7685 89
imp 7682 7686
ind 213
mp 2959 952 3010
intro 7689
dne 7690
intro 7691
mp 7687 7688 7692
= 208 208
spec 7676 1 952
refl 208
law 7696
mp 7694 7695 7697
intro 7698
intro 7699
intro 7700
gen 7701
mp 7681 7693 7702
mp 214 7672 7703
intro 7704
mp 201 7473 952
spec 125 1 952
spec 124 5 7707
mp 371 7708 3724
mp 219 7706 7709
mp 4416 4417 7710
intro 7711
intro 7712
gen 7713
gen 7714
mp 205 7705 7715
intro 7716
nz 1
law 7718
+ 5 208
= 7720 1849
+ 1 6
= 7722 1032
= 6 0
imp 7723 7724
+ 1 183
= 7726 13
= 183 5
imp 7727 7728
all 7729
spec 46 208 952
spec 7730 0 7731
spec 7725 5 7732
+ 17 6
= 7734 1
+ 183 5
= 7736 1
subst 7737 5 1849 4774 952
+ 51 13
= 1 7736
+ 1755 5
= 7741 1
+ 51 18
= 7743 231
refl 1083
law 7745
subst 7744 8 13 6416 7746
spec 1780 1 1785
subst 7742 1083 7739 7747 7748
= 7736 13
refl 7
law 7751
subst 7750 6 1129 1865 7752
subst 7737 1781 7739 7749 7753
subst 7740 7 7739 7754 7752
+ 17 1129
= 7756 1
spec 1768 1 1774
subst 7757 1083 7739 7747 7758
= 7734 25
refl 7720
law 7761
subst 7760 208 231 6916 7762
subst 7735 1082 7739 7759 7763
subst 7735 7739 7 7755 7764
subst 7735 7 1849 7738 7765
mp 7721 7733 7766
mp 7673 7719 7767
mp 89 952 7768
intro 7769
gen 7770
mp 194 952 7771
intro 7772
dne 7773
intro 7774
gen 7775
mp 197 7717 7776
intro 7777
spec 5681 1 952
+ 243 5
= 7780 208
subst 343 5 25 4654 1072
= 7780 1
+ 51 42
s 25
s 150
= 1 7786
= 7786 1
+ 42 51
+ 639 51
= 7790 1
+ 1 1755
spec 1084 17 1086
+ 1 1846
+ 5 6847
= 7795 8
spec 3960 51 3961
refl 7794
law 7798
subst 7796 1846 1755 7797 7799
= 4418 1770
spec 22 17 1101
spec 7801 51 7802
subst 7791 7794 7792 7800 7803
subst 7791 7792 7784 7793 7804
s 42
= 1 7790
+ 42 0
s 7808
+ 639 0
s 7810
= 7811 208
add0 42
law 7813
refl 7809
law 7815
subst 7812 7808 42 7814 7816
addS 42 0
law 7818
subst 7791 7809 7806 7817 7819
refl 7789
law 7821
subst 7807 7789 7806 7820 7822
= 7786 208
refl 7785
law 7825
subst 7824 25 42 3962 7826
subst 7788 7806 7789 7823 7827
subst 7788 7789 7784 7805 7828
subst 7787 7785 7784 7829 7826
+ 7537 5
= 7831 1
+ 51 150
= 7833 231
refl 1767
law 7835
subst 7834 25 42 3962 7836
= 7538 7513
spec 1783 17 1784
spec 7838 1 7839
subst 7832 1767 7784 7837 7840
= 7780 13
= 243 1
= 1 6847
= 6847 1
= 7552 208
refl 1852
law 7847
subst 7846 1851 17 3744 7848
addS 17 0
law 7850
subst 7845 1852 183 7849 7851
refl 1846
law 7853
subst 7844 1846 183 7852 7854
subst 7843 1846 1755 7797 7855
refl 184
law 7857
subst 7842 183 1755 7856 7858
subst 7783 1779 7784 7841 7859
subst 7783 7784 7785 7830 7860
subst 7781 25 5 7782 7861
mp 185 7779 7862
intro 7863
mp 5683 952 7864
intro 7865
gen 7866
mp 122 952 7867
intro 7868
dne 7869
intro 7870
gen 7871
gen 7872
mp 191 7778 7873
intro 7874
spec 145 1 952
+ 128 5
= 7877 18
= 4964 128
= 4550 127
imp 7879 7880
= 4562 8
= 4561 5
imp 7882 7883
all 7884
spec 40 128 952
spec 7885 17 7886
spec 7881 5 7887
+ 4550 17
= 7889 1
+ 1 639
+ 148 5
= 1 7892
= 7892 1
+ 577 5
= 7895 1
+ 5 3959
spec 1772 1 1773
spec 32 127 7898
+ 17 4550
= 7900 25
refl 1770
law 7902
subst 7901 128 3959 7516 7903
+ 17 143
= 4427 7905
spec 1896 127 1897
spec 7906 1 7907
subst 7896 1770 7897 7904 7908
subst 7896 7897 7891 7899 7909
= 7892 13
refl 174
law 7912
subst 7911 150 639 4255 7913
subst 7894 4418 7891 7910 7914
subst 7893 174 7891 7915 7913
+ 3959 5
+ 4302 17
= 7918 1
+ 1 150
+ 5 148
= 7921 8
refl 7920
law 7923
subst 7922 150 639 4255 7924
+ 4302 1
= 7926 4947
spec 22 127 1101
spec 7927 5 7928
subst 7919 7920 7891 7925 7929
= 7889 42
refl 7877
law 7932
subst 7931 128 3959 7516 7933
subst 7890 7917 7891 7930 7934
subst 7890 7891 174 7916 7935
subst 7890 174 18 952 7936
mp 7878 7888 7937
mp 129 7876 7938
intro 7939
mp 147 952 7940
intro 7941
gen 7942
mp 177 952 7943
intro 7944
dne 7945
intro 7946
gen 7947
gen 7948
gen 7949
mp 182 7875 7950
intro 7951
* 487 127
+ 7953 1
= 7954 161
imp 7955 89
all 7956
imp 7957 89
* 744 142
+ 7959 1
= 7960 7953
imp 7961 89
all 7962
imp 7963 89
* 5 127
+ 7965 460
+ 7953 7966
= 7967 161
spec 7962 7966 952
* 17 142
+ 7970 64
+ 7959 7971
= 7972 1247
= 1 4575
refl 4563
law 7975
subst 7974 4563 142 952 7976
subst 1550 142 4563 7977 5811
* 4575 5
+ 7970 7979
+ 7959 7980
* 4575 1
= 7981 7982
= 1 4550
refl 128
law 7985
subst 7984 128 17 952 7986
subst 323 17 128 7987 6439
= 7981 1
* 127 487
+ 7965 7990
+ 4931 7991
+ 64 7992
* 4563 128
* 4575 4550
= 1 7995
= 7995 1
* 4309 3959
+ 17 744
* 7999 4302
= 8000 1
+ 64 7965
+ 4931 7990
+ 8002 8003
+ 1245 7970
* 142 744
+ 4937 8006
+ 8005 8007
= 8008 1
+ 7965 8003
+ 64 8010
+ 7970 8007
+ 1245 8012
+ 1245 1
= 8013 8014
+ 7970 4942
+ 7970 1
+ 4937 8017
= 8016 8018
+ 7990 8
+ 7990 1
+ 5 8021
= 8020 8022
all 8023
spec 34 7965 952
spec 8024 4931 8025
spec 8019 7990 8026
refl 8011
law 8028
subst 8015 8010 7992 8027 8029
+ 8005 1
+ 1245 8017
= 8031 8032
* 17 127
+ 8034 5
+ 8035 1
+ 8034 8
= 8036 8037
all 8038
spec 23 64 952
spec 8039 7965 8040
spec 8033 8003 8041
subst 8009 8011 7993 8030 8042
* 5 3959
* 487 3959
+ 8044 8045
* 17 4302
* 744 4302
+ 8047 8048
= 8049 1
+ 8002 8045
+ 8005 8048
= 8052 8031
= 8048 1
+ 581 7953
+ 745 7959
= 8056 1
+ 4931 7953
+ 4937 7959
= 8059 4942
spec 4974 127 4975
refl 8058
law 8062
subst 8060 7953 7990 8061 8063
+ 1 7959
= 8056 8065
refl 8055
law 8067
subst 8066 581 4931 4976 8068
subst 8057 8058 8003 8064 8069
* 744 8
+ 745 747
= 8071 8072
spec 6709 1 6710
spec 8073 127 8074
subst 8054 8055 8003 8070 8075
refl 8051
law 8077
subst 8053 8045 8003 8076 8078
+ 1 8048
= 8049 8080
= 8047 1
+ 59 7965
+ 69 7970
+ 1 7970
= 8084 8085
= 70 1285
spec 66 5 952
spec 8087 1 8088
refl 8083
law 8090
subst 8086 59 64 8089 8091
* 127 8
+ 163 325
= 8093 8094
all 8095
spec 74 5 952
spec 8096 1 8097
spec 72 127 8098
subst 8082 8083 8002 8092 8099
refl 8046
law 8101
subst 8081 8044 8002 8100 8102
subst 8050 8051 8004 8079 8103
* 7999 1
+ 70 747
= 8105 8106
* 150 1
+ 325 59
= 8108 8109
all 8110
spec 80 5 952
spec 8111 487 8112
spec 8107 3959 8113
subst 8001 8046 8004 8104 8114
subst 8001 8004 7993 8043 8115
* 4309 128
* 7999 4550
= 8118 8105
refl 8117
law 8120
subst 8119 128 3959 7516 8121
* 1 4550
= 7995 8123
spec 4032 5 4033
refl 7994
law 8126
subst 8124 4563 4309 8125 8127
subst 7997 8117 7998 8122 8128
subst 7997 7998 7993 8116 8129
subst 7996 7994 7993 8130 8127
+ 4931 7965
+ 64 8132
+ 7990 8133
+ 4937 7970
+ 1245 8135
+ 8006 8136
= 8137 1
+ 7990 8132
+ 64 8139
+ 8006 8135
+ 1245 8141
= 8142 8014
= 8141 1
+ 7990 7965
+ 4931 8145
+ 8006 7970
+ 4937 8147
= 8148 4942
+ 8006 1
+ 1 8006
= 8150 8151
spec 15 7990 952
spec 8152 7965 8153
refl 8146
law 8155
subst 8149 8145 7991 8154 8156
+ 8006 4942
+ 4937 8150
= 8158 8159
* 487 2508
+ 8161 8
+ 8161 1
+ 5 8163
= 8162 8164
all 8165
spec 34 7990 952
spec 8166 4931 8167
spec 8160 7965 8168
subst 8144 8146 7992 8157 8169
refl 8140
law 8171
subst 8143 8139 7992 8170 8172
+ 8006 8014
+ 1245 8150
= 8174 8175
spec 8166 64 8167
spec 8176 8132 8177
subst 8138 8140 7993 8173 8178
* 4563 1
+ 7965 8180
+ 7990 8181
+ 8006 7980
= 8183 8150
= 7980 1
+ 64 4931
+ 7965 8186
+ 1245 4937
+ 7970 8188
= 8189 1
+ 7965 4931
+ 64 8191
+ 7970 4937
+ 1245 8193
= 8194 8014
= 8017 8085
spec 15 7965 952
spec 8196 4931 8197
refl 8192
law 8199
subst 8195 8191 8132 8198 8200
+ 7970 8014
= 8202 8032
spec 8024 64 8025
spec 8203 4931 8204
subst 8190 8192 8133 8201 8205
= 7980 8017
= 7979 1
* 4309 1
* 7999 5
= 8210 1
+ 59 581
+ 69 745
= 8213 1
+ 64 581
+ 1245 745
= 8216 8014
refl 8215
law 8218
subst 8217 581 4931 4976 8219
= 8213 6678
refl 8212
law 8222
subst 8221 59 64 8089 8223
subst 8214 8215 8186 8220 8224
spec 8107 1 8113
subst 8211 8212 8186 8225 8226
= 7979 64
refl 8180
law 8229
subst 8228 4563 4309 8125 8230
subst 8208 8209 8186 8227 8231
refl 8181
law 8233
subst 8207 8180 8186 8232 8234
subst 8185 8187 8133 8206 8235
refl 8182
law 8237
subst 8184 8181 8133 8236 8238
+ 1 7980
= 7981 8240
+ 7953 8181
refl 8242
law 8243
subst 8241 7953 7990 8061 8244
subst 7989 8182 8134 8239 8245
subst 7989 8134 7993 8179 8246
subst 7989 7993 7994 8131 8247
subst 7983 128 17 7988 8248
subst 7973 4563 142 7978 8249
mp 7968 7969 8250
intro 8251
mp 7964 952 8252
intro 8253
gen 8254
mp 131 952 8255
intro 8256
dne 8257
mp 7958 952 8258
intro 8259
gen 8260
mp 146 952 8261
intro 8262
dne 8263
intro 8264
intro 8265
gen 8266
gen 8267
gen 8268
gen 8269
mp 173 7952 8270
intro 8271
+ 487 127
+ 8273 1
= 8274 148
imp 8275 89
all 8276
imp 8277 89
+ 744 142
+ 8279 1
= 8280 8273
imp 8281 89
all 8282
imp 8283 89
+ 8273 8
= 8285 148
spec 8282 8 952
+ 8279 18
= 8288 3959
= 8288 4576
= 8288 1
+ 5 4895
+ 1 8292
+ 4563 128
+ 4575 4550
= 1 8295
= 8295 1
+ 4309 3959
+ 7999 4302
= 8299 1
+ 1 4895
+ 5 8301
spec 32 4895 7898
+ 487 3959
+ 5 8304
+ 744 4302
+ 17 8306
= 8307 25
= 8306 1
+ 1 8273
+ 5 8279
= 8311 8
spec 4032 127 4033
refl 8310
law 8314
subst 8312 8273 4895 8313 8315
+ 2508 8
+ 5 4162
= 8317 8318
all 8319
spec 34 487 952
spec 8320 1 8321
spec 3916 127 8322
subst 8309 8310 8301 8316 8323
refl 8305
law 8325
subst 8308 8304 8301 8324 8326
+ 7999 1
+ 17 3914
= 8328 8329
spec 1896 487 1897
spec 8330 3959 8331
subst 8300 8305 8302 8327 8332
subst 8300 8302 8293 8303 8333
+ 4309 128
+ 7999 4550
= 8336 8328
refl 8335
law 8338
subst 8337 128 3959 7516 8339
+ 1 4550
= 8295 8341
refl 8294
law 8343
subst 8342 4563 4309 8125 8344
subst 8297 8335 8298 8340 8345
subst 8297 8298 8293 8334 8346
subst 8296 8294 8293 8347 8344
+ 4895 13
+ 4905 4389
= 8350 1
+ 1 4309
+ 127 8352
+ 5 7999
+ 142 8354
= 8355 1
+ 127 4309
+ 1 8357
+ 142 7999
+ 5 8359
= 8360 8
+ 142 25
= 8362 7905
spec 7526 5 7527
spec 8363 487 8364
refl 8358
law 8366
subst 8361 8357 8292 8365 8367
spec 7526 1 7527
spec 4948 4309 8369
subst 8356 8358 8293 8368 8370
+ 487 13
+ 127 8372
+ 744 4389
+ 142 8374
= 8375 143
= 8374 1
+ 1 4563
+ 5 4575
= 8379 8
refl 8378
law 8381
subst 8380 4563 4309 8125 8382
spec 3916 5 8322
subst 8377 8378 8352 8383 8384
refl 8373
law 8386
subst 8376 8372 8352 8385 8387
+ 4905 1
+ 142 3914
= 8389 8390
= 6464 7523
all 8392
spec 23 127 952
spec 8393 487 8394
spec 8391 13 8395
subst 8351 8373 8353 8388 8396
subst 8351 8353 8293 8371 8397
+ 4895 8
+ 4905 18
= 8400 8389
refl 8399
law 8402
subst 8401 8 13 6416 8403
+ 1 18
= 8288 8405
refl 8285
law 8407
subst 8406 8273 4895 8313 8408
subst 8291 8399 8349 8404 8409
subst 8291 8349 8293 8398 8410
subst 8291 8293 8294 8348 8411
subst 8290 128 17 7988 8412
subst 8289 4563 142 7978 8413
mp 8286 8287 8414
intro 8415
mp 8284 952 8416
intro 8417
gen 8418
mp 131 952 8419
intro 8420
dne 8421
mp 8278 952 8422
intro 8423
gen 8424
mp 146 952 8425
intro 8426
dne 8427
intro 8428
intro 8429
gen 8430
gen 8431
gen 8432
gen 8433
mp 160 8272 8434
intro 8435
= 4946 17
spec 5245 8 952
+ 487 18
= 8439 1
= 8439 13
= 1 4561
refl 4550
law 8443
subst 8442 4550 127 952 8444
refl 127
law 8446
subst 1522 127 4550 8445 8447
+ 1 4302
+ 4561 5
= 1 8450
= 8450 1
+ 4439 5
= 8453 1
+ 5 4252
spec 32 142 7898
+ 17 4563
= 8457 25
spec 3904 1 3905
refl 4947
law 8460
subst 8458 143 4252 8459 8461
+ 17 3902
= 4440 8463
spec 1896 142 1897
spec 8464 1 8465
subst 8454 4947 8455 8462 8466
subst 8454 8455 8449 8456 8467
= 8450 13
spec 3904 5 3905
refl 4964
law 8471
subst 8469 4550 4302 8470 8472
subst 8452 7926 8449 8468 8473
subst 8451 4964 8449 8474 8472
+ 142 13
+ 487 4389
= 8477 1
+ 5 4561
= 8479 8
refl 8341
law 8481
subst 8480 4550 4302 8470 8482
spec 3917 1 3918
spec 7525 5 8484
subst 8478 8341 8449 8483 8485
= 8439 3902
refl 4946
law 8488
subst 8487 8 13 6416 8489
subst 8440 8476 8449 8486 8490
subst 8440 8449 4964 8475 8491
subst 8441 4550 127 8448 8492
subst 8440 128 17 7988 8493
mp 8437 8438 8494
intro 8495
mp 5247 952 8496
intro 8497
gen 8498
mp 131 952 8499
intro 8500
dne 8501
mp 4482 952 8502
intro 8503
gen 8504
mp 131 952 8505
intro 8506
dne 8507
intro 8508
intro 8509
gen 8510
gen 8511
gen 8512
mp 141 8436 8513
intro 8514
= 1849 1
spec 121 0 952
= 1851 1
subst 8518 5 1 952 1855
mp 8516 8517 8519
intro 8520
intro 8521
gen 8522
gen 8523
mp 126 8515 8524
intro 8525
= 1088 208
spec 115 51 952
= 1 6
subst 8529 208 231 6916 7697
subst 6904 231 208 8530 1094
mp 8527 8528 8531
intro 8532
gen 8533
mp 118 8526 8534
intro 8535
spec 110 1 952
mp 3 8537 5486
intro 8538
gen 8539
mp 113 8536 8540
intro 8541
= 1032 1
spec 105 0 952
mp 8543 8544 6908
intro 8545
gen 8546
mp 108 8542 8547
intro 8548
* 1 0
= 8550 0
spec 100 0 952
mul0 1
law 8553
mp 8551 8552 8554
intro 8555
gen 8556
mp 103 8549 8557
intro 8558
spec 95 1 952
mp 56 8560 1118
intro 8561
gen 8562
mp 98 8559 8563
intro 8564
spec 90 51 952
mp 53 8566 1160
intro 8567
gen 8568
mp 93 8565 8569
intro 8570
* 69 208
* 5 208
* 17 8573
= 8572 8574
imp 84 8575
all 8576
* 59 0
* 5 8550
= 8578 8579
ind 84
* 69 0
= 8582 1
= 3018 70
= 1 3014
refl 8550
law 8586
subst 8585 8550 0 8554 8587
refl 3014
law 8589
subst 8584 0 8550 8588 8590
= 1 3018
subst 8592 3014 0 3026 8590
subst 2236 3014 8579 8591 8593
mul0 59
law 8595
subst 8583 0 8579 8594 8596
mp 8580 8581 8597
* 291 6
= 8599 1
+ 82 69
* 291 5
+ 8602 291
= 8603 1
+ 83 69
* 127 69
+ 8606 291
= 8607 1
+ 59 5
* 17 8609
+ 69 17
* 127 8611
= 8612 325
* 17 6
= 1 8614
mulS 5 1
law 8616
refl 8573
law 8618
subst 8615 8573 8609 8617 8619
refl 8610
law 8621
subst 8613 8609 8573 8620 8622
= 1 8612
* 127 266
+ 8606 325
= 8625 8626
* 142 8
+ 458 460
= 8628 8629
all 8630
spec 74 17 952
spec 8631 59 8632
spec 8627 5 8633
subst 8624 8610 8605 8634 8622
subst 8608 8610 8574 8623 8635
+ 1 291
= 8603 8637
refl 8601
law 8639
subst 8638 82 83 952 8640
subst 8604 8605 8574 8636 8641
mulS 69 1
law 8643
subst 8600 8601 8574 8642 8644
intro 8645
gen 8646
mp 8577 8598 8647
gen 8648
gen 8649
mp 87 8571 8650
intro 8651
* 612 5
= 8653 1
* 1 18
* 5 612
= 8656 1
+ 1285 64
+ 7965 1245
= 8659 1
+ 70 64
+ 163 1245
= 8662 5122
spec 66 1 952
spec 65 5 8664
refl 8661
law 8666
subst 8663 64 59 8665 8667
+ 1 1245
= 8659 8669
spec 65 17 8664
refl 8658
law 8672
subst 8670 1285 70 8671 8673
subst 8660 8661 77 8668 8674
* 5 128
+ 7965 59
= 8676 8677
spec 73 17 1173
spec 8678 5 8679
subst 8657 8658 77 8675 8680
* 612 1
* 1 612
= 8682 8683
spec 66 18 952
spec 8684 1 8685
subst 8654 8655 77 8681 8686
gen 8687
gen 8688
gen 8689
mp 81 8652 8690
intro 8691
* 17 7720
* 17 208
+ 69 8694
= 8693 8695
imp 72 8696
all 8697
* 5 1032
+ 59 3014
= 8699 8700
ind 72
* 17 1849
= 8703 1
= 69 1
+ 59 0
+ 69 0
= 8707 266
refl 8706
law 8709
subst 8708 0 3014 8593 8710
= 1 8707
add0 59
law 8713
subst 8712 8706 59 8714 8710
subst 8705 8706 8700 8711 8715
= 8703 70
refl 8699
law 8718
subst 8717 1032 1 6908 8719
subst 8704 59 8700 8716 8720
mp 8701 8702 8721
* 127 7734
= 8723 1
* 17 9
s 18
* 127 8726
= 8727 1
+ 68 17
* 127 18
+ 8730 127
= 8731 1
+ 71 17
+ 291 163
+ 8734 127
= 8735 1
+ 70 17
+ 69 8737
+ 163 127
+ 291 8739
= 8740 292
* 127 6
= 1 8742
mulS 17 1
law 8744
refl 8694
law 8746
subst 8743 8694 8737 8745 8747
refl 8738
law 8749
subst 8741 8737 8694 8748 8750
+ 8734 1
+ 291 5122
= 8752 8753
+ 1235 1
+ 513 8
= 8755 8756
all 8757
spec 23 69 952
spec 8758 70 8759
spec 8754 17 8760
subst 8736 8738 8695 8751 8761
= 8731 3959
refl 8729
law 8764
subst 8763 68 71 952 8765
subst 8732 8733 8695 8762 8766
mulS 17 8
law 8768
subst 8728 8729 8695 8767 8769
= 8723 325
addS 5 1
law 8772
refl 8693
law 8774
subst 8771 7720 9 8773 8775
subst 8724 8725 8695 8770 8776
intro 8777
gen 8778
mp 8698 8722 8779
gen 8780
gen 8781
mp 75 8692 8782
intro 8783
* 208 5
= 8573 8785
imp 65 8786
all 8787
= 8550 48
ind 65
= 3014 1
subst 1389 48 0 1388 1391
subst 8791 0 48 8792 8554
mp 8789 8790 8793
= 8614 1
= 8611 1
+ 64 5
* 6 17
= 1 8798
spec 62 1 952
spec 61 5 8800
refl 8785
law 8802
subst 8799 8785 8797 8801 8803
= 8611 42
refl 8609
law 8806
subst 8805 59 64 952 8807
subst 8796 8797 8785 8804 8808
subst 8795 8609 8785 8809 8617
intro 8810
gen 8811
mp 8788 8794 8812
gen 8813
mp 67 8784 8814
intro 8815
* 6 208
+ 8573 208
= 8817 8818
imp 61 8819
all 8820
+ 8550 0
= 7282 8822
ind 61
= 7286 1
= 1 3015
add0 8550
law 8827
refl 8822
law 8829
subst 8826 8822 8550 8828 8830
subst 2236 8550 8822 8831 8588
subst 8825 0 8822 8832 7290
mp 8823 8824 8833
* 183 6
= 8835 1
+ 5700 183
= 8837 1
+ 60 6
+ 69 5
+ 8840 183
= 8841 1
+ 60 5
s 8843
+ 8840 17
s 8845
= 8846 1
+ 8609 1
s 8848
+ 8611 5
s 8850
= 8851 1
+ 8609 208
+ 8611 6
= 8854 7722
refl 8853
law 8856
subst 8855 8609 8573 8620 8857
= 1 8854
addS 8609 1
law 8860
subst 8859 8853 8849 8861 8857
subst 8852 8853 8818 8858 8862
= 8846 208
+ 8840 1
+ 266 5
= 8865 8866
+ 5484 1
+ 292 5
= 8868 8869
all 8870
spec 29 59 952
spec 8871 1 8872
spec 8867 5 8873
refl 8844
law 8875
subst 8864 8843 8848 8874 8876
subst 8847 8849 8818 8863 8877
addS 60 5
law 8879
subst 8842 8844 8818 8878 8880
= 8837 7726
subst 8882 58 60 952 7417
subst 8838 8839 8818 8881 8883
mulS 6 1
law 8885
subst 8836 7415 8818 8884 8886
intro 8887
gen 8888
mp 8821 8834 8889
gen 8890
mp 63 8816 8891
intro 8892
* 51 208
= 8894 208
imp 56 8895
all 8896
* 51 0
= 8898 0
ind 56
mul0 51
law 8901
mp 8899 8900 8902
* 51 6
= 8904 1
+ 55 51
+ 1112 51
= 8907 1
+ 55 0
s 8909
+ 1112 0
s 8911
= 8912 1
s 55
s 1112
= 8915 208
refl 8914
law 8917
subst 8916 55 1 952 8918
= 8912 208
add0 55
law 8921
refl 8910
law 8923
subst 8920 8909 55 8922 8924
subst 8913 8914 208 8919 8925
addS 55 0
law 8927
subst 8908 8910 208 8926 8928
mulS 51 1
law 8930
subst 8905 8906 208 8929 8931
intro 8932
gen 8933
mp 8897 8903 8934
mp 57 8893 8935
intro 8936
= 1154 1
+ 8550 1
+ 3014 5
= 8940 1
= 8940 13
refl 8939
law 8943
subst 8942 8550 0 8554 8944
subst 8941 2 1 5486 8945
mulS 1 0
law 8947
subst 8938 8939 1 8946 8948
gen 8949
mp 54 8937 8950
intro 8951
* 0 208
= 8953 0
imp 49 8954
all 8955
* 0 0
= 8957 0
ind 49
mul0 0
law 8960
mp 8958 8959 8961
* 0 6
= 8963 1
+ 48 0
+ 691 0
= 8966 1
add0 48
law 8968
subst 8967 48 0 952 8969
mulS 0 1
law 8971
subst 8964 8965 0 8970 8972
intro 8973
gen 8974
mp 8956 8962 8975
mp 50 8952 8976
intro 8977
= 128 25
imp 8979 3054
= 143 8
imp 8981 3133
all 8982
spec 40 17 952
spec 8983 5 8984
spec 8980 1 8985
= 639 1
spec 14 5 1093
subst 8987 13 8 8988 952
subst 4661 42 8 8989 3962
mp 36 8986 8990
intro 8991
gen 8992
gen 8993
gen 8994
mp 47 8978 8995
intro 8996
+ 17 208
= 8998 7720
imp 8999 37
imp 38 9000
all 9001
= 1849 1032
imp 9003 119
ind 38
subst 8518 1032 1 6908 952
subst 529 1849 1 9006 4774
intro 9007
mp 9004 9005 9008
= 7785 9
inj 25 8
law 9011
+ 127 6
= 9013 1
subst 9014 7720 9 8773 952
= 1 9013
addS 17 1
law 9017
refl 8998
law 9019
subst 9016 8998 7785 9018 9020
subst 7788 8998 9 9015 9021
mp 9010 9012 9022
mp 36 952 9023
intro 9024
intro 9025
gen 9026
mp 9002 9009 9027
gen 9028
gen 9029
mp 41 8997 9030
intro 9031
+ 127 18
= 9033 1
+ 612 5
= 9035 1
+ 4389 1
+ 17 128
= 629 9038
spec 1896 17 1897
spec 9039 1 9040
= 9035 13
refl 19
law 9043
subst 9042 18 4389 4399 9044
subst 9036 9037 31 9041 9045
= 1 9035
+ 612 1
+ 127 25
= 9048 9049
spec 4966 5 4967
spec 9050 1 9051
subst 9047 19 20 9052 9044
subst 9034 19 31 9046 9053
gen 9054
gen 9055
gen 9056
mp 35 9032 9057
intro 9058
+ 17 13
+ 150 17
= 1 9061
spec 4966 1 4967
spec 1895 5 9063
refl 26
law 9065
subst 9062 26 9060 9064 9066
= 9033 128
refl 20
law 9069
subst 9068 8 13 6416 9070
subst 9034 9060 26 9067 9071
subst 9036 20 26 9072 9052
gen 9073
gen 9074
gen 9075
mp 30 9059 9076
intro 9077
+ 18 208
+ 17 7720
= 9079 9080
imp 21 9081
all 9082
+ 8 0
+ 5 1032
= 9084 9085
ind 21
+ 18 0
= 9088 1
= 18 25
= 1 1849
refl 1032
law 9092
subst 9091 1032 1 6908 9093
subst 9090 1 1032 9094 4776
add0 8
law 9096
subst 9089 8 9085 9095 9097
mp 9086 9087 9098
+ 612 6
= 9100 1
s 19
s 9035
= 9103 1
s 20
s 9033
= 9106 1
+ 17 9
+ 127 8726
= 9109 128
= 1 7734
subst 9111 7720 9 8773 7762
refl 9108
law 9113
subst 9110 9 7720 9112 9114
= 1 9109
addS 17 8
law 9117
subst 9116 9108 9105 9118 9114
subst 9107 9108 9080 9115 9119
= 9103 208
refl 9102
law 9122
subst 9121 19 20 952 9123
subst 9104 9105 9080 9120 9124
addS 18 1
law 9126
subst 9101 9102 9080 9125 9127
intro 9128
gen 9129
mp 9083 9099 9130
gen 9131
gen 9132
mp 24 9078 9133
intro 9134
+ 208 5
= 7720 9136
imp 14 9137
all 9138
= 1032 2
ind 14
= 1 6454
refl 2
law 9143
subst 9142 2 1 5486 9144
subst 8516 1 2 9145 6908
mp 9140 9141 9146
= 8726 1
s 13
+ 6 17
= 1 9150
spec 11 1 952
spec 10 5 9152
refl 9136
law 9154
subst 9151 9136 9149 9153 9155
= 8726 208
refl 9
law 9158
subst 9157 8 13 952 9159
subst 9148 9149 9136 9156 9160
subst 7735 9 9136 9161 8773
intro 9162
gen 9163
mp 9139 9147 9164
gen 9165
mp 16 9135 9166
intro 9167
+ 6 208
s 7720
= 9169 9170
imp 10 9171
all 9172
+ 208 0
= 9174 6905
ind 10
+ 6 0
= 9177 1
subst 7675 1 1032 9094 7697
add0 208
law 9180
subst 9178 208 6905 9179 9181
mp 9175 9176 9182
+ 183 6
= 9184 1
s 7
s 7736
= 9187 1
s 9
s 8726
= 9190 208
refl 9189
law 9192
subst 9191 9 7720 9112 9193
= 9187 208
refl 9186
law 9196
subst 9195 7 9 952 9197
subst 9188 9189 9170 9194 9198
addS 6 1
law 9200
subst 9185 9186 9170 9199 9201
intro 9202
gen 9203
mp 9173 9183 9204
gen 9205
mp 12 9168 9206
intro 9207
+ 0 208
= 9209 208
imp 3 9210
all 9211
= 3021 0
ind 3
mp 9213 9214 3023
+ 0 6
= 9216 1
s 2
s 6454
= 9219 208
refl 9218
law 9221
subst 9220 2 1 952 9222
addS 0 1
law 9224
subst 9217 9218 208 9223 9225
intro 9226
gen 9227
mp 9212 9215 9228
mp 4 9208 9229"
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
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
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
    (link Peanis.Theory.pa target part6.rest 3 result7 bodyOk))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n1 = (Nat.succ 0))))) → ((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False)) → ((((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n1 = (Nat.succ 0)))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ (Nat.succ 0)))) → (n1 = (Nat.succ 0))))) → (∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) ∧ ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ (Nat.succ 0)))) → (n1 = (Nat.succ 0)))))))) :=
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
