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
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
* 10 0
s 13
= 12 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 10
= 3 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 3
+ 28 1
v n12
= 29 30
imp 31 5
all 32
imp 33 5
s 0
+ 35 1
v n3
* 28 37
s 38
= 36 39
imp 40 5
all 41
imp 42 5
v n4
* 1 39
+ 45 0
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
* 28 0
s 54
+ 55 1
s 28
* 57 37
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 54
= 44 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
imp 53 72
imp 34 73
all 74
all 75
s 44
+ 77 1
v n10
s 79
* 80 0
s 81
= 78 82
imp 83 5
all 84
imp 85 5
* 1 82
+ 87 44
= 3 88
imp 89 5
all 90
imp 91 5
imp 92 5
imp 86 93
imp 94 5
imp 95 5
imp 76 96
imp 97 5
imp 98 5
imp 27 99
imp 100 5
imp 101 5
all 102
imp 103 5
imp 104 5
all 105
imp 106 5
v n9
s 108
+ 109 1
v n8
= 110 111
imp 112 5
all 113
imp 114 5
= 1 9
imp 115 116
+ 111 1
= 118 108
imp 119 5
all 120
imp 121 5
v n11
+ 123 37
= 124 30
v n17
= 29 126
imp 127 5
all 128
imp 129 5
imp 130 73
all 131
all 132
v n5
s 134
+ 135 1
v n15
s 137
* 138 0
s 139
= 136 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 134
= 3 146
imp 147 5
all 148
imp 149 5
imp 150 5
imp 144 151
imp 152 5
imp 153 5
imp 133 154
imp 155 5
imp 156 5
imp 27 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
v n16
= 29 166
imp 167 5
all 168
imp 169 5
imp 170 73
all 171
all 172
v n14
s 174
* 175 0
s 176
= 78 177
imp 178 5
all 179
imp 180 5
* 1 177
+ 182 44
= 3 183
imp 184 5
all 185
imp 186 5
imp 187 5
imp 181 188
imp 189 5
imp 190 5
imp 173 191
imp 192 5
imp 193 5
imp 27 194
imp 195 5
imp 196 5
all 197
imp 198 5
imp 199 5
all 200
imp 201 5
= 29 111
imp 203 5
all 204
imp 205 5
imp 206 73
all 207
all 208
s 37
+ 210 1
v n6
s 212
* 213 0
s 214
= 211 215
imp 216 5
all 217
imp 218 5
* 1 215
+ 220 37
= 3 221
imp 222 5
all 223
imp 224 5
imp 225 5
imp 219 226
imp 227 5
imp 228 5
imp 209 229
imp 230 5
imp 231 5
imp 27 232
imp 233 5
imp 234 5
all 235
imp 236 5
imp 237 5
all 238
imp 239 5
* 0 1
* 241 44
= 242 3
imp 243 5
imp 240 244
imp 245 5
imp 246 5
imp 202 247
imp 248 5
imp 249 5
imp 165 250
imp 251 5
imp 252 5
imp 125 253
imp 254 5
imp 255 5
all 256
imp 257 5
imp 258 5
all 259
imp 260 5
imp 261 5
all 262
imp 263 5
imp 264 5
all 265
imp 266 5
imp 122 267
imp 268 5
imp 117 269
imp 270 5
= 212 241
imp 272 5
imp 271 273
imp 274 5
imp 275 5
imp 107 276
imp 277 5
imp 278 5
all 279
imp 280 5
imp 281 5
all 282
imp 283 5
= 29 123
imp 285 5
all 286
imp 287 5
imp 288 73
all 289
all 290
+ 213 1
* 109 0
s 293
= 292 294
imp 295 5
all 296
imp 297 5
* 1 294
+ 299 212
= 3 300
imp 301 5
all 302
imp 303 5
imp 304 5
imp 298 305
imp 306 5
imp 307 5
imp 291 308
imp 309 5
imp 310 5
imp 27 311
imp 312 5
imp 313 5
all 314
imp 315 5
imp 316 5
all 317
imp 318 5
+ 212 1
v n7
= 320 321
imp 322 5
all 323
imp 324 5
+ 134 3
= 326 212
imp 325 327
+ 321 1
= 329 212
imp 330 5
all 331
imp 332 5
= 3 9
imp 333 334
imp 335 5
imp 328 336
imp 337 5
= 29 321
imp 339 5
all 340
imp 341 5
imp 342 73
all 343
all 344
* 135 0
s 346
= 78 347
imp 348 5
all 349
imp 350 5
* 1 347
+ 352 44
= 3 353
imp 354 5
all 355
imp 356 5
imp 357 5
imp 351 358
imp 359 5
imp 360 5
imp 345 361
imp 362 5
imp 363 5
imp 27 364
imp 365 5
imp 366 5
all 367
imp 368 5
imp 369 5
all 370
imp 371 5
= 0 9
imp 373 116
+ 10 1
= 375 3
imp 376 5
all 377
imp 378 5
= 36 37
imp 380 5
all 381
imp 382 5
* 3 0
+ 384 1
= 385 44
imp 386 5
imp 383 387
imp 388 5
imp 389 5
all 390
imp 391 5
imp 379 392
imp 393 5
imp 374 394
imp 395 5
= 44 1
imp 396 397
imp 372 398
imp 338 399
imp 319 400
imp 284 401
all 402
all 403
all 404
all 405
all 406
imp 8 407
all 408
all 409"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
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
+ 127 17
+ 133 1
+ 112 5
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
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 7 17
imp 238 89
all 239
imp 240 89
imp 200 241
all 242
all 243
s 127
+ 245 1
v n5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 245 5
+ 253 112
= 254 247
* 245 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
+ 268 1
= 269 247
imp 270 89
all 271
imp 272 89
* 127 112
+ 274 17
= 275 247
imp 276 89
imp 273 277
imp 278 89
= 7 247
imp 280 89
all 281
imp 282 89
* 127 5
+ 284 1
= 285 247
imp 286 89
imp 283 287
imp 288 89
= 112 5
= 17 1
imp 291 89
imp 290 292
imp 293 89
imp 289 294
imp 279 295
all 296
all 297
all 298
all 299
all 300
all 301
= 17 0
= 5 0
imp 303 304
= 231 112
imp 306 89
all 307
imp 308 89
= 7 127
imp 310 89
all 311
imp 312 89
* 112 17
+ 314 1
= 315 127
imp 316 89
imp 313 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 309 322
imp 323 89
imp 305 324
imp 325 89
imp 303 191
+ 148 1
= 328 127
imp 329 89
imp 313 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 309 335
imp 336 89
imp 327 337
imp 338 89
imp 339 104
imp 326 340
all 341
all 342
all 343
all 344
= 7 112
imp 346 89
all 347
imp 348 89
+ 69 1
= 350 112
imp 351 89
imp 349 352
imp 353 89
imp 354 326
all 355
all 356
all 357
all 358
= 169 268
imp 360 89
all 361
imp 362 89
* 268 1
+ 364 17
= 365 127
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 7 268
imp 373 89
all 374
imp 375 89
+ 364 5
= 377 127
imp 378 89
all 379
imp 380 89
imp 381 89
imp 376 382
imp 383 89
imp 384 104
imp 372 385
all 386
all 387
all 388
all 389
* 168 112
s 391
= 7 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 5
= 127 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
* 392 1
+ 406 5
= 407 127
imp 408 89
all 409
imp 410 89
imp 411 89
imp 396 412
imp 413 89
imp 405 414
all 415
all 416
all 417
all 418
* 268 127
s 420
= 169 421
imp 422 89
all 423
imp 424 89
* 1 421
+ 426 17
= 247 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
= 7 421
imp 435 89
all 436
imp 437 89
+ 426 5
= 247 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 438 444
imp 445 89
imp 446 104
imp 434 447
all 448
all 449
all 450
all 451
all 452
s 51
+ 454 1
* 51 5
s 456
= 455 457
imp 458 89
all 459
imp 460 89
* 1 457
+ 462 51
= 17 463
imp 464 89
all 465
imp 466 89
imp 467 89
imp 461 468
imp 469 89
= 169 0
imp 471 89
all 472
imp 473 89
* 168 5
s 475
+ 476 1
s 168
* 478 112
s 479
= 477 480
imp 481 89
all 482
imp 483 89
* 1 480
+ 485 475
= 127 486
imp 487 89
all 488
imp 489 89
imp 490 89
imp 484 491
imp 492 89
imp 405 493
imp 474 494
all 495
all 496
= 269 457
imp 498 89
all 499
imp 500 89
+ 462 112
= 17 502
imp 503 89
all 504
imp 505 89
imp 506 89
imp 501 507
imp 508 89
imp 509 89
imp 497 510
imp 511 89
imp 512 89
imp 470 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
= 1 51
imp 521 522
all 523
= 231 6
imp 525 89
all 526
imp 527 89
all 528
= 377 17
imp 530 89
all 531
imp 532 89
imp 533 89
imp 376 534
imp 535 89
imp 536 89
all 537
imp 538 89
all 539
all 540
imp 414 405
all 542
all 543
all 544
all 545
imp 405 89
all 547
imp 548 89
all 549
all 550
all 551
v n6
s 553
= 169 554
imp 555 89
all 556
imp 557 89
imp 558 494
all 559
all 560
s 245
* 562 5
s 563
= 269 564
imp 565 89
all 566
imp 567 89
* 1 564
+ 569 112
= 17 570
imp 571 89
all 572
imp 573 89
imp 574 89
imp 568 575
imp 576 89
imp 577 89
imp 561 578
imp 579 89
imp 580 89
imp 470 581
imp 582 89
imp 583 89
all 584
imp 585 89
imp 586 89
all 587
imp 588 89
v n7
= 169 590
imp 591 89
all 592
imp 593 89
imp 594 494
all 595
all 596
* 248 5
s 598
= 269 599
imp 600 89
all 601
imp 602 89
* 1 599
+ 604 112
= 17 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 603 610
imp 611 89
imp 612 89
imp 597 613
imp 614 89
imp 615 89
imp 470 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
* 168 1
= 5 625
imp 626 89
imp 624 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 589 632
all 633
all 634
= 231 17
imp 636 89
all 637
imp 638 89
= 231 69
imp 640 89
all 641
imp 642 89
imp 235 643
imp 639 644
all 645
all 646
= 169 553
imp 648 89
all 649
imp 650 89
imp 651 494
all 652
all 653
s 253
= 269 655
imp 656 89
all 657
imp 658 89
* 1 655
+ 660 112
= 17 661
imp 662 89
all 663
imp 664 89
imp 665 89
imp 659 666
imp 667 89
imp 668 89
imp 654 669
imp 670 89
imp 671 89
imp 470 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 235
all 681
all 682
imp 470 89
imp 497 684
imp 685 89
imp 686 89
imp 470 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
* 112 1
= 696 17
imp 697 89
all 698
imp 699 89
= 696 69
imp 701 89
all 702
imp 703 89
imp 700 704
all 705
all 706
all 707
imp 173 108
all 709
all 710
= 25 69
imp 712 89
all 713
imp 714 89
imp 235 715
all 716
all 717
= 8 112
imp 719 89
all 720
imp 721 89
= 59 17
imp 723 89
all 724
imp 725 89
imp 722 726
imp 235 727
all 728
imp 121 89
imp 729 730
imp 731 89
imp 732 89
imp 235 733
imp 734 89
imp 735 89
all 736
imp 737 89
all 738
all 739
* 5 5
* 5 741
s 742
= 58 743
imp 744 89
all 745
imp 746 89
imp 235 747
all 748
* 314 59
* 148 70
= 750 751
all 752
all 753
all 754
all 755
= 231 127
imp 757 89
all 758
imp 759 89
= 8 127
imp 761 89
all 762
imp 763 89
= 59 247
imp 765 89
all 766
imp 767 89
imp 764 768
imp 235 769
all 770
= 25 112
imp 772 89
all 773
imp 774 89
* 168 247
s 776
* 777 5
* 268 247
s 779
* 780 1
s 781
= 778 782
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 241 789
imp 775 790
imp 771 791
imp 760 792
all 793
all 794
all 795
all 796
s 70
* 5 798
+ 799 1
* 17 800
s 801
s 69
* 803 798
= 802 804
all 805
all 806
all 807
= 59 112
imp 809 89
all 810
imp 811 89
imp 204 812
imp 235 813
all 814
* 6 127
s 816
* 817 1
* 421 17
s 819
= 818 820
imp 821 89
all 822
imp 823 89
imp 349 824
all 825
imp 826 89
all 827
imp 828 89
imp 815 829
imp 639 830
all 831
all 832
s 364
+ 314 5
* 834 835
+ 17 836
* 1 835
+ 838 17
* 839 268
+ 840 5
= 837 841
all 842
all 843
all 844
all 845
* 421 1
= 847 5
imp 848 89
all 849
imp 850 89
+ 247 5
= 852 427
imp 853 89
all 854
imp 855 89
imp 856 89
imp 425 857
imp 858 89
imp 851 859
imp 434 860
all 861
all 862
all 863
all 864
all 865
= 59 127
imp 867 89
all 868
imp 869 89
imp 722 870
imp 235 871
all 872
= 5 427
imp 874 89
all 875
imp 876 89
imp 877 89
imp 425 878
imp 879 89
= 169 247
imp 881 89
all 882
imp 883 89
* 168 553
s 885
= 7 886
imp 887 89
all 888
imp 889 89
* 1 886
+ 891 5
= 590 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 890 897
imp 898 89
= 112 892
imp 900 89
all 901
imp 902 89
imp 903 89
imp 890 904
imp 905 89
imp 899 906
imp 884 907
all 908
all 909
imp 910 89
imp 880 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 722 916
imp 873 917
imp 309 918
all 919
all 920
all 921
all 922
imp 405 764
all 924
all 925
all 926
all 927
= 128 5
imp 929 89
all 930
imp 931 89
* 168 127
s 933
= 7 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 5
= 112 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 899 947
imp 884 948
all 949
all 950
imp 951 89
all 952
imp 953 89
imp 932 954
imp 729 955
imp 235 956
all 957
all 958
all 959
all 960
* 168 590
s 962
= 7 963
imp 964 89
all 965
imp 966 89
v n8
* 1 963
+ 969 5
= 968 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 967 975
imp 976 89
imp 977 405
imp 651 978
all 979
all 980
imp 981 89
imp 668 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
all 990
all 991
all 992
all 993
* 168 968
s 995
= 7 996
imp 997 89
all 998
imp 999 89
v n9
* 1 996
+ 1002 5
= 1001 1003
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1000 1008
imp 1009 89
imp 1010 899
imp 884 1011
all 1012
all 1013
= 169 112
imp 1015 89
all 1016
imp 1017 89
= 247 940
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 938 1023
imp 1024 89
imp 1025 899
imp 1018 1026
imp 1014 1027
all 1028
all 1029
all 1030
all 1031
all 1032
all 1033
all 1034
* 245 112
s 1036
+ 1037 1
= 1038 564
imp 1039 89
all 1040
imp 1041 89
+ 569 1036
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 561 1051
imp 1052 89
imp 1053 89
imp 470 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 680 1062
all 1063
all 1064
imp 680 89
all 1066
imp 1067 89
all 1068
= 0 0
imp 186 1070
+ 127 112
= 1072 247
v n10
= 169 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 494
all 1079
all 1080
+ 248 1
s 968
* 1083 5
s 1084
= 1082 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 247
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
imp 1098 89
imp 1081 1099
imp 1100 89
imp 1101 89
imp 470 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
= 169 1001
imp 1111 89
all 1112
imp 1113 89
imp 1114 494
all 1115
all 1116
s 590
* 1118 5
s 1119
= 246 1120
imp 1121 89
all 1122
imp 1123 89
* 1 1120
+ 1125 127
= 17 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1124 1131
imp 1132 89
imp 1133 89
imp 1117 1134
imp 1135 89
imp 1136 89
imp 470 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
= 169 968
imp 1146 89
all 1147
imp 1148 89
imp 1149 494
all 1150
all 1151
* 554 5
s 1153
= 269 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 112
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
imp 1167 89
imp 1152 1168
imp 1169 89
imp 1170 89
imp 470 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
* 59 0
= 1180 17
imp 1181 89
imp 1179 1182
imp 1183 89
imp 1184 89
imp 1145 1185
imp 1186 89
imp 1187 89
imp 1110 1188
imp 1189 89
imp 1190 89
imp 1073 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 204 1205
imp 1206 89
imp 1071 1207
imp 1208 89
imp 186 1209
all 1210
all 1211
+ 247 112
= 1213 553
v n11
= 169 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 494
all 1220
all 1221
s 1001
* 1223 5
s 1224
= 1082 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 247
= 17 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
imp 1238 89
imp 1222 1239
imp 1240 89
imp 1241 89
imp 470 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
= 246 1085
imp 1251 89
all 1252
imp 1253 89
+ 1090 127
= 17 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1254 1260
imp 1261 89
imp 1262 89
imp 1081 1263
imp 1264 89
imp 1265 89
imp 470 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
* 59 127
= 1275 17
+ 1118 1
= 1277 553
imp 1278 89
all 1279
imp 1280 89
= 127 0
imp 1281 1282
+ 553 1
= 1284 590
imp 1285 89
all 1286
imp 1287 89
+ 1001 112
= 1289 1074
v n15
= 169 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 494
all 1296
all 1297
v n13
s 1299
* 1300 5
s 1301
= 1082 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 247
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 1298 1316
imp 1317 89
imp 1318 89
imp 470 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
v n14
= 169 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 494
all 1333
all 1334
v n12
s 1336
* 1337 5
s 1338
= 246 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 127
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
imp 1352 89
imp 1335 1353
imp 1354 89
imp 1355 89
imp 470 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
* 59 968
= 1365 17
imp 1366 89
imp 1179 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1372 89
imp 1327 1373
imp 1374 89
imp 1375 89
imp 1290 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1288 1390
imp 1391 89
imp 1283 1392
imp 1393 89
imp 1276 1394
imp 1179 1395
imp 1274 1396
imp 1250 1397
imp 1214 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
= 7 0
imp 1407 89
all 1408
imp 1409 89
= 51 0
imp 1410 1411
+ 0 112
= 1413 127
= 1082 1120
imp 1415 89
all 1416
imp 1417 89
+ 1125 247
= 17 1419
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
imp 1418 1424
imp 1425 89
imp 1426 89
imp 1117 1427
imp 1428 89
imp 1429 89
imp 470 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
= 246 457
imp 1439 89
all 1440
imp 1441 89
+ 462 127
= 17 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1450 89
imp 497 1451
imp 1452 89
imp 1453 89
imp 470 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
* 59 51
= 1463 17
imp 1464 89
imp 1179 1465
imp 1466 89
imp 1467 89
imp 1462 1468
imp 1469 89
imp 1470 89
imp 1438 1471
imp 1472 89
imp 1473 89
imp 1414 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 97 1488
imp 1489 89
imp 1412 1490
imp 1491 89
all 1492
imp 186 89
imp 1494 204
all 1495
all 1496
= 246 599
imp 1498 89
all 1499
imp 1500 89
+ 604 127
= 17 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 1509 89
imp 597 1510
imp 1511 89
imp 1512 89
imp 470 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 624 104
imp 1521 1522
all 1523
all 1524
all 1525
imp 1179 1276
imp 1274 1527
imp 1250 1528
imp 1214 1529
imp 1394 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
+ 268 17
= 1539 127
= 1082 127
imp 1541 89
all 1542
imp 1543 89
imp 1544 304
= 128 247
imp 1546 89
all 1547
imp 1548 89
+ 590 112
= 1550 968
= 169 1299
imp 1552 89
all 1553
imp 1554 89
imp 1555 494
all 1556
all 1557
s 1215
* 1559 5
s 1560
= 1082 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 247
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
imp 1574 89
imp 1558 1575
imp 1576 89
imp 1577 89
imp 470 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 169 1336
imp 1587 89
all 1588
imp 1589 89
imp 1590 494
all 1591
all 1592
s 1074
* 1594 5
s 1595
= 246 1596
imp 1597 89
all 1598
imp 1599 89
* 1 1596
+ 1601 127
= 17 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1600 1607
imp 1608 89
imp 1609 89
imp 1593 1610
imp 1611 89
imp 1612 89
imp 470 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
* 59 247
= 1622 17
imp 1623 89
imp 1179 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1586 1630
imp 1631 89
imp 1632 89
imp 1551 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1549 1647
imp 1648 89
imp 1545 1649
imp 1650 89
= 1082 245
imp 1652 89
all 1653
imp 1654 89
imp 1655 191
= 246 247
imp 1657 89
all 1658
imp 1659 89
+ 1118 112
= 1661 968
= 169 1337
imp 1663 89
all 1664
imp 1665 89
imp 1666 494
all 1667
all 1668
s 1594
* 1670 5
s 1671
= 246 1672
imp 1673 89
all 1674
imp 1675 89
* 1 1672
+ 1677 127
= 17 1678
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1676 1683
imp 1684 89
imp 1685 89
imp 1669 1686
imp 1687 89
imp 1688 89
imp 470 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1276 89
imp 1179 1698
imp 1699 89
imp 1700 89
imp 1697 1701
imp 1702 89
imp 1703 89
imp 1586 1704
imp 1705 89
imp 1706 89
imp 1662 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1660 1721
imp 1722 89
imp 1656 1723
imp 1724 89
s 248
+ 1726 1
= 1727 245
imp 1728 89
all 1729
imp 1730 89
imp 1731 216
= 1661 1083
= 169 1300
imp 1734 89
all 1735
imp 1736 89
imp 1737 494
all 1738
all 1739
s 1559
* 1741 5
s 1742
= 1082 1743
imp 1744 89
all 1745
imp 1746 89
* 1 1743
+ 1748 247
= 17 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1747 1754
imp 1755 89
imp 1756 89
imp 1740 1757
imp 1758 89
imp 1759 89
imp 470 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
+ 247 127
* 59 1769
= 1770 17
imp 1771 89
imp 1179 1772
imp 1773 89
imp 1774 89
imp 1697 1775
imp 1776 89
imp 1777 89
imp 1768 1778
imp 1779 89
imp 1780 89
imp 1733 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 252 1795
imp 1796 89
imp 1732 1797
imp 1798 89
imp 1725 1799
imp 1651 1800
imp 1540 1801
all 1802
all 1803
all 1804
all 1805
all 1806
= 269 17
imp 1808 89
all 1809
imp 1810 89
imp 1811 191
imp 1274 1701
imp 1813 89
imp 1814 89
imp 1250 1815
imp 1816 89
imp 1817 89
imp 1214 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 775 1832
imp 1833 89
imp 1812 1834
imp 1835 89
imp 1836 191
imp 1811 1837
all 1838
all 1839
all 1840
= 246 112
imp 1842 89
all 1843
imp 1844 89
imp 1845 304
= 113 127
imp 1847 89
all 1848
imp 1849 89
+ 553 112
= 1851 590
= 1082 1596
imp 1853 89
all 1854
imp 1855 89
+ 1601 247
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1856 1862
imp 1863 89
imp 1864 89
imp 1593 1865
imp 1866 89
imp 1867 89
imp 470 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
= 246 1225
imp 1877 89
all 1878
imp 1879 89
+ 1230 127
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 1888 89
imp 1222 1889
imp 1890 89
imp 1891 89
imp 470 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 1627
imp 1901 89
imp 1902 89
imp 1876 1903
imp 1904 89
imp 1905 89
imp 1852 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1850 1920
imp 1921 89
imp 1846 1922
imp 1923 89
imp 1845 191
imp 1900 1701
imp 1926 89
imp 1927 89
imp 1876 1928
imp 1929 89
imp 1930 89
imp 1852 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1850 1945
imp 1946 89
imp 1925 1947
imp 1948 89
imp 1949 104
imp 1924 1950
all 1951
all 1952
all 1953
all 1954
imp 180 1411
= 1072 127
imp 1145 1468
imp 1958 89
imp 1959 89
imp 1438 1960
imp 1961 89
imp 1962 89
imp 1957 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 92 1977
imp 1978 89
imp 1956 1979
imp 1980 89
all 1981
= 246 268
imp 1983 89
all 1984
imp 1985 89
imp 1986 191
= 269 127
imp 1988 89
all 1989
imp 1990 89
+ 554 112
= 1992 590
= 169 1559
imp 1994 89
all 1995
imp 1996 89
imp 1997 494
all 1998
all 1999
s 1223
* 2001 5
s 2002
= 246 2003
imp 2004 89
all 2005
imp 2006 89
* 1 2003
+ 2008 127
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2007 2014
imp 2015 89
imp 2016 89
imp 2000 2017
imp 2018 89
imp 2019 89
imp 470 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 1701
imp 2029 89
imp 2030 89
imp 1876 2031
imp 2032 89
imp 2033 89
imp 1993 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 1991 2048
imp 2049 89
imp 1987 2050
imp 2051 89
+ 562 1
= 2053 268
imp 2054 89
all 2055
imp 2056 89
imp 2057 216
= 269 245
imp 2059 89
all 2060
imp 2061 89
= 1992 1118
= 1082 1672
imp 2064 89
all 2065
imp 2066 89
+ 1677 247
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 89
imp 1669 2076
imp 2077 89
imp 2078 89
imp 470 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2028 1775
imp 2088 89
imp 2089 89
imp 2087 2090
imp 2091 89
imp 2092 89
imp 2063 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2062 2107
imp 2108 89
imp 2058 2109
imp 2110 89
imp 2052 2111
imp 1924 2112
all 2113
all 2114
all 2115
all 2116
imp 1836 89
all 2118
imp 2119 89
all 2120
all 2121
imp 1281 191
imp 1364 1701
imp 2124 89
imp 2125 89
imp 1327 2126
imp 2127 89
imp 2128 89
imp 1290 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 1288 2143
imp 2144 89
imp 2123 2145
imp 2146 89
= 127 59
imp 2148 89
imp 2147 2149
imp 2150 89
imp 2151 89
imp 1274 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
= 246 1154
imp 2161 89
all 2162
imp 2163 89
+ 1159 127
= 17 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 1152 2173
imp 2174 89
imp 2175 89
imp 470 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 1544 191
imp 1621 1701
imp 2186 89
imp 2187 89
imp 1586 2188
imp 2189 89
imp 2190 89
imp 1551 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 1549 2205
imp 2206 89
imp 2185 2207
imp 2208 89
= 17 59
imp 2209 2210
imp 2184 2211
imp 2160 2212
all 2213
all 2214
all 2215
all 2216
all 2217
+ 247 1
= 2219 553
imp 2220 89
all 2221
imp 2222 89
imp 2223 1073
= 1284 247
imp 2225 89
all 2226
imp 2227 89
= 112 0
imp 2228 2229
imp 2230 89
imp 2224 2231
imp 2232 89
= 1082 1154
imp 2234 89
all 2235
imp 2236 89
+ 1159 247
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 89
imp 1152 2246
imp 2247 89
imp 2248 89
imp 470 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
+ 1083 1
= 2258 590
imp 2259 89
all 2260
imp 2261 89
imp 2262 191
+ 590 1
= 2264 968
imp 2265 89
all 2266
imp 2267 89
+ 1074 112
= 2269 1215
v n16
= 169 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 494
all 2276
all 2277
s 1328
* 2279 5
s 2280
= 1082 2281
imp 2282 89
all 2283
imp 2284 89
* 1 2281
+ 2286 247
= 17 2287
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 2285 2292
imp 2293 89
imp 2294 89
imp 2278 2295
imp 2296 89
imp 2297 89
imp 470 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 246 1302
imp 2307 89
all 2308
imp 2309 89
+ 1307 127
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2310 2316
imp 2317 89
imp 2318 89
imp 1298 2319
imp 2320 89
imp 2321 89
imp 470 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 1701
imp 2331 89
imp 2332 89
imp 2306 2333
imp 2334 89
imp 2335 89
imp 2270 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2268 2350
imp 2351 89
imp 2263 2352
imp 2353 89
= 112 59
imp 2355 89
imp 2354 2356
imp 2357 89
imp 2358 89
imp 1900 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
= 269 1085
imp 2368 89
all 2369
imp 2370 89
+ 1090 112
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2371 2377
imp 2378 89
imp 2379 89
imp 1081 2380
imp 2381 89
imp 2382 89
imp 470 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
= 69 1
imp 2391 2392
imp 2367 2393
imp 2257 2394
imp 2233 2395
imp 2223 2396
all 2397
all 2398
all 2399
all 2400
all 2401
all 2402
imp 304 191
= 350 127
imp 2405 89
imp 349 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 639 2411
imp 2412 89
imp 2404 2413
imp 2414 89
imp 304 1282
* 17 247
+ 2417 1
= 2418 127
imp 2419 89
imp 349 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 639 2425
imp 2426 89
imp 2416 2427
imp 2428 89
= 247 0
imp 303 2430
* 112 553
+ 2432 1
= 2433 247
imp 2434 89
imp 313 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 309 2440
imp 2441 89
imp 2431 2442
imp 2443 89
= 328 247
imp 2445 89
imp 313 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 309 2451
imp 2452 89
imp 327 2453
imp 2454 89
= 247 1
imp 2455 2456
imp 2444 2457
imp 2229 304
= 147 553
imp 2460 89
imp 283 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 760 2466
imp 2467 89
imp 2459 2468
imp 2469 89
imp 2229 191
= 285 553
imp 2472 89
imp 283 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 760 2478
imp 2479 89
imp 2471 2480
imp 2481 89
imp 2482 104
imp 2470 2483
all 2484
= 315 590
imp 2486 89
imp 313 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 309 2492
imp 2493 89
imp 305 2494
imp 2495 89
= 328 590
imp 2497 89
imp 313 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 309 2503
imp 2504 89
imp 327 2505
imp 2506 89
imp 2507 104
imp 2496 2508
all 2509
all 2510
hyp
spec 344 112 2512
spec 2511 5 2513
spec 2485 127 2514
spec 2458 1 2515
* 5 127
+ 2517 0
= 2518 112
imp 2519 89
imp 639 2520
imp 2521 89
imp 2422 2444
imp 2448 2470
all 2524
= 350 553
imp 2526 89
imp 349 2527
imp 2528 89
imp 2529 2496
all 2530
all 2531
spec 358 112 2512
spec 2532 5 2533
spec 2525 127 2534
spec 2523 0 2535
imp 1179 235
spec 682 17 2512
spec 2537 5 2538
mp 1521 2539 2512
mp 639 2512 2540
+ 2417 0
= 2542 1
+ 554 1
= 2544 1225
imp 2545 89
all 2546
imp 2547 89
+ 1230 553
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 89
imp 1222 2557
imp 2558 89
imp 2559 89
imp 470 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
+ 1223 1
= 2569 968
imp 2570 89
all 2571
imp 2572 89
imp 2573 191
+ 968 1
= 2575 1001
imp 2576 89
all 2577
imp 2578 89
+ 1215 112
= 2580 1336
v n17
= 169 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 494
all 2587
all 2588
s 1291
* 2590 5
s 2591
= 1082 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 247
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 2589 2606
imp 2607 89
imp 2608 89
imp 470 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 246 2281
imp 2618 89
all 2619
imp 2620 89
+ 2286 127
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 2278 2630
imp 2631 89
imp 2632 89
imp 470 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 1701
imp 2642 89
imp 2643 89
imp 2617 2644
imp 2645 89
imp 2646 89
imp 2581 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2579 2661
imp 2662 89
imp 2574 2663
imp 2664 89
= 553 59
imp 2666 89
imp 2665 2667
imp 2668 89
imp 2669 89
imp 1621 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
+ 247 17
= 2679 553
imp 1288 2680
= 2264 553
imp 2682 89
all 2683
imp 2684 89
imp 2685 303
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2268 1852
= 2575 590
imp 2691 89
all 2692
imp 2693 89
imp 2694 2229
imp 2695 89
imp 2690 2696
imp 2697 89
= 246 1561
imp 2699 89
all 2700
imp 2701 89
+ 1566 127
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2702 2708
imp 2709 89
imp 2710 89
imp 1558 2711
imp 2712 89
imp 2713 89
imp 470 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
+ 1594 1
= 2723 1001
imp 2724 89
all 2725
imp 2726 89
imp 2727 191
+ 1001 1
= 2729 1074
imp 2730 89
all 2731
imp 2732 89
+ 1336 112
= 2734 1299
v n18
= 169 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 494
all 2741
all 2742
s 2271
* 2744 5
s 2745
= 1082 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 247
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
imp 2743 2760
imp 2761 89
imp 2762 89
imp 470 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
= 246 2592
imp 2772 89
all 2773
imp 2774 89
+ 2597 127
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2775 2781
imp 2782 89
imp 2783 89
imp 2589 2784
imp 2785 89
imp 2786 89
imp 470 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 1701
imp 2796 89
imp 2797 89
imp 2771 2798
imp 2799 89
imp 2800 89
imp 2735 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2733 2815
imp 2816 89
imp 2728 2817
imp 2818 89
= 590 59
imp 2820 89
imp 2819 2821
imp 2822 89
imp 2823 89
imp 2722 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
= 269 1596
imp 2833 89
all 2834
imp 2835 89
+ 1601 112
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2836 2842
imp 2843 89
imp 2844 89
imp 1593 2845
imp 2846 89
imp 2847 89
imp 470 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
= 2417 1
imp 2856 2857
imp 2832 2858
imp 2257 2859
imp 2698 2860
imp 2268 2861
+ 590 127
= 2863 968
imp 2579 2864
= 2729 968
imp 2866 89
all 2867
imp 2868 89
imp 2869 1282
imp 2870 89
imp 2865 2871
imp 2872 89
= 2544 1120
imp 2874 89
all 2875
imp 2876 89
+ 1125 553
= 17 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2885 89
imp 1117 2886
imp 2887 89
imp 2888 89
imp 470 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
+ 1559 1
= 2898 1074
imp 2899 89
all 2900
imp 2901 89
imp 2902 191
+ 1074 1
= 2904 1215
imp 2905 89
all 2906
imp 2907 89
+ 1299 112
= 2909 1328
v n19
= 169 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 494
all 2916
all 2917
s 2582
* 2919 5
s 2920
= 1082 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 247
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
imp 2934 89
imp 2918 2935
imp 2936 89
imp 2937 89
imp 470 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
= 246 2746
imp 2947 89
all 2948
imp 2949 89
+ 2751 127
= 17 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
imp 2958 89
imp 2743 2959
imp 2960 89
imp 2961 89
imp 470 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 1701
imp 2971 89
imp 2972 89
imp 2946 2973
imp 2974 89
imp 2975 89
imp 2910 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2908 2990
imp 2991 89
imp 2903 2992
imp 2993 89
imp 2994 2356
imp 2995 89
imp 2996 89
imp 1364 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
= 269 1561
imp 3006 89
all 3007
imp 3008 89
+ 1566 112
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 3017 89
imp 1558 3018
imp 3019 89
imp 3020 89
imp 470 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
= 148 1
imp 3029 3030
imp 3005 3031
imp 2897 3032
imp 2873 3033
imp 2579 3034
all 3035
+ 968 247
= 3037 1001
imp 2733 3038
= 2904 1001
imp 3040 89
all 3041
imp 3042 89
imp 3043 2430
imp 3044 89
imp 3039 3045
imp 3046 89
+ 1337 1
= 3048 1215
imp 3049 89
all 3050
imp 3051 89
imp 3052 191
+ 1215 1
= 3054 1336
imp 3055 89
all 3056
imp 3057 89
+ 1328 112
= 3059 1291
v n20
= 169 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 494
all 3066
all 3067
s 2736
* 3069 5
s 3070
= 1082 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 247
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
imp 3084 89
imp 3068 3085
imp 3086 89
imp 3087 89
imp 470 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
= 246 2921
imp 3097 89
all 3098
imp 3099 89
+ 2926 127
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3100 3106
imp 3107 89
imp 3108 89
imp 2918 3109
imp 3110 89
imp 3111 89
imp 470 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 1701
imp 3121 89
imp 3122 89
imp 3096 3123
imp 3124 89
imp 3125 89
imp 3060 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3058 3140
imp 3141 89
imp 3053 3142
imp 3143 89
imp 3144 2356
imp 3145 89
imp 3146 89
imp 2330 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
= 269 1339
imp 3156 89
all 3157
imp 3158 89
+ 1344 112
= 17 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 1335 3168
imp 3169 89
imp 3170 89
imp 470 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 2392
imp 3155 3180
imp 1110 3181
imp 3047 3182
imp 2733 3183
all 3184
all 3185
imp 2908 1290
= 3054 1074
imp 3188 89
all 3189
imp 3190 89
imp 3191 2229
imp 3192 89
imp 3187 3193
imp 3194 89
+ 1300 1
= 3196 1336
imp 3197 89
all 3198
imp 3199 89
imp 3200 191
+ 1336 1
= 3202 1299
imp 3203 89
all 3204
imp 3205 89
+ 1291 112
= 3207 2271
v n21
= 169 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 494
all 3214
all 3215
s 2911
* 3217 5
s 3218
= 1082 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 247
= 17 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
imp 3232 89
imp 3216 3233
imp 3234 89
imp 3235 89
imp 470 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
= 246 3071
imp 3245 89
all 3246
imp 3247 89
+ 3076 127
= 17 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3248 3254
imp 3255 89
imp 3256 89
imp 3068 3257
imp 3258 89
imp 3259 89
imp 470 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 1701
imp 3269 89
imp 3270 89
imp 3244 3271
imp 3272 89
imp 3273 89
imp 3208 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3206 3288
imp 3289 89
imp 3201 3290
imp 3291 89
imp 3292 2356
imp 3293 89
imp 3294 89
imp 2641 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
= 269 1302
imp 3304 89
all 3305
imp 3306 89
+ 1307 112
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3315 89
imp 1298 3316
imp 3317 89
imp 3318 89
imp 470 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 2392
imp 3303 3328
imp 2257 3329
imp 3195 3330
imp 2908 3331
all 3332
all 3333
all 3334
= 2219 1336
imp 3336 89
all 3337
imp 3338 89
= 1072 1215
imp 3339 3340
= 3202 247
imp 3342 89
all 3343
imp 3344 89
imp 3345 2229
imp 3346 89
imp 3341 3347
imp 3348 89
+ 2279 1
= 3350 590
imp 3351 89
all 3352
imp 3353 89
imp 3354 191
= 2264 1328
imp 3356 89
all 3357
imp 3358 89
= 2269 2582
v n22
= 169 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 494
all 3366
all 3367
s 3061
* 3369 5
s 3370
= 1082 3371
imp 3372 89
all 3373
imp 3374 89
* 1 3371
+ 3376 247
= 17 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
imp 3384 89
imp 3368 3385
imp 3386 89
imp 3387 89
imp 470 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 2333
imp 3397 89
imp 3398 89
imp 3360 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3359 3413
imp 3414 89
imp 3355 3415
imp 3416 89
imp 3417 2356
imp 3418 89
imp 3419 89
imp 1900 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
= 269 2281
imp 3429 89
all 3430
imp 3431 89
+ 2286 112
= 17 3433
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
imp 3432 3438
imp 3439 89
imp 3440 89
imp 2278 3441
imp 3442 89
imp 3443 89
imp 470 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 2392
imp 3428 3453
imp 2257 3454
imp 3349 3455
imp 3339 3456
all 3457
all 3458
all 3459
all 3460
spec 2402 553 2512
spec 3461 247 3462
spec 3335 17 3463
spec 3186 5 3464
spec 3036 127 3465
spec 2862 112 3466
mp 1288 3467 2512
mp 2689 3468 2512
mp 1521 3469 2512
mp 2678 3470 2512
mp 2568 3471 2512
add0 2517
law 3473
subst 2543 2517 112 3472 3474
mp 2519 2541 3475
intro 3476
mp 2522 2536 3477
mp 2429 2516 3478
mp 2415 3479 2512
intro 3480
intro 3481
intro 3482
intro 3483
intro 3484
gen 3485
gen 3486
gen 3487
gen 3488
gen 3489
intro 3490
gen 3491
gen 3492
intro 3493
imp 2391 89
all 3495
spec 1068 127 2512
= 314 5
imp 2354 89
all 3499
= 2569 17
imp 3501 89
all 3502
imp 3503 89
imp 3504 191
= 25 1001
imp 3506 89
all 3507
imp 3508 89
= 1213 1336
imp 2617 1815
imp 3511 89
imp 3512 89
imp 3510 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3509 3527
imp 3528 89
imp 3505 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
spec 2121 553 2512
spec 3534 247 3535
= 274 17
* 247 127
= 3538 1
* 2517 1
= 1277 1085
imp 3541 89
all 3542
imp 3543 89
+ 1090 590
= 17 3545
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
imp 3544 3550
imp 3551 89
imp 3552 89
imp 1081 3553
imp 3554 89
imp 3555 89
imp 470 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
+ 553 247
= 3565 590
imp 2573 304
imp 2641 1627
imp 3568 89
imp 3569 89
imp 2617 3570
imp 3571 89
imp 3572 89
imp 2581 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 2579 3587
imp 3588 89
imp 3567 3589
imp 3590 89
+ 590 553
= 3592 968
= 2544 1561
imp 3594 89
all 3595
imp 3596 89
+ 1566 553
= 17 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3597 3603
imp 3604 89
imp 3605 89
imp 1558 3606
imp 3607 89
imp 3608 89
imp 470 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
= 269 1225
imp 3618 89
all 3619
imp 3620 89
+ 1230 112
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3629 89
imp 1222 3630
imp 3631 89
imp 3632 89
imp 470 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
* 70 5
= 3642 112
imp 3641 3643
imp 1876 3644
imp 3617 3645
imp 3593 3646
imp 3591 3647
imp 2727 303
* 59 553
= 3650 17
imp 3651 89
imp 1179 3652
imp 3653 89
imp 3654 89
imp 2795 3655
imp 3656 89
imp 3657 89
imp 2771 3658
imp 3659 89
imp 3660 89
imp 2735 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 2733 3675
imp 3676 89
imp 3649 3677
imp 3678 89
+ 968 590
= 3680 1001
= 1277 1339
imp 3682 89
all 3683
imp 3684 89
+ 1344 590
= 17 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3685 3691
imp 3692 89
imp 3693 89
imp 1335 3694
imp 3695 89
imp 3696 89
imp 470 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
* 59 17
= 3706 127
imp 2856 3707
imp 2722 3708
imp 3705 3709
imp 3681 3710
imp 3679 3711
all 3712
imp 2902 2229
* 59 590
= 3715 17
imp 3716 89
imp 1179 3717
imp 3718 89
imp 3719 89
imp 2970 3720
imp 3721 89
imp 3722 89
imp 2946 3723
imp 3724 89
imp 3725 89
imp 2910 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 2908 3740
imp 3741 89
imp 3714 3742
imp 3743 89
+ 1001 968
= 3745 1074
* 59 112
= 3747 17
imp 3029 3748
imp 1364 3749
imp 1327 3750
imp 3746 3751
imp 3744 3752
all 3753
all 3754
imp 3052 1282
imp 3120 1370
imp 3757 89
imp 3758 89
imp 3096 3759
imp 3760 89
imp 3761 89
imp 3060 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3058 3776
imp 3777 89
imp 3756 3778
imp 3779 89
imp 2330 1527
imp 2306 3781
imp 2270 3782
imp 3780 3783
all 3784
all 3785
all 3786
imp 3200 1282
imp 3268 1370
imp 3789 89
imp 3790 89
imp 3244 3791
imp 3792 89
imp 3793 89
imp 3208 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3206 3808
imp 3809 89
imp 3788 3810
imp 3811 89
imp 2641 1527
imp 2617 3813
imp 2581 3814
imp 3812 3815
all 3816
all 3817
all 3818
all 3819
= 3350 553
imp 3821 89
all 3822
imp 3823 89
imp 3824 1282
= 1284 1328
imp 3826 89
all 3827
imp 3828 89
= 1289 2582
imp 3396 1373
imp 3831 89
imp 3832 89
imp 3830 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3829 3847
imp 3848 89
imp 3825 3849
imp 3850 89
= 1213 1299
imp 2771 1528
imp 3852 3853
imp 3851 3854
all 3855
all 3856
all 3857
all 3858
all 3859
spec 1537 590 2512
spec 3860 553 3861
spec 3820 1 3862
spec 3787 247 3863
spec 3755 17 3864
spec 3713 5 3865
spec 3648 127 3866
mp 2354 3867 2512
imp 2268 3566
imp 2694 2430
imp 3870 89
imp 3869 3871
mp 3869 2512 2512
intro 3873
intro 3874
mp 3872 2512 3875
intro 3876
dne 3877
mp 2268 3878 2512
mp 3566 3868 3879
mp 1876 3880 2512
mp 1900 3881 2512
mp 3564 3882 2512
* 247 1
* 2417 5
= 3884 3885
= 1 127
= 247 59
imp 3888 89
imp 2819 3889
imp 3890 89
imp 3891 89
imp 2722 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 2994 2667
imp 3901 89
imp 3902 89
imp 1364 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
= 127 70
imp 2665 3912
imp 1876 3913
imp 3911 3914
imp 3144 2821
imp 3916 89
imp 3917 89
imp 2330 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 2819 3888
imp 2722 3927
imp 3926 3928
all 3929
imp 3292 2149
imp 3931 89
imp 3932 89
imp 2641 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 2994 2210
imp 1364 3942
imp 3941 3943
all 3944
all 3945
imp 3824 191
imp 3396 2126
imp 3948 89
imp 3949 89
imp 3830 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3829 3964
imp 3965 89
imp 3947 3966
imp 3967 89
imp 3968 2149
imp 3969 89
imp 3970 89
imp 1274 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
= 3048 127
imp 3980 89
all 3981
imp 3982 89
imp 3983 191
= 128 1336
imp 3985 89
all 3986
imp 3987 89
= 1550 1291
imp 3096 2188
imp 3990 89
imp 3991 89
imp 3989 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 3988 4006
imp 4007 89
imp 3984 4008
imp 4009 89
imp 4010 2210
imp 2184 4011
imp 3979 4012
all 4013
all 4014
all 4015
spec 2217 590 2512
spec 4016 553 4017
spec 3946 112 4018
spec 3930 5 4019
spec 3915 1 4020
mp 3900 4021 2512
mp 1900 4022 2512
mp 2354 4023 2512
refl 112
law 4025
subst 3887 112 59 4024 4026
* 247 69
= 4028 1
* 1 2517
= 1 3885
= 3885 1
* 1 127
* 5 4033
* 5 247
* 17 4035
= 4036 1
* 64 127
* 5 17
* 4039 1
* 5 70
= 4040 4041
spec 86 1 2512
spec 85 5 4043
spec 4042 127 4044
* 69 247
* 1 247
= 4046 4047
* 1 17
= 70 4049
spec 66 5 2512
spec 4050 1 4051
refl 1275
law 4053
subst 4048 59 64 4052 4054
= 1 4046
* 148 1
* 112 59
= 4057 4058
all 4059
spec 86 5 2512
spec 4060 1 4061
spec 84 127 4062
subst 4056 1275 4034 4063 4054
subst 4037 1275 4038 4055 4064
subst 4037 4038 4030 4045 4065
* 127 1
* 5 4067
* 247 5
* 17 4069
= 4070 70
= 3884 4047
spec 66 127 2512
spec 4072 1 4073
refl 4068
law 4075
subst 4071 4067 4033 4074 4076
* 2417 1
* 17 3884
= 4078 4079
spec 4060 127 4061
spec 4080 1 4081
subst 4032 4068 4034 4077 4082
subst 4032 4034 4030 4066 4083
refl 3540
law 4085
subst 4031 3540 4030 4084 4086
* 127 64
* 247 4039
= 4089 1
* 1 284
* 247 17
* 5 4092
= 4093 59
spec 4072 5 4073
refl 4091
law 4096
subst 4094 284 2517 4095 4097
* 4033 5
* 4035 1
* 5 3884
= 4100 4101
spec 85 127 4043
spec 4102 5 4103
* 4067 5
* 4069 17
= 4106 4049
refl 4105
law 4108
subst 4107 4067 4033 4074 4109
= 1 4106
* 4069 1
* 247 59
= 4112 4113
* 553 5
* 4115 1
* 553 59
= 4116 4117
all 4118
spec 86 127 2512
spec 4119 1 4120
spec 4114 5 4121
subst 4111 4105 4088 4122 4109
subst 4090 4105 4099 4110 4123
subst 4090 4099 4091 4104 4124
subst 4090 4091 4030 4098 4125
= 4028 3884
* 127 59
refl 4128
law 4129
subst 4127 59 64 4052 4130
subst 4029 4088 4030 4126 4131
subst 4029 4030 3540 4087 4132
subst 3886 59 112 4027 4133
subst 3539 3540 17 3883 4134
mp 3537 2512 4135
intro 4136
gen 4137
mp 3500 3536 4138
intro 4139
dne 4140
mp 3498 2512 4141
intro 4142
gen 4143
mp 3496 3497 4144
intro 4145
dne 4146
intro 4147
intro 4148
intro 4149
intro 4150
intro 4151
gen 4152
gen 4153
gen 4154
gen 4155
gen 4156
gen 4157
mp 2403 3494 4158
intro 4159
= 112 69
= 127 314
= 64 274
= 1 17
= 2544 1085
imp 4165 89
all 4166
imp 4167 89
+ 1090 553
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 1081 4177
imp 4178 89
imp 4179 89
imp 470 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 3641 291
imp 1250 4189
imp 2856 104
imp 1621 4191
all 4192
spec 1525 247 2512
spec 4193 5 4194
spec 4190 112 4195
mp 1274 4196 2512
mp 4188 4197 2512
refl 5
law 4199
subst 4164 5 112 4198 4200
= 4067 274
= 1 5
imp 1281 303
imp 1364 3655
imp 4205 89
imp 4206 89
imp 1327 4207
imp 4208 89
imp 4209 89
imp 1290 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 1288 4224
imp 4225 89
imp 4204 4226
imp 4227 89
imp 2262 304
imp 2330 1627
imp 4230 89
imp 4231 89
imp 2306 4232
imp 4233 89
imp 4234 89
imp 2270 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 2268 4249
imp 4250 89
imp 4229 4251
imp 4252 89
imp 2354 104
imp 4253 4254
imp 2665 104
imp 3591 4256
all 4257
= 2723 112
imp 4259 89
all 4260
imp 4261 89
imp 4262 304
= 113 1074
imp 4264 89
all 4265
imp 4266 89
= 1851 1299
imp 2771 1903
imp 4269 89
imp 4270 89
imp 4268 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4267 4285
imp 4286 89
imp 4263 4287
imp 4288 89
imp 4262 191
imp 2771 1928
imp 4291 89
imp 4292 89
imp 4268 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4267 4307
imp 4308 89
imp 4290 4309
imp 4310 89
imp 4311 104
imp 4289 4312
all 4313
all 4314
spec 1954 553 2512
spec 4315 247 4316
spec 4258 1 4317
spec 4255 17 4318
mp 2147 4319 2512
mp 4228 4320 2512
refl 1
law 4322
subst 4203 1 17 4321 4323
refl 314
law 4325
subst 4202 17 1 4324 4326
subst 4163 112 5 4201 4327
subst 2456 59 314 4328 2512
intro 4329
mp 2148 2512 2512
intro 4331
intro 4332
mp 2150 2512 4333
intro 4334
dne 4335
mp 2148 4330 4336
intro 4337
mp 2147 2512 2512
intro 4339
intro 4340
mp 2150 2512 4341
intro 4342
dne 4343
mp 2147 4338 4344
intro 4345
mp 2151 2512 2512
intro 4347
intro 4348
mp 2153 2512 4349
intro 4350
dne 4351
mp 2151 4346 4352
intro 4353
mp 1274 2512 2512
intro 4355
intro 4356
mp 2153 2512 4357
intro 4358
dne 4359
mp 1274 4354 4360
intro 4361
mp 2154 4362 2512
mp 4162 2512 4363
intro 4364
gen 4365
mp 2156 2512 4366
intro 4367
dne 4368
mp 4161 2512 4369
intro 4370
gen 4371
mp 2159 2512 4372
intro 4373
dne 4374
intro 4375
intro 4376
intro 4377
gen 4378
gen 4379
gen 4380
gen 4381
gen 4382
mp 2218 4160 4383
intro 4384
s 268
+ 4386 1
= 4387 17
imp 4388 89
all 4389
imp 4390 89
imp 4391 191
= 25 268
imp 4393 89
all 4394
imp 4395 89
= 1213 554
= 1082 2003
imp 4398 89
all 4399
imp 4400 89
+ 2008 247
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4401 4407
imp 4408 89
imp 4409 89
imp 2000 4410
imp 4411 89
imp 4412 89
imp 470 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 1815
imp 4422 89
imp 4423 89
imp 4397 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4396 4438
imp 4439 89
imp 4392 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
all 4445
imp 2121 4446
all 4447
imp 639 191
= 25 0
imp 4450 89
all 4451
imp 4452 89
= 1213 0
= 1082 457
imp 4455 89
all 4456
imp 4457 89
+ 462 247
= 17 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4458 4464
imp 4465 89
imp 4466 89
imp 497 4467
imp 4468 89
imp 4469 89
imp 470 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 1815
imp 4479 89
imp 4480 89
imp 4454 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4453 4495
imp 4496 89
imp 4449 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
all 4502
ind 2121
imp 235 1070
imp 216 89
all 4506
imp 4507 89
= 1072 0
imp 4478 1188
imp 4510 89
imp 4511 89
imp 4509 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4508 4526
imp 4527 89
imp 4505 4528
imp 4529 89
spec 4500 0 2512
imp 235 4530
spec 1211 0 2512
spec 4532 1 4533
= 0 1
imp 4535 89
imp 4536 235
imp 97 4537
spec 210 0 2512
spec 4538 1 4539
spec 97 1 2512
mp 97 4540 4541
refl 0
law 4543
subst 191 0 1 2512 4544
mp 191 2512 4545
intro 4546
mp 4536 4542 4547
mp 235 4534 4548
mp 4530 4531 4549
intro 4550
mp 4502 2512 4551
intro 4552
imp 235 1411
imp 4478 1960
imp 4555 89
imp 4556 89
imp 4509 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4508 4571
imp 4572 89
imp 4554 4573
imp 4574 89
spec 4500 51 2512
subst 4203 1 0 2512 4323
spec 1492 0 2512
subst 4575 0 1 4577 4578
mp 4575 4576 4579
intro 4580
mp 4502 2512 4581
intro 4582
mp 192 4553 4583
intro 4584
dne 4585
gen 4586
mp 4503 4504 4587
spec 198 1 2512
mp 192 4589 2512
= 2053 112
imp 4591 89
all 4592
imp 4593 89
imp 4594 191
= 113 245
imp 4596 89
all 4597
imp 4598 89
= 1851 1118
imp 2087 1928
imp 4601 89
imp 4602 89
imp 4600 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4599 4617
imp 4618 89
imp 4595 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
= 246 17
imp 4625 89
all 4626
imp 4627 89
imp 4628 191
= 25 127
imp 4630 89
all 4631
imp 4632 89
= 1213 590
imp 1876 1815
imp 4635 89
imp 4636 89
imp 4634 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
imp 4633 4651
imp 4652 89
imp 4629 4653
imp 4654 89
imp 4655 89
all 4656
= 1082 17
imp 4658 89
all 4659
imp 4660 89
imp 4661 191
= 25 247
imp 4663 89
all 4664
imp 4665 89
= 1213 968
imp 1586 1815
imp 4668 89
imp 4669 89
imp 4667 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4666 4684
imp 4685 89
imp 4662 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
spec 4691 1 2512
= 1727 127
imp 4693 89
all 4694
imp 4695 89
imp 4696 191
= 128 248
imp 4698 89
all 4699
imp 4700 89
= 1550 1083
imp 1768 2188
imp 4703 89
imp 4704 89
imp 4702 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4701 4719
imp 4720 89
imp 4697 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
= 1082 268
imp 4727 89
all 4728
imp 4729 89
imp 4730 191
= 1992 968
imp 1586 2031
imp 4733 89
imp 4734 89
imp 4732 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 273 4749
imp 4750 89
imp 4731 4751
imp 4752 89
imp 4753 89
all 4754
= 2544 17
imp 4756 89
all 4757
imp 4758 89
imp 4759 191
= 25 553
imp 4761 89
all 4762
imp 4763 89
= 1213 1001
= 1082 1339
imp 4766 89
all 4767
imp 4768 89
+ 1344 247
= 17 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
imp 4777 89
imp 1335 4778
imp 4779 89
imp 4780 89
imp 470 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 4789 1815
imp 4790 89
imp 4791 89
imp 4765 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4764 4806
imp 4807 89
imp 4760 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
spec 4813 6 2512
s 554
+ 4815 1
= 4816 247
imp 4817 89
all 4818
imp 4819 89
imp 4820 191
= 2219 554
imp 4822 89
all 4823
imp 4824 89
+ 968 112
= 4826 1223
= 169 2279
imp 4828 89
all 4829
imp 4830 89
imp 4831 494
all 4832
all 4833
s 1337
* 4835 5
s 4836
= 1082 4837
imp 4838 89
all 4839
imp 4840 89
* 1 4837
+ 4842 247
= 17 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4841 4848
imp 4849 89
imp 4850 89
imp 4834 4851
imp 4852 89
imp 4853 89
imp 470 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 2722 1701
imp 4863 89
imp 4864 89
imp 4862 4865
imp 4866 89
imp 4867 89
imp 4827 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4825 4882
imp 4883 89
imp 4821 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4696 216
imp 1621 1775
imp 4891 89
imp 4892 89
imp 1768 4893
imp 4894 89
imp 4895 89
imp 4702 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4701 4910
imp 4911 89
imp 4890 4912
imp 4913 89
spec 4887 8 2512
= 4816 5
imp 4916 89
all 4917
imp 4918 89
= 18 0
imp 4919 4920
= 8 554
imp 4922 89
all 4923
imp 4924 89
= 1072 1223
* 59 3565
= 4927 17
imp 4928 89
imp 1179 4929
imp 4930 89
imp 4931 89
imp 1145 4932
imp 4933 89
imp 4934 89
imp 4862 4935
imp 4936 89
imp 4937 89
imp 4926 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4925 4952
imp 4953 89
imp 4921 4954
imp 4955 89
subst 3887 112 168 2512 4026
= 1082 112
imp 4958 89
all 4959
imp 4960 89
imp 4961 304
= 113 247
imp 4963 89
all 4964
imp 4965 89
= 1851 968
imp 1586 1903
imp 4968 89
imp 4969 89
imp 4967 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4966 4984
imp 4985 89
imp 4962 4986
imp 4987 89
= 2544 127
imp 4989 89
all 4990
imp 4991 89
imp 4992 303
= 128 553
imp 4994 89
all 4995
imp 4996 89
= 1550 1001
imp 1621 3655
imp 4999 89
imp 5000 89
imp 4789 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 4997 5018
imp 5019 89
imp 4993 5020
imp 5021 89
= 2544 245
imp 5023 89
all 5024
imp 5025 89
imp 5026 191
= 246 553
imp 5028 89
all 5029
imp 5030 89
= 1661 1001
imp 4789 1704
imp 5033 89
imp 5034 89
imp 5032 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5031 5049
imp 5050 89
imp 5027 5051
imp 5052 89
= 4816 245
imp 5054 89
all 5055
imp 5056 89
imp 5057 4450
= 246 554
imp 5059 89
all 5060
imp 5061 89
= 1661 1223
+ 553 127
* 59 5064
= 5065 17
imp 5066 89
imp 1179 5067
imp 5068 89
imp 5069 89
imp 1697 5070
imp 5071 89
imp 5072 89
imp 4862 5073
imp 5074 89
imp 5075 89
imp 5063 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5062 5090
imp 5091 89
imp 5058 5092
imp 5093 89
imp 5053 5094
imp 5022 5095
= 1277 247
imp 5097 89
all 5098
imp 5099 89
imp 5100 304
= 2219 590
imp 5102 89
all 5103
imp 5104 89
= 4826 1074
imp 2722 1627
imp 5107 89
imp 5108 89
imp 1327 5109
imp 5110 89
imp 5111 89
imp 5106 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5105 5126
imp 5127 89
imp 5101 5128
imp 5129 89
= 1277 248
imp 5131 89
all 5132
imp 5133 89
imp 5134 191
= 1082 590
imp 5136 89
all 5137
imp 5138 89
+ 1083 112
= 5140 1074
= 246 1743
imp 5142 89
all 5143
imp 5144 89
+ 1748 127
= 17 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5145 5151
imp 5152 89
imp 5153 89
imp 1740 5154
imp 5155 89
imp 5156 89
imp 470 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 1701
imp 5166 89
imp 5167 89
imp 1327 5168
imp 5169 89
imp 5170 89
imp 5141 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5139 5185
imp 5186 89
imp 5135 5187
imp 5188 89
s 1118
+ 5190 1
= 5191 248
imp 5192 89
all 5193
imp 5194 89
imp 5195 216
= 1082 1118
imp 5197 89
all 5198
imp 5199 89
= 5140 1594
= 169 2590
imp 5202 89
all 5203
imp 5204 89
imp 5205 494
all 5206
all 5207
s 1300
* 5209 5
s 5210
= 1082 5211
imp 5212 89
all 5213
imp 5214 89
* 1 5211
+ 5216 247
= 17 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5215 5222
imp 5223 89
imp 5224 89
imp 5208 5225
imp 5226 89
imp 5227 89
imp 470 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5165 1775
imp 5237 89
imp 5238 89
imp 5236 5239
imp 5240 89
imp 5241 89
imp 5201 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5200 5256
imp 5257 89
imp 5196 5258
imp 5259 89
imp 5189 5260
imp 5130 5261
all 5262
= 2258 112
imp 5264 89
all 5265
imp 5266 89
imp 5267 304
= 113 968
imp 5269 89
all 5270
imp 5271 89
= 1851 1215
imp 2306 1903
imp 5274 89
imp 5275 89
imp 5273 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5272 5290
imp 5291 89
imp 5268 5292
imp 5293 89
= 2258 268
imp 5295 89
all 5296
imp 5297 89
imp 5298 191
= 269 968
imp 5300 89
all 5301
imp 5302 89
= 1992 1215
imp 2306 2031
imp 5305 89
imp 5306 89
imp 5304 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5303 5321
imp 5322 89
imp 5299 5323
imp 5324 89
s 1083
+ 5326 1
= 5327 268
imp 5328 89
all 5329
imp 5330 89
imp 5331 216
= 269 1083
imp 5333 89
all 5334
imp 5335 89
= 1992 1559
= 169 2744
imp 5338 89
all 5339
imp 5340 89
imp 5341 494
all 5342
all 5343
s 2279
* 5345 5
s 5346
= 1082 5347
imp 5348 89
all 5349
imp 5350 89
* 1 5347
+ 5352 247
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5351 5358
imp 5359 89
imp 5360 89
imp 5344 5361
imp 5362 89
imp 5363 89
imp 470 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 2090
imp 5373 89
imp 5374 89
imp 5337 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5336 5389
imp 5390 89
imp 5332 5391
imp 5392 89
imp 5325 5393
imp 5294 5394
all 5395
all 5396
spec 2116 127 2512
spec 5397 17 5398
spec 5263 5 5399
spec 5096 1 5400
mp 4988 5401 2512
mp 4753 5402 2512
subst 4956 168 112 4957 5403
mp 4914 4915 5404
intro 5405
mp 4889 2512 5406
intro 5407
gen 5408
mp 4755 4814 5409
intro 5410
dne 5411
mp 4726 2512 5412
intro 5413
gen 5414
mp 4657 4692 5415
intro 5416
dne 5417
mp 4624 2512 5418
intro 5419
gen 5420
mp 196 4590 5421
intro 5422
dne 5423
mp 4445 2512 5424
intro 5425
+ 478 1
= 5427 5
imp 5428 89
all 5429
imp 5430 89
imp 5431 1411
= 8 168
imp 5433 89
all 5434
imp 5435 89
= 1072 248
= 169 1594
imp 5438 89
all 5439
imp 5440 89
imp 5441 494
all 5442
all 5443
* 5326 5
s 5445
= 1082 5446
imp 5447 89
all 5448
imp 5449 89
* 1 5446
+ 5451 247
= 17 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
imp 5459 89
imp 5444 5460
imp 5461 89
imp 5462 89
imp 470 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 1960
imp 5472 89
imp 5473 89
imp 5437 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5436 5488
imp 5489 89
imp 5432 5490
imp 5491 89
spec 4443 51 2512
= 4387 5
imp 5494 89
all 5495
imp 5496 89
imp 5497 1411
= 8 268
imp 5499 89
all 5500
imp 5501 89
= 1072 554
imp 4421 1960
imp 5504 89
imp 5505 89
imp 5503 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5502 5520
imp 5521 89
imp 5498 5522
imp 5523 89
spec 1492 6 2512
subst 5524 0 1 4577 5525
mp 5492 5493 5526
intro 5527
mp 4445 2512 5528
intro 5529
mp 192 5426 5530
intro 5531
dne 5532
gen 5533
intro 5534
gen 5535
mp 4448 4588 5536
mp 2122 4385 5537
intro 5538
imp 1845 89
= 112 17
imp 5541 89
= 17 112
imp 5543 89
= 112 1
imp 5545 89
= 246 5
imp 5547 89
all 5548
imp 5549 89
imp 5546 5550
imp 932 5551
spec 210 17 2512
spec 5552 112 5553
= 1082 5
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
= 8 247
imp 5560 89
all 5561
imp 5562 89
imp 5559 5563
spec 1496 112 2512
spec 5564 17 5565
mp 5540 5566 2512
mp 1850 5554 5567
= 1 112
refl 17
law 5570
subst 5569 17 112 2512 5571
mp 5541 2512 5572
intro 5573
mp 5544 5568 5574
imp 1731 4920
imp 1697 4932
imp 5577 89
imp 5578 89
imp 1768 5579
imp 5580 89
imp 5581 89
imp 1733 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 252 5596
imp 5597 89
imp 5576 5598
imp 5599 89
imp 1655 304
imp 1697 1627
imp 5602 89
imp 5603 89
imp 1586 5604
imp 5605 89
imp 5606 89
imp 1662 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 1660 5621
imp 5622 89
imp 5601 5623
imp 5624 89
imp 1544 303
imp 1586 5001
imp 5627 89
imp 5628 89
imp 1551 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 1549 5643
imp 5644 89
imp 5626 5645
imp 5646 89
+ 245 5
= 5648 247
= 2544 247
imp 5650 89
all 5651
imp 5652 89
imp 5653 2229
= 4826 1001
imp 2722 3720
imp 5656 89
imp 5657 89
imp 4789 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 2223 5675
imp 5676 89
imp 5654 5677
imp 5678 89
= 2544 248
imp 5680 89
all 5681
imp 5682 89
imp 5683 191
= 1082 553
imp 5685 89
all 5686
imp 5687 89
= 5140 1001
imp 4789 5168
imp 5690 89
imp 5691 89
imp 5689 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5688 5706
imp 5707 89
imp 5684 5708
imp 5709 89
= 4816 248
imp 5711 89
all 5712
imp 5713 89
= 113 0
imp 5714 5715
= 1082 554
imp 5717 89
all 5718
imp 5719 89
= 5140 1223
* 59 2863
= 5722 17
imp 5723 89
imp 1179 5724
imp 5725 89
imp 5726 89
imp 5165 5727
imp 5728 89
imp 5729 89
imp 4862 5730
imp 5731 89
imp 5732 89
imp 5721 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5720 5747
imp 5748 89
imp 5716 5749
imp 5750 89
imp 5710 5751
imp 5679 5752
imp 5649 5753
+ 248 17
= 5755 553
imp 1281 304
imp 1364 1627
imp 5758 89
imp 5759 89
imp 1327 5760
imp 5761 89
imp 5762 89
imp 1290 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 1288 5777
imp 5778 89
imp 5757 5779
imp 5780 89
= 1277 554
imp 5782 89
all 5783
imp 5784 89
imp 5785 191
= 2544 590
imp 5787 89
all 5788
imp 5789 89
+ 1223 112
= 5791 1074
= 246 4837
imp 5793 89
all 5794
imp 5795 89
+ 4842 127
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 89
imp 4834 5805
imp 5806 89
imp 5807 89
imp 470 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 1701
imp 5817 89
imp 5818 89
imp 1327 5819
imp 5820 89
imp 5821 89
imp 5792 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5790 5836
imp 5837 89
imp 5786 5838
imp 5839 89
= 5191 554
imp 5841 89
all 5842
imp 5843 89
imp 5844 216
= 2544 1118
imp 5846 89
all 5847
imp 5848 89
= 5791 1594
imp 5816 1775
imp 5851 89
imp 5852 89
imp 5236 5853
imp 5854 89
imp 5855 89
imp 5850 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 5849 5870
imp 5871 89
imp 5845 5872
imp 5873 89
imp 5840 5874
imp 5781 5875
imp 5756 5876
all 5877
+ 554 17
= 5879 590
= 2258 1118
imp 5881 89
all 5882
imp 5883 89
imp 5884 191
= 1277 968
imp 5886 89
all 5887
imp 5888 89
+ 1594 112
= 5890 1215
= 246 5211
imp 5892 89
all 5893
imp 5894 89
+ 5216 127
= 17 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5895 5901
imp 5902 89
imp 5903 89
imp 5208 5904
imp 5905 89
imp 5906 89
imp 470 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 1701
imp 5916 89
imp 5917 89
imp 2306 5918
imp 5919 89
imp 5920 89
imp 5891 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5889 5935
imp 5936 89
imp 5885 5937
imp 5938 89
= 5327 1118
imp 5940 89
all 5941
imp 5942 89
imp 5943 216
= 1277 1083
imp 5945 89
all 5946
imp 5947 89
= 5890 1559
imp 5915 1775
imp 5950 89
imp 5951 89
imp 5372 5952
imp 5953 89
imp 5954 89
imp 5949 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5948 5969
imp 5970 89
imp 5944 5971
imp 5972 89
imp 5939 5973
imp 4253 5974
imp 5880 5975
all 5976
all 5977
= 1539 968
= 2569 127
imp 5980 89
all 5981
imp 5982 89
imp 5983 304
= 128 1001
imp 5985 89
all 5986
imp 5987 89
= 1550 1336
imp 2617 1630
imp 5990 89
imp 5991 89
imp 5989 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 5988 6006
imp 6007 89
imp 5984 6008
imp 6009 89
= 2569 245
imp 6011 89
all 6012
imp 6013 89
imp 6014 191
= 246 1001
imp 6016 89
all 6017
imp 6018 89
= 1661 1336
imp 2617 1704
imp 6021 89
imp 6022 89
imp 6020 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6019 6037
imp 6038 89
imp 6015 6039
imp 6040 89
+ 2001 1
= 6042 245
imp 6043 89
all 6044
imp 6045 89
imp 6046 216
= 246 1223
imp 6048 89
all 6049
imp 6050 89
= 1661 1337
= 169 2919
imp 6053 89
all 6054
imp 6055 89
imp 6056 494
all 6057
all 6058
s 2590
* 6060 5
s 6061
= 1082 6062
imp 6063 89
all 6064
imp 6065 89
* 1 6062
+ 6067 247
= 17 6068
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
imp 6066 6073
imp 6074 89
imp 6075 89
imp 6059 6076
imp 6077 89
imp 6078 89
imp 470 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 1778
imp 6088 89
imp 6089 89
imp 6052 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6051 6104
imp 6105 89
imp 6047 6106
imp 6107 89
imp 6041 6108
imp 6010 6109
imp 5979 6110
all 6111
all 6112
all 6113
spec 1806 127 2512
spec 6114 112 6115
spec 5978 1 6116
spec 5878 17 6117
spec 5754 5 6118
mp 1988 6119 2512
mp 5647 6120 2512
mp 5625 6121 2512
mp 5600 2512 6122
intro 6123
gen 6124
mp 1990 5575 6125
intro 6126
dne 6127
mp 2111 2512 6128
intro 6129
imp 1731 191
imp 1768 1704
imp 6132 89
imp 6133 89
imp 1733 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 252 6148
imp 6149 89
imp 6131 6150
imp 6151 89
= 1 18
= 13 51
= 269 112
imp 6155 89
all 6156
imp 6157 89
imp 6158 1411
= 113 112
imp 6160 89
all 6161
imp 6162 89
= 1851 553
imp 1900 1468
imp 6165 89
imp 6166 89
imp 1250 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6163 6184
imp 6185 89
imp 6159 6186
imp 6187 89
imp 6158 304
imp 1250 1903
imp 6190 89
imp 6191 89
imp 6164 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6163 6206
imp 6207 89
imp 6189 6208
imp 6209 89
= 246 127
imp 6211 89
all 6212
imp 6213 89
imp 6214 303
= 128 127
imp 6216 89
all 6217
imp 6218 89
= 1550 590
imp 1876 5001
imp 6221 89
imp 6222 89
imp 6220 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6219 6237
imp 6238 89
imp 6215 6239
imp 6240 89
imp 6214 191
imp 1876 2188
imp 6243 89
imp 6244 89
imp 6220 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6219 6259
imp 6260 89
imp 6242 6261
imp 6262 89
imp 6263 291
imp 6241 6264
= 1082 247
imp 6266 89
all 6267
imp 6268 89
imp 6269 304
= 2219 247
imp 6271 89
all 6272
imp 6273 89
= 4826 968
imp 1586 5109
imp 6276 89
imp 6277 89
imp 6275 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6274 6292
imp 6293 89
imp 6270 6294
imp 6295 89
imp 6269 191
imp 1586 4865
imp 6298 89
imp 6299 89
imp 6275 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6274 6314
imp 6315 89
imp 6297 6316
imp 6317 89
imp 6318 104
imp 6296 6319
all 6320
= 2544 112
imp 6322 89
all 6323
imp 6324 89
imp 6325 304
= 113 553
imp 6327 89
all 6328
imp 6329 89
= 1851 1001
imp 4789 1903
imp 6332 89
imp 6333 89
imp 6331 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6330 6348
imp 6349 89
imp 6326 6350
imp 6351 89
imp 6325 191
imp 4789 1928
imp 6354 89
imp 6355 89
imp 6331 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6330 6370
imp 6371 89
imp 6353 6372
imp 6373 89
imp 6374 104
imp 6352 6375
all 6376
all 6377
spec 1954 17 2512
spec 6378 17 6379
spec 6321 5 6380
spec 6265 51 6381
imp 313 303
= 1550 127
imp 1438 5001
imp 6385 89
imp 6386 89
imp 6384 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 932 6401
imp 6402 89
imp 6383 6403
imp 6404 89
subst 6405 112 17 2512 2512
mp 6210 6382 6406
spec 1981 17 2512
mp 6188 6407 6408
subst 4164 5 51 6409 4200
= 231 51
imp 1725 191
imp 1655 6412
imp 4810 191
imp 4759 6414
all 6415
spec 1840 112 2512
spec 6416 168 6417
spec 6413 1 6418
= 7 245
imp 6420 89
all 6421
imp 6422 89
subst 3887 112 17 2512 4026
spec 92 168 2512
subst 6423 17 112 6424 6425
mp 1986 6419 6426
mp 2052 6427 2512
subst 4203 1 0 6428 4323
add0 51
law 6430
subst 6411 0 1 6429 6431
subst 6154 51 5 6410 6432
refl 8
law 6434
subst 6153 8 51 6433 6435
imp 6423 1411
= 1661 127
imp 1697 1468
imp 6439 89
imp 6440 89
imp 1438 6441
imp 6442 89
imp 6443 89
imp 6438 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 5550 6458
imp 6459 89
imp 6437 6460
imp 6461 89
= 268 193
refl 168
law 6464
subst 6463 17 112 6424 6465
spec 1981 168 2512
subst 6462 168 268 6466 6467
subst 6152 51 8 6436 6468
mp 2111 2512 6469
intro 6470
mp 5542 6130 6471
intro 6472
dne 6473
mp 2111 2512 6474
intro 6475
= 13 0
imp 2209 191
imp 1544 6478
spec 6416 17 6417
spec 6479 5 6480
mp 1845 6481 2512
mp 1924 6482 2512
subst 4164 5 0 6483 4200
= 2 0
= 113 268
imp 6486 89
all 6487
imp 6488 89
imp 932 5558
imp 1544 6490
= 2544 5
imp 6492 89
all 6493
imp 6494 89
imp 108 6495
imp 4759 6496
all 6497
spec 125 268 2512
spec 6498 17 6499
spec 6491 168 6500
mp 1845 6501 2512
spec 102 17 2512
mp 6489 6502 6503
mp 1986 6419 6504
mp 2052 6505 2512
subst 4203 1 0 6506 4323
add0 0
law 6508
subst 6485 0 1 6507 6509
subst 6477 0 5 6484 6510
subst 6153 8 0 6511 6435
= 1727 5
imp 6513 89
all 6514
imp 6515 89
imp 6516 1070
= 8 248
imp 6518 89
all 6519
imp 6520 89
= 1072 1083
imp 1768 1188
imp 6523 89
imp 6524 89
imp 6522 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6521 6539
imp 6540 89
imp 6517 6541
imp 6542 89
imp 6516 6543
spec 1211 268 2512
spec 6544 168 6545
= 1727 6
imp 6547 89
all 6548
imp 6549 89
imp 5558 6550
spec 175 268 2512
spec 6551 17 6552
mp 1845 6553 2512
mp 2057 6546 6554
subst 6152 0 8 6512 6555
mp 2111 2512 6556
intro 6557
mp 5540 6476 6558
intro 6559
dne 6560
intro 6561
intro 6562
gen 6563
gen 6564
gen 6565
gen 6566
mp 2117 5539 6567
intro 6568
spec 1068 1 2512
= 169 17
imp 6571 89
all 6572
imp 6573 89
imp 6574 1411
= 25 17
imp 6576 89
all 6577
imp 6578 89
= 1213 247
imp 1274 1468
imp 6581 89
imp 6582 89
imp 1110 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6579 6600
imp 6601 89
imp 6575 6602
imp 6603 89
* 52 51
= 6605 1
+ 5 0
= 6607 5
+ 17 0
= 6609 17
= 1463 5
imp 6611 6188
imp 521 6612
imp 1521 6613
imp 1521 6614
imp 6610 6615
+ 112 0
= 6617 112
imp 6214 1411
imp 1621 1468
imp 6620 89
imp 6621 89
imp 1876 6622
imp 6623 89
imp 6624 89
imp 6220 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6219 6639
imp 6640 89
imp 6619 6641
imp 6642 89
imp 1464 6643
imp 521 6644
imp 2184 6645
imp 2257 6646
imp 6618 6647
all 6648
+ 127 0
= 6650 127
imp 6269 1411
imp 2722 1468
imp 6653 89
imp 6654 89
imp 1586 6655
imp 6656 89
imp 6657 89
imp 6275 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6274 6672
imp 6673 89
imp 6652 6674
imp 6675 89
imp 1464 6676
imp 521 6677
imp 1145 6678
imp 1438 6679
imp 6651 6680
all 6681
all 6682
= 2544 553
imp 6684 89
all 6685
imp 6686 89
imp 6687 1411
= 1284 553
imp 6689 89
all 6690
imp 6691 89
= 1289 1001
imp 1364 1468
imp 6694 89
imp 6695 89
imp 4789 6696
imp 6697 89
imp 6698 89
imp 6693 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6692 6713
imp 6714 89
imp 6688 6715
imp 6716 89
imp 1464 6717
imp 1179 6718
imp 1274 6719
imp 1110 6720
imp 6580 6721
all 6722
all 6723
all 6724
= 1277 590
imp 6726 89
all 6727
imp 6728 89
imp 6729 1282
= 2264 590
imp 6731 89
all 6732
imp 6733 89
= 2269 1074
imp 2330 1370
imp 6736 89
imp 6737 89
imp 1327 6738
imp 6739 89
imp 6740 89
imp 6735 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6734 6755
imp 6756 89
imp 6730 6757
imp 6758 89
imp 1276 6759
imp 1179 6760
imp 1900 6761
imp 1250 6762
imp 6164 6763
all 6764
all 6765
all 6766
all 6767
= 2258 553
imp 6769 89
all 6770
imp 6771 89
imp 6772 1282
= 1284 968
imp 6774 89
all 6775
imp 6776 89
= 1289 1215
imp 2306 1373
imp 6779 89
imp 6780 89
imp 6778 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6777 6795
imp 6796 89
imp 6773 6797
imp 6798 89
imp 1276 6799
imp 1179 6800
imp 1274 6801
imp 1876 6802
imp 4634 6803
all 6804
all 6805
all 6806
all 6807
all 6808
spec 1405 5 2512
spec 6809 5 6810
spec 6768 51 6811
spec 6725 0 6812
spec 6683 1 6813
spec 6649 1 6814
spec 6616 51 6815
add0 5
law 6817
mp 6608 6816 6818
mp 680 6819 2512
mp 680 6820 2512
mp 695 6821 2512
* 5 51
* 6823 51
= 6824 1
spec 53 1 2512
= 6824 52
refl 6605
law 6828
subst 6827 52 1 6826 6829
subst 6825 52 1 6826 6830
mp 6606 6822 6831
mp 6604 2512 6832
intro 6833
gen 6834
mp 1067 6570 6835
intro 6836
dne 6837
gen 6838
mp 1982 6569 6839
intro 6840
= 127 112
imp 1179 89
all 6843
spec 1068 17 2512
= 247 127
= 69 193
imp 6847 89
all 6848
= 59 0
imp 6850 89
spec 198 59 2512
= 0 59
imp 235 4536
spec 189 0 2512
spec 6854 59 6855
= 231 148
imp 6857 89
all 6858
imp 6859 89
imp 235 6860
imp 309 6861
spec 646 5 2512
spec 6862 1 6863
imp 2856 235
spec 682 553 2512
spec 6865 5 6866
mp 1900 6867 2512
mp 639 6864 6868
= 269 1120
imp 6870 89
all 6871
imp 6872 89
+ 1125 112
= 17 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6880 89
imp 6881 89
imp 1117 6882
imp 6883 89
imp 6884 89
imp 470 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 235
spec 682 112 2512
spec 6894 1 6895
mp 1179 6896 2512
mp 235 6869 6897
mp 643 6856 6898
= 1 69
refl 59
law 6901
subst 6900 59 0 2512 6902
mp 6853 6899 6903
intro 6904
mp 6851 6852 6905
= 553 247
* 553 193
* 247 193
= 6908 6909
* 590 193
= 6911 6908
= 590 553
imp 6912 6913
* 968 193
= 6915 221
= 968 5
imp 6916 6917
all 6918
spec 229 553 2512
spec 6919 247 6920
spec 6914 1 6921
* 590 1
* 553 1
= 6923 6924
* 590 314
= 6926 1
* 69 553
* 314 590
= 6929 1
= 127 1
* 314 553
= 6932 1
* 5 2417
* 553 314
= 1 6935
= 6935 1
* 17 112
* 553 6938
= 6939 1
* 553 112
* 17 6941
= 6942 70
* 1 553
= 6924 6944
spec 66 247 2512
spec 6945 17 6946
refl 4093
law 6948
subst 6943 4092 2417 6947 6949
* 4035 17
* 17 553
* 6952 1
* 17 6924
= 6953 6954
spec 4060 247 4061
spec 6955 17 6956
* 553 17
* 6958 112
* 1 112
= 6959 6960
spec 6945 5 6946
refl 4106
law 6963
subst 6961 4069 4035 6962 6964
= 1 6959
* 6958 1
* 553 70
= 6967 6968
* 590 5
* 6970 1
* 590 59
= 6971 6972
all 6973
spec 86 247 2512
spec 6974 5 6975
spec 6969 17 6976
subst 6966 4106 4089 6977 6964
subst 6940 4106 6951 6965 6978
subst 6940 6951 4093 6957 6979
subst 6940 4093 6934 6950 6980
= 6935 6924
= 696 6960
spec 66 17 2512
spec 6983 5 6984
refl 4028
law 6986
subst 6982 69 4039 6985 6987
subst 6937 4089 6934 6981 6988
subst 6936 4028 6934 6989 6987
* 4039 247
* 6938 1
* 17 696
= 6992 6993
spec 4060 17 4061
spec 6994 247 6995
= 6932 6944
refl 4046
law 6998
subst 6997 69 4039 6985 6999
subst 6933 6991 6934 6996 7000
subst 6933 6934 4028 6990 7001
= 1 6932
imp 2573 2430
* 59 1001
= 7005 17
imp 7006 89
imp 1179 7007
imp 7008 89
imp 7009 89
imp 2641 7010
imp 7011 89
imp 7012 89
imp 2617 7013
imp 7014 89
imp 7015 89
imp 2581 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 2579 7030
imp 7031 89
imp 7004 7032
imp 7033 89
= 553 0
imp 2727 7035
* 59 1074
= 7037 17
imp 7038 89
imp 1179 7039
imp 7040 89
imp 7041 89
imp 2795 7042
imp 7043 89
imp 7044 89
imp 2771 7045
imp 7046 89
imp 7047 89
imp 2735 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 2733 7062
imp 7063 89
imp 7036 7064
imp 7065 89
* 696 553
= 7067 127
imp 2391 7068
imp 3617 7069
imp 3705 7070
imp 3038 7071
imp 7066 7072
= 590 0
imp 2902 7074
* 59 1215
= 7076 17
imp 7077 89
imp 1179 7078
imp 7079 89
imp 7080 89
imp 2970 7081
imp 7082 89
imp 7083 89
imp 2946 7084
imp 7085 89
imp 7086 89
imp 2910 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 2908 7101
imp 7102 89
imp 7075 7103
imp 7104 89
+ 1001 553
= 7106 1074
= 2258 1302
imp 7108 89
all 7109
imp 7110 89
+ 1307 968
= 17 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
imp 7119 89
imp 1298 7120
imp 7121 89
imp 7122 89
imp 470 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
= 3715 247
imp 3641 7132
imp 1364 7133
imp 7131 7134
imp 7107 7135
imp 7105 7136
all 7137
= 968 0
imp 3052 7139
* 59 1336
= 7141 17
imp 7142 89
imp 1179 7143
imp 7144 89
imp 7145 89
imp 3120 7146
imp 7147 89
imp 7148 89
imp 3096 7149
imp 7150 89
imp 7151 89
imp 3060 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 3058 7166
imp 7167 89
imp 7140 7168
imp 7169 89
+ 1074 590
= 7171 1215
imp 2856 1366
imp 2330 7173
imp 2306 7174
imp 7172 7175
imp 7170 7176
all 7177
all 7178
= 1001 0
imp 3200 7180
* 59 1299
= 7182 17
imp 7183 89
imp 1179 7184
imp 7185 89
imp 7186 89
imp 3268 7187
imp 7188 89
imp 7189 89
imp 3244 7190
imp 7191 89
imp 7192 89
imp 3208 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 3206 7207
imp 7208 89
imp 7181 7209
imp 7210 89
imp 1179 7006
imp 2641 7212
imp 2617 7213
imp 2581 7214
imp 7211 7215
all 7216
all 7217
all 7218
= 3350 1299
imp 7220 89
all 7221
imp 7222 89
imp 7223 1282
+ 1299 1
= 7225 1328
imp 7226 89
all 7227
imp 7228 89
+ 2271 112
= 7230 2582
= 246 3219
imp 7232 89
all 7233
imp 7234 89
+ 3224 127
= 17 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7243 89
imp 3216 7244
imp 7245 89
imp 7246 89
imp 470 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 1370
imp 7256 89
imp 7257 89
imp 3396 7258
imp 7259 89
imp 7260 89
imp 7231 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7229 7275
imp 7276 89
imp 7224 7277
imp 7278 89
imp 2795 1527
imp 2771 7280
imp 2735 7281
imp 7279 7282
all 7283
all 7284
all 7285
all 7286
+ 2590 1
= 7288 553
imp 7289 89
all 7290
imp 7291 89
imp 7292 1282
= 1284 1291
imp 7294 89
all 7295
imp 7296 89
= 1289 2736
v n23
= 169 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 494
all 7304
all 7305
s 3209
* 7307 5
s 7308
= 1082 7309
imp 7310 89
all 7311
imp 7312 89
* 1 7309
+ 7314 247
= 17 7315
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
imp 7313 7320
imp 7321 89
imp 7322 89
imp 7306 7323
imp 7324 89
imp 7325 89
imp 470 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 1373
imp 7335 89
imp 7336 89
imp 7298 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7297 7351
imp 7352 89
imp 7293 7353
imp 7354 89
= 1213 1328
imp 2946 1528
imp 7356 7357
imp 7355 7358
all 7359
all 7360
all 7361
all 7362
all 7363
spec 1537 968 2512
spec 7364 590 7365
spec 7287 247 7366
spec 7219 127 7367
spec 7179 112 7368
spec 7138 17 7369
spec 7073 5 7370
mp 7034 7371 2512
mp 2864 7372 2512
mp 3617 7373 2512
mp 1876 7374 2512
mp 1145 7375 2512
subst 7003 4046 112 7376 6999
subst 6931 4046 4028 7002 7377
imp 2573 7035
imp 2641 7042
imp 7380 89
imp 7381 89
imp 2617 7382
imp 7383 89
imp 7384 89
imp 2581 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 2579 7399
imp 7400 89
imp 7379 7401
imp 7402 89
imp 2727 7074
imp 2795 7081
imp 7405 89
imp 7406 89
imp 2771 7407
imp 7408 89
imp 7409 89
imp 2735 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 2733 7424
imp 7425 89
imp 7404 7426
imp 7427 89
* 696 590
= 7429 127
imp 2391 7430
imp 3617 7431
imp 3705 7432
imp 3038 7433
imp 7428 7434
imp 2902 7139
imp 2970 7146
imp 7437 89
imp 7438 89
imp 2946 7439
imp 7440 89
imp 7441 89
imp 2910 7442
imp 7443 89
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 2908 7456
imp 7457 89
imp 7436 7458
imp 7459 89
= 1365 247
imp 3641 7461
imp 1364 7462
imp 7131 7463
imp 7107 7464
imp 7460 7465
all 7466
imp 3052 7180
imp 3120 7187
imp 7469 89
imp 7470 89
imp 3096 7471
imp 7472 89
imp 7473 89
imp 3060 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 3058 7488
imp 7489 89
imp 7468 7490
imp 7491 89
imp 2856 7006
imp 2330 7493
imp 2306 7494
imp 7172 7495
imp 7492 7496
all 7497
all 7498
= 1074 0
imp 3200 7500
* 59 1328
= 7502 17
imp 7503 89
imp 1179 7504
imp 7505 89
imp 7506 89
imp 3268 7507
imp 7508 89
imp 7509 89
imp 3244 7510
imp 7511 89
imp 7512 89
imp 3208 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 3206 7527
imp 7528 89
imp 7501 7529
imp 7530 89
imp 1179 7038
imp 2641 7532
imp 2617 7533
imp 2581 7534
imp 7531 7535
all 7536
all 7537
all 7538
spec 7287 553 7366
spec 7539 127 7540
spec 7499 112 7541
spec 7467 17 7542
spec 7435 5 7543
mp 7403 7544 2512
mp 2864 7545 2512
mp 3617 7546 2512
mp 1876 7547 2512
mp 1145 7548 2512
subst 6930 112 4028 7378 7549
* 5 6952
= 1 6929
* 4039 553
spec 6994 553 6995
* 1 590
= 6929 7555
refl 6928
law 7557
subst 7556 69 4039 6985 7558
subst 6930 7553 7551 7554 7559
subst 7552 6928 7551 7560 7558
* 553 4039
* 590 6938
= 7563 1
* 5 6958
* 590 112
* 17 7566
= 7567 70
= 6923 7555
spec 66 553 2512
spec 7569 17 7570
refl 7565
law 7572
subst 7568 6958 6952 7571 7573
* 5 553
* 7575 17
* 17 590
* 7577 1
* 17 6923
= 7578 7579
spec 4060 553 4061
spec 7580 17 7581
* 4115 17
* 590 17
* 7584 112
= 7585 6960
spec 7569 5 7570
refl 7583
law 7588
subst 7586 4115 7575 7587 7589
= 1 7585
* 7584 1
* 590 70
= 7592 7593
* 968 5
* 7595 1
* 968 59
= 7596 7597
all 7598
spec 86 553 2512
spec 7599 5 7600
spec 7594 17 7601
subst 7591 7583 7562 7602 7589
subst 7564 7583 7576 7590 7603
subst 7564 7576 7565 7582 7604
subst 7564 7565 7551 7574 7605
= 6926 6923
* 553 69
refl 7608
law 7609
subst 7607 69 4039 6985 7610
subst 6927 7562 7551 7606 7611
subst 6927 7551 6928 7561 7612
subst 6927 6928 4028 7550 7613
subst 6925 69 193 2512 7614
mp 6910 6922 7615
mp 6907 2512 7616
intro 7617
gen 7618
mp 6849 6906 7619
intro 7620
dne 7621
mp 6846 2512 7622
intro 7623
gen 7624
mp 6844 6845 7625
intro 7626
dne 7627
mp 6842 2512 7628
intro 7629
gen 7630
mp 3496 3497 7631
intro 7632
dne 7633
mp 5541 2512 7634
intro 7635
gen 7636
mp 3496 3497 7637
intro 7638
dne 7639
mp 37 2512 7640
intro 7641
gen 7642
mp 1849 5567 7643
intro 7644
dne 7645
mp 104 2512 7646
intro 7647
spec 6479 1 6480
mp 1845 7649 2512
mp 1949 7650 2512
subst 4203 1 0 7651 4323
subst 291 0 1 7652 6483
mp 104 2512 7653
intro 7654
mp 5540 7648 7655
intro 7656
dne 7657
intro 7658
intro 7659
gen 7660
gen 7661
gen 7662
gen 7663
mp 1955 6841 7664
intro 7665
mp 1812 2512 2512
intro 7667
intro 7668
mp 1835 2512 7669
intro 7670
dne 7671
mp 1811 7672 2512
intro 7673
intro 7674
gen 7675
gen 7676
gen 7677
mp 1841 7666 7678
intro 7679
imp 5714 4920
imp 5165 4932
imp 7682 89
imp 7683 89
imp 4862 7684
imp 7685 89
imp 7686 89
imp 5721 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 5720 7701
imp 7702 89
imp 7681 7703
imp 7704 89
+ 112 17
= 7706 0
imp 5844 7707
* 59 3592
= 7709 17
imp 7710 89
imp 1179 7711
imp 7712 89
imp 7713 89
imp 5816 7714
imp 7715 89
imp 7716 89
imp 5236 7717
imp 7718 89
imp 7719 89
imp 5850 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 5849 7734
imp 7735 89
imp 7708 7736
imp 7737 89
imp 5943 4509
* 59 3680
= 7740 17
imp 7741 89
imp 1179 7742
imp 7743 89
imp 7744 89
imp 5915 7745
imp 7746 89
imp 7747 89
imp 5372 7748
imp 7749 89
imp 7750 89
imp 5949 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
all 7763
imp 7764 89
imp 5948 7765
imp 7766 89
imp 7739 7767
imp 7768 89
* 248 1
* 1153 7770
* 7771 1072
* 1118 17
= 7772 7773
* 1083 112
s 7775
+ 7776 1
= 7777 5446
imp 7778 89
all 7779
imp 7780 89
+ 5451 7775
= 17 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
imp 7789 89
imp 5444 7790
imp 7791 89
imp 7792 89
imp 470 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
* 1223 127
s 7802
+ 7803 1
= 7804 2003
imp 7805 89
all 7806
imp 7807 89
+ 2008 7802
= 17 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7808 7814
imp 7815 89
imp 7816 89
imp 2000 7817
imp 7818 89
imp 7819 89
imp 470 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
* 1594 247
s 7829
+ 7830 1
= 7831 1672
imp 7832 89
all 7833
imp 7834 89
+ 1677 7829
= 17 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7835 7841
imp 7842 89
imp 7843 89
imp 1669 7844
imp 7845 89
imp 7846 89
imp 470 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
+ 554 248
= 7856 1118
+ 1118 554
= 7858 1083
* 1559 553
s 7860
+ 7861 1
= 7862 1743
imp 7863 89
all 7864
imp 7865 89
+ 1748 7860
= 17 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
imp 7874 89
imp 1740 7875
imp 7876 89
imp 7877 89
imp 470 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
= 269 2003
imp 7887 89
all 7888
imp 7889 89
+ 2008 112
= 17 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 89
imp 2000 7899
imp 7900 89
imp 7901 89
imp 470 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
* 7773 1
* 7911 1769
= 7912 7775
= 6042 1083
imp 7914 89
all 7915
imp 7916 89
= 1769 0
imp 7917 7918
= 2258 1223
imp 7920 89
all 7921
imp 7922 89
+ 1559 112
= 7924 1337
= 246 5347
imp 7926 89
all 7927
imp 7928 89
+ 5352 127
= 17 7930
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
imp 7929 7935
imp 7936 89
imp 7937 89
imp 5344 7938
imp 7939 89
imp 7940 89
imp 470 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
* 59 3745
= 7950 17
imp 7951 89
imp 1179 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7957 89
imp 6087 7958
imp 7959 89
imp 7960 89
imp 7925 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7923 7975
imp 7976 89
imp 7919 7977
imp 7978 89
imp 7913 7979
imp 7910 7980
imp 7855 7981
imp 7886 7982
imp 7859 7983
+ 1083 1118
= 7985 1223
* 1337 590
s 7987
+ 7988 1
= 7989 4837
imp 7990 89
all 7991
imp 7992 89
+ 4842 7987
= 17 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
imp 8001 89
imp 4834 8002
imp 8003 89
imp 8004 89
imp 470 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
= 269 1672
imp 8014 89
all 8015
imp 8016 89
+ 1677 112
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 1669 8026
imp 8027 89
imp 8028 89
imp 470 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
= 4927 7802
+ 1670 1
= 8039 1223
imp 8040 89
all 8041
imp 8042 89
= 3565 0
imp 8043 8044
= 2569 1594
imp 8046 89
all 8047
imp 8048 89
+ 1337 112
= 8050 1300
= 169 3069
imp 8052 89
all 8053
imp 8054 89
imp 8055 494
all 8056
all 8057
s 2744
* 8059 5
s 8060
= 1082 8061
imp 8062 89
all 8063
imp 8064 89
* 1 8061
+ 8066 247
= 17 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8065 8072
imp 8073 89
imp 8074 89
imp 8058 8075
imp 8076 89
imp 8077 89
imp 470 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
= 246 6062
imp 8087 89
all 8088
imp 8089 89
+ 6067 127
= 17 8091
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
imp 8090 8096
imp 8097 89
imp 8098 89
imp 6059 8099
imp 8100 89
imp 8101 89
imp 470 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
+ 1074 1001
* 59 8111
= 8112 17
imp 8113 89
imp 1179 8114
imp 8115 89
imp 8116 89
imp 8110 8117
imp 8118 89
imp 8119 89
imp 8086 8120
imp 8121 89
imp 8122 89
imp 8051 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8049 8137
imp 8138 89
imp 8045 8139
imp 8140 89
imp 8038 8141
imp 8037 8142
imp 5165 8143
imp 8013 8144
imp 7986 8145
all 8146
+ 1223 1083
= 8148 1594
= 269 1743
imp 8150 89
all 8151
imp 8152 89
+ 1748 112
= 17 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8153 8159
imp 8160 89
imp 8161 89
imp 1740 8162
imp 8163 89
imp 8164 89
imp 470 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
+ 1741 1
= 8174 1594
imp 8175 89
all 8176
imp 8177 89
= 3592 0
imp 8178 8179
= 2723 1559
imp 8181 89
all 8182
imp 8183 89
+ 1300 112
= 8185 2279
= 169 3217
imp 8187 89
all 8188
imp 8189 89
imp 8190 494
all 8191
all 8192
s 2919
* 8194 5
s 8195
= 1082 8196
imp 8197 89
all 8198
imp 8199 89
* 1 8196
+ 8201 247
= 17 8202
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
imp 8200 8207
imp 8208 89
imp 8209 89
imp 8193 8210
imp 8211 89
imp 8212 89
imp 470 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
= 246 8061
imp 8222 89
all 8223
imp 8224 89
+ 8066 127
= 17 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8225 8231
imp 8232 89
imp 8233 89
imp 8058 8234
imp 8235 89
imp 8236 89
imp 470 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
+ 1215 1074
* 59 8246
= 8247 17
imp 8248 89
imp 1179 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
imp 8254 89
imp 8221 8255
imp 8256 89
imp 8257 89
imp 8186 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8184 8272
imp 8273 89
imp 8180 8274
imp 8275 89
imp 7710 8276
imp 8173 8277
imp 5816 8278
imp 5236 8279
imp 8149 8280
all 8281
all 8282
+ 4835 1
= 8284 1559
imp 8285 89
all 8286
imp 8287 89
= 3680 0
imp 8288 8289
= 2898 1337
imp 8291 89
all 8292
imp 8293 89
+ 2279 112
= 8295 2590
= 169 3369
imp 8297 89
all 8298
imp 8299 89
imp 8300 494
all 8301
all 8302
s 3069
* 8304 5
s 8305
= 1082 8306
imp 8307 89
all 8308
imp 8309 89
* 1 8306
+ 8311 247
= 17 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
imp 8319 89
imp 8303 8320
imp 8321 89
imp 8322 89
imp 470 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
= 246 8196
imp 8332 89
all 8333
imp 8334 89
+ 8201 127
= 17 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
imp 8343 89
imp 8193 8344
imp 8345 89
imp 8346 89
imp 470 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
+ 1336 1215
* 59 8356
= 8357 17
imp 8358 89
imp 1179 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
imp 8364 89
imp 8331 8365
imp 8366 89
imp 8367 89
imp 8296 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8294 8382
imp 8383 89
imp 8290 8384
imp 8385 89
imp 7741 8386
imp 1179 8387
imp 5915 8388
imp 5372 8389
imp 5949 8390
all 8391
all 8392
all 8393
+ 5209 1
= 8395 1337
imp 8396 89
all 8397
imp 8398 89
imp 8399 1282
= 3048 1300
imp 8401 89
all 8402
imp 8403 89
+ 2590 112
= 8405 2744
= 169 7307
imp 8407 89
all 8408
imp 8409 89
imp 8410 494
all 8411
all 8412
s 3217
* 8414 5
s 8415
= 1082 8416
imp 8417 89
all 8418
imp 8419 89
* 1 8416
+ 8421 247
= 17 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8420 8427
imp 8428 89
imp 8429 89
imp 8413 8430
imp 8431 89
imp 8432 89
imp 470 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
= 246 8306
imp 8442 89
all 8443
imp 8444 89
+ 8311 127
= 17 8446
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 8445 8451
imp 8452 89
imp 8453 89
imp 8303 8454
imp 8455 89
imp 8456 89
imp 470 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 1370
imp 8466 89
imp 8467 89
imp 8441 8468
imp 8469 89
imp 8470 89
imp 8406 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8404 8485
imp 8486 89
imp 8400 8487
imp 8488 89
imp 1276 8489
imp 1179 8490
imp 7949 8491
imp 6087 8492
imp 7925 8493
all 8494
all 8495
all 8496
all 8497
= 1213 1300
+ 5345 1
= 8500 553
imp 8501 89
all 8502
imp 8503 89
imp 8504 1282
= 1284 2279
imp 8506 89
all 8507
imp 8508 89
= 1289 2919
s 3361
= 169 8511
imp 8512 89
all 8513
imp 8514 89
imp 8515 494
all 8516
all 8517
s 3369
* 8519 5
s 8520
= 1082 8521
imp 8522 89
all 8523
imp 8524 89
* 1 8521
+ 8526 247
= 17 8527
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
imp 8525 8532
imp 8533 89
imp 8534 89
imp 8518 8535
imp 8536 89
imp 8537 89
imp 470 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 1373
imp 8547 89
imp 8548 89
imp 8510 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8509 8563
imp 8564 89
imp 8505 8565
imp 8566 89
imp 1276 8567
imp 1179 8568
imp 1274 8569
imp 8086 8570
imp 8499 8571
all 8572
all 8573
all 8574
all 8575
all 8576
spec 1405 1118 2512
spec 8577 554 8578
spec 8498 1072 8579
spec 8394 248 8580
spec 8283 7773 8581
spec 8147 1153 8582
spec 7984 7770 8583
= 7858 1
+ 554 247
s 8586
+ 1118 553
s 8588
= 8589 193
refl 8587
law 8591
subst 8590 8586 590 2512 8592
+ 247 553
+ 51 8594
+ 51 8595
= 1 8589
= 8589 1
+ 8595 51
+ 553 590
+ 51 8600
+ 8601 51
= 8602 1
+ 8594 51
+ 51 8604
+ 8600 51
+ 51 8606
= 8607 231
= 8606 1
+ 51 553
+ 247 8610
+ 553 231
+ 51 1284
= 8612 8613
+ 590 8
+ 5 2264
= 8615 8616
all 8617
spec 34 247 2512
spec 8618 51 8619
spec 8614 553 8620
+ 553 51
+ 247 8622
+ 590 51
+ 553 8624
= 8625 1284
+ 1 590
= 2264 8627
spec 15 553 2512
spec 8628 51 8629
refl 8623
law 8631
subst 8626 8622 8610 8630 8632
+ 8600 1
+ 553 2264
= 8634 8635
+ 590 5
+ 8637 1
= 8638 8615
all 8639
spec 23 247 2512
spec 8640 553 8641
spec 8636 51 8642
subst 8609 8623 8611 8633 8643
subst 8609 8611 8595 8621 8644
refl 8605
law 8646
subst 8608 8604 8595 8645 8647
+ 8601 1
+ 51 8634
= 8649 8650
+ 51 5
+ 8652 1
+ 51 8
= 8653 8654
all 8655
spec 23 51 2512
spec 8656 8594 8657
spec 8651 51 8658
subst 8603 8605 8596 8648 8659
s 8595
= 1 8602
+ 8595 0
s 8663
+ 8601 0
s 8665
= 8666 193
add0 8595
law 8668
refl 8664
law 8670
subst 8667 8663 8595 8669 8671
addS 8595 0
law 8673
subst 8603 8664 8661 8672 8674
refl 8599
law 8676
subst 8662 8599 8661 8675 8677
= 8588 1
+ 8610 247
+ 51 590
+ 8681 553
= 8682 1
+ 51 3565
+ 51 3592
= 8685 231
spec 8628 247 8629
refl 8684
law 8688
subst 8686 3565 8594 8687 8689
+ 8681 1
+ 51 2264
= 8691 8692
spec 8656 553 8657
spec 8693 247 8694
subst 8683 8684 8595 8690 8695
+ 1 553
= 8588 8697
= 1118 1
= 1 8624
= 8624 1
+ 553 0
s 8702
+ 590 0
s 8704
= 8705 193
add0 553
law 8707
refl 8703
law 8709
subst 8706 8702 553 8708 8710
addS 553 0
law 8712
subst 8701 8703 554 8711 8713
refl 8622
law 8715
subst 8700 8622 554 8714 8716
subst 8699 8622 8610 8630 8717
refl 8586
law 8719
subst 8698 554 8610 8718 8720
subst 8679 8680 8595 8696 8721
subst 8590 8586 8595 8722 8592
subst 8598 8661 8599 8678 8723
subst 8598 8599 8596 8660 8724
subst 8597 8587 8596 8725 8592
+ 51 247
+ 8610 8727
+ 8681 8610
= 8729 1
+ 553 8727
+ 51 8731
+ 590 8610
+ 51 8733
= 8734 231
= 8733 1
+ 590 231
= 8737 8692
+ 968 8
+ 5 2575
= 8739 8740
all 8741
spec 34 553 2512
spec 8742 51 8743
spec 8738 247 8744
subst 8736 8684 8595 8690 8745
refl 8732
law 8747
subst 8735 8731 8595 8746 8748
spec 8693 8727 8694
subst 8730 8732 8596 8749 8750
+ 8610 248
+ 8681 554
= 8753 8691
= 554 1
+ 247 51
= 1284 8697
spec 15 247 2512
spec 8757 51 8758
= 1 8622
= 8622 1
+ 247 0
s 8762
= 8703 193
add0 247
law 8765
refl 8763
law 8767
subst 8764 8762 247 8766 8768
addS 247 0
law 8770
subst 8761 8763 248 8769 8771
refl 8756
law 8773
subst 8760 8756 248 8772 8774
subst 8755 8756 8727 8759 8775
refl 8752
law 8777
subst 8754 248 8727 8776 8778
+ 1 554
= 7858 8780
refl 7856
law 8782
subst 8781 554 8610 8718 8783
subst 8585 8752 8728 8779 8784
subst 8585 8728 8596 8751 8785
subst 8585 8596 8587 8726 8786
subst 8585 8587 1118 8593 8787
mp 7857 8584 8788
* 1559 112
s 8790
+ 8791 1
= 8792 1743
imp 8793 89
all 8794
imp 8795 89
+ 1748 8790
= 17 8797
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
imp 8796 8802
imp 8803 89
imp 8804 89
imp 1740 8805
imp 8806 89
imp 8807 89
imp 470 8808
imp 8809 89
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 3029 8816
spec 1064 590 2512
spec 8817 17 8818
mp 1876 8819 2512
mp 7855 8789 8820
* 1594 112
s 8822
+ 8823 1
= 8824 1672
imp 8825 89
all 8826
imp 8827 89
+ 1677 8822
= 17 8829
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
imp 8828 8834
imp 8835 89
imp 8836 89
imp 1669 8837
imp 8838 89
imp 8839 89
imp 470 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 2856 8848
spec 1064 553 2512
spec 8849 5 8850
mp 1900 8851 2512
mp 7828 8821 8852
* 1223 112
s 8854
+ 8855 1
= 8856 2003
imp 8857 89
all 8858
imp 8859 89
+ 2008 8854
= 17 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8860 8866
imp 8867 89
imp 8868 89
imp 2000 8869
imp 8870 89
imp 8871 89
imp 470 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 3641 8880
spec 1064 247 2512
spec 8881 1 8882
mp 2391 8883 2512
mp 7801 8853 8884
* 7773 1153
* 8886 1769
= 8887 1
* 5 7770
* 8889 127
* 554 8890
* 1153 1
* 8892 112
* 248 8893
+ 8891 8894
* 17 1153
* 8896 247
* 1118 8897
* 7773 5
* 8899 127
* 554 8900
+ 8898 8901
= 8902 1
* 554 17
* 248 17
+ 8904 8905
* 1118 112
* 554 112
+ 8907 8908
* 193 112
= 8909 8910
= 1 968
= 1 8588
subst 8913 8586 590 2512 8720
refl 590
law 8915
subst 8912 590 8586 8914 8916
= 8909 1
+ 2417 6952
+ 17 8919
+ 17 8920
* 8587 17
* 8589 112
= 1 8923
= 8923 1
* 8596 17
+ 51 8601
* 8927 112
= 8928 1
* 51 17
* 8595 17
+ 8930 8931
* 51 112
* 8601 112
+ 8933 8934
= 8935 1
+ 17 8931
+ 112 8934
= 8938 113
= 8934 1
* 8594 17
+ 8930 8941
* 8600 112
+ 8933 8943
= 8944 1
+ 17 8941
+ 112 8943
= 8947 113
= 8943 1
+ 4092 6958
+ 6941 7566
= 8951 1
+ 2417 6958
+ 2432 7566
= 8954 2433
refl 8953
law 8956
subst 8955 6958 6952 7571 8957
+ 1 7566
= 8951 8959
refl 8950
law 8961
subst 8960 4092 2417 6947 8962
subst 8952 8953 8919 8958 8963
* 8600 1
+ 6924 6923
= 8965 8966
* 8637 1
+ 6923 59
= 8968 8969
all 8970
spec 80 247 2512
spec 8971 553 8972
spec 8967 17 8973
subst 8949 8950 8919 8964 8974
refl 8946
law 8976
subst 8948 8941 8919 8975 8977
+ 1 8943
= 8944 8979
spec 56 17 2512
refl 8942
law 8982
subst 8980 8930 17 8981 8983
subst 8945 8946 8920 8978 8984
* 8601 1
+ 55 8965
= 8986 8987
* 8652 1
+ 55 59
= 8989 8990
all 8991
spec 80 51 2512
spec 8992 8594 8993
spec 8988 17 8994
subst 8940 8942 8920 8985 8995
refl 8937
law 8997
subst 8939 8931 8920 8996 8998
+ 1 8934
= 8935 9000
refl 8932
law 9002
subst 9001 8930 17 8981 9003
subst 8936 8937 8921 8999 9004
* 8927 1
+ 55 8986
= 9006 9007
spec 8992 8595 8993
spec 9008 17 9009
subst 8929 8932 8921 9005 9010
= 8923 6960
refl 8922
law 9013
subst 9012 8587 8596 8725 9014
subst 8925 8926 8921 9011 9015
subst 8924 8922 8921 9016 9014
+ 17 6952
+ 17 2417
+ 9018 9019
* 112 590
+ 112 9021
+ 112 2432
+ 9022 9023
= 9024 1
+ 6952 9019
+ 17 9026
+ 9021 9023
+ 112 9028
= 9029 113
= 9028 1
+ 6952 2417
+ 17 9032
+ 9021 2432
+ 112 9034
= 9035 113
+ 9021 1
+ 1 9021
= 9037 9038
spec 15 6952 2512
spec 9039 2417 9040
refl 9033
law 9042
subst 9036 9032 8919 9041 9043
+ 9021 113
+ 112 9037
= 9045 9046
* 127 968
+ 9048 8
+ 9048 1
+ 5 9050
= 9049 9051
all 9052
spec 34 6952 2512
spec 9053 17 9054
spec 9047 2417 9055
subst 9031 9033 8920 9044 9056
refl 9027
law 9058
subst 9030 9026 8920 9057 9059
+ 9022 1
= 9061 9046
+ 127 5
+ 9063 1
+ 127 8
= 9064 9065
all 9066
spec 23 17 2512
spec 9067 6952 9068
spec 9062 9019 9069
subst 9025 9027 8921 9060 9070
+ 9018 8905
+ 9022 8908
= 9073 9061
= 8908 1
* 8727 17
* 8610 112
= 9077 1
+ 8930 4092
+ 8933 6941
= 9080 1
+ 17 4092
+ 112 6941
= 9083 113
refl 9082
law 9085
subst 9084 4092 2417 6947 9086
+ 1 6941
= 9080 9088
refl 9079
law 9090
subst 9089 8930 17 8981 9091
subst 9081 9082 9019 9087 9092
* 8610 1
+ 55 6924
= 9094 9095
spec 8992 247 8993
spec 9096 17 9097
subst 9078 9079 9019 9093 9098
= 8908 6960
refl 8905
law 9101
subst 9100 248 8727 8776 9102
subst 9075 9076 9019 9099 9103
refl 9072
law 9105
subst 9074 8905 9019 9104 9106
+ 1 8908
= 8909 9108
= 8907 1
* 8610 17
* 8681 112
= 9112 1
+ 8930 6958
+ 8933 7566
= 9115 1
+ 17 6958
+ 112 7566
= 9118 113
refl 9117
law 9120
subst 9119 6958 6952 7571 9121
= 9115 8959
refl 9114
law 9124
subst 9123 8930 17 8981 9125
subst 9116 9117 9018 9122 9126
* 8681 1
+ 55 6923
= 9128 9129
spec 8992 553 8993
spec 9130 17 9131
subst 9113 9114 9018 9127 9132
= 8907 6960
refl 8904
law 9135
subst 9134 554 8610 8718 9136
subst 9110 9111 9018 9133 9137
refl 8906
law 9139
subst 9109 8904 9018 9138 9140
subst 8918 9072 9020 9107 9141
subst 8918 9020 8921 9071 9142
subst 8918 8921 8922 9017 9143
subst 8911 8586 590 8917 9144
* 1118 1
+ 9146 8901
= 9147 8909
= 1 8897
+ 553 248
= 9150 590
imp 2262 1282
imp 2306 6738
imp 9153 89
imp 9154 89
imp 2270 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 2268 9169
imp 9170 89
imp 9152 9171
imp 9172 89
+ 590 554
= 9174 968
* 70 247
= 9176 112
imp 7910 9177
imp 1876 9178
imp 3617 9179
imp 9175 9180
imp 7034 9181
+ 968 1118
= 9183 1001
= 3650 127
imp 8037 9185
imp 2722 9186
imp 3705 9187
imp 9184 9188
imp 7066 9189
all 9190
+ 1001 1083
= 9192 1074
imp 8173 3716
imp 1364 9194
imp 1327 9195
imp 9193 9196
imp 7105 9197
all 9198
all 9199
imp 1179 1366
imp 2330 9201
imp 2306 9202
imp 2270 9203
imp 7170 9204
all 9205
all 9206
all 9207
spec 3820 127 3862
spec 9208 248 9209
spec 9200 17 9210
spec 9191 5 9211
spec 9182 7770 9212
mp 9173 9213 2512
= 9174 1
subst 8913 8586 8595 8722 8720
= 9174 2264
refl 9150
law 9218
subst 9217 248 8727 8776 9219
subst 9215 8731 8595 8746 9220
subst 9215 8595 8586 9216 9221
subst 9215 8586 590 2512 9222
mp 9151 9214 9223
mp 1876 9224 2512
mp 1900 9225 2512
mp 7801 9226 8884
refl 8890
law 9228
subst 9149 8890 17 9227 9229
* 554 1
+ 8907 9231
= 9232 8909
= 1 8900
= 8586 590
imp 5884 2229
imp 5915 3720
imp 9237 89
imp 9238 89
imp 2306 9239
imp 9240 89
imp 9241 89
imp 5891 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 5889 9256
imp 9257 89
imp 9236 9258
imp 9259 89
= 2569 1083
imp 9261 89
all 9262
imp 9263 89
imp 9264 1282
= 2258 1001
imp 9266 89
all 9267
imp 9268 89
= 7924 1336
imp 7949 1370
imp 9271 89
imp 9272 89
imp 2617 9273
imp 9274 89
imp 9275 89
imp 9270 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9269 9290
imp 9291 89
imp 9265 9292
imp 9293 89
= 8588 968
* 7911 127
= 9296 112
imp 3641 9297
imp 7855 9298
imp 3617 9299
imp 9295 9300
imp 9294 9301
= 2723 1223
imp 9303 89
all 9304
imp 9305 89
imp 9306 2430
= 2569 1074
imp 9308 89
all 9309
imp 9310 89
= 8050 1299
imp 8110 7010
imp 9313 89
imp 9314 89
imp 2771 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9311 9332
imp 9333 89
imp 9307 9334
imp 9335 89
+ 1083 590
= 9337 1001
= 1622 127
imp 2856 9339
imp 5165 9340
imp 3705 9341
imp 9338 9342
imp 9336 9343
all 9344
= 2898 1594
imp 9346 89
all 9347
imp 9348 89
imp 9349 7035
= 2723 1215
imp 9351 89
all 9352
imp 9353 89
= 8185 1328
imp 8245 7042
imp 9356 89
imp 9357 89
imp 2946 9358
imp 9359 89
imp 9360 89
imp 9355 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9354 9375
imp 9376 89
imp 9350 9377
imp 9378 89
+ 1223 968
= 9380 1074
imp 3029 3651
imp 5816 9382
imp 1327 9383
imp 9381 9384
imp 9379 9385
all 9386
all 9387
= 3048 1559
imp 9389 89
all 9390
imp 9391 89
imp 9392 7074
= 2898 1336
imp 9394 89
all 9395
imp 9396 89
= 8295 1291
imp 8355 7081
imp 9399 89
imp 9400 89
imp 3096 9401
imp 9402 89
imp 9403 89
imp 9398 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9397 9418
imp 9419 89
imp 9393 9420
imp 9421 89
imp 1179 3716
imp 5915 9423
imp 2306 9424
imp 5891 9425
imp 9422 9426
all 9427
all 9428
all 9429
= 3196 1337
imp 9431 89
all 9432
imp 9433 89
imp 9434 1282
= 3048 1299
imp 9436 89
all 9437
imp 9438 89
= 8405 2271
imp 3244 8468
imp 9441 89
imp 9442 89
imp 9440 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9439 9457
imp 9458 89
imp 9435 9459
imp 9460 89
imp 7949 1527
imp 2617 9462
imp 9270 9463
imp 9461 9464
all 9465
all 9466
all 9467
all 9468
spec 3860 554 3861
spec 9469 112 9470
spec 9430 247 9471
spec 9388 17 9472
spec 9345 1153 9473
spec 9302 1 9474
mp 9260 9475 2512
mp 9235 9476 2512
mp 1876 9477 2512
mp 7828 9478 8852
mp 2391 9479 2512
refl 8893
law 9481
subst 9234 8893 17 9480 9482
subst 9233 17 8893 9483 9140
subst 9148 17 8890 9230 9484
subst 8903 8906 7773 9145 9485
* 5 112
* 1 9487
* 112 247
* 5 9489
* 1 9490
* 247 553
* 112 9492
* 5 9493
* 1 9494
* 5 2432
* 1 9496
* 127 247
* 5 9498
* 1 9499
* 127 9492
* 5 9501
* 1 9502
* 127 553
* 5 9504
* 1 9505
+ 9503 9506
+ 9500 9507
+ 4030 9508
+ 9497 9509
+ 9495 9510
+ 9491 9511
+ 9488 9512
= 1 8902
+ 9495 9497
+ 9491 9515
+ 9488 9516
+ 9509 9517
* 17 9492
* 5 9519
* 553 590
* 247 9521
* 17 9522
* 5 9523
* 247 590
* 17 9525
* 5 9526
+ 9524 9527
+ 9520 9528
+ 6934 9529
* 17 127
* 5 9531
* 17 9504
* 5 9533
* 127 9521
* 17 9535
* 5 9536
* 127 590
* 17 9538
* 5 9539
+ 9537 9540
+ 9534 9541
+ 9532 9542
+ 9530 9543
= 9544 1
+ 9497 9508
+ 9495 9546
+ 9491 9547
+ 9488 9548
+ 4030 9549
+ 9540 9529
+ 9537 9551
+ 9534 9552
+ 9532 9553
+ 6934 9554
= 9555 1
+ 4030 9548
+ 9488 9557
+ 6934 9553
+ 9532 9559
+ 9532 1
= 9560 9561
= 9559 1
+ 4030 9547
+ 9491 9564
+ 6934 9552
+ 9534 9566
+ 9534 1
= 9567 9568
= 9566 1
+ 4030 9546
+ 9495 9571
+ 6934 9551
+ 9537 9573
+ 9537 1
= 9574 9575
+ 9540 1
+ 6934 9577
+ 6934 1
+ 9540 9579
= 9578 9580
* 17 2432
+ 9582 8
+ 9582 1
+ 5 9584
= 9583 9585
all 9586
spec 34 4030 2512
spec 9587 9497 9588
spec 9581 9508 9589
refl 9572
law 9591
subst 9576 9571 9510 9590 9592
+ 6934 9575
+ 9537 9579
= 9594 9595
spec 9587 9495 9588
spec 9596 9546 9597
subst 9570 9572 9511 9593 9598
refl 9565
law 9600
subst 9569 9564 9511 9599 9601
+ 6934 9568
+ 9534 9579
= 9603 9604
spec 9587 9491 9588
spec 9605 9547 9606
subst 9563 9565 9512 9602 9607
refl 9558
law 9609
subst 9562 9557 9512 9608 9610
+ 6934 9561
+ 9532 9579
= 9612 9613
spec 9587 9488 9588
spec 9614 9548 9615
subst 9556 9558 9513 9611 9616
+ 9508 9517
+ 4030 9618
+ 9529 9543
+ 6934 9620
= 9621 9579
= 9620 1
+ 9497 9507
+ 9495 9624
+ 9491 9625
+ 9488 9626
+ 9500 9627
+ 9540 9528
+ 9537 9629
+ 9534 9630
+ 9532 9631
+ 9520 9632
= 9633 1
+ 9500 9626
+ 9488 9635
+ 9520 9631
+ 9532 9637
= 9638 9561
= 9637 1
+ 9500 9625
+ 9491 9641
+ 9520 9630
+ 9534 9643
= 9644 9568
= 9643 1
+ 9500 9624
+ 9495 9647
+ 9520 9629
+ 9537 9649
= 9650 9575
+ 9520 9577
+ 9520 1
+ 9540 9653
= 9652 9654
* 112 9521
* 17 9656
+ 9657 8
+ 9657 1
+ 5 9659
= 9658 9660
all 9661
spec 34 9500 2512
spec 9662 9497 9663
spec 9655 9507 9664
refl 9648
law 9666
subst 9651 9647 9546 9665 9667
+ 9520 9575
+ 9537 9653
= 9669 9670
spec 9662 9495 9663
spec 9671 9624 9672
subst 9646 9648 9547 9668 9673
refl 9642
law 9675
subst 9645 9641 9547 9674 9676
+ 9520 9568
+ 9534 9653
= 9678 9679
spec 9662 9491 9663
spec 9680 9625 9681
subst 9640 9642 9548 9677 9682
refl 9636
law 9684
subst 9639 9635 9548 9683 9685
+ 9520 9561
+ 9532 9653
= 9687 9688
spec 9662 9488 9663
spec 9689 9626 9690
subst 9634 9636 9549 9686 9691
+ 9507 9517
+ 9500 9693
+ 9528 9543
+ 9520 9695
= 9696 9653
= 9695 1
+ 9497 9506
+ 9495 9699
+ 9491 9700
+ 9488 9701
+ 9503 9702
+ 9540 9527
+ 9537 9704
+ 9534 9705
+ 9532 9706
+ 9524 9707
= 9708 1
+ 9503 9701
+ 9488 9710
+ 9524 9706
+ 9532 9712
= 9713 9561
= 9712 1
+ 9503 9700
+ 9491 9716
+ 9524 9705
+ 9534 9718
= 9719 9568
= 9718 1
+ 9503 9699
+ 9495 9722
+ 9524 9704
+ 9537 9724
= 9725 9575
+ 9524 9577
+ 9524 1
+ 9540 9728
= 9727 9729
* 590 968
* 553 9731
* 112 9732
* 17 9733
+ 9734 8
+ 9734 1
+ 5 9736
= 9735 9737
all 9738
spec 34 9503 2512
spec 9739 9497 9740
spec 9730 9506 9741
refl 9723
law 9743
subst 9726 9722 9624 9742 9744
+ 9524 9575
+ 9537 9728
= 9746 9747
spec 9739 9495 9740
spec 9748 9699 9749
subst 9721 9723 9625 9745 9750
refl 9717
law 9752
subst 9720 9716 9625 9751 9753
+ 9524 9568
+ 9534 9728
= 9755 9756
spec 9739 9491 9740
spec 9757 9700 9758
subst 9715 9717 9626 9754 9759
refl 9711
law 9761
subst 9714 9710 9626 9760 9762
+ 9524 9561
+ 9532 9728
= 9764 9765
spec 9739 9488 9740
spec 9766 9701 9767
subst 9709 9711 9627 9763 9768
+ 9506 9517
+ 9503 9770
+ 9527 9543
+ 9524 9772
= 9773 9728
= 9772 1
+ 9506 9516
+ 9488 9776
+ 9527 9542
+ 9532 9778
= 9779 9561
= 9778 1
+ 9506 9515
+ 9491 9782
+ 9527 9541
+ 9534 9784
= 9785 9568
= 9784 1
+ 9506 9497
+ 9495 9788
+ 9527 9540
+ 9537 9790
= 9791 9575
+ 9527 1
+ 1 9527
= 9793 9794
spec 15 9506 2512
spec 9795 9497 9796
refl 9789
law 9798
subst 9792 9788 9699 9797 9799
+ 9527 9575
+ 9537 9793
= 9801 9802
* 553 968
* 112 9804
* 17 9805
+ 9806 8
+ 9806 1
+ 5 9808
= 9807 9809
all 9810
spec 34 9506 2512
spec 9811 9495 9812
spec 9803 9497 9813
subst 9787 9789 9700 9800 9814
refl 9783
law 9816
subst 9786 9782 9700 9815 9817
+ 9527 9568
+ 9534 9793
= 9819 9820
spec 9811 9491 9812
spec 9821 9515 9822
subst 9781 9783 9701 9818 9823
refl 9777
law 9825
subst 9780 9776 9701 9824 9826
+ 9527 9561
+ 9532 9793
= 9828 9829
spec 9811 9488 9812
spec 9830 9516 9831
subst 9775 9777 9702 9827 9832
refl 9771
law 9834
subst 9774 9770 9702 9833 9835
+ 9528 1
+ 9524 9793
= 9837 9838
+ 9734 5
+ 9840 1
= 9841 9735
all 9842
spec 23 9503 2512
spec 9843 9506 9844
spec 9839 9517 9845
subst 9698 9771 9703 9836 9846
subst 9698 9703 9627 9769 9847
refl 9694
law 9849
subst 9697 9693 9627 9848 9850
+ 9529 1
+ 9520 9837
= 9852 9853
+ 9657 5
+ 9855 1
= 9856 9658
all 9857
spec 23 9500 2512
spec 9858 9507 9859
spec 9854 9517 9860
subst 9623 9694 9628 9851 9861
subst 9623 9628 9549 9692 9862
refl 9619
law 9864
subst 9622 9618 9549 9863 9865
+ 9530 1
+ 6934 9852
= 9867 9868
+ 9582 5
+ 9870 1
= 9871 9583
all 9872
spec 23 4030 2512
spec 9873 9508 9874
spec 9869 9517 9875
subst 9545 9619 9550 9866 9876
subst 9545 9550 9513 9617 9877
+ 9509 8894
+ 9530 8901
= 9880 9867
= 8901 1
+ 9488 9497
* 8727 9883
+ 9532 9540
* 8610 9885
= 9886 1
+ 9491 9495
+ 9883 9888
+ 9534 9537
+ 9885 9890
= 9891 1
+ 9497 9888
+ 9488 9893
+ 9540 9890
+ 9532 9895
= 9896 9561
= 9895 1
+ 9497 9495
+ 9491 9899
+ 9540 9537
+ 9534 9901
= 9902 9568
+ 1 9540
= 9577 9904
spec 15 9497 2512
spec 9905 9495 9906
refl 9900
law 9908
subst 9903 9899 9515 9907 9909
+ 9540 9568
+ 9534 9577
= 9911 9912
* 247 968
* 112 9914
* 17 9915
+ 9916 8
+ 9916 1
+ 5 9918
= 9917 9919
all 9920
spec 34 9497 2512
spec 9921 9491 9922
spec 9913 9495 9923
subst 9898 9900 9516 9910 9924
refl 9894
law 9926
subst 9897 9893 9516 9925 9927
+ 9885 1
+ 9532 9577
= 9929 9930
* 17 9489
+ 9932 5
+ 9933 1
+ 9932 8
= 9934 9935
all 9936
spec 23 9488 2512
spec 9937 9497 9938
spec 9931 9888 9939
subst 9892 9894 9517 9928 9940
* 51 9883
* 247 9883
+ 9942 9943
* 51 9885
* 553 9885
+ 9945 9946
= 9947 1
+ 9883 9943
+ 9885 9946
= 9950 9929
= 9946 1
* 247 9488
* 247 9497
+ 9953 9954
* 553 9532
* 553 9540
+ 9956 9957
= 9958 1
+ 9491 9954
+ 9534 9957
= 9961 9568
= 9957 1
* 247 9496
* 1 9964
* 553 9539
* 5 9966
= 9967 59
= 9966 1
* 247 2432
* 5 9970
* 553 9538
* 17 9972
= 9973 70
= 9972 1
* 9489 553
* 9504 1
* 127 6924
= 9977 9978
all 4114
spec 86 112 2512
spec 9980 247 9981
spec 9979 553 9982
* 247 112
* 9984 553
* 553 127
* 9986 590
= 9987 7555
spec 6945 112 6946
refl 9985
law 9990
subst 9988 9984 9489 9989 9991
= 1 9987
* 9986 1
* 553 4067
= 9994 9995
spec 6974 112 6975
spec 9996 553 9997
subst 9993 9985 9970 9998 9991
subst 9975 9985 9976 9992 9999
subst 9975 9976 9493 9983 10000
refl 9971
law 10002
subst 9974 9970 9493 10001 10003
* 4035 2432
spec 6955 2432 6956
* 4069 2432
* 6958 9538
* 1 9538
= 10008 10009
refl 10007
law 10011
subst 10010 4069 4035 6962 10012
= 1 10008
spec 6969 2432 6976
subst 10014 10007 9964 10015 10012
subst 9969 10007 10005 10013 10016
subst 9969 10005 9971 10006 10017
subst 9969 9971 9494 10004 10018
refl 9965
law 10020
subst 9968 9964 9494 10019 10021
* 4047 9496
* 7575 1
* 5 6924
= 10024 10025
spec 85 247 4043
spec 10026 9496 10027
* 3884 9496
* 4115 9539
* 1 9539
= 10030 10031
spec 6945 1 6946
refl 10029
law 10034
subst 10032 3884 4047 10033 10035
= 1 10030
spec 6974 1 6975
spec 4118 9496 10038
subst 10037 10029 9954 10039 10035
subst 9963 10029 10023 10036 10040
subst 9963 10023 9965 10028 10041
subst 9963 9965 9495 10022 10042
refl 9960
law 10044
subst 9962 9954 9495 10043 10045
+ 1 9957
= 9958 10047
= 9956 1
* 247 9487
* 1 10050
* 553 9531
* 5 10052
= 10053 59
= 10052 1
* 5 9984
* 17 9986
= 10057 70
refl 10056
law 10059
subst 10058 9984 9489 9989 10060
* 4035 112
spec 6955 112 6956
* 4069 112
* 6958 127
= 10065 4033
refl 10064
law 10067
subst 10066 4069 4035 6962 10068
= 1 10065
spec 6969 112 6976
subst 10070 10064 10050 10071 10068
subst 10055 10064 10062 10069 10072
subst 10055 10062 10056 10063 10073
subst 10055 10056 9490 10061 10074
refl 10051
law 10076
subst 10054 10050 9490 10075 10077
* 4047 9487
spec 10026 9487 10027
* 3884 9487
* 4115 9531
* 1 9531
= 10082 10083
refl 10081
law 10085
subst 10084 3884 4047 10033 10086
= 1 10082
spec 4118 9487 10038
subst 10088 10081 9953 10089 10086
subst 10049 10081 10079 10087 10090
subst 10049 10079 10051 10080 10091
subst 10049 10051 9491 10078 10092
refl 9955
law 10094
subst 10048 9953 9491 10093 10095
subst 9959 9960 9888 10046 10096
* 553 9561
+ 9956 6924
= 10098 10099
* 590 8
+ 6970 6923
= 10101 10102
all 10103
spec 74 247 2512
spec 10104 9488 10105
spec 10100 9497 10106
subst 9952 9955 9888 10097 10107
refl 9949
law 10109
subst 9951 9943 9888 10108 10110
+ 1 9946
= 9947 10112
= 9945 1
* 51 9488
* 51 9497
+ 10115 10116
* 51 9532
* 51 9540
+ 10118 10119
= 10120 1
+ 9488 10116
+ 9532 10119
= 10123 9561
spec 56 9497 2512
refl 10122
law 10126
subst 10124 10116 9497 10125 10127
+ 1 10119
= 10120 10129
spec 56 9488 2512
refl 10117
law 10132
subst 10130 10115 9488 10131 10133
subst 10121 10122 9883 10128 10134
* 51 9561
+ 10118 55
= 10136 10137
* 51 8
+ 456 55
= 10139 10140
all 10141
spec 74 51 2512
spec 10142 9488 10143
spec 10138 9497 10144
subst 10114 10117 9883 10135 10145
refl 9944
law 10147
subst 10113 9942 9883 10146 10148
subst 9948 9949 9889 10111 10149
spec 9096 9883 9097
subst 9887 9944 9889 10150 10151
subst 9887 9889 9517 9941 10152
* 8727 8893
* 8610 8900
= 10155 9094
= 8900 1
* 1 7575
+ 64 10158
* 10159 112
* 5 7577
+ 4039 10161
* 10162 127
= 10163 1
* 64 112
* 10158 112
+ 10165 10166
* 4039 127
* 10161 127
+ 10168 10169
= 10170 1
+ 9488 10166
+ 9532 10169
= 10173 9561
= 10169 1
* 7575 112
* 1 10176
* 7577 127
* 5 10178
= 10179 59
= 10178 1
* 5 6941
* 590 127
* 17 10183
= 10184 70
spec 7569 112 7570
refl 10182
law 10187
subst 10185 6941 2432 10186 10188
spec 7580 112 7581
subst 10181 10182 9496 10189 10190
refl 10177
law 10192
subst 10180 10176 9496 10191 10193
* 10161 1
* 5 7578
= 10195 10196
spec 85 7575 4043
spec 10197 112 10198
subst 10175 10177 9497 10194 10199
refl 10172
law 10201
subst 10174 10166 9497 10200 10202
+ 1 10169
= 10170 10204
spec 4042 112 4044
refl 10167
law 10207
subst 10205 10165 9488 10206 10208
subst 10171 10172 9883 10203 10209
* 10162 1
+ 4040 10195
= 10211 10212
+ 6938 5
* 10214 1
+ 6992 59
= 10215 10216
all 10217
spec 80 64 2512
spec 10218 10158 10219
spec 10213 112 10220
subst 10164 10167 9883 10210 10221
= 8900 4033
= 8899 1
+ 5 7575
* 10225 1
+ 17 7577
* 10227 5
= 10228 1
+ 59 10024
* 7577 5
+ 69 10231
= 10232 1
+ 64 10024
+ 4039 10231
+ 4039 1
= 10235 10236
= 10231 1
* 5 6944
* 5 590
* 17 10240
= 10241 1
* 64 553
spec 4042 553 4044
* 69 590
= 10245 7555
refl 3650
law 10247
subst 10246 59 64 4052 10248
= 1 10245
spec 84 553 4062
subst 10250 3650 10239 10251 10248
subst 10242 3650 10243 10249 10252
subst 10242 10243 10158 10244 10253
* 17 6970
= 10255 70
spec 7569 1 7570
refl 10025
law 10258
subst 10256 6924 6944 10257 10259
spec 7580 1 7581
subst 10238 10025 10239 10260 10261
subst 10238 10239 10158 10254 10262
refl 10234
law 10264
subst 10237 10024 10158 10263 10265
+ 1 10231
= 10232 10267
refl 10230
law 10269
subst 10268 59 64 4052 10270
subst 10233 10234 10159 10266 10271
* 10227 1
+ 70 7578
= 10273 10274
* 135 1
+ 696 59
= 10276 10277
all 10278
spec 80 5 2512
spec 10279 7575 10280
spec 10275 1 10281
subst 10229 10230 10159 10272 10282
= 8899 64
= 7773 1
* 8610 5
* 8681 17
= 10287 1
+ 456 4115
+ 8930 7584
= 10290 1
+ 5 4115
+ 17 7584
= 10293 25
refl 10292
law 10295
subst 10294 4115 7575 7587 10296
+ 1 7584
= 10290 10298
spec 56 5 2512
refl 10289
law 10301
subst 10299 456 5 10300 10302
subst 10291 10292 10225 10297 10303
spec 9130 5 9131
subst 10288 10289 10225 10304 10305
= 7773 4049
refl 1153
law 10308
subst 10307 554 8610 8718 10309
subst 10285 10286 10225 10306 10310
refl 8892
law 10312
subst 10284 1153 10225 10311 10313
subst 10224 10226 10159 10283 10314
subst 10223 8892 10159 10315 9482
subst 10157 10160 9883 10222 10316
refl 10154
law 10318
subst 10156 8893 9883 10317 10319
* 1 8900
= 8901 10321
refl 8894
law 10323
subst 10322 248 8727 8776 10324
subst 9882 10154 9884 10320 10325
subst 9882 9884 9517 10153 10326
refl 9879
law 10328
subst 9881 8894 9517 10327 10329
+ 1 8901
= 8902 10331
= 8898 1
+ 4030 9500
* 8610 10334
+ 6934 9520
* 8681 10336
= 10337 1
+ 10334 9507
+ 10336 1
+ 6934 9653
= 10340 10341
spec 9873 9500 9874
spec 10342 9507 10343
* 51 10334
* 553 10334
+ 10345 10346
* 51 10336
* 590 10336
+ 10348 10349
= 10350 1
+ 10334 10346
+ 10336 10349
= 10353 10340
= 10349 1
+ 9506 9503
spec 9795 9503 9796
* 553 4030
* 553 9500
+ 10358 10359
* 590 6934
* 590 9520
+ 10361 10362
= 10363 1
+ 9506 10359
+ 9527 10362
= 10366 9793
= 10362 1
* 553 9499
* 1 10369
* 590 9519
* 5 10371
= 10372 59
= 10371 1
* 553 9498
* 5 10375
* 590 9492
* 17 10377
= 10378 70
= 10377 1
* 553 247
* 127 10381
* 590 553
* 247 10383
= 10384 3884
spec 7569 247 7570
refl 10382
law 10387
subst 10385 10381 9492 10386 10388
* 9504 247
* 9525 1
* 247 6923
= 10391 10392
spec 4119 553 4120
spec 10393 247 10394
* 9986 247
* 590 247
* 10397 553
= 10398 6944
spec 7569 127 7570
refl 10396
law 10401
subst 10399 9986 9504 10400 10402
= 1 10398
* 10397 1
* 590 3884
= 10405 10406
spec 7599 127 7600
spec 10407 247 10408
subst 10404 10396 10375 10409 10402
subst 10380 10396 10390 10403 10410
subst 10380 10390 10382 10395 10411
subst 10380 10382 9501 10389 10412
refl 10376
law 10414
subst 10379 10375 9501 10413 10415
* 7575 9498
spec 7580 9498 7581
* 4115 9498
* 7584 9492
* 1 9492
= 10420 10421
refl 10419
law 10423
subst 10422 4115 7575 7587 10424
= 1 10420
spec 7594 9498 7601
subst 10426 10419 10369 10427 10424
subst 10374 10419 10417 10425 10428
subst 10374 10417 10376 10418 10429
subst 10374 10376 9502 10416 10430
refl 10370
law 10432
subst 10373 10369 9502 10431 10433
* 6944 9499
* 10240 1
* 5 6923
= 10436 10437
spec 85 553 4043
spec 10438 9499 10439
* 6924 9499
* 6970 9519
* 1 9519
= 10442 10443
refl 10441
law 10445
subst 10444 6924 6944 10257 10446
= 1 10442
spec 7599 1 7600
spec 6973 9499 10449
subst 10448 10441 10359 10450 10446
subst 10368 10441 10435 10447 10451
subst 10368 10435 10370 10440 10452
subst 10368 10370 9503 10434 10453
refl 10365
law 10455
subst 10367 10359 9503 10454 10456
+ 1 10362
= 10363 10458
= 10361 1
* 553 2517
* 1 10461
* 590 2417
* 5 10463
= 10464 59
= 10463 1
* 5 9986
* 17 10397
= 10468 70
refl 10467
law 10470
subst 10469 9986 9504 10400 10471
* 7575 127
spec 7580 127 7581
* 4115 127
* 7584 247
= 10476 4047
refl 10475
law 10478
subst 10477 4115 7575 7587 10479
= 1 10476
spec 7594 127 7601
subst 10481 10475 10461 10482 10479
subst 10466 10475 10473 10480 10483
subst 10466 10473 10467 10474 10484
subst 10466 10467 9505 10472 10485
refl 10462
law 10487
subst 10465 10461 9505 10486 10488
* 6944 2517
spec 10438 2517 10439
* 6924 2517
* 6970 2417
* 1 2417
= 10493 10494
refl 10492
law 10496
subst 10495 6924 6944 10257 10497
= 1 10493
spec 6973 2517 10449
subst 10499 10492 10358 10500 10497
subst 10460 10492 10490 10498 10501
subst 10460 10490 10462 10491 10502
subst 10460 10462 9506 10489 10503
refl 10360
law 10505
subst 10459 10358 9506 10504 10506
subst 10364 10365 10356 10457 10507
* 590 9579
+ 10361 6923
= 10509 10510
* 968 8
* 968 1
+ 7595 10513
= 10512 10514
all 10515
spec 74 553 2512
spec 10516 4030 10517
spec 10511 9500 10518
subst 10355 10360 10356 10508 10519
subst 10355 10356 9507 10357 10520
refl 10352
law 10522
subst 10354 10346 9507 10521 10523
+ 1 10349
= 10350 10525
= 10348 1
* 51 4030
* 51 9500
+ 10528 10529
* 51 6934
* 51 9520
+ 10531 10532
= 10533 1
+ 4030 10529
+ 6934 10532
= 10536 9579
spec 56 9500 2512
refl 10535
law 10539
subst 10537 10529 9500 10538 10540
+ 1 10532
= 10533 10542
spec 56 4030 2512
refl 10530
law 10545
subst 10543 10528 4030 10544 10546
subst 10534 10535 10334 10541 10547
* 51 9579
+ 10531 55
= 10549 10550
spec 10142 4030 10143
spec 10551 9500 10552
subst 10527 10530 10334 10548 10553
refl 10347
law 10555
subst 10526 10345 10334 10554 10556
subst 10351 10352 10339 10524 10557
spec 9130 10334 9131
subst 10338 10347 10339 10558 10559
subst 10338 10339 9509 10344 10560
* 8610 8890
* 8681 8897
= 10563 9128
= 8897 1
* 1 4035
+ 64 10566
* 10567 127
+ 4039 7551
* 10569 247
= 10570 1
* 10566 127
+ 4038 10572
* 7551 247
+ 6991 10574
= 10575 1
+ 4030 10572
+ 6934 10574
= 10578 9579
= 10574 1
* 4035 127
* 1 10581
* 6952 247
* 5 10583
= 10584 59
= 10583 1
* 5 3538
* 17 10381
= 10588 70
spec 6945 127 6946
refl 10587
law 10591
subst 10589 3538 9498 10590 10592
spec 6955 127 6956
subst 10586 10587 9499 10593 10594
refl 10582
law 10596
subst 10585 10581 9499 10595 10597
* 7551 1
* 5 6953
= 10599 10600
spec 85 4035 4043
spec 10601 127 10602
subst 10580 10582 9500 10598 10603
refl 10577
law 10605
subst 10579 10572 9500 10604 10606
+ 1 10574
= 10575 10608
refl 10573
law 10610
subst 10609 4038 4030 4045 10611
subst 10576 10577 10334 10607 10612
* 10569 1
+ 4040 10599
= 10614 10615
spec 10218 10566 10219
spec 10616 127 10617
subst 10571 10573 10334 10613 10618
= 8897 4047
= 8896 1
+ 1 4047
* 5 10622
* 17 10225
= 10624 1
* 5 4047
+ 59 10626
* 17 7575
+ 69 10628
= 10629 1
+ 64 10626
+ 4039 10628
= 10632 10236
= 10628 1
* 64 247
spec 4042 247 4044
= 6928 6944
refl 1622
law 10638
subst 10637 59 64 4052 10639
= 1 6928
spec 84 247 4062
subst 10641 1622 10626 10642 10639
subst 10634 1622 10635 10640 10643
subst 10634 10635 10566 10636 10644
refl 10631
law 10646
subst 10633 10626 10566 10645 10647
+ 1 10628
= 10629 10649
refl 10627
law 10651
subst 10650 59 64 4052 10652
subst 10630 10631 10567 10648 10653
* 112 8
+ 148 696
= 10655 10656
all 10657
spec 74 5 2512
spec 10658 1 10659
spec 72 4047 10660
subst 10625 10627 10567 10654 10661
= 8896 70
= 1153 1
* 8727 1
= 10286 1
+ 55 3884
= 10289 1
+ 1 3884
= 10292 8
refl 10669
law 10671
subst 10670 3884 4047 10033 10672
+ 1 4115
= 10289 10674
spec 56 1 2512
refl 10667
law 10677
subst 10675 55 1 10676 10678
subst 10668 10669 10622 10673 10679
spec 9096 1 9097
subst 10666 10667 10622 10680 10681
= 1153 64
refl 7770
law 10684
subst 10683 248 8727 8776 10685
subst 10664 10665 10622 10682 10686
refl 8889
law 10688
subst 10663 7770 10622 10687 10689
subst 10621 10623 10567 10662 10690
subst 10620 8889 10567 10691 9229
subst 10565 10568 10334 10619 10692
refl 10562
law 10694
subst 10564 8890 10334 10693 10695
* 1 8897
= 8898 10697
refl 8891
law 10699
subst 10698 554 8610 8718 10700
subst 10333 10562 10335 10696 10701
subst 10333 10335 9509 10561 10702
refl 8895
law 10704
subst 10332 8891 9509 10703 10705
subst 8903 9879 9518 10330 10706
subst 8903 9518 9513 9878 10707
subst 9514 8895 9513 10708 10705
* 5 9492
* 1 10710
+ 10711 10158
+ 10566 10712
+ 64 10713
+ 112 127
* 10714 10715
* 17 9521
* 5 10717
+ 10718 10161
+ 7551 10719
+ 4039 10720
+ 127 247
* 10721 10722
= 10723 1
+ 9488 4030
+ 10725 9548
+ 9532 6934
+ 10727 9553
= 10728 1
+ 10727 1
= 10730 9613
spec 9937 4030 9938
spec 10731 9548 10732
subst 10729 9558 9513 9611 10733
* 64 10715
* 10713 10715
+ 10735 10736
* 4039 10722
* 10720 10722
+ 10738 10739
= 10740 1
+ 10725 10736
+ 10727 10739
= 10743 10730
= 10739 1
+ 9491 9500
+ 10746 9625
+ 9534 9520
+ 10748 9630
= 10749 1
+ 10748 1
= 10751 9679
* 112 9525
* 17 10753
+ 10754 5
+ 10755 1
+ 10754 8
= 10756 10757
all 10758
spec 23 9491 2512
spec 10759 9500 10760
spec 10752 9625 10761
subst 10750 9642 9548 9677 10762
* 10566 10715
* 10712 10715
+ 10764 10765
* 7551 10722
* 10719 10722
+ 10767 10768
= 10769 1
+ 10746 10765
+ 10748 10768
= 10772 10751
= 10768 1
+ 9495 9503
+ 10775 9699
+ 9537 9524
+ 10777 9704
= 10778 1
+ 10777 1
= 10780 9747
* 247 9731
* 112 10782
* 17 10783
+ 10784 5
+ 10785 1
+ 10784 8
= 10786 10787
all 10788
spec 23 9495 2512
spec 10789 9503 10790
spec 10781 9699 10791
subst 10779 9723 9625 9745 10792
* 10711 10715
* 10158 10715
+ 10794 10795
* 10718 10722
* 10161 10722
+ 10797 10798
= 10799 1
+ 10775 10795
+ 10777 10798
= 10802 10780
= 10798 1
* 10158 127
+ 10166 10805
* 10161 247
+ 10169 10807
= 10808 1
+ 9497 10805
+ 9540 10807
= 10811 9577
= 10807 1
* 1 10473
* 7577 247
* 5 10815
= 10816 59
= 10815 1
subst 10818 10467 9505 10472 10474
refl 10814
law 10820
subst 10817 10473 9505 10819 10821
spec 10197 127 10198
subst 10813 10814 9506 10822 10823
refl 10810
law 10825
subst 10812 10805 9506 10824 10826
+ 1 10807
= 10808 10828
refl 10806
law 10830
subst 10829 10166 9497 10200 10831
subst 10809 10810 9699 10827 10832
* 10161 128
+ 10169 10195
= 10834 10835
* 112 968
* 17 10837
* 10838 8
* 10838 5
* 10838 1
+ 10840 10841
= 10839 10842
all 10843
spec 74 10158 2512
spec 10844 112 10845
spec 10836 127 10846
subst 10804 10806 9699 10833 10847
refl 10801
law 10849
subst 10803 10795 9699 10848 10850
+ 1 10798
= 10799 10852
= 10797 1
* 10711 112
* 10711 127
+ 10855 10856
* 10718 127
* 10718 247
+ 10858 10859
= 10860 1
+ 9495 10856
+ 9537 10859
= 10863 9575
= 10859 1
* 10710 127
* 1 10866
* 10717 247
* 5 10868
= 10869 59
= 10868 1
* 9492 127
* 5 10872
* 9521 247
* 17 10874
= 10875 70
= 10874 1
* 247 9504
* 553 9525
= 10879 1
* 9498 553
* 9492 1
* 247 6924
= 10882 10883
spec 4119 247 4120
spec 10884 553 10885
* 3538 553
* 10381 590
= 10888 7555
refl 10887
law 10890
subst 10889 3538 9498 10590 10891
= 1 10888
* 10381 1
* 553 3884
= 10894 10895
spec 6974 127 6975
spec 10896 553 10897
subst 10893 10887 10878 10898 10891
subst 10880 10887 10881 10892 10899
subst 10880 10881 9501 10886 10900
* 247 9986
* 553 10397
= 10903 6924
refl 10902
law 10905
subst 10904 9986 9504 10400 10906
* 9521 1
* 553 6923
= 10908 10909
spec 6974 553 6975
spec 10910 127 10911
subst 10877 10902 10878 10907 10912
subst 10877 10878 9501 10901 10913
refl 10873
law 10915
subst 10876 10872 9501 10914 10916
* 10717 1
* 17 10908
= 10918 10919
spec 4060 9492 4061
spec 10920 127 10921
subst 10871 10873 9502 10917 10922
refl 10867
law 10924
subst 10870 10866 9502 10923 10925
* 10718 1
* 5 10918
= 10927 10928
spec 85 10710 4043
spec 10929 127 10930
subst 10865 10867 9503 10926 10931
refl 10862
law 10933
subst 10864 10856 9503 10932 10934
+ 1 10859
= 10860 10936
= 10858 1
* 10710 112
* 1 10939
* 10717 127
* 5 10941
= 10942 59
= 10941 1
* 9492 112
* 5 10945
* 9521 127
* 17 10947
= 10948 70
= 10947 1
* 247 6941
* 553 10183
= 10952 6924
refl 10951
law 10954
subst 10953 6941 2432 10186 10955
spec 10910 112 10911
subst 10950 10951 9970 10956 10957
subst 10950 9970 9493 10001 10958
refl 10946
law 10960
subst 10949 10945 9493 10959 10961
spec 10920 112 10921
subst 10944 10946 9494 10962 10963
refl 10940
law 10965
subst 10943 10939 9494 10964 10966
spec 10929 112 10930
subst 10938 10940 9495 10967 10968
refl 10857
law 10970
subst 10937 10855 9495 10969 10971
subst 10861 10862 10775 10935 10972
* 10718 128
+ 10858 10927
= 10974 10975
* 112 9731
* 17 10977
* 10978 8
* 10978 5
* 10978 1
+ 10980 10981
= 10979 10982
all 10983
spec 74 10711 2512
spec 10984 112 10985
spec 10976 127 10986
subst 10854 10857 10775 10973 10987
refl 10796
law 10989
subst 10853 10794 10775 10988 10990
subst 10800 10801 10776 10851 10991
* 10719 1
+ 10927 10195
= 10993 10994
+ 10978 5
* 10996 1
+ 10981 59
= 10997 10998
all 10999
spec 80 10711 2512
spec 11000 10158 11001
spec 10995 10715 11002
subst 10774 10796 10776 10992 11003
subst 10774 10776 9625 10793 11004
refl 10771
law 11006
subst 10773 10765 9625 11005 11007
+ 1 10768
= 10769 11009
= 10767 1
* 10566 112
+ 11012 10572
* 7551 127
+ 11014 10574
= 11015 1
+ 9491 10572
+ 9534 10574
= 11018 9568
refl 11017
law 11020
subst 11019 10572 9500 10604 11021
= 11015 10608
= 11014 1
* 1 10062
* 6952 127
* 5 11026
= 11027 59
= 11026 1
subst 11029 10056 9490 10061 10063
refl 11025
law 11031
subst 11028 10062 9490 11030 11032
spec 10601 112 10602
subst 11024 11025 9491 11033 11034
refl 11013
law 11036
subst 11023 11012 9491 11035 11037
subst 11016 11017 10746 11022 11038
* 7551 128
+ 11014 10599
= 11040 11041
* 17 9021
* 11043 8
* 11043 5
* 11043 1
+ 11045 11046
= 11044 11047
all 11048
spec 74 10566 2512
spec 11049 112 11050
spec 11042 127 11051
subst 11011 11013 10746 11039 11052
refl 10766
law 11054
subst 11010 10764 10746 11053 11055
subst 10770 10771 10747 11008 11056
* 10720 1
+ 10599 10993
= 11058 11059
+ 11043 5
* 11061 1
+ 11046 59
= 11062 11063
all 11064
spec 80 10566 2512
spec 11065 10712 11066
spec 11060 10715 11067
subst 10745 10766 10747 11057 11068
subst 10745 10747 9548 10763 11069
refl 10742
law 11071
subst 10744 10736 9548 11070 11072
+ 1 10739
= 10740 11074
= 10738 1
+ 10165 4038
+ 10168 6991
= 11078 1
+ 9488 4038
+ 9532 6991
= 11081 9561
refl 11080
law 11083
subst 11082 4038 4030 4045 11084
+ 1 6991
= 11078 11086
refl 11077
law 11088
subst 11087 10165 9488 10206 11089
subst 11079 11080 10725 11085 11090
* 4039 128
+ 10168 4040
= 11092 11093
* 6938 8
* 6938 5
+ 11096 6992
= 11095 11097
all 11098
spec 74 64 2512
spec 11099 112 11100
spec 11094 127 11101
subst 11076 11077 10725 11091 11102
refl 10737
law 11104
subst 11075 10735 10725 11103 11105
subst 10741 10742 10726 11073 11106
* 10721 1
+ 4040 11058
= 11108 11109
spec 10218 10713 10219
spec 11110 10715 11111
subst 10724 10737 10726 11107 11112
subst 10724 10726 9513 10734 11113
* 10714 1072
* 10721 1769
= 11116 11108
+ 1 247
= 2219 11118
spec 15 127 2512
spec 11119 112 11120
refl 11115
law 11122
subst 11117 1072 10715 11121 11123
* 1 1769
= 8887 11125
= 8886 1
* 10225 10622
* 10227 10225
= 11129 1
+ 10567 10712
+ 10569 1
+ 7551 1
+ 4039 11133
= 11132 11134
+ 10214 1
+ 6938 8
= 11136 11137
all 11138
spec 23 64 2512
spec 11139 10566 11140
spec 11135 10712 11141
* 7575 10622
+ 10623 11143
* 7577 10225
+ 10624 11145
= 11146 1
+ 10567 11143
+ 10569 11145
= 11149 11132
= 11145 1
+ 10158 10711
+ 10161 1
+ 1 10161
= 11153 11154
spec 15 10158 2512
spec 11155 10711 11156
* 7575 4047
+ 10024 11158
* 7577 7575
+ 10231 11160
= 11161 1
+ 10158 11158
+ 10161 11160
= 11164 11153
= 11160 1
* 5 10421
* 5 9521
* 17 11168
= 11169 1
* 64 9492
spec 4042 9492 4044
* 59 9492
* 69 9521
* 1 9521
= 11174 11175
refl 11173
law 11177
subst 11176 59 64 4052 11178
= 1 11174
spec 84 9492 4062
subst 11180 11173 11167 11181 11178
subst 11170 11173 11171 11179 11182
subst 11170 11171 10711 11172 11183
* 553 4047
* 5 11185
* 590 7575
* 17 11187
= 11188 70
= 11187 1
* 1 10381
* 5 10383
= 11192 59
refl 11191
law 11194
subst 11193 10381 9492 10386 11195
* 6944 247
spec 10438 247 10439
* 6924 247
* 6970 553
= 11200 6944
refl 11199
law 11202
subst 11201 6924 6944 10257 11203
= 1 11200
spec 6973 247 10449
subst 11205 11199 11185 11206 11203
subst 11190 11199 11197 11204 11207
subst 11190 11197 11191 11198 11208
subst 11190 11191 10421 11196 11209
refl 11186
law 11211
subst 11189 11185 10421 11210 11212
spec 7580 4047 7581
subst 11166 11186 11167 11213 11214
subst 11166 11167 10711 11184 11215
refl 11163
law 11217
subst 11165 11158 10711 11216 11218
+ 1 11160
= 11161 11220
refl 11159
law 11222
subst 11221 10024 10158 10263 11223
subst 11162 11163 11152 11219 11224
* 7577 8
+ 10231 7578
= 11226 11227
* 10837 8
* 10837 5
* 10837 1
+ 11230 11231
= 11229 11232
all 11233
spec 74 7575 2512
spec 11234 1 11235
spec 11228 4047 11236
subst 11151 11159 11152 11225 11237
subst 11151 11152 10712 11157 11238
refl 11148
law 11240
subst 11150 11143 10712 11239 11241
+ 1 11145
= 11146 11243
refl 11144
law 11245
subst 11244 10623 10567 10662 11246
subst 11147 11148 11131 11242 11247
spec 10275 10622 10281
subst 11130 11144 11131 11248 11249
subst 11130 11131 10714 11142 11250
* 10225 7770
* 10227 1153
= 11253 10273
refl 11252
law 11255
subst 11254 7770 10622 10687 11256
* 1 1153
= 8886 11258
refl 7771
law 11260
subst 11259 1153 10225 10311 11261
subst 11127 11252 11128 11257 11262
subst 11127 11128 10714 11251 11263
refl 7772
law 11265
subst 11126 7771 10714 11264 11266
subst 8888 11115 10716 11124 11267
subst 8888 10716 9513 11114 11268
subst 8888 9513 8895 10709 11269
subst 8888 8895 7773 9486 11270
mp 7774 8885 11271
mp 7769 2512 11272
intro 11273
gen 11274
mp 3496 3497 11275
intro 11276
dne 11277
mp 7738 2512 11278
intro 11279
gen 11280
mp 3496 3497 11281
intro 11282
dne 11283
mp 7705 2512 11284
intro 11285
gen 11286
mp 3496 3497 11287
intro 11288
dne 11289
intro 11290
intro 11291
intro 11292
gen 11293
gen 11294
gen 11295
gen 11296
gen 11297
mp 1807 7680 11298
intro 11299
mp 1391 2512 2512
intro 11301
intro 11302
mp 1393 2512 11303
intro 11304
dne 11305
spec 1286 112 2512
mp 1214 11307 2512
intro 11308
mp 1288 11306 11309
= 4046 112
= 6932 127
* 274 590
= 11313 247
* 3538 968
= 11315 553
* 10381 1001
= 11317 1
= 1 590
= 2569 1302
imp 11320 89
all 11321
imp 11322 89
+ 1307 1001
= 17 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11323 11329
imp 11330 89
imp 11331 89
imp 1298 11332
imp 11333 89
imp 11334 89
imp 470 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
= 2723 2281
imp 11344 89
all 11345
imp 11346 89
+ 2286 1074
= 17 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11347 11353
imp 11354 89
imp 11355 89
imp 2278 11356
imp 11357 89
imp 11358 89
imp 470 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
= 590 1
imp 3452 11368
imp 11367 11369
= 269 2592
imp 11371 89
all 11372
imp 11373 89
+ 2597 112
= 17 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11374 11380
imp 11381 89
imp 11382 89
imp 2589 11383
imp 11384 89
imp 11385 89
imp 470 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
imp 11394 104
imp 2795 11395
all 11396
spec 1525 1074 2512
spec 11397 553 11398
spec 11370 17 11399
mp 11343 11400 2512
mp 1327 11401 2512
refl 553
law 11403
subst 11319 553 17 11402 11404
* 4047 1001
= 11406 112
= 1 553
= 2258 1339
imp 11409 89
all 11410
imp 11411 89
+ 1344 968
= 17 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11412 11418
imp 11419 89
imp 11420 89
imp 1335 11421
imp 11422 89
imp 11423 89
imp 470 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
= 553 1
imp 3327 11433
imp 11343 11434
imp 3452 104
imp 2641 11436
all 11437
spec 1525 1001 2512
spec 11438 247 11439
spec 11435 5 11440
mp 11432 11441 2512
mp 1364 11442 2512
refl 247
law 11444
subst 11408 247 5 11443 11445
* 70 1001
= 11447 112
= 1 247
= 1277 1596
imp 11450 89
all 11451
imp 11452 89
+ 1601 590
= 17 11454
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
imp 11453 11459
imp 11460 89
imp 11461 89
imp 1593 11462
imp 11463 89
imp 11464 89
imp 470 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
= 2258 1561
imp 11474 89
all 11475
imp 11476 89
+ 1566 968
= 17 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 11477 11483
imp 11484 89
imp 11485 89
imp 1558 11486
imp 11487 89
imp 11488 89
imp 470 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 3029 2456
imp 11497 11498
imp 3179 104
imp 1364 11500
all 11501
spec 1525 590 2512
spec 11502 127 11503
spec 11499 1 11504
mp 11473 11505 2512
imp 884 494
all 11507
all 11508
* 268 5
s 11510
= 246 11511
imp 11512 89
all 11513
imp 11514 89
* 1 11511
+ 11516 127
= 17 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11515 11522
imp 11523 89
imp 11524 89
imp 11509 11525
imp 11526 89
imp 11527 89
imp 470 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
+ 1001 590
= 1289 11537
+ 1 127
+ 1 968
= 11539 11540
= 127 968
imp 11541 11542
= 11118 13
= 247 5
imp 11544 11545
all 11546
spec 46 112 2512
spec 11547 590 11548
spec 11543 1001 11549
+ 1074 127
= 11551 1
+ 1074 968
= 1 11553
refl 11537
law 11555
subst 11554 11537 1074 2512 11556
subst 11552 1074 11537 11557 2512
mp 11538 11550 11558
subst 11536 112 590 11559 2512
mp 2856 11506 11560
refl 127
law 11562
subst 11449 127 1 11561 11563
subst 11448 1 127 11564 2512
subst 11407 5 247 11446 11565
subst 11318 17 553 11405 11566
intro 11567
mp 1366 2512 2512
intro 11569
intro 11570
mp 1368 2512 11571
intro 11572
dne 11573
mp 1366 11568 11574
intro 11575
mp 1179 2512 2512
intro 11577
intro 11578
mp 1368 2512 11579
intro 11580
dne 11581
mp 1179 11576 11582
intro 11583
mp 1369 2512 2512
intro 11585
intro 11586
mp 1371 2512 11587
intro 11588
dne 11589
mp 1369 11584 11590
intro 11591
mp 1364 2512 2512
intro 11593
intro 11594
mp 1371 2512 11595
intro 11596
dne 11597
mp 1364 11592 11598
intro 11599
mp 1372 2512 2512
intro 11601
intro 11602
mp 1374 2512 11603
intro 11604
dne 11605
mp 1372 11600 11606
intro 11607
mp 1327 2512 2512
intro 11609
intro 11610
mp 1374 2512 11611
intro 11612
dne 11613
mp 1327 11608 11614
intro 11615
mp 1375 2512 2512
intro 11617
intro 11618
mp 1377 2512 11619
intro 11620
dne 11621
mp 1375 11616 11622
intro 11623
mp 1290 2512 2512
intro 11625
intro 11626
mp 1377 2512 11627
intro 11628
dne 11629
mp 1290 11624 11630
intro 11631
mp 1378 11632 2512
mp 11316 2512 11633
intro 11634
gen 11635
mp 1380 2512 11636
intro 11637
dne 11638
mp 11314 2512 11639
intro 11640
gen 11641
mp 1383 2512 11642
intro 11643
dne 11644
mp 11312 2512 11645
intro 11646
gen 11647
mp 1386 2512 11648
intro 11649
dne 11650
mp 11311 2512 11651
intro 11652
gen 11653
mp 1389 11310 11654
intro 11655
dne 11656
intro 11657
intro 11658
intro 11659
intro 11660
intro 11661
gen 11662
gen 11663
gen 11664
gen 11665
gen 11666
gen 11667
gen 11668
mp 1538 11300 11669
intro 11670
= 169 1118
imp 11672 89
all 11673
imp 11674 89
imp 11675 494
all 11676
all 11677
* 1726 5
s 11679
= 246 11680
imp 11681 89
all 11682
imp 11683 89
* 1 11680
+ 11685 127
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11684 11691
imp 11692 89
imp 11693 89
imp 11678 11694
imp 11695 89
imp 11696 89
imp 470 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
= 269 11680
imp 11706 89
all 11707
imp 11708 89
+ 11685 112
= 17 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11709 11715
imp 11716 89
imp 11717 89
imp 11678 11718
imp 11719 89
imp 11720 89
imp 470 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 104
imp 11705 11730
all 11731
all 11732
imp 1525 11733
all 11734
imp 521 104
imp 1462 11736
all 11737
all 11738
ind 1525
spec 523 1 2512
mp 521 11741 2512
subst 4203 1 51 11742 4323
spec 523 5 2512
mp 1462 11744 2512
subst 291 51 1 11743 11745
intro 11746
intro 11747
gen 11748
gen 11749
mp 11739 11740 11750
= 17 364
imp 11752 89
imp 1179 11753
imp 11754 89
imp 11755 89
all 11756
= 169 1083
imp 11758 89
all 11759
imp 11760 89
imp 11761 494
all 11762
all 11763
* 4815 5
s 11765
= 269 11766
imp 11767 89
all 11768
imp 11769 89
* 1 11766
+ 11771 112
= 17 11772
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
imp 11770 11777
imp 11778 89
imp 11779 89
imp 11764 11780
imp 11781 89
imp 11782 89
imp 470 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
= 5 256
imp 11792 89
imp 6893 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11791 11798
spec 634 17 2512
spec 11799 5 11800
mp 11705 11801 2512
= 17 256
imp 11803 89
imp 6893 11804
imp 11805 89
imp 11806 89
all 11807
= 246 11766
imp 11809 89
all 11810
imp 11811 89
+ 11771 127
= 17 11813
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
imp 11812 11818
imp 11819 89
imp 11820 89
imp 11764 11821
imp 11822 89
imp 11823 89
imp 470 11824
imp 11825 89
imp 11826 89
all 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
= 169 1223
imp 11833 89
all 11834
imp 11835 89
imp 11836 494
all 11837
all 11838
* 5190 5
s 11840
= 269 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 112
= 17 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
imp 11854 89
imp 11839 11855
imp 11856 89
imp 11857 89
imp 470 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
= 5 7770
imp 11867 89
imp 2391 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11866 11873
spec 634 112 2512
spec 11874 5 11875
mp 11832 11876 2512
= 8905 1
mp 11803 2512 2512
intro 11879
intro 11880
mp 11805 2512 11881
intro 11882
dne 11883
subst 5569 17 256 11884 5571
= 8905 7770
imp 2391 291
imp 1110 11887
imp 3641 104
imp 1900 11889
all 11890
spec 11891 5 2512
spec 11888 1 11892
= 112 253
imp 11894 89
imp 1145 11895
mp 1145 2512 2512
intro 11897
intro 11898
mp 11896 2512 11899
intro 11900
dne 11901
mp 1145 11893 11902
mp 6893 2512 2512
intro 11904
intro 11905
mp 11805 2512 11906
intro 11907
dne 11908
mp 6893 11903 11909
refl 253
law 11911
subst 11886 5 1 11910 11912
subst 11878 256 17 11885 11913
mp 11894 2512 2512
intro 11915
intro 11916
mp 11896 2512 11917
intro 11918
dne 11919
subst 6931 253 17 11914 11920
mp 5541 2512 11921
intro 11922
gen 11923
mp 11808 11877 11924
intro 11925
dne 11926
mp 37 2512 11927
intro 11928
gen 11929
mp 11757 11802 11930
intro 11931
dne 11932
intro 11933
intro 11934
gen 11935
gen 11936
intro 11937
gen 11938
mp 11735 11751 11939
mp 1526 11671 11940
intro 11941
imp 204 89
spec 243 1 2512
spec 242 5 11944
mp 11943 11945 2512
mp 186 2512 11946
intro 11947
dne 11948
intro 11949
gen 11950
gen 11951
mp 1497 11942 11952
intro 11953
imp 474 1411
= 2 17
imp 11956 89
all 11957
imp 11958 89
= 1413 247
imp 1110 1471
imp 11961 89
imp 11962 89
imp 11960 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11959 11977
imp 11978 89
imp 11955 11979
imp 11980 89
* 55 51
= 11982 1
+ 0 5
= 11984 5
+ 0 17
= 11986 17
= 11982 5
= 269 0
imp 11989 89
all 11990
imp 11991 89
imp 11992 1411
= 2 112
imp 11994 89
all 11995
imp 11996 89
= 1413 553
imp 1250 1471
imp 11999 89
imp 12000 89
imp 11998 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
all 12013
imp 12014 89
imp 11997 12015
imp 12016 89
imp 11993 12017
imp 12018 89
imp 11988 12019
imp 624 12020
imp 695 12021
imp 1521 12022
imp 11987 12023
= 1413 112
= 246 0
imp 12026 89
all 12027
imp 12028 89
imp 12029 1411
= 2 127
imp 12031 89
all 12032
imp 12033 89
= 1413 590
imp 1876 1471
imp 12036 89
imp 12037 89
imp 12035 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
imp 12034 12052
imp 12053 89
imp 12030 12054
imp 12055 89
imp 1464 12056
imp 1179 12057
imp 1462 12058
imp 2257 12059
imp 12025 12060
all 12061
+ 0 127
= 12063 127
= 1082 0
imp 12065 89
all 12066
imp 12067 89
imp 12068 1411
= 2 247
imp 12070 89
all 12071
imp 12072 89
= 1413 968
imp 1586 1471
imp 12075 89
imp 12076 89
imp 12074 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12073 12091
imp 12092 89
imp 12069 12093
imp 12094 89
imp 1464 12095
imp 6893 12096
imp 1462 12097
imp 1438 12098
imp 12064 12099
all 12100
all 12101
= 2544 0
imp 12103 89
all 12104
imp 12105 89
imp 12106 1411
= 2 553
imp 12108 89
all 12109
imp 12110 89
= 1413 1001
imp 4789 1471
imp 12113 89
imp 12114 89
imp 12112 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 12111 12129
imp 12130 89
imp 12107 12131
imp 12132 89
imp 1464 12133
imp 1179 12134
imp 1462 12135
imp 1110 12136
imp 11960 12137
all 12138
all 12139
all 12140
= 1277 0
imp 12142 89
all 12143
imp 12144 89
imp 12145 1282
= 2 590
imp 12147 89
all 12148
imp 12149 89
= 1413 1074
imp 1462 1370
imp 12152 89
imp 12153 89
imp 1327 12154
imp 12155 89
imp 12156 89
imp 12151 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
imp 12150 12171
imp 12172 89
imp 12146 12173
imp 12174 89
imp 1276 12175
imp 1179 12176
imp 1462 12177
imp 1250 12178
imp 11998 12179
all 12180
all 12181
all 12182
all 12183
spec 6809 0 6810
spec 12184 51 12185
spec 12141 5 12186
spec 12102 1 12187
spec 12062 51 12188
spec 12024 1 12189
spec 3 5 2512
mp 11985 12190 12191
mp 680 12192 2512
mp 695 12193 2512
mp 680 12194 2512
* 456 51
= 12196 1
= 12196 52
refl 11982
law 12199
subst 12198 55 1 10676 12200
subst 12197 52 1 6826 12201
mp 11983 12195 12202
mp 11981 2512 12203
intro 12204
gen 12205
mp 1067 6570 12206
intro 12207
dne 12208
gen 12209
mp 1493 11954 12210
intro 12211
spec 181 553 2512
= 2264 5
imp 12214 89
all 12215
imp 12216 89
= 2258 5
imp 12218 89
all 12219
imp 12220 89
imp 12217 12221
imp 2262 12222
= 2569 5
imp 12224 89
all 12225
imp 12226 89
imp 108 12227
imp 3504 12228
all 12229
spec 125 554 2512
spec 12230 247 12231
spec 12223 553 12232
mp 1281 12233 2512
mp 1288 12234 11309
mp 6729 12213 12235
intro 12236
dne 12237
intro 12238
mp 1283 2512 12239
+ 968 553
= 12241 1001
imp 3641 3717
imp 12243 89
imp 12244 89
imp 2722 12245
imp 12246 89
imp 12247 89
imp 4789 12248
imp 12249 89
imp 12250 89
imp 12242 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
imp 12259 89
all 12260
imp 12261 89
spec 1388 112 2512
+ 590 247
= 12264 968
= 1277 1561
imp 12266 89
all 12267
imp 12268 89
+ 1566 590
= 17 12270
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 12269 12275
imp 12276 89
imp 12277 89
imp 1558 12278
imp 12279 89
imp 12280 89
imp 470 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 9185 89
imp 2391 12290
imp 12291 89
imp 12292 89
imp 1621 12293
imp 12294 89
imp 12295 89
imp 12289 12296
imp 12297 89
imp 12298 89
imp 12265 12299
imp 12300 89
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
spec 12260 17 2512
= 5064 590
= 2544 1596
imp 12310 89
all 12311
imp 12312 89
+ 1601 553
= 17 12314
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 12313 12319
imp 12320 89
imp 12321 89
imp 1593 12322
imp 12323 89
imp 12324 89
imp 470 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 9177 89
imp 6893 12334
imp 12335 89
imp 12336 89
imp 1250 12337
imp 12338 89
imp 12339 89
imp 12333 12340
imp 12341 89
imp 12342 89
imp 12309 12343
imp 12344 89
imp 12345 89
all 12346
imp 12347 89
spec 12305 5 2512
spec 12346 1 2512
mp 1214 2512 2512
mp 1250 2512 2512
mp 1276 11577 2512
intro 12353
mp 1700 4355 12354
intro 12355
mp 1814 12352 12356
intro 12357
mp 1817 12351 12358
intro 12359
mp 1820 12350 12360
intro 12361
mp 12348 12349 12362
intro 12363
mp 12307 12308 12364
intro 12365
mp 12262 12263 12366
intro 12367
intro 12368
mp 1391 12240 12369
intro 12370
intro 12371
intro 12372
intro 12373
intro 12374
intro 12375
gen 12376
gen 12377
gen 12378
gen 12379
gen 12380
gen 12381
gen 12382
mp 1406 12212 12383
intro 12384
intro 4544
mp 1071 2512 12386
spec 181 5 2512
= 269 5
imp 12389 89
all 12390
imp 12391 89
imp 108 12392
imp 1811 12393
imp 108 5550
imp 4628 12395
all 12396
spec 125 6 2512
spec 12397 1 12398
spec 12394 5 12399
mp 186 12400 2512
mp 204 12401 2512
mp 6574 12388 12402
intro 12403
dne 12404
intro 12405
mp 1206 12387 12406
intro 12407
intro 12408
gen 12409
gen 12410
mp 1212 12385 12411
intro 12412
imp 589 89
all 12414
imp 12415 89
imp 1068 12416
all 12417
imp 521 89
all 12419
imp 12420 89
ind 1068
spec 12419 51 2512
mp 695 12423 2512
intro 12424
mp 12421 12422 12425
imp 11729 89
all 12427
imp 12428 89
spec 12427 58 2512
* 248 112
s 12431
+ 12432 1
= 12433 11680
imp 12434 89
all 12435
imp 12436 89
+ 11685 12431
= 17 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12437 12443
imp 12444 89
imp 12445 89
imp 11678 12446
imp 12447 89
imp 12448 89
imp 470 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
imp 624 12457
spec 1064 5 2512
spec 12458 1 12459
mp 680 12460 2512
mp 1062 12430 12461
intro 12462
mp 12429 2512 12463
intro 12464
gen 12465
mp 1067 2512 12466
intro 12467
dne 12468
intro 12469
gen 12470
mp 12418 12426 12471
mp 1069 12413 12472
intro 12473
* 248 127
s 12475
+ 12476 1
= 12477 11680
imp 12478 89
all 12479
imp 12480 89
+ 11685 12475
= 17 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12481 12487
imp 12488 89
imp 12489 89
imp 11678 12490
imp 12491 89
imp 12492 89
imp 470 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
all 12499
imp 12500 89
* 554 247
s 12502
+ 12503 1
= 12504 11766
imp 12505 89
all 12506
imp 12507 89
+ 11771 12502
= 17 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12508 12514
imp 12515 89
imp 12516 89
imp 11764 12517
imp 12518 89
imp 12519 89
imp 470 12520
imp 12521 89
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
= 7 777
imp 12529 89
all 12530
imp 12531 89
* 1 777
+ 12533 5
= 553 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
imp 12541 405
imp 11761 12542
all 12543
all 12544
imp 12545 89
imp 12516 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 899 405
imp 11836 12554
all 12555
all 12556
imp 12557 89
imp 11854 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
* 268 17
= 1001 970
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 967 12572
imp 12573 89
imp 12574 405
imp 651 12575
all 12576
all 12577
imp 12578 89
imp 668 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
all 12587
all 12588
spec 993 5 2512
spec 12589 1 12590
spec 991 268 12591
spec 12566 12567 12592
* 1118 553
s 12594
+ 12595 1
= 12596 11841
imp 12597 89
all 12598
imp 12599 89
+ 11846 12594
= 17 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12600 12606
imp 12607 89
imp 12608 89
imp 11839 12609
imp 12610 89
imp 12611 89
imp 470 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
* 1083 590
s 12621
+ 12622 1
= 12623 5446
imp 12624 89
all 12625
imp 12626 89
+ 5451 12621
= 17 12628
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
imp 12627 12633
imp 12634 89
imp 12635 89
imp 5444 12636
imp 12637 89
imp 12638 89
imp 470 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
= 112 463
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 461 12652
imp 12653 89
= 247 398
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 396 12659
imp 12660 89
= 247 486
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 484 12666
imp 12667 89
imp 12661 12668
imp 11836 12669
all 12670
all 12671
= 112 12601
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12600 12677
imp 12678 89
imp 12679 89
imp 12672 12680
imp 12681 89
imp 12682 89
imp 12654 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
spec 12645 5 2512
spec 12686 1 2512
s 8933
= 455 12691
imp 12692 89
all 12693
imp 12694 89
* 1 12691
+ 12696 51
= 127 12697
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 12695 12702
imp 12703 89
= 231 554
imp 12705 89
all 12706
imp 12707 89
= 231 1118
imp 12709 89
all 12710
imp 12711 89
* 51 127
s 12713
= 7 12714
imp 12715 89
all 12716
imp 12717 89
* 1 12714
+ 12719 5
= 247 12720
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 12718 12725
imp 12726 89
s 8930
= 7 12728
imp 12729 89
all 12730
imp 12731 89
* 1 12728
+ 12733 5
= 112 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12732 12739
imp 12740 89
imp 12727 12741
imp 12712 12742
spec 12544 0 2512
spec 12743 51 12744
spec 528 247 2512
mp 12708 12745 12746
mp 12704 12747 2512
mp 470 2512 12748
= 5 590
imp 12750 89
* 478 247
s 12752
= 477 12753
imp 12754 89
all 12755
imp 12756 89
* 1 12753
+ 12758 475
= 553 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12757 12764
imp 12765 89
= 5427 1083
imp 12767 89
all 12768
imp 12769 89
= 4387 1223
imp 12771 89
all 12772
imp 12773 89
* 4386 553
s 12775
= 7 12776
imp 12777 89
all 12778
imp 12779 89
* 1 12776
+ 12781 5
= 590 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12780 12787
imp 12788 89
* 4386 127
s 12790
= 7 12791
imp 12792 89
all 12793
imp 12794 89
* 1 12791
+ 12796 5
= 247 12797
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
imp 12795 12802
imp 12803 89
imp 12789 12804
imp 12774 12805
imp 977 12541
imp 5441 12807
all 12808
spec 12809 6 2512
spec 12806 58 12810
= 4387 6
imp 12812 89
all 12813
imp 12814 89
imp 12392 12815
spec 175 6 2512
spec 12816 590 12817
mp 1149 12818 2512
mp 12770 12811 12819
= 269 1001
imp 12821 89
all 12822
imp 12823 89
* 268 553
s 12825
= 7 12826
imp 12827 89
all 12828
imp 12829 89
* 1 12826
+ 12831 5
= 590 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
imp 12830 12837
imp 12838 89
+ 11511 1
= 12840 12776
imp 12841 89
all 12842
imp 12843 89
+ 12781 11510
= 590 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 12844 12850
imp 12851 89
imp 12839 12852
imp 12824 12853
* 478 590
s 12855
= 477 12856
imp 12857 89
all 12858
imp 12859 89
* 1 12856
+ 12861 475
= 968 12862
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
imp 12860 12867
imp 12868 89
imp 977 12869
imp 1078 12870
all 12871
spec 12872 5 2512
spec 12854 1 12873
mp 1149 12874 2512
all 12809
imp 1997 1011
all 12877
all 12878
= 269 1223
imp 12880 89
all 12881
imp 12882 89
imp 446 12839
imp 12883 12884
imp 12879 12885
* 168 1001
s 12887
= 7 12888
imp 12889 89
all 12890
imp 12891 89
* 1 12888
+ 12893 5
= 1074 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12892 12899
imp 12900 89
imp 12901 977
imp 1666 12902
all 12903
all 12904
imp 12541 977
imp 5441 12906
imp 12905 12907
all 12908
* 168 1074
s 12910
= 7 12911
imp 12912 89
all 12913
imp 12914 89
* 1 12911
+ 12916 5
= 1215 12917
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 12915 12922
imp 12923 89
imp 12924 1010
imp 884 12925
all 12926
all 12927
imp 899 1010
imp 1018 12929
imp 12928 12930
all 12931
all 12932
* 168 1215
s 12934
= 7 12935
imp 12936 89
all 12937
imp 12938 89
* 1 12935
+ 12940 5
= 1336 12941
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
imp 12939 12946
imp 12947 89
= 1074 892
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 890 12953
imp 12954 89
imp 12948 12955
imp 884 12956
all 12957
all 12958
= 968 940
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 938 12964
imp 12965 89
imp 12966 12901
imp 1018 12967
imp 12959 12968
all 12969
all 12970
all 12971
* 168 1336
s 12973
= 7 12974
imp 12975 89
all 12976
imp 12977 89
* 1 12974
+ 12979 5
= 1299 12980
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
imp 12978 12985
imp 12986 89
imp 12987 899
imp 884 12988
all 12989
all 12990
imp 1025 12924
imp 1018 12992
imp 12991 12993
all 12994
all 12995
all 12996
all 12997
= 1328 1003
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 1000 13003
imp 13004 89
imp 13005 899
imp 884 13006
all 13007
all 13008
= 1336 892
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 890 13014
imp 13015 89
imp 1025 13016
imp 1018 13017
imp 13009 13018
all 13019
all 13020
all 13021
all 13022
all 13023
spec 1034 247 2512
spec 13024 127 13025
spec 12998 112 13026
spec 12972 17 13027
spec 12933 1118 13028
spec 12909 5 13029
spec 12886 1 13030
mp 12876 13031 2512
mp 11761 13032 2512
mp 405 13033 2512
mp 12541 12875 13034
mp 12766 12820 13035
intro 13036
= 25 968
imp 13038 89
all 13039
imp 13040 89
imp 292 12392
imp 121 13042
spec 210 5 2512
spec 13043 590 13044
= 269 6
imp 13046 89
all 13047
imp 13048 89
imp 13049 121
spec 710 5 2512
spec 13050 590 13051
mp 11761 13052 2512
mp 13041 13045 13053
mp 12751 13054 2512
mp 1149 13037 13055
mp 493 2512 13056
intro 13057
* 6 17
s 13059
+ 13060 1
s 6
* 13062 127
s 13063
= 13061 13064
imp 13065 89
all 13066
imp 13067 89
* 1 13064
+ 13069 13059
= 247 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13068 13075
imp 13076 89
subst 4164 5 590 2512 4200
+ 1225 1
* 2001 127
s 13080
= 13079 13081
imp 13082 89
all 13083
imp 13084 89
* 1 13081
+ 13086 1224
= 247 13087
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
imp 13085 13092
imp 13093 89
= 7 7776
imp 13095 89
all 13096
imp 13097 89
* 1 7776
+ 13099 5
= 127 13100
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
imp 13098 13105
imp 13106 89
= 1277 7776
imp 13108 89
all 13109
imp 13110 89
+ 13099 590
= 127 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13111 13117
imp 13118 89
= 2258 7803
imp 13120 89
all 13121
imp 13122 89
* 1 7803
+ 13124 968
= 247 13125
imp 13126 89
all 13127
imp 13128 89
imp 13129 89
imp 13123 13130
imp 13131 89
= 7 7803
imp 13133 89
all 13134
imp 13135 89
+ 13124 5
= 247 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13136 13142
imp 13143 89
imp 13144 11368
imp 13132 13145
= 169 7830
imp 13147 89
all 13148
imp 13149 89
* 1 7830
+ 13151 17
= 553 13152
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 13150 13157
imp 13158 89
= 7 7830
imp 13160 89
all 13161
imp 13162 89
+ 13151 5
= 553 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13163 13169
imp 13170 89
imp 13171 104
imp 13159 13172
all 13173
= 169 12826
imp 13175 89
all 13176
imp 13177 89
+ 12831 17
= 590 13179
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
imp 13178 13184
imp 13185 89
imp 12839 104
imp 13186 13187
all 13188
all 13189
= 968 427
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 425 13195
imp 13196 89
= 968 439
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 438 13202
imp 13203 89
imp 13204 104
imp 13197 13205
all 13206
all 13207
all 13208
spec 452 112 2512
spec 13209 17 13210
spec 13190 590 13211
spec 13174 553 13212
spec 13146 1 13213
* 1083 247
s 13215
= 1277 13216
imp 13217 89
all 13218
imp 13219 89
* 1 13216
+ 13221 590
= 553 13222
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 13220 13227
imp 13228 89
= 2258 1083
imp 13230 89
all 13231
imp 13232 89
= 2569 1223
imp 13234 89
all 13235
imp 13236 89
* 1223 553
s 13238
= 7 13239
imp 13240 89
all 13241
imp 13242 89
* 1 13239
+ 13244 5
= 590 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13243 13250
imp 13251 89
imp 13252 13144
imp 13237 13253
spec 12809 590 2512
spec 13254 553 13255
spec 92 1118 2512
mp 13233 13256 13257
mp 13229 13258 2512
mp 13119 13214 13259
= 169 817
imp 13261 89
all 13262
imp 13263 89
* 1 817
+ 13265 17
= 247 13266
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
imp 13264 13271
imp 13272 89
subst 13273 5 590 2512 2512
mp 13107 13260 13274
subst 13094 553 1 13275 2512
subst 13077 590 5 13078 13276
mp 493 2512 13277
intro 13278
mp 12751 13058 13279
intro 13280
dne 13281
intro 13282
intro 13283
gen 13284
gen 13285
mp 11764 2512 13286
mp 12516 13287 2512
intro 13288
mp 12519 12749 13289
intro 13290
mp 12522 12690 13291
intro 13292
mp 12688 12689 13293
intro 13294
intro 13295
mp 12545 2512 2512
intro 13297
intro 13298
mp 12547 2512 13299
intro 13300
dne 13301
mp 12545 13296 13302
intro 13303
mp 12516 2512 2512
intro 13305
intro 13306
mp 12547 2512 13307
intro 13308
dne 13309
mp 12516 13304 13310
intro 13311
mp 12548 13312 2512
mp 12647 2512 13313
intro 13314
gen 13315
mp 12550 2512 13316
intro 13317
dne 13318
mp 12620 2512 13319
intro 13320
gen 13321
mp 12553 12593 13322
intro 13323
dne 13324
intro 13325
mp 668 2512 2512
intro 13327
intro 13328
mp 670 2512 13329
intro 13330
dne 13331
mp 668 13326 13332
intro 13333
mp 654 2512 2512
intro 13335
intro 13336
mp 670 2512 13337
intro 13338
dne 13339
mp 654 13334 13340
intro 13341
mp 671 2512 2512
intro 13343
intro 13344
mp 673 2512 13345
intro 13346
dne 13347
mp 671 13342 13348
intro 13349
mp 470 2512 2512
intro 13351
intro 13352
mp 673 2512 13353
intro 13354
dne 13355
mp 470 13350 13356
intro 13357
mp 674 13358 2512
mp 12528 2512 13359
intro 13360
gen 13361
mp 676 2512 13362
intro 13363
dne 13364
mp 12501 2512 13365
intro 13366
gen 13367
mp 679 2512 13368
intro 13369
dne 13370
intro 13371
gen 13372
gen 13373
mp 1065 12474 13374
intro 13375
* 268 590
s 13377
= 7 13378
imp 13379 89
all 13380
imp 13381 89
* 1 13378
+ 13383 5
= 968 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13382 13389
imp 13390 89
imp 13391 89
all 13392
imp 1010 89
all 13394
imp 13395 89
= 1074 398
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 396 13401
imp 13402 89
imp 13403 89
all 13404
imp 13405 89
all 13406
spec 551 553 2512
spec 13407 247 13408
spec 13396 5 13409
= 169 13378
imp 13411 89
all 13412
imp 13413 89
+ 13383 17
= 968 13415
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 13414 13420
imp 13421 89
* 245 968
s 13423
= 7 13424
imp 13425 89
all 13426
imp 13427 89
* 1 13424
+ 13429 5
= 1001 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13428 13435
imp 13436 89
= 169 780
imp 13438 89
all 13439
imp 13440 89
* 1 780
+ 13442 17
= 553 13443
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 13441 13448
imp 13449 89
= 7 780
imp 13451 89
all 13452
imp 13453 89
+ 13442 5
= 553 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13454 13460
imp 13461 89
* 245 553
s 13463
= 169 13464
imp 13465 89
all 13466
imp 13467 89
* 1 13464
+ 13469 17
= 590 13470
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 13468 13475
imp 13476 89
= 7 13464
imp 13478 89
all 13479
imp 13480 89
+ 13469 5
= 590 13482
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 13481 13487
imp 13488 89
imp 13489 104
imp 13477 13490
* 248 590
s 13492
= 169 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 17
= 968 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
= 7 13493
imp 13507 89
all 13508
imp 13509 89
+ 13498 5
= 968 13511
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 13510 13516
imp 13517 89
imp 13518 104
imp 13506 13519
all 13520
* 268 968
s 13522
= 169 13523
imp 13524 89
all 13525
imp 13526 89
* 1 13523
+ 13528 17
= 1001 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13527 13534
imp 13535 89
= 7 13523
imp 13537 89
all 13538
imp 13539 89
+ 13528 5
= 1001 13541
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 13540 13546
imp 13547 89
imp 13548 104
imp 13536 13549
all 13550
all 13551
= 1074 427
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 425 13557
imp 13558 89
= 1074 439
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 438 13564
imp 13565 89
imp 13566 104
imp 13559 13567
all 13568
all 13569
all 13570
spec 452 247 2512
spec 13571 127 13572
spec 13552 17 13573
spec 13521 1 13574
spec 13491 5 13575
imp 13437 13489
imp 1660 13577
imp 651 12902
all 13579
spec 13580 17 2512
spec 13578 1 13581
mp 1991 13582 2512
mp 13391 13583 2512
mp 13462 13576 13584
mp 13450 13585 2512
subst 13437 1 5 13586 2512
mp 13422 2512 13587
intro 13588
gen 13589
mp 13393 13410 13590
intro 13591
dne 13592
intro 13593
intro 13594
intro 13595
gen 13596
gen 13597
gen 13598
gen 13599
gen 13600
gen 13601
gen 13602
mp 1035 13376 13603
intro 13604
imp 764 726
imp 235 13606
all 13607
+ 2679 1
= 13609 5
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 13608 13614
imp 13615 89
imp 13616 89
imp 235 13617
imp 13618 89
imp 13619 89
all 13620
+ 1851 1
= 13622 5
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 729 13627
imp 13628 89
imp 13629 89
imp 235 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
spec 739 113 2512
spec 13635 5 13636
imp 1010 405
imp 594 13638
all 13639
all 13640
imp 13641 89
imp 1509 13642
imp 13643 89
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
all 13648
imp 13649 89
imp 977 947
imp 651 13651
all 13652
all 13653
imp 13654 89
all 13655
= 2219 5
imp 13657 89
all 13658
imp 13659 89
imp 5563 726
imp 235 13661
all 13662
= 1284 5
imp 13664 89
all 13665
imp 13666 89
imp 1010 947
imp 594 13668
all 13669
all 13670
imp 13671 89
all 13672
imp 13673 89
imp 13667 13674
imp 13663 13675
imp 235 13676
imp 12901 947
imp 884 13678
all 13679
all 13680
imp 13681 89
all 13682
imp 13683 89
imp 12217 13684
imp 729 13685
imp 235 13686
all 13687
= 2575 5
imp 13689 89
all 13690
imp 13691 89
= 1215 892
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 890 13697
imp 13698 89
imp 13699 947
imp 884 13700
all 13701
all 13702
imp 13703 89
all 13704
imp 13705 89
imp 13692 13706
imp 729 13707
imp 235 13708
all 13709
all 13710
spec 960 127 2512
spec 13711 112 13712
spec 13688 17 13713
spec 13677 1 13714
mp 235 13715 2512
mp 13608 13716 2512
= 2219 2679
imp 13718 89
all 13719
imp 13720 89
= 1284 1851
imp 13722 89
all 13723
imp 13724 89
imp 13626 13667
imp 13725 13726
= 2264 17
imp 13728 89
all 13729
imp 13730 89
imp 108 12217
imp 13731 13732
all 13733
spec 125 127 2512
spec 13734 9063 13735
spec 13727 1 13736
= 9063 9063
spec 13719 5 2512
refl 9063
law 13740
mp 13738 13739 13741
intro 13742
mp 13721 13737 13743
mp 13613 13744 2512
mp 13660 13717 13745
imp 12901 405
imp 1149 13747
all 13748
all 13749
imp 13750 89
imp 2245 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
= 246 12432
imp 13760 89
all 13761
imp 13762 89
* 1 12432
+ 13764 127
= 5 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13763 13770
imp 13771 89
= 127 12534
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 12532 13777
imp 13778 89
= 112 12534
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 12532 13784
imp 13785 89
imp 13779 13786
imp 594 13787
all 13788
all 13789
imp 13790 89
imp 13772 13791
imp 13792 89
imp 13793 89
all 13794
imp 5563 812
imp 235 13796
all 13797
= 8 553
imp 13799 89
all 13800
imp 13801 89
imp 13802 870
imp 235 13803
all 13804
* 554 127
s 13806
= 169 13807
imp 13808 89
all 13809
imp 13810 89
* 1 13807
+ 13812 17
= 5 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
= 247 892
imp 13821 89
all 13822
imp 13823 89
imp 13824 89
imp 890 13825
imp 13826 89
imp 13827 906
imp 1149 13828
all 13829
all 13830
imp 13831 89
imp 13820 13832
imp 13833 89
imp 13834 89
all 13835
imp 13836 89
imp 722 13837
imp 13805 13838
imp 309 13839
imp 722 768
imp 235 13841
all 13842
= 5 13443
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 13441 13848
imp 13849 89
= 553 970
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 967 13855
imp 13856 89
= 112 970
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 967 13862
imp 13863 89
imp 13857 13864
imp 884 13865
all 13866
all 13867
imp 13868 89
imp 13850 13869
imp 13870 89
imp 13871 89
all 13872
imp 13873 89
imp 764 13874
imp 13843 13875
imp 760 13876
all 13877
spec 922 1 2512
spec 921 5 13879
spec 13878 112 13880
spec 13840 17 13881
mp 639 13882 2512
mp 13798 13883 2512
= 13622 17
imp 13885 89
all 13886
imp 13887 89
= 113 1851
imp 13889 89
all 13890
imp 13891 89
= 128 2863
imp 13893 89
all 13894
imp 13895 89
+ 2863 1
= 13897 5
imp 13898 89
all 13899
imp 13900 89
imp 13901 932
imp 13896 13902
= 2219 17
imp 13904 89
all 13905
imp 13906 89
imp 108 13660
imp 13907 13908
all 13909
spec 125 17 2512
spec 13910 2679 13911
spec 13903 5 13912
+ 17 247
= 13914 2679
spec 13890 247 2512
+ 1 112
= 113 13917
spec 15 17 2512
spec 13918 247 13919
mp 13915 13916 13920
intro 13921
mp 13892 13913 13922
mp 13888 13923 2512
mp 117 13884 13924
imp 12924 405
imp 1114 13926
all 13927
all 13928
imp 13929 89
imp 2885 13930
imp 13931 89
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
spec 13936 1 2512
imp 1010 13786
imp 594 13940
all 13941
all 13942
imp 13943 89
imp 13772 13944
imp 13945 89
spec 13754 17 2512
mp 13772 2512 2512
= 247 12832
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 12830 13953
imp 13954 89
= 127 12832
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 12830 13960
imp 13961 89
imp 13955 13962
imp 5303 13963
= 247 970
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 967 13969
imp 13970 89
imp 13857 13971
imp 1114 13972
all 13973
spec 13974 5 2512
spec 13964 1 13975
mp 594 13976 2512
* 268 1001
s 13978
= 7 13979
imp 13980 89
all 13981
imp 13982 89
* 1 13979
+ 13984 5
= 1074 13985
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 13983 13990
imp 13991 89
imp 13992 13955
imp 5303 13993
imp 12924 13857
imp 1114 13995
all 13996
spec 13997 5 2512
spec 13994 1 13998
mp 594 13999 2512
mp 1010 14000 2512
mp 13779 13977 14001
intro 14002
intro 14003
gen 14004
gen 14005
mp 13943 13948 14006
intro 14007
mp 13946 13947 14008
intro 14009
mp 13756 13939 14010
intro 14011
intro 14012
mp 13790 2512 2512
intro 14014
intro 14015
mp 13792 2512 14016
intro 14017
dne 14018
mp 13790 14013 14019
intro 14020
intro 13948
intro 14022
mp 13792 2512 14023
intro 14024
dne 14025
mp 13772 14021 14026
intro 14027
mp 13793 14028 2512
mp 13938 2512 14029
intro 14030
gen 14031
mp 13795 13925 14032
intro 14033
dne 14034
mp 13759 2512 14035
intro 14036
gen 14037
mp 13656 13746 14038
intro 14039
dne 14040
intro 14041
mp 13613 2512 2512
intro 14043
intro 14044
mp 13615 2512 14045
intro 14046
dne 14047
mp 13613 14042 14048
intro 14049
mp 13608 2512 2512
intro 14051
intro 14052
mp 13615 2512 14053
intro 14054
dne 14055
mp 13608 14050 14056
intro 14057
mp 13616 2512 2512
intro 14059
intro 14060
mp 13618 2512 14061
intro 14062
dne 14063
mp 13616 14058 14064
intro 14065
mp 235 2512 2512
intro 14067
intro 14068
mp 13618 2512 14069
intro 14070
dne 14071
mp 235 14066 14072
intro 14073
mp 13619 14074 2512
mp 13650 2512 14075
intro 14076
gen 14077
mp 13621 13637 14078
intro 14079
dne 14080
gen 14081
gen 14082
gen 14083
gen 14084
mp 994 13605 14085
intro 14086
= 169 127
imp 14088 89
all 14089
imp 14090 89
imp 977 13786
imp 14091 14092
all 14093
all 14094
imp 14095 89
all 14096
imp 14097 89
imp 722 14098
all 14099
spec 14099 5 2512
spec 92 5 2512
mp 6579 14101 14102
intro 14103
= 169 245
imp 14105 89
all 14106
imp 14107 89
imp 14108 14092
all 14109
all 14110
imp 14111 89
all 14112
imp 14113 89
imp 349 14114
imp 14099 14115
all 14116
imp 474 948
all 14118
all 14119
imp 14120 89
all 14121
imp 14122 89
imp 11959 14123
ind 14099
= 0 398
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 396 14130
imp 14131 89
imp 12541 14132
imp 474 14133
all 14134
all 14135
spec 14121 0 2512
imp 97 12392
imp 11992 14138
spec 12397 0 12398
spec 14139 5 14140
mp 474 14141 2512
spec 97 5 2512
mp 11959 14142 14143
mp 6574 12388 14144
intro 14145
dne 14146
intro 14147
intro 14148
gen 14149
gen 14150
mp 14136 14137 14151
intro 14152
intro 14153
mp 14124 14125 14154
mp 722 2512 2512
= 169 248
imp 14157 89
all 14158
imp 14159 89
imp 1010 906
imp 14160 14161
all 14162
all 14163
imp 14164 89
all 14165
imp 14166 89
imp 12839 89
all 14168
imp 977 89
all 14170
imp 14171 89
= 1001 398
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
imp 396 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
all 14182
spec 551 247 2512
spec 14183 127 14184
spec 14172 5 14185
imp 12901 13864
imp 558 14187
all 14188
all 14189
imp 14190 89
all 14191
imp 14192 89
* 245 247
s 14194
= 169 14195
imp 14196 89
all 14197
imp 14198 89
* 1 14195
+ 14200 17
= 5 14201
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14199 14206
imp 14207 89
imp 13971 13864
imp 651 14209
all 14210
all 14211
imp 14212 89
imp 14208 14213
imp 14214 89
imp 14215 89
all 14216
= 231 247
imp 14218 89
all 14219
imp 14220 89
= 59 553
imp 14222 89
all 14223
imp 14224 89
imp 5563 14225
imp 235 14226
all 14227
* 248 553
s 14229
= 169 14230
imp 14231 89
all 14232
imp 14233 89
* 1 14230
+ 14235 17
= 5 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14234 14241
imp 14242 89
= 553 1003
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 1000 14248
imp 14249 89
= 112 1003
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 1000 14255
imp 14256 89
imp 14250 14257
imp 594 14258
all 14259
all 14260
imp 14261 89
imp 14243 14262
imp 14263 89
imp 14264 89
all 14265
imp 14266 89
imp 5563 14267
imp 14228 14268
imp 14221 14269
= 231 553
imp 14271 89
all 14272
imp 14273 89
= 59 590
imp 14275 89
all 14276
imp 14277 89
imp 722 14278
imp 235 14279
all 14280
= 5 13415
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
imp 13414 14286
imp 14287 89
= 590 12894
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 12892 14293
imp 14294 89
= 112 12894
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 12892 14300
imp 14301 89
imp 14295 14302
imp 884 14303
all 14304
all 14305
imp 14306 89
imp 14288 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 13802 14312
imp 14281 14313
imp 14274 14314
all 14315
= 968 892
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 890 14321
imp 14322 89
imp 14323 906
imp 884 14324
all 14325
all 14326
imp 14327 89
imp 880 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 722 14333
imp 873 14334
imp 309 14335
all 14336
all 14337
spec 922 5 2512
spec 14338 112 14339
spec 14316 17 14340
spec 14270 1 14341
mp 760 14342 2512
= 8 590
imp 14344 89
all 14345
imp 14346 89
imp 14347 14225
imp 235 14348
spec 14349 1 2512
mp 235 14350 2512
imp 13660 108
imp 4666 14352
spec 125 1 2512
spec 124 112 14354
spec 14353 247 14355
mp 764 14356 2512
mp 4997 14357 2512
mp 13802 14351 14358
intro 14359
intro 14360
gen 14361
mp 771 14343 14362
= 2264 127
imp 14364 89
all 14365
imp 14366 89
imp 13692 108
imp 13041 14368
spec 124 553 14354
spec 14369 112 14370
* 245 590
s 14372
= 7 14373
imp 14374 89
all 14375
imp 14376 89
* 1 14373
+ 14378 5
= 968 14379
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 14377 14384
imp 14385 89
= 8 968
imp 14387 89
all 14388
imp 14389 89
imp 14386 14390
= 8 1001
imp 14392 89
all 14393
imp 14394 89
imp 1010 14395
all 14396
= 8 1074
imp 14398 89
all 14399
imp 14400 89
imp 13403 14401
all 14402
all 14403
spec 927 553 2512
spec 14404 247 14405
spec 14397 17 14406
spec 14391 1 14407
mp 12839 14408 2512
mp 14347 14371 14409
mp 14367 14410 2512
mp 764 14363 14411
imp 12924 14257
imp 11675 14413
all 14414
all 14415
imp 14416 89
all 14417
imp 14418 89
spec 14417 1 2512
= 5 247
imp 14421 89
= 269 590
imp 14423 89
all 14424
imp 14425 89
= 553 13541
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
imp 13540 14431
imp 14432 89
= 127 13541
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 13540 14438
imp 14439 89
imp 14433 14440
imp 14426 14441
= 247 12894
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 12892 14447
imp 14448 89
imp 14295 14449
imp 1149 14450
all 14451
spec 14452 5 2512
spec 14442 1 14453
mp 651 14454 2512
* 268 1074
s 14456
= 7 14457
imp 14458 89
all 14459
imp 14460 89
* 1 14457
+ 14462 5
= 1215 14463
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
imp 14461 14468
imp 14469 89
imp 14470 14433
imp 14426 14471
imp 12948 14295
imp 1149 14473
all 14474
spec 14475 5 2512
spec 14472 1 14476
mp 651 14477 2512
mp 12901 14478 2512
mp 13971 14455 14479
intro 14480
spec 13043 247 13044
spec 13050 247 13051
mp 558 14483 2512
mp 4764 14482 14484
mp 14422 14485 2512
mp 651 14481 14486
mp 13864 2512 14487
intro 14488
* 6 968
s 14490
= 169 14491
imp 14492 89
all 14493
imp 14494 89
* 1 14491
+ 14496 17
= 127 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14495 14502
imp 14503 89
subst 4164 5 247 2512 4200
* 554 1001
s 14506
= 7 14507
imp 14508 89
all 14509
imp 14510 89
* 1 14507
+ 14512 5
= 1074 14513
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 14511 14518
imp 14519 89
* 1118 968
s 14521
= 7 14522
imp 14523 89
all 14524
imp 14525 89
* 1 14522
+ 14527 5
= 127 14528
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 14526 14533
imp 14534 89
= 246 14507
imp 14536 89
all 14537
imp 14538 89
+ 14512 127
= 1074 14540
imp 14541 89
all 14542
imp 14543 89
imp 14544 89
imp 14539 14545
imp 14546 89
* 1118 1074
s 14548
= 1082 14549
imp 14550 89
all 14551
imp 14552 89
* 1 14549
+ 14554 247
= 1215 14555
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 14553 14560
imp 14561 89
= 7 14549
imp 14563 89
all 14564
imp 14565 89
+ 14554 5
= 1215 14567
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14566 14572
imp 14573 89
imp 14574 6931
imp 14562 14575
* 1083 1215
s 14577
= 169 14578
imp 14579 89
all 14580
imp 14581 89
* 1 14578
+ 14583 17
= 1336 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14582 14589
imp 14590 89
= 7 14578
imp 14592 89
all 14593
imp 14594 89
+ 14583 5
= 1336 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 14595 14601
imp 14602 89
imp 14603 104
imp 14591 14604
all 14605
* 268 1336
s 14607
= 169 14608
imp 14609 89
all 14610
imp 14611 89
* 1 14608
+ 14613 17
= 1299 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14612 14619
imp 14620 89
= 7 14608
imp 14622 89
all 14623
imp 14624 89
+ 14613 5
= 1299 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
imp 14625 14631
imp 14632 89
imp 14633 104
imp 14621 14634
all 14635
all 14636
= 1328 427
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 425 14642
imp 14643 89
= 1328 439
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 438 14649
imp 14650 89
imp 14651 104
imp 14644 14652
all 14653
all 14654
all 14655
spec 452 1001 2512
spec 14656 968 14657
spec 14637 247 14658
spec 14606 112 14659
spec 14576 1 14660
mp 14547 14661 2512
mp 14520 14662 2512
subst 14535 112 1 14663 2512
intro 14664
* 6 1074
s 14666
= 169 14667
imp 14668 89
all 14669
imp 14670 89
* 1 14667
+ 14672 17
= 1215 14673
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
imp 14671 14678
imp 14679 89
subst 11408 247 5 14505 11445
subst 14680 5 247 14681 2512
mp 14520 14665 14682
subst 14504 247 5 14505 14683
mp 13864 2512 14684
intro 14685
mp 14422 14489 14686
intro 14687
dne 14688
intro 14689
intro 14690
gen 14691
gen 14692
mp 14190 14420 14693
intro 14694
intro 14695
mp 14212 2512 2512
intro 14697
intro 14698
mp 14214 2512 14699
intro 14700
dne 14701
mp 14212 14696 14702
intro 14703
mp 14208 2512 2512
intro 14705
intro 14706
mp 14214 2512 14707
intro 14708
dne 14709
mp 14208 14704 14710
intro 14711
mp 14215 14712 2512
mp 14419 2512 14713
intro 14714
gen 14715
mp 14217 14412 14716
intro 14717
dne 14718
mp 14193 2512 14719
intro 14720
gen 14721
mp 14169 14186 14722
intro 14723
dne 14724
mp 14167 2512 14725
intro 14726
gen 14727
mp 14097 14156 14728
intro 14729
dne 14730
intro 14731
= 25 168
imp 14733 89
all 14734
imp 14735 89
imp 186 108
imp 14736 14737
spec 124 193 14354
spec 14738 17 14739
spec 102 1 2512
mp 102 14740 14741
mp 349 14742 2512
mp 722 14732 14743
intro 14744
intro 14745
gen 14746
mp 14117 14155 14747
mp 14100 14104 14748
intro 14749
intro 14750
intro 14751
gen 14752
gen 14753
gen 14754
gen 14755
mp 961 14087 14756
intro 14757
mp 402 2512 2512
intro 14759
intro 14760
mp 404 2512 14761
intro 14762
dne 14763
+ 5 397
= 14765 127
spec 4664 397 2512
* 5 421
+ 17 14768
= 14769 1
subst 11449 127 398 2512 11563
= 25 42
spec 15 5 2512
spec 14772 397 14773
subst 14770 398 127 14771 14774
mp 14766 14767 14775
intro 14776
mp 4666 2512 14777
intro 14778
gen 14779
mp 401 14764 14780
intro 14781
dne 14782
intro 14783
gen 14784
gen 14785
gen 14786
gen 14787
mp 928 14758 14788
intro 14789
* 6 247
s 14791
* 14792 1
* 14195 17
s 14794
= 14793 14795
imp 14796 89
all 14797
imp 14798 89
imp 313 14799
all 14800
imp 14801 89
all 14802
imp 204 768
imp 235 14804
all 14805
* 6 553
s 14807
* 14808 1
* 12826 17
s 14810
= 14809 14811
imp 14812 89
all 14813
imp 14814 89
imp 349 14815
all 14816
imp 14817 89
all 14818
imp 14819 89
imp 14806 14820
imp 760 14821
spec 832 17 2512
spec 14822 5 14823
mp 309 14824 2512
mp 873 14825 2512
= 269 14195
imp 14827 89
all 14828
imp 14829 89
+ 14200 112
= 5 14831
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
imp 14830 14836
imp 14837 89
imp 977 13864
imp 651 14839
all 14840
all 14841
imp 14842 89
imp 14838 14843
imp 14844 89
imp 14845 89
all 14846
imp 14847 89
* 421 5
s 14849
* 420 247
+ 14851 17
* 14850 14852
+ 247 14853
= 14854 427
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 425 14859
imp 14860 89
* 14230 112
s 14862
* 14229 590
+ 14864 127
* 14863 14865
+ 590 14866
= 14867 892
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 890 14872
imp 14873 89
imp 899 14874
imp 884 14875
all 14876
all 14877
imp 14878 89
imp 14861 14879
imp 14880 89
s 406
* 391 127
+ 14883 5
* 14882 14884
+ 127 14885
spec 14846 14886 2512
= 25 420
imp 14888 89
all 14889
imp 14890 89
imp 121 13049
spec 175 5 2512
spec 14892 391 14893
= 128 420
imp 14895 89
all 14896
imp 14897 89
imp 13660 121
imp 4966 14899
= 128 17
imp 14901 89
all 14902
imp 14903 89
imp 108 932
imp 14904 14905
all 14906
spec 125 5 2512
spec 14907 112 14908
spec 14900 391 14909
mp 4633 14910 2512
+ 12713 1
= 14912 420
imp 14913 89
all 14914
imp 14915 89
= 128 12713
imp 14917 89
all 14918
imp 14919 89
* 51 247
= 2219 14921
imp 14922 89
all 14923
imp 14924 89
+ 14921 1
= 14926 5
imp 14927 89
all 14928
imp 14929 89
imp 14930 13660
imp 14925 14931
= 1284 17
imp 14933 89
all 14934
imp 14935 89
imp 108 13667
imp 14936 14937
all 14938
spec 125 112 2512
spec 14939 8933 14940
spec 14932 391 14941
= 112 8933
imp 6931 13660
spec 110 112 2512
spec 14944 8933 14945
= 1 12713
spec 56 112 2512
refl 8933
law 14949
subst 14947 8933 112 14948 14950
mp 14943 14946 14951
mp 14920 14942 14952
= 231 268
imp 14954 89
all 14955
imp 14956 89
= 231 245
imp 14958 89
all 14959
imp 14960 89
= 14926 253
imp 14962 89
all 14963
imp 14964 89
imp 13660 14965
imp 14961 14966
= 231 248
imp 14968 89
all 14969
imp 14970 89
+ 8930 1
= 14972 598
imp 14973 89
all 14974
imp 14975 89
imp 108 14976
imp 14971 14977
all 14978
= 14972 148
imp 14980 89
all 14981
imp 14982 89
imp 108 14983
imp 309 14984
all 14985
all 14986
spec 157 51 2512
spec 14987 168 14988
spec 14979 112 14989
spec 14967 112 14990
spec 528 17 2512
mp 14957 14991 14992
spec 92 112 2512
mp 6219 14993 14994
mp 14916 14953 14995
mp 14898 14911 14996
mp 14891 14894 14997
mp 425 2512 14998
* 1 14884
+ 15000 127
* 15001 392
+ 15002 5
= 14886 15003
spec 14856 15001 2512
s 847
* 15006 14852
+ 247 15007
* 1 14852
+ 15009 247
* 15010 421
+ 15011 17
= 15008 15012
* 14195 1
s 15014
* 14194 553
+ 15016 5
* 15015 15017
+ 553 15018
* 1 15017
+ 15020 553
* 15021 14195
+ 15022 5
= 15019 15023
all 15024
* 14230 1
s 15026
* 14229 17
+ 15028 5
* 15027 15029
+ 17 15030
* 1 15029
+ 15032 17
* 15033 14230
+ 15034 5
= 15031 15035
all 15036
all 15037
spec 845 391 2512
spec 15038 127 15039
spec 15025 5 15040
spec 15013 1 15041
mp 15004 15005 15042
intro 15043
mp 14858 14999 15044
intro 15045
mp 14861 2512 15046
* 886 1
= 15048 14866
imp 15049 89
all 15050
imp 15051 89
* 13378 1
= 15053 5
imp 15054 89
all 15055
imp 15056 89
+ 968 5
= 15058 13415
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 13414 15063
imp 15064 89
imp 15057 15065
imp 13422 15066
+ 15016 112
* 14795 15068
= 169 13424
imp 15070 89
all 15071
imp 15072 89
+ 13429 17
= 1001 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15073 15079
imp 15080 89
* 13424 1
= 15082 5
imp 15083 89
all 15084
imp 15085 89
+ 1001 5
= 15087 15074
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 15073 15092
imp 15093 89
imp 15086 15094
imp 15081 15095
all 15096
= 169 13979
imp 15098 89
all 15099
imp 15100 89
+ 13984 17
= 1074 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15101 15107
imp 15108 89
* 13979 1
= 15110 5
imp 15111 89
all 15112
imp 15113 89
+ 1074 5
= 15115 15102
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15101 15120
imp 15121 89
imp 15114 15122
imp 15109 15123
all 15124
all 15125
= 1215 427
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 425 15131
imp 15132 89
+ 1215 5
= 15134 427
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 425 15139
imp 15140 89
imp 851 15141
imp 15133 15142
all 15143
all 15144
all 15145
spec 865 553 2512
spec 15146 247 15147
spec 15126 5 15148
spec 15097 1 15149
spec 15067 15069 15150
mp 899 15151 2512
= 15048 14863
imp 15153 89
all 15154
imp 15155 89
* 554 590
s 15157
* 15158 127
s 15159
= 15053 15160
imp 15161 89
all 15162
imp 15163 89
* 15160 5
= 15053 15165
imp 15166 89
all 15167
imp 15168 89
imp 15164 15169
= 15082 17
imp 15171 89
all 15172
imp 15173 89
= 15082 69
imp 15175 89
all 15176
imp 15177 89
imp 15174 15178
all 15179
spec 707 14792 2512
spec 15180 14795 15181
spec 15170 15068 15182
= 7 553
imp 15184 89
all 15185
imp 15186 89
* 6 590
s 15188
* 15189 1
= 15190 15160
imp 15191 89
all 15192
imp 15193 89
imp 15187 15194
spec 15195 5 2512
mp 884 15196 2512
mp 15156 15183 15197
mp 15052 15152 15198
intro 15199
intro 15200
gen 15201
gen 15202
mp 14878 15047 15203
intro 15204
mp 14881 14887 15205
intro 15206
mp 14848 2512 15207
intro 15208
gen 15209
mp 14803 14826 15210
intro 15211
dne 15212
intro 15213
intro 15214
intro 15215
gen 15216
gen 15217
gen 15218
gen 15219
mp 923 14790 15220
intro 15221
mp 425 2512 2512
intro 15223
intro 15224
mp 433 2512 15225
intro 15226
dne 15227
mp 425 2512 15228
mp 431 2512 2512
intro 15230
intro 15231
mp 433 2512 15232
intro 15233
dne 15234
+ 553 17
= 15236 14831
imp 15237 89
all 15238
imp 15239 89
= 15014 17
imp 15241 89
all 15242
+ 14235 127
= 1550 15244
imp 15245 89
all 15246
imp 15247 89
* 8 14195
+ 15249 112
= 15236 15250
spec 15246 8 2512
* 18 14230
+ 15253 127
= 13917 15254
* 5 14195
+ 15256 112
subst 11319 553 15257 2512 11404
* 17 14230
+ 15259 127
+ 15260 1
= 15261 15254
* 14230 5
= 1 15263
refl 15014
law 15265
subst 15264 15014 17 2512 15266
subst 5569 17 15014 15267 5571
+ 15260 15263
= 15269 1
* 1 9498
+ 4035 112
+ 9499 15272
+ 5 15273
+ 4047 15274
+ 15271 15275
+ 1 15276
= 1 15254
= 15254 1
+ 9499 4035
+ 5 15280
+ 4047 15281
+ 15271 15282
+ 1 15283
+ 15284 112
+ 9519 6952
+ 17 15286
+ 7575 15287
+ 10710 15288
+ 5 15289
+ 15290 127
= 15291 1
+ 15283 112
+ 1 15293
+ 15289 127
+ 5 15295
= 15296 8
= 15295 1
+ 15282 112
+ 15271 15299
+ 15288 127
+ 10710 15301
+ 10710 1
= 15302 15303
= 15301 1
+ 15281 112
+ 4047 15306
+ 15287 127
+ 7575 15308
+ 7575 1
= 15309 15310
= 15308 1
+ 15280 112
+ 5 15313
+ 15286 127
+ 17 15315
= 15316 25
+ 15286 1
+ 6952 1
+ 9519 15319
= 15318 15320
+ 9656 5
+ 15322 1
+ 9656 8
= 15323 15324
all 15325
spec 23 9499 2512
spec 15326 4035 15327
spec 15321 112 15328
refl 15314
law 15330
subst 15317 15313 15273 15329 15331
+ 15287 1
+ 17 15318
= 15333 15334
+ 112 8
= 159 15336
all 15337
spec 23 5 2512
spec 15338 15280 15339
spec 15335 112 15340
subst 15312 15314 15274 15332 15341
refl 15307
law 15343
subst 15311 15306 15274 15342 15344
+ 15288 1
+ 7575 15333
= 15346 15347
+ 7577 5
+ 15349 1
+ 7577 8
= 15350 15351
all 15352
spec 23 4047 2512
spec 15353 15281 15354
spec 15348 112 15355
subst 15305 15307 15275 15345 15356
refl 15300
law 15358
subst 15304 15299 15275 15357 15359
+ 15289 1
+ 10710 15346
= 15361 15362
+ 10717 5
+ 15364 1
+ 10717 8
= 15365 15366
all 15367
spec 23 15271 2512
spec 15368 15282 15369
spec 15363 112 15370
subst 15298 15300 15276 15360 15371
refl 15294
law 15373
subst 15297 15293 15276 15372 15374
+ 15290 1
+ 5 15361
= 15376 15377
spec 23 1 2512
spec 22 15283 15379
spec 15378 112 15380
subst 15292 15294 15277 15375 15381
= 15254 11539
= 15253 1
+ 9498 247
+ 51 15385
* 13 15386
+ 5 17
+ 9492 553
+ 51 15389
* 15388 15390
= 15391 1
+ 15271 4047
+ 1 15393
+ 15394 15281
+ 10710 7575
+ 5 15396
+ 15397 15287
= 15398 1
+ 15393 15281
+ 1 15400
+ 15396 15287
+ 5 15402
= 15403 8
+ 15396 1
+ 10710 15310
= 15405 15406
spec 15368 4047 15369
spec 15407 15281 15408
refl 15401
law 15410
subst 15404 15400 15283 15409 15411
+ 15397 1
+ 5 15405
= 15413 15414
spec 22 15393 15379
spec 15415 15281 15416
subst 15399 15401 15284 15412 15417
* 1 15386
* 5 15386
+ 15419 15420
* 5 15390
* 17 15390
+ 15422 15423
= 15424 1
+ 15394 15420
+ 15397 15423
= 15427 15413
= 15423 1
* 5 15385
+ 6823 15430
* 17 51
* 17 15389
+ 15432 15433
= 15434 1
+ 5 15430
+ 17 15433
= 15437 25
+ 9492 1
* 17 15439
+ 9519 70
= 15440 15441
spec 10658 9498 10659
spec 15442 247 15443
refl 15436
law 15445
subst 15438 15430 15280 15444 15446
+ 1 15433
= 15434 15448
spec 53 5 2512
refl 15431
law 15451
subst 15449 6823 5 15450 15452
subst 15435 15436 15281 15447 15453
* 17 231
+ 15432 70
= 15455 15456
spec 10658 51 10659
spec 15457 15385 15458
subst 15429 15431 15281 15454 15459
refl 15426
law 15461
subst 15428 15420 15281 15460 15462
+ 1 15423
= 15424 15464
= 15422 1
* 1 15385
+ 52 15467
* 5 15389
+ 6823 15469
= 15470 1
+ 1 15467
+ 5 15469
= 15473 8
* 5 15439
+ 10710 59
= 15475 15476
spec 74 1 2512
spec 73 9498 15478
spec 15477 247 15479
refl 15472
law 15481
subst 15474 15467 15393 15480 15482
+ 1 15469
= 15470 15484
refl 15468
law 15486
subst 15485 52 1 6826 15487
subst 15471 15472 15394 15483 15488
* 5 231
+ 6823 59
= 15490 15491
spec 73 51 15478
spec 15492 15385 15493
subst 15466 15468 15394 15489 15494
refl 15421
law 15496
subst 15465 15419 15394 15495 15497
subst 15425 15426 15395 15463 15498
* 15388 1
+ 59 70
= 15500 15501
spec 80 1 2512
spec 79 5 15503
spec 15502 15386 15504
subst 15392 15421 15395 15499 15505
subst 15392 15395 15284 15418 15506
* 13 14195
* 15388 14230
= 15509 15500
= 14230 1
+ 15385 51
+ 15389 51
= 15513 1
+ 9498 8727
+ 9492 231
+ 51 15439
= 15516 15517
+ 9521 8
+ 9521 1
+ 5 15520
= 15519 15521
all 15522
spec 34 9498 2512
spec 15523 51 15524
spec 15518 247 15525
+ 9498 8756
+ 9492 8622
= 15528 15439
refl 15527
law 15530
subst 15529 8756 8727 8759 15531
+ 15389 1
+ 9492 1284
= 15533 15534
+ 9521 5
+ 15536 1
= 15537 15519
all 15538
spec 23 9498 2512
spec 15539 247 15540
spec 15535 51 15541
subst 15514 15527 15515 15532 15542
subst 15514 15515 15386 15526 15543
s 15385
= 1 15513
+ 15385 0
s 15547
+ 15389 0
s 15549
= 15550 193
add0 15385
law 15552
refl 15548
law 15554
subst 15551 15547 15385 15553 15555
addS 15385 0
law 15557
subst 15514 15548 15545 15556 15558
refl 15512
law 15560
subst 15546 15512 15545 15559 15561
= 14230 193
= 14229 1
+ 51 127
* 15565 247
* 8727 553
= 15567 1
+ 247 9498
spec 8757 9498 8758
+ 14921 9498
* 51 553
+ 15572 9492
+ 1 9492
= 15573 15574
spec 56 247 2512
refl 15571
law 15577
subst 15575 14921 247 15576 15578
= 10665 10667
spec 8992 127 8993
spec 15580 247 15581
subst 15568 15571 15569 15579 15582
subst 15568 15569 15385 15570 15583
= 14229 6944
= 248 1
+ 127 51
spec 11119 51 11120
= 1 8756
= 8756 1
s 6650
= 8763 193
add0 127
law 15593
refl 15591
law 15595
subst 15592 6650 127 15594 15596
addS 127 0
law 15598
subst 15590 15591 245 15597 15599
refl 15587
law 15601
subst 15589 15587 245 15600 15602
subst 15586 15587 15565 15588 15603
refl 14194
law 15605
subst 15585 245 15565 15604 15606
subst 15564 15566 15385 15584 15607
refl 14195
law 15609
subst 15563 14194 15385 15608 15610
subst 15511 15545 15512 15562 15611
subst 15511 15512 15386 15544 15612
refl 15508
law 15614
subst 15510 14195 15386 15613 15615
= 15253 14235
spec 14772 1 14773
refl 15249
law 15619
subst 15617 8 13 15618 15620
subst 15384 15508 15387 15616 15621
subst 15384 15387 15284 15507 15622
refl 15250
law 15624
subst 15383 15249 15284 15623 15625
subst 15279 15285 15277 15382 15626
subst 15278 15250 15277 15627 15625
+ 15274 15394
+ 6952 127
+ 9519 15630
+ 17 15631
+ 15632 15397
= 15633 1
+ 4047 15273
+ 15271 15635
+ 1 15636
+ 5 15637
+ 7575 15631
+ 10710 15639
+ 5 15640
+ 17 15641
= 15642 1
+ 5 15636
+ 1 15644
+ 17 15640
+ 5 15646
= 15647 8
= 15646 1
+ 5 15635
+ 15271 15650
+ 17 15639
+ 10710 15652
= 15653 15303
+ 17 15310
+ 7575 25
= 15655 15656
+ 5 113
= 15336 15658
all 15659
spec 34 5 2512
spec 15660 4047 15661
spec 15657 15273 15662
refl 15651
law 15664
subst 15654 15650 15275 15663 15665
+ 17 15303
+ 10710 25
= 15667 15668
spec 15660 15271 15661
spec 15669 15635 15670
subst 15649 15651 15276 15666 15671
refl 15645
law 15673
subst 15648 15644 15276 15672 15674
spec 15660 1 15661
spec 32 15636 15676
subst 15643 15645 15277 15675 15677
+ 15273 15394
+ 5 15679
+ 15631 15397
+ 17 15681
= 15682 25
= 15681 1
+ 4047 15272
+ 15271 15685
+ 1 15686
+ 9499 15687
+ 7575 15630
+ 10710 15689
+ 5 15690
+ 9519 15691
= 15692 1
+ 9499 15686
+ 1 15694
+ 9519 15690
+ 5 15696
= 15697 8
= 15696 1
+ 9499 15685
+ 15271 15700
+ 9519 15689
+ 10710 15702
= 15703 15303
+ 9519 15310
+ 9519 1
+ 7575 15706
= 15705 15707
+ 9656 1
+ 5 15709
= 15324 15710
all 15711
spec 34 9499 2512
spec 15712 4047 15713
spec 15708 15272 15714
refl 15701
law 15716
subst 15704 15700 15635 15715 15717
+ 9519 15303
+ 10710 15706
= 15719 15720
spec 15712 15271 15713
spec 15721 15685 15722
subst 15699 15701 15636 15718 15723
refl 15695
law 15725
subst 15698 15694 15636 15724 15726
+ 9519 8
+ 5 15706
= 15728 15729
spec 15712 1 15713
spec 15730 15686 15731
subst 15693 15695 15637 15727 15732
+ 15272 15394
+ 9499 15734
+ 15630 15397
+ 9519 15736
= 15737 15706
= 15736 1
+ 4047 112
+ 15271 15740
+ 1 15741
+ 4035 15742
+ 7575 127
+ 10710 15744
+ 5 15745
+ 6952 15746
= 15747 1
+ 4035 15741
+ 1 15749
+ 6952 15745
+ 5 15751
= 15752 8
= 15751 1
+ 4035 15740
+ 15271 15755
+ 6952 15744
+ 10710 15757
= 15758 15303
+ 6952 15310
+ 7575 15319
= 15760 15761
+ 9021 8
+ 5 9037
= 15763 15764
all 15765
spec 34 4035 2512
spec 15766 4047 15767
spec 15762 112 15768
refl 15756
law 15770
subst 15759 15755 15685 15769 15771
+ 6952 15303
+ 10710 15319
= 15773 15774
spec 15766 15271 15767
spec 15775 15740 15776
subst 15754 15756 15686 15772 15777
refl 15750
law 15779
subst 15753 15749 15686 15778 15780
+ 6952 8
+ 5 15319
= 15782 15783
spec 15766 1 15767
spec 15784 15741 15785
subst 15748 15750 15687 15781 15786
+ 112 15394
+ 4035 15788
+ 127 15397
+ 6952 15790
= 15791 15319
= 15790 1
+ 112 15393
+ 1 15794
+ 127 15396
+ 5 15796
= 15797 8
= 15796 1
+ 112 4047
+ 15271 15800
+ 127 7575
+ 10710 15802
= 15803 15303
= 128 11539
spec 15 112 2512
spec 15805 4047 15806
refl 15801
law 15808
subst 15804 15800 15740 15807 15809
+ 127 15303
+ 10710 128
= 15811 15812
+ 247 8
+ 5 2219
= 15814 15815
all 15816
spec 34 112 2512
spec 15817 15271 15818
spec 15813 4047 15819
subst 15799 15801 15741 15810 15820
refl 15795
law 15822
subst 15798 15794 15741 15821 15823
+ 5 128
= 9065 15825
spec 15817 1 15818
spec 15826 15393 15827
subst 15793 15795 15742 15824 15828
refl 15789
law 15830
subst 15792 15788 15742 15829 15831
+ 15630 1
+ 6952 128
= 15833 15834
+ 9021 5
+ 15836 1
= 15837 15763
all 15838
spec 23 4035 2512
spec 15839 112 15840
spec 15835 15394 15841
subst 15739 15789 15743 15832 15842
subst 15739 15743 15687 15787 15843
refl 15735
law 15845
subst 15738 15734 15687 15844 15846
+ 15631 1
+ 9519 15833
= 15848 15849
spec 15326 15272 15327
spec 15850 15394 15851
subst 15684 15735 15688 15847 15852
subst 15684 15688 15637 15733 15853
refl 15680
law 15855
subst 15683 15679 15637 15854 15856
+ 15632 1
+ 17 15848
= 15858 15859
spec 15338 15273 15339
spec 15860 15394 15861
subst 15634 15680 15638 15857 15862
subst 15634 15638 15277 15678 15863
+ 15274 15014
+ 15632 15263
= 15866 15858
= 15263 1
* 15386 1
* 15390 5
= 15870 1
* 15385 1
+ 55 15872
* 15389 5
+ 456 15874
= 15875 1
+ 1 15872
+ 5 15874
= 15878 8
= 15874 1
* 9498 1
+ 15881 3884
* 9492 5
+ 15883 4115
= 15884 1
+ 15271 3884
+ 10710 4115
= 15887 15303
refl 15886
law 15889
subst 15888 3884 4047 10033 15890
= 15884 10674
= 15883 1
* 127 4047
* 247 7575
= 15895 1
* 4033 247
spec 4102 247 4103
* 4067 247
* 4069 553
= 15900 6944
refl 15899
law 15902
subst 15901 4067 4033 4074 15903
= 1 15900
spec 4114 247 4121
subst 15905 15899 15894 15906 15903
subst 15896 15899 15897 15904 15907
subst 15896 15897 15271 15898 15908
* 127 3884
* 247 4115
= 15911 3884
refl 15910
law 15913
subst 15912 3884 4047 10033 15914
spec 10884 1 10885
subst 15893 15910 15894 15915 15916
subst 15893 15894 15271 15909 15917
refl 15882
law 15919
subst 15892 15881 15271 15918 15920
subst 15885 15886 15393 15891 15921
* 15389 1
+ 10882 6924
= 15923 15924
* 15536 1
+ 10908 59
= 15926 15927
all 15928
spec 80 9498 2512
spec 15929 247 15930
spec 15925 1 15931
subst 15880 15882 15393 15922 15932
refl 15877
law 15934
subst 15879 15872 15393 15933 15935
+ 1 15874
= 15875 15937
refl 15873
law 15939
subst 15938 55 1 10676 15940
subst 15876 15877 15394 15936 15941
* 15390 1
+ 55 15923
= 15943 15944
spec 8992 15385 8993
spec 15945 1 15946
subst 15871 15873 15394 15942 15947
= 15263 64
subst 15949 14195 15386 15613 15266
subst 15868 15869 15394 15948 15950
refl 15865
law 15952
subst 15867 15014 15394 15951 15953
+ 1 15263
= 15269 15955
= 15260 1
= 15260 11539
= 15259 1
= 15259 70
refl 15256
law 15961
subst 15960 14195 15386 15613 15962
subst 15959 15420 15281 15460 15963
refl 15257
law 15965
subst 15958 15256 15281 15964 15966
subst 15957 15306 15274 15342 15967
+ 15257 15014
refl 15969
law 15970
subst 15956 15257 15274 15968 15971
subst 15270 15865 15629 15954 15972
subst 15270 15629 15277 15864 15973
subst 15270 15277 15250 15628 15974
subst 15262 15014 17 15268 15975
subst 15255 15257 553 15258 15976
mp 15251 15252 15977
intro 15978
mp 15248 2512 15979
intro 15980
gen 15981
mp 15243 2512 15982
intro 15983
dne 15984
mp 15240 2512 15985
intro 15986
gen 15987
mp 430 15235 15988
intro 15989
dne 15990
mp 856 15229 15991
intro 15992
intro 15993
intro 15994
gen 15995
gen 15996
gen 15997
gen 15998
gen 15999
mp 866 15222 16000
intro 16001
* 655 275
+ 112 16003
= 16004 1
* 1 6938
* 112 112
* 17 16007
* 1 16008
+ 17 6938
+ 5 16010
+ 16009 16011
+ 16006 16012
+ 9488 16013
+ 64 16014
* 5 275
+ 16016 112
* 16017 245
+ 16018 17
= 1 16019
= 16019 1
+ 16009 16010
+ 16006 16022
+ 9488 16023
+ 64 16024
+ 16025 5
* 112 127
* 5 16027
* 127 127
* 112 16029
* 5 16030
+ 112 16027
+ 16031 16032
+ 16028 16033
+ 9532 16034
+ 4039 16035
+ 16036 17
= 16037 1
+ 16024 5
+ 64 16039
+ 16035 17
+ 4039 16041
= 16042 10236
= 16041 1
+ 16023 5
+ 9488 16045
+ 16034 17
+ 9532 16047
= 16048 9561
= 16047 1
+ 16022 5
+ 16006 16051
+ 16033 17
+ 16028 16053
+ 16028 1
= 16054 16055
= 16053 1
+ 16010 5
+ 16009 16058
+ 16032 17
+ 16031 16060
+ 16031 1
= 16061 16062
= 16060 1
+ 5 6938
+ 17 16065
+ 112 25
+ 17 113
= 16067 16068
all 15826
spec 34 17 2512
spec 16070 5 16071
spec 16069 6938 16072
+ 17 10214
+ 16027 17
+ 112 16075
= 16076 113
+ 16027 1
+ 1 16027
= 16078 16079
spec 15 6938 2512
spec 16080 5 16081
refl 16074
law 16083
subst 16077 10214 16065 16082 16084
+ 16032 1
+ 112 16078
= 16086 16087
spec 9067 6938 9068
spec 16088 5 16089
subst 16064 16074 16066 16085 16090
subst 16064 16066 16011 16073 16091
refl 16059
law 16093
subst 16063 16058 16011 16092 16094
+ 16033 1
+ 16031 16086
= 16096 16097
* 247 247
* 127 16099
* 17 16100
+ 16101 5
+ 16102 1
+ 16101 8
= 16103 16104
all 16105
spec 23 16009 2512
spec 16106 16010 16107
spec 16098 5 16108
subst 16057 16059 16012 16095 16109
refl 16052
law 16111
subst 16056 16051 16012 16110 16112
+ 16034 1
+ 16028 16096
= 16114 16115
* 17 9498
+ 16117 5
+ 16118 1
+ 16117 8
= 16119 16120
all 16121
spec 23 16006 2512
spec 16122 16022 16123
spec 16116 5 16124
subst 16050 16052 16013 16113 16125
refl 16046
law 16127
subst 16049 16045 16013 16126 16128
+ 16035 1
+ 9532 16114
= 16130 16131
spec 9937 16023 9938
spec 16132 5 16133
subst 16044 16046 16014 16129 16134
refl 16040
law 16136
subst 16043 16039 16014 16135 16137
+ 16036 1
+ 4039 16130
= 16139 16140
spec 11139 16024 11140
spec 16141 5 16142
subst 16038 16040 16015 16138 16143
= 16019 42
= 16018 1
+ 16006 17
+ 64 16147
+ 51 112
* 16148 16149
+ 16028 112
+ 4039 16151
* 16152 15565
= 16153 1
+ 64 9488
+ 16155 16023
+ 4039 9532
+ 16157 1
+ 4039 9561
= 16158 16159
spec 11139 9488 11140
spec 16160 16023 16161
* 64 16149
* 16147 16149
+ 16163 16164
* 4039 15565
* 16151 15565
+ 16166 16167
= 16168 1
+ 16155 16164
+ 16157 16167
= 16171 16158
= 16167 1
+ 16006 16009
+ 16174 16010
+ 16028 16031
+ 16176 1
+ 16028 16062
= 16177 16178
spec 16122 16009 16123
spec 16179 16010 16180
* 16006 16149
* 17 16149
+ 16182 16183
* 16028 15565
* 112 15565
+ 16185 16186
= 16187 1
+ 16174 16183
+ 16176 16186
= 16190 16177
= 16186 1
+ 15432 6938
* 112 51
+ 16194 16027
= 16195 16079
spec 53 17 2512
refl 16193
law 16198
subst 16196 15432 17 16197 16199
* 112 231
+ 16194 696
= 16201 16202
* 127 8
+ 284 4067
= 16204 16205
all 16206
spec 74 17 2512
spec 16207 51 16208
spec 16203 112 16209
subst 16192 16193 16010 16200 16210
refl 16189
law 16212
subst 16191 16183 16010 16211 16213
+ 1 16186
= 16187 16215
= 16185 1
* 16006 51
* 16006 112
+ 16218 16219
* 16028 51
* 16028 127
+ 16221 16222
= 16223 1
+ 16006 16219
+ 16028 16222
= 16226 16055
= 16222 1
* 6938 112
* 1 16229
* 16027 127
* 5 16231
= 16232 59
* 16027 1
* 112 4067
= 16234 16235
* 284 1
= 16237 4128
all 16238
spec 86 17 2512
spec 16239 112 16240
spec 16236 112 16241
refl 16230
law 16243
subst 16233 16229 16008 16242 16244
* 16028 1
* 5 16234
= 16246 16247
spec 85 6938 4043
spec 16248 112 16249
subst 16228 16230 16009 16245 16250
refl 16225
law 16252
subst 16227 16219 16009 16251 16253
+ 1 16222
= 16223 16255
spec 53 16006 2512
refl 16220
law 16258
subst 16256 16218 16006 16257 16259
subst 16224 16225 16174 16254 16260
* 16028 231
+ 16221 16246
= 16262 16263
* 16117 8
* 16117 5
* 16117 1
+ 16266 16267
= 16265 16268
all 16269
spec 74 16006 2512
spec 16270 51 16271
spec 16264 112 16272
subst 16217 16220 16174 16261 16273
refl 16184
law 16275
subst 16216 16182 16174 16274 16276
subst 16188 16189 16175 16214 16277
* 16151 1
+ 16246 696
= 16279 16280
* 16118 1
+ 16267 59
= 16282 16283
all 16284
spec 80 16006 2512
spec 16285 17 16286
spec 16281 16149 16287
subst 16173 16184 16175 16278 16288
subst 16173 16175 16023 16181 16289
refl 16170
law 16291
subst 16172 16164 16023 16290 16292
+ 1 16167
= 16168 16294
= 16166 1
* 64 51
+ 16297 10165
* 4039 51
+ 16299 10168
= 16300 1
+ 64 10165
+ 4039 10168
= 16303 10236
refl 16302
law 16305
subst 16304 10165 9488 10206 16306
+ 1 10168
= 16300 16308
spec 53 64 2512
refl 16298
law 16311
subst 16309 16297 64 16310 16312
subst 16301 16302 16155 16307 16313
* 4039 231
+ 16299 4040
= 16315 16316
spec 11099 51 11100
spec 16317 112 16318
subst 16296 16298 16155 16314 16319
refl 16165
law 16321
subst 16295 16163 16155 16320 16322
subst 16169 16170 16156 16293 16323
* 16152 1
+ 4040 16279
= 16325 16326
spec 10218 16147 10219
spec 16327 16149 16328
subst 16154 16165 16156 16324 16329
subst 16154 16156 16025 16162 16330
* 16148 268
* 16152 245
= 16333 16325
= 245 1
+ 112 51
spec 15805 51 15806
= 1 15587
= 15587 1
s 6617
= 15591 193
add0 112
law 16342
refl 16340
law 16344
subst 16341 6617 112 16343 16345
addS 112 0
law 16347
subst 16339 16340 268 16346 16348
refl 16336
law 16350
subst 16338 16336 268 16349 16351
subst 16335 16336 16149 16337 16352
refl 16332
law 16354
subst 16334 268 16149 16353 16355
* 1 245
= 16018 16357
= 16017 1
+ 64 16006
+ 16360 17
+ 4039 16028
+ 16362 1
+ 4039 16055
= 16363 16364
spec 11139 16006 11140
spec 16365 17 16366
= 16017 13917
= 16016 1
* 1 16065
* 5 25
+ 4039 59
= 16371 16372
spec 73 5 15478
spec 16373 6938 16374
= 16016 59
= 275 1
= 275 42
= 4067 4033
spec 66 112 2512
spec 16379 17 16380
refl 835
law 16382
subst 16378 314 6938 16381 16383
subst 16377 10214 16065 16082 16384
refl 838
law 16386
subst 16376 835 16065 16385 16387
subst 16369 16370 16360 16375 16388
refl 839
law 16390
subst 16368 838 16360 16389 16391
subst 16359 16361 16148 16367 16392
refl 840
law 16394
subst 16358 839 16148 16393 16395
subst 16146 16332 16150 16356 16396
subst 16146 16150 16025 16331 16397
refl 841
law 16399
subst 16145 840 16025 16398 16400
subst 16021 16026 16015 16144 16401
subst 16020 841 16015 16402 16400
+ 16009 16065
+ 16006 16404
+ 9488 16405
+ 64 16406
+ 17 16407
+ 17 16027
+ 16031 16409
+ 16028 16410
+ 9532 16411
+ 4039 16412
+ 112 16413
= 16414 1
+ 17 16406
+ 64 16416
+ 112 16412
+ 4039 16418
= 16419 10236
= 16418 1
+ 17 16405
+ 9488 16422
+ 112 16411
+ 9532 16424
= 16425 9561
= 16424 1
+ 17 16404
+ 16006 16428
+ 112 16410
+ 16028 16430
= 16431 16055
= 16430 1
+ 16009 16066
+ 112 16409
+ 16031 16435
= 16436 16062
refl 16434
law 16438
subst 16437 16066 16011 16073 16439
+ 112 16062
+ 16031 113
= 16441 16442
spec 16070 16009 16071
spec 16443 16065 16444
subst 16433 16434 16012 16440 16445
refl 16429
law 16447
subst 16432 16428 16012 16446 16448
+ 112 16055
+ 16028 113
= 16450 16451
spec 16070 16006 16071
spec 16452 16404 16453
subst 16427 16429 16013 16449 16454
refl 16423
law 16456
subst 16426 16422 16013 16455 16457
+ 112 9561
+ 9532 113
= 16459 16460
spec 16070 9488 16071
spec 16461 16405 16462
subst 16421 16423 16014 16458 16463
refl 16417
law 16465
subst 16420 16416 16014 16464 16466
+ 112 10236
+ 4039 113
= 16468 16469
spec 16070 64 16071
spec 16470 16406 16471
subst 16415 16417 16015 16467 16472
= 16004 113
= 16003 1
+ 1 6960
+ 51 16476
* 16477 16065
+ 5 2517
+ 51 16479
* 16480 16409
= 16481 1
+ 9488 16174
+ 64 16483
+ 16065 16484
+ 9532 16176
+ 4039 16486
+ 16409 16487
= 16488 1
+ 16009 6938
+ 16006 16490
+ 9488 16491
+ 64 16492
+ 5 16493
+ 16031 16027
+ 16028 16495
+ 9532 16496
+ 4039 16497
+ 17 16498
= 16499 1
+ 5 16492
+ 64 16501
+ 17 16497
+ 4039 16503
= 16504 10236
= 16503 1
+ 5 16491
+ 9488 16507
+ 17 16496
+ 9532 16509
= 16510 9561
= 16509 1
+ 5 16490
+ 16006 16513
+ 17 16495
+ 16028 16515
= 16516 16055
+ 17 16062
+ 16031 25
= 16518 16519
spec 15660 16009 15661
spec 16520 6938 16521
refl 16514
law 16523
subst 16517 16513 16404 16522 16524
+ 17 16055
+ 16028 25
= 16526 16527
spec 15660 16006 15661
spec 16528 16490 16529
subst 16512 16514 16405 16525 16530
refl 16508
law 16532
subst 16511 16507 16405 16531 16533
+ 17 9561
+ 9532 25
= 16535 16536
spec 15660 9488 15661
spec 16537 16491 16538
subst 16506 16508 16406 16534 16539
refl 16502
law 16541
subst 16505 16501 16406 16540 16542
+ 17 10236
+ 4039 25
= 16544 16545
spec 15660 64 15661
spec 16546 16492 16547
subst 16500 16502 16407 16543 16548
+ 6938 16484
+ 5 16550
+ 16027 16487
+ 17 16552
= 16553 25
= 16552 1
+ 6938 16483
+ 64 16556
+ 16027 16486
+ 4039 16558
= 16559 10236
= 16558 1
+ 6938 16174
+ 9488 16562
+ 16027 16176
+ 9532 16564
= 16565 9561
= 16564 1
+ 6938 16009
+ 16006 16568
+ 16027 16031
+ 16028 16570
= 16571 16055
spec 16080 16009 16081
refl 16569
law 16574
subst 16572 16568 16490 16573 16575
+ 16027 16055
+ 16028 16078
= 16577 16578
+ 9498 8
+ 9498 1
+ 5 16581
= 16580 16582
all 16583
spec 34 6938 2512
spec 16584 16006 16585
spec 16579 16009 16586
subst 16567 16569 16491 16576 16587
refl 16563
law 16589
subst 16566 16562 16491 16588 16590
+ 16027 9561
+ 9532 16078
= 16592 16593
spec 16584 9488 16585
spec 16594 16174 16595
subst 16561 16563 16492 16591 16596
refl 16557
law 16598
subst 16560 16556 16492 16597 16599
+ 16027 10236
+ 4039 16078
= 16601 16602
spec 16584 64 16585
spec 16603 16483 16604
subst 16555 16557 16493 16600 16605
refl 16551
law 16607
subst 16554 16550 16493 16606 16608
+ 16409 1
+ 17 16078
= 16610 16611
spec 15338 6938 15339
spec 16612 16484 16613
subst 16489 16551 16494 16609 16614
subst 16489 16494 16407 16549 16615
* 51 16065
* 16476 16065
+ 16617 16618
* 51 16409
* 16479 16409
+ 16620 16621
= 16622 1
+ 16065 16618
+ 16409 16621
= 16625 16610
= 16621 1
+ 9488 16009
+ 16360 16628
+ 9532 16031
+ 16362 16630
= 16631 1
+ 16006 16628
+ 64 16633
+ 16028 16630
+ 4039 16635
= 16636 10236
+ 16028 9561
+ 9532 16055
= 16638 16639
+ 16117 1
+ 5 16641
= 16120 16642
all 16643
spec 34 16006 2512
spec 16644 9488 16645
spec 16640 16009 16646
refl 16634
law 16648
subst 16637 16633 16483 16647 16649
spec 16365 16628 16366
subst 16632 16634 16484 16650 16651
* 6960 16065
+ 16370 16653
* 5 16409
* 2517 16409
+ 16655 16656
= 16657 1
+ 16360 16653
+ 16362 16656
= 16660 16363
= 16656 1
* 6960 5
* 6960 6938
+ 16663 16664
* 2517 17
* 2517 16027
+ 16666 16667
= 16668 1
+ 9488 16664
+ 9532 16667
= 16671 9561
= 16667 1
* 112 6938
* 1 16674
* 127 16027
* 5 16676
= 16677 59
= 16676 1
* 314 112
* 274 127
= 16681 4033
refl 16680
law 16683
subst 16682 314 6938 16381 16684
= 1 16681
* 274 1
* 127 696
= 16687 16688
spec 9980 17 9981
spec 16689 112 16690
subst 16686 16680 16674 16691 16684
subst 16679 16680 16229 16685 16692
subst 16679 16229 16008 16242 16693
refl 16675
law 16695
subst 16678 16674 16008 16694 16696
= 3540 4068
spec 85 112 4043
spec 16698 6938 16699
subst 16673 16675 16009 16697 16700
refl 16670
law 16702
subst 16672 16664 16009 16701 16703
+ 1 16667
= 16668 16705
= 16666 1
* 1 148
* 5 146
= 16709 59
spec 16379 5 16380
refl 16708
law 16712
subst 16710 148 9487 16711 16713
spec 16698 5 16699
subst 16707 16708 9488 16714 16715
refl 16665
law 16717
subst 16706 16663 9488 16716 16718
subst 16669 16670 16628 16704 16719
* 2517 25
+ 16666 3540
= 16721 16722
* 2417 8
+ 3885 4078
= 16724 16725
all 16726
spec 74 6960 2512
spec 16727 5 16728
spec 16723 6938 16729
subst 16662 16665 16628 16720 16730
refl 16659
law 16732
subst 16661 16653 16628 16731 16733
+ 1 16656
= 16657 16735
refl 16654
law 16737
subst 16736 16370 16360 16375 16738
subst 16658 16659 16629 16734 16739
* 16479 1
+ 59 3540
= 16741 16742
spec 79 6960 15503
spec 16743 16065 16744
subst 16627 16654 16629 16740 16745
subst 16627 16629 16484 16652 16746
refl 16624
law 16748
subst 16626 16618 16484 16747 16749
+ 1 16621
= 16622 16751
= 16620 1
* 51 6938
+ 456 16754
* 51 16027
+ 8930 16756
= 16757 1
+ 5 16754
+ 17 16756
= 16760 25
spec 56 6938 2512
refl 16759
law 16763
subst 16761 16754 6938 16762 16764
+ 1 16756
= 16757 16766
refl 16755
law 16768
subst 16767 456 5 10300 16769
subst 16758 16759 16065 16765 16770
* 51 25
+ 8930 55
= 16772 16773
spec 10142 5 10143
spec 16774 6938 16775
subst 16753 16755 16065 16771 16776
refl 16619
law 16778
subst 16752 16617 16065 16777 16779
subst 16623 16624 16485 16750 16780
* 16480 1
+ 55 16741
= 16782 16783
spec 8992 16476 8993
spec 16784 16065 16785
subst 16482 16619 16485 16781 16786
subst 16482 16485 16407 16616 16787
* 16477 835
* 16480 275
= 16790 16782
refl 16789
law 16792
subst 16791 835 16065 16385 16793
* 1 275
= 16003 16795
= 655 1
+ 16476 51
+ 16479 51
= 16799 1
+ 51 6960
+ 1 16801
+ 5 231
= 16803 8654
spec 34 1 2512
spec 33 51 16805
spec 16804 6960 16806
+ 6960 51
+ 1 16808
+ 2517 51
+ 5 16810
= 16811 8
+ 2517 1
+ 1 2517
= 16813 16814
spec 15 6960 2512
spec 16815 51 16816
refl 16809
law 16818
subst 16812 16808 16801 16817 16819
+ 16479 1
+ 5 16813
= 16821 16822
spec 22 6960 15379
spec 16823 51 16824
subst 16800 16809 16802 16820 16825
subst 16800 16802 16477 16807 16826
s 16476
= 1 16799
+ 16476 0
s 16830
+ 16479 0
s 16832
= 16833 193
add0 16476
law 16835
refl 16831
law 16837
subst 16834 16830 16476 16836 16838
addS 16476 0
law 16840
subst 16800 16831 16828 16839 16841
refl 16798
law 16843
subst 16829 16798 16828 16842 16844
= 655 193
= 253 1
* 16149 1
* 15565 5
= 16849 1
+ 55 696
+ 456 284
= 16852 1
+ 1 696
+ 5 284
= 16855 8
spec 16379 1 16380
refl 16854
law 16858
subst 16856 696 6960 16857 16859
+ 1 284
= 16852 16861
refl 16851
law 16863
subst 16862 55 1 10676 16864
subst 16853 16854 16476 16860 16865
* 15565 1
+ 55 4067
= 16867 16868
spec 8992 112 8993
spec 16869 1 16870
subst 16850 16851 16476 16866 16871
= 253 64
refl 364
law 16874
subst 16873 268 16149 16353 16875
subst 16847 16848 16476 16872 16876
refl 834
law 16878
subst 16846 364 16476 16877 16879
subst 16797 16828 16798 16845 16880
subst 16797 16798 16477 16827 16881
refl 836
law 16883
subst 16796 834 16477 16882 16884
subst 16475 16789 16478 16794 16885
subst 16475 16478 16407 16788 16886
refl 837
law 16888
subst 16474 836 16407 16887 16889
subst 16005 16408 16015 16473 16890
subst 16005 16015 841 16403 16891
gen 16892
gen 16893
gen 16894
gen 16895
mp 846 16002 16896
intro 16897
imp 349 14799
all 16899
imp 16900 89
all 16901
imp 16902 89
imp 204 16903
all 16904
spec 16904 1 2512
spec 92 1 2512
mp 92 16906 16907
intro 16908
imp 376 14799
all 16910
imp 16911 89
all 16912
imp 16913 89
imp 241 16914
imp 16904 16915
all 16916
imp 1410 824
all 16918
imp 16919 89
all 16920
imp 16921 89
imp 97 16922
ind 16904
* 6 112
s 16925
* 16926 1
* 392 0
s 16928
= 16927 16929
imp 16930 89
all 16931
imp 16932 89
imp 1410 16933
all 16934
spec 16920 0 2512
spec 181 1 2512
imp 97 186
imp 474 16938
all 12394
spec 125 193 2512
spec 16940 0 16941
spec 16939 1 16942
mp 1410 16943 2512
mp 97 16944 4541
mp 180 16937 16945
intro 16946
dne 16947
intro 16948
gen 16949
mp 16935 16936 16950
intro 16951
intro 16952
mp 16923 16924 16953
spec 14738 5 14739
mp 102 16955 14741
mp 241 16956 2512
mp 204 2512 16957
* 14230 17
s 16959
= 14809 16960
imp 16961 89
all 16962
imp 16963 89
imp 6423 16964
all 16965
imp 16966 89
all 16967
imp 16968 89
* 780 5
= 16970 15015
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
all 16975
* 886 5
= 16977 15027
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 313 16984
imp 6219 16985
imp 14228 16986
imp 14221 16987
imp 13802 14278
imp 235 16989
all 16990
* 963 5
s 15053
= 16992 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 241 17000
imp 4666 17001
imp 16991 17002
imp 14274 17003
all 17004
= 231 590
imp 17006 89
all 17007
imp 17008 89
= 59 968
imp 17010 89
all 17011
imp 17012 89
imp 764 17013
imp 235 17014
all 17015
* 996 5
* 13523 1
s 17018
= 17017 17019
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 241 17026
imp 775 17027
imp 17016 17028
imp 17009 17029
all 17030
all 17031
spec 796 112 2512
spec 17032 17 17033
spec 17005 17 17034
spec 16988 5 17035
mp 760 17036 2512
mp 771 17037 2512
spec 92 17 2512
mp 6163 17038 17039
mp 1018 17040 2512
= 7 248
imp 17042 89
all 17043
imp 17044 89
* 15158 17
s 17046
= 15190 17047
imp 17048 89
all 17049
imp 17050 89
imp 17045 17051
all 17052
imp 17053 89
all 17054
imp 17055 89
= 7 554
imp 17057 89
all 17058
imp 17059 89
* 14491 1
* 14522 17
s 17062
= 17061 17063
imp 17064 89
all 17065
imp 17066 89
imp 17060 17067
all 17068
imp 17069 89
all 17070
imp 17071 89
* 127 17047
+ 17073 17
* 15158 17074
s 17075
= 15190 17076
imp 17077 89
all 17078
imp 17079 89
imp 17045 17080
all 17081
* 17 15015
+ 17083 1
spec 17070 17084 2512
* 996 1
= 17086 5
imp 17087 89
all 17088
imp 17089 89
s 15263
* 14863 17091
* 112 17091
+ 17093 5
* 14230 17094
s 17095
= 1 17076
* 15158 1
s 17098
* 127 17099
+ 17100 1
* 15158 17101
s 17102
* 15160 17099
= 17103 17104
* 14522 1
s 17106
* 5 17107
+ 17108 1
* 14522 17109
s 17110
* 14522 5
s 17112
* 17113 17107
= 17111 17114
all 17115
spec 807 14230 2512
spec 17116 112 17117
spec 17105 5 17118
refl 17096
law 17120
subst 17097 17096 17092 17119 17121
imp 3887 89
* 15160 17047
= 15190 17124
imp 17125 89
all 17126
imp 17127 89
* 14522 247
s 17129
= 17086 17130
imp 17131 89
all 17132
imp 17133 89
* 17130 5
= 17086 17135
imp 17136 89
all 17137
imp 17138 89
imp 17134 17139
= 15110 17
imp 17141 89
all 17142
imp 17143 89
= 15110 69
imp 17145 89
all 17146
imp 17147 89
imp 17144 17148
all 17149
* 193 553
s 17151
spec 707 17152 2512
spec 17150 14863 17153
spec 17140 17091 17154
= 17061 17130
imp 17156 89
all 17157
imp 17158 89
imp 15187 17159
spec 17160 1 2512
spec 210 1 2512
spec 209 127 17162
spec 710 1 2512
spec 709 127 17164
mp 17045 17165 2512
mp 5563 17163 17166
mp 17123 17167 2512
mp 283 17161 17168
mp 15194 17155 17169
mp 17128 2512 17170
intro 17171
* 14522 112
s 17173
* 17130 17174
= 17061 17175
imp 17176 89
all 17177
imp 17178 89
subst 4203 1 127 2512 4323
* 554 968
s 17181
* 17182 1
= 17183 5
imp 17184 89
all 17185
imp 17186 89
* 17091 14863
= 1 17124
* 15160 1
* 1 15160
= 17190 17191
spec 66 14863 2512
spec 17192 17091 17193
refl 17092
law 17195
subst 17189 17092 17188 17194 17196
* 13493 1
= 17198 17047
imp 17199 89
all 17200
imp 17201 89
= 17183 17174
imp 17203 89
all 17204
imp 17205 89
* 17174 5
= 17183 17207
imp 17208 89
all 17209
imp 17210 89
imp 17206 17211
* 1118 1001
s 17213
* 17214 1
= 17215 17
imp 17216 89
all 17217
imp 17218 89
= 17215 69
imp 17220 89
all 17221
imp 17222 89
imp 17219 17223
all 17224
spec 707 13464 2512
spec 17225 17091 17226
spec 17212 14863 17227
* 13464 17
= 17229 17091
spec 17200 17 2512
mp 17230 17231 2512
intro 17232
mp 17202 17228 17233
subst 17187 17188 17092 17197 17234
subst 17179 127 1 17180 17235
mp 17128 2512 17236
intro 17237
mp 17123 17172 17238
intro 17239
dne 17240
subst 17090 17092 17096 17122 17241
intro 17242
gen 17243
mp 17082 17085 17244
intro 17245
mp 17072 2512 17246
intro 17247
gen 17248
mp 16973 2512 17249
intro 17250
dne 17251
mp 17056 2512 17252
intro 17253
gen 17254
mp 16976 17041 17255
intro 17256
dne 17257
mp 16969 2512 17258
intro 17259
gen 17260
mp 16902 16958 17261
intro 17262
dne 17263
intro 17264
intro 17265
gen 17266
mp 16917 16954 17267
mp 16905 16909 17268
intro 17269
intro 17270
gen 17271
gen 17272
mp 833 16898 17273
intro 17274
s 148
* 17 17276
+ 17277 5
* 112 17278
s 17279
= 17280 1
* 17 17
* 5 17282
* 1 17283
+ 4049 4039
+ 17284 17285
+ 51 17286
s 314
* 17288 17276
= 1 17289
= 17289 1
+ 51 4039
+ 51 4049
* 17292 17293
+ 51 6938
+ 51 9487
* 17295 17296
= 17297 1
+ 17284 4039
+ 17293 17299
* 5 16008
+ 17301 6938
+ 17296 17302
= 17303 1
+ 4049 17299
+ 51 17305
+ 9487 17302
+ 51 17307
= 17308 231
+ 17301 1
+ 9487 17310
+ 9487 1
+ 17301 17312
= 17311 17313
+ 9531 8
+ 9531 1
+ 5 17316
= 17315 17317
all 17318
spec 34 4049 2512
spec 17319 17284 17320
spec 17314 4039 17321
refl 17306
law 17323
subst 17309 17305 17286 17322 17324
+ 17296 1
+ 51 17312
= 17326 17327
spec 8656 4049 8657
spec 17328 17299 17329
subst 17304 17306 17287 17325 17330
* 51 17293
* 4039 17293
+ 17332 17333
* 51 17296
* 6938 17296
+ 17335 17336
= 17337 1
+ 17293 17333
+ 17296 17336
= 17340 17326
= 17336 1
+ 4039 17284
+ 6938 1
+ 1 6938
= 17344 17345
spec 15 4039 2512
spec 17346 17284 17347
* 4039 4049
+ 16299 17349
* 6938 51
* 6938 9487
+ 17351 17352
= 17353 1
+ 4039 17349
+ 6938 17352
= 17356 17344
= 17352 1
* 1 17282
* 5 17359
* 5 16007
* 17 17361
= 17362 1
* 64 17282
spec 4042 17282 4044
* 59 17282
* 69 16007
* 1 16007
= 17367 17368
refl 17366
law 17370
subst 17369 59 64 4052 17371
= 1 17367
spec 84 17282 4062
subst 17373 17366 17360 17374 17371
subst 17363 17366 17364 17372 17375
subst 17363 17364 17284 17365 17376
* 17 4049
* 5 17378
* 112 9487
* 17 17380
= 17381 70
= 17380 1
* 4049 17
* 9487 1
* 5 696
= 17385 17386
spec 85 17 4043
spec 17387 17 17388
* 70 17
* 148 112
= 17391 6960
spec 6983 1 6984
refl 17390
law 17394
subst 17392 70 4049 17393 17395
= 1 17391
spec 16239 1 16240
spec 4059 17 17398
subst 17397 17390 17378 17399 17395
subst 17383 17390 17384 17396 17400
subst 17383 17384 17359 17389 17401
refl 17379
law 17403
subst 17382 17378 17359 17402 17404
spec 6994 4049 6995
subst 17358 17379 17360 17405 17406
subst 17358 17360 17284 17377 17407
refl 17355
law 17409
subst 17357 17349 17284 17408 17410
+ 1 17352
= 17353 17412
spec 53 4039 2512
refl 17350
law 17415
subst 17413 16299 4039 17414 17416
subst 17354 17355 17343 17411 17417
* 6938 231
+ 17351 6992
= 17419 17420
* 16027 8
* 16027 5
+ 17423 16234
= 17422 17424
all 17425
spec 74 4039 2512
spec 17426 51 17427
spec 17421 4049 17428
subst 17342 17350 17343 17418 17429
subst 17342 17343 17299 17348 17430
refl 17339
law 17432
subst 17341 17333 17299 17431 17433
+ 1 17336
= 17337 17435
= 17335 1
* 51 51
* 51 4049
+ 17438 17439
* 51 9487
+ 17438 17441
= 17442 1
+ 51 17439
+ 51 17441
= 17445 231
spec 56 4049 2512
refl 17444
law 17448
subst 17446 17439 4049 17447 17449
+ 1 17441
= 17442 17451
spec 56 51 2512
refl 17440
law 17454
subst 17452 17438 51 17453 17455
subst 17443 17444 17293 17450 17456
* 51 231
+ 17438 55
= 17458 17459
spec 10142 51 10143
spec 17460 4049 17461
subst 17437 17440 17293 17457 17462
refl 17334
law 17464
subst 17436 17332 17293 17463 17465
subst 17338 17339 17300 17434 17466
* 17295 1
+ 55 6992
= 17468 17469
spec 8992 4039 8993
spec 17470 17293 17471
subst 17298 17334 17300 17467 17472
subst 17298 17300 17287 17331 17473
* 17292 798
* 17295 17276
= 17476 17468
= 17276 1
+ 4049 51
+ 1 9487
= 17312 17480
spec 15 4049 2512
spec 17481 51 17482
s 4049
+ 9487 51
= 1 17485
= 17485 1
+ 4049 0
s 17488
+ 9487 0
s 17490
= 17491 193
add0 4049
law 17493
refl 17489
law 17495
subst 17492 17488 4049 17494 17496
addS 4049 0
law 17498
subst 17487 17489 17484 17497 17499
refl 17479
law 17501
subst 17486 17479 17484 17500 17502
= 17276 193
refl 798
law 17505
subst 17504 70 4049 17393 17506
subst 17478 17484 17479 17503 17507
subst 17478 17479 17293 17483 17508
refl 17475
law 17510
subst 17477 798 17293 17509 17511
* 1 17276
= 17289 17513
= 17288 1
+ 4039 51
spec 17346 51 17347
s 4039
+ 6938 51
= 1 17519
= 17519 1
+ 4039 0
s 17522
+ 6938 0
s 17524
= 17525 193
add0 4039
law 17527
refl 17523
law 17529
subst 17526 17522 4039 17528 17530
addS 4039 0
law 17532
subst 17521 17523 17518 17531 17533
refl 17516
law 17535
subst 17520 17516 17518 17534 17536
= 17288 193
refl 803
law 17539
subst 17538 69 4039 6985 17540
subst 17515 17518 17516 17537 17541
subst 17515 17516 17292 17517 17542
refl 804
law 17544
subst 17514 803 17292 17543 17545
subst 17291 17475 17294 17512 17546
subst 17291 17294 17287 17474 17547
subst 17290 804 17287 17548 17545
+ 17286 51
+ 9487 6938
+ 17301 17551
+ 17552 51
= 17553 1
+ 51 17285
+ 17284 17555
+ 17301 231
+ 51 17310
= 17557 17558
* 17 16030
+ 17560 8
+ 17560 1
+ 5 17562
= 17561 17563
all 17564
spec 34 17284 2512
spec 17565 51 17566
spec 17559 17285 17567
+ 17285 51
+ 17284 17569
+ 17551 51
+ 17301 17571
= 17572 17310
= 17571 1
+ 4049 17292
+ 9487 231
= 17576 17327
spec 17319 51 17320
spec 17577 4039 17578
+ 4049 17516
+ 9487 17519
= 17581 17312
refl 17580
law 17583
subst 17582 17516 17292 17517 17584
+ 17551 1
+ 9487 17344
= 17586 17587
+ 9531 5
+ 17589 1
= 17590 17315
all 17591
spec 23 4049 2512
spec 17592 4039 17593
spec 17588 51 17594
subst 17574 17580 17575 17585 17595
subst 17574 17575 17555 17579 17596
refl 17570
law 17598
subst 17573 17569 17555 17597 17599
+ 17552 1
+ 17301 17586
= 17601 17602
+ 17560 5
+ 17604 1
= 17605 17561
all 17606
spec 23 17284 2512
spec 17607 17285 17608
spec 17603 51 17609
subst 17554 17570 17556 17600 17610
subst 17554 17556 17287 17568 17611
s 17286
= 1 17553
+ 17286 0
s 17615
+ 17552 0
s 17617
= 17618 193
add0 17286
law 17620
refl 17616
law 17622
subst 17619 17615 17286 17621 17623
addS 17286 0
law 17625
subst 17554 17616 17613 17624 17626
refl 17550
law 17628
subst 17614 17550 17613 17627 17629
= 17280 193
= 17279 1
* 1 4039
+ 17633 5
+ 1 17634
* 17 17635
* 5 6938
+ 17637 17
+ 5 17638
* 112 17639
= 17640 1
* 17 17634
+ 70 17642
* 112 17638
+ 148 17644
= 17645 1
+ 4049 17642
+ 9487 17644
= 17648 17312
= 17644 1
* 17 17633
+ 17651 69
* 112 17637
+ 17653 314
= 17654 1
+ 17284 69
+ 17301 314
= 17657 17310
refl 17656
law 17659
subst 17658 69 4039 6985 17660
+ 1 314
= 17654 17662
= 17653 1
* 17 4039
* 1 17665
* 5 16674
= 17667 59
= 16674 1
* 4039 17
spec 6994 17 6995
* 69 17
= 16680 6960
refl 17672
law 17674
subst 17673 69 4039 6985 17675
= 1 16680
* 314 1
* 112 70
= 17678 17679
spec 16239 5 16240
spec 17680 17 17681
subst 17677 17672 17665 17682 17675
subst 17669 17672 17670 17676 17683
subst 17669 17670 17283 17671 17684
refl 17666
law 17686
subst 17668 17665 17283 17685 17687
* 4049 4039
spec 17387 4039 17388
* 70 4039
* 148 6938
= 17692 16006
refl 17691
law 17694
subst 17693 70 4049 17393 17695
= 1 17692
spec 4059 4039 17398
subst 17697 17691 17651 17698 17695
subst 17664 17691 17689 17696 17699
subst 17664 17689 17666 17690 17700
subst 17664 17666 17284 17688 17701
refl 17652
law 17703
subst 17663 17651 17284 17702 17704
subst 17655 17656 17299 17661 17705
+ 17637 1
* 112 17707
+ 17653 696
= 17708 17709
spec 16207 17633 16208
spec 17710 5 17711
subst 17650 17652 17299 17706 17712
refl 17647
law 17714
subst 17649 17642 17299 17713 17715
+ 1 17644
= 17645 17717
refl 17643
law 17719
subst 17718 70 4049 17393 17720
subst 17646 17647 17305 17716 17721
spec 16207 1 16208
spec 10657 17634 17723
subst 17641 17643 17305 17722 17724
subst 17641 17305 17286 17322 17725
= 17279 696
= 17278 1
+ 17634 1
+ 17638 5
= 17730 1
+ 17633 13
+ 17637 8
+ 5 17707
= 17733 17734
* 17 16027
+ 17736 8
+ 17736 1
+ 5 17738
= 17737 17739
all 17740
spec 34 17633 2512
spec 17741 1 17742
spec 17735 5 17743
+ 17633 8
+ 17637 18
= 17746 17707
refl 17745
law 17748
subst 17747 8 13 15618 17749
+ 17638 1
+ 17637 25
= 17751 17752
+ 17736 5
+ 17754 1
= 17755 17737
all 17756
spec 23 17633 2512
spec 17757 5 17758
spec 17753 1 17759
subst 17731 17745 17732 17750 17760
subst 17731 17732 17635 17744 17761
= 17278 13
= 17277 1
* 5 17293
* 17 17296
= 17766 1
+ 5 17633
spec 14772 17633 14773
* 5 4049
+ 6823 17770
* 17 9487
+ 15432 17772
= 17773 1
+ 5 17770
+ 17 17772
= 17776 25
= 17772 1
* 64 17
spec 4042 17 4044
* 69 112
= 17781 6960
refl 3706
law 17783
subst 17782 59 64 4052 17784
= 1 17781
spec 84 17 4062
subst 17786 3706 17770 17787 17784
subst 17778 3706 17779 17785 17788
subst 17778 17779 17633 17780 17789
refl 17775
law 17791
subst 17777 17770 17633 17790 17792
+ 1 17772
= 17773 17794
refl 17771
law 17796
subst 17795 6823 5 15450 17797
subst 17774 17775 17768 17793 17798
spec 15457 4049 15458
subst 17767 17771 17768 17799 17800
subst 17767 17768 17634 17769 17801
= 17277 70
refl 799
law 17804
subst 17803 798 17293 17509 17805
subst 17764 17765 17634 17802 17806
refl 800
law 17808
subst 17763 799 17634 17807 17809
subst 17728 17729 17635 17762 17810
refl 801
law 17812
subst 17727 800 17635 17811 17813
subst 17632 17636 17286 17726 17814
refl 802
law 17816
subst 17631 801 17286 17815 17817
subst 17281 17613 17550 17630 17818
subst 17281 17550 17287 17612 17819
subst 17281 17287 804 17549 17820
gen 17821
gen 17822
gen 17823
mp 808 17275 17824
intro 17825
* 12826 5
* 13464 1
s 17828
= 17827 17829
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
= 58 247
imp 17837 89
all 17838
spec 14227 193 2512
spec 528 1 2512
mp 528 17840 17841
imp 932 186
imp 14091 17843
spec 16940 17 16941
spec 17844 112 17845
+ 193 5
= 17847 17
spec 347 5 2512
+ 6 17
= 17850 1
+ 51 13
+ 168 5
= 1 17853
= 17853 1
+ 51 17
+ 17856 5
= 17857 1
+ 51 18
= 17859 231
refl 8654
law 17861
subst 17860 8 13 15618 17862
+ 17856 1
+ 51 25
= 17864 17865
spec 8656 5 8657
spec 17866 1 17867
subst 17858 8654 17852 17863 17868
= 17853 13
= 168 1
+ 5 51
spec 14772 51 14773
+ 17 51
= 1 17874
= 17874 1
s 6607
s 6609
= 17878 193
refl 17877
law 17880
subst 17879 6607 5 6818 17881
addS 5 0
law 17883
subst 17876 17877 6 17882 17884
refl 17872
law 17886
subst 17875 17872 6 17885 17887
subst 17871 17872 8652 17873 17888
refl 7
law 17890
subst 17870 6 8652 17889 17891
subst 17855 8653 17852 17869 17892
subst 17854 7 17852 17893 17891
+ 231 5
spec 8656 1 8657
spec 8655 5 17896
= 17850 42
= 6 1
+ 1 51
spec 15 1 2512
spec 14 51 17901
= 1 17872
= 17872 1
+ 1 0
s 17905
= 17877 193
add0 1
law 17908
refl 17906
law 17910
subst 17907 17905 1 17909 17911
addS 1 0
law 17913
subst 17904 17906 193 17912 17914
refl 17900
law 17916
subst 17903 17900 193 17915 17917
subst 17899 17900 231 17902 17918
refl 17847
law 17920
subst 17898 193 231 17919 17921
subst 17851 17895 17852 17897 17922
subst 17851 17852 7 17894 17923
subst 17851 7 17 2512 17924
mp 17848 17849 17925
intro 17926
mp 349 17846 17927
mp 1850 17928 2512
mp 313 17842 17929
* 14373 5
s 17198
= 17931 17932
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
* 12826 1
* 12825 12825
* 12825 17941
s 17942
= 17940 17943
imp 17944 89
all 17945
= 231 12825
imp 17947 89
all 17948
imp 17949 89
spec 748 776 2512
= 231 253
imp 17952 89
all 17953
imp 17954 89
imp 235 17955
imp 14961 17956
spec 646 168 2512
spec 17957 247 17958
mp 14957 17959 14992
mp 14274 17960 2512
mp 17950 17951 17961
* 248 968
s 17963
* 17964 5
s 17183
= 17965 17966
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
* 245 17
* 245 14372
* 17974 17975
+ 17976 5
* 14373 17977
= 17978 17932
imp 17979 89
all 17980
imp 17981 89
* 268 12825
* 11510 17983
+ 17984 1
spec 17971 17985 2512
* 12826 17985
* 13464 17984
s 17988
= 17987 17989
spec 17980 17984 2512
= 17978 1
* 12826 17984
+ 17993 17940
* 14373 17976
+ 17995 17931
= 17996 1
+ 17993 17943
* 14372 14372
* 14372 17999
s 18000
+ 17995 18001
= 18002 1
* 885 17984
s 18004
+ 17993 18005
* 13377 17976
s 18007
+ 17995 18008
= 18009 1
+ 12826 885
* 18011 17984
s 18012
+ 14373 13377
* 18014 17976
s 18015
* 1 17976
s 18017
= 18016 18018
= 1 13493
= 13493 1
+ 268 168
* 18022 553
s 18023
+ 245 268
* 18025 590
s 18026
= 18027 1
+ 12825 885
s 18029
= 1 18014
+ 14373 1
+ 14372 1
s 18033
= 18032 18034
spec 11 12825 2512
spec 18035 885 18036
refl 18011
law 18038
subst 18031 18011 18030 18037 18039
= 18027 193
* 18025 1
+ 256 364
= 18042 18043
+ 248 5
* 18045 1
+ 7770 59
= 18046 18047
all 18048
spec 80 268 2512
spec 18049 168 18050
spec 18044 553 18051
refl 18024
law 18053
subst 18041 18023 18029 18052 18054
subst 18028 18030 18011 18040 18055
s 7555
= 13493 18057
s 1539
= 1 18025
addS 268 17
law 18061
refl 18022
law 18063
subst 18060 18022 18059 18062 18064
= 248 193
+ 245 112
= 1 18067
refl 1539
law 18069
subst 18068 1539 127 2512 18070
refl 245
law 18072
subst 18066 127 1539 18071 18073
subst 15586 18059 18022 18065 18074
refl 13464
law 18076
subst 18058 245 18022 18075 18077
subst 18021 18024 18011 18056 18078
subst 18020 13464 18011 18079 18077
refl 18013
law 18081
subst 18019 18011 13464 18080 18082
+ 17993 18004
s 18084
+ 17995 18007
s 18086
= 18087 193
= 1 18015
* 18014 1
* 14373 1
* 13377 1
+ 18091 18092
= 18090 18093
+ 17964 5
* 18095 1
* 17964 1
+ 18097 59
= 18096 18098
all 18099
spec 80 12826 2512
spec 18100 885 18101
spec 18094 17984 18102
refl 18012
law 18104
subst 18089 18012 18084 18103 18105
refl 18085
law 18107
subst 18088 18084 18012 18106 18108
addS 17993 18004
law 18110
subst 18010 18085 18013 18109 18111
subst 18010 18013 17989 18083 18112
+ 17995 193
= 18002 18114
= 1 18007
= 18007 1
* 168 11510
* 553 17983
* 18118 18119
* 590 17975
* 1 18121
= 18122 18000
* 268 17974
= 1 18124
= 18124 1
* 268 475
* 245 12567
= 18128 256
refl 18127
law 18130
subst 18129 475 553 2512 18131
+ 17637 9487
+ 4039 18133
+ 5 18134
= 1 18128
= 18128 1
+ 5 4039
* 16149 18138
* 15565 16010
= 18140 1
+ 18138 18133
+ 16010 1
+ 17 17344
= 18143 18144
spec 15338 4039 15339
spec 18145 18133 18146
* 51 18138
* 112 18138
+ 18148 18149
* 51 16010
* 127 16010
+ 18151 18152
= 18153 1
+ 18138 18149
+ 16010 18152
= 18156 18143
= 18152 1
+ 9487 17637
+ 1 9531
= 17316 18160
spec 15 9487 2512
spec 18161 17637 18162
* 112 4039
+ 148 18164
* 127 6938
+ 146 18166
= 18167 1
+ 9487 18164
+ 9531 18166
= 18170 17316
= 18166 1
* 5 314
* 17 274
= 18174 70
refl 18173
law 18176
subst 18175 314 6938 16381 18177
* 9487 17
* 9531 1
* 17 4067
= 18180 18181
spec 4060 112 4061
spec 18182 17 18183
* 148 17
* 146 112
= 18186 6960
refl 18185
law 18188
subst 18187 148 9487 16711 18189
= 1 18186
* 146 1
* 127 70
= 18192 18193
spec 9980 5 9981
spec 18194 17 18195
subst 18191 18185 18164 18196 18189
subst 18172 18185 18179 18190 18197
subst 18172 18179 18173 18184 18198
subst 18172 18173 17637 18178 18199
refl 18169
law 18201
subst 18171 18164 17637 18200 18202
+ 1 18166
= 18167 18204
refl 18165
law 18206
subst 18205 148 9487 16711 18207
subst 18168 18169 18159 18203 18208
* 127 25
+ 146 4067
= 18210 18211
* 247 8
+ 4069 3884
= 18213 18214
all 18215
spec 74 112 2512
spec 18216 5 18217
spec 18212 4039 18218
subst 18158 18165 18159 18209 18219
subst 18158 18159 18133 18163 18220
refl 18155
law 18222
subst 18157 18149 18133 18221 18223
+ 1 18152
= 18153 18225
= 18151 1
* 51 4039
+ 456 18228
+ 8930 16754
= 18230 1
+ 5 18228
+ 17 16754
= 18233 25
spec 56 4039 2512
refl 18232
law 18236
subst 18234 18228 4039 18235 18237
+ 1 16754
= 18230 18239
refl 18229
law 18241
subst 18240 456 5 10300 18242
subst 18231 18232 18138 18238 18243
spec 16774 4039 16775
subst 18227 18229 18138 18244 18245
refl 18150
law 18247
subst 18226 18148 18138 18246 18248
subst 18154 18155 18142 18224 18249
spec 16869 18138 16870
subst 18141 18150 18142 18250 18251
subst 18141 18142 18135 18147 18252
* 16149 475
* 15565 12567
= 18255 16867
= 12567 1
* 17856 5
* 16149 17
= 18259 1
+ 456 69
+ 8930 314
= 18262 1
+ 5 69
+ 17 314
= 18265 25
refl 18264
law 18267
subst 18266 69 4039 6985 18268
= 18262 17662
refl 18261
law 18271
subst 18270 456 5 10300 18272
subst 18263 18264 18138 18269 18273
= 16848 16851
spec 8992 17 8993
spec 18275 5 18276
subst 18260 18261 18138 18274 18277
= 12567 4049
= 268 1
spec 13918 51 13919
= 1 16336
= 16336 1
= 16340 193
add0 17
law 18285
refl 17878
law 18287
subst 18284 6609 17 18286 18288
addS 17 0
law 18290
subst 18283 17878 168 18289 18291
refl 17874
law 18293
subst 18282 17874 168 18292 18294
subst 18280 17874 17856 18281 18295
refl 475
law 18297
subst 18279 168 17856 18296 18298
subst 18257 18258 18138 18278 18299
refl 18254
law 18301
subst 18256 475 18138 18300 18302
* 1 12567
= 18128 18304
subst 18305 268 16149 16353 18131
subst 18137 18254 18139 18303 18306
subst 18137 18139 18135 18253 18307
subst 18136 18127 18135 18308 18131
+ 5 9487
* 17856 18310
+ 17 9531
* 16149 18312
= 18313 1
+ 4039 17637
+ 18310 18315
+ 6938 17736
+ 18312 18317
= 18318 1
+ 9487 18315
+ 5 18320
+ 9531 18317
+ 17 18322
= 18323 25
= 18322 1
+ 4039 18159
+ 9531 17736
+ 6938 18327
= 18328 17344
refl 18326
law 18330
subst 18329 18159 18133 18163 18331
+ 9531 17344
+ 6938 17316
= 18333 18334
+ 9489 8
+ 9489 1
+ 5 18337
= 18336 18338
all 18339
spec 34 9487 2512
spec 18340 4039 18341
spec 18335 17637 18342
subst 18325 18326 18134 18332 18343
refl 18321
law 18345
subst 18324 18320 18134 18344 18346
+ 18312 1
+ 17 17316
= 18348 18349
spec 15338 9487 15339
spec 18350 18315 18351
subst 18319 18321 18135 18347 18352
* 51 18310
* 17 18310
+ 18354 18355
* 51 18312
* 112 18312
+ 18357 18358
= 18359 1
+ 18310 18355
+ 18312 18358
= 18362 18348
= 18358 1
+ 69 17772
* 112 9531
+ 314 18366
= 18367 1
+ 4039 17772
+ 6938 18366
= 18370 17344
= 18366 1
* 4039 112
spec 6994 112 6995
* 314 127
= 18375 4033
refl 17781
law 18377
subst 18376 69 4039 6985 18378
= 1 18375
spec 17680 112 17681
subst 18380 17781 17772 18381 18378
subst 18372 17781 18373 18379 18382
subst 18372 18373 17637 18374 18383
refl 18369
law 18385
subst 18371 17772 17637 18384 18386
+ 1 18366
= 18367 18388
refl 18365
law 18390
subst 18389 69 4039 6985 18391
subst 18368 18369 18315 18387 18392
* 112 25
+ 314 696
= 18394 18395
spec 16207 5 16208
spec 18396 9487 18397
subst 18364 18365 18315 18393 18398
refl 18361
law 18400
subst 18363 18355 18315 18399 18401
+ 1 18358
= 18359 18403
= 18357 1
+ 456 17441
* 51 9531
+ 8930 18407
= 18408 1
+ 5 17441
+ 17 18407
= 18411 25
spec 56 9487 2512
refl 18410
law 18414
subst 18412 17441 9487 18413 18415
+ 1 18407
= 18408 18417
refl 18406
law 18419
subst 18418 456 5 10300 18420
subst 18409 18410 18310 18416 18421
spec 16774 9487 16775
subst 18405 18406 18310 18422 18423
refl 18356
law 18425
subst 18404 18354 18310 18424 18426
subst 18360 18361 18316 18402 18427
spec 18275 18310 18276
subst 18314 18356 18316 18428 18429
subst 18314 18316 18135 18353 18430
* 17856 11510
* 16149 17974
= 18433 16848
= 17974 1
* 16149 5
* 15565 17
= 18437 1
+ 456 148
+ 8930 146
= 18440 1
+ 5 148
+ 17 146
= 18443 25
refl 18442
law 18445
subst 18444 148 9487 16711 18446
+ 1 146
= 18440 18448
refl 18439
law 18450
subst 18449 456 5 10300 18451
subst 18441 18442 18310 18447 18452
spec 16869 5 16870
subst 18438 18439 18310 18453 18454
= 17974 4049
refl 11510
law 18457
subst 18456 268 16149 16353 18458
subst 18435 18436 18310 18455 18459
refl 18432
law 18461
subst 18434 11510 18310 18460 18462
* 1 17974
= 18124 18464
refl 18118
law 18466
subst 18465 168 17856 18296 18467
subst 18126 18432 18311 18463 18468
subst 18126 18311 18135 18431 18469
subst 18126 18135 18127 18309 18470
subst 18126 18127 12825 18132 18471
subst 18125 18118 12825 18472 18467
* 14372 1
= 18474 18000
= 1 18121
= 18121 1
* 553 268
* 18478 12825
* 590 245
* 18480 14372
* 1 14372
= 18481 18482
spec 7569 268 7570
refl 18479
law 18485
subst 18483 18478 12825 18484 18486
= 1 18481
* 18480 1
* 590 256
= 18489 18490
spec 7599 268 7600
spec 18491 12825 18492
subst 18488 18479 18119 18493 18486
subst 18477 18479 17941 18487 18494
refl 18119
law 18496
subst 18476 18119 17941 18495 18497
refl 17942
law 18499
subst 18475 17941 18119 18498 18500
subst 18123 12825 18118 18473 18501
* 17974 1
* 13377 18503
* 18124 6923
= 18504 18505
* 13423 59
* 253 10513
= 18507 18508
all 18509
* 8905 59
* 598 70
= 18511 18512
all 18513
all 18514
spec 755 168 2512
spec 18515 553 18516
spec 18510 11510 18517
spec 18506 17983 18518
subst 18117 18120 17942 18502 18519
refl 18004
law 18521
subst 18116 18004 17942 18520 18522
refl 17998
law 18524
subst 18115 17942 18004 18523 18525
subst 18003 18006 17989 18113 18526
+ 17995 1
= 17996 18528
refl 17994
law 18530
subst 18529 17940 17943 2512 18531
subst 17997 17998 17989 18527 18532
+ 17976 1
* 14373 18534
+ 17995 18091
= 18535 18536
* 17964 8
+ 17965 18097
= 18538 18539
all 18540
spec 74 12826 2512
spec 18541 17984 18542
spec 18537 1 18543
subst 17992 17994 17989 18533 18544
mp 17990 17991 18545
intro 18546
mp 17982 17986 18547
intro 18548
mp 17973 2512 18549
intro 18550
gen 18551
mp 17946 17962 18552
intro 18553
dne 18554
mp 17939 2512 18555
intro 18556
gen 18557
mp 17839 17930 18558
intro 18559
dne 18560
mp 17836 2512 18561
intro 18562
gen 18563
mp 240 2512 18564
intro 18565
dne 18566
intro 18567
intro 18568
intro 18569
intro 18570
gen 18571
gen 18572
gen 18573
gen 18574
mp 797 17826 18575
intro 18576
* 274 69
= 18578 1
* 112 83
* 112 69
* 127 18581
= 18582 1
* 112 4041
* 146 148
= 1 18585
spec 18194 70 18195
refl 751
law 18588
subst 18586 751 18584 18587 18589
= 18582 4067
= 18581 1
* 17 148
= 1 18593
= 18593 1
= 18593 70
refl 4041
law 18597
subst 18596 70 4049 17393 18598
subst 18595 17770 17633 17790 18599
subst 18594 4041 17633 18600 18598
* 17 64
= 18164 1
* 1 69
= 18173 59
refl 18604
law 18606
subst 18605 69 4039 6985 18607
* 4049 5
spec 17387 5 17388
= 18185 4049
refl 3642
law 18612
subst 18611 70 4049 17393 18613
= 1 18185
spec 4059 5 17398
subst 18615 3642 18602 18616 18613
subst 18603 3642 18609 18614 18617
subst 18603 18609 18604 18610 18618
subst 18603 18604 17633 18608 18619
= 18581 696
refl 83
law 18622
subst 18621 59 64 4052 18623
subst 18592 18602 17633 18620 18624
subst 18592 17633 4041 18601 18625
refl 18580
law 18627
subst 18591 83 4041 18626 18628
subst 18583 18584 751 18590 18629
spec 16689 59 16690
subst 18579 18580 751 18630 18631
gen 18632
gen 18633
gen 18634
gen 18635
mp 756 18577 18636
intro 18637
spec 236 1 2512
mp 235 18639 2512
* 17 17282
s 18641
= 625 18642
imp 18643 89
all 18644
imp 18645 89
s 59
* 6 18647
= 18648 743
spec 18644 18647 2512
s 64
* 193 18651
* 1 1
* 1 18653
s 18654
= 18652 18655
subst 4164 5 193 2512 4200
* 6 5
s 18658
* 13062 18659
= 18660 1
+ 18653 18654
+ 18653 18662
+ 18653 18663
+ 1 18664
+ 1 18665
+ 1 18666
+ 51 18667
+ 51 18668
* 193 193
* 193 18670
s 18671
* 6 6
* 6 18673
s 18674
= 1 18675
= 18675 1
+ 18668 51
+ 741 742
+ 741 18679
+ 741 18680
+ 5 18681
+ 5 18682
+ 5 18683
+ 51 18684
+ 18685 51
= 18686 1
+ 18667 51
+ 51 18688
+ 18684 51
+ 51 18690
= 18691 231
= 18690 1
+ 51 18666
+ 1 18694
spec 16804 18666 16806
+ 18666 51
+ 1 18697
+ 18683 51
+ 5 18699
= 18700 8
= 18699 1
+ 51 18665
+ 1 18703
spec 16804 18665 16806
+ 18665 51
+ 1 18706
+ 18682 51
+ 5 18708
= 18709 8
= 18708 1
+ 51 18664
+ 1 18712
spec 16804 18664 16806
+ 18664 51
+ 1 18715
+ 18681 51
+ 5 18717
= 18718 8
= 18717 1
+ 51 18663
+ 18653 18721
+ 741 231
+ 741 1
+ 51 18724
= 18723 18725
+ 17282 8
+ 17282 1
+ 5 18728
= 18727 18729
all 18730
spec 34 18653 2512
spec 18731 51 18732
spec 18726 18663 18733
+ 18663 51
+ 18653 18735
+ 18680 51
+ 741 18737
= 18738 18724
= 18737 1
+ 51 18662
+ 18653 18741
spec 18726 18662 18733
+ 18662 51
+ 18653 18744
+ 18679 51
+ 741 18746
= 18747 18724
= 18746 1
+ 51 18654
+ 18653 18750
spec 18726 18654 18733
+ 18654 51
+ 18653 18753
+ 742 51
+ 741 18755
= 18756 18724
+ 742 1
+ 1 742
= 18758 18759
spec 15 18654 2512
spec 18760 51 18761
refl 18754
law 18763
subst 18757 18753 18750 18762 18764
+ 18679 1
+ 741 18758
= 18766 18767
+ 17282 5
+ 18769 1
= 18770 18727
all 18771
spec 23 18653 2512
spec 18772 18654 18773
spec 18768 51 18774
subst 18749 18754 18751 18765 18775
subst 18749 18751 18741 18752 18776
refl 18745
law 18778
subst 18748 18744 18741 18777 18779
+ 18680 1
+ 741 18766
= 18781 18782
spec 18772 18662 18773
spec 18783 51 18784
subst 18740 18745 18742 18780 18785
subst 18740 18742 18721 18743 18786
refl 18736
law 18788
subst 18739 18735 18721 18787 18789
+ 18681 1
+ 741 18781
= 18791 18792
spec 18772 18663 18773
spec 18793 51 18794
subst 18720 18736 18722 18790 18795
subst 18720 18722 18712 18734 18796
refl 18716
law 18798
subst 18719 18715 18712 18797 18799
+ 18682 1
+ 5 18791
= 18801 18802
spec 22 18664 15379
spec 18803 51 18804
subst 18711 18716 18713 18800 18805
subst 18711 18713 18703 18714 18806
refl 18707
law 18808
subst 18710 18706 18703 18807 18809
+ 18683 1
+ 5 18801
= 18811 18812
spec 22 18665 15379
spec 18813 51 18814
subst 18702 18707 18704 18810 18815
subst 18702 18704 18694 18705 18816
refl 18698
law 18818
subst 18701 18697 18694 18817 18819
+ 18684 1
+ 5 18811
= 18821 18822
spec 22 18666 15379
spec 18823 51 18824
subst 18693 18698 18695 18820 18825
subst 18693 18695 18668 18696 18826
refl 18689
law 18828
subst 18692 18688 18668 18827 18829
+ 18685 1
+ 51 18821
= 18831 18832
spec 8656 18667 8657
spec 18833 51 18834
subst 18687 18689 18669 18830 18835
s 18668
= 1 18686
+ 18668 0
s 18839
+ 18685 0
s 18841
= 18842 193
add0 18668
law 18844
refl 18840
law 18846
subst 18843 18839 18668 18845 18847
addS 18668 0
law 18849
subst 18687 18840 18837 18848 18850
refl 18678
law 18852
subst 18838 18678 18837 18851 18853
= 18675 193
= 18674 1
+ 1 18653
+ 1 18857
+ 51 18858
* 231 18859
+ 5 741
+ 5 18861
+ 51 18862
* 8652 18863
= 18864 1
+ 1 18663
+ 18859 18866
+ 5 18680
+ 18863 18868
= 18869 1
+ 18858 18866
+ 51 18871
+ 18862 18868
+ 51 18873
= 18874 231
= 18873 1
+ 18857 18866
+ 1 18877
+ 18861 18868
+ 5 18879
= 18880 8
= 18879 1
+ 18653 18866
+ 1 18883
+ 741 18868
+ 5 18885
= 18886 8
+ 741 8
+ 5 18724
= 18888 18889
spec 18731 1 18732
spec 18890 18663 18891
refl 18884
law 18893
subst 18887 18883 18665 18892 18894
+ 18861 1
= 18896 18889
spec 22 18653 15379
spec 18897 18866 18898
subst 18882 18884 18666 18895 18899
refl 18878
law 18901
subst 18881 18877 18666 18900 18902
+ 18862 1
+ 5 18896
= 18904 18905
spec 22 18857 15379
spec 18906 18866 18907
subst 18876 18878 18667 18903 18908
refl 18872
law 18910
subst 18875 18871 18667 18909 18911
+ 18863 1
+ 51 18904
= 18913 18914
spec 8656 18858 8657
spec 18915 18866 18916
subst 18870 18872 18668 18912 18917
* 51 18859
* 1 18859
+ 18919 18920
* 51 18863
* 5 18863
+ 18922 18923
= 18924 1
+ 18859 18920
+ 18863 18923
= 18927 18913
= 18923 1
* 1 18858
+ 52 18930
* 5 18862
+ 6823 18932
= 18933 1
+ 1 18930
+ 5 18932
= 18936 8
= 18932 1
* 1 18857
+ 18653 18939
* 5 18861
+ 741 18941
= 18942 18724
* 5 8
+ 741 59
= 18944 18945
spec 73 1 15478
spec 18946 18653 18947
refl 18940
law 18949
subst 18943 18939 18662 18948 18950
spec 18946 18857 18947
subst 18938 18940 18663 18951 18952
refl 18935
law 18954
subst 18937 18930 18663 18953 18955
+ 1 18932
= 18933 18957
refl 18931
law 18959
subst 18958 52 1 6826 18960
subst 18934 18935 18866 18956 18961
spec 15492 18858 15493
subst 18929 18931 18866 18962 18963
refl 18926
law 18965
subst 18928 18920 18866 18964 18966
+ 1 18923
= 18924 18968
= 18922 1
* 51 18858
+ 17438 18971
* 51 18862
+ 17438 18973
= 18974 1
+ 51 18971
+ 51 18973
= 18977 231
= 18973 1
* 51 18857
+ 55 18980
* 51 18861
+ 456 18982
= 18983 1
+ 1 18980
+ 5 18982
= 18986 8
= 18982 1
* 51 18653
+ 55 18989
* 51 741
+ 456 18991
= 18992 1
+ 1 18989
+ 5 18991
= 18995 8
spec 56 18653 2512
refl 18994
law 18998
subst 18996 18989 18653 18997 18999
+ 1 18991
= 18992 19001
refl 18990
law 19003
subst 19002 55 1 10676 19004
subst 18993 18994 18857 19000 19005
spec 10142 1 10143
spec 10141 18653 19007
subst 18988 18990 18857 19006 19008
refl 18985
law 19010
subst 18987 18980 18857 19009 19011
+ 1 18982
= 18983 19013
refl 18981
law 19015
subst 19014 55 1 10676 19016
subst 18984 18985 18858 19012 19017
spec 10141 18857 19007
subst 18979 18981 18858 19018 19019
refl 18976
law 19021
subst 18978 18971 18858 19020 19022
+ 1 18973
= 18974 19024
refl 18972
law 19026
subst 19025 17438 51 17453 19027
subst 18975 18976 18859 19023 19028
spec 17460 18858 17461
subst 18970 18972 18859 19029 19030
refl 18921
law 19032
subst 18969 18919 18859 19031 19033
subst 18925 18926 18867 18967 19034
spec 8992 1 8993
spec 8991 18859 19036
subst 18865 18921 18867 19035 19037
subst 18865 18867 18668 18918 19038
* 231 18670
* 8652 18673
= 19041 8989
= 18673 1
* 231 231
* 8652 8652
= 19045 1
+ 231 18857
spec 8655 18857 17896
* 1 231
+ 17458 19049
* 51 8652
* 5 8652
+ 19051 19052
= 19053 1
+ 231 19049
+ 8652 19052
= 19056 8653
= 19052 1
+ 52 18653
+ 6823 741
+ 1 741
= 19060 19061
refl 19059
law 19063
subst 19062 52 1 6826 19064
spec 15492 1 15493
subst 19058 19059 18857 19065 19066
refl 19055
law 19068
subst 19057 19049 18857 19067 19069
+ 1 19052
= 19053 19071
= 19051 1
+ 17438 456
= 19074 1
+ 51 55
+ 51 456
= 19077 231
refl 19076
law 19079
subst 19078 55 1 10676 19080
+ 1 456
= 19074 19082
refl 17459
law 19084
subst 19083 17438 51 17453 19085
subst 19075 19076 231 19081 19086
spec 17460 1 17461
subst 19073 17459 231 19087 19088
refl 19050
law 19090
subst 19072 17458 231 19089 19091
subst 19054 19055 19047 19070 19092
spec 8991 231 19036
subst 19046 19050 19047 19093 19094
subst 19046 19047 18859 19048 19095
* 231 193
* 8652 6
= 19098 8989
refl 19097
law 19100
subst 19099 193 231 17919 19101
* 1 6
= 18673 19103
refl 18670
law 19105
subst 19104 193 231 17919 19106
subst 19043 19097 19044 19102 19107
subst 19043 19044 18859 19096 19108
refl 19040
law 19110
subst 19042 18670 18859 19109 19111
* 1 18673
= 18674 19113
refl 18671
law 19115
subst 19114 193 231 17919 19116
subst 18856 19040 18860 19112 19117
subst 18856 18860 18668 19039 19118
refl 18672
law 19120
subst 18855 18671 18668 19119 19121
subst 18677 18837 18678 18854 19122
subst 18677 18678 18669 18836 19123
subst 18676 18672 18669 19124 19121
+ 51 231
+ 51 18857
* 19126 19127
+ 51 8652
+ 51 18861
* 19129 19130
= 19131 1
+ 1 18866
+ 51 19133
+ 19127 19134
+ 5 18868
+ 51 19136
+ 19130 19137
= 19138 1
+ 18857 19134
+ 51 19140
+ 18861 19137
+ 51 19142
= 19143 231
= 19142 1
+ 18653 19134
+ 1 19146
+ 741 19137
+ 5 19148
= 19149 8
= 19148 1
+ 18653 19133
+ 51 19152
+ 741 19136
+ 51 19154
= 19155 231
= 19154 1
spec 18890 18866 18891
subst 19157 18884 18666 18895 19158
refl 19153
law 19160
subst 19156 19152 18666 19159 19161
spec 18726 19133 18733
subst 19151 19153 18694 19162 19163
refl 19147
law 19165
subst 19150 19146 18694 19164 19166
spec 18897 19134 18898
subst 19145 19147 18695 19167 19168
subst 19145 18695 18668 18696 19169
refl 19141
law 19171
subst 19144 19140 18668 19170 19172
+ 19130 1
+ 51 18896
= 19174 19175
spec 8656 18857 8657
spec 19176 19134 19177
subst 19139 19141 18669 19173 19178
* 51 19127
* 231 19127
+ 19180 19181
* 51 19130
* 8652 19130
+ 19183 19184
= 19185 1
+ 19127 19181
+ 19130 19184
= 19188 19174
= 19184 1
+ 1 18662
+ 19127 19191
+ 5 18679
+ 19130 19193
= 19194 1
+ 18857 19191
+ 51 19196
+ 18861 19193
+ 51 19198
= 19199 231
= 19198 1
+ 18653 19191
+ 1 19202
+ 741 19193
+ 5 19204
= 19205 8
spec 18890 18662 18891
refl 19203
law 19208
subst 19206 19202 18866 19207 19209
spec 18897 19191 18898
subst 19201 19203 19133 19210 19211
refl 19197
law 19213
subst 19200 19196 19133 19212 19214
spec 19176 19191 19177
subst 19195 19197 19134 19215 19216
* 1 19127
+ 19180 19218
* 5 19130
+ 19183 19220
= 19221 1
+ 19127 19218
+ 19130 19220
= 19224 19174
= 19220 1
+ 52 18939
+ 6823 18941
= 19228 1
+ 1 18939
+ 5 18941
= 19231 8
refl 19230
law 19233
subst 19232 18939 18662 18948 19234
+ 1 18941
= 19228 19236
refl 19227
law 19238
subst 19237 52 1 6826 19239
subst 19229 19230 19191 19235 19240
spec 15492 18857 15493
subst 19226 19227 19191 19241 19242
refl 19223
law 19244
subst 19225 19218 19191 19243 19245
+ 1 19220
= 19221 19247
= 19183 1
+ 17438 18980
+ 17438 18982
= 19251 1
+ 51 18980
+ 51 18982
= 19254 231
refl 19253
law 19256
subst 19255 18980 18857 19009 19257
= 19251 19013
refl 19250
law 19260
subst 19259 17438 51 17453 19261
subst 19252 19253 19127 19258 19262
spec 17460 18857 17461
subst 19249 19250 19127 19263 19264
refl 19219
law 19266
subst 19248 19180 19127 19265 19267
subst 19222 19223 19192 19246 19268
spec 8991 19127 19036
subst 19190 19219 19192 19269 19270
subst 19190 19192 19134 19217 19271
refl 19187
law 19273
subst 19189 19181 19134 19272 19274
+ 1 19184
= 19185 19276
refl 19182
law 19278
subst 19277 19180 19127 19265 19279
subst 19186 19187 19135 19275 19280
* 19129 1
+ 55 8989
= 19282 19283
spec 8992 231 8993
spec 19284 19127 19285
subst 19132 19182 19135 19281 19286
subst 19132 19135 18669 19179 19287
* 193 1
s 19289
* 19126 19290
* 19129 18659
= 19292 19282
= 18659 1
+ 18857 51
+ 18861 51
= 19296 1
+ 51 18653
+ 1 19298
spec 16804 18653 16806
+ 18653 51
+ 1 19301
+ 741 51
+ 5 19303
= 19304 8
= 18724 19061
spec 15 18653 2512
spec 19306 51 19307
refl 19302
law 19309
subst 19305 19301 19298 19308 19310
spec 18897 51 18898
subst 19297 19302 19299 19311 19312
subst 19297 19299 19127 19300 19313
s 18857
= 1 19296
+ 18857 0
s 19317
+ 18861 0
s 19319
= 19320 193
add0 18857
law 19322
refl 19318
law 19324
subst 19321 19317 18857 19323 19325
addS 18857 0
law 19327
subst 19297 19318 19315 19326 19328
refl 19295
law 19330
subst 19316 19295 19315 19329 19331
= 18659 193
= 18658 1
* 231 1
* 8652 5
= 19336 1
+ 55 18653
+ 456 741
= 19339 19061
refl 19338
law 19341
subst 19340 55 1 10676 19342
spec 8991 1 19036
subst 19337 19338 18857 19343 19344
= 18658 64
refl 19289
law 19347
subst 19346 193 231 17919 19348
subst 19334 19335 18857 19345 19349
refl 19290
law 19351
subst 19333 19289 18857 19350 19352
subst 19294 19315 19295 19332 19353
subst 19294 19295 19127 19314 19354
refl 19291
law 19356
subst 19293 19290 19127 19355 19357
* 1 18659
= 18660 19359
s 193
= 13062 1
+ 231 51
+ 8652 51
= 19364 1
+ 51 17900
+ 51 17872
= 19367 231
refl 19366
law 19369
subst 19368 17900 231 17902 19370
spec 8655 51 17896
subst 19365 19366 19126 19371 19372
s 231
= 1 19364
+ 231 0
s 19376
+ 8652 0
s 19378
= 19379 193
add0 231
law 19381
refl 19377
law 19383
subst 19380 19376 231 19382 19384
addS 231 0
law 19386
subst 19365 19377 19374 19385 19387
refl 19363
law 19389
subst 19375 19363 19374 19388 19390
= 13062 193
refl 19361
law 19393
subst 19392 193 231 17919 19394
subst 19362 19374 19363 19391 19395
subst 19362 19363 19126 19373 19396
* 19361 19290
refl 19398
law 19399
subst 19360 19361 19126 19397 19400
subst 18661 19291 19128 19358 19401
subst 18661 19128 18669 19288 19402
subst 18661 18669 18672 19125 19403
subst 18656 193 5 18657 19404
mp 18649 18650 19405
intro 19406
mp 18646 2512 19407
intro 19408
gen 19409
mp 196 18640 19410
intro 19411
dne 19412
intro 19413
gen 19414
mp 749 18638 19415
intro 19416
imp 5502 726
imp 235 19418
all 19419
imp 19420 730
imp 19421 89
imp 19422 89
imp 235 19423
imp 19424 89
imp 19425 89
all 19426
imp 19427 89
imp 738 19428
all 19429
imp 4508 726
imp 235 19431
all 19432
imp 19433 200
imp 19434 89
imp 19435 89
imp 235 19436
imp 19437 89
imp 19438 89
all 19439
imp 19440 89
ind 738
= 59 168
imp 19443 89
all 19444
imp 19445 89
imp 4508 19446
imp 235 19447
all 19448
imp 102 89
imp 19449 19450
imp 19451 89
imp 19452 89
imp 528 19453
imp 19454 89
spec 19439 193 2512
mp 528 2512 17841
= 231 0
imp 19458 89
all 19459
imp 19460 89
spec 181 0 2512
imp 108 235
imp 639 19463
all 19464
spec 125 51 2512
spec 19465 1 19466
spec 19464 0 19467
mp 235 19468 2512
mp 4508 19469 2512
mp 19461 19462 19470
intro 19471
dne 19472
intro 19473
intro 19474
gen 19475
mp 19449 2512 19476
mp 102 19477 14741
intro 19478
mp 19452 19457 19479
intro 19480
mp 19455 19456 19481
intro 19482
mp 19441 19442 19483
= 8 245
imp 19485 89
all 19486
imp 19487 89
imp 19488 726
imp 235 19489
all 19490
imp 932 89
imp 19491 19492
imp 19493 89
imp 19494 89
imp 235 19495
imp 19496 89
imp 19497 89
all 19498
imp 19499 89
* 5 168
= 231 19501
imp 19502 89
all 19503
imp 19504 89
* 17 268
= 59 19506
imp 19507 89
all 19508
imp 19509 89
imp 5502 19510
imp 235 19511
all 19512
= 113 19501
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
imp 19513 19518
imp 19519 89
imp 19520 89
imp 19505 19521
imp 19522 89
spec 19498 19103 2512
= 231 168
imp 19525 89
all 19526
imp 19527 89
spec 646 1 2512
spec 645 6 19529
mp 235 19530 2512
spec 528 5 2512
mp 19528 19531 19532
mp 19505 2512 19533
= 1 168
imp 19535 89
= 70 112
imp 19537 89
all 19538
imp 19539 89
= 70 148
imp 19541 89
all 19542
imp 19543 89
imp 19540 19544
spec 707 1 2512
spec 706 5 19546
spec 19545 168 19547
imp 764 812
imp 235 19549
spec 19550 1 2512
mp 235 19551 2512
spec 709 17 17164
spec 209 168 17162
mp 5502 19554 2512
mp 19536 19555 2512
mp 376 19553 19556
mp 722 19552 19557
mp 726 19548 19558
mp 19510 2512 19559
intro 19560
= 64 19501
spec 19508 5 2512
= 4049 19506
subst 4203 1 168 2512 4323
* 1 268
= 364 19566
spec 66 168 2512
spec 19567 5 19568
subst 19564 168 1 19565 19569
mp 19562 19563 19570
intro 19571
mp 19510 2512 19572
intro 19573
mp 19536 19561 19574
intro 19575
dne 19576
intro 19577
intro 19578
gen 19579
mp 19513 2512 19580
= 8 19501
imp 19582 89
all 19583
imp 19584 89
spec 13910 1 13911
spec 14906 19103 19586
mp 121 19587 2512
spec 717 1 2512
spec 716 6 19589
mp 19528 19590 19532
mp 19585 19588 19591
mp 19517 19581 19592
intro 19593
mp 19520 19534 19594
intro 19595
mp 19523 19524 19596
intro 19597
intro 19598
mp 121 2512 2512
intro 19600
intro 19601
mp 731 2512 19602
intro 19603
dne 19604
mp 121 19599 19605
intro 19606
mp 729 2512 2512
intro 19608
intro 19609
mp 731 2512 19610
intro 19611
dne 19612
mp 729 19607 19613
intro 19614
mp 732 2512 2512
intro 19616
intro 19617
mp 734 2512 19618
intro 19619
dne 19620
mp 732 19615 19621
intro 19622
mp 734 2512 14069
intro 19624
dne 19625
mp 235 19623 19626
intro 19627
mp 735 19628 2512
mp 19500 2512 19629
intro 19630
gen 19631
mp 737 2512 19632
intro 19633
dne 19634
intro 19635
gen 19636
mp 19430 19484 19637
gen 19638
mp 740 19417 19639
intro 19640
+ 15432 1
= 19642 69
imp 19643 89
all 19644
imp 19645 89
= 25 15432
imp 19647 89
all 19648
imp 19649 89
= 113 16194
imp 19651 89
all 19652
imp 19653 89
+ 16194 1
= 19655 5
imp 19656 89
all 19657
imp 19658 89
imp 19659 121
imp 19654 19660
spec 14907 6823 14908
spec 19661 59 19662
= 5 6823
imp 291 121
spec 110 5 2512
spec 19665 6823 19666
= 1 15432
refl 6823
law 19669
subst 19668 6823 5 15450 19670
mp 19664 19667 19671
mp 19650 19663 19672
= 19655 148
imp 19674 89
all 19675
imp 19676 89
imp 235 19677
imp 6163 19678
= 147 284
imp 19680 89
all 19681
imp 19682 89
imp 108 19683
imp 6219 19684
all 19685
= 2219 112
imp 19687 89
all 19688
imp 19689 89
+ 4092 1
= 19691 148
imp 19692 89
all 19693
imp 19694 89
imp 108 19695
imp 19690 19696
all 19697
all 19698
spec 157 5 2512
spec 19699 5 19700
spec 19686 51 19701
spec 19679 1 19702
mp 6579 19703 14102
mp 235 19704 2512
mp 19646 19673 19705
intro 19706
gen 19707
gen 19708
mp 718 19641 19709
intro 19710
+ 17874 1
= 19712 17872
imp 19713 89
all 19714
imp 19715 89
= 9064 18
imp 19717 89
all 19718
imp 19719 89
imp 19720 14904
all 19721
spec 166 5 2512
spec 19722 1 19723
spec 164 51 19724
= 169 17872
imp 19726 89
all 19727
imp 19728 89
= 19712 168
imp 19730 89
all 19731
imp 19732 89
+ 16336 1
= 19734 268
imp 19735 89
all 19736
imp 19737 89
= 19734 5
imp 19739 89
all 19740
imp 19741 89
imp 12392 19742
imp 19738 19743
+ 15587 1
= 19745 17
imp 19746 89
all 19747
imp 19748 89
= 19745 5
imp 19750 89
all 19751
imp 19752 89
imp 108 19753
imp 19749 19754
all 19755
spec 125 17872 2512
spec 19756 6 19757
spec 19744 17900 19758
= 17872 6
imp 17876 19742
spec 110 17872 2512
spec 19761 6 19762
refl 6
law 19764
subst 19535 6 8652 17889 19765
subst 17876 8652 6 19766 17873
mp 19760 19763 19767
mp 19733 19759 19768
= 7 17872
imp 19770 89
all 19771
imp 19772 89
= 269 168
imp 19774 89
all 19775
imp 19776 89
imp 186 12392
imp 19777 19778
spec 12397 193 12398
spec 19779 17900 19780
mp 173 19781 2512
= 193 17900
imp 17899 186
spec 110 193 2512
spec 19784 17900 19785
subst 17903 17900 231 17902 17917
subst 17899 231 17900 19787 17919
mp 19783 19786 19788
mp 19773 19782 19789
mp 19729 19769 19790
mp 19716 19725 19791
intro 19792
gen 19793
gen 19794
mp 711 19711 19795
intro 19796
= 4067 314
imp 19798 89
all 19799
imp 19800 89
* 112 64
= 19802 69
spec 19799 64 2512
* 127 4039
= 19805 1
* 696 5
* 284 17
= 19808 4049
refl 19807
law 19810
subst 19809 696 17 2512 19811
= 1 19808
spec 9980 1 9981
spec 16238 5 19814
subst 19813 19807 19802 19815 19811
subst 19806 19807 69 19812 19816
mp 19803 19804 19817
intro 19818
mp 19801 2512 19819
intro 19820
gen 19821
mp 699 2512 19822
intro 19823
dne 19824
intro 19825
gen 19826
gen 19827
gen 19828
mp 708 19797 19829
intro 19830
= 51 463
imp 19832 89
all 19833
imp 19834 89
imp 19835 89
imp 461 19836
imp 19837 89
= 51 398
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
imp 396 19843
imp 19844 89
= 51 486
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 484 19850
imp 19851 89
imp 19845 19852
imp 474 19853
all 19854
all 19855
imp 19838 89
imp 19856 19857
imp 19858 89
imp 19859 89
imp 19838 19860
imp 19861 89
imp 19862 89
all 19863
imp 19864 89
spec 693 51 2512
s 17438
= 455 19867
imp 19868 89
all 19869
imp 19870 89
* 1 19867
+ 19872 51
= 51 19873
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
imp 19871 19878
imp 19879 89
* 168 51
s 19881
= 7 19882
imp 19883 89
all 19884
imp 19885 89
* 1 19882
+ 19887 5
= 51 19888
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
imp 19886 19893
imp 19894 89
* 478 51
s 19896
= 477 19897
imp 19898 89
all 19899
imp 19900 89
* 1 19897
+ 19902 475
= 51 19903
imp 19904 89
all 19905
imp 19906 89
imp 19907 89
imp 19901 19908
imp 19909 89
imp 19895 19910
imp 474 19911
all 19912
all 19913
imp 19880 89
imp 19914 19915
imp 19916 89
imp 19917 89
imp 19880 19918
imp 19919 89
spec 19863 51 2512
+ 454 0
= 19922 19867
spec 19869 0 2512
= 19922 1
+ 51 51
= 1 19867
= 19867 1
= 1 19926
= 19926 1
+ 51 0
s 19931
= 19932 193
refl 19932
law 19934
subst 19933 19931 51 6431 19935
addS 51 0
law 19937
subst 19930 19932 454 19936 19938
refl 19926
law 19940
subst 19929 19926 454 19939 19941
= 19867 193
refl 19867
law 19944
subst 19943 17438 51 17453 19945
subst 19928 454 19926 19942 19946
subst 19927 19867 19926 19947 19945
+ 19926 0
add0 19926
law 19950
= 19922 17905
refl 19922
law 19953
subst 19952 454 19926 19942 19954
subst 19925 19949 19926 19951 19955
subst 19925 19926 19867 19948 19956
mp 19923 19924 19957
intro 19958
mp 19871 2512 19959
* 0 19867
+ 19961 51
= 51 19962
spec 19875 0 2512
= 1 19962
= 19962 1
+ 0 51
spec 3 51 2512
= 19962 17900
= 19961 1
* 0 19926
spec 49 19926 2512
= 19961 48
refl 19961
law 19974
subst 19973 19867 19926 19947 19975
subst 19970 19971 0 19972 19976
refl 19962
law 19978
subst 19969 19961 0 19977 19979
subst 19966 19967 51 19968 19980
subst 19965 19962 51 19981 19979
mp 19963 19964 19982
intro 19983
mp 19877 19960 19984
intro 19985
mp 19880 2512 19986
mp 19914 2512 14151
mp 19880 19988 19986
intro 19989
mp 19917 19987 19990
intro 19991
mp 19920 19921 19992
intro 19993
mp 19865 19866 19994
intro 19995
mp 695 19831 19996
intro 19997
imp 589 235
all 19999
imp 682 20000
all 20001
imp 521 235
all 20003
ind 682
spec 528 0 2512
subst 235 51 1 11743 20006
intro 20007
gen 20008
mp 20004 20005 20009
= 5 364
imp 20011 89
imp 1179 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 11729 20017
spec 634 5 2512
spec 20018 1 20019
mp 589 20020 2512
subst 4164 5 625 2512 4200
spec 17957 1 17958
mp 14957 20023 14992
spec 2537 1 2512
mp 624 20025 2512
mp 235 20024 20026
subst 235 625 5 20022 20027
intro 20028
mp 626 2512 2512
intro 20030
intro 20031
mp 628 2512 20032
intro 20033
dne 20034
mp 626 20029 20035
intro 20036
mp 624 2512 2512
intro 20038
intro 20039
mp 628 2512 20040
intro 20041
dne 20042
mp 624 20037 20043
intro 20044
mp 629 20045 2512
mp 639 2512 20046
intro 20047
gen 20048
mp 631 20021 20049
intro 20050
dne 20051
intro 20052
gen 20053
intro 20054
gen 20055
mp 20002 20010 20056
mp 683 19998 20057
intro 20058
+ 17438 1
= 20060 69
imp 20061 89
all 20062
imp 20063 89
= 231 17438
imp 20065 89
all 20066
imp 20067 89
= 20060 5
imp 20069 89
all 20070
imp 20071 89
imp 20072 235
imp 20068 20073
spec 19465 17438 19466
spec 20074 59 20075
= 51 17438
= 51 1
imp 20078 235
spec 110 51 2512
spec 20079 17438 20080
= 1 17438
refl 17438
law 20083
subst 20082 17438 51 17453 20084
mp 20077 20081 20085
mp 20068 20076 20086
= 20060 148
imp 20088 89
all 20089
imp 20090 89
imp 235 20091
imp 309 20092
= 14972 284
imp 20094 89
all 20095
imp 20096 89
imp 108 20097
imp 760 20098
all 20099
spec 14987 5 14988
spec 20100 51 20101
spec 20093 1 20102
mp 639 20103 2512
mp 235 20104 2512
mp 20064 20087 20105
intro 20106
intro 20107
gen 20108
gen 20109
mp 647 20059 20110
intro 20111
imp 11757 89
= 112 256
imp 20114 89
imp 6893 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
s 8905
= 7 20121
imp 20122 89
all 20123
imp 20124 89
* 1 20121
+ 20126 5
= 112 20127
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 20125 20132
imp 20133 89
imp 20134 89
all 20135
imp 12661 89
all 20137
imp 20138 89
all 20139
spec 551 5 2512
spec 20140 1 20141
spec 549 112 20142
= 127 7770
imp 20144 89
imp 2391 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
spec 20148 1 2512
= 127 463
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 461 20156
imp 20157 89
= 553 398
imp 20159 89
all 20160
imp 20161 89
imp 20162 89
imp 396 20163
imp 20164 89
= 553 486
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
imp 484 20170
imp 20171 89
imp 20165 20172
imp 1149 20173
all 20174
all 20175
= 169 1154
imp 20177 89
all 20178
imp 20179 89
+ 1159 17
= 127 20181
imp 20182 89
all 20183
imp 20184 89
imp 20185 89
imp 20180 20186
imp 20187 89
imp 20188 89
imp 20176 20189
imp 20190 89
imp 20191 89
imp 20158 20192
imp 20193 89
imp 20194 89
all 20195
imp 20196 89
spec 6891 17 2512
= 455 12728
imp 20199 89
all 20200
imp 20201 89
+ 12733 51
= 112 20203
imp 20204 89
all 20205
imp 20206 89
imp 20207 89
imp 20202 20208
imp 20209 89
* 478 127
s 20211
= 477 20212
imp 20213 89
all 20214
imp 20215 89
* 1 20212
+ 20217 475
= 247 20218
imp 20219 89
all 20220
imp 20221 89
imp 20222 89
imp 20216 20223
imp 20224 89
imp 1025 20225
imp 594 20226
all 20227
all 20228
imp 20229 20135
imp 20230 89
imp 20231 89
imp 20210 20232
imp 20233 89
spec 20195 5 2512
mp 20210 2512 2512
* 4386 247
s 20237
= 12840 20238
imp 20239 89
all 20240
imp 20241 89
* 1 20238
+ 20243 11510
= 553 20244
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 20242 20249
imp 20250 89
imp 13462 20251
imp 5336 20252
* 478 553
s 20254
= 477 20255
imp 20256 89
all 20257
imp 20258 89
* 1 20255
+ 20260 475
= 590 20261
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
imp 20259 20266
imp 20267 89
imp 899 20268
imp 11836 20269
all 20270
spec 20271 5 2512
spec 20253 1 20272
= 2264 1118
imp 20274 89
all 20275
imp 20276 89
imp 13692 12392
imp 5303 20278
spec 12397 553 12398
spec 20279 554 20280
mp 594 20281 2512
spec 102 553 2512
mp 20277 20282 20283
mp 11675 20273 20284
mp 1025 20285 2512
intro 20286
intro 20287
gen 20288
gen 20289
mp 20229 2512 20290
mp 20134 20291 2512
intro 20292
mp 20231 20236 20293
intro 20294
mp 20234 20235 20295
intro 20296
mp 20197 20198 20297
intro 20298
mp 6893 2512 20299
+ 599 1
* 1726 17
s 20302
= 20301 20303
imp 20304 89
all 20305
imp 20306 89
* 1 20303
+ 20308 598
= 112 20309
imp 20310 89
all 20311
imp 20312 89
imp 20313 89
imp 20307 20314
imp 20315 89
= 246 20303
imp 20317 89
all 20318
imp 20319 89
+ 20308 127
= 112 20321
imp 20322 89
all 20323
imp 20324 89
imp 20325 89
imp 20320 20326
imp 20327 89
* 4815 112
s 20329
= 1082 20330
imp 20331 89
all 20332
imp 20333 89
* 1 20330
+ 20335 247
= 127 20336
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 20334 20341
imp 20342 89
= 7 20330
imp 20344 89
all 20345
imp 20346 89
+ 20335 5
= 127 20348
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
imp 20347 20353
imp 20354 89
imp 20355 6931
imp 20343 20356
* 5190 127
s 20358
= 169 20359
imp 20360 89
all 20361
imp 20362 89
* 1 20359
+ 20364 17
= 247 20365
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 20363 20370
imp 20371 89
= 7 20359
imp 20373 89
all 20374
imp 20375 89
+ 20364 5
= 247 20377
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 20376 20382
imp 20383 89
imp 20384 104
imp 20372 20385
all 20386
imp 13462 104
imp 13450 20388
all 20389
all 20390
= 590 427
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 425 20396
imp 20397 89
= 590 439
imp 20399 89
all 20400
imp 20401 89
imp 20402 89
imp 438 20403
imp 20404 89
imp 20405 104
imp 20398 20406
all 20407
all 20408
all 20409
spec 452 17 2512
spec 20410 5 20411
spec 20391 245 20412
spec 20387 112 20413
spec 20357 256 20414
mp 20328 20415 2512
= 1082 248
imp 20417 89
all 20418
imp 20419 89
= 2544 554
imp 20421 89
all 20422
imp 20423 89
s 8908
= 7 20425
imp 20426 89
all 20427
imp 20428 89
* 1 20425
+ 20430 5
= 127 20431
imp 20432 89
all 20433
imp 20434 89
imp 20435 89
imp 20429 20436
imp 20437 89
+ 1154 1
= 20439 20330
imp 20440 89
all 20441
imp 20442 89
+ 20335 1153
= 127 20444
imp 20445 89
all 20446
imp 20447 89
imp 20448 89
imp 20443 20449
imp 20450 89
imp 20438 20451
imp 20424 20452
imp 11675 20226
all 20454
spec 20455 127 2512
spec 20453 1 20456
spec 92 245 2512
mp 20420 20457 20458
mp 20134 20459 2512
mp 20316 20416 20460
mp 20114 20300 20461
intro 20462
mp 20117 20151 20463
intro 20464
mp 20150 2512 20465
intro 20466
gen 20467
mp 20136 20143 20468
intro 20469
dne 20470
intro 20471
mp 577 2512 2512
intro 20473
intro 20474
mp 579 2512 20475
intro 20476
dne 20477
mp 577 20472 20478
intro 20479
mp 561 2512 2512
intro 20481
intro 20482
mp 579 2512 20483
intro 20484
dne 20485
mp 561 20480 20486
intro 20487
mp 580 2512 2512
intro 20489
intro 20490
mp 582 2512 20491
intro 20492
dne 20493
mp 580 20488 20494
intro 20495
mp 582 2512 13353
intro 20497
dne 20498
mp 470 20496 20499
intro 20500
mp 583 20501 2512
mp 20120 2512 20502
intro 20503
gen 20504
mp 585 2512 20505
intro 20506
dne 20507
mp 20113 2512 20508
intro 20509
gen 20510
mp 588 2512 20511
intro 20512
dne 20513
intro 20514
gen 20515
gen 20516
mp 635 20112 20517
intro 20518
imp 414 89
all 20520
+ 847 5
= 20522 17
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
imp 438 20527
imp 20528 89
imp 20529 89
all 20530
imp 20531 89
* 193 5
spec 540 20533 2512
spec 20532 17 20534
imp 446 89
all 20536
imp 20537 89
spec 20536 1 2512
= 20522 247
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
imp 438 20544
imp 20545 89
imp 20546 446
* 777 1
+ 20548 5
= 20549 553
imp 20550 89
all 20551
imp 20552 89
imp 20553 89
imp 12532 20554
imp 20555 89
imp 20556 12541
all 20557
= 407 590
imp 20559 89
all 20560
imp 20561 89
imp 20562 89
imp 396 20563
imp 20564 89
= 590 398
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 396 20570
imp 20571 89
imp 20565 20572
all 20573
all 20574
spec 545 112 2512
spec 20575 17 20576
spec 20558 5 20577
spec 20547 1 20578
mp 414 20579 2512
mp 405 20539 20580
intro 20581
mp 20538 2512 20582
intro 20583
gen 20584
mp 20521 20535 20585
intro 20586
dne 20587
gen 20588
gen 20589
gen 20590
mp 552 20519 20591
intro 20592
mp 396 2512 2512
intro 20594
intro 20595
mp 413 2512 20596
intro 20597
dne 20598
mp 396 2512 20599
mp 411 2512 2512
intro 20601
intro 20602
mp 413 2512 20603
intro 20604
dne 20605
spec 429 1 2512
+ 14849 17
= 20608 42
= 847 426
spec 66 392 2512
spec 20610 1 20611
refl 407
law 20613
subst 20609 406 397 20612 20614
= 1 20608
subst 20616 407 127 2512 20614
subst 2456 407 398 20615 20617
mp 399 20607 20618
intro 20619
mp 431 2512 20620
intro 20621
gen 20622
mp 410 20606 20623
intro 20624
dne 20625
mp 402 20600 20626
intro 20627
intro 20628
gen 20629
gen 20630
gen 20631
gen 20632
mp 546 20593 20633
intro 20634
= 377 168
imp 20636 89
all 20637
imp 20638 89
imp 20639 89
imp 376 20640
imp 20641 89
imp 20642 89
all 20643
imp 20644 89
imp 539 20645
all 20646
= 7 168
imp 20648 89
all 20649
imp 20650 89
+ 625 5
= 20652 0
imp 20653 89
all 20654
imp 20655 89
imp 20656 89
imp 20651 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
ind 539
+ 58 0
= 20664 0
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
imp 528 20669
imp 20670 89
spec 20660 0 2512
* 193 0
+ 20673 0
= 20674 0
spec 20666 0 2512
* 6 0
+ 20677 0
= 20678 1
mul0 193
law 20680
add0 20673
law 20682
subst 20679 20673 0 20681 20683
mp 20675 20676 20684
intro 20685
mp 20668 19457 20686
intro 20687
mp 20671 20672 20688
intro 20689
mp 20662 20663 20690
+ 256 5
= 20692 268
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
imp 6423 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
mp 533 2512 2512
intro 20703
intro 20704
mp 535 2512 20705
intro 20706
dne 20707
+ 7770 5
= 20709 245
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
imp 17045 20714
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
= 6 268
imp 20720 89
= 5427 245
imp 20722 89
all 20723
imp 20724 89
+ 256 168
= 20726 268
imp 20727 89
all 20728
imp 20729 89
imp 20730 89
imp 20725 20731
imp 20732 89
spec 20717 6 2512
imp 17871 89
imp 20735 5497
imp 12392 20736
spec 210 6 2512
spec 20737 268 20738
mp 14108 20739 2512
mp 20721 20740 2512
mp 20725 2512 20741
+ 364 6
= 20743 168
spec 20728 1 2512
+ 253 168
= 20746 1
s 377
+ 253 17
s 20749
= 20750 193
refl 20748
law 20752
subst 20751 377 17 2512 20753
addS 364 5
law 20755
subst 20747 20748 168 20754 20756
mp 20744 20745 20757
intro 20758
mp 20730 20742 20759
intro 20760
mp 20733 20734 20761
intro 20762
mp 20719 2512 20763
intro 20764
+ 256 0
= 20766 268
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 14961 20771
imp 20772 89
spec 20717 0 2512
spec 528 112 2512
mp 14961 2512 20775
* 268 193
+ 20777 0
= 20778 168
spec 20768 193 2512
* 245 6
+ 20781 0
= 20782 1
+ 364 268
+ 253 245
= 20785 1
+ 64 1
+ 64 168
= 20787 20788
= 1 245
subst 19535 6 268 2512 19765
refl 268
law 20792
subst 20790 268 6 20791 20793
+ 58 6
refl 20795
law 20796
subst 20789 6 268 20794 20797
subst 20786 20743 168 20757 20798
mulS 268 1
law 20800
add0 20777
law 20802
subst 20783 20777 20784 20801 20803
subst 20783 20784 168 20799 20804
mp 20779 20780 20805
intro 20806
mp 20770 20776 20807
intro 20808
mp 20773 20774 20809
intro 20810
mp 20719 2512 20811
intro 20812
mp 20721 20765 20813
intro 20814
dne 20815
mp 20719 2512 20816
intro 20817
gen 20818
mp 532 20708 20819
intro 20820
dne 20821
intro 20822
mp 376 2512 2512
intro 20824
intro 20825
mp 535 2512 20826
intro 20827
dne 20828
mp 376 20823 20829
mp 20702 2512 20830
intro 20831
gen 20832
mp 538 2512 20833
intro 20834
dne 20835
intro 20836
gen 20837
mp 20647 20691 20838
gen 20839
mp 541 20635 20840
intro 20841
imp 97 528
spec 175 0 2512
spec 20843 1 20844
mp 97 20845 4541
gen 20846
mp 529 20842 20847
intro 20848
= 5 51
= 17 51
= 246 12728
imp 20852 89
all 20853
imp 20854 89
+ 12733 127
= 112 20856
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 20855 20861
imp 20862 89
imp 12741 5545
imp 20863 20864
= 169 12691
imp 20866 89
all 20867
imp 20868 89
+ 12696 17
= 127 20870
imp 20871 89
all 20872
imp 20873 89
imp 20874 89
imp 20869 20875
imp 20876 89
= 7 12691
imp 20878 89
all 20879
imp 20880 89
+ 12696 5
= 127 20882
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
imp 20881 20887
imp 20888 89
imp 20889 104
imp 20877 20890
all 20891
= 553 427
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 425 20897
imp 20898 89
= 553 439
imp 20900 89
all 20901
imp 20902 89
imp 20903 89
imp 438 20904
imp 20905 89
imp 20906 104
imp 20899 20907
all 20908
all 20909
all 20910
spec 452 5 2512
spec 20911 1 20912
spec 450 0 20913
spec 20892 17 20914
spec 20865 51 20915
mp 509 20916 2512
mp 470 20917 2512
intro 20918
mp 509 2512 2512
intro 20920
intro 20921
mp 511 2512 20922
intro 20923
dne 20924
mp 509 20919 20925
intro 20926
mp 497 2512 2512
intro 20928
intro 20929
mp 511 2512 20930
intro 20931
dne 20932
mp 497 20927 20933
intro 20934
mp 512 2512 2512
intro 20936
intro 20937
mp 514 2512 20938
intro 20939
dne 20940
mp 512 20935 20941
intro 20942
mp 514 2512 13353
intro 20944
dne 20945
mp 470 20943 20946
intro 20947
mp 515 20948 2512
mp 20851 2512 20949
intro 20950
gen 20951
mp 517 2512 20952
intro 20953
dne 20954
mp 20850 2512 20955
intro 20956
gen 20957
mp 520 2512 20958
intro 20959
dne 20960
intro 20961
gen 20962
mp 524 20849 20963
intro 20964
+ 847 17
= 20966 247
imp 20967 89
all 20968
imp 20969 89
imp 20970 89
imp 425 20971
imp 20972 89
+ 15014 112
= 20974 553
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
imp 14830 20979
imp 20980 89
= 7 14195
imp 20982 89
all 20983
imp 20984 89
+ 15014 5
= 20986 553
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
imp 20985 20991
imp 20992 89
imp 20993 291
imp 20981 20994
+ 15026 17
= 20996 590
imp 20997 89
all 20998
imp 20999 89
imp 21000 89
imp 14234 21001
imp 21002 89
= 7 14230
imp 21004 89
all 21005
imp 21006 89
+ 15026 5
= 21008 590
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
imp 21007 21013
imp 21014 89
imp 21015 104
imp 21003 21016
all 21017
= 365 968
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 363 21023
imp 21024 89
= 377 968
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
imp 376 21030
imp 21031 89
imp 21032 104
imp 21025 21033
all 21034
all 21035
spec 389 127 2512
spec 21036 391 21037
spec 21018 5 21038
spec 20995 1 21039
+ 14200 5
= 553 21041
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
imp 20985 21046
imp 21047 89
imp 21048 20993
+ 15048 5
= 21050 590
imp 21051 89
all 21052
imp 21053 89
imp 21054 89
imp 890 21055
imp 21056 89
imp 899 21057
all 21058
= 968 398
imp 21060 89
all 21061
imp 21062 89
imp 21063 89
imp 396 21064
imp 21065 89
= 407 968
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
imp 396 21071
imp 21072 89
imp 21066 21073
all 21074
all 21075
spec 418 127 2512
spec 21076 112 21077
spec 21059 17 21078
spec 21049 5 21079
mp 434 21080 2512
mp 20973 21040 21081
spec 21049 1 21079
mp 446 21083 2512
mp 20546 21082 21084
intro 21085
intro 21086
gen 21087
gen 21088
gen 21089
gen 21090
gen 21091
mp 453 20965 21092
intro 21093
mp 404 2512 20596
intro 21095
dne 21096
mp 396 2512 21097
spec 20968 1 2512
= 20608 1
subst 21100 398 127 14771 20615
mp 408 21099 21101
intro 21102
mp 20970 2512 21103
intro 21104
gen 21105
mp 401 14764 21106
intro 21107
dne 21108
mp 411 21098 21109
intro 21110
intro 21111
gen 21112
gen 21113
gen 21114
gen 21115
mp 419 21094 21116
intro 21117
imp 258 89
all 21119
= 254 20749
= 11539 13917
imp 21122 6842
spec 11547 17 11548
spec 21123 253 21124
+ 8905 127
= 21126 1
+ 7770 112
+ 8905 112
= 21128 21129
imp 722 291
imp 121 21131
spec 214 5 2512
spec 21132 1 21133
= 269 248
imp 21135 89
all 21136
imp 21137 89
+ 598 112
= 21139 553
+ 7770 127
= 21141 553
imp 21142 204
imp 21140 21143
imp 5062 21144
+ 1153 127
= 21146 590
+ 9231 247
= 21148 590
imp 21149 204
imp 21147 21150
imp 5200 21151
all 21152
= 2544 1083
imp 21154 89
all 21155
imp 21156 89
+ 1119 247
= 21158 968
+ 9146 17
= 21160 968
imp 21161 204
imp 21159 21162
imp 21157 21163
all 21164
all 21165
+ 1084 112
= 21167 1001
* 1083 1
+ 21169 17
= 21170 1001
imp 21171 204
imp 21168 21172
imp 6051 21173
all 21174
all 21175
all 21176
= 254 1074
= 257 1074
imp 21179 204
imp 21178 21180
imp 252 21181
all 21182
all 21183
all 21184
all 21185
spec 266 247 2512
spec 21186 127 21187
spec 21177 17 21188
spec 21166 112 21189
spec 21153 1 21190
spec 21145 5 21191
mp 21138 21192 2512
mp 258 21193 2512
mp 255 21194 2512
mp 108 21134 21195
= 21126 553
= 21128 553
imp 21198 722
imp 21197 21199
imp 5720 21200
+ 1153 247
= 21202 590
+ 9231 127
= 21204 590
imp 21205 204
imp 21203 21206
imp 5849 21207
all 21208
+ 1119 553
= 21210 968
imp 21211 21162
imp 5948 21212
all 21213
all 21214
spec 21177 112 21188
spec 21215 17 21216
spec 21209 5 21217
spec 21201 1 21218
mp 252 21219 2512
mp 255 21220 2512
mp 258 21221 2512
mp 204 21196 21222
subst 4164 5 1 21223 4200
subst 4203 1 5 21224 4323
refl 20749
law 21226
subst 21130 5 1 21225 21227
= 1 21139
refl 257
law 21230
subst 21229 257 247 2512 21231
subst 11433 257 20749 21228 21232
subst 21127 247 20749 21233 2512
mp 21121 21125 21234
mp 5541 2512 21235
intro 21236
gen 21237
mp 21120 2512 21238
intro 21239
dne 21240
mp 37 2512 21241
intro 21242
gen 21243
mp 368 2512 21244
intro 21245
dne 21246
intro 21247
mp 381 2512 2512
intro 21249
intro 21250
mp 383 2512 21251
intro 21252
dne 21253
mp 381 21248 21254
intro 21255
mp 383 2512 20826
intro 21257
dne 21258
mp 376 21256 21259
intro 21260
mp 384 21261 2512
intro 21262
mp 369 2512 2512
intro 21264
intro 21265
mp 371 2512 21266
intro 21267
dne 21268
mp 369 21263 21269
intro 21270
mp 363 2512 2512
intro 21272
intro 21273
mp 371 2512 21274
intro 21275
dne 21276
mp 363 21271 21277
intro 21278
mp 372 21279 2512
intro 21280
intro 21281
gen 21282
gen 21283
gen 21284
gen 21285
mp 390 21118 21286
intro 21287
= 0 17
spec 6854 17 6855
imp 186 235
imp 19528 21291
spec 19465 193 19466
spec 21292 17 21293
mp 528 21294 20846
mp 349 2512 2512
intro 21296
intro 21297
mp 353 2512 21298
intro 21299
dne 21300
mp 349 21295 21301
mp 309 21290 21302
subst 5569 17 0 2512 5571
mp 21289 21303 21304
intro 21305
dne 21306
intro 21307
mp 305 2512 21308
spec 320 1 2512
mp 354 21310 2512
intro 21311
intro 21312
mp 323 21309 21313
intro 21314
intro 21315
gen 21316
gen 21317
gen 21318
gen 21319
mp 359 21288 21320
intro 21321
imp 303 89
mp 323 2512 2512
intro 21324
intro 21325
mp 325 2512 21326
intro 21327
dne 21328
imp 21289 89
spec 4538 17 4539
spec 97 17 2512
mp 11997 21331 21332
subst 191 0 17 2512 4544
mp 303 2512 21334
intro 21335
mp 21330 21333 21336
mp 309 21329 21337
= 147 247
imp 21339 89
imp 283 21340
imp 21341 89
imp 21342 89
all 21343
imp 21344 89
imp 760 21345
imp 21346 89
imp 2459 21347
mp 21346 2512 2512
intro 21349
intro 21350
mp 21348 2512 21351
intro 21352
dne 21353
= 0 112
imp 21355 89
spec 4538 112 4539
spec 97 112 2512
mp 12034 21357 21358
subst 191 0 112 2512 4544
mp 2229 2512 21360
intro 21361
mp 21356 21359 21362
mp 760 21354 21363
imp 5541 187
+ 274 5
= 21366 247
imp 21367 89
imp 884 21368
imp 21369 89
= 269 553
imp 21371 89
all 21372
imp 21373 89
+ 3538 17
= 21375 553
imp 21376 89
imp 21374 21377
imp 21378 89
+ 9984 1
= 21380 553
imp 21381 89
imp 15187 21382
imp 21383 89
imp 6842 292
imp 21385 89
imp 21384 21386
imp 21379 21387
= 246 590
imp 21389 89
all 21390
imp 21391 89
+ 10381 112
= 21393 590
imp 21394 89
imp 21392 21395
imp 21396 89
= 7 590
imp 21398 89
all 21399
imp 21400 89
+ 4115 1
= 21402 590
imp 21403 89
imp 21401 21404
imp 21405 89
imp 11545 5546
imp 21407 89
imp 21406 21408
imp 21397 21409
all 21410
+ 10383 17
= 21412 968
imp 21413 89
imp 5303 21414
imp 21415 89
= 7 968
imp 21417 89
all 21418
imp 21419 89
+ 6970 1
= 21421 968
imp 21422 89
imp 21420 21423
imp 21424 89
= 553 5
imp 21426 292
imp 21427 89
imp 21425 21428
imp 21416 21429
all 21430
all 21431
* 968 112
+ 21433 17
= 21434 1001
imp 21435 89
imp 12824 21436
imp 21437 89
= 7 1001
imp 21439 89
all 21440
imp 21441 89
+ 7595 1
= 21443 1001
imp 21444 89
imp 21442 21445
imp 21446 89
imp 21447 294
imp 21438 21448
all 21449
all 21450
all 21451
= 275 1074
imp 21453 89
imp 273 21454
imp 21455 89
= 285 1074
imp 21457 89
imp 283 21458
imp 21459 89
imp 21460 294
imp 21456 21461
all 21462
all 21463
all 21464
all 21465
spec 301 247 2512
spec 21466 127 21467
spec 21452 112 21468
spec 21432 5 21469
spec 21411 17 21470
spec 21388 1 21471
mp 21370 21472 2512
mp 21342 21473 2512
mp 5541 2512 2512
intro 21475
intro 21476
mp 21365 21474 21477
intro 21478
dne 21479
intro 21480
mp 21339 2512 2512
intro 21482
intro 21483
mp 21341 2512 21484
intro 21485
dne 21486
mp 21339 21481 21487
intro 21488
mp 283 2512 2512
intro 21490
intro 21491
mp 21341 2512 21492
intro 21493
dne 21494
mp 283 21489 21495
intro 21496
mp 21342 21497 2512
mp 5541 2512 21498
intro 21499
gen 21500
mp 21344 21364 21501
intro 21502
dne 21503
intro 21504
mp 316 2512 2512
intro 21506
intro 21507
mp 318 2512 21508
intro 21509
dne 21510
mp 316 21505 21511
intro 21512
mp 313 2512 2512
intro 21514
intro 21515
mp 318 2512 21516
intro 21517
dne 21518
mp 313 21513 21519
intro 21520
mp 319 21521 2512
mp 37 2512 21522
intro 21523
gen 21524
mp 321 21338 21525
intro 21526
dne 21527
mp 104 2512 21528
intro 21529
mp 327 2512 2512
intro 21531
intro 21532
mp 338 2512 21533
intro 21534
dne 21535
mp 303 21536 2512
subst 4203 1 0 21537 4323
mp 305 2512 2512
intro 21539
intro 21540
mp 325 2512 21541
intro 21542
dne 21543
mp 303 21544 2512
subst 291 0 1 21538 21545
mp 104 2512 21546
intro 21547
mp 21323 21530 21548
intro 21549
dne 21550
intro 21551
intro 21552
gen 21553
gen 21554
gen 21555
gen 21556
mp 345 21322 21557
intro 21558
= 247 193
imp 21560 89
all 21561
spec 236 127 2512
imp 5550 235
imp 14961 21564
spec 19465 168 19466
spec 21565 127 21566
spec 20843 17 20844
mp 11997 21568 21332
mp 14957 21567 21569
mp 273 2512 2512
intro 21571
intro 21572
mp 278 2512 21573
intro 21574
dne 21575
mp 273 21570 21576
mp 14221 21563 21577
= 127 17
imp 290 89
imp 21579 21580
imp 21581 89
= 246 6
imp 21583 89
all 21584
imp 21585 89
* 193 127
+ 21587 112
= 21588 553
imp 21589 89
imp 21586 21590
imp 21591 89
* 193 17
+ 21593 5
= 21594 553
imp 21595 89
imp 173 21596
imp 21597 89
imp 13802 2456
imp 13667 21599
spec 214 127 2512
spec 21600 17 21601
+ 16925 17
= 21603 590
+ 58 127
= 21605 590
imp 21606 764
imp 21604 21607
imp 19777 21608
+ 475 112
= 21610 968
+ 625 247
= 21612 968
imp 21613 204
imp 21611 21614
imp 1986 21615
all 21616
+ 11510 127
= 21618 1001
= 365 1001
imp 21620 204
imp 21619 21621
imp 1655 21622
all 21623
all 21624
= 254 1215
= 257 1215
imp 21627 204
imp 21626 21628
imp 252 21629
all 21630
all 21631
all 21632
all 21633
spec 266 553 2512
spec 21634 1 21635
spec 21185 5 21636
spec 21625 112 21637
spec 21617 17 21638
spec 21609 127 21639
mp 173 21640 2512
mp 21595 21641 2512
mp 21589 21642 2512
mp 19690 21602 21643
= 1082 168
imp 21645 89
all 21646
imp 21647 89
+ 14791 127
= 21649 590
+ 58 17
= 21651 590
imp 21652 13802
imp 21650 21653
imp 21648 21654
= 2544 268
imp 21656 89
all 21657
imp 21658 89
+ 475 247
= 21660 968
+ 625 112
= 21662 968
imp 21663 204
imp 21661 21664
imp 21659 21665
all 21666
= 1277 245
imp 21668 89
all 21669
imp 21670 89
+ 11510 553
= 21672 1001
imp 21673 21621
imp 21671 21674
all 21675
all 21676
spec 21185 112 21636
spec 21677 5 21678
spec 21667 127 21679
spec 21655 17 21680
mp 21586 21681 2512
mp 21589 21682 2512
mp 21595 21683 2512
mp 4966 21644 21684
mp 21579 2512 21685
+ 21587 5
= 21588 21687
= 11539 42
imp 21689 21579
spec 11547 5 11548
spec 21690 21587 21691
= 21649 1
= 21603 21651
subst 11449 127 17 21685 11563
refl 21594
law 21696
subst 21694 17 127 21695 21697
= 1 21603
subst 21699 21594 553 2512 21697
subst 11368 21594 21687 21698 21700
subst 21693 553 21687 21701 2512
mp 21688 21692 21702
mp 290 21686 21703
intro 21704
intro 21705
mp 21595 2512 2512
intro 21707
intro 21708
mp 21597 2512 21709
intro 21710
dne 21711
mp 21595 21706 21712
intro 21713
mp 173 2512 2512
intro 21715
intro 21716
mp 21597 2512 21717
intro 21718
dne 21719
mp 173 21714 21720
intro 21721
+ 6960 17
= 21723 590
imp 21724 89
imp 12392 21725
imp 21726 89
subst 21727 247 193 2512 2512
mp 21598 21722 21728
intro 21729
mp 21589 2512 2512
intro 21731
intro 21732
mp 21591 2512 21733
intro 21734
dne 21735
mp 21589 21730 21736
intro 21737
mp 21586 2512 2512
intro 21739
intro 21740
mp 21591 2512 21741
intro 21742
dne 21743
mp 21586 21738 21744
intro 21745
+ 4047 127
= 21747 590
imp 21748 89
imp 5558 21749
imp 21750 89
subst 21751 247 193 2512 2512
mp 21592 21746 21752
mp 21582 2512 21753
intro 21754
gen 21755
mp 21562 21578 21756
intro 21757
dne 21758
intro 21759
intro 21760
gen 21761
gen 21762
gen 21763
gen 21764
gen 21765
gen 21766
mp 302 21559 21767
intro 21768
s 21126
+ 21770 1
= 21771 21126
imp 21772 89
all 21773
imp 21774 89
spec 181 254 2512
+ 21139 1
= 21777 21126
imp 21778 89
all 21779
imp 21780 89
= 21771 21139
imp 21782 89
all 21783
imp 21784 89
+ 8908 247
s 21786
+ 21787 1
+ 8904 127
= 21788 21789
imp 21790 89
all 21791
imp 21792 89
+ 21789 1
= 21794 5
imp 21795 89
all 21796
imp 21797 89
= 21788 5
imp 21799 89
all 21800
imp 21801 89
imp 21798 21802
imp 21793 21803
* 1118 127
+ 21805 553
s 21806
+ 21807 1
= 21808 17
imp 21809 89
all 21810
imp 21811 89
= 21808 5
imp 21813 89
all 21814
imp 21815 89
imp 108 21816
imp 21812 21817
all 21818
s 254
spec 125 21820 2512
spec 21819 257 21821
spec 21804 254 21822
+ 8905 248
+ 21824 1
= 21825 21139
imp 21826 89
all 21827
imp 21828 89
= 21771 21824
imp 21830 89
all 21831
imp 21832 89
+ 8908 554
= 21788 21834
imp 21835 89
all 21836
imp 21837 89
+ 21834 1
= 21839 5
imp 21840 89
all 21841
imp 21842 89
imp 21843 21802
imp 21838 21844
spec 21819 20785 21821
spec 21845 257 21846
+ 8905 245
+ 21848 1
= 21849 21824
imp 21850 89
all 21851
imp 21852 89
= 21771 21848
imp 21854 89
all 21855
imp 21856 89
+ 8908 248
= 21788 21858
imp 21859 89
all 21860
imp 21861 89
+ 21858 1
= 21863 5
imp 21864 89
all 21865
imp 21866 89
imp 21867 21802
imp 21862 21868
+ 253 268
spec 21819 21870 21821
spec 21869 20785 21871
= 21820 21870
= 21770 1
imp 21874 21802
spec 110 21820 2512
spec 21875 21870 21876
= 1 21848
addS 253 112
law 21879
refl 21870
law 21881
subst 21878 21870 21820 21880 21882
mp 21873 21877 21883
mp 21857 21872 21884
+ 8905 1
= 21886 8905
imp 21887 89
all 21888
imp 21889 89
+ 8908 1
= 21891 8908
imp 21892 89
all 21893
imp 21894 89
+ 8908 5
= 21863 21896
imp 21897 89
all 21898
imp 21899 89
imp 5558 21900
imp 21895 21901
+ 21805 1
= 21903 21805
imp 21904 89
all 21905
imp 21906 89
+ 21805 17
+ 21908 1
+ 21805 5
= 21909 21910
imp 21911 89
all 21912
imp 21913 89
imp 108 21914
imp 21907 21915
all 21916
+ 13215 1
= 21918 112
imp 21919 89
all 21920
imp 21921 89
+ 13215 17
+ 21923 1
= 21924 135
imp 21925 89
all 21926
imp 21927 89
imp 108 21928
imp 21922 21929
all 21930
all 21931
spec 144 253 2512
spec 21932 253 21933
spec 21917 268 21934
spec 21902 245 21935
spec 92 253 2512
mp 21890 21936 21937
mp 252 21938 2512
mp 21853 21885 21939
mp 21833 21847 21940
+ 598 1
= 21942 21139
imp 21943 89
all 21944
imp 21945 89
= 21825 598
imp 21947 89
all 21948
imp 21949 89
= 21839 8904
imp 21951 89
all 21952
imp 21953 89
+ 8904 1
= 21955 5
imp 21956 89
all 21957
imp 21958 89
imp 21959 21843
imp 21954 21960
+ 21805 1118
+ 21962 1
= 21963 17
imp 21964 89
all 21965
imp 21966 89
= 21963 5
imp 21968 89
all 21969
imp 21970 89
imp 108 21971
imp 21967 21972
all 21973
spec 125 20785 2512
spec 21974 256 21975
spec 21961 257 21976
* 248 168
+ 21978 1
= 21979 598
imp 21980 89
all 21981
imp 21982 89
= 21825 21978
imp 21984 89
all 21985
imp 21986 89
* 554 268
= 21839 21988
imp 21989 89
all 21990
imp 21991 89
+ 21988 1
= 21993 5
imp 21994 89
all 21995
imp 21996 89
imp 21997 21843
imp 21992 21998
spec 21974 20781 21975
spec 21999 256 22000
= 20785 20781
= 21824 1
imp 22003 21843
spec 110 20785 2512
spec 22004 20781 22005
= 1 21978
mulS 245 5
law 22008
refl 20781
law 22010
subst 22007 20781 20785 22009 22011
mp 22002 22006 22012
mp 21987 22001 22013
= 21993 1153
imp 22015 89
all 22016
imp 22017 89
imp 12392 22018
imp 20424 22019
= 1277 1118
imp 22021 89
all 22022
imp 22023 89
+ 7773 1
= 22025 1119
imp 22026 89
all 22027
imp 22028 89
imp 108 22029
imp 22024 22030
all 22031
* 1083 17
+ 22033 1
= 22034 148
imp 22035 89
all 22036
imp 22037 89
imp 108 22038
imp 5267 22039
all 22040
all 22041
spec 157 245 2512
spec 22042 245 22043
spec 22032 6 22044
spec 22020 1 22045
mp 20420 22046 20458
mp 186 22047 2512
mp 21983 22014 22048
mp 21950 21977 22049
= 257 257
spec 21944 17 2512
mp 22051 22052 21231
intro 22053
mp 21946 22050 22054
mp 21829 21941 22055
mp 21785 21823 22056
= 257 254
= 21139 1
imp 22059 21798
spec 110 257 2512
spec 22060 254 22061
= 1 21126
refl 254
law 22064
subst 22063 254 247 2512 22065
subst 22059 247 254 22066 2512
mp 22058 22062 22067
mp 21781 22057 22068
mp 21775 21776 22069
intro 22070
mp 186 22071 11946
intro 22072
dne 22073
intro 22074
intro 22075
intro 22076
gen 22077
gen 22078
gen 22079
gen 22080
gen 22081
gen 22082
mp 267 21769 22083
intro 22084
imp 4203 89
spec 209 5 17162
imp 730 722
spec 206 5 2512
spec 22088 1 22089
mp 200 22090 2512
mp 204 22087 22091
spec 19665 1 19666
subst 4203 1 5 2512 4323
mp 104 22093 22094
mp 108 2512 22095
intro 22096
mp 22086 22092 22097
intro 22098
gen 22099
gen 22100
mp 244 22085 22101
intro 22102
spec 6854 1 6855
mp 235 22104 2512
mp 4535 22105 4577
intro 22106
mp 192 4589 22107
intro 22108
gen 22109
mp 237 22103 22110
intro 22111
imp 117 89
= 221 220
* 112 193
= 220 22115
imp 22116 5543
imp 1850 22117
= 22115 221
imp 22119 290
imp 14904 22120
all 22121
spec 226 5 2512
spec 22122 17 22123
spec 22118 1 22124
imp 19492 764
spec 206 17 2512
spec 22126 5 22127
mp 22113 22128 2512
mp 775 22125 22129
* 112 6
= 1 22131
refl 220
law 22133
subst 22132 220 221 2512 22134
mp 22114 22130 22135
subst 4164 5 17 22136 4200
mp 37 2512 22137
intro 22138
= 22115 220
imp 22140 5541
imp 132 22141
* 127 193
= 22143 221
= 127 5
imp 22144 22145
imp 13907 22146
all 22147
spec 226 17 2512
spec 22148 5 22149
spec 22142 1 22150
mp 117 22151 2512
mp 222 22152 2512
mp 37 2512 22153
intro 22154
mp 22113 22139 22155
intro 22156
dne 22157
intro 22158
gen 22159
gen 22160
gen 22161
mp 230 22112 22162
intro 22163
= 19103 0
= 127 128
= 1 6650
refl 6617
law 22168
subst 22167 6617 112 16343 22169
subst 22166 0 1 4577 22170
subst 6931 113 17 2512 22171
intro 22172
= 20787 0
= 10236 0
imp 22175 191
spec 218 64 2512
spec 22176 1 22177
+ 4039 5
= 22179 1
= 1 19501
mulS 1 5
law 22182
refl 19103
law 22184
subst 22181 19103 20787 22183 22185
subst 22180 19103 0 2512 22186
mp 22174 22178 22187
mp 191 22173 22188
intro 22189
+ 22131 19103
+ 22131 0
= 22191 22192
+ 1 19501
= 22194 17905
= 19501 0
imp 22195 22196
+ 1 19506
= 22198 13
= 19506 5
imp 22199 22200
all 22201
spec 46 19103 2512
spec 22202 0 22203
spec 22197 22131 22204
* 127 168
+ 22206 19501
= 22207 1
* 113 6
* 9063 168
= 22210 1
* 17 6
* 112 168
= 22213 1
+ 22206 0
= 1 22215
add0 22131
law 22217
refl 22192
law 22219
subst 22216 22192 22131 22218 22220
= 1 22206
refl 22131
law 22223
subst 22222 22131 22212 2512 22224
subst 22214 22131 22192 22221 22225
* 1 168
= 22210 22227
refl 22209
law 22229
subst 22228 113 17 2512 22230
subst 22211 22212 22192 22226 22231
+ 9487 112
+ 64 22233
+ 1 22234
= 1 22210
* 13917 8652
+ 5 127
* 22238 17856
= 22239 1
+ 1 64
+ 22241 22233
+ 18138 1
+ 5 10236
= 22243 22244
spec 22 64 15379
spec 22245 22233 22246
* 1 8652
* 112 8652
+ 22248 22249
* 5 17856
* 127 17856
+ 22251 22252
= 22253 1
+ 22241 22249
+ 18138 22252
= 22256 22243
= 22252 1
+ 112 9487
spec 15805 9487 15806
+ 16194 148
* 127 51
+ 22262 146
= 22263 1
+ 112 148
+ 127 146
= 22266 128
refl 22265
law 22268
subst 22267 148 9487 16711 22269
= 22263 18448
spec 53 112 2512
refl 22261
law 22273
subst 22271 16194 112 22272 22274
subst 22264 22265 22259 22270 22275
* 127 231
+ 22262 4067
= 22277 22278
spec 18216 51 18217
spec 22279 5 22280
subst 22258 22261 22259 22276 22281
subst 22258 22259 22233 22260 22282
refl 22255
law 22284
subst 22257 22249 22233 22283 22285
+ 1 22252
= 22253 22287
= 22251 1
+ 52 64
+ 6823 4039
+ 1 4039
= 22291 22292
refl 22290
law 22294
subst 22293 52 1 6826 22295
spec 15492 5 15493
subst 22289 22290 22241 22296 22297
refl 22250
law 22299
subst 22288 22248 22241 22298 22300
subst 22254 22255 22242 22286 22301
* 22238 1
+ 59 4067
= 22303 22304
spec 79 112 15503
spec 22305 8652 22306
subst 22240 22250 22242 22302 22307
subst 22240 22242 22235 22247 22308
* 13917 6
* 22238 168
= 22311 22303
refl 22310
law 22313
subst 22312 6 8652 17889 22314
spec 15805 1 15806
subst 22228 113 13917 22316 22230
subst 22211 22310 22237 22315 22317
subst 22211 22237 22235 22309 22318
subst 22236 22209 22235 22319 22230
+ 22233 22241
+ 9531 127
+ 22322 18138
= 22323 1
+ 64 112
+ 1 22325
+ 9487 22326
+ 4039 127
+ 5 22328
+ 9531 22329
= 22330 1
+ 9487 22325
+ 1 22332
+ 9531 22328
+ 5 22334
= 22335 8
+ 9531 10236
+ 4039 17316
= 22337 22338
spec 18340 64 18341
spec 22339 112 22340
refl 22333
law 22342
subst 22336 22332 22234 22341 22343
spec 18340 1 18341
spec 17318 22325 22345
subst 22331 22333 22235 22344 22346
+ 112 22241
+ 9487 22348
+ 127 18138
+ 9531 22350
= 22351 17316
= 22350 1
+ 112 64
+ 1 22354
+ 127 4039
+ 5 22356
= 22357 8
spec 15805 64 15806
refl 22355
law 22360
subst 22358 22354 22325 22359 22361
spec 15826 64 15827
subst 22353 22355 22326 22362 22363
refl 22349
law 22365
subst 22352 22348 22326 22364 22366
+ 22322 1
+ 9531 128
= 22368 22369
+ 9489 5
+ 22371 1
= 22372 18336
all 22373
spec 23 9487 2512
spec 22374 112 22375
spec 22370 22241 22376
subst 22324 22349 22327 22367 22377
subst 22324 22327 22235 22347 22378
+ 22233 19103
+ 22322 19501
= 22381 22368
= 19501 1
= 19501 59
subst 22384 6 8652 17889 22185
subst 22383 22248 22241 22298 22385
refl 22380
law 22387
subst 22382 19103 22241 22386 22388
= 22207 22194
= 22206 1
= 22206 4067
subst 22392 6 8652 17889 22224
subst 22391 22249 22233 22283 22393
refl 22191
law 22395
subst 22390 22131 22233 22394 22396
subst 22208 22380 22321 22389 22397
subst 22208 22321 22235 22379 22398
subst 22208 22235 22209 22320 22399
subst 22208 22209 22192 22232 22400
mp 22193 22205 22401
mp 22165 22190 22402
mp 5541 2512 22403
intro 22404
gen 22405
mp 116 2512 22406
intro 22407
dne 22408
intro 22409
intro 22410
gen 22411
gen 22412
gen 22413
mp 227 22164 22414
intro 22415
+ 5 193
= 22417 0
= 193 0
imp 22418 22419
imp 217 22420
all 22421
= 17905 0
imp 22423 1070
ind 217
mp 22424 22425 12386
= 9 0
nz 8
law 22428
s 18
= 22430 1
+ 17 6
= 1 22432
addS 5 1
law 22434
refl 22417
law 22436
subst 22433 22417 9 22435 22437
subst 22431 22417 0 2512 22438
mp 22427 22429 22439
intro 22440
dne 22441
intro 22442
intro 22443
gen 22444
mp 22422 22426 22445
gen 22446
mp 219 22416 22447
intro 22448
spec 13043 1 13044
mp 108 22450 2512
mp 187 22451 2512
mp 186 12400 22452
mp 204 22453 2512
mp 6574 12388 22454
intro 22455
dne 22456
intro 22457
intro 22458
gen 22459
gen 22460
mp 215 22449 22461
intro 22462
spec 1843 1 2512
= 5648 1
= 1 133
refl 135
law 22467
subst 22466 135 17 2512 22468
subst 5569 17 135 22469 5571
= 5648 128
+ 51 13917
+ 112 193
+ 127 6
= 1 22474
= 22474 1
+ 112 231
+ 127 8652
= 22478 1
+ 51 113
+ 51 9063
= 22481 231
refl 22480
law 22483
subst 22482 113 13917 22316 22484
+ 127 231
+ 51 128
= 22486 22487
spec 15817 51 15818
spec 22488 1 22489
subst 22479 22480 22472 22485 22490
= 22474 128
refl 22473
law 22493
subst 22492 193 231 17919 22494
subst 22476 22477 22472 22491 22495
subst 22475 22473 22472 22496 22494
+ 16149 1
+ 15565 5
= 22499 1
+ 15565 1
= 22501 22487
spec 8656 112 8657
spec 22502 1 22503
subst 22500 22480 22472 22485 22504
= 5648 13
refl 269
law 22507
subst 22506 268 16149 16353 22508
subst 22465 22498 22472 22505 22509
subst 22465 22472 22473 22497 22510
subst 22471 193 5 18657 22511
subst 22465 135 17 22470 22512
mp 1808 22464 22513
intro 22514
mp 1845 2512 22515
intro 22516
gen 22517
mp 196 4590 22518
intro 22519
dne 22520
mp 1811 2512 22521
intro 22522
= 112 113
= 1 6617
refl 6609
law 22526
subst 22525 6609 17 18286 22527
subst 22524 0 1 4577 22528
subst 5545 25 5 2512 22529
mp 37 2512 22530
intro 22531
dne 22532
mp 1811 2512 22533
intro 22534
mp 192 22523 22535
intro 22536
dne 22537
mp 1811 2512 22538
intro 22539
gen 22540
mp 107 2512 22541
intro 22542
dne 22543
intro 22544
intro 22545
gen 22546
gen 22547
mp 211 22463 22548
intro 22549
imp 1494 5436
all 22551
imp 206 22552
all 22553
imp 97 89
imp 22555 4508
all 22556
ind 206
mp 97 2512 4541
intro 22559
dne 22560
intro 22561
gen 22562
mp 22557 22558 22563
spec 175 1 2512
spec 174 17 22565
spec 22126 1 2512
imp 932 21586
spec 175 17 2512
spec 22568 1 22569
mp 121 22570 2512
subst 5550 193 5 18657 22571
mp 1811 2512 22572
intro 22573
mp 730 22567 22574
mp 722 22566 22575
subst 19488 193 5 18657 22576
mp 4396 2512 22577
intro 22578
gen 22579
mp 196 4590 22580
intro 22581
dne 22582
mp 5436 2512 22583
intro 22584
spec 97 6 2512
subst 5502 0 1 4577 22586
mp 5436 2512 22587
intro 22588
mp 192 22585 22589
intro 22590
dne 22591
intro 22592
gen 22593
intro 22594
gen 22595
mp 22554 22564 22596
mp 207 22550 22597
intro 22598
imp 22419 89
= 6 193
imp 22601 89
all 22602
imp 22603 89
imp 22600 22604
imp 198 22605
all 22606
imp 1070 89
= 0 193
imp 22609 89
all 22610
imp 22611 89
imp 22608 22612
ind 198
mp 1070 2512 4544
intro 22615
dne 22616
intro 22617
mp 22613 22614 22618
= 193 193
spec 22602 1 2512
refl 193
law 22622
mp 22620 22621 22623
intro 22624
intro 22625
intro 22626
gen 22627
mp 22607 22619 22628
mp 199 22599 22629
intro 22630
spec 110 1 2512
spec 109 5 22632
subst 4164 5 1 2512 4200
mp 4203 22633 22634
mp 204 12401 22635
mp 6574 12388 22636
intro 22637
intro 22638
gen 22639
gen 22640
mp 190 22631 22641
intro 22642
nz 1
law 22644
= 22417 6607
+ 1 6
= 22647 17905
= 6 0
imp 22648 22649
+ 1 168
= 22651 13
= 168 5
imp 22652 22653
all 22654
spec 46 193 2512
spec 22655 0 22656
spec 22650 5 22657
= 22432 1
= 1 6609
refl 6607
law 22661
subst 22660 6607 5 6818 22662
subst 17855 5 6607 22663 2512
+ 17 8652
= 22665 1
+ 17 231
= 22667 17865
spec 15660 51 15661
spec 22668 1 22669
subst 22666 8654 17852 17863 22670
= 22432 25
subst 22672 193 231 17919 22437
subst 22659 16803 17852 22671 22673
subst 22659 17852 7 17894 22674
subst 22659 7 6607 22664 22675
mp 22646 22658 22676
mp 22419 22645 22677
mp 89 2512 22678
intro 22679
gen 22680
mp 179 2512 22681
intro 22682
dne 22683
intro 22684
gen 22685
mp 182 22643 22686
intro 22687
spec 19775 1 2512
+ 268 5
= 22690 193
= 1 135
refl 25
law 22693
subst 22692 25 5 2512 22694
subst 4164 5 25 22695 4200
= 22690 1
+ 51 42
s 25
s 135
= 1 22700
= 22700 1
+ 42 51
+ 5 112
+ 22704 51
= 22705 1
+ 1 17856
spec 16804 17 16806
+ 1 17874
+ 5 16336
= 22710 8
refl 22709
law 22712
subst 22711 17874 17856 18281 22713
+ 22704 1
= 22715 15658
spec 22 17 15379
spec 22716 51 22717
subst 22706 22709 22707 22714 22718
subst 22706 22707 22698 22708 22719
s 42
= 1 22705
+ 42 0
s 22723
+ 22704 0
s 22725
= 22726 193
add0 42
law 22728
refl 22724
law 22730
subst 22727 22723 42 22729 22731
addS 42 0
law 22733
subst 22706 22724 22721 22732 22734
refl 22703
law 22736
subst 22722 22703 22721 22735 22737
= 22700 193
spec 13918 1 13919
refl 22699
law 22741
subst 22739 25 42 22740 22742
subst 22702 22721 22703 22738 22743
subst 22702 22703 22698 22720 22744
subst 22701 22699 22698 22745 22742
+ 16149 5
= 22747 1
+ 51 135
= 22749 231
refl 17865
law 22751
subst 22750 25 42 22740 22752
= 22498 22480
spec 8656 17 8657
spec 22754 1 22755
subst 22748 17865 22698 22753 22756
= 22690 13
refl 169
law 22759
subst 22758 168 17856 18296 22760
subst 22697 17864 22698 22757 22761
subst 22697 22698 22699 22746 22762
subst 22691 25 5 22696 22763
mp 170 22689 22764
intro 22765
mp 19777 2512 22766
intro 22767
gen 22768
mp 107 2512 22769
intro 22770
dne 22771
intro 22772
gen 22773
gen 22774
mp 176 22688 22775
intro 22776
spec 130 1 2512
+ 113 5
= 22779 18
= 9064 113
= 9063 112
imp 22781 22782
= 13609 8
= 2679 5
imp 22784 22785
all 22786
spec 40 113 2512
spec 22787 17 22788
spec 22783 5 22789
+ 9063 17
= 22791 1
+ 1 22704
+ 133 5
= 1 22794
= 22794 1
+ 17 127
+ 22797 5
= 22798 1
+ 5 13917
spec 32 112 15676
+ 17 9063
= 22802 25
refl 15658
law 22804
subst 22803 113 13917 22316 22805
+ 22797 1
+ 17 128
= 22807 22808
spec 15338 112 15339
spec 22809 1 22810
subst 22799 15658 22800 22806 22811
subst 22799 22800 22793 22801 22812
= 22794 13
spec 15805 5 15806
refl 159
law 22816
subst 22814 135 22704 22815 22817
subst 22796 22715 22793 22813 22818
subst 22795 159 22793 22819 22817
+ 13917 5
+ 22238 17
= 22822 1
+ 1 135
+ 5 133
= 22825 8
refl 22824
law 22827
subst 22826 135 22704 22815 22828
+ 22238 1
= 22830 15825
spec 22 112 15379
spec 22831 5 22832
subst 22823 22824 22793 22829 22833
= 22791 42
refl 22779
law 22836
subst 22835 113 13917 22316 22837
subst 22792 22821 22793 22834 22838
subst 22792 22793 159 22820 22839
subst 22792 159 18 2512 22840
mp 22780 22790 22841
mp 114 22778 22842
intro 22843
mp 132 2512 22844
intro 22845
gen 22846
mp 162 2512 22847
intro 22848
dne 22849
intro 22850
gen 22851
gen 22852
gen 22853
mp 167 22777 22854
intro 22855
= 21380 146
imp 22857 89
all 22858
imp 22859 89
+ 9986 1
= 22861 9984
imp 22862 89
all 22863
imp 22864 89
+ 9487 4067
+ 9984 22866
= 22867 146
spec 22863 22866 2512
+ 9531 64
+ 9986 22870
= 22871 6960
= 1 15236
refl 852
law 22874
subst 22873 852 127 2512 22875
subst 11449 127 852 22876 11563
* 15236 5
+ 9531 22878
+ 9986 22879
* 15236 1
= 22880 22881
= 1 9063
refl 113
law 22884
subst 22883 113 17 2512 22885
subst 5569 17 113 22886 5571
= 22880 1
+ 9487 9489
+ 4047 22889
+ 64 22890
* 852 113
* 15236 9063
= 1 22893
= 22893 1
+ 5 247
* 22896 13917
+ 17 553
* 22898 22238
= 22899 1
+ 64 9487
+ 4047 9489
+ 22901 22902
+ 4039 9531
+ 7575 9504
+ 22904 22905
= 22906 1
+ 9487 22902
+ 64 22908
+ 9531 22905
+ 4039 22910
= 22911 10236
+ 9531 15310
+ 7575 17316
= 22913 22914
spec 18340 4047 18341
spec 22915 9489 22916
refl 22909
law 22918
subst 22912 22908 22890 22917 22919
+ 22904 1
= 22921 22338
spec 11139 9487 11140
spec 22922 22902 22923
subst 22907 22909 22891 22920 22924
* 5 13917
* 247 13917
+ 22926 22927
* 17 22238
* 553 22238
+ 22929 22930
= 22931 1
+ 22901 22927
+ 22904 22930
= 22934 22921
= 22930 1
+ 3884 9984
+ 4115 9986
= 22938 1
+ 4047 9984
+ 7575 9986
= 22941 15310
refl 22940
law 22943
subst 22942 9984 9489 9989 22944
+ 1 9986
= 22938 22946
refl 22937
law 22948
subst 22947 3884 4047 10033 22949
subst 22939 22940 22902 22945 22950
* 553 8
+ 4115 6924
= 22952 22953
spec 10104 1 10105
spec 22954 112 22955
subst 22936 22937 22902 22951 22956
refl 22933
law 22958
subst 22935 22927 22902 22957 22959
+ 1 22930
= 22931 22961
= 22929 1
+ 59 9487
+ 69 9531
= 22965 18160
refl 22964
law 22967
subst 22966 59 64 4052 22968
spec 72 112 10660
subst 22963 22964 22901 22969 22970
refl 22928
law 22972
subst 22962 22926 22901 22971 22973
subst 22932 22933 22903 22960 22974
* 22898 1
+ 70 6924
= 22976 22977
spec 10279 247 10280
spec 22978 13917 22979
subst 22900 22928 22903 22975 22980
subst 22900 22903 22891 22925 22981
* 22896 113
* 22898 9063
= 22984 22976
refl 22983
law 22986
subst 22985 113 13917 22316 22987
* 1 9063
= 22893 22989
spec 8757 5 8758
refl 22892
law 22992
subst 22990 852 22896 22991 22993
subst 22895 22983 22897 22988 22994
subst 22895 22897 22891 22982 22995
subst 22894 22892 22891 22996 22993
+ 4047 9487
+ 64 22998
+ 9489 22999
+ 7575 9531
+ 4039 23001
+ 9504 23002
= 23003 1
+ 9489 22998
+ 64 23005
+ 9504 23001
+ 4039 23007
= 23008 10236
= 23007 1
+ 9489 9487
+ 4047 23011
+ 9504 9531
+ 7575 23013
= 23014 15310
+ 9504 1
+ 1 9504
= 23016 23017
spec 15 9489 2512
spec 23018 9487 23019
refl 23012
law 23021
subst 23015 23011 22889 23020 23022
+ 9504 15310
+ 7575 23016
= 23024 23025
+ 9525 8
+ 9525 1
+ 5 23028
= 23027 23029
all 23030
spec 34 9489 2512
spec 23031 4047 23032
spec 23026 9487 23033
subst 23010 23012 22890 23023 23034
refl 23006
law 23036
subst 23009 23005 22890 23035 23037
+ 9504 10236
+ 4039 23016
= 23039 23040
spec 23031 64 23032
spec 23041 22998 23042
subst 23004 23006 22891 23038 23043
* 852 1
+ 9487 23045
+ 9489 23046
+ 9504 22879
= 23048 23016
= 22879 1
+ 64 4047
+ 9487 23051
+ 4039 7575
+ 9531 23053
= 23054 1
+ 9487 4047
+ 64 23056
+ 9531 7575
+ 4039 23058
= 23059 10236
spec 18161 4047 18162
refl 23057
law 23062
subst 23060 23056 22998 23061 23063
spec 22339 4047 22340
subst 23055 23057 22999 23064 23065
= 22879 17316
= 22878 1
* 22896 1
* 22898 5
= 23070 1
+ 59 3884
+ 69 4115
= 23073 1
+ 64 3884
+ 4039 4115
= 23076 10236
refl 23075
law 23078
subst 23077 3884 4047 10033 23079
= 23073 10674
refl 23072
law 23082
subst 23081 59 64 4052 23083
subst 23074 23075 23051 23080 23084
spec 22978 1 22979
subst 23071 23072 23051 23085 23086
= 22878 64
refl 23045
law 23089
subst 23088 852 22896 22991 23090
subst 23068 23069 23051 23087 23091
refl 23046
law 23093
subst 23067 23045 23051 23092 23094
subst 23050 23052 22999 23066 23095
refl 23047
law 23097
subst 23049 23046 22999 23096 23098
+ 1 22879
= 22880 23100
+ 9984 23046
refl 23102
law 23103
subst 23101 9984 9489 9989 23104
subst 22888 23047 23000 23099 23105
subst 22888 23000 22891 23044 23106
subst 22888 22891 22892 22997 23107
subst 22882 113 17 22887 23108
subst 22872 852 127 22877 23109
mp 22868 22869 23110
intro 23111
mp 22865 2512 23112
intro 23113
gen 23114
mp 116 2512 23115
intro 23116
dne 23117
mp 22860 2512 23118
intro 23119
gen 23120
mp 131 2512 23121
intro 23122
dne 23123
intro 23124
intro 23125
gen 23126
gen 23127
gen 23128
gen 23129
mp 158 22856 23130
intro 23131
+ 1213 1
= 23133 133
imp 23134 89
all 23135
imp 23136 89
+ 5064 1
= 23138 1213
imp 23139 89
all 23140
imp 23141 89
+ 1213 8
= 23143 133
spec 23140 8 2512
+ 5064 18
= 23146 13917
+ 15236 1
= 23146 23148
= 23146 1
+ 112 247
+ 5 23151
+ 1 23152
+ 852 113
+ 15236 9063
= 1 23155
= 23155 1
+ 22896 13917
+ 22898 22238
= 23159 1
+ 1 23151
+ 5 23161
spec 32 23151 15676
+ 247 13917
+ 5 23164
+ 553 22238
+ 17 23166
= 23167 25
= 23166 1
+ 1 1213
+ 5 5064
= 23171 8
spec 8757 112 8758
refl 23170
law 23174
subst 23172 1213 23151 23173 23175
+ 553 8
+ 5 1284
= 23177 23178
spec 8618 1 8619
spec 23179 112 23180
subst 23169 23170 23161 23176 23181
refl 23165
law 23183
subst 23168 23164 23161 23182 23184
+ 22898 1
+ 17 1284
= 23186 23187
spec 15338 247 15339
spec 23188 13917 23189
subst 23160 23165 23162 23185 23190
subst 23160 23162 23153 23163 23191
+ 22896 113
+ 22898 9063
= 23194 23186
refl 23193
law 23196
subst 23195 113 13917 22316 23197
+ 1 9063
= 23155 23199
refl 23154
law 23201
subst 23200 852 22896 22991 23202
subst 23157 23193 23158 23198 23203
subst 23157 23158 23153 23192 23204
subst 23156 23154 23153 23205 23202
+ 23151 13
+ 127 553
+ 23208 15388
= 23209 1
+ 1 22896
+ 112 23211
+ 5 22898
+ 127 23213
= 23214 1
+ 112 22896
+ 1 23216
+ 127 22898
+ 5 23218
= 23219 8
+ 127 25
= 23221 22808
spec 15817 5 15818
spec 23222 247 23223
refl 23217
law 23225
subst 23220 23216 23152 23224 23226
spec 15826 22896 15827
subst 23215 23217 23153 23227 23228
+ 247 13
+ 112 23230
+ 553 15388
+ 127 23232
= 23233 128
= 23232 1
+ 1 852
+ 5 15236
= 23237 8
refl 23236
law 23239
subst 23238 852 22896 22991 23240
spec 23179 5 23180
subst 23235 23236 23211 23241 23242
refl 23231
law 23244
subst 23234 23230 23211 23243 23245
+ 23208 1
+ 127 1284
= 23247 23248
+ 852 1
= 23250 15814
all 23251
spec 23 112 2512
spec 23252 247 23253
spec 23249 13 23254
subst 23210 23231 23212 23246 23255
subst 23210 23212 23153 23229 23256
+ 23151 8
+ 23208 18
= 23259 23247
refl 23258
law 23261
subst 23260 8 13 15618 23262
+ 1 18
= 23146 23264
refl 23143
law 23266
subst 23265 1213 23151 23173 23267
subst 23150 23258 23207 23263 23268
subst 23150 23207 23153 23257 23269
subst 23150 23153 23154 23206 23270
subst 23149 113 17 22887 23271
subst 23147 852 127 22877 23272
mp 23144 23145 23273
intro 23274
mp 23142 2512 23275
intro 23276
gen 23277
mp 116 2512 23278
intro 23279
dne 23280
mp 23137 2512 23281
intro 23282
gen 23283
mp 131 2512 23284
intro 23285
dne 23286
intro 23287
intro 23288
gen 23289
gen 23290
gen 23291
gen 23292
mp 145 23132 23293
intro 23294
= 9065 17
spec 19688 8 2512
+ 247 18
= 23298 1
= 23298 13
= 1 2679
subst 23301 9063 112 2512 13741
subst 3887 112 9063 23302 4026
+ 1 22238
+ 2679 5
= 1 23305
= 23305 1
+ 13914 5
= 23308 1
+ 5 11539
spec 32 127 15676
+ 17 852
= 23312 25
spec 11119 1 11120
refl 15825
law 23315
subst 23313 128 11539 23314 23316
+ 13914 1
+ 17 2219
= 23318 23319
spec 15338 127 15339
spec 23320 1 23321
subst 23309 15825 23310 23317 23322
subst 23309 23310 23304 23311 23323
= 23305 13
spec 11119 5 11120
refl 9064
law 23327
subst 23325 9063 22238 23326 23328
subst 23307 22830 23304 23324 23329
subst 23306 9064 23304 23330 23328
+ 127 13
+ 247 15388
= 23333 1
+ 5 2679
= 23335 8
refl 23199
law 23337
subst 23336 9063 22238 23326 23338
all 23179
spec 34 127 2512
spec 23340 1 23341
spec 15816 5 23342
subst 23334 23199 23304 23339 23343
= 23298 2219
refl 9065
law 23346
subst 23345 8 13 15618 23347
subst 23299 23332 23304 23344 23348
subst 23299 23304 9064 23331 23349
subst 23300 9063 112 23303 23350
subst 23299 113 17 22887 23351
mp 23296 23297 23352
intro 23353
mp 19690 2512 23354
intro 23355
gen 23356
mp 116 2512 23357
intro 23358
dne 23359
mp 14904 2512 23360
intro 23361
gen 23362
mp 116 2512 23363
intro 23364
dne 23365
intro 23366
intro 23367
gen 23368
gen 23369
gen 23370
mp 126 23295 23371
intro 23372
= 6607 1
spec 106 0 2512
= 6609 1
subst 23376 5 1 2512 6818
mp 23374 23375 23377
intro 23378
intro 23379
gen 23380
gen 23381
mp 111 23373 23382
intro 23383
= 17900 193
spec 100 51 2512
= 1 6
subst 23387 193 231 17919 22623
subst 17904 231 193 23388 17902
mp 23385 23386 23389
intro 23390
gen 23391
mp 103 23384 23392
intro 23393
spec 95 1 2512
spec 3 1 2512
mp 3 23395 23396
intro 23397
gen 23398
mp 98 23394 23399
intro 23400
= 17905 1
spec 90 0 2512
mp 23402 23403 17909
intro 23404
gen 23405
mp 93 23401 23406
intro 23407
* 69 193
* 17 221
= 23409 23410
imp 84 23411
all 23412
* 1 0
* 5 23414
= 1180 23415
ind 84
* 69 0
= 23418 1
* 5 0
* 17 0
= 23421 70
= 1 23420
mul0 1
law 23424
refl 23414
law 23426
subst 23423 23414 0 23425 23427
refl 23420
law 23429
subst 23422 0 23414 23428 23430
= 1 23421
mul0 5
law 23433
subst 23432 23420 0 23434 23430
subst 4535 23420 23415 23431 23435
mul0 59
law 23437
subst 23419 0 23415 23436 23438
mp 23416 23417 23439
* 314 6
= 23441 1
+ 82 69
* 314 5
+ 23444 314
= 23445 1
+ 83 69
+ 18581 314
= 23448 1
+ 59 5
* 17 23450
+ 69 17
* 112 23452
= 23453 696
= 1 22212
mulS 5 1
law 23456
refl 221
law 23458
subst 23455 221 23450 23457 23459
refl 23451
law 23461
subst 23454 23450 221 23460 23462
= 1 23453
* 112 350
+ 18581 696
= 23465 23466
spec 16207 59 16208
spec 23467 5 23468
subst 23464 23451 23447 23469 23462
subst 23449 23451 23410 23463 23470
= 23445 17662
refl 23443
law 23473
subst 23472 82 83 2512 23474
subst 23446 23447 23410 23471 23475
mulS 69 1
law 23477
subst 23442 23443 23410 23476 23478
intro 23479
gen 23480
mp 23413 23440 23481
gen 23482
gen 23483
mp 87 23408 23484
intro 23485
* 7706 5
= 23487 1
* 1 18
* 5 7706
= 23490 1
+ 4049 64
+ 9487 4039
= 23493 1
+ 70 64
+ 148 4039
= 23496 328
spec 66 1 2512
spec 65 5 23498
refl 23495
law 23500
subst 23497 64 59 23499 23501
= 23493 22292
spec 65 17 23498
refl 23492
law 23505
subst 23503 4049 70 23504 23506
subst 23494 23495 77 23502 23507
* 5 113
+ 9487 59
= 23509 23510
spec 73 17 15478
spec 23511 5 23512
subst 23491 23492 77 23508 23513
* 7706 1
* 1 7706
= 23515 23516
spec 66 18 2512
spec 23517 1 23518
subst 23488 23489 77 23514 23519
gen 23520
gen 23521
gen 23522
mp 81 23486 23523
intro 23524
* 17 22417
+ 69 220
= 23526 23527
imp 72 23528
all 23529
* 5 17905
+ 59 23420
= 23531 23532
ind 72
* 17 6607
= 23535 1
+ 59 0
+ 69 0
= 23538 350
refl 23537
law 23540
subst 23539 0 23420 23435 23541
= 1 23538
add0 59
law 23544
subst 23543 23537 59 23545 23541
subst 2392 23537 23532 23542 23546
= 23535 70
refl 23531
law 23549
subst 23548 17905 1 17909 23550
subst 23536 59 23532 23547 23551
mp 23533 23534 23552
* 112 22432
= 23554 1
* 17 9
* 112 22430
= 23557 1
+ 68 17
* 112 18
+ 23560 112
= 23561 1
+ 71 17
+ 314 148
+ 23564 112
= 23565 1
+ 70 17
+ 69 23567
+ 148 112
+ 314 23569
= 23570 315
mulS 17 1
law 23572
subst 22132 220 23567 23573 22134
refl 23568
law 23575
subst 23571 23567 220 23574 23576
+ 23564 1
+ 314 328
= 23578 23579
+ 21366 1
+ 274 8
= 23581 23582
all 23583
spec 23 69 2512
spec 23584 70 23585
spec 23580 17 23586
subst 23566 23568 23527 23577 23587
= 23561 13917
refl 23559
law 23590
subst 23589 68 71 2512 23591
subst 23562 23563 23527 23588 23592
mulS 17 8
law 23594
subst 23558 23559 23527 23593 23595
= 23554 696
refl 23526
law 23598
subst 23597 22417 9 22435 23599
subst 23555 23556 23527 23596 23600
intro 23601
gen 23602
mp 23530 23553 23603
gen 23604
gen 23605
mp 75 23525 23606
intro 23607
= 221 20533
imp 65 23609
all 23610
= 23414 48
ind 65
= 23420 1
* 0 5
= 1 23615
spec 49 1 2512
refl 48
law 23618
subst 23616 48 0 23617 23619
subst 23614 0 48 23620 23425
mp 23612 23613 23621
= 22212 1
= 23452 1
+ 64 5
= 1 13059
spec 62 1 2512
spec 61 5 23627
refl 20533
law 23629
subst 23626 20533 23625 23628 23630
= 23452 42
refl 23450
law 23633
subst 23632 59 64 2512 23634
subst 23624 23625 20533 23631 23635
subst 23623 23450 20533 23636 23457
intro 23637
gen 23638
mp 23611 23622 23639
gen 23640
mp 67 23608 23641
intro 23642
* 6 193
+ 221 193
= 23644 23645
imp 61 23646
all 23647
+ 23414 0
= 20673 23649
ind 61
= 20677 1
+ 23420 0
= 1 23653
add0 23414
law 23655
refl 23649
law 23657
subst 23654 23649 23414 23656 23658
subst 4535 23414 23649 23659 23428
subst 23652 0 23649 23660 20681
mp 23650 23651 23661
* 168 6
= 23663 1
+ 475 168
= 23665 1
+ 60 6
+ 69 5
+ 23668 168
= 23669 1
+ 60 5
s 23671
+ 23668 17
s 23673
= 23674 1
+ 23450 1
s 23676
+ 23452 5
s 23678
= 23679 1
+ 23450 193
+ 23452 6
= 23682 22647
refl 23681
law 23684
subst 23683 23450 221 23460 23685
= 1 23682
addS 23450 1
law 23688
subst 23687 23681 23677 23689 23685
subst 23680 23681 23645 23686 23690
= 23674 193
+ 23668 1
+ 350 5
= 23693 23694
+ 835 1
+ 315 5
= 23696 23697
all 23698
spec 29 59 2512
spec 23699 1 23700
spec 23695 5 23701
refl 23672
law 23703
subst 23692 23671 23676 23702 23704
subst 23675 23677 23645 23691 23705
addS 60 5
law 23707
subst 23670 23672 23645 23706 23708
= 23665 22651
subst 23710 58 60 2512 20797
subst 23666 23667 23645 23709 23711
mulS 6 1
law 23713
subst 23664 20795 23645 23712 23714
intro 23715
gen 23716
mp 23648 23662 23717
gen 23718
mp 63 23643 23719
intro 23720
* 51 193
= 23722 193
imp 56 23723
all 23724
* 51 0
= 23726 0
ind 56
mul0 51
law 23729
mp 23727 23728 23730
* 51 6
= 23732 1
+ 55 51
+ 456 51
= 23735 1
+ 55 0
s 23737
+ 456 0
s 23739
= 23740 1
s 55
= 457 193
refl 23742
law 23744
subst 23743 55 1 2512 23745
= 23740 193
add0 55
law 23748
refl 23738
law 23750
subst 23747 23737 55 23749 23751
subst 23741 23742 193 23746 23752
addS 55 0
law 23754
subst 23736 23738 193 23753 23755
mulS 51 1
law 23757
subst 23733 23734 193 23756 23758
intro 23759
gen 23760
mp 23725 23731 23761
mp 57 23721 23762
intro 23763
= 6823 1
+ 23414 1
+ 23420 5
= 23767 1
= 23767 13
refl 23766
law 23770
subst 23769 23414 0 23425 23771
subst 23768 2 1 23396 23772
mulS 1 0
law 23774
subst 23765 23766 1 23773 23775
gen 23776
mp 54 23764 23777
intro 23778
* 0 193
= 23780 0
imp 49 23781
all 23782
* 0 0
= 23784 0
ind 49
mul0 0
law 23787
mp 23785 23786 23788
* 0 6
= 23790 1
+ 48 0
+ 23615 0
= 23793 1
add0 48
law 23795
subst 23794 48 0 2512 23796
mulS 0 1
law 23798
subst 23791 23792 0 23797 23799
intro 23800
gen 23801
mp 23783 23789 23802
mp 50 23779 23803
intro 23804
= 113 25
imp 23806 5541
= 128 8
imp 23808 22145
all 23809
spec 40 17 2512
spec 23810 5 23811
spec 23807 1 23812
= 135 1
= 22704 1
spec 14 5 17901
subst 23815 13 8 23816 2512
subst 23814 42 8 23817 22740
mp 36 23813 23818
intro 23819
gen 23820
gen 23821
gen 23822
mp 47 23805 23823
intro 23824
+ 17 193
= 23826 22417
imp 23827 37
imp 38 23828
all 23829
= 6607 17905
imp 23831 104
ind 38
subst 23376 17905 1 17909 2512
subst 291 6607 1 23834 22663
intro 23835
mp 23832 23833 23836
= 22699 9
inj 25 8
law 23839
+ 112 6
= 23841 1
subst 23842 22417 9 22435 2512
= 1 23841
addS 17 1
law 23845
refl 23826
law 23847
subst 23844 23826 22699 23846 23848
subst 22702 23826 9 23843 23849
mp 23838 23840 23850
mp 36 2512 23851
intro 23852
intro 23853
gen 23854
mp 23830 23837 23855
gen 23856
gen 23857
mp 41 23825 23858
intro 23859
+ 112 18
= 23861 1
+ 7706 5
= 23863 1
+ 15388 1
+ 17 112
+ 23866 1
= 23867 16068
spec 15338 17 15339
spec 23868 1 23869
= 23863 13
spec 13918 5 13919
refl 19
law 23873
subst 23871 18 15388 23872 23874
subst 23864 23865 31 23870 23875
= 1 23863
+ 7706 1
= 23878 16067
spec 9067 5 9068
spec 23879 1 23880
subst 23877 19 20 23881 23874
subst 23862 19 31 23876 23882
gen 23883
gen 23884
gen 23885
mp 35 23860 23886
intro 23887
+ 17 13
+ 135 17
= 1 23890
spec 9067 1 9068
spec 15337 5 23892
refl 26
law 23894
subst 23891 26 23889 23893 23895
= 23861 113
refl 20
law 23898
subst 23897 8 13 15618 23899
subst 23862 23889 26 23896 23900
subst 23864 20 26 23901 23881
gen 23902
gen 23903
gen 23904
mp 30 23888 23905
intro 23906
+ 18 193
+ 17 22417
= 23908 23909
imp 21 23910
all 23911
+ 8 0
+ 5 17905
= 23913 23914
ind 21
+ 18 0
= 23917 1
= 18 25
= 1 6607
refl 17905
law 23921
subst 23920 17905 1 17909 23922
subst 23919 1 17905 23923 6435
add0 8
law 23925
subst 23918 8 23914 23924 23926
mp 23915 23916 23927
+ 7706 6
= 23929 1
s 19
s 23863
= 23932 1
s 20
s 23861
= 23935 1
+ 17 9
+ 112 22430
= 23938 113
refl 23937
law 23940
subst 23939 9 22417 22438 23941
= 1 23938
addS 17 8
law 23944
subst 23943 23937 23934 23945 23941
subst 23936 23937 23909 23942 23946
= 23932 193
refl 23931
law 23949
subst 23948 19 20 2512 23950
subst 23933 23934 23909 23947 23951
addS 18 1
law 23953
subst 23930 23931 23909 23952 23954
intro 23955
gen 23956
mp 23912 23928 23957
gen 23958
gen 23959
mp 24 23907 23960
intro 23961
= 22417 17847
imp 14 23963
all 23964
= 17905 2
ind 14
= 1 11984
refl 2
law 23969
subst 23968 2 1 23396 23970
subst 23374 1 2 23971 17909
mp 23966 23967 23972
s 13
= 1 17850
spec 11 1 2512
spec 10 5 23976
subst 23975 17847 23974 23977 17921
= 22430 193
refl 9
law 23980
subst 23979 8 13 2512 23981
subst 22431 23974 17847 23978 23982
subst 22659 9 17847 23983 22435
intro 23984
gen 23985
mp 23965 23973 23986
gen 23987
mp 16 23962 23988
intro 23989
+ 6 193
s 22417
= 23991 23992
imp 10 23993
all 23994
+ 193 0
= 23996 17906
ind 10
+ 6 0
= 23999 1
subst 22601 1 17905 23923 22623
add0 193
law 24002
subst 24000 193 17906 24001 24003
mp 23997 23998 24004
+ 168 6
= 24006 1
s 7
s 17853
= 24009 1
s 9
s 22430
= 24012 193
refl 24011
law 24014
subst 24013 9 22417 22438 24015
= 24009 193
refl 24008
law 24018
subst 24017 7 9 2512 24019
subst 24010 24011 23992 24016 24020
addS 6 1
law 24022
subst 24007 24008 23992 24021 24023
intro 24024
gen 24025
mp 23995 24005 24026
gen 24027
mp 12 23990 24028
intro 24029
+ 0 193
= 24031 193
imp 3 24032
all 24033
+ 0 0
= 24035 0
ind 3
mp 24036 24037 6509
+ 0 6
= 24039 1
s 2
s 11984
= 24042 193
refl 24041
law 24044
subst 24043 2 1 2512 24045
addS 0 1
law 24047
subst 24040 24041 193 24046 24048
intro 24049
gen 24050
mp 24034 24038 24051
mp 4 24030 24052"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 10
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 10 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n0) + n9) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n0) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n4) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n5 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n5) → False)) → False) → ((((n5 * n6) + n7) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ n0) + n9) = n1)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n0)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n0) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n2 = (n7 * n8)))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n3)))))))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n4) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n4 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)))))))) → ((((n5 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n5)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n5)) ∧ (((n5 * n6) + n7) = n3))))) → (n2 = n6)))))))))))))) :=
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
