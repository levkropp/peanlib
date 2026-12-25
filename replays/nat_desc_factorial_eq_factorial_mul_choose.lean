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
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n10
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n8
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
v n7
s 103
+ 104 3
v n6
= 105 106
imp 107 9
all 108
imp 109 9
= 3 0
imp 110 111
+ 106 3
= 113 103
imp 114 9
all 115
imp 116 9
v n9
+ 118 32
= 119 25
v n15
= 24 121
imp 122 9
all 123
imp 124 9
imp 125 68
all 126
all 127
v n5
s 129
+ 130 3
v n13
s 132
* 133 5
s 134
= 131 135
imp 136 9
all 137
imp 138 9
* 3 135
+ 140 129
= 13 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 139 146
imp 147 9
imp 148 9
imp 128 149
imp 150 9
imp 151 9
imp 22 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
v n14
= 24 161
imp 162 9
all 163
imp 164 9
imp 165 68
all 166
all 167
v n12
s 169
* 170 5
s 171
= 73 172
imp 173 9
all 174
imp 175 9
* 3 172
+ 177 39
= 13 178
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 185 9
imp 168 186
imp 187 9
imp 188 9
imp 22 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
= 24 74
imp 198 9
all 199
imp 200 9
imp 201 68
all 202
all 203
s 32
+ 205 3
s 106
* 207 5
s 208
= 206 209
imp 210 9
all 211
imp 212 9
* 3 209
+ 214 32
= 13 215
imp 216 9
all 217
imp 218 9
imp 219 9
imp 213 220
imp 221 9
imp 222 9
imp 204 223
imp 224 9
imp 225 9
imp 22 226
imp 227 9
imp 228 9
all 229
imp 230 9
imp 231 9
all 232
imp 233 9
* 5 3
* 235 39
= 236 13
imp 237 9
imp 234 238
imp 239 9
imp 240 9
imp 197 241
imp 242 9
imp 243 9
imp 160 244
imp 245 9
imp 246 9
imp 120 247
imp 248 9
imp 249 9
all 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 117 261
imp 262 9
imp 112 263
imp 264 9
= 39 235
imp 266 9
imp 265 267
imp 268 9
imp 269 9
imp 102 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
= 73 209
imp 279 9
all 280
imp 281 9
+ 214 39
= 13 283
imp 284 9
all 285
imp 286 9
imp 287 9
imp 282 288
imp 289 9
imp 290 9
imp 204 291
imp 292 9
imp 293 9
imp 22 294
imp 295 9
imp 296 9
all 297
imp 298 9
imp 299 9
all 300
imp 301 9
= 131 39
imp 303 9
all 304
imp 305 9
imp 306 111
+ 39 3
= 308 129
imp 309 9
all 310
imp 311 9
+ 103 32
= 313 74
= 24 132
imp 315 9
all 316
imp 317 9
imp 318 68
all 319
all 320
v n11
s 322
* 323 5
s 324
= 131 325
imp 326 9
all 327
imp 328 9
* 3 325
+ 330 129
= 13 331
imp 332 9
all 333
imp 334 9
imp 335 9
imp 329 336
imp 337 9
imp 338 9
imp 321 339
imp 340 9
imp 341 9
imp 22 342
imp 343 9
imp 344 9
all 345
imp 346 9
imp 347 9
all 348
imp 349 9
= 24 169
imp 351 9
all 352
imp 353 9
imp 354 68
all 355
all 356
s 25
* 358 5
s 359
= 73 360
imp 361 9
all 362
imp 363 9
* 3 360
+ 365 39
= 13 366
imp 367 9
all 368
imp 369 9
imp 370 9
imp 364 371
imp 372 9
imp 373 9
imp 357 374
imp 375 9
imp 376 9
imp 22 377
imp 378 9
imp 379 9
all 380
imp 381 9
imp 382 9
all 383
imp 384 9
imp 385 241
imp 386 9
imp 387 9
imp 350 388
imp 389 9
imp 390 9
imp 314 391
imp 392 9
imp 393 9
all 394
imp 395 9
imp 396 9
all 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 312 405
imp 406 9
imp 307 407
imp 408 9
= 13 235
imp 409 410
imp 302 411
imp 278 412
all 413
all 414
all 415
all 416
all 417"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
* 168 5
s 377
+ 378 1
s 168
* 380 112
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 307 395
imp 376 396
all 397
all 398
+ 261 1
= 400 359
imp 401 89
all 402
imp 403 89
+ 364 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
imp 412 89
imp 399 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 1 51
imp 424 425
all 426
+ 51 1
= 428 6
imp 429 89
all 430
imp 431 89
all 432
= 279 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 278 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
imp 316 307
all 446
all 447
all 448
all 449
imp 307 89
all 451
imp 452 89
all 453
all 454
all 455
v n6
s 457
= 169 458
imp 459 89
all 460
imp 461 89
imp 462 396
all 463
all 464
s 238
* 466 5
s 467
= 400 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 372 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n7
= 169 494
imp 495 89
all 496
imp 497 89
imp 498 396
all 499
all 500
* 241 5
s 502
= 400 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 372 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
* 168 1
= 5 529
imp 530 89
imp 528 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 493 536
all 537
all 538
= 239 503
imp 540 89
all 541
imp 542 89
+ 508 127
= 17 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 501 552
imp 553 89
imp 554 89
imp 372 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 528 104
imp 563 564
all 565
all 566
all 567
imp 186 89
imp 569 204
all 570
all 571
imp 372 89
imp 399 573
imp 574 89
imp 575 89
imp 372 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 89
all 582
imp 583 89
= 428 17
imp 585 89
all 586
imp 587 89
= 428 5
imp 589 89
all 590
imp 591 89
= 428 69
imp 593 89
all 594
imp 595 89
imp 592 596
imp 588 597
all 598
all 599
* 112 1
= 601 17
imp 602 89
all 603
imp 604 89
= 601 69
imp 606 89
all 607
imp 608 89
imp 605 609
all 610
all 611
all 612
imp 173 108
all 614
all 615
= 25 69
imp 617 89
all 618
imp 619 89
imp 592 620
all 621
all 622
= 8 112
imp 624 89
all 625
imp 626 89
= 59 17
imp 628 89
all 629
imp 630 89
imp 627 631
imp 592 632
all 633
imp 121 89
imp 634 635
imp 636 89
imp 637 89
imp 592 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 592 197
all 646
* 5 5
* 5 648
s 649
= 58 650
imp 651 89
all 652
imp 653 89
imp 592 654
all 655
* 112 17
* 657 59
* 148 70
= 658 659
all 660
all 661
all 662
all 663
= 428 127
imp 665 89
all 666
imp 667 89
= 8 127
imp 669 89
all 670
imp 671 89
= 59 240
imp 673 89
all 674
imp 675 89
imp 672 676
imp 592 677
all 678
= 25 112
imp 680 89
all 681
imp 682 89
* 168 240
s 684
* 685 5
* 261 240
s 687
* 688 1
s 689
= 686 690
imp 691 89
all 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 234 697
imp 683 698
imp 679 699
imp 668 700
all 701
all 702
all 703
all 704
s 70
* 5 706
+ 707 1
* 17 708
s 709
s 69
* 711 706
= 710 712
all 713
all 714
all 715
= 59 112
imp 717 89
all 718
imp 719 89
imp 204 720
imp 592 721
all 722
= 7 112
imp 724 89
all 725
imp 726 89
* 6 127
s 728
* 729 1
* 323 17
s 731
= 730 732
imp 733 89
all 734
imp 735 89
imp 727 736
all 737
imp 738 89
all 739
imp 740 89
imp 723 741
imp 588 742
all 743
all 744
s 266
+ 657 5
* 746 747
+ 17 748
* 1 747
+ 750 17
* 751 261
+ 752 5
= 749 753
all 754
all 755
all 756
all 757
* 323 1
= 759 5
imp 760 89
all 761
imp 762 89
+ 240 5
= 764 329
imp 765 89
all 766
imp 767 89
imp 768 89
imp 327 769
imp 770 89
imp 763 771
imp 336 772
all 773
all 774
all 775
all 776
all 777
= 428 112
imp 779 89
all 780
imp 781 89
= 59 127
imp 783 89
all 784
imp 785 89
imp 627 786
imp 592 787
all 788
= 5 329
imp 790 89
all 791
imp 792 89
imp 793 89
imp 327 794
imp 795 89
= 169 240
imp 797 89
all 798
imp 799 89
* 168 457
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 494 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
= 112 808
imp 816 89
all 817
imp 818 89
imp 819 89
imp 806 820
imp 821 89
imp 815 822
imp 800 823
all 824
all 825
imp 826 89
imp 796 827
imp 828 89
imp 829 89
all 830
imp 831 89
imp 627 832
imp 789 833
imp 782 834
all 835
all 836
all 837
all 838
imp 307 672
all 840
all 841
all 842
all 843
= 128 5
imp 845 89
all 846
imp 847 89
* 168 127
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 112 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 815 863
imp 800 864
all 865
all 866
imp 867 89
all 868
imp 869 89
imp 848 870
imp 634 871
imp 592 872
all 873
all 874
all 875
all 876
s 246
= 400 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 112
= 17 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 169 457
imp 892 89
all 893
imp 894 89
* 168 494
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n8
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 307
imp 895 912
all 913
all 914
imp 915 89
imp 891 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
all 924
all 925
all 926
all 927
* 168 902
s 929
= 7 930
imp 931 89
all 932
imp 933 89
v n9
* 1 930
+ 936 5
= 935 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 934 942
imp 943 89
imp 944 815
imp 800 945
all 946
all 947
= 169 112
imp 949 89
all 950
imp 951 89
= 240 856
imp 953 89
all 954
imp 955 89
imp 956 89
imp 854 957
imp 958 89
imp 959 815
imp 952 960
imp 948 961
all 962
all 963
all 964
all 965
all 966
all 967
all 968
imp 895 396
all 970
all 971
imp 891 89
imp 972 973
imp 974 89
imp 975 89
imp 372 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 238 112
s 985
+ 986 1
= 987 468
imp 988 89
all 989
imp 990 89
+ 473 985
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 89
imp 465 1000
imp 1001 89
imp 1002 89
imp 372 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 984 1011
all 1012
all 1013
imp 984 89
all 1015
imp 1016 89
all 1017
imp 984 592
all 1019
all 1020
s 494
+ 1022 1
= 1023 457
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 457 1
= 1030 494
imp 1031 89
all 1032
imp 1033 89
+ 935 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 396
all 1043
all 1044
+ 241 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 240
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 372 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 396
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 239 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 372 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 902
imp 1113 89
all 1114
imp 1115 89
imp 1116 396
all 1117
all 1118
* 458 5
s 1120
= 400 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 372 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 902
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 240 112
= 1177 457
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 396
all 1184
all 1185
s 935
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 240
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 372 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 396
all 1219
all 1220
s 902
* 1222 5
s 1223
= 239 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 372 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 400 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 683 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 239 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 457 112
= 1312 494
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 396
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 240
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 372 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 239 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 372 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 240
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
imp 1027 191
imp 1112 1272
imp 1435 89
imp 1436 89
imp 1075 1437
imp 1438 89
imp 1439 89
imp 1037 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1034 1454
imp 1455 89
imp 1434 1456
imp 1457 89
= 127 59
imp 1459 89
imp 1458 1460
imp 1461 89
imp 1462 89
imp 1249 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
all 1469
hyp
= 112 69
= 127 657
= 240 1
* 127 112
= 64 1475
= 1 17
+ 458 1
= 1478 1224
imp 1479 89
all 1480
imp 1481 89
+ 1229 457
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 1490 89
imp 1221 1491
imp 1492 89
imp 1493 89
imp 372 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
= 400 1189
imp 1503 89
all 1504
imp 1505 89
+ 1194 112
= 17 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 1506 1512
imp 1513 89
imp 1514 89
imp 1186 1515
imp 1516 89
imp 1517 89
imp 372 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
= 17 1
imp 1526 1527
imp 1214 1528
= 239 1323
imp 1530 89
all 1531
imp 1532 89
+ 1328 127
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1320 1542
imp 1543 89
imp 1544 89
imp 372 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
= 400 1323
imp 1554 89
all 1555
imp 1556 89
+ 1328 112
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1557 1563
imp 1564 89
imp 1565 89
imp 1320 1566
imp 1567 89
imp 1568 89
imp 372 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 104
imp 1553 1578
all 1579
spec 567 240 1471
spec 1580 5 1581
spec 1529 112 1582
mp 1249 1583 1471
mp 1502 1584 1471
refl 5
law 1586
subst 1477 5 112 1585 1587
* 127 1
= 1589 1475
= 1 5
= 17 0
imp 1027 1592
* 59 457
= 1594 17
imp 1595 89
imp 1146 1596
imp 1597 89
imp 1598 89
imp 1112 1599
imp 1600 89
imp 1601 89
imp 1075 1602
imp 1603 89
imp 1604 89
imp 1037 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1034 1619
imp 1620 89
imp 1593 1621
imp 1622 89
+ 1222 1
= 1624 494
imp 1625 89
all 1626
imp 1627 89
imp 1628 1306
+ 494 1
= 1630 902
imp 1631 89
all 1632
imp 1633 89
+ 1036 112
= 1635 1179
v n16
= 169 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 396
all 1642
all 1643
s 1076
* 1645 5
s 1646
= 1046 1647
imp 1648 89
all 1649
imp 1650 89
* 1 1647
+ 1652 240
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1651 1658
imp 1659 89
imp 1660 89
imp 1644 1661
imp 1662 89
imp 1663 89
imp 372 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
= 239 1050
imp 1673 89
all 1674
imp 1675 89
+ 1055 127
= 17 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
imp 1045 1685
imp 1686 89
imp 1687 89
imp 372 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 1378
imp 1697 89
imp 1698 89
imp 1672 1699
imp 1700 89
imp 1701 89
imp 1636 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1634 1716
imp 1717 89
imp 1629 1718
imp 1719 89
imp 1628 191
imp 1696 1272
imp 1722 89
imp 1723 89
imp 1672 1724
imp 1725 89
imp 1726 89
imp 1636 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1634 1741
imp 1742 89
imp 1721 1743
imp 1744 89
imp 1745 104
imp 1720 1746
+ 1187 1
= 1748 902
imp 1749 89
all 1750
imp 1751 89
imp 1752 1306
+ 902 1
= 1754 935
imp 1755 89
all 1756
imp 1757 89
+ 1179 112
= 1759 1084
v n17
= 169 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 396
all 1766
all 1767
s 1038
* 1769 5
s 1770
= 1046 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 240
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
imp 1784 89
imp 1768 1785
imp 1786 89
imp 1787 89
imp 372 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 239 1647
imp 1797 89
all 1798
imp 1799 89
+ 1652 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1644 1809
imp 1810 89
imp 1811 89
imp 372 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1378
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1760 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1758 1840
imp 1841 89
imp 1753 1842
imp 1843 89
imp 1752 191
imp 1820 1272
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1760 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1758 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
+ 1321 1
= 1873 112
imp 1874 89
all 1875
imp 1876 89
imp 1877 1306
= 113 1036
imp 1879 89
all 1880
imp 1881 89
= 1312 1047
v n18
= 169 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 396
all 1889
all 1890
s 1637
* 1892 5
s 1893
= 1046 1894
imp 1895 89
all 1896
imp 1897 89
* 1 1894
+ 1899 240
= 17 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1898 1905
imp 1906 89
imp 1907 89
imp 1891 1908
imp 1909 89
imp 1910 89
imp 372 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 1381
imp 1920 89
imp 1921 89
imp 1883 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1882 1936
imp 1937 89
imp 1878 1938
imp 1939 89
imp 1877 191
imp 1919 1406
imp 1942 89
imp 1943 89
imp 1883 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1882 1958
imp 1959 89
imp 1941 1960
imp 1961 89
imp 1962 104
imp 1940 1963
all 1964
all 1965
spec 1432 457 1471
spec 1966 240 1967
spec 1872 1 1968
spec 1747 17 1969
mp 1458 1970 1471
mp 1623 1971 1471
refl 1
law 1973
subst 1591 1 17 1972 1974
refl 657
law 1976
subst 1590 17 1 1975 1977
subst 1476 112 5 1588 1978
subst 1474 59 657 1979 1471
intro 1980
mp 1459 1471 1471
intro 1982
intro 1983
mp 1461 1471 1984
intro 1985
dne 1986
mp 1459 1981 1987
intro 1988
mp 1458 1471 1471
intro 1990
intro 1991
mp 1461 1471 1992
intro 1993
dne 1994
mp 1458 1989 1995
intro 1996
mp 1462 1471 1471
intro 1998
intro 1999
mp 1464 1471 2000
intro 2001
dne 2002
mp 1462 1997 2003
intro 2004
mp 1249 1471 1471
intro 2006
intro 2007
mp 1464 1471 2008
intro 2009
dne 2010
mp 1249 2005 2011
intro 2012
mp 1465 2013 1471
mp 1473 1471 2014
intro 2015
gen 2016
mp 1467 1471 2017
intro 2018
dne 2019
mp 1472 1471 2020
intro 2021
gen 2022
mp 1470 1471 2023
intro 2024
dne 2025
intro 2026
intro 2027
intro 2028
gen 2029
gen 2030
gen 2031
gen 2032
gen 2033
intro 2034
imp 1305 89
= 1046 5
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
= 8 240
imp 2042 89
all 2043
imp 2044 89
imp 2041 2045
spec 571 112 1471
spec 2046 17 2047
mp 2036 2048 1471
= 400 1224
imp 2050 89
all 2051
imp 2052 89
+ 1229 112
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 1221 2062
imp 2063 89
imp 2064 89
imp 372 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
spec 1017 127 1471
= 112 17
= 127 112
imp 1146 89
all 2079
spec 1017 17 1471
= 240 127
= 69 193
imp 2083 89
all 2084
= 59 0
imp 2086 89
spec 198 59 1471
= 0 59
= 0 1
imp 2090 89
imp 592 2091
spec 189 0 1471
spec 2092 59 2093
= 428 148
imp 2095 89
all 2096
imp 2097 89
imp 592 2098
imp 782 2099
spec 599 5 1471
spec 2100 1 2101
imp 1577 592
spec 1020 457 1471
spec 2103 5 2104
mp 1372 2105 1471
mp 588 2102 2106
= 169 935
imp 2108 89
all 2109
imp 2110 89
imp 2111 396
all 2112
all 2113
* 1022 5
s 2115
= 400 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 112
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 2129 89
imp 2114 2130
imp 2131 89
imp 2132 89
imp 372 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 592
spec 1020 112 1471
spec 2142 1 2143
mp 1146 2144 1471
mp 592 2107 2145
mp 596 2094 2146
= 1 69
refl 59
law 2149
subst 2148 59 0 1471 2150
mp 2089 2147 2151
intro 2152
mp 2087 2088 2153
= 457 240
* 457 193
* 240 193
= 2156 2157
* 494 193
= 2159 2156
= 494 457
imp 2160 2161
* 902 193
= 2163 221
= 902 5
imp 2164 2165
all 2166
spec 229 457 1471
spec 2167 240 2168
spec 2162 1 2169
* 494 1
* 457 1
= 2171 2172
* 494 657
= 2174 1
* 69 457
* 240 69
* 657 494
= 2178 1
= 127 1
* 69 240
* 657 457
= 2182 1
* 17 240
* 5 2184
* 457 657
= 1 2186
= 2186 1
* 5 17
* 240 2189
* 17 112
* 457 2191
= 2192 1
* 240 17
* 5 2194
* 457 112
* 17 2196
= 2197 70
* 1 457
= 2172 2199
spec 66 240 1471
spec 2200 17 2201
refl 2195
law 2203
subst 2198 2194 2184 2202 2204
* 5 240
* 2206 17
* 17 457
* 2208 1
* 17 2172
= 2209 2210
* 148 1
* 112 59
= 2212 2213
all 2214
spec 86 5 1471
spec 2215 240 2216
spec 2211 17 2217
* 240 5
* 2219 17
* 457 17
* 2221 112
* 1 112
= 2222 2223
spec 2200 5 2201
refl 2220
law 2226
subst 2224 2219 2206 2225 2227
= 1 2222
* 2221 1
* 457 70
= 2230 2231
* 494 5
* 2233 1
* 494 59
= 2234 2235
all 2236
spec 86 240 1471
spec 2237 5 2238
spec 2232 17 2239
subst 2229 2220 2190 2240 2227
subst 2193 2220 2207 2228 2241
subst 2193 2207 2195 2218 2242
subst 2193 2195 2185 2205 2243
= 2186 2172
= 601 2223
spec 66 17 1471
spec 2246 5 2247
refl 2177
law 2249
subst 2245 69 2189 2248 2250
subst 2188 2190 2185 2244 2251
subst 2187 2177 2185 2252 2250
* 2189 240
* 2191 1
* 17 601
= 2255 2256
spec 2215 17 2216
spec 2257 240 2258
= 2182 2199
refl 2181
law 2261
subst 2260 69 2189 2248 2262
subst 2183 2254 2185 2259 2263
subst 2183 2185 2177 2253 2264
= 1 2182
= 239 2116
imp 2267 89
all 2268
imp 2269 89
+ 2121 127
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2278 89
imp 2114 2279
imp 2280 89
imp 2281 89
imp 372 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 169 1047
imp 2291 89
all 2292
imp 2293 89
imp 2294 396
all 2295
all 2296
s 1179
* 2298 5
s 2299
= 1478 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 457
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
imp 2313 89
imp 2297 2314
imp 2315 89
imp 2316 89
imp 372 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
+ 494 127
= 2326 902
= 240 0
imp 1752 2328
* 59 935
= 2330 17
imp 2331 89
imp 1146 2332
imp 2333 89
imp 2334 89
imp 1820 2335
imp 2336 89
imp 2337 89
imp 1796 2338
imp 2339 89
imp 2340 89
imp 1760 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 1758 2355
imp 2356 89
imp 2329 2357
imp 2358 89
= 1873 935
imp 2360 89
all 2361
imp 2362 89
= 457 0
imp 2363 2364
+ 935 1
= 2366 1036
imp 2367 89
all 2368
imp 2369 89
+ 1084 112
= 2371 1047
= 239 1771
imp 2373 89
all 2374
imp 2375 89
+ 1776 127
= 17 2377
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
imp 2376 2382
imp 2383 89
imp 2384 89
imp 1768 2385
imp 2386 89
imp 2387 89
imp 372 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
* 59 1036
= 2397 17
imp 2398 89
imp 1146 2399
imp 2400 89
imp 2401 89
imp 2396 2402
imp 2403 89
imp 2404 89
imp 1919 2405
imp 2406 89
imp 2407 89
imp 2372 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2370 2422
imp 2423 89
imp 2365 2424
imp 2425 89
+ 902 240
= 2427 935
= 1023 1087
imp 2429 89
all 2430
imp 2431 89
+ 1092 494
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2440 89
imp 1083 2441
imp 2442 89
imp 2443 89
imp 372 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
* 601 457
= 2453 127
imp 2073 2454
imp 2325 2455
imp 2452 2456
imp 2428 2457
imp 2426 2458
+ 2298 1
= 2460 1036
imp 2461 89
all 2462
imp 2463 89
= 494 0
imp 2464 2465
+ 1036 1
= 2467 1179
imp 2468 89
all 2469
imp 2470 89
+ 1047 112
= 2472 1076
v n19
= 169 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 396
all 2479
all 2480
s 1761
* 2482 5
s 2483
= 1046 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 240
= 17 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 89
imp 2481 2498
imp 2499 89
imp 2500 89
imp 372 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
= 239 1894
imp 2510 89
all 2511
imp 2512 89
+ 1899 127
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
imp 2521 89
imp 1891 2522
imp 2523 89
imp 2524 89
imp 372 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
* 59 1179
= 2534 17
imp 2535 89
imp 1146 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 2541 89
imp 2509 2542
imp 2543 89
imp 2544 89
imp 2473 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2471 2559
imp 2560 89
imp 2466 2561
imp 2562 89
+ 935 457
= 2564 1036
= 1624 1050
imp 2566 89
all 2567
imp 2568 89
+ 1055 902
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
imp 1045 2578
imp 2579 89
imp 2580 89
imp 372 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
* 59 494
= 2590 240
imp 1526 2591
imp 1112 2592
imp 2589 2593
imp 2565 2594
imp 2563 2595
all 2596
+ 1085 1
= 2598 1179
imp 2599 89
all 2600
imp 2601 89
= 902 0
imp 2602 2603
+ 1179 1
= 2605 1084
imp 2606 89
all 2607
imp 2608 89
+ 1076 112
= 2610 1038
v n20
= 169 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 396
all 2617
all 2618
s 1884
* 2620 5
s 2621
= 1046 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 240
= 17 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
imp 2619 2636
imp 2637 89
imp 2638 89
imp 372 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
= 239 2484
imp 2648 89
all 2649
imp 2650 89
+ 2489 127
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2651 2657
imp 2658 89
imp 2659 89
imp 2481 2660
imp 2661 89
imp 2662 89
imp 372 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
* 59 1084
= 2672 17
imp 2673 89
imp 1146 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 2647 2680
imp 2681 89
imp 2682 89
imp 2611 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2609 2697
imp 2698 89
imp 2604 2699
imp 2700 89
+ 1036 494
= 2702 1179
imp 1577 1148
imp 1696 2704
imp 1672 2705
imp 2703 2706
imp 2701 2707
all 2708
all 2709
+ 1048 1
= 2711 1084
imp 2712 89
all 2713
imp 2714 89
= 935 0
imp 2715 2716
+ 1084 1
= 2718 1047
imp 2719 89
all 2720
imp 2721 89
+ 1038 112
= 2723 1637
v n21
= 169 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 396
all 2730
all 2731
s 2474
* 2733 5
s 2734
= 1046 2735
imp 2736 89
all 2737
imp 2738 89
* 1 2735
+ 2740 240
= 17 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 2748 89
imp 2732 2749
imp 2750 89
imp 2751 89
imp 372 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
= 239 2622
imp 2761 89
all 2762
imp 2763 89
+ 2627 127
= 17 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2772 89
imp 2619 2773
imp 2774 89
imp 2775 89
imp 372 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
* 59 1047
= 2785 17
imp 2786 89
imp 1146 2787
imp 2788 89
imp 2789 89
imp 2784 2790
imp 2791 89
imp 2792 89
imp 2760 2793
imp 2794 89
imp 2795 89
imp 2724 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2722 2810
imp 2811 89
imp 2717 2812
imp 2813 89
imp 1146 2331
imp 1820 2815
imp 1796 2816
imp 1760 2817
imp 2814 2818
all 2819
all 2820
all 2821
+ 1645 1
= 2823 1047
imp 2824 89
all 2825
imp 2826 89
imp 2827 1028
+ 1047 1
= 2829 1076
imp 2830 89
all 2831
imp 2832 89
+ 1637 112
= 2834 1761
v n22
= 169 2836
imp 2837 89
all 2838
imp 2839 89
imp 2840 396
all 2841
all 2842
s 2612
* 2844 5
s 2845
= 1046 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 240
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
imp 2859 89
imp 2843 2860
imp 2861 89
imp 2862 89
imp 372 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 239 2735
imp 2872 89
all 2873
imp 2874 89
+ 2740 127
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 2732 2884
imp 2885 89
imp 2886 89
imp 372 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 1152
imp 2896 89
imp 2897 89
imp 2871 2898
imp 2899 89
imp 2900 89
imp 2835 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2833 2915
imp 2916 89
imp 2828 2917
imp 2918 89
imp 2396 1252
imp 1919 2920
imp 2372 2921
imp 2919 2922
all 2923
all 2924
all 2925
all 2926
+ 1769 1
= 2928 457
imp 2929 89
all 2930
imp 2931 89
imp 2932 1028
= 1030 1038
imp 2934 89
all 2935
imp 2936 89
= 1035 1884
v n23
= 169 2939
imp 2940 89
all 2941
imp 2942 89
imp 2943 396
all 2944
all 2945
s 2725
* 2947 5
s 2948
= 1046 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 240
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2962 89
imp 2946 2963
imp 2964 89
imp 2965 89
imp 372 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 1155
imp 2975 89
imp 2976 89
imp 2938 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2937 2991
imp 2992 89
imp 2933 2993
imp 2994 89
= 1177 1076
imp 2509 1253
imp 2996 2997
imp 2995 2998
all 2999
all 3000
all 3001
all 3002
all 3003
spec 1262 902 1471
spec 3004 494 3005
spec 2927 240 3006
spec 2822 127 3007
spec 2710 112 3008
spec 2597 17 3009
spec 2459 5 3010
mp 2359 3011 1471
mp 2327 3012 1471
mp 2325 3013 1471
mp 1348 3014 1471
mp 2290 3015 1471
subst 2266 2181 112 3016 2262
subst 2180 2181 2177 2265 3017
imp 1752 2364
imp 1820 2402
imp 3020 89
imp 3021 89
imp 1796 3022
imp 3023 89
imp 3024 89
imp 1760 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 1758 3039
imp 3040 89
imp 3019 3041
imp 3042 89
imp 2363 2465
imp 2396 2539
imp 3045 89
imp 3046 89
imp 1919 3047
imp 3048 89
imp 3049 89
imp 2372 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 2370 3064
imp 3065 89
imp 3044 3066
imp 3067 89
* 601 494
= 3069 127
imp 2073 3070
imp 2325 3071
imp 2452 3072
imp 2428 3073
imp 3068 3074
imp 2464 2603
imp 2533 2677
imp 3077 89
imp 3078 89
imp 2509 3079
imp 3080 89
imp 3081 89
imp 2473 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 2471 3096
imp 3097 89
imp 3076 3098
imp 3099 89
= 1147 240
imp 1526 3101
imp 1112 3102
imp 2589 3103
imp 2565 3104
imp 3100 3105
all 3106
imp 2602 2716
imp 2671 2790
imp 3109 89
imp 3110 89
imp 2647 3111
imp 3112 89
imp 3113 89
imp 2611 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 2609 3128
imp 3129 89
imp 3108 3130
imp 3131 89
imp 1577 2331
imp 1696 3133
imp 1672 3134
imp 2703 3135
imp 3132 3136
all 3137
all 3138
= 1036 0
imp 2715 3140
* 59 1076
= 3142 17
imp 3143 89
imp 1146 3144
imp 3145 89
imp 3146 89
imp 2784 3147
imp 3148 89
imp 3149 89
imp 2760 3150
imp 3151 89
imp 3152 89
imp 2724 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 2722 3167
imp 3168 89
imp 3141 3169
imp 3170 89
imp 1146 2398
imp 1820 3172
imp 1796 3173
imp 1760 3174
imp 3171 3175
all 3176
all 3177
all 3178
spec 2927 457 3006
spec 3179 127 3180
spec 3139 112 3181
spec 3107 17 3182
spec 3075 5 3183
mp 3043 3184 1471
mp 2327 3185 1471
mp 2325 3186 1471
mp 1348 3187 1471
mp 2290 3188 1471
subst 2179 112 2177 3018 3189
* 5 2208
= 1 2178
* 2189 457
spec 2257 457 2258
* 1 494
= 2178 3195
refl 2176
law 3197
subst 3196 69 2189 2248 3198
subst 2179 3193 3191 3194 3199
subst 3192 2176 3191 3200 3198
* 457 2189
* 494 2191
= 3203 1
* 5 2221
* 494 112
* 17 3206
= 3207 70
= 2171 3195
spec 66 457 1471
spec 3209 17 3210
refl 3205
law 3212
subst 3208 2221 2208 3211 3213
* 5 457
* 3215 17
* 17 494
* 3217 1
* 17 2171
= 3218 3219
spec 2215 457 2216
spec 3220 17 3221
* 457 5
* 3223 17
* 494 17
* 3225 112
= 3226 2223
spec 3209 5 3210
refl 3224
law 3229
subst 3227 3223 3215 3228 3230
= 1 3226
* 3225 1
* 494 70
= 3233 3234
* 902 5
* 3236 1
* 902 59
= 3237 3238
all 3239
spec 86 457 1471
spec 3240 5 3241
spec 3235 17 3242
subst 3232 3224 3202 3243 3230
subst 3204 3224 3216 3231 3244
subst 3204 3216 3205 3222 3245
subst 3204 3205 3191 3214 3246
= 2174 2171
* 457 69
refl 3249
law 3250
subst 3248 69 2189 2248 3251
subst 2175 3202 3191 3247 3252
subst 2175 3191 2176 3201 3253
subst 2175 2176 2177 3190 3254
subst 2173 69 193 1471 3255
mp 2158 2170 3256
mp 2155 1471 3257
intro 3258
gen 3259
mp 2085 2154 3260
intro 3261
dne 3262
mp 2082 1471 3263
intro 3264
gen 3265
mp 2080 2081 3266
intro 3267
dne 3268
mp 2078 1471 3269
intro 3270
gen 3271
mp 2075 2076 3272
intro 3273
dne 3274
mp 2077 1471 3275
intro 3276
gen 3277
mp 2075 2076 3278
intro 3279
dne 3280
mp 37 1471 3281
intro 3282
gen 3283
mp 1310 2049 3284
intro 3285
dne 3286
mp 104 1471 3287
intro 3288
= 1046 127
imp 3290 89
all 3291
imp 3292 89
imp 3293 191
= 128 240
imp 3295 89
all 3296
imp 3297 89
+ 494 112
= 3299 902
= 1046 2300
imp 3301 89
all 3302
imp 3303 89
+ 2305 240
= 17 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3304 3310
imp 3311 89
imp 3312 89
imp 2297 3313
imp 3314 89
imp 3315 89
imp 372 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 1553 1272
imp 3325 89
imp 3326 89
imp 3324 3327
imp 3328 89
imp 3329 89
imp 3300 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3298 3344
imp 3345 89
imp 3294 3346
imp 3347 89
imp 3348 191
imp 3293 3349
= 1478 17
imp 3351 89
all 3352
imp 3353 89
imp 3354 191
= 25 457
imp 3356 89
all 3357
imp 3358 89
= 1177 935
= 1046 1087
imp 3361 89
all 3362
imp 3363 89
+ 1092 240
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
imp 3372 89
imp 1083 3373
imp 3374 89
imp 3375 89
imp 372 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3384 1275
imp 3385 89
imp 3386 89
imp 3360 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3359 3401
imp 3402 89
imp 3355 3403
imp 3404 89
imp 3405 191
imp 3354 3406
all 3407
spec 1300 112 1471
spec 3408 17 3409
spec 3350 1 3410
mp 1305 3411 1471
mp 1427 3412 1471
subst 1591 1 0 3413 1974
spec 3350 5 3410
mp 1305 3415 1471
mp 1402 3416 1471
subst 1527 0 1 3414 3417
mp 104 1471 3418
intro 3419
mp 2036 3289 3420
intro 3421
dne 3422
intro 3423
intro 3424
gen 3425
gen 3426
gen 3427
gen 3428
mp 1433 2035 3429
intro 3430
mp 1268 1471 1471
intro 3432
intro 3433
mp 1295 1471 3434
intro 3435
dne 3436
mp 1267 3437 1471
intro 3438
intro 3439
gen 3440
gen 3441
gen 3442
mp 1301 3431 3443
intro 3444
mp 1173 1471 1471
intro 3446
intro 3447
mp 1175 1471 3448
intro 3449
dne 3450
spec 1032 112 1471
mp 1178 3452 1471
intro 3453
mp 1034 3451 3454
= 2181 112
= 2182 127
* 1475 494
= 3458 240
* 240 127
* 3460 902
= 3461 457
* 457 240
* 3463 935
= 3464 1
= 1 494
= 1748 1050
imp 3467 89
all 3468
imp 3469 89
+ 1055 935
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3478 89
imp 1045 3479
imp 3480 89
imp 3481 89
imp 372 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
= 1873 1647
imp 3491 89
all 3492
imp 3493 89
+ 1652 1036
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3494 3500
imp 3501 89
imp 3502 89
imp 1644 3503
imp 3504 89
imp 3505 89
imp 372 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
= 400 1647
imp 3515 89
all 3516
imp 3517 89
+ 1652 112
= 17 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3518 3524
imp 3525 89
imp 3526 89
imp 1644 3527
imp 3528 89
imp 3529 89
imp 372 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
= 494 1
imp 3538 3539
imp 3514 3540
= 400 1771
imp 3542 89
all 3543
imp 3544 89
+ 1776 112
= 17 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3545 3551
imp 3552 89
imp 3553 89
imp 1768 3554
imp 3555 89
imp 3556 89
imp 372 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 104
imp 2396 3566
all 3567
spec 567 1036 1471
spec 3568 457 3569
spec 3541 17 3570
mp 3490 3571 1471
mp 1075 3572 1471
refl 457
law 3574
subst 3466 457 17 3573 3575
* 1 240
* 3577 935
= 3578 112
= 1 457
= 1624 1087
imp 3581 89
all 3582
imp 3583 89
+ 1092 902
= 17 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3592 89
imp 1083 3593
imp 3594 89
imp 3595 89
imp 372 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
= 400 1050
imp 3605 89
all 3606
imp 3607 89
+ 1055 112
= 17 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 3608 3614
imp 3615 89
imp 3616 89
imp 1045 3617
imp 3618 89
imp 3619 89
imp 372 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
= 457 1
imp 3628 3629
imp 3490 3630
imp 3538 104
imp 1820 3632
all 3633
spec 567 935 1471
spec 3634 240 3635
spec 3631 5 3636
mp 3604 3637 1471
mp 1112 3638 1471
refl 240
law 3640
subst 3580 240 5 3639 3641
* 70 935
= 3643 112
= 1 240
= 1023 1323
imp 3646 89
all 3647
imp 3648 89
+ 1328 494
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 89
imp 1320 3658
imp 3659 89
imp 3660 89
imp 372 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
= 1624 2300
imp 3670 89
all 3671
imp 3672 89
+ 2305 902
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 89
imp 2297 3682
imp 3683 89
imp 3684 89
imp 372 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
= 400 2300
imp 3694 89
all 3695
imp 3696 89
+ 2305 112
= 17 3698
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
imp 3697 3703
imp 3704 89
imp 3705 89
imp 2297 3706
imp 3707 89
imp 3708 89
imp 372 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 1474
imp 3693 3718
= 400 1087
imp 3720 89
all 3721
imp 3722 89
+ 1092 112
= 17 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 3731 89
imp 1083 3732
imp 3733 89
imp 3734 89
imp 372 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 104
imp 1112 3744
all 3745
spec 567 494 1471
spec 3746 127 3747
spec 3719 1 3748
mp 3669 3749 1471
imp 800 396
all 3751
all 3752
* 261 5
s 3754
= 239 3755
imp 3756 89
all 3757
imp 3758 89
* 1 3755
+ 3760 127
= 17 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3759 3766
imp 3767 89
imp 3768 89
imp 3753 3769
imp 3770 89
imp 3771 89
imp 372 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
+ 935 494
= 1035 3781
+ 1 127
+ 1 902
= 3783 3784
= 127 902
imp 3785 3786
+ 1 240
= 3788 13
= 240 5
imp 3789 3790
all 3791
spec 46 112 1471
spec 3792 494 3793
spec 3787 935 3794
+ 1036 127
= 3796 1
+ 1036 902
= 1 3798
refl 3781
law 3800
subst 3799 3781 1036 1471 3801
subst 3797 1036 3781 3802 1471
mp 3782 3795 3803
subst 3780 112 494 3804 1471
mp 1577 3750 3805
refl 127
law 3807
subst 3645 127 1 3806 3808
subst 3644 1 127 3809 1471
subst 3579 5 240 3642 3810
subst 3465 17 457 3576 3811
intro 3812
mp 1148 1471 1471
intro 3814
intro 3815
mp 1150 1471 3816
intro 3817
dne 3818
mp 1148 3813 3819
intro 3820
mp 1146 1471 1471
intro 3822
intro 3823
mp 1150 1471 3824
intro 3825
dne 3826
mp 1146 3821 3827
intro 3828
mp 1151 1471 1471
intro 3830
intro 3831
mp 1153 1471 3832
intro 3833
dne 3834
mp 1151 3829 3835
intro 3836
mp 1112 1471 1471
intro 3838
intro 3839
mp 1153 1471 3840
intro 3841
dne 3842
mp 1112 3837 3843
intro 3844
mp 1154 1471 1471
intro 3846
intro 3847
mp 1156 1471 3848
intro 3849
dne 3850
mp 1154 3845 3851
intro 3852
mp 1075 1471 1471
intro 3854
intro 3855
mp 1156 1471 3856
intro 3857
dne 3858
mp 1075 3853 3859
intro 3860
mp 1157 1471 1471
intro 3862
intro 3863
mp 1159 1471 3864
intro 3865
dne 3866
mp 1157 3861 3867
intro 3868
mp 1037 1471 1471
intro 3870
intro 3871
mp 1159 1471 3872
intro 3873
dne 3874
mp 1037 3869 3875
intro 3876
mp 1160 3877 1471
mp 3462 1471 3878
intro 3879
gen 3880
mp 1162 1471 3881
intro 3882
dne 3883
mp 3459 1471 3884
intro 3885
gen 3886
mp 1165 1471 3887
intro 3888
dne 3889
mp 3457 1471 3890
intro 3891
gen 3892
mp 1168 1471 3893
intro 3894
dne 3895
mp 3456 1471 3896
intro 3897
gen 3898
mp 1171 3455 3899
intro 3900
dne 3901
intro 3902
intro 3903
intro 3904
intro 3905
intro 3906
gen 3907
gen 3908
gen 3909
gen 3910
gen 3911
gen 3912
gen 3913
mp 1263 3445 3914
intro 3915
imp 493 592
all 3917
imp 1020 3918
all 3919
imp 424 592
all 3921
ind 1020
spec 426 1 1471
mp 424 3924 1471
subst 1591 1 51 3925 1974
spec 432 0 1471
subst 592 51 1 3926 3927
intro 3928
gen 3929
mp 3922 3923 3930
= 169 1022
imp 3932 89
all 3933
imp 3934 89
imp 3935 396
all 3936
all 3937
s 241
* 3939 5
s 3940
= 400 3941
imp 3942 89
all 3943
imp 3944 89
* 1 3941
+ 3946 112
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3945 3952
imp 3953 89
imp 3954 89
imp 3938 3955
imp 3956 89
imp 3957 89
imp 372 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
= 5 266
imp 3967 89
imp 1146 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3966 3973
spec 538 5 1471
spec 3974 1 3975
mp 493 3976 1471
subst 1477 5 529 1471 1587
= 428 261
imp 3979 89
all 3980
imp 3981 89
= 428 238
imp 3983 89
all 3984
imp 3985 89
= 428 246
imp 3987 89
all 3988
imp 3989 89
imp 592 3990
imp 3986 3991
spec 599 168 1471
spec 3992 1 3993
spec 432 17 1471
mp 3982 3994 3995
imp 1146 592
spec 3997 1 1471
mp 528 3998 1471
mp 592 3996 3999
subst 592 529 5 3978 4000
intro 4001
mp 530 1471 1471
intro 4003
intro 4004
mp 532 1471 4005
intro 4006
dne 4007
mp 530 4002 4008
intro 4009
mp 528 1471 1471
intro 4011
intro 4012
mp 532 1471 4013
intro 4014
dne 4015
mp 528 4010 4016
intro 4017
mp 533 4018 1471
mp 588 1471 4019
intro 4020
gen 4021
mp 535 3977 4022
intro 4023
dne 4024
intro 4025
gen 4026
intro 4027
gen 4028
mp 3920 3931 4029
mp 1021 3916 4030
intro 4031
imp 493 89
all 4033
imp 4034 89
imp 1017 4035
all 4036
imp 424 89
all 4038
imp 4039 89
ind 1017
spec 4038 51 1471
mp 584 4042 1471
intro 4043
mp 4040 4041 4044
imp 3966 89
all 4046
imp 4047 89
spec 4046 58 1471
* 241 112
s 4050
+ 4051 1
= 4052 3941
imp 4053 89
all 4054
imp 4055 89
+ 3946 4050
= 17 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4056 4062
imp 4063 89
imp 4064 89
imp 3938 4065
imp 4066 89
imp 4067 89
imp 372 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 528 4076
spec 1013 5 1471
spec 4077 1 4078
mp 984 4079 1471
mp 1011 4049 4080
intro 4081
mp 4048 1471 4082
intro 4083
gen 4084
mp 1016 1471 4085
intro 4086
dne 4087
intro 4088
gen 4089
mp 4037 4045 4090
mp 1018 4032 4091
intro 4092
* 241 127
s 4094
+ 4095 1
= 4096 3941
imp 4097 89
all 4098
imp 4099 89
+ 3946 4094
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4100 4106
imp 4107 89
imp 4108 89
imp 3938 4109
imp 4110 89
imp 4111 89
imp 372 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
= 169 1222
imp 4121 89
all 4122
imp 4123 89
imp 4124 396
all 4125
all 4126
* 458 240
s 4128
+ 4129 1
s 458
* 4131 5
s 4132
= 4130 4133
imp 4134 89
all 4135
imp 4136 89
* 1 4133
+ 4138 4128
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4137 4144
imp 4145 89
imp 4146 89
imp 4127 4147
imp 4148 89
imp 4149 89
imp 372 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
= 7 685
imp 4159 89
all 4160
imp 4161 89
* 1 685
+ 4163 5
= 457 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
imp 4171 307
imp 4124 4172
all 4173
all 4174
imp 4175 89
imp 4146 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
s 1022
* 4184 5
s 4185
= 400 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 112
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
= 169 1187
imp 4200 89
all 4201
imp 4202 89
imp 815 307
imp 4203 4204
all 4205
all 4206
imp 4207 89
imp 4199 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
* 261 17
= 935 904
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 901 4222
imp 4223 89
imp 4224 307
imp 895 4225
all 4226
all 4227
imp 4228 89
imp 891 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
all 4237
all 4238
spec 927 5 1471
spec 4239 1 4240
spec 925 261 4241
spec 4216 4217 4242
imp 4203 396
all 4244
all 4245
* 1022 457
s 4247
+ 4248 1
= 4249 4186
imp 4250 89
all 4251
imp 4252 89
+ 4191 4247
= 17 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
imp 4261 89
imp 4246 4262
imp 4263 89
imp 4264 89
imp 372 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
= 169 1321
imp 4274 89
all 4275
imp 4276 89
imp 4277 396
all 4278
all 4279
* 1222 494
s 4281
+ 4282 1
s 1222
* 4284 5
s 4285
= 4283 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 4281
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 89
imp 4280 4300
imp 4301 89
imp 4302 89
imp 372 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
= 112 365
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 363 4316
imp 4317 89
= 240 300
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 298 4323
imp 4324 89
= 240 388
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 386 4330
imp 4331 89
imp 4325 4332
imp 4203 4333
all 4334
all 4335
= 112 4254
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 4253 4341
imp 4342 89
imp 4343 89
imp 4336 4344
imp 4345 89
imp 4346 89
imp 4318 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
spec 4309 5 1471
spec 4350 1 1471
* 51 112
s 4355
= 357 4356
imp 4357 89
all 4358
imp 4359 89
* 1 4356
+ 4361 51
= 127 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4360 4367
imp 4368 89
= 428 458
imp 4370 89
all 4371
imp 4372 89
= 428 1022
imp 4374 89
all 4375
imp 4376 89
* 51 127
s 4378
= 7 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 5
= 240 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
* 51 17
s 4393
= 7 4394
imp 4395 89
all 4396
imp 4397 89
* 1 4394
+ 4399 5
= 112 4400
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 4398 4405
imp 4406 89
imp 4392 4407
imp 4377 4408
spec 4174 0 1471
spec 4409 51 4410
spec 432 240 1471
mp 4373 4411 4412
mp 4369 4413 1471
mp 372 1471 4414
= 5 494
imp 4416 89
* 380 240
s 4418
= 379 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 377
= 457 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
+ 380 1
= 4433 1222
imp 4434 89
all 4435
imp 4436 89
s 261
+ 4438 1
= 4439 1187
imp 4440 89
all 4441
imp 4442 89
* 4438 457
s 4444
= 7 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 5
= 494 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
* 4438 127
s 4459
= 7 4460
imp 4461 89
all 4462
imp 4463 89
* 1 4460
+ 4465 5
= 240 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4464 4471
imp 4472 89
imp 4458 4473
imp 4443 4474
imp 911 4171
imp 4277 4476
all 4477
spec 4478 6 1471
spec 4475 58 4479
= 400 5
imp 4481 89
all 4482
imp 4483 89
= 4439 6
imp 4485 89
all 4486
imp 4487 89
imp 4484 4488
spec 175 6 1471
spec 4489 494 4490
mp 1116 4491 1471
mp 4437 4480 4492
= 400 935
imp 4494 89
all 4495
imp 4496 89
* 261 457
s 4498
= 7 4499
imp 4500 89
all 4501
imp 4502 89
* 1 4499
+ 4504 5
= 494 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4503 4510
imp 4511 89
+ 3755 1
= 4513 4445
imp 4514 89
all 4515
imp 4516 89
+ 4450 3754
= 494 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4512 4525
imp 4497 4526
* 380 494
s 4528
= 379 4529
imp 4530 89
all 4531
imp 4532 89
* 1 4529
+ 4534 377
= 902 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 4533 4540
imp 4541 89
imp 911 4542
imp 1218 4543
all 4544
spec 4545 5 1471
spec 4527 1 4546
mp 1116 4547 1471
all 4478
= 169 2298
imp 4550 89
all 4551
imp 4552 89
imp 4553 945
all 4554
all 4555
= 400 1187
imp 4557 89
all 4558
imp 4559 89
imp 348 4512
imp 4560 4561
imp 4556 4562
= 169 1085
imp 4564 89
all 4565
imp 4566 89
* 168 935
s 4568
= 7 4569
imp 4570 89
all 4571
imp 4572 89
* 1 4569
+ 4574 5
= 1036 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4573 4580
imp 4581 89
imp 4582 911
imp 4567 4583
all 4584
all 4585
imp 4171 911
imp 4277 4587
imp 4586 4588
all 4589
* 168 1036
s 4591
= 7 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 5
= 1179 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
imp 4605 944
imp 800 4606
all 4607
all 4608
imp 815 944
imp 952 4610
imp 4609 4611
all 4612
all 4613
* 168 1179
s 4615
= 7 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 5
= 1084 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
= 1036 808
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 806 4634
imp 4635 89
imp 4629 4636
imp 800 4637
all 4638
all 4639
= 902 856
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 854 4645
imp 4646 89
imp 4647 4582
imp 952 4648
imp 4640 4649
all 4650
all 4651
all 4652
* 168 1084
s 4654
= 7 4655
imp 4656 89
all 4657
imp 4658 89
* 1 4655
+ 4660 5
= 1047 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4659 4666
imp 4667 89
imp 4668 815
imp 800 4669
all 4670
all 4671
imp 959 4605
imp 952 4673
imp 4672 4674
all 4675
all 4676
all 4677
all 4678
= 1076 937
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 934 4684
imp 4685 89
imp 4686 815
imp 800 4687
all 4688
all 4689
= 1084 808
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 806 4695
imp 4696 89
imp 959 4697
imp 952 4698
imp 4690 4699
all 4700
all 4701
all 4702
all 4703
all 4704
spec 968 240 1471
spec 4705 127 4706
spec 4679 112 4707
spec 4653 17 4708
spec 4614 1022 4709
spec 4590 5 4710
spec 4563 1 4711
mp 4549 4712 1471
mp 4124 4713 1471
mp 307 4714 1471
mp 4171 4548 4715
mp 4432 4493 4716
intro 4717
= 25 902
imp 4719 89
all 4720
imp 4721 89
imp 1527 89
imp 4723 4484
imp 121 4724
spec 210 5 1471
spec 4725 494 4726
= 400 6
imp 4728 89
all 4729
imp 4730 89
imp 4731 121
spec 615 5 1471
spec 4732 494 4733
mp 4124 4734 1471
mp 4722 4727 4735
mp 4417 4736 1471
mp 1116 4718 4737
mp 395 1471 4738
intro 4739
* 6 17
s 4741
+ 4742 1
s 6
* 4744 127
s 4745
= 4743 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 4741
= 240 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
subst 1477 5 494 1471 1587
+ 1189 1
s 1187
* 4762 127
s 4763
= 4761 4764
imp 4765 89
all 4766
imp 4767 89
* 1 4764
+ 4769 1188
= 240 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4768 4775
imp 4776 89
* 1222 112
s 4778
= 7 4779
imp 4780 89
all 4781
imp 4782 89
* 1 4779
+ 4784 5
= 127 4785
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 4783 4790
imp 4791 89
= 1023 4779
imp 4793 89
all 4794
imp 4795 89
+ 4784 494
= 127 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4796 4802
imp 4803 89
* 1187 127
s 4805
= 1624 4806
imp 4807 89
all 4808
imp 4809 89
* 1 4806
+ 4811 902
= 240 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4810 4817
imp 4818 89
= 7 4806
imp 4820 89
all 4821
imp 4822 89
+ 4811 5
= 240 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 3539
imp 4819 4832
* 1321 240
s 4834
= 169 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 17
= 457 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
= 7 4835
imp 4849 89
all 4850
imp 4851 89
+ 4840 5
= 457 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4852 4858
imp 4859 89
imp 4860 104
imp 4848 4861
all 4862
= 169 4499
imp 4864 89
all 4865
imp 4866 89
+ 4504 17
= 494 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4867 4873
imp 4874 89
imp 4512 104
imp 4875 4876
all 4877
all 4878
= 902 329
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 327 4884
imp 4885 89
= 902 341
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 340 4891
imp 4892 89
imp 4893 104
imp 4886 4894
all 4895
all 4896
all 4897
spec 354 112 1471
spec 4898 17 4899
spec 4879 494 4900
spec 4863 457 4901
spec 4833 1 4902
* 1222 240
s 4904
= 1023 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 494
= 457 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
= 1624 1222
imp 4919 89
all 4920
imp 4921 89
= 1748 1187
imp 4923 89
all 4924
imp 4925 89
* 1187 457
s 4927
= 7 4928
imp 4929 89
all 4930
imp 4931 89
* 1 4928
+ 4933 5
= 494 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4932 4939
imp 4940 89
imp 4941 4831
imp 4926 4942
spec 4478 494 1471
spec 4943 457 4944
spec 92 1022 1471
mp 4922 4945 4946
mp 4918 4947 1471
mp 4804 4903 4948
= 169 729
imp 4950 89
all 4951
imp 4952 89
* 1 729
+ 4954 17
= 240 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4953 4960
imp 4961 89
subst 4962 5 494 1471 1471
mp 4792 4949 4963
subst 4777 457 1 4964 1471
subst 4759 494 5 4760 4965
mp 395 1471 4966
intro 4967
mp 4417 4740 4968
intro 4969
dne 4970
intro 4971
intro 4972
gen 4973
gen 4974
mp 4127 1471 4975
mp 4146 4976 1471
intro 4977
mp 4149 4415 4978
intro 4979
mp 4152 4354 4980
intro 4981
mp 4352 4353 4982
intro 4983
intro 4984
mp 4175 1471 1471
intro 4986
intro 4987
mp 4177 1471 4988
intro 4989
dne 4990
mp 4175 4985 4991
intro 4992
mp 4146 1471 1471
intro 4994
intro 4995
mp 4177 1471 4996
intro 4997
dne 4998
mp 4146 4993 4999
intro 5000
mp 4178 5001 1471
mp 4311 1471 5002
intro 5003
gen 5004
mp 4180 1471 5005
intro 5006
dne 5007
mp 4273 1471 5008
intro 5009
gen 5010
mp 4183 4243 5011
intro 5012
dne 5013
intro 5014
mp 891 1471 1471
intro 5016
intro 5017
mp 974 1471 5018
intro 5019
dne 5020
mp 891 5015 5021
intro 5022
mp 972 1471 1471
intro 5024
intro 5025
mp 974 1471 5026
intro 5027
dne 5028
mp 972 5023 5029
intro 5030
mp 975 1471 1471
intro 5032
intro 5033
mp 977 1471 5034
intro 5035
dne 5036
mp 975 5031 5037
intro 5038
mp 372 1471 1471
intro 5040
intro 5041
mp 977 1471 5042
intro 5043
dne 5044
mp 372 5039 5045
intro 5046
mp 978 5047 1471
mp 4158 1471 5048
intro 5049
gen 5050
mp 980 1471 5051
intro 5052
dne 5053
mp 4120 1471 5054
intro 5055
gen 5056
mp 983 1471 5057
intro 5058
dne 5059
intro 5060
gen 5061
gen 5062
mp 1014 4093 5063
intro 5064
* 261 494
s 5066
= 7 5067
imp 5068 89
all 5069
imp 5070 89
* 1 5067
+ 5072 5
= 902 5073
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
imp 5071 5078
imp 5079 89
imp 5080 89
all 5081
imp 944 89
all 5083
imp 5084 89
= 1036 300
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 298 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
all 5095
spec 455 457 1471
spec 5096 240 5097
spec 5085 5 5098
= 169 5067
imp 5100 89
all 5101
imp 5102 89
+ 5072 17
= 902 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
* 238 902
s 5112
= 7 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 5
= 935 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
= 169 688
imp 5127 89
all 5128
imp 5129 89
* 1 688
+ 5131 17
= 457 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
= 7 688
imp 5140 89
all 5141
imp 5142 89
+ 5131 5
= 457 5144
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
imp 5143 5149
imp 5150 89
* 238 457
s 5152
= 169 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 17
= 494 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
= 7 5153
imp 5167 89
all 5168
imp 5169 89
+ 5158 5
= 494 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
imp 5178 104
imp 5166 5179
* 241 494
s 5181
= 169 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 17
= 902 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
= 7 5182
imp 5196 89
all 5197
imp 5198 89
+ 5187 5
= 902 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 104
imp 5195 5208
all 5209
* 261 902
s 5211
= 169 5212
imp 5213 89
all 5214
imp 5215 89
* 1 5212
+ 5217 17
= 935 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5216 5223
imp 5224 89
= 7 5212
imp 5226 89
all 5227
imp 5228 89
+ 5217 5
= 935 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5229 5235
imp 5236 89
imp 5237 104
imp 5225 5238
all 5239
all 5240
= 1036 329
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 327 5246
imp 5247 89
= 1036 341
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 340 5253
imp 5254 89
imp 5255 104
imp 5248 5256
all 5257
all 5258
all 5259
spec 354 240 1471
spec 5260 127 5261
spec 5241 17 5262
spec 5210 1 5263
spec 5180 5 5264
= 400 127
imp 5266 89
all 5267
imp 5268 89
= 239 240
imp 5270 89
all 5271
imp 5272 89
imp 5126 5178
imp 5273 5274
imp 895 4583
all 5276
spec 5277 17 1471
spec 5275 1 5278
mp 5269 5279 1471
mp 5080 5280 1471
mp 5151 5265 5281
mp 5139 5282 1471
subst 5126 1 5 5283 1471
mp 5111 1471 5284
intro 5285
gen 5286
mp 5082 5099 5287
intro 5288
dne 5289
intro 5290
intro 5291
intro 5292
gen 5293
gen 5294
gen 5295
gen 5296
gen 5297
gen 5298
gen 5299
mp 969 5065 5300
intro 5301
imp 672 631
imp 592 5303
all 5304
+ 240 17
+ 5306 1
= 5307 5
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5305 5312
imp 5313 89
imp 5314 89
imp 592 5315
imp 5316 89
imp 5317 89
all 5318
+ 1312 1
= 5320 5
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 634 5325
imp 5326 89
imp 5327 89
imp 592 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
spec 644 113 1471
spec 5333 5 5334
imp 944 307
imp 498 5336
all 5337
all 5338
imp 5339 89
imp 551 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 911 863
imp 895 5349
all 5350
all 5351
imp 5352 89
all 5353
+ 240 1
= 5355 5
imp 5356 89
all 5357
imp 5358 89
imp 2045 631
imp 592 5360
all 5361
= 1030 5
imp 5363 89
all 5364
imp 5365 89
imp 944 863
imp 498 5367
all 5368
all 5369
imp 5370 89
all 5371
imp 5372 89
imp 5366 5373
imp 5362 5374
imp 592 5375
= 1630 5
imp 5377 89
all 5378
imp 5379 89
imp 4582 863
imp 800 5381
all 5382
all 5383
imp 5384 89
all 5385
imp 5386 89
imp 5380 5387
imp 634 5388
imp 592 5389
all 5390
= 1754 5
imp 5392 89
all 5393
imp 5394 89
= 1179 808
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 806 5400
imp 5401 89
imp 5402 863
imp 800 5403
all 5404
all 5405
imp 5406 89
all 5407
imp 5408 89
imp 5395 5409
imp 634 5410
imp 592 5411
all 5412
all 5413
spec 876 127 1471
spec 5414 112 5415
spec 5391 17 5416
spec 5376 1 5417
mp 592 5418 1471
mp 5305 5419 1471
= 5355 5306
imp 5421 89
all 5422
imp 5423 89
= 1030 1312
imp 5425 89
all 5426
imp 5427 89
imp 5324 5366
imp 5428 5429
= 1630 17
imp 5431 89
all 5432
imp 5433 89
imp 108 5380
imp 5434 5435
all 5436
+ 127 5
spec 125 127 1471
spec 5437 5438 5439
spec 5430 1 5440
= 5438 5438
spec 5422 5 1471
refl 5438
law 5444
mp 5442 5443 5445
intro 5446
mp 5424 5441 5447
mp 5311 5448 1471
mp 5359 5420 5449
= 1046 1121
imp 5451 89
all 5452
imp 5453 89
+ 1126 240
= 17 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5454 5460
imp 5461 89
imp 4582 307
imp 1116 5463
all 5464
all 5465
imp 5466 89
imp 5462 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
= 239 4051
imp 5476 89
all 5477
imp 5478 89
* 1 4051
+ 5480 127
= 5 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
= 127 4164
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 4162 5493
imp 5494 89
= 112 4164
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 4162 5500
imp 5501 89
imp 5495 5502
imp 498 5503
all 5504
all 5505
imp 5506 89
imp 5488 5507
imp 5508 89
imp 5509 89
all 5510
imp 2045 720
imp 592 5512
all 5513
= 8 457
imp 5515 89
all 5516
imp 5517 89
imp 5518 786
imp 592 5519
all 5520
* 458 127
s 5522
= 169 5523
imp 5524 89
all 5525
imp 5526 89
* 1 5523
+ 5528 17
= 5 5529
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 5527 5534
imp 5535 89
= 240 808
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 806 5541
imp 5542 89
imp 5543 822
imp 1116 5544
all 5545
all 5546
imp 5547 89
imp 5536 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 627 5553
imp 5521 5554
imp 782 5555
imp 627 676
imp 592 5557
all 5558
= 5 5132
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5130 5564
imp 5565 89
= 457 904
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 901 5571
imp 5572 89
= 112 904
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 901 5578
imp 5579 89
imp 5573 5580
imp 800 5581
all 5582
all 5583
imp 5584 89
imp 5566 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 672 5590
imp 5559 5591
imp 668 5592
all 5593
spec 838 1 1471
spec 837 5 5595
spec 5594 112 5596
spec 5556 17 5597
mp 588 5598 1471
mp 5514 5599 1471
= 5320 17
imp 5601 89
all 5602
imp 5603 89
= 113 1312
imp 5605 89
all 5606
imp 5607 89
= 128 2326
imp 5609 89
all 5610
imp 5611 89
+ 2326 1
= 5613 5
imp 5614 89
all 5615
imp 5616 89
imp 5617 848
imp 5612 5618
= 5355 17
imp 5620 89
all 5621
imp 5622 89
imp 108 5359
imp 5623 5624
all 5625
spec 125 17 1471
spec 5626 5306 5627
spec 5619 5 5628
+ 17 240
= 5630 5306
spec 5606 240 1471
+ 1 112
= 113 5633
spec 15 17 1471
spec 5634 240 5635
mp 5631 5632 5636
intro 5637
mp 5608 5629 5638
mp 5604 5639 1471
mp 117 5600 5640
= 1478 2116
imp 5642 89
all 5643
imp 5644 89
+ 2121 457
= 17 5646
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 5645 5651
imp 5652 89
imp 4605 307
imp 2111 5654
all 5655
all 5656
imp 5657 89
imp 5653 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
spec 5664 1 1471
imp 944 5502
imp 498 5668
all 5669
all 5670
imp 5671 89
imp 5488 5672
imp 5673 89
spec 5470 17 1471
mp 5488 1471 1471
= 400 902
imp 5677 89
all 5678
imp 5679 89
= 240 4505
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 4503 5685
imp 5686 89
= 127 4505
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 4503 5692
imp 5693 89
imp 5687 5694
imp 5680 5695
= 240 904
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 901 5701
imp 5702 89
imp 5573 5703
imp 2111 5704
all 5705
spec 5706 5 1471
spec 5696 1 5707
mp 498 5708 1471
* 261 935
s 5710
= 7 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 5
= 1036 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5724 5687
imp 5680 5725
imp 4605 5573
imp 2111 5727
all 5728
spec 5729 5 1471
spec 5726 1 5730
mp 498 5731 1471
mp 944 5732 1471
mp 5495 5709 5733
intro 5734
intro 5735
gen 5736
gen 5737
mp 5671 5676 5738
intro 5739
mp 5674 5675 5740
intro 5741
mp 5472 5667 5742
intro 5743
intro 5744
mp 5506 1471 1471
intro 5746
intro 5747
mp 5508 1471 5748
intro 5749
dne 5750
mp 5506 5745 5751
intro 5752
intro 5676
intro 5754
mp 5508 1471 5755
intro 5756
dne 5757
mp 5488 5753 5758
intro 5759
mp 5509 5760 1471
mp 5666 1471 5761
intro 5762
gen 5763
mp 5511 5641 5764
intro 5765
dne 5766
mp 5475 1471 5767
intro 5768
gen 5769
mp 5354 5450 5770
intro 5771
dne 5772
intro 5773
mp 5311 1471 1471
intro 5775
intro 5776
mp 5313 1471 5777
intro 5778
dne 5779
mp 5311 5774 5780
intro 5781
mp 5305 1471 1471
intro 5783
intro 5784
mp 5313 1471 5785
intro 5786
dne 5787
mp 5305 5782 5788
intro 5789
mp 5314 1471 1471
intro 5791
intro 5792
mp 5316 1471 5793
intro 5794
dne 5795
mp 5314 5790 5796
intro 5797
mp 592 1471 1471
intro 5799
intro 5800
mp 5316 1471 5801
intro 5802
dne 5803
mp 592 5798 5804
intro 5805
mp 5317 5806 1471
mp 5348 1471 5807
intro 5808
gen 5809
mp 5319 5335 5810
intro 5811
dne 5812
gen 5813
gen 5814
gen 5815
gen 5816
mp 928 5302 5817
intro 5818
= 169 127
imp 5820 89
all 5821
imp 5822 89
imp 911 5502
imp 5823 5824
all 5825
all 5826
imp 5827 89
all 5828
imp 5829 89
imp 627 5830
all 5831
= 25 17
imp 5833 89
all 5834
imp 5835 89
spec 5831 5 1471
spec 92 5 1471
mp 5836 5837 5838
intro 5839
= 169 238
imp 5841 89
all 5842
imp 5843 89
imp 5844 5824
all 5845
all 5846
imp 5847 89
all 5848
imp 5849 89
imp 727 5850
imp 5831 5851
all 5852
= 2 17
imp 5854 89
all 5855
imp 5856 89
imp 376 864
all 5858
all 5859
imp 5860 89
all 5861
imp 5862 89
imp 5857 5863
ind 5831
= 0 300
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 298 5870
imp 5871 89
imp 4171 5872
imp 376 5873
all 5874
all 5875
spec 5861 0 1471
= 169 17
imp 5878 89
all 5879
imp 5880 89
spec 181 5 1471
= 400 0
imp 5883 89
all 5884
imp 5885 89
imp 97 4484
imp 5886 5887
= 239 17
imp 5889 89
all 5890
imp 5891 89
= 239 5
imp 5893 89
all 5894
imp 5895 89
imp 108 5896
imp 5892 5897
all 5898
spec 125 6 1471
spec 5899 0 5900
spec 5888 5 5901
mp 376 5902 1471
spec 97 5 1471
mp 5857 5903 5904
mp 5881 5882 5905
intro 5906
dne 5907
intro 5908
intro 5909
gen 5910
gen 5911
mp 5876 5877 5912
intro 5913
intro 5914
mp 5864 5865 5915
mp 627 1471 1471
= 169 241
imp 5918 89
all 5919
imp 5920 89
imp 944 822
imp 5921 5922
all 5923
all 5924
imp 5925 89
all 5926
imp 5927 89
imp 4512 89
all 5929
imp 911 89
all 5931
imp 5932 89
= 935 300
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 298 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
all 5943
spec 455 240 1471
spec 5944 127 5945
spec 5933 5 5946
imp 4582 5580
imp 462 5948
all 5949
all 5950
imp 5951 89
all 5952
imp 5953 89
* 238 240
s 5955
= 169 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 17
= 5 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
imp 5703 5580
imp 895 5970
all 5971
all 5972
imp 5973 89
imp 5969 5974
imp 5975 89
imp 5976 89
all 5977
= 428 240
imp 5979 89
all 5980
imp 5981 89
= 59 457
imp 5983 89
all 5984
imp 5985 89
imp 2045 5986
imp 592 5987
all 5988
* 241 457
s 5990
= 169 5991
imp 5992 89
all 5993
imp 5994 89
* 1 5991
+ 5996 17
= 5 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5995 6002
imp 6003 89
= 457 937
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 934 6009
imp 6010 89
= 112 937
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 934 6016
imp 6017 89
imp 6011 6018
imp 498 6019
all 6020
all 6021
imp 6022 89
imp 6004 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 2045 6028
imp 5989 6029
imp 5982 6030
= 428 457
imp 6032 89
all 6033
imp 6034 89
= 59 494
imp 6036 89
all 6037
imp 6038 89
imp 627 6039
imp 592 6040
all 6041
= 5 5104
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 5103 6047
imp 6048 89
= 494 4575
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 4573 6054
imp 6055 89
= 112 4575
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 4573 6061
imp 6062 89
imp 6056 6063
imp 800 6064
all 6065
all 6066
imp 6067 89
imp 6049 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 5518 6073
imp 6042 6074
imp 6035 6075
all 6076
= 902 808
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 806 6082
imp 6083 89
imp 6084 822
imp 800 6085
all 6086
all 6087
imp 6088 89
imp 796 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 627 6094
imp 789 6095
imp 782 6096
all 6097
all 6098
spec 838 5 1471
spec 6099 112 6100
spec 6077 17 6101
spec 6031 1 6102
mp 668 6103 1471
= 8 494
imp 6105 89
all 6106
imp 6107 89
imp 6108 5986
imp 592 6109
spec 6110 1 1471
mp 592 6111 1471
= 128 457
imp 6113 89
all 6114
imp 6115 89
= 25 240
imp 6117 89
all 6118
imp 6119 89
imp 5359 108
imp 6120 6121
spec 125 1 1471
spec 124 112 6123
spec 6122 240 6124
mp 672 6125 1471
mp 6116 6126 1471
mp 5518 6112 6127
intro 6128
intro 6129
gen 6130
mp 679 6104 6131
= 1630 127
imp 6133 89
all 6134
imp 6135 89
imp 5395 108
imp 4722 6137
spec 124 457 6123
spec 6138 112 6139
* 238 494
s 6141
= 7 6142
imp 6143 89
all 6144
imp 6145 89
* 1 6142
+ 6147 5
= 902 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6146 6153
imp 6154 89
= 8 902
imp 6156 89
all 6157
imp 6158 89
imp 6155 6159
= 8 935
imp 6161 89
all 6162
imp 6163 89
imp 944 6164
all 6165
= 8 1036
imp 6167 89
all 6168
imp 6169 89
imp 5092 6170
all 6171
all 6172
spec 843 457 1471
spec 6173 240 6174
spec 6166 17 6175
spec 6160 1 6176
mp 4512 6177 1471
mp 6108 6140 6178
mp 6136 6179 1471
mp 672 6132 6180
imp 4605 6018
imp 3935 6182
all 6183
all 6184
imp 6185 89
all 6186
imp 6187 89
spec 6186 1 1471
= 5 240
imp 6190 89
= 400 494
imp 6192 89
all 6193
imp 6194 89
= 457 5230
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 5229 6200
imp 6201 89
= 127 5230
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 5229 6207
imp 6208 89
imp 6202 6209
imp 6195 6210
= 240 4575
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 4573 6216
imp 6217 89
imp 6056 6218
imp 1116 6219
all 6220
spec 6221 5 1471
spec 6211 1 6222
mp 895 6223 1471
* 261 1036
s 6225
= 7 6226
imp 6227 89
all 6228
imp 6229 89
* 1 6226
+ 6231 5
= 1179 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
imp 6239 6202
imp 6195 6240
imp 4629 6056
imp 1116 6242
all 6243
spec 6244 5 1471
spec 6241 1 6245
mp 895 6246 1471
mp 4582 6247 1471
mp 5703 6224 6248
intro 6249
spec 4725 240 4726
spec 4732 240 4733
mp 462 6252 1471
mp 3359 6251 6253
mp 6191 6254 1471
mp 895 6250 6255
mp 5580 1471 6256
intro 6257
* 6 902
s 6259
= 169 6260
imp 6261 89
all 6262
imp 6263 89
* 1 6260
+ 6265 17
= 127 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6264 6271
imp 6272 89
subst 1477 5 240 1471 1587
* 458 935
s 6275
= 7 6276
imp 6277 89
all 6278
imp 6279 89
* 1 6276
+ 6281 5
= 1036 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6280 6287
imp 6288 89
* 1022 902
s 6290
= 7 6291
imp 6292 89
all 6293
imp 6294 89
* 1 6291
+ 6296 5
= 127 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6295 6302
imp 6303 89
= 239 6276
imp 6305 89
all 6306
imp 6307 89
+ 6281 127
= 1036 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
imp 6308 6314
imp 6315 89
* 1022 1036
s 6317
= 1046 6318
imp 6319 89
all 6320
imp 6321 89
* 1 6318
+ 6323 240
= 1179 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6322 6329
imp 6330 89
= 7 6318
imp 6332 89
all 6333
imp 6334 89
+ 6323 5
= 1179 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6335 6341
imp 6342 89
imp 6343 2180
imp 6331 6344
* 1222 1179
s 6346
= 169 6347
imp 6348 89
all 6349
imp 6350 89
* 1 6347
+ 6352 17
= 1084 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6351 6358
imp 6359 89
= 7 6347
imp 6361 89
all 6362
imp 6363 89
+ 6352 5
= 1084 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6364 6370
imp 6371 89
imp 6372 104
imp 6360 6373
all 6374
* 261 1084
s 6376
= 169 6377
imp 6378 89
all 6379
imp 6380 89
* 1 6377
+ 6382 17
= 1047 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 6381 6388
imp 6389 89
= 7 6377
imp 6391 89
all 6392
imp 6393 89
+ 6382 5
= 1047 6395
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 104
imp 6390 6403
all 6404
all 6405
= 1076 329
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 327 6411
imp 6412 89
= 1076 341
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 340 6418
imp 6419 89
imp 6420 104
imp 6413 6421
all 6422
all 6423
all 6424
spec 354 935 1471
spec 6425 902 6426
spec 6406 240 6427
spec 6375 112 6428
spec 6345 1 6429
mp 6316 6430 1471
mp 6289 6431 1471
subst 6304 112 1 6432 1471
intro 6433
* 6 1036
s 6435
= 169 6436
imp 6437 89
all 6438
imp 6439 89
* 1 6436
+ 6441 17
= 1179 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6440 6447
imp 6448 89
subst 3580 240 5 6274 3641
subst 6449 5 240 6450 1471
mp 6289 6434 6451
subst 6273 240 5 6274 6452
mp 5580 1471 6453
intro 6454
mp 6191 6258 6455
intro 6456
dne 6457
intro 6458
intro 6459
gen 6460
gen 6461
mp 5951 6189 6462
intro 6463
intro 6464
mp 5973 1471 1471
intro 6466
intro 6467
mp 5975 1471 6468
intro 6469
dne 6470
mp 5973 6465 6471
intro 6472
mp 5969 1471 1471
intro 6474
intro 6475
mp 5975 1471 6476
intro 6477
dne 6478
mp 5969 6473 6479
intro 6480
mp 5976 6481 1471
mp 6188 1471 6482
intro 6483
gen 6484
mp 5978 6181 6485
intro 6486
dne 6487
mp 5954 1471 6488
intro 6489
gen 6490
mp 5930 5947 6491
intro 6492
dne 6493
mp 5928 1471 6494
intro 6495
gen 6496
mp 5829 5917 6497
intro 6498
dne 6499
intro 6500
= 25 168
imp 6502 89
all 6503
imp 6504 89
imp 186 108
imp 6505 6506
spec 124 193 6123
spec 6507 17 6508
spec 102 1 1471
mp 102 6509 6510
mp 727 6511 1471
mp 627 6501 6512
intro 6513
intro 6514
gen 6515
mp 5853 5916 6516
mp 5832 5840 6517
intro 6518
intro 6519
intro 6520
gen 6521
gen 6522
gen 6523
gen 6524
mp 877 5819 6525
intro 6526
mp 304 1471 1471
intro 6528
intro 6529
mp 306 1471 6530
intro 6531
dne 6532
+ 5 299
= 6534 127
spec 6118 299 1471
* 5 323
+ 17 6537
= 6538 1
subst 3645 127 300 1471 3808
= 25 42
spec 15 5 1471
spec 6541 299 6542
subst 6539 300 127 6540 6543
mp 6535 6536 6544
intro 6545
mp 6120 1471 6546
intro 6547
gen 6548
mp 303 6533 6549
intro 6550
dne 6551
intro 6552
gen 6553
gen 6554
gen 6555
gen 6556
mp 844 6527 6557
intro 6558
= 7 127
imp 6560 89
all 6561
imp 6562 89
* 6 240
s 6564
* 6565 1
* 5956 17
s 6567
= 6566 6568
imp 6569 89
all 6570
imp 6571 89
imp 6563 6572
all 6573
imp 6574 89
all 6575
imp 204 676
imp 592 6577
all 6578
* 6 457
s 6580
* 6581 1
* 4499 17
s 6583
= 6582 6584
imp 6585 89
all 6586
imp 6587 89
imp 727 6588
all 6589
imp 6590 89
all 6591
imp 6592 89
imp 6579 6593
imp 668 6594
spec 744 17 1471
spec 6595 5 6596
mp 782 6597 1471
mp 789 6598 1471
= 400 5956
imp 6600 89
all 6601
imp 6602 89
+ 5961 112
= 5 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
imp 6603 6609
imp 6610 89
imp 911 5580
imp 895 6612
all 6613
all 6614
imp 6615 89
imp 6611 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
* 323 5
s 6622
* 322 240
+ 6624 17
* 6623 6625
+ 240 6626
= 6627 329
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 327 6632
imp 6633 89
* 5991 112
s 6635
* 5990 494
+ 6637 127
* 6636 6638
+ 494 6639
= 6640 808
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 806 6645
imp 6646 89
imp 815 6647
imp 800 6648
all 6649
all 6650
imp 6651 89
imp 6634 6652
imp 6653 89
s 308
* 293 127
+ 6656 5
* 6655 6657
+ 127 6658
spec 6619 6659 1471
= 25 322
imp 6661 89
all 6662
imp 6663 89
imp 121 4731
spec 175 5 1471
spec 6665 293 6666
= 128 322
imp 6668 89
all 6669
imp 6670 89
= 25 127
imp 6672 89
all 6673
imp 6674 89
= 113 240
imp 6676 89
all 6677
imp 6678 89
imp 5359 121
imp 6679 6680
= 128 17
imp 6682 89
all 6683
imp 6684 89
imp 108 848
imp 6685 6686
all 6687
spec 125 5 1471
spec 6688 112 6689
spec 6681 293 6690
mp 6675 6691 1471
+ 4378 1
= 6693 322
imp 6694 89
all 6695
imp 6696 89
= 128 4378
imp 6698 89
all 6699
imp 6700 89
* 51 240
= 5355 6702
imp 6703 89
all 6704
imp 6705 89
+ 6702 1
= 6707 5
imp 6708 89
all 6709
imp 6710 89
imp 6711 5359
imp 6706 6712
= 1030 17
imp 6714 89
all 6715
imp 6716 89
imp 108 5366
imp 6717 6718
all 6719
spec 125 112 1471
spec 6720 4355 6721
spec 6713 293 6722
= 112 4355
imp 2180 5359
spec 110 112 1471
spec 6725 4355 6726
= 1 4378
spec 56 112 1471
refl 4355
law 6730
subst 6728 4355 112 6729 6731
mp 6724 6727 6732
mp 6701 6723 6733
= 128 127
imp 6735 89
all 6736
imp 6737 89
= 6707 246
imp 6739 89
all 6740
imp 6741 89
imp 5359 6742
imp 3986 6743
= 428 241
imp 6745 89
all 6746
imp 6747 89
+ 4393 1
= 6749 502
imp 6750 89
all 6751
imp 6752 89
imp 108 6753
imp 6748 6754
all 6755
= 6749 148
imp 6757 89
all 6758
imp 6759 89
imp 108 6760
imp 782 6761
all 6762
all 6763
spec 157 51 1471
spec 6764 168 6765
spec 6756 112 6766
spec 6744 112 6767
mp 3982 6768 3995
spec 92 112 1471
mp 6738 6769 6770
mp 6697 6734 6771
mp 6671 6692 6772
mp 6664 6667 6773
mp 327 1471 6774
* 1 6657
+ 6776 127
* 6777 294
+ 6778 5
= 6659 6779
spec 6629 6777 1471
s 759
* 6782 6625
+ 240 6783
* 1 6625
+ 6785 240
* 6786 323
+ 6787 17
= 6784 6788
* 5956 1
s 6790
* 5955 457
+ 6792 5
* 6791 6793
+ 457 6794
* 1 6793
+ 6796 457
* 6797 5956
+ 6798 5
= 6795 6799
all 6800
* 5991 1
s 6802
* 5990 17
+ 6804 5
* 6803 6805
+ 17 6806
* 1 6805
+ 6808 17
* 6809 5991
+ 6810 5
= 6807 6811
all 6812
all 6813
spec 757 293 1471
spec 6814 127 6815
spec 6801 5 6816
spec 6789 1 6817
mp 6780 6781 6818
intro 6819
mp 6631 6775 6820
intro 6821
mp 6634 1471 6822
* 802 1
= 6824 6639
imp 6825 89
all 6826
imp 6827 89
* 5067 1
= 6829 5
imp 6830 89
all 6831
imp 6832 89
+ 902 5
= 6834 5104
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 5103 6839
imp 6840 89
imp 6833 6841
imp 5111 6842
+ 6792 112
* 6568 6844
= 169 5113
imp 6846 89
all 6847
imp 6848 89
+ 5118 17
= 935 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6849 6855
imp 6856 89
* 5113 1
= 6858 5
imp 6859 89
all 6860
imp 6861 89
+ 935 5
= 6863 6850
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6849 6868
imp 6869 89
imp 6862 6870
imp 6857 6871
all 6872
= 169 5711
imp 6874 89
all 6875
imp 6876 89
+ 5716 17
= 1036 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6877 6883
imp 6884 89
* 5711 1
= 6886 5
imp 6887 89
all 6888
imp 6889 89
+ 1036 5
= 6891 6878
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6877 6896
imp 6897 89
imp 6890 6898
imp 6885 6899
all 6900
all 6901
= 1179 329
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 327 6907
imp 6908 89
+ 1179 5
= 6910 329
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 327 6915
imp 6916 89
imp 763 6917
imp 6909 6918
all 6919
all 6920
all 6921
spec 777 457 1471
spec 6922 240 6923
spec 6902 5 6924
spec 6873 1 6925
spec 6843 6845 6926
mp 815 6927 1471
= 6824 6636
imp 6929 89
all 6930
imp 6931 89
* 458 494
s 6933
* 6934 127
s 6935
= 6829 6936
imp 6937 89
all 6938
imp 6939 89
* 6936 5
= 6829 6941
imp 6942 89
all 6943
imp 6944 89
imp 6940 6945
= 6858 17
imp 6947 89
all 6948
imp 6949 89
= 6858 69
imp 6951 89
all 6952
imp 6953 89
imp 6950 6954
all 6955
spec 612 6565 1471
spec 6956 6568 6957
spec 6946 6844 6958
= 7 457
imp 6960 89
all 6961
imp 6962 89
* 6 494
s 6964
* 6965 1
= 6966 6936
imp 6967 89
all 6968
imp 6969 89
imp 6963 6970
spec 6971 5 1471
mp 800 6972 1471
mp 6932 6959 6973
mp 6828 6928 6974
intro 6975
intro 6976
gen 6977
gen 6978
mp 6651 6823 6979
intro 6980
mp 6654 6660 6981
intro 6982
mp 6621 1471 6983
intro 6984
gen 6985
mp 6576 6599 6986
intro 6987
dne 6988
intro 6989
intro 6990
intro 6991
gen 6992
gen 6993
gen 6994
gen 6995
mp 839 6559 6996
intro 6997
mp 327 1471 1471
intro 6999
intro 7000
mp 335 1471 7001
intro 7002
dne 7003
mp 327 1471 7004
mp 333 1471 1471
intro 7006
intro 7007
mp 335 1471 7008
intro 7009
dne 7010
+ 457 17
= 7012 6604
imp 7013 89
all 7014
imp 7015 89
= 6790 17
imp 7017 89
all 7018
+ 5996 127
= 3299 7020
imp 7021 89
all 7022
imp 7023 89
* 8 5956
+ 7025 112
= 7012 7026
spec 7022 8 1471
* 18 5991
+ 7029 127
= 5633 7030
* 5 5956
+ 7032 112
subst 3466 457 7033 1471 3575
* 17 5991
+ 7035 127
+ 7036 1
= 7037 7030
= 1 112
* 5991 5
= 1 7040
refl 6790
law 7042
subst 7041 6790 17 1471 7043
refl 17
law 7045
subst 7039 17 6790 7044 7046
+ 7036 7040
= 7048 1
* 127 240
* 1 7050
* 5 7050
+ 2206 112
+ 7052 7053
+ 5 7054
+ 3577 7055
+ 7051 7056
+ 1 7057
= 1 7030
= 7030 1
+ 7052 2206
+ 5 7061
+ 3577 7062
+ 7051 7063
+ 1 7064
+ 7065 112
* 240 457
* 5 7067
* 17 7067
+ 7069 2208
+ 17 7070
+ 3215 7071
+ 7068 7072
+ 5 7073
+ 7074 127
= 7075 1
+ 7064 112
+ 1 7077
+ 7073 127
+ 5 7079
= 7080 8
= 7079 1
+ 7063 112
+ 7051 7083
+ 7072 127
+ 7068 7085
+ 7068 1
= 7086 7087
= 7085 1
+ 7062 112
+ 3577 7090
+ 7071 127
+ 3215 7092
+ 3215 1
= 7093 7094
= 7092 1
+ 7061 112
+ 5 7097
+ 7070 127
+ 17 7099
= 7100 25
+ 7070 1
+ 2208 1
+ 7069 7103
= 7102 7104
* 457 494
* 112 7106
+ 7107 5
+ 7108 1
+ 7107 8
= 7109 7110
all 7111
spec 23 7052 1471
spec 7112 2206 7113
spec 7105 112 7114
refl 7098
law 7116
subst 7101 7097 7054 7115 7117
+ 7071 1
+ 17 7102
= 7119 7120
+ 112 8
= 159 7122
all 7123
spec 23 5 1471
spec 7124 7061 7125
spec 7121 112 7126
subst 7096 7098 7055 7118 7127
refl 7091
law 7129
subst 7095 7090 7055 7128 7130
+ 7072 1
+ 3215 7119
= 7132 7133
+ 3217 5
+ 7135 1
+ 3217 8
= 7136 7137
all 7138
spec 23 3577 1471
spec 7139 7062 7140
spec 7134 112 7141
subst 7089 7091 7056 7131 7142
refl 7084
law 7144
subst 7088 7083 7056 7143 7145
+ 7073 1
+ 7068 7132
= 7147 7148
* 17 7106
+ 7150 5
+ 7151 1
+ 7150 8
= 7152 7153
all 7154
spec 23 7051 1471
spec 7155 7063 7156
spec 7149 112 7157
subst 7082 7084 7057 7146 7158
refl 7078
law 7160
subst 7081 7077 7057 7159 7161
+ 7074 1
+ 5 7147
= 7163 7164
spec 23 1 1471
spec 22 7064 7166
spec 7165 112 7167
subst 7076 7078 7058 7162 7168
= 7030 3783
= 7029 1
+ 7050 240
+ 51 7172
* 13 7173
+ 5 17
+ 7067 457
+ 51 7176
* 7175 7177
= 7178 1
+ 7051 3577
+ 1 7180
+ 7181 7062
+ 7068 3215
+ 5 7183
+ 7184 7071
= 7185 1
+ 7180 7062
+ 1 7187
+ 7183 7071
+ 5 7189
= 7190 8
+ 7183 1
+ 7068 7094
= 7192 7193
spec 7155 3577 7156
spec 7194 7062 7195
refl 7188
law 7197
subst 7191 7187 7064 7196 7198
+ 7184 1
+ 5 7192
= 7200 7201
spec 22 7180 7166
spec 7202 7062 7203
subst 7186 7188 7065 7199 7204
* 1 7173
* 5 7173
+ 7206 7207
* 5 7177
* 17 7177
+ 7209 7210
= 7211 1
+ 7181 7207
+ 7184 7210
= 7214 7200
= 7210 1
* 5 51
* 5 7172
+ 7217 7218
* 17 51
* 17 7176
+ 7220 7221
= 7222 1
+ 5 7218
+ 17 7221
= 7225 25
+ 7067 1
* 17 7227
+ 7069 70
= 7228 7229
* 112 8
+ 148 601
= 7231 7232
all 7233
spec 74 5 1471
spec 7234 7050 7235
spec 7230 240 7236
refl 7224
law 7238
subst 7226 7218 7061 7237 7239
+ 1 7221
= 7222 7241
spec 53 5 1471
refl 7219
law 7244
subst 7242 7217 5 7243 7245
subst 7223 7224 7062 7240 7246
* 17 428
+ 7220 70
= 7248 7249
spec 7234 51 7235
spec 7250 7172 7251
subst 7216 7219 7062 7247 7252
refl 7213
law 7254
subst 7215 7207 7062 7253 7255
+ 1 7210
= 7211 7257
= 7209 1
* 1 7172
+ 52 7260
* 5 7176
+ 7217 7262
= 7263 1
+ 1 7260
+ 5 7262
= 7266 8
* 5 7227
+ 7068 59
= 7268 7269
spec 74 1 1471
spec 73 7050 7271
spec 7270 240 7272
refl 7265
law 7274
subst 7267 7260 7180 7273 7275
+ 1 7262
= 7263 7277
spec 53 1 1471
refl 7261
law 7280
subst 7278 52 1 7279 7281
subst 7264 7265 7181 7276 7282
* 5 428
+ 7217 59
= 7284 7285
spec 73 51 7271
spec 7286 7172 7287
subst 7259 7261 7181 7283 7288
refl 7208
law 7290
subst 7258 7206 7181 7289 7291
subst 7212 7213 7182 7256 7292
* 7175 1
+ 59 70
= 7294 7295
spec 80 1 1471
spec 79 5 7297
spec 7296 7173 7298
subst 7179 7208 7182 7293 7299
subst 7179 7182 7065 7205 7300
* 13 5956
* 7175 5991
= 7303 7294
= 5991 1
+ 7172 51
+ 7176 51
= 7307 1
+ 51 240
+ 7050 7309
+ 7067 428
+ 51 7227
= 7311 7312
+ 7106 8
+ 7106 1
+ 5 7315
= 7314 7316
all 7317
spec 34 7050 1471
spec 7318 51 7319
spec 7313 240 7320
+ 240 51
+ 7050 7322
+ 457 51
+ 7067 7324
= 7325 7227
+ 1 457
= 1030 7327
spec 15 240 1471
spec 7328 51 7329
refl 7323
law 7331
subst 7326 7322 7309 7330 7332
+ 7176 1
+ 7067 1030
= 7334 7335
+ 7106 5
+ 7337 1
= 7338 7314
all 7339
spec 23 7050 1471
spec 7340 240 7341
spec 7336 51 7342
subst 7308 7323 7310 7333 7343
subst 7308 7310 7173 7321 7344
s 7172
= 1 7307
+ 7172 0
s 7348
+ 7176 0
s 7350
= 7351 193
add0 7172
law 7353
refl 7349
law 7355
subst 7352 7348 7172 7354 7356
addS 7172 0
law 7358
subst 7308 7349 7346 7357 7359
refl 7306
law 7361
subst 7347 7306 7346 7360 7362
= 5991 193
= 5990 1
+ 51 127
* 7366 240
* 7309 457
= 7368 1
+ 240 7050
spec 7328 7050 7329
+ 6702 7050
* 51 457
+ 7373 7067
+ 1 7067
= 7374 7375
spec 56 240 1471
refl 7372
law 7378
subst 7376 6702 240 7377 7379
* 7309 1
* 240 1
+ 55 7382
= 7381 7383
+ 51 5
* 7385 1
+ 55 59
= 7386 7387
all 7388
spec 80 51 1471
spec 7389 127 7390
spec 7384 240 7391
subst 7369 7372 7370 7380 7392
subst 7369 7370 7172 7371 7393
= 5990 2199
= 241 1
+ 127 51
= 5355 3788
spec 15 127 1471
spec 7398 51 7399
= 1 7322
= 7322 1
+ 127 0
s 7403
+ 240 0
s 7405
= 7406 193
add0 127
law 7408
refl 7404
law 7410
subst 7407 7403 127 7409 7411
addS 127 0
law 7413
subst 7402 7404 238 7412 7414
refl 7397
law 7416
subst 7401 7397 238 7415 7417
subst 7396 7397 7366 7400 7418
refl 5955
law 7420
subst 7395 238 7366 7419 7421
subst 7365 7367 7172 7394 7422
refl 5956
law 7424
subst 7364 5955 7172 7423 7425
subst 7305 7346 7306 7363 7426
subst 7305 7306 7173 7345 7427
refl 7302
law 7429
subst 7304 5956 7173 7428 7430
= 7029 5996
spec 6541 1 6542
refl 7025
law 7434
subst 7432 8 13 7433 7435
subst 7171 7302 7174 7431 7436
subst 7171 7174 7065 7301 7437
refl 7026
law 7439
subst 7170 7025 7065 7438 7440
subst 7060 7066 7058 7169 7441
subst 7059 7026 7058 7442 7440
+ 7055 7181
+ 2208 127
+ 7069 7445
+ 17 7446
+ 7447 7184
= 7448 1
+ 3577 7054
+ 7051 7450
+ 1 7451
+ 5 7452
+ 3215 7446
+ 7068 7454
+ 5 7455
+ 17 7456
= 7457 1
+ 5 7451
+ 1 7459
+ 17 7455
+ 5 7461
= 7462 8
= 7461 1
+ 5 7450
+ 7051 7465
+ 17 7454
+ 7068 7467
= 7468 7087
+ 17 7094
+ 3215 25
= 7470 7471
+ 5 113
= 7122 7473
all 7474
spec 34 5 1471
spec 7475 3577 7476
spec 7472 7054 7477
refl 7466
law 7479
subst 7469 7465 7056 7478 7480
+ 17 7087
+ 7068 25
= 7482 7483
spec 7475 7051 7476
spec 7484 7450 7485
subst 7464 7466 7057 7481 7486
refl 7460
law 7488
subst 7463 7459 7057 7487 7489
spec 7475 1 7476
spec 32 7451 7491
subst 7458 7460 7058 7490 7492
+ 7054 7181
+ 5 7494
+ 7446 7184
+ 17 7496
= 7497 25
= 7496 1
+ 3577 7053
+ 7051 7500
+ 1 7501
+ 7052 7502
+ 3215 7445
+ 7068 7504
+ 5 7505
+ 7069 7506
= 7507 1
+ 7052 7501
+ 1 7509
+ 7069 7505
+ 5 7511
= 7512 8
= 7511 1
+ 7052 7500
+ 7051 7515
+ 7069 7504
+ 7068 7517
= 7518 7087
+ 7069 7094
+ 7069 1
+ 3215 7521
= 7520 7522
+ 7107 1
+ 5 7524
= 7110 7525
all 7526
spec 34 7052 1471
spec 7527 3577 7528
spec 7523 7053 7529
refl 7516
law 7531
subst 7519 7515 7450 7530 7532
+ 7069 7087
+ 7068 7521
= 7534 7535
spec 7527 7051 7528
spec 7536 7500 7537
subst 7514 7516 7451 7533 7538
refl 7510
law 7540
subst 7513 7509 7451 7539 7541
+ 7069 8
+ 5 7521
= 7543 7544
spec 7527 1 7528
spec 7545 7501 7546
subst 7508 7510 7452 7542 7547
+ 7053 7181
+ 7052 7549
+ 7445 7184
+ 7069 7551
= 7552 7521
= 7551 1
+ 3577 112
+ 7051 7555
+ 1 7556
+ 2206 7557
+ 3215 127
+ 7068 7559
+ 5 7560
+ 2208 7561
= 7562 1
+ 2206 7556
+ 1 7564
+ 2208 7560
+ 5 7566
= 7567 8
= 7566 1
+ 2206 7555
+ 7051 7570
+ 2208 7559
+ 7068 7572
= 7573 7087
+ 2208 7094
+ 3215 7103
= 7575 7576
* 112 494
+ 7578 8
+ 7578 1
+ 5 7580
= 7579 7581
all 7582
spec 34 2206 1471
spec 7583 3577 7584
spec 7577 112 7585
refl 7571
law 7587
subst 7574 7570 7500 7586 7588
+ 2208 7087
+ 7068 7103
= 7590 7591
spec 7583 7051 7584
spec 7592 7555 7593
subst 7569 7571 7501 7589 7594
refl 7565
law 7596
subst 7568 7564 7501 7595 7597
+ 2208 8
+ 5 7103
= 7599 7600
spec 7583 1 7584
spec 7601 7556 7602
subst 7563 7565 7502 7598 7603
+ 112 7181
+ 2206 7605
+ 127 7184
+ 2208 7607
= 7608 7103
= 7607 1
+ 112 7180
+ 1 7611
+ 127 7183
+ 5 7613
= 7614 8
= 7613 1
+ 112 3577
+ 7051 7617
+ 127 3215
+ 7068 7619
= 7620 7087
= 128 3783
spec 15 112 1471
spec 7622 3577 7623
refl 7618
law 7625
subst 7621 7617 7555 7624 7626
+ 127 7087
+ 7068 128
= 7628 7629
+ 240 8
+ 5 5355
= 7631 7632
all 7633
spec 34 112 1471
spec 7634 7051 7635
spec 7630 3577 7636
subst 7616 7618 7556 7627 7637
refl 7612
law 7639
subst 7615 7611 7556 7638 7640
+ 127 8
+ 5 128
= 7642 7643
spec 7634 1 7635
spec 7644 7180 7645
subst 7610 7612 7557 7641 7646
refl 7606
law 7648
subst 7609 7605 7557 7647 7649
+ 7445 1
+ 2208 128
= 7651 7652
+ 7578 5
+ 7654 1
= 7655 7579
all 7656
spec 23 2206 1471
spec 7657 112 7658
spec 7653 7181 7659
subst 7554 7606 7558 7650 7660
subst 7554 7558 7502 7604 7661
refl 7550
law 7663
subst 7553 7549 7502 7662 7664
+ 7446 1
+ 7069 7651
= 7666 7667
spec 7112 7053 7113
spec 7668 7181 7669
subst 7499 7550 7503 7665 7670
subst 7499 7503 7452 7548 7671
refl 7495
law 7673
subst 7498 7494 7452 7672 7674
+ 7447 1
+ 17 7666
= 7676 7677
spec 7124 7054 7125
spec 7678 7181 7679
subst 7449 7495 7453 7675 7680
subst 7449 7453 7058 7493 7681
+ 7055 6790
+ 7447 7040
= 7684 7676
= 7040 1
* 7173 1
* 7177 5
= 7688 1
* 7172 1
+ 55 7690
* 7176 5
+ 358 7692
= 7693 1
+ 1 7690
+ 5 7692
= 7696 8
= 7692 1
* 7050 1
+ 7699 7382
* 7067 5
+ 7701 3223
= 7702 1
+ 7051 7382
+ 7068 3223
= 7705 7087
spec 2200 1 2201
refl 7704
law 7708
subst 7706 7382 3577 7707 7709
+ 1 3223
= 7702 7711
= 7701 1
* 127 3577
* 240 3215
= 7715 1
* 1 127
* 7717 240
* 2206 1
* 5 7382
= 7719 7720
spec 86 1 1471
spec 85 127 7722
spec 7721 240 7723
* 1589 240
* 2219 457
= 7726 2199
= 7382 3577
spec 66 127 1471
spec 7728 1 7729
refl 7725
law 7731
subst 7727 1589 7717 7730 7732
= 1 7726
* 2219 1
* 240 59
= 7735 7736
* 3223 1
* 457 59
= 7738 7739
all 7740
spec 86 127 1471
spec 7741 1 7742
spec 7737 240 7743
subst 7734 7725 7714 7744 7732
subst 7716 7725 7718 7733 7745
subst 7716 7718 7051 7724 7746
* 127 7382
* 240 3223
= 7749 7382
refl 7748
law 7751
subst 7750 7382 3577 7707 7752
* 7067 1
* 240 2172
= 7754 7755
spec 7741 240 7742
spec 7756 1 7757
subst 7713 7748 7714 7753 7758
subst 7713 7714 7051 7747 7759
refl 7700
law 7761
subst 7712 7699 7051 7760 7762
subst 7703 7704 7180 7710 7763
* 7176 1
+ 7754 2172
= 7765 7766
* 7337 1
* 7106 1
+ 7769 59
= 7768 7770
all 7771
spec 80 7050 1471
spec 7772 240 7773
spec 7767 1 7774
subst 7698 7700 7180 7764 7775
refl 7695
law 7777
subst 7697 7690 7180 7776 7778
+ 1 7692
= 7693 7780
spec 56 1 1471
refl 7691
law 7783
subst 7781 55 1 7782 7784
subst 7694 7695 7181 7779 7785
* 7177 1
+ 55 7765
= 7787 7788
spec 7389 7172 7390
spec 7789 1 7790
subst 7689 7691 7181 7786 7791
= 7040 64
subst 7793 5956 7173 7428 7043
subst 7686 7687 7181 7792 7794
refl 7683
law 7796
subst 7685 6790 7181 7795 7797
+ 1 7040
= 7048 7799
= 7036 1
= 7036 3783
= 7035 1
= 7035 70
refl 7032
law 7805
subst 7804 5956 7173 7428 7806
subst 7803 7207 7062 7253 7807
refl 7033
law 7809
subst 7802 7032 7062 7808 7810
subst 7801 7090 7055 7128 7811
+ 7033 6790
refl 7813
law 7814
subst 7800 7033 7055 7812 7815
subst 7049 7683 7444 7798 7816
subst 7049 7444 7058 7682 7817
subst 7049 7058 7026 7443 7818
subst 7038 6790 17 7047 7819
subst 7031 7033 457 7034 7820
mp 7027 7028 7821
intro 7822
mp 7024 1471 7823
intro 7824
gen 7825
mp 7019 1471 7826
intro 7827
dne 7828
mp 7016 1471 7829
intro 7830
gen 7831
mp 332 7011 7832
intro 7833
dne 7834
mp 768 7005 7835
intro 7836
intro 7837
intro 7838
gen 7839
gen 7840
gen 7841
gen 7842
gen 7843
mp 778 6998 7844
intro 7845
+ 1475 17
* 878 7847
+ 112 7848
= 7849 1
* 5 112
* 1 7851
* 1 2191
* 112 112
* 17 7854
* 1 7855
+ 17 2191
+ 5 7857
+ 7856 7858
+ 7853 7859
+ 7852 7860
+ 64 7861
* 5 7847
+ 7863 112
* 7864 238
+ 7865 17
= 1 7866
= 7866 1
+ 7856 7857
+ 7853 7869
+ 7852 7870
+ 64 7871
+ 7872 5
* 17 127
* 5 7874
* 112 127
* 5 7876
* 127 127
* 112 7878
* 5 7879
+ 112 7876
+ 7880 7881
+ 7877 7882
+ 7875 7883
+ 2189 7884
+ 7885 17
= 7886 1
+ 7871 5
+ 64 7888
+ 7884 17
+ 2189 7890
+ 2189 1
= 7891 7892
= 7890 1
+ 7870 5
+ 7852 7895
+ 7883 17
+ 7875 7897
+ 7875 1
= 7898 7899
= 7897 1
+ 7869 5
+ 7853 7902
+ 7882 17
+ 7877 7904
+ 7877 1
= 7905 7906
= 7904 1
+ 7857 5
+ 7856 7909
+ 7881 17
+ 7880 7911
+ 7880 1
= 7912 7913
= 7911 1
+ 5 2191
+ 17 7916
+ 112 25
+ 17 113
= 7918 7919
all 7644
spec 34 17 1471
spec 7921 5 7922
spec 7920 2191 7923
+ 2191 5
+ 17 7925
+ 7876 17
+ 112 7927
= 7928 113
+ 7876 1
+ 1 7876
= 7930 7931
spec 15 2191 1471
spec 7932 5 7933
refl 7926
law 7935
subst 7929 7925 7916 7934 7936
+ 7881 1
+ 112 7930
= 7938 7939
+ 5438 1
= 7941 7642
all 7942
spec 23 17 1471
spec 7943 2191 7944
spec 7940 5 7945
subst 7915 7926 7917 7937 7946
subst 7915 7917 7858 7924 7947
refl 7910
law 7949
subst 7914 7909 7858 7948 7950
+ 7882 1
+ 7880 7938
= 7952 7953
* 240 240
* 127 7955
* 17 7956
+ 7957 5
+ 7958 1
+ 7957 8
= 7959 7960
all 7961
spec 23 7856 1471
spec 7962 7857 7963
spec 7954 5 7964
subst 7908 7910 7859 7951 7965
refl 7903
law 7967
subst 7907 7902 7859 7966 7968
+ 7883 1
+ 7877 7952
= 7970 7971
* 17 7050
+ 7973 5
+ 7974 1
+ 7973 8
= 7975 7976
all 7977
spec 23 7853 1471
spec 7978 7869 7979
spec 7972 5 7980
subst 7901 7903 7860 7969 7981
refl 7896
law 7983
subst 7900 7895 7860 7982 7984
+ 7884 1
+ 7875 7970
= 7986 7987
* 112 240
* 17 7989
+ 7990 5
+ 7991 1
+ 7990 8
= 7992 7993
all 7994
spec 23 7852 1471
spec 7995 7870 7996
spec 7988 5 7997
subst 7894 7896 7861 7985 7998
refl 7889
law 8000
subst 7893 7888 7861 7999 8001
+ 7885 1
+ 2189 7986
= 8003 8004
+ 7925 1
+ 2191 8
= 8006 8007
all 8008
spec 23 64 1471
spec 8009 7871 8010
spec 8005 5 8011
subst 7887 7889 7862 8002 8012
= 7866 42
= 7865 1
+ 7853 17
+ 64 8016
+ 51 112
* 8017 8018
+ 7877 112
+ 2189 8020
* 8021 7366
= 8022 1
+ 64 7852
+ 8024 7870
+ 2189 7875
+ 8026 1
+ 2189 7899
= 8027 8028
spec 8009 7852 8010
spec 8029 7870 8030
* 64 8018
* 8016 8018
+ 8032 8033
* 2189 7366
* 8020 7366
+ 8035 8036
= 8037 1
+ 8024 8033
+ 8026 8036
= 8040 8027
= 8036 1
+ 7853 7856
+ 8043 7857
+ 7877 7880
+ 8045 1
+ 7877 7913
= 8046 8047
spec 7978 7856 7979
spec 8048 7857 8049
* 7853 8018
* 17 8018
+ 8051 8052
* 7877 7366
* 112 7366
+ 8054 8055
= 8056 1
+ 8043 8052
+ 8045 8055
= 8059 8046
= 8055 1
+ 7220 2191
* 112 51
+ 8063 7876
= 8064 7931
spec 53 17 1471
refl 8062
law 8067
subst 8065 7220 17 8066 8068
* 112 428
+ 8063 601
= 8070 8071
* 127 8
* 127 5
+ 8074 1589
= 8073 8075
all 8076
spec 74 17 1471
spec 8077 51 8078
spec 8072 112 8079
subst 8061 8062 7857 8069 8080
refl 8058
law 8082
subst 8060 8052 7857 8081 8083
+ 1 8055
= 8056 8085
= 8054 1
* 7853 51
* 7853 112
+ 8088 8089
* 7877 51
* 7877 127
+ 8091 8092
= 8093 1
+ 7853 8089
+ 7877 8092
= 8096 7906
= 8092 1
* 2191 112
* 1 8099
* 7876 127
* 5 8101
= 8102 59
* 7876 1
* 112 1589
= 8104 8105
* 8074 1
* 127 59
= 8107 8108
all 8109
spec 86 17 1471
spec 8110 112 8111
spec 8106 112 8112
refl 8100
law 8114
subst 8103 8099 7855 8113 8115
* 7877 1
* 5 8104
= 8117 8118
spec 85 2191 7722
spec 8119 112 8120
subst 8098 8100 7856 8116 8121
refl 8095
law 8123
subst 8097 8089 7856 8122 8124
+ 1 8092
= 8093 8126
spec 53 7853 1471
refl 8090
law 8129
subst 8127 8088 7853 8128 8130
subst 8094 8095 8043 8125 8131
* 7877 428
+ 8091 8117
= 8133 8134
* 7973 8
* 7973 5
* 7973 1
+ 8137 8138
= 8136 8139
all 8140
spec 74 7853 1471
spec 8141 51 8142
spec 8135 112 8143
subst 8087 8090 8043 8132 8144
refl 8053
law 8146
subst 8086 8051 8043 8145 8147
subst 8057 8058 8044 8084 8148
* 8020 1
+ 8117 601
= 8150 8151
* 7974 1
+ 8138 59
= 8153 8154
all 8155
spec 80 7853 1471
spec 8156 17 8157
spec 8152 8018 8158
subst 8042 8053 8044 8149 8159
subst 8042 8044 7870 8050 8160
refl 8039
law 8162
subst 8041 8033 7870 8161 8163
+ 1 8036
= 8037 8165
= 8035 1
* 64 51
* 64 112
+ 8168 8169
* 2189 51
* 2189 127
+ 8171 8172
= 8173 1
+ 64 8169
+ 2189 8172
= 8176 7892
* 2189 1
* 5 70
= 8178 8179
spec 85 5 7722
spec 8180 112 8181
refl 8175
law 8183
subst 8177 8169 7852 8182 8184
+ 1 8172
= 8173 8186
spec 53 64 1471
refl 8170
law 8189
subst 8187 8168 64 8188 8190
subst 8174 8175 8024 8185 8191
* 2189 428
+ 8171 8178
= 8193 8194
* 2191 8
* 2191 5
+ 8197 2255
= 8196 8198
all 8199
spec 74 64 1471
spec 8200 51 8201
spec 8195 112 8202
subst 8167 8170 8024 8192 8203
refl 8034
law 8205
subst 8166 8032 8024 8204 8206
subst 8038 8039 8025 8164 8207
* 8021 1
+ 8178 8150
= 8209 8210
* 7925 1
+ 2255 59
= 8212 8213
all 8214
spec 80 64 1471
spec 8215 8016 8216
spec 8211 8018 8217
subst 8023 8034 8025 8208 8218
subst 8023 8025 7872 8031 8219
* 8017 261
* 8021 238
= 8222 8209
= 238 1
+ 112 51
spec 7622 51 7623
= 1 7397
= 7397 1
+ 112 0
s 8229
= 7404 193
add0 112
law 8232
refl 8230
law 8234
subst 8231 8229 112 8233 8235
addS 112 0
law 8237
subst 8228 8230 261 8236 8238
refl 8225
law 8240
subst 8227 8225 261 8239 8241
subst 8224 8225 8018 8226 8242
refl 8221
law 8244
subst 8223 261 8018 8243 8245
* 1 238
= 7865 8247
= 7864 1
+ 64 7853
+ 8250 17
+ 2189 7877
+ 8252 1
+ 2189 7906
= 8253 8254
spec 8009 7853 8010
spec 8255 17 8256
= 7864 5633
= 7863 1
* 1 7916
* 5 25
+ 2189 59
= 8261 8262
spec 73 5 7271
spec 8263 2191 8264
= 7863 59
= 7847 1
= 7847 42
= 1589 7717
spec 66 112 1471
spec 8269 17 8270
refl 747
law 8272
subst 8268 657 2191 8271 8273
subst 8267 7925 7916 7934 8274
refl 750
law 8276
subst 8266 747 7916 8275 8277
subst 8259 8260 8250 8265 8278
refl 751
law 8280
subst 8258 750 8250 8279 8281
subst 8249 8251 8017 8257 8282
refl 752
law 8284
subst 8248 751 8017 8283 8285
subst 8015 8221 8019 8246 8286
subst 8015 8019 7872 8220 8287
refl 753
law 8289
subst 8014 752 7872 8288 8290
subst 7868 7873 7862 8013 8291
subst 7867 753 7862 8292 8290
+ 7856 7916
+ 7853 8294
+ 7852 8295
+ 64 8296
+ 17 8297
+ 17 7876
+ 7880 8299
+ 7877 8300
+ 7875 8301
+ 2189 8302
+ 112 8303
= 8304 1
+ 17 8296
+ 64 8306
+ 112 8302
+ 2189 8308
= 8309 7892
= 8308 1
+ 17 8295
+ 7852 8312
+ 112 8301
+ 7875 8314
= 8315 7899
= 8314 1
+ 17 8294
+ 7853 8318
+ 112 8300
+ 7877 8320
= 8321 7906
= 8320 1
+ 7856 7917
+ 112 8299
+ 7880 8325
= 8326 7913
refl 8324
law 8328
subst 8327 7917 7858 7924 8329
+ 112 7913
+ 7880 113
= 8331 8332
spec 7921 7856 7922
spec 8333 7916 8334
subst 8323 8324 7859 8330 8335
refl 8319
law 8337
subst 8322 8318 7859 8336 8338
+ 112 7906
+ 7877 113
= 8340 8341
spec 7921 7853 7922
spec 8342 8294 8343
subst 8317 8319 7860 8339 8344
refl 8313
law 8346
subst 8316 8312 7860 8345 8347
+ 112 7899
+ 7875 113
= 8349 8350
spec 7921 7852 7922
spec 8351 8295 8352
subst 8311 8313 7861 8348 8353
refl 8307
law 8355
subst 8310 8306 7861 8354 8356
+ 112 7892
+ 2189 113
= 8358 8359
spec 7921 64 7922
spec 8360 8296 8361
subst 8305 8307 7862 8357 8362
= 7849 113
= 7848 1
+ 1 2223
+ 51 8366
* 8367 7916
* 5 127
+ 5 8369
+ 51 8370
* 8371 8299
= 8372 1
+ 7852 8043
+ 64 8374
+ 7916 8375
+ 7875 8045
+ 2189 8377
+ 8299 8378
= 8379 1
+ 7856 2191
+ 7853 8381
+ 7852 8382
+ 64 8383
+ 5 8384
+ 7880 7876
+ 7877 8386
+ 7875 8387
+ 2189 8388
+ 17 8389
= 8390 1
+ 5 8383
+ 64 8392
+ 17 8388
+ 2189 8394
= 8395 7892
= 8394 1
+ 5 8382
+ 7852 8398
+ 17 8387
+ 7875 8400
= 8401 7899
= 8400 1
+ 5 8381
+ 7853 8404
+ 17 8386
+ 7877 8406
= 8407 7906
+ 17 7913
+ 7880 25
= 8409 8410
spec 7475 7856 7476
spec 8411 2191 8412
refl 8405
law 8414
subst 8408 8404 8294 8413 8415
+ 17 7906
+ 7877 25
= 8417 8418
spec 7475 7853 7476
spec 8419 8381 8420
subst 8403 8405 8295 8416 8421
refl 8399
law 8423
subst 8402 8398 8295 8422 8424
+ 17 7899
+ 7875 25
= 8426 8427
spec 7475 7852 7476
spec 8428 8382 8429
subst 8397 8399 8296 8425 8430
refl 8393
law 8432
subst 8396 8392 8296 8431 8433
+ 17 7892
+ 2189 25
= 8435 8436
spec 7475 64 7476
spec 8437 8383 8438
subst 8391 8393 8297 8434 8439
+ 2191 8375
+ 5 8441
+ 7876 8378
+ 17 8443
= 8444 25
= 8443 1
+ 2191 8374
+ 64 8447
+ 7876 8377
+ 2189 8449
= 8450 7892
= 8449 1
+ 2191 8043
+ 7852 8453
+ 7876 8045
+ 7875 8455
= 8456 7899
= 8455 1
+ 2191 7856
+ 7853 8459
+ 7876 7880
+ 7877 8461
= 8462 7906
spec 7932 7856 7933
refl 8460
law 8465
subst 8463 8459 8381 8464 8466
+ 7876 7906
+ 7877 7930
= 8468 8469
+ 7050 8
+ 7050 1
+ 5 8472
= 8471 8473
all 8474
spec 34 2191 1471
spec 8475 7853 8476
spec 8470 7856 8477
subst 8458 8460 8382 8467 8478
refl 8454
law 8480
subst 8457 8453 8382 8479 8481
+ 7876 7899
+ 7875 7930
= 8483 8484
spec 8475 7852 8476
spec 8485 8043 8486
subst 8452 8454 8383 8482 8487
refl 8448
law 8489
subst 8451 8447 8383 8488 8490
+ 7876 7892
+ 2189 7930
= 8492 8493
spec 8475 64 8476
spec 8494 8374 8495
subst 8446 8448 8384 8491 8496
refl 8442
law 8498
subst 8445 8441 8384 8497 8499
+ 8299 1
+ 17 7930
= 8501 8502
spec 7124 2191 7125
spec 8503 8375 8504
subst 8380 8442 8385 8500 8505
subst 8380 8385 8297 8440 8506
* 51 7916
* 8366 7916
+ 8508 8509
* 51 8299
* 8370 8299
+ 8511 8512
= 8513 1
+ 7916 8509
+ 8299 8512
= 8516 8501
= 8512 1
+ 7852 7856
+ 8250 8519
+ 7875 7880
+ 8252 8521
= 8522 1
+ 7853 8519
+ 64 8524
+ 7877 8521
+ 2189 8526
= 8527 7892
+ 7877 7899
+ 7875 7906
= 8529 8530
+ 7973 1
+ 5 8532
= 7976 8533
all 8534
spec 34 7853 1471
spec 8535 7852 8536
spec 8531 7856 8537
refl 8525
law 8539
subst 8528 8524 8374 8538 8540
spec 8255 8519 8256
subst 8523 8525 8375 8541 8542
* 2223 7916
+ 8260 8544
* 5 8299
* 8369 8299
+ 8546 8547
= 8548 1
+ 8250 8544
+ 8252 8547
= 8551 8253
= 8547 1
* 2223 5
* 2223 2191
+ 8554 8555
* 8369 17
* 8369 7876
+ 8557 8558
= 8559 1
+ 7852 8555
+ 7875 8558
= 8562 7899
= 8558 1
* 112 2191
* 1 8565
* 127 7876
* 5 8567
= 8568 59
= 8567 1
* 657 112
* 1475 127
= 8572 7717
refl 8571
law 8574
subst 8573 657 2191 8271 8575
= 1 8572
* 1475 1
* 127 601
= 8578 8579
all 7737
spec 86 112 1471
spec 8581 17 8582
spec 8580 112 8583
subst 8577 8571 8565 8584 8575
subst 8570 8571 8099 8576 8585
subst 8570 8099 7855 8113 8586
refl 8566
law 8588
subst 8569 8565 7855 8587 8589
* 8369 1
* 5 1589
= 8591 8592
spec 85 112 7722
spec 8593 2191 8594
subst 8564 8566 7856 8590 8595
refl 8561
law 8597
subst 8563 8555 7856 8596 8598
+ 1 8558
= 8559 8600
= 8557 1
* 1 148
* 5 146
= 8604 59
spec 8269 5 8270
refl 8603
law 8607
subst 8605 148 7851 8606 8608
spec 8593 5 8594
subst 8602 8603 7852 8609 8610
refl 8556
law 8612
subst 8601 8554 7852 8611 8613
subst 8560 8561 8519 8599 8614
* 8369 25
+ 8557 8591
= 8616 8617
* 2184 8
* 2184 5
* 2184 1
+ 8620 8621
= 8619 8622
all 8623
spec 74 2223 1471
spec 8624 5 8625
spec 8618 2191 8626
subst 8553 8556 8519 8615 8627
refl 8550
law 8629
subst 8552 8544 8519 8628 8630
+ 1 8547
= 8548 8632
refl 8545
law 8634
subst 8633 8260 8250 8265 8635
subst 8549 8550 8520 8631 8636
* 8370 1
+ 59 8591
= 8638 8639
spec 79 2223 7297
spec 8640 7916 8641
subst 8518 8545 8520 8637 8642
subst 8518 8520 8375 8543 8643
refl 8515
law 8645
subst 8517 8509 8375 8644 8646
+ 1 8512
= 8513 8648
= 8511 1
* 51 2191
+ 358 8651
* 51 7876
+ 4393 8653
= 8654 1
+ 5 8651
+ 17 8653
= 8657 25
spec 56 2191 1471
refl 8656
law 8660
subst 8658 8651 2191 8659 8661
+ 1 8653
= 8654 8663
spec 56 5 1471
refl 8652
law 8666
subst 8664 358 5 8665 8667
subst 8655 8656 7916 8662 8668
* 51 25
+ 4393 55
= 8670 8671
* 51 8
+ 358 55
= 8673 8674
all 8675
spec 74 51 1471
spec 8676 5 8677
spec 8672 2191 8678
subst 8650 8652 7916 8669 8679
refl 8510
law 8681
subst 8649 8508 7916 8680 8682
subst 8514 8515 8376 8647 8683
* 8371 1
+ 55 8638
= 8685 8686
spec 7389 8366 7390
spec 8687 7916 8688
subst 8373 8510 8376 8684 8689
subst 8373 8376 8297 8507 8690
* 8367 747
* 8371 7847
= 8693 8685
refl 8692
law 8695
subst 8694 747 7916 8275 8696
* 1 7847
= 7848 8698
= 878 1
+ 8366 51
+ 8370 51
= 8702 1
+ 51 2223
+ 1 8704
+ 5 428
+ 51 8
= 8706 8707
spec 34 1 1471
spec 33 51 8709
spec 8708 2223 8710
+ 2223 51
+ 1 8712
+ 8369 51
+ 5 8714
= 8715 8
+ 8369 1
+ 1 8369
= 8717 8718
spec 15 2223 1471
spec 8719 51 8720
refl 8713
law 8722
subst 8716 8712 8704 8721 8723
+ 8370 1
+ 5 8717
= 8725 8726
spec 22 2223 7166
spec 8727 51 8728
subst 8703 8713 8705 8724 8729
subst 8703 8705 8367 8711 8730
s 8366
= 1 8702
+ 8366 0
s 8734
+ 8370 0
s 8736
= 8737 193
add0 8366
law 8739
refl 8735
law 8741
subst 8738 8734 8366 8740 8742
addS 8366 0
law 8744
subst 8703 8735 8732 8743 8745
refl 8701
law 8747
subst 8733 8701 8732 8746 8748
= 878 193
= 246 1
* 8018 1
* 7366 5
= 8753 1
+ 55 601
+ 358 8074
= 8756 1
+ 1 601
+ 5 8074
= 8759 8
spec 8269 1 8270
refl 8758
law 8762
subst 8760 601 2223 8761 8763
+ 1 8074
= 8756 8765
refl 8755
law 8767
subst 8766 55 1 7782 8768
subst 8757 8758 8366 8764 8769
* 7366 1
+ 55 1589
= 8771 8772
spec 7389 112 7390
spec 8773 1 8774
subst 8754 8755 8366 8770 8775
= 246 64
refl 266
law 8778
subst 8777 261 8018 8243 8779
subst 8751 8752 8366 8776 8780
refl 746
law 8782
subst 8750 266 8366 8781 8783
subst 8700 8732 8701 8749 8784
subst 8700 8701 8367 8731 8785
refl 748
law 8787
subst 8699 746 8367 8786 8788
subst 8365 8692 8368 8697 8789
subst 8365 8368 8297 8691 8790
refl 749
law 8792
subst 8364 748 8297 8791 8793
subst 7850 8298 7862 8363 8794
subst 7850 7862 753 8293 8795
gen 8796
gen 8797
gen 8798
gen 8799
mp 758 7846 8800
intro 8801
imp 727 6572
all 8803
imp 8804 89
all 8805
imp 8806 89
imp 204 8807
all 8808
spec 8808 1 1471
spec 92 1 1471
mp 92 8810 8811
intro 8812
imp 278 6572
all 8814
imp 8815 89
all 8816
imp 8817 89
imp 234 8818
imp 8808 8819
all 8820
= 7 0
imp 8822 89
all 8823
imp 8824 89
imp 8825 736
all 8826
imp 8827 89
all 8828
imp 8829 89
imp 97 8830
ind 8808
* 6 112
s 8833
* 8834 1
* 294 0
s 8836
= 8835 8837
imp 8838 89
all 8839
imp 8840 89
imp 8825 8841
all 8842
spec 8828 0 1471
spec 181 1 1471
imp 97 186
imp 376 8846
imp 108 4484
imp 1267 8848
all 8849
spec 125 193 1471
spec 8850 0 8851
spec 8847 1 8852
mp 8825 8853 1471
spec 97 1 1471
mp 97 8854 8855
mp 180 8845 8856
intro 8857
dne 8858
intro 8859
gen 8860
mp 8843 8844 8861
intro 8862
intro 8863
mp 8831 8832 8864
spec 6507 5 6508
mp 102 8866 6510
mp 234 8867 1471
mp 204 1471 8868
= 7 238
imp 8870 89
all 8871
imp 8872 89
* 5991 17
s 8874
= 6582 8875
imp 8876 89
all 8877
imp 8878 89
imp 8873 8879
all 8880
imp 8881 89
all 8882
imp 8883 89
* 688 5
= 8885 6791
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
= 113 112
imp 8892 89
all 8893
imp 8894 89
* 802 5
= 8896 6803
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 6563 8903
imp 6738 8904
imp 5989 8905
imp 5982 8906
imp 5518 6039
imp 592 8908
all 8909
* 897 5
s 6829
= 8911 8912
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 234 8919
imp 6120 8920
imp 8910 8921
imp 6035 8922
all 8923
= 428 494
imp 8925 89
all 8926
imp 8927 89
= 59 902
imp 8929 89
all 8930
imp 8931 89
imp 672 8932
imp 592 8933
all 8934
* 930 5
* 5212 1
s 8937
= 8936 8938
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 234 8945
imp 683 8946
imp 8935 8947
imp 8928 8948
all 8949
all 8950
spec 704 112 1471
spec 8951 17 8952
spec 8924 17 8953
spec 8907 5 8954
mp 668 8955 1471
mp 679 8956 1471
spec 92 17 1471
mp 8895 8957 8958
mp 952 8959 1471
= 7 241
imp 8961 89
all 8962
imp 8963 89
* 6934 17
s 8965
= 6966 8966
imp 8967 89
all 8968
imp 8969 89
imp 8964 8970
all 8971
imp 8972 89
all 8973
imp 8974 89
= 7 458
imp 8976 89
all 8977
imp 8978 89
* 6260 1
* 6291 17
s 8981
= 8980 8982
imp 8983 89
all 8984
imp 8985 89
imp 8979 8986
all 8987
imp 8988 89
all 8989
imp 8990 89
* 127 8966
+ 8992 17
* 6934 8993
s 8994
= 6966 8995
imp 8996 89
all 8997
imp 8998 89
imp 8964 8999
all 9000
* 17 6791
+ 9002 1
spec 8989 9003 1471
* 930 1
= 9005 5
imp 9006 89
all 9007
imp 9008 89
s 7040
* 6636 9010
* 112 9010
+ 9012 5
* 5991 9013
s 9014
= 1 8995
* 6934 1
s 9017
* 127 9018
+ 9019 1
* 6934 9020
s 9021
* 6936 9018
= 9022 9023
* 6291 1
s 9025
* 5 9026
+ 9027 1
* 6291 9028
s 9029
* 6291 5
s 9031
* 9032 9026
= 9030 9033
all 9034
spec 715 5991 1471
spec 9035 112 9036
spec 9024 5 9037
refl 9015
law 9039
subst 9016 9015 9011 9038 9040
= 1 127
imp 9042 89
* 6936 8966
= 6966 9044
imp 9045 89
all 9046
imp 9047 89
* 6291 240
s 9049
= 9005 9050
imp 9051 89
all 9052
imp 9053 89
* 9050 5
= 9005 9055
imp 9056 89
all 9057
imp 9058 89
imp 9054 9059
= 6886 17
imp 9061 89
all 9062
imp 9063 89
= 6886 69
imp 9065 89
all 9066
imp 9067 89
imp 9064 9068
all 9069
* 193 457
s 9071
spec 612 9072 1471
spec 9070 6636 9073
spec 9060 9010 9074
= 7 240
imp 9076 89
all 9077
imp 9078 89
= 8980 9050
imp 9080 89
all 9081
imp 9082 89
imp 6963 9083
spec 9084 1 1471
spec 210 1 1471
spec 209 127 9086
spec 615 1 1471
spec 614 127 9088
mp 8964 9089 1471
mp 2045 9087 9090
mp 9043 9091 1471
mp 9079 9085 9092
mp 6970 9075 9093
mp 9048 1471 9094
intro 9095
* 6291 112
s 9097
* 9050 9098
= 8980 9099
imp 9100 89
all 9101
imp 9102 89
subst 1591 1 127 1471 1974
* 458 902
s 9105
* 9106 1
= 9107 5
imp 9108 89
all 9109
imp 9110 89
* 9010 6636
= 1 9044
* 6936 1
* 1 6936
= 9114 9115
spec 66 6636 1471
spec 9116 9010 9117
refl 9011
law 9119
subst 9113 9011 9112 9118 9120
* 5182 1
= 9122 8966
imp 9123 89
all 9124
imp 9125 89
= 9107 9098
imp 9127 89
all 9128
imp 9129 89
* 9098 5
= 9107 9131
imp 9132 89
all 9133
imp 9134 89
imp 9130 9135
* 1022 935
s 9137
* 9138 1
= 9139 17
imp 9140 89
all 9141
imp 9142 89
= 9139 69
imp 9144 89
all 9145
imp 9146 89
imp 9143 9147
all 9148
spec 612 5153 1471
spec 9149 9010 9150
spec 9136 6636 9151
* 5153 17
= 9153 9010
spec 9124 17 1471
mp 9154 9155 1471
intro 9156
mp 9126 9152 9157
subst 9111 9112 9011 9121 9158
subst 9103 127 1 9104 9159
mp 9048 1471 9160
intro 9161
mp 9043 9096 9162
intro 9163
dne 9164
subst 9009 9011 9015 9041 9165
intro 9166
gen 9167
mp 9001 9004 9168
intro 9169
mp 8991 1471 9170
intro 9171
gen 9172
mp 8888 1471 9173
intro 9174
dne 9175
mp 8975 1471 9176
intro 9177
gen 9178
mp 8891 8960 9179
intro 9180
dne 9181
mp 8884 1471 9182
intro 9183
gen 9184
mp 8806 8869 9185
intro 9186
dne 9187
intro 9188
intro 9189
gen 9190
mp 8821 8865 9191
mp 8809 8813 9192
intro 9193
intro 9194
gen 9195
gen 9196
mp 745 8802 9197
intro 9198
s 148
* 17 9200
+ 9201 5
* 112 9202
s 9203
= 9204 1
* 17 17
* 5 9206
* 1 9207
* 1 17
+ 9209 2189
+ 9208 9210
+ 51 9211
s 657
* 9213 9200
= 1 9214
= 9214 1
+ 51 2189
+ 51 9209
* 9217 9218
+ 51 2191
+ 51 7851
* 9220 9221
= 9222 1
+ 9208 2189
+ 9218 9224
* 5 7855
+ 9226 2191
+ 9221 9227
= 9228 1
+ 9209 9224
+ 51 9230
+ 7851 9227
+ 51 9232
= 9233 428
+ 9226 1
+ 7851 9235
+ 7851 1
+ 9226 9237
= 9236 9238
+ 7874 8
+ 7874 1
+ 5 9241
= 9240 9242
all 9243
spec 34 9209 1471
spec 9244 9208 9245
spec 9239 2189 9246
refl 9231
law 9248
subst 9234 9230 9211 9247 9249
+ 9221 1
+ 51 9237
= 9251 9252
+ 7385 1
= 9254 8707
all 9255
spec 23 51 1471
spec 9256 9209 9257
spec 9253 9224 9258
subst 9229 9231 9212 9250 9259
* 51 9218
* 2189 9218
+ 9261 9262
* 51 9221
* 2191 9221
+ 9264 9265
= 9266 1
+ 9218 9262
+ 9221 9265
= 9269 9251
= 9265 1
+ 2189 9208
+ 2191 1
+ 1 2191
= 9273 9274
spec 15 2189 1471
spec 9275 9208 9276
* 2189 9209
+ 8171 9278
* 2191 51
* 2191 7851
+ 9280 9281
= 9282 1
+ 2189 9278
+ 2191 9281
= 9285 9273
= 9281 1
* 1 9206
* 5 9288
* 5 7854
* 17 9290
= 9291 1
* 64 9206
spec 8180 9206 8181
* 59 9206
* 69 7854
* 1 7854
= 9296 9297
= 70 9209
spec 66 5 1471
spec 9299 1 9300
refl 9295
law 9302
subst 9298 59 64 9301 9303
= 1 9296
spec 2215 1 2216
spec 84 9206 9306
subst 9305 9295 9289 9307 9303
subst 9292 9295 9293 9304 9308
subst 9292 9293 9208 9294 9309
* 17 9209
* 5 9311
* 112 7851
* 17 9313
= 9314 70
= 9313 1
* 9209 17
* 7851 1
* 5 601
= 9318 9319
spec 85 17 7722
spec 9320 17 9321
* 70 17
* 148 112
= 9324 2223
spec 2246 1 2247
refl 9323
law 9327
subst 9325 70 9209 9326 9328
= 1 9324
spec 8110 1 8111
spec 2214 17 9331
subst 9330 9323 9311 9332 9328
subst 9316 9323 9317 9329 9333
subst 9316 9317 9288 9322 9334
refl 9312
law 9336
subst 9315 9311 9288 9335 9337
spec 2257 9209 2258
subst 9287 9312 9289 9338 9339
subst 9287 9289 9208 9310 9340
refl 9284
law 9342
subst 9286 9278 9208 9341 9343
+ 1 9281
= 9282 9345
spec 53 2189 1471
refl 9279
law 9348
subst 9346 8171 2189 9347 9349
subst 9283 9284 9272 9344 9350
* 2191 428
+ 9280 2255
= 9352 9353
* 7876 8
* 7876 5
+ 9356 8104
= 9355 9357
all 9358
spec 74 2189 1471
spec 9359 51 9360
spec 9354 9209 9361
subst 9271 9279 9272 9351 9362
subst 9271 9272 9224 9277 9363
refl 9268
law 9365
subst 9270 9262 9224 9364 9366
+ 1 9265
= 9266 9368
= 9264 1
* 51 51
* 51 9209
+ 9371 9372
* 51 7851
+ 9371 9374
= 9375 1
+ 51 9372
+ 51 9374
= 9378 428
spec 56 9209 1471
refl 9377
law 9381
subst 9379 9372 9209 9380 9382
+ 1 9374
= 9375 9384
spec 56 51 1471
refl 9373
law 9387
subst 9385 9371 51 9386 9388
subst 9376 9377 9218 9383 9389
* 51 428
+ 9371 55
= 9391 9392
spec 8676 51 8677
spec 9393 9209 9394
subst 9370 9373 9218 9390 9395
refl 9263
law 9397
subst 9369 9261 9218 9396 9398
subst 9267 9268 9225 9367 9399
* 9220 1
+ 55 2255
= 9401 9402
spec 7389 2189 7390
spec 9403 9218 9404
subst 9223 9263 9225 9400 9405
subst 9223 9225 9212 9260 9406
* 9217 706
* 9220 9200
= 9409 9401
= 9200 1
+ 9209 51
+ 1 7851
= 9237 9413
spec 15 9209 1471
spec 9414 51 9415
s 9209
+ 7851 51
= 1 9418
= 9418 1
+ 9209 0
s 9421
+ 7851 0
s 9423
= 9424 193
add0 9209
law 9426
refl 9422
law 9428
subst 9425 9421 9209 9427 9429
addS 9209 0
law 9431
subst 9420 9422 9417 9430 9432
refl 9412
law 9434
subst 9419 9412 9417 9433 9435
= 9200 193
refl 706
law 9438
subst 9437 70 9209 9326 9439
subst 9411 9417 9412 9436 9440
subst 9411 9412 9218 9416 9441
refl 9408
law 9443
subst 9410 706 9218 9442 9444
* 1 9200
= 9214 9446
= 9213 1
+ 2189 51
spec 9275 51 9276
s 2189
+ 2191 51
= 1 9452
= 9452 1
+ 2189 0
s 9455
+ 2191 0
s 9457
= 9458 193
add0 2189
law 9460
refl 9456
law 9462
subst 9459 9455 2189 9461 9463
addS 2189 0
law 9465
subst 9454 9456 9451 9464 9466
refl 9449
law 9468
subst 9453 9449 9451 9467 9469
= 9213 193
refl 711
law 9472
subst 9471 69 2189 2248 9473
subst 9448 9451 9449 9470 9474
subst 9448 9449 9217 9450 9475
refl 712
law 9477
subst 9447 711 9217 9476 9478
subst 9216 9408 9219 9445 9479
subst 9216 9219 9212 9407 9480
subst 9215 712 9212 9481 9478
+ 9211 51
+ 7851 2191
+ 9226 9484
+ 9485 51
= 9486 1
+ 51 9210
+ 9208 9488
+ 9226 428
+ 51 9235
= 9490 9491
* 17 7879
+ 9493 8
+ 9493 1
+ 5 9495
= 9494 9496
all 9497
spec 34 9208 1471
spec 9498 51 9499
spec 9492 9210 9500
+ 9210 51
+ 9208 9502
+ 9484 51
+ 9226 9504
= 9505 9235
= 9504 1
+ 9209 9217
+ 7851 428
= 9509 9252
spec 9244 51 9245
spec 9510 2189 9511
+ 9209 9449
+ 7851 9452
= 9514 9237
refl 9513
law 9516
subst 9515 9449 9217 9450 9517
+ 9484 1
+ 7851 9273
= 9519 9520
+ 7874 5
+ 9522 1
= 9523 9240
all 9524
spec 23 9209 1471
spec 9525 2189 9526
spec 9521 51 9527
subst 9507 9513 9508 9518 9528
subst 9507 9508 9488 9512 9529
refl 9503
law 9531
subst 9506 9502 9488 9530 9532
+ 9485 1
+ 9226 9519
= 9534 9535
+ 9493 5
+ 9537 1
= 9538 9494
all 9539
spec 23 9208 1471
spec 9540 9210 9541
spec 9536 51 9542
subst 9487 9503 9489 9533 9543
subst 9487 9489 9212 9501 9544
s 9211
= 1 9486
+ 9211 0
s 9548
+ 9485 0
s 9550
= 9551 193
add0 9211
law 9553
refl 9549
law 9555
subst 9552 9548 9211 9554 9556
addS 9211 0
law 9558
subst 9487 9549 9546 9557 9559
refl 9483
law 9561
subst 9547 9483 9546 9560 9562
= 9204 193
= 9203 1
* 1 2189
+ 9566 5
+ 1 9567
* 17 9568
* 5 2191
+ 9570 17
+ 5 9571
* 112 9572
= 9573 1
* 17 9567
+ 70 9575
* 112 9571
+ 148 9577
= 9578 1
+ 9209 9575
+ 7851 9577
= 9581 9237
= 9577 1
* 17 9566
+ 9584 69
* 112 9570
+ 9586 657
= 9587 1
+ 9208 69
+ 9226 657
= 9590 9235
refl 9589
law 9592
subst 9591 69 2189 2248 9593
+ 1 657
= 9587 9595
= 9586 1
* 17 2189
* 1 9598
* 5 8565
= 9600 59
= 8565 1
* 2189 17
spec 2257 17 2258
* 69 17
= 8571 2223
refl 9605
law 9607
subst 9606 69 2189 2248 9608
= 1 8571
* 657 1
* 112 70
= 9611 9612
spec 8110 5 8111
spec 9613 17 9614
subst 9610 9605 9598 9615 9608
subst 9602 9605 9603 9609 9616
subst 9602 9603 9207 9604 9617
refl 9599
law 9619
subst 9601 9598 9207 9618 9620
* 9209 2189
spec 9320 2189 9321
* 70 2189
* 148 2191
= 9625 7853
refl 9624
law 9627
subst 9626 70 9209 9326 9628
= 1 9625
spec 2214 2189 9331
subst 9630 9624 9584 9631 9628
subst 9597 9624 9622 9629 9632
subst 9597 9622 9599 9623 9633
subst 9597 9599 9208 9621 9634
refl 9585
law 9636
subst 9596 9584 9208 9635 9637
subst 9588 9589 9224 9594 9638
+ 9570 1
* 112 9640
+ 9586 601
= 9641 9642
spec 8077 9566 8078
spec 9643 5 9644
subst 9583 9585 9224 9639 9645
refl 9580
law 9647
subst 9582 9575 9224 9646 9648
+ 1 9577
= 9578 9650
refl 9576
law 9652
subst 9651 70 9209 9326 9653
subst 9579 9580 9230 9649 9654
spec 8077 1 8078
spec 7233 9567 9656
subst 9574 9576 9230 9655 9657
subst 9574 9230 9211 9247 9658
= 9203 601
= 9202 1
+ 9567 1
+ 9571 5
= 9663 1
+ 9566 13
+ 9570 8
+ 5 9640
= 9666 9667
* 17 7876
+ 9669 8
+ 9669 1
+ 5 9671
= 9670 9672
all 9673
spec 34 9566 1471
spec 9674 1 9675
spec 9668 5 9676
+ 9566 8
+ 9570 18
= 9679 9640
refl 9678
law 9681
subst 9680 8 13 7433 9682
+ 9571 1
+ 9570 25
= 9684 9685
+ 9669 5
+ 9687 1
= 9688 9670
all 9689
spec 23 9566 1471
spec 9690 5 9691
spec 9686 1 9692
subst 9664 9678 9665 9683 9693
subst 9664 9665 9568 9677 9694
= 9202 13
= 9201 1
* 5 9218
* 17 9221
= 9699 1
+ 5 9566
spec 6541 9566 6542
* 5 9209
+ 7217 9703
* 17 7851
+ 7220 9705
= 9706 1
+ 5 9703
+ 17 9705
= 9709 25
= 9705 1
* 64 17
spec 8180 17 8181
* 59 17
* 69 112
= 9715 2223
refl 9714
law 9717
subst 9716 59 64 9301 9718
= 1 9715
spec 84 17 9306
subst 9720 9714 9703 9721 9718
subst 9711 9714 9712 9719 9722
subst 9711 9712 9566 9713 9723
refl 9708
law 9725
subst 9710 9703 9566 9724 9726
+ 1 9705
= 9706 9728
refl 9704
law 9730
subst 9729 7217 5 7243 9731
subst 9707 9708 9701 9727 9732
spec 7250 9209 7251
subst 9700 9704 9701 9733 9734
subst 9700 9701 9567 9702 9735
= 9201 70
refl 707
law 9738
subst 9737 706 9218 9442 9739
subst 9697 9698 9567 9736 9740
refl 708
law 9742
subst 9696 707 9567 9741 9743
subst 9661 9662 9568 9695 9744
refl 709
law 9746
subst 9660 708 9568 9745 9747
subst 9565 9569 9211 9659 9748
refl 710
law 9750
subst 9564 709 9211 9749 9751
subst 9205 9546 9483 9563 9752
subst 9205 9483 9212 9545 9753
subst 9205 9212 712 9482 9754
gen 9755
gen 9756
gen 9757
mp 716 9199 9758
intro 9759
* 4499 5
* 5153 1
s 9762
= 9761 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
= 58 240
imp 9771 89
all 9772
spec 5988 193 1471
spec 432 1 1471
mp 432 9774 9775
imp 848 186
imp 5823 9777
spec 8850 17 8851
spec 9778 112 9779
+ 193 5
= 9781 17
spec 725 5 1471
+ 6 17
= 9784 1
+ 51 13
+ 168 5
= 1 9787
= 9787 1
+ 51 17
+ 9790 5
= 9791 1
+ 51 18
= 9793 428
refl 8707
law 9795
subst 9794 8 13 7433 9796
+ 9790 1
+ 51 25
= 9798 9799
spec 9256 5 9257
spec 9800 1 9801
subst 9792 8707 9786 9797 9802
= 9787 13
= 168 1
+ 5 51
spec 6541 51 6542
+ 17 51
= 1 9808
= 9808 1
+ 5 0
s 9811
+ 17 0
s 9813
= 9814 193
add0 5
law 9816
refl 9812
law 9818
subst 9815 9811 5 9817 9819
addS 5 0
law 9821
subst 9810 9812 6 9820 9822
refl 9806
law 9824
subst 9809 9806 6 9823 9825
subst 9805 9806 7385 9807 9826
refl 7
law 9828
subst 9804 6 7385 9827 9829
subst 9789 9254 9786 9803 9830
subst 9788 7 9786 9831 9829
+ 428 5
spec 9256 1 9257
spec 9255 5 9834
= 9784 42
= 6 1
+ 1 51
spec 15 1 1471
spec 14 51 9839
= 1 9806
= 9806 1
+ 1 0
s 9843
= 9812 193
add0 1
law 9846
refl 9844
law 9848
subst 9845 9843 1 9847 9849
addS 1 0
law 9851
subst 9842 9844 193 9850 9852
refl 9838
law 9854
subst 9841 9838 193 9853 9855
subst 9837 9838 428 9840 9856
refl 9781
law 9858
subst 9836 193 428 9857 9859
subst 9785 9833 9786 9835 9860
subst 9785 9786 7 9832 9861
subst 9785 7 17 1471 9862
mp 9782 9783 9863
intro 9864
mp 727 9780 9865
mp 1311 9866 1471
mp 6563 9776 9867
* 6142 5
s 9122
= 9869 9870
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
* 4499 1
* 4498 4498
* 4498 9879
s 9880
= 9878 9881
imp 9882 89
all 9883
= 428 4498
imp 9885 89
all 9886
imp 9887 89
spec 655 684 1471
spec 3992 240 3993
mp 3982 9890 3995
mp 6035 9891 1471
mp 9888 9889 9892
* 241 902
s 9894
* 9895 5
s 9107
= 9896 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
* 238 17
* 238 6141
* 9905 9906
+ 9907 5
* 6142 9908
= 9909 9870
imp 9910 89
all 9911
imp 9912 89
* 261 4498
* 3754 9914
+ 9915 1
spec 9902 9916 1471
* 4499 9916
* 5153 9915
s 9919
= 9918 9920
spec 9911 9915 1471
= 9909 1
* 4499 9915
+ 9924 9878
* 6142 9907
+ 9926 9869
= 9927 1
+ 9924 9881
* 6141 6141
* 6141 9930
s 9931
+ 9926 9932
= 9933 1
* 801 9915
s 9935
+ 9924 9936
* 5066 9907
s 9938
+ 9926 9939
= 9940 1
+ 4499 801
* 9942 9915
s 9943
+ 6142 5066
* 9945 9907
s 9946
* 1 9907
s 9948
= 9947 9949
= 1 5182
= 5182 1
+ 261 168
* 9953 457
s 9954
+ 238 261
* 9956 494
s 9957
= 9958 1
+ 4498 801
s 9960
= 1 9945
+ 6142 1
+ 6141 1
s 9964
= 9963 9965
spec 11 4498 1471
spec 9966 801 9967
refl 9942
law 9969
subst 9962 9942 9961 9968 9970
= 9958 193
* 9956 1
+ 249 266
= 9973 9974
+ 241 5
* 9976 1
* 241 1
+ 9978 59
= 9977 9979
all 9980
spec 80 261 1471
spec 9981 168 9982
spec 9975 457 9983
refl 9955
law 9985
subst 9972 9954 9960 9984 9986
subst 9959 9961 9942 9971 9987
s 3195
= 5182 9989
+ 261 17
s 9991
= 1 9956
addS 261 17
law 9994
refl 9953
law 9996
subst 9993 9953 9992 9995 9997
= 241 193
+ 238 112
= 1 10000
refl 9991
law 10002
subst 10001 9991 127 1471 10003
refl 238
law 10005
subst 9999 127 9991 10004 10006
subst 7396 9992 9953 9998 10007
refl 5153
law 10009
subst 9990 238 9953 10008 10010
subst 9952 9955 9942 9988 10011
subst 9951 5153 9942 10012 10010
refl 9944
law 10014
subst 9950 9942 5153 10013 10015
+ 9924 9935
s 10017
+ 9926 9938
s 10019
= 10020 193
= 1 9946
* 9945 1
* 6142 1
* 5066 1
+ 10024 10025
= 10023 10026
+ 9895 5
* 10028 1
* 9895 1
+ 10030 59
= 10029 10031
all 10032
spec 80 4499 1471
spec 10033 801 10034
spec 10027 9915 10035
refl 9943
law 10037
subst 10022 9943 10017 10036 10038
refl 10018
law 10040
subst 10021 10017 9943 10039 10041
addS 9924 9935
law 10043
subst 9941 10018 9944 10042 10044
subst 9941 9944 9920 10016 10045
+ 9926 193
= 9933 10047
= 1 9938
= 9938 1
* 168 3754
* 457 9914
* 10051 10052
* 494 9906
* 1 10054
= 10055 9931
* 261 9905
= 1 10057
= 10057 1
* 261 377
* 238 4217
= 10061 249
refl 10060
law 10063
subst 10062 377 457 1471 10064
+ 9570 7851
+ 2189 10066
+ 5 10067
= 1 10061
= 10061 1
+ 5 2189
* 8018 10071
* 7366 7857
= 10073 1
+ 10071 10066
+ 7857 1
+ 17 9273
= 10076 10077
spec 7124 2189 7125
spec 10078 10066 10079
* 51 10071
* 112 10071
+ 10081 10082
* 51 7857
* 127 7857
+ 10084 10085
= 10086 1
+ 10071 10082
+ 7857 10085
= 10089 10076
= 10085 1
+ 7851 9570
+ 1 7874
= 9241 10093
spec 15 7851 1471
spec 10094 9570 10095
* 112 2189
+ 148 10097
* 127 2191
+ 146 10099
= 10100 1
+ 7851 10097
+ 7874 10099
= 10103 9241
= 10099 1
* 5 657
* 17 1475
= 10107 70
refl 10106
law 10109
subst 10108 657 2191 8271 10110
* 7851 17
* 7874 1
* 17 1589
= 10113 10114
spec 2215 112 2216
spec 10115 17 10116
* 148 17
* 146 112
= 10119 2223
refl 10118
law 10121
subst 10120 148 7851 8606 10122
= 1 10119
* 146 1
* 127 70
= 10125 10126
spec 8581 5 8582
spec 10127 17 10128
subst 10124 10118 10097 10129 10122
subst 10105 10118 10112 10123 10130
subst 10105 10112 10106 10117 10131
subst 10105 10106 9570 10111 10132
refl 10102
law 10134
subst 10104 10097 9570 10133 10135
+ 1 10099
= 10100 10137
refl 10098
law 10139
subst 10138 148 7851 8606 10140
subst 10101 10102 10092 10136 10141
* 127 25
+ 146 1589
= 10143 10144
* 240 8
+ 2219 7382
= 10146 10147
all 10148
spec 74 112 1471
spec 10149 5 10150
spec 10145 2189 10151
subst 10091 10098 10092 10142 10152
subst 10091 10092 10066 10096 10153
refl 10088
law 10155
subst 10090 10082 10066 10154 10156
+ 1 10085
= 10086 10158
= 10084 1
* 51 2189
+ 358 10161
+ 4393 8651
= 10163 1
+ 5 10161
+ 17 8651
= 10166 25
spec 56 2189 1471
refl 10165
law 10169
subst 10167 10161 2189 10168 10170
+ 1 8651
= 10163 10172
refl 10162
law 10174
subst 10173 358 5 8665 10175
subst 10164 10165 10071 10171 10176
spec 8672 2189 8678
subst 10160 10162 10071 10177 10178
refl 10083
law 10180
subst 10159 10081 10071 10179 10181
subst 10087 10088 10075 10157 10182
spec 8773 10071 8774
subst 10074 10083 10075 10183 10184
subst 10074 10075 10068 10080 10185
* 8018 377
* 7366 4217
= 10188 8771
= 4217 1
* 9790 5
* 8018 17
= 10192 1
+ 358 69
+ 4393 657
= 10195 1
+ 5 69
+ 17 657
= 10198 25
refl 10197
law 10200
subst 10199 69 2189 2248 10201
= 10195 9595
refl 10194
law 10204
subst 10203 358 5 8665 10205
subst 10196 10197 10071 10202 10206
= 8752 8755
spec 7389 17 7390
spec 10208 5 10209
subst 10193 10194 10071 10207 10210
= 4217 9209
= 261 1
spec 5634 51 5635
= 1 8225
= 8225 1
= 8230 193
add0 17
law 10218
refl 9814
law 10220
subst 10217 9813 17 10219 10221
addS 17 0
law 10223
subst 10216 9814 168 10222 10224
refl 9808
law 10226
subst 10215 9808 168 10225 10227
subst 10213 9808 9790 10214 10228
refl 377
law 10230
subst 10212 168 9790 10229 10231
subst 10190 10191 10071 10211 10232
refl 10187
law 10234
subst 10189 377 10071 10233 10235
* 1 4217
= 10061 10237
subst 10238 261 8018 8243 10064
subst 10070 10187 10072 10236 10239
subst 10070 10072 10068 10186 10240
subst 10069 10060 10068 10241 10064
+ 5 7851
* 9790 10243
+ 17 7874
* 8018 10245
= 10246 1
+ 2189 9570
+ 10243 10248
+ 2191 9669
+ 10245 10250
= 10251 1
+ 7851 10248
+ 5 10253
+ 7874 10250
+ 17 10255
= 10256 25
= 10255 1
+ 2189 10092
+ 7874 9669
+ 2191 10260
= 10261 9273
refl 10259
law 10263
subst 10262 10092 10066 10096 10264
+ 7874 9273
+ 2191 9241
= 10266 10267
+ 7989 8
+ 7989 1
+ 5 10270
= 10269 10271
all 10272
spec 34 7851 1471
spec 10273 2189 10274
spec 10268 9570 10275
subst 10258 10259 10067 10265 10276
refl 10254
law 10278
subst 10257 10253 10067 10277 10279
+ 10245 1
+ 17 9241
= 10281 10282
spec 7124 7851 7125
spec 10283 10248 10284
subst 10252 10254 10068 10280 10285
* 51 10243
* 17 10243
+ 10287 10288
* 51 10245
* 112 10245
+ 10290 10291
= 10292 1
+ 10243 10288
+ 10245 10291
= 10295 10281
= 10291 1
+ 69 9705
* 112 7874
+ 657 10299
= 10300 1
+ 2189 9705
+ 2191 10299
= 10303 9273
= 10299 1
* 2189 112
spec 2257 112 2258
* 657 127
= 10308 7717
refl 9715
law 10310
subst 10309 69 2189 2248 10311
= 1 10308
spec 9613 112 9614
subst 10313 9715 9705 10314 10311
subst 10305 9715 10306 10312 10315
subst 10305 10306 9570 10307 10316
refl 10302
law 10318
subst 10304 9705 9570 10317 10319
+ 1 10299
= 10300 10321
refl 10298
law 10323
subst 10322 69 2189 2248 10324
subst 10301 10302 10248 10320 10325
* 112 25
+ 657 601
= 10327 10328
spec 8077 5 8078
spec 10329 7851 10330
subst 10297 10298 10248 10326 10331
refl 10294
law 10333
subst 10296 10288 10248 10332 10334
+ 1 10291
= 10292 10336
= 10290 1
+ 358 9374
* 51 7874
+ 4393 10340
= 10341 1
+ 5 9374
+ 17 10340
= 10344 25
spec 56 7851 1471
refl 10343
law 10347
subst 10345 9374 7851 10346 10348
+ 1 10340
= 10341 10350
refl 10339
law 10352
subst 10351 358 5 8665 10353
subst 10342 10343 10243 10349 10354
spec 8672 7851 8678
subst 10338 10339 10243 10355 10356
refl 10289
law 10358
subst 10337 10287 10243 10357 10359
subst 10293 10294 10249 10335 10360
spec 10208 10243 10209
subst 10247 10289 10249 10361 10362
subst 10247 10249 10068 10286 10363
* 9790 3754
* 8018 9905
= 10366 8752
= 9905 1
* 8018 5
* 7366 17
= 10370 1
+ 358 148
+ 4393 146
= 10373 1
+ 5 148
+ 17 146
= 10376 25
refl 10375
law 10378
subst 10377 148 7851 8606 10379
+ 1 146
= 10373 10381
refl 10372
law 10383
subst 10382 358 5 8665 10384
subst 10374 10375 10243 10380 10385
spec 8773 5 8774
subst 10371 10372 10243 10386 10387
= 9905 9209
refl 3754
law 10390
subst 10389 261 8018 8243 10391
subst 10368 10369 10243 10388 10392
refl 10365
law 10394
subst 10367 3754 10243 10393 10395
* 1 9905
= 10057 10397
refl 10051
law 10399
subst 10398 168 9790 10229 10400
subst 10059 10365 10244 10396 10401
subst 10059 10244 10068 10364 10402
subst 10059 10068 10060 10242 10403
subst 10059 10060 4498 10065 10404
subst 10058 10051 4498 10405 10400
* 6141 1
= 10407 9931
= 1 10054
= 10054 1
* 457 261
* 10411 4498
* 494 238
* 10413 6141
* 1 6141
= 10414 10415
spec 3209 261 3210
refl 10412
law 10418
subst 10416 10411 4498 10417 10419
= 1 10414
* 10413 1
* 494 249
= 10422 10423
spec 3240 261 3241
spec 10424 4498 10425
subst 10421 10412 10052 10426 10419
subst 10410 10412 9879 10420 10427
refl 10052
law 10429
subst 10409 10052 9879 10428 10430
refl 9880
law 10432
subst 10408 9879 10052 10431 10433
subst 10056 4498 10051 10406 10434
* 9905 1
* 5066 10436
* 10057 2171
= 10437 10438
* 5112 59
* 902 1
* 246 10441
= 10440 10442
all 10443
* 241 17
* 10445 59
* 502 70
= 10446 10447
all 10448
all 10449
spec 663 168 1471
spec 10450 457 10451
spec 10444 3754 10452
spec 10439 9914 10453
subst 10050 10053 9880 10435 10454
refl 9935
law 10456
subst 10049 9935 9880 10455 10457
refl 9929
law 10459
subst 10048 9880 9935 10458 10460
subst 9934 9937 9920 10046 10461
+ 9926 1
= 9927 10463
refl 9925
law 10465
subst 10464 9878 9881 1471 10466
subst 9928 9929 9920 10462 10467
+ 9907 1
* 6142 10469
+ 9926 10024
= 10470 10471
* 9895 8
+ 9896 10030
= 10473 10474
all 10475
spec 74 4499 1471
spec 10476 9915 10477
spec 10472 1 10478
subst 9923 9925 9920 10468 10479
mp 9921 9922 10480
intro 10481
mp 9913 9917 10482
intro 10483
mp 9904 1471 10484
intro 10485
gen 10486
mp 9884 9893 10487
intro 10488
dne 10489
mp 9877 1471 10490
intro 10491
gen 10492
mp 9773 9868 10493
intro 10494
dne 10495
mp 9770 1471 10496
intro 10497
gen 10498
mp 233 1471 10499
intro 10500
dne 10501
intro 10502
intro 10503
intro 10504
intro 10505
gen 10506
gen 10507
gen 10508
gen 10509
mp 705 9760 10510
intro 10511
* 1475 69
= 10513 1
* 112 83
* 112 69
* 127 10516
= 10517 1
* 112 8179
* 146 148
= 1 10520
spec 10127 70 10128
refl 659
law 10523
subst 10521 659 10519 10522 10524
= 10517 1589
= 10516 1
* 17 148
= 1 10528
= 10528 1
= 10528 70
refl 8179
law 10532
subst 10531 70 9209 9326 10533
subst 10530 9703 9566 9724 10534
subst 10529 8179 9566 10535 10533
* 17 64
= 10097 1
* 1 69
= 10106 59
refl 10539
law 10541
subst 10540 69 2189 2248 10542
* 9209 5
spec 9320 5 9321
* 70 5
= 10118 9209
refl 10546
law 10548
subst 10547 70 9209 9326 10549
= 1 10118
spec 2214 5 9331
subst 10551 10546 10537 10552 10549
subst 10538 10546 10544 10550 10553
subst 10538 10544 10539 10545 10554
subst 10538 10539 9566 10543 10555
= 10516 601
refl 83
law 10558
subst 10557 59 64 9301 10559
subst 10527 10537 9566 10556 10560
subst 10527 9566 8179 10536 10561
refl 10515
law 10563
subst 10526 83 8179 10562 10564
subst 10518 10519 659 10525 10565
spec 8580 59 8583
subst 10514 10515 659 10566 10567
gen 10568
gen 10569
gen 10570
gen 10571
mp 664 10512 10572
intro 10573
spec 646 1 1471
mp 592 10575 1471
* 17 9206
s 10577
= 529 10578
imp 10579 89
all 10580
imp 10581 89
s 59
* 6 10583
= 10584 650
spec 10580 10583 1471
s 64
* 193 10587
* 1 1
* 1 10589
s 10590
= 10588 10591
subst 1477 5 193 1471 1587
* 6 5
s 10594
* 4744 10595
= 10596 1
+ 10589 10590
+ 10589 10598
+ 10589 10599
+ 1 10600
+ 1 10601
+ 1 10602
+ 51 10603
+ 51 10604
* 193 193
* 193 10606
s 10607
* 6 6
* 6 10609
s 10610
= 1 10611
= 10611 1
+ 10604 51
+ 648 649
+ 648 10615
+ 648 10616
+ 5 10617
+ 5 10618
+ 5 10619
+ 51 10620
+ 10621 51
= 10622 1
+ 10603 51
+ 51 10624
+ 10620 51
+ 51 10626
= 10627 428
= 10626 1
+ 51 10602
+ 1 10630
spec 8708 10602 8710
+ 10602 51
+ 1 10633
+ 10619 51
+ 5 10635
= 10636 8
= 10635 1
+ 51 10601
+ 1 10639
spec 8708 10601 8710
+ 10601 51
+ 1 10642
+ 10618 51
+ 5 10644
= 10645 8
= 10644 1
+ 51 10600
+ 1 10648
spec 8708 10600 8710
+ 10600 51
+ 1 10651
+ 10617 51
+ 5 10653
= 10654 8
= 10653 1
+ 51 10599
+ 10589 10657
+ 648 428
+ 648 1
+ 51 10660
= 10659 10661
+ 9206 8
+ 9206 1
+ 5 10664
= 10663 10665
all 10666
spec 34 10589 1471
spec 10667 51 10668
spec 10662 10599 10669
+ 10599 51
+ 10589 10671
+ 10616 51
+ 648 10673
= 10674 10660
= 10673 1
+ 51 10598
+ 10589 10677
spec 10662 10598 10669
+ 10598 51
+ 10589 10680
+ 10615 51
+ 648 10682
= 10683 10660
= 10682 1
+ 51 10590
+ 10589 10686
spec 10662 10590 10669
+ 10590 51
+ 10589 10689
+ 649 51
+ 648 10691
= 10692 10660
+ 649 1
+ 1 649
= 10694 10695
spec 15 10590 1471
spec 10696 51 10697
refl 10690
law 10699
subst 10693 10689 10686 10698 10700
+ 10615 1
+ 648 10694
= 10702 10703
+ 9206 5
+ 10705 1
= 10706 10663
all 10707
spec 23 10589 1471
spec 10708 10590 10709
spec 10704 51 10710
subst 10685 10690 10687 10701 10711
subst 10685 10687 10677 10688 10712
refl 10681
law 10714
subst 10684 10680 10677 10713 10715
+ 10616 1
+ 648 10702
= 10717 10718
spec 10708 10598 10709
spec 10719 51 10720
subst 10676 10681 10678 10716 10721
subst 10676 10678 10657 10679 10722
refl 10672
law 10724
subst 10675 10671 10657 10723 10725
+ 10617 1
+ 648 10717
= 10727 10728
spec 10708 10599 10709
spec 10729 51 10730
subst 10656 10672 10658 10726 10731
subst 10656 10658 10648 10670 10732
refl 10652
law 10734
subst 10655 10651 10648 10733 10735
+ 10618 1
+ 5 10727
= 10737 10738
spec 22 10600 7166
spec 10739 51 10740
subst 10647 10652 10649 10736 10741
subst 10647 10649 10639 10650 10742
refl 10643
law 10744
subst 10646 10642 10639 10743 10745
+ 10619 1
+ 5 10737
= 10747 10748
spec 22 10601 7166
spec 10749 51 10750
subst 10638 10643 10640 10746 10751
subst 10638 10640 10630 10641 10752
refl 10634
law 10754
subst 10637 10633 10630 10753 10755
+ 10620 1
+ 5 10747
= 10757 10758
spec 22 10602 7166
spec 10759 51 10760
subst 10629 10634 10631 10756 10761
subst 10629 10631 10604 10632 10762
refl 10625
law 10764
subst 10628 10624 10604 10763 10765
+ 10621 1
+ 51 10757
= 10767 10768
spec 9256 10603 9257
spec 10769 51 10770
subst 10623 10625 10605 10766 10771
s 10604
= 1 10622
+ 10604 0
s 10775
+ 10621 0
s 10777
= 10778 193
add0 10604
law 10780
refl 10776
law 10782
subst 10779 10775 10604 10781 10783
addS 10604 0
law 10785
subst 10623 10776 10773 10784 10786
refl 10614
law 10788
subst 10774 10614 10773 10787 10789
= 10611 193
= 10610 1
+ 1 10589
+ 1 10793
+ 51 10794
* 428 10795
+ 5 648
+ 5 10797
+ 51 10798
* 7385 10799
= 10800 1
+ 1 10599
+ 10795 10802
+ 5 10616
+ 10799 10804
= 10805 1
+ 10794 10802
+ 51 10807
+ 10798 10804
+ 51 10809
= 10810 428
= 10809 1
+ 10793 10802
+ 1 10813
+ 10797 10804
+ 5 10815
= 10816 8
= 10815 1
+ 10589 10802
+ 1 10819
+ 648 10804
+ 5 10821
= 10822 8
+ 648 8
+ 5 10660
= 10824 10825
spec 10667 1 10668
spec 10826 10599 10827
refl 10820
law 10829
subst 10823 10819 10601 10828 10830
+ 10797 1
= 10832 10825
spec 22 10589 7166
spec 10833 10802 10834
subst 10818 10820 10602 10831 10835
refl 10814
law 10837
subst 10817 10813 10602 10836 10838
+ 10798 1
+ 5 10832
= 10840 10841
spec 22 10793 7166
spec 10842 10802 10843
subst 10812 10814 10603 10839 10844
refl 10808
law 10846
subst 10811 10807 10603 10845 10847
+ 10799 1
+ 51 10840
= 10849 10850
spec 9256 10794 9257
spec 10851 10802 10852
subst 10806 10808 10604 10848 10853
* 51 10795
* 1 10795
+ 10855 10856
* 51 10799
* 5 10799
+ 10858 10859
= 10860 1
+ 10795 10856
+ 10799 10859
= 10863 10849
= 10859 1
* 1 10794
+ 52 10866
* 5 10798
+ 7217 10868
= 10869 1
+ 1 10866
+ 5 10868
= 10872 8
= 10868 1
* 1 10793
+ 10589 10875
* 5 10797
+ 648 10877
= 10878 10660
* 5 8
+ 648 59
= 10880 10881
spec 73 1 7271
spec 10882 10589 10883
refl 10876
law 10885
subst 10879 10875 10598 10884 10886
spec 10882 10793 10883
subst 10874 10876 10599 10887 10888
refl 10871
law 10890
subst 10873 10866 10599 10889 10891
+ 1 10868
= 10869 10893
refl 10867
law 10895
subst 10894 52 1 7279 10896
subst 10870 10871 10802 10892 10897
spec 7286 10794 7287
subst 10865 10867 10802 10898 10899
refl 10862
law 10901
subst 10864 10856 10802 10900 10902
+ 1 10859
= 10860 10904
= 10858 1
* 51 10794
+ 9371 10907
* 51 10798
+ 9371 10909
= 10910 1
+ 51 10907
+ 51 10909
= 10913 428
= 10909 1
* 51 10793
+ 55 10916
* 51 10797
+ 358 10918
= 10919 1
+ 1 10916
+ 5 10918
= 10922 8
= 10918 1
* 51 10589
+ 55 10925
* 51 648
+ 358 10927
= 10928 1
+ 1 10925
+ 5 10927
= 10931 8
spec 56 10589 1471
refl 10930
law 10934
subst 10932 10925 10589 10933 10935
+ 1 10927
= 10928 10937
refl 10926
law 10939
subst 10938 55 1 7782 10940
subst 10929 10930 10793 10936 10941
spec 8676 1 8677
spec 8675 10589 10943
subst 10924 10926 10793 10942 10944
refl 10921
law 10946
subst 10923 10916 10793 10945 10947
+ 1 10918
= 10919 10949
refl 10917
law 10951
subst 10950 55 1 7782 10952
subst 10920 10921 10794 10948 10953
spec 8675 10793 10943
subst 10915 10917 10794 10954 10955
refl 10912
law 10957
subst 10914 10907 10794 10956 10958
+ 1 10909
= 10910 10960
refl 10908
law 10962
subst 10961 9371 51 9386 10963
subst 10911 10912 10795 10959 10964
spec 9393 10794 9394
subst 10906 10908 10795 10965 10966
refl 10857
law 10968
subst 10905 10855 10795 10967 10969
subst 10861 10862 10803 10903 10970
spec 7389 1 7390
spec 7388 10795 10972
subst 10801 10857 10803 10971 10973
subst 10801 10803 10604 10854 10974
* 428 10606
* 7385 10609
= 10977 7386
= 10609 1
* 428 428
* 7385 7385
= 10981 1
+ 428 10793
spec 9255 10793 9834
* 1 428
+ 9391 10985
* 51 7385
* 5 7385
+ 10987 10988
= 10989 1
+ 428 10985
+ 7385 10988
= 10992 9254
= 10988 1
+ 52 10589
+ 7217 648
+ 1 648
= 10996 10997
refl 10995
law 10999
subst 10998 52 1 7279 11000
spec 7286 1 7287
subst 10994 10995 10793 11001 11002
refl 10991
law 11004
subst 10993 10985 10793 11003 11005
+ 1 10988
= 10989 11007
= 10987 1
+ 9371 358
= 11010 1
+ 51 55
+ 51 358
= 11013 428
refl 11012
law 11015
subst 11014 55 1 7782 11016
+ 1 358
= 11010 11018
refl 9392
law 11020
subst 11019 9371 51 9386 11021
subst 11011 11012 428 11017 11022
spec 9393 1 9394
subst 11009 9392 428 11023 11024
refl 10986
law 11026
subst 11008 9391 428 11025 11027
subst 10990 10991 10983 11006 11028
spec 7388 428 10972
subst 10982 10986 10983 11029 11030
subst 10982 10983 10795 10984 11031
* 428 193
* 7385 6
= 11034 7386
refl 11033
law 11036
subst 11035 193 428 9857 11037
* 1 6
= 10609 11039
refl 10606
law 11041
subst 11040 193 428 9857 11042
subst 10979 11033 10980 11038 11043
subst 10979 10980 10795 11032 11044
refl 10976
law 11046
subst 10978 10606 10795 11045 11047
* 1 10609
= 10610 11049
refl 10607
law 11051
subst 11050 193 428 9857 11052
subst 10792 10976 10796 11048 11053
subst 10792 10796 10604 10975 11054
refl 10608
law 11056
subst 10791 10607 10604 11055 11057
subst 10613 10773 10614 10790 11058
subst 10613 10614 10605 10772 11059
subst 10612 10608 10605 11060 11057
+ 51 428
+ 51 10793
* 11062 11063
+ 51 7385
+ 51 10797
* 11065 11066
= 11067 1
+ 1 10802
+ 51 11069
+ 11063 11070
+ 5 10804
+ 51 11072
+ 11066 11073
= 11074 1
+ 10793 11070
+ 51 11076
+ 10797 11073
+ 51 11078
= 11079 428
= 11078 1
+ 10589 11070
+ 1 11082
+ 648 11073
+ 5 11084
= 11085 8
= 11084 1
+ 10589 11069
+ 51 11088
+ 648 11072
+ 51 11090
= 11091 428
= 11090 1
spec 10826 10802 10827
subst 11093 10820 10602 10831 11094
refl 11089
law 11096
subst 11092 11088 10602 11095 11097
spec 10662 11069 10669
subst 11087 11089 10630 11098 11099
refl 11083
law 11101
subst 11086 11082 10630 11100 11102
spec 10833 11070 10834
subst 11081 11083 10631 11103 11104
subst 11081 10631 10604 10632 11105
refl 11077
law 11107
subst 11080 11076 10604 11106 11108
+ 11066 1
+ 51 10832
= 11110 11111
spec 9256 10793 9257
spec 11112 11070 11113
subst 11075 11077 10605 11109 11114
* 51 11063
* 428 11063
+ 11116 11117
* 51 11066
* 7385 11066
+ 11119 11120
= 11121 1
+ 11063 11117
+ 11066 11120
= 11124 11110
= 11120 1
+ 1 10598
+ 11063 11127
+ 5 10615
+ 11066 11129
= 11130 1
+ 10793 11127
+ 51 11132
+ 10797 11129
+ 51 11134
= 11135 428
= 11134 1
+ 10589 11127
+ 1 11138
+ 648 11129
+ 5 11140
= 11141 8
spec 10826 10598 10827
refl 11139
law 11144
subst 11142 11138 10802 11143 11145
spec 10833 11127 10834
subst 11137 11139 11069 11146 11147
refl 11133
law 11149
subst 11136 11132 11069 11148 11150
spec 11112 11127 11113
subst 11131 11133 11070 11151 11152
* 1 11063
+ 11116 11154
* 5 11066
+ 11119 11156
= 11157 1
+ 11063 11154
+ 11066 11156
= 11160 11110
= 11156 1
+ 52 10875
+ 7217 10877
= 11164 1
+ 1 10875
+ 5 10877
= 11167 8
refl 11166
law 11169
subst 11168 10875 10598 10884 11170
+ 1 10877
= 11164 11172
refl 11163
law 11174
subst 11173 52 1 7279 11175
subst 11165 11166 11127 11171 11176
spec 7286 10793 7287
subst 11162 11163 11127 11177 11178
refl 11159
law 11180
subst 11161 11154 11127 11179 11181
+ 1 11156
= 11157 11183
= 11119 1
+ 9371 10916
+ 9371 10918
= 11187 1
+ 51 10916
+ 51 10918
= 11190 428
refl 11189
law 11192
subst 11191 10916 10793 10945 11193
= 11187 10949
refl 11186
law 11196
subst 11195 9371 51 9386 11197
subst 11188 11189 11063 11194 11198
spec 9393 10793 9394
subst 11185 11186 11063 11199 11200
refl 11155
law 11202
subst 11184 11116 11063 11201 11203
subst 11158 11159 11128 11182 11204
spec 7388 11063 10972
subst 11126 11155 11128 11205 11206
subst 11126 11128 11070 11153 11207
refl 11123
law 11209
subst 11125 11117 11070 11208 11210
+ 1 11120
= 11121 11212
refl 11118
law 11214
subst 11213 11116 11063 11201 11215
subst 11122 11123 11071 11211 11216
* 11065 1
+ 55 7386
= 11218 11219
spec 7389 428 7390
spec 11220 11063 11221
subst 11068 11118 11071 11217 11222
subst 11068 11071 10605 11115 11223
* 193 1
s 11225
* 11062 11226
* 11065 10595
= 11228 11218
= 10595 1
+ 10793 51
+ 10797 51
= 11232 1
+ 51 10589
+ 1 11234
spec 8708 10589 8710
+ 10589 51
+ 1 11237
+ 648 51
+ 5 11239
= 11240 8
= 10660 10997
spec 15 10589 1471
spec 11242 51 11243
refl 11238
law 11245
subst 11241 11237 11234 11244 11246
spec 10833 51 10834
subst 11233 11238 11235 11247 11248
subst 11233 11235 11063 11236 11249
s 10793
= 1 11232
+ 10793 0
s 11253
+ 10797 0
s 11255
= 11256 193
add0 10793
law 11258
refl 11254
law 11260
subst 11257 11253 10793 11259 11261
addS 10793 0
law 11263
subst 11233 11254 11251 11262 11264
refl 11231
law 11266
subst 11252 11231 11251 11265 11267
= 10595 193
= 10594 1
* 428 1
* 7385 5
= 11272 1
+ 55 10589
+ 358 648
= 11275 10997
refl 11274
law 11277
subst 11276 55 1 7782 11278
spec 7388 1 10972
subst 11273 11274 10793 11279 11280
= 10594 64
refl 11225
law 11283
subst 11282 193 428 9857 11284
subst 11270 11271 10793 11281 11285
refl 11226
law 11287
subst 11269 11225 10793 11286 11288
subst 11230 11251 11231 11268 11289
subst 11230 11231 11063 11250 11290
refl 11227
law 11292
subst 11229 11226 11063 11291 11293
* 1 10595
= 10596 11295
s 193
= 4744 1
+ 428 51
+ 7385 51
= 11300 1
+ 51 9838
+ 51 9806
= 11303 428
refl 11302
law 11305
subst 11304 9838 428 9840 11306
spec 9255 51 9834
subst 11301 11302 11062 11307 11308
s 428
= 1 11300
+ 428 0
s 11312
+ 7385 0
s 11314
= 11315 193
add0 428
law 11317
refl 11313
law 11319
subst 11316 11312 428 11318 11320
addS 428 0
law 11322
subst 11301 11313 11310 11321 11323
refl 11299
law 11325
subst 11311 11299 11310 11324 11326
= 4744 193
refl 11297
law 11329
subst 11328 193 428 9857 11330
subst 11298 11310 11299 11327 11331
subst 11298 11299 11062 11309 11332
* 11297 11226
refl 11334
law 11335
subst 11296 11297 11062 11333 11336
subst 10597 11227 11064 11294 11337
subst 10597 11064 10605 11224 11338
subst 10597 10605 10608 11061 11339
subst 10592 193 5 10593 11340
mp 10585 10586 11341
intro 11342
mp 10582 1471 11343
intro 11344
gen 11345
mp 196 10576 11346
intro 11347
dne 11348
intro 11349
gen 11350
mp 656 10574 11351
intro 11352
spec 198 1 1471
spec 2092 1 2093
mp 592 11355 1471
subst 1591 1 0 1471 1974
mp 2090 11356 11357
intro 11358
mp 192 11354 11359
intro 11360
gen 11361
mp 647 11353 11362
intro 11363
= 8 261
imp 11365 89
all 11366
imp 11367 89
imp 11368 631
imp 592 11369
all 11370
imp 11371 635
imp 11372 89
imp 11373 89
imp 592 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
imp 643 11379
all 11380
imp 216 89
all 11382
imp 11383 89
imp 11384 631
imp 592 11385
all 11386
imp 11387 200
imp 11388 89
imp 11389 89
imp 592 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
ind 643
= 59 168
imp 11397 89
all 11398
imp 11399 89
imp 11384 11400
imp 592 11401
all 11402
imp 102 89
imp 11403 11404
imp 11405 89
imp 11406 89
imp 432 11407
imp 11408 89
spec 11393 193 1471
mp 432 1471 9775
= 428 0
imp 11412 89
all 11413
imp 11414 89
spec 181 0 1471
imp 108 592
imp 588 11417
all 11418
spec 125 51 1471
spec 11419 1 11420
spec 11418 0 11421
mp 592 11422 1471
mp 11384 11423 1471
mp 11415 11416 11424
intro 11425
dne 11426
intro 11427
intro 11428
gen 11429
mp 11403 1471 11430
mp 102 11431 6510
intro 11432
mp 11406 11411 11433
intro 11434
mp 11409 11410 11435
intro 11436
mp 11395 11396 11437
= 8 238
imp 11439 89
all 11440
imp 11441 89
imp 11442 631
imp 592 11443
all 11444
imp 848 89
imp 11445 11446
imp 11447 89
imp 11448 89
imp 592 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
* 5 168
= 428 11455
imp 11456 89
all 11457
imp 11458 89
* 17 261
= 59 11460
imp 11461 89
all 11462
imp 11463 89
imp 11368 11464
imp 592 11465
all 11466
= 113 11455
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11467 11472
imp 11473 89
imp 11474 89
imp 11459 11475
imp 11476 89
spec 11452 11039 1471
= 428 168
imp 11479 89
all 11480
imp 11481 89
spec 599 1 1471
spec 598 6 11483
mp 592 11484 1471
spec 432 5 1471
mp 11482 11485 11486
mp 11459 1471 11487
= 1 168
imp 11489 89
= 70 112
imp 11491 89
all 11492
imp 11493 89
= 70 148
imp 11495 89
all 11496
imp 11497 89
imp 11494 11498
spec 612 1 1471
spec 611 5 11500
spec 11499 168 11501
imp 672 720
imp 592 11503
spec 11504 1 1471
mp 592 11505 1471
spec 614 17 9088
spec 209 168 9086
mp 11368 11508 1471
mp 11490 11509 1471
mp 278 11507 11510
mp 627 11506 11511
mp 631 11502 11512
mp 11464 1471 11513
intro 11514
= 64 11455
spec 11462 5 1471
= 9209 11460
subst 1591 1 168 1471 1974
* 1 261
= 266 11520
spec 66 168 1471
spec 11521 5 11522
subst 11518 168 1 11519 11523
mp 11516 11517 11524
intro 11525
mp 11464 1471 11526
intro 11527
mp 11490 11515 11528
intro 11529
dne 11530
intro 11531
intro 11532
gen 11533
mp 11467 1471 11534
= 8 11455
imp 11536 89
all 11537
imp 11538 89
spec 5626 1 5627
spec 6687 11039 11540
mp 121 11541 1471
spec 622 1 1471
spec 621 6 11543
mp 11482 11544 11486
mp 11539 11542 11545
mp 11471 11535 11546
intro 11547
mp 11474 11488 11548
intro 11549
mp 11477 11478 11550
intro 11551
intro 11552
mp 121 1471 1471
intro 11554
intro 11555
mp 636 1471 11556
intro 11557
dne 11558
mp 121 11553 11559
intro 11560
mp 634 1471 1471
intro 11562
intro 11563
mp 636 1471 11564
intro 11565
dne 11566
mp 634 11561 11567
intro 11568
mp 637 1471 1471
intro 11570
intro 11571
mp 639 1471 11572
intro 11573
dne 11574
mp 637 11569 11575
intro 11576
mp 639 1471 5801
intro 11578
dne 11579
mp 592 11577 11580
intro 11581
mp 640 11582 1471
mp 11454 1471 11583
intro 11584
gen 11585
mp 642 1471 11586
intro 11587
dne 11588
intro 11589
gen 11590
mp 11381 11438 11591
gen 11592
mp 645 11364 11593
intro 11594
+ 7220 1
= 11596 69
imp 11597 89
all 11598
imp 11599 89
= 25 7220
imp 11601 89
all 11602
imp 11603 89
= 113 8063
imp 11605 89
all 11606
imp 11607 89
+ 8063 1
= 11609 5
imp 11610 89
all 11611
imp 11612 89
imp 11613 121
imp 11608 11614
spec 6688 7217 6689
spec 11615 59 11616
= 5 7217
imp 1527 121
spec 110 5 1471
spec 11619 7217 11620
= 1 7220
refl 7217
law 11623
subst 11622 7217 5 7243 11624
mp 11618 11621 11625
mp 11604 11617 11626
= 11609 148
imp 11628 89
all 11629
imp 11630 89
imp 592 11631
imp 8895 11632
= 147 8074
imp 11634 89
all 11635
imp 11636 89
imp 108 11637
imp 6738 11638
all 11639
= 5355 112
imp 11641 89
all 11642
imp 11643 89
+ 2194 1
= 11645 148
imp 11646 89
all 11647
imp 11648 89
imp 108 11649
imp 11644 11650
all 11651
all 11652
spec 157 5 1471
spec 11653 5 11654
spec 11640 51 11655
spec 11633 1 11656
mp 5836 11657 5838
mp 592 11658 1471
mp 11600 11627 11659
intro 11660
gen 11661
gen 11662
mp 623 11595 11663
intro 11664
+ 9808 1
= 11666 9806
imp 11667 89
all 11668
imp 11669 89
= 7941 18
imp 11671 89
all 11672
imp 11673 89
imp 11674 6685
all 11675
spec 166 5 1471
spec 11676 1 11677
spec 164 51 11678
= 169 9806
imp 11680 89
all 11681
imp 11682 89
= 11666 168
imp 11684 89
all 11685
imp 11686 89
+ 8225 1
= 11688 261
imp 11689 89
all 11690
imp 11691 89
= 11688 5
imp 11693 89
all 11694
imp 11695 89
imp 4484 11696
imp 11692 11697
+ 7397 1
= 11699 17
imp 11700 89
all 11701
imp 11702 89
= 11699 5
imp 11704 89
all 11705
imp 11706 89
imp 108 11707
imp 11703 11708
all 11709
spec 125 9806 1471
spec 11710 6 11711
spec 11698 9838 11712
= 9806 6
imp 9810 11696
spec 110 9806 1471
spec 11715 6 11716
refl 6
law 11718
subst 11489 6 7385 9827 11719
subst 9810 7385 6 11720 9807
mp 11714 11717 11721
mp 11687 11713 11722
= 7 9806
imp 11724 89
all 11725
imp 11726 89
= 400 168
imp 11728 89
all 11729
imp 11730 89
imp 186 4484
imp 11731 11732
spec 5899 193 5900
spec 11733 9838 11734
mp 173 11735 1471
= 193 9838
imp 9837 186
spec 110 193 1471
spec 11738 9838 11739
subst 9841 9838 428 9840 9855
subst 9837 428 9838 11741 9857
mp 11737 11740 11742
mp 11727 11736 11743
mp 11683 11723 11744
mp 11670 11679 11745
intro 11746
gen 11747
gen 11748
mp 616 11665 11749
intro 11750
= 1589 657
imp 11752 89
all 11753
imp 11754 89
* 112 64
= 11756 69
spec 11753 64 1471
* 127 2189
= 11759 1
* 601 5
* 8074 17
= 11762 9209
refl 11761
law 11764
subst 11763 601 17 1471 11765
= 1 11762
spec 8581 1 8582
spec 8109 5 11768
subst 11767 11761 11756 11769 11765
subst 11760 11761 69 11766 11770
mp 11757 11758 11771
intro 11772
mp 11755 1471 11773
intro 11774
gen 11775
mp 604 1471 11776
intro 11777
dne 11778
intro 11779
gen 11780
gen 11781
gen 11782
mp 613 11751 11783
intro 11784
+ 9371 1
= 11786 69
imp 11787 89
all 11788
imp 11789 89
= 428 9371
imp 11791 89
all 11792
imp 11793 89
= 11786 5
imp 11795 89
all 11796
imp 11797 89
imp 11798 592
imp 11794 11799
spec 11419 9371 11420
spec 11800 59 11801
= 51 9371
= 51 1
imp 11804 592
spec 110 51 1471
spec 11805 9371 11806
= 1 9371
refl 9371
law 11809
subst 11808 9371 51 9386 11810
mp 11803 11807 11811
mp 11794 11802 11812
= 11786 148
imp 11814 89
all 11815
imp 11816 89
imp 592 11817
imp 782 11818
= 6749 8074
imp 11820 89
all 11821
imp 11822 89
imp 108 11823
imp 668 11824
all 11825
spec 6764 5 6765
spec 11826 51 11827
spec 11819 1 11828
mp 588 11829 1471
mp 592 11830 1471
mp 11790 11813 11831
intro 11832
intro 11833
gen 11834
gen 11835
mp 600 11785 11836
intro 11837
= 51 365
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 363 11843
imp 11844 89
= 51 300
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 298 11850
imp 11851 89
= 51 388
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 386 11857
imp 11858 89
imp 11852 11859
imp 376 11860
all 11861
all 11862
imp 11845 89
imp 11863 11864
imp 11865 89
imp 11866 89
imp 11845 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
spec 582 51 1471
s 9371
= 357 11874
imp 11875 89
all 11876
imp 11877 89
* 1 11874
+ 11879 51
= 51 11880
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 11878 11885
imp 11886 89
* 168 51
s 11888
= 7 11889
imp 11890 89
all 11891
imp 11892 89
* 1 11889
+ 11894 5
= 51 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
imp 11893 11900
imp 11901 89
* 380 51
s 11903
= 379 11904
imp 11905 89
all 11906
imp 11907 89
* 1 11904
+ 11909 377
= 51 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11908 11915
imp 11916 89
imp 11902 11917
imp 376 11918
all 11919
all 11920
imp 11887 89
imp 11921 11922
imp 11923 89
imp 11924 89
imp 11887 11925
imp 11926 89
spec 11870 51 1471
+ 356 0
= 11929 11874
spec 11876 0 1471
= 11929 1
+ 51 51
= 1 11874
= 11874 1
= 1 11933
= 11933 1
+ 51 0
s 11938
= 11939 193
add0 51
law 11941
refl 11939
law 11943
subst 11940 11938 51 11942 11944
addS 51 0
law 11946
subst 11937 11939 356 11945 11947
refl 11933
law 11949
subst 11936 11933 356 11948 11950
= 11874 193
refl 11874
law 11953
subst 11952 9371 51 9386 11954
subst 11935 356 11933 11951 11955
subst 11934 11874 11933 11956 11954
+ 11933 0
add0 11933
law 11959
= 11929 9843
refl 11929
law 11962
subst 11961 356 11933 11951 11963
subst 11932 11958 11933 11960 11964
subst 11932 11933 11874 11957 11965
mp 11930 11931 11966
intro 11967
mp 11878 1471 11968
* 0 11874
+ 11970 51
= 51 11971
spec 11882 0 1471
= 1 11971
= 11971 1
+ 0 51
spec 3 51 1471
= 11971 9838
= 11970 1
* 0 11933
spec 49 11933 1471
= 11970 48
refl 11970
law 11983
subst 11982 11874 11933 11956 11984
subst 11979 11980 0 11981 11985
refl 11971
law 11987
subst 11978 11970 0 11986 11988
subst 11975 11976 51 11977 11989
subst 11974 11971 51 11990 11988
mp 11972 11973 11991
intro 11992
mp 11884 11969 11993
intro 11994
mp 11887 1471 11995
mp 11921 1471 5912
mp 11887 11997 11995
intro 11998
mp 11924 11996 11999
intro 12000
mp 11927 11928 12001
intro 12002
mp 11872 11873 12003
intro 12004
mp 584 11838 12005
intro 12006
imp 204 89
spec 236 1 1471
spec 235 5 12009
mp 12008 12010 1471
mp 186 1471 12011
intro 12012
dne 12013
intro 12014
gen 12015
gen 12016
mp 572 12007 12017
intro 12018
= 239 3941
imp 12020 89
all 12021
imp 12022 89
+ 3946 127
= 17 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 12023 12029
imp 12030 89
imp 12031 89
imp 3938 12032
imp 12033 89
imp 12034 89
imp 372 12035
imp 12036 89
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
imp 3966 104
imp 12043 12044
all 12045
all 12046
imp 567 12047
all 12048
= 239 359
imp 12050 89
all 12051
imp 12052 89
+ 364 127
= 17 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12053 12059
imp 12060 89
imp 12061 89
imp 399 12062
imp 12063 89
imp 12064 89
imp 372 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 424 104
imp 12073 12074
all 12075
all 12076
ind 567
spec 426 5 1471
mp 12073 12079 1471
subst 1527 51 1 3926 12080
intro 12081
intro 12082
gen 12083
gen 12084
mp 12077 12078 12085
= 17 266
imp 12087 89
imp 1146 12088
imp 12089 89
imp 12090 89
all 12091
= 400 4133
imp 12093 89
all 12094
imp 12095 89
+ 4138 112
= 17 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 12096 12102
imp 12103 89
imp 12104 89
imp 4127 12105
imp 12106 89
imp 12107 89
imp 372 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
= 5 249
imp 12117 89
imp 2141 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 12116 12123
spec 538 17 1471
spec 12124 5 12125
mp 12043 12126 1471
= 17 249
imp 12128 89
imp 2141 12129
imp 12130 89
imp 12131 89
all 12132
= 239 4133
imp 12134 89
all 12135
imp 12136 89
+ 4138 127
= 17 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12137 12143
imp 12144 89
imp 12145 89
imp 4127 12146
imp 12147 89
imp 12148 89
imp 372 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
all 12155
imp 12156 89
imp 4199 89
imp 4246 12158
imp 12159 89
imp 12160 89
imp 372 12161
imp 12162 89
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
all 12167
imp 12168 89
= 5 9978
imp 12170 89
imp 2073 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 12169 12176
spec 538 112 1471
spec 12177 5 12178
mp 12157 12179 1471
= 10445 1
mp 12128 1471 1471
intro 12182
intro 12183
mp 12130 1471 12184
intro 12185
dne 12186
subst 7039 17 249 12187 7046
= 10445 9978
= 1046 1224
imp 12190 89
all 12191
imp 12192 89
+ 1229 240
= 17 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12193 12199
imp 12200 89
imp 12201 89
imp 1221 12202
imp 12203 89
imp 12204 89
imp 372 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
all 12211
imp 12212 89
imp 2073 1527
imp 12213 12214
imp 1526 104
imp 1372 12216
all 12217
spec 12218 5 1471
spec 12215 1 12219
= 112 246
imp 12221 89
imp 2290 12222
mp 2290 1471 1471
intro 12224
intro 12225
mp 12223 1471 12226
intro 12227
dne 12228
mp 2290 12220 12229
mp 2141 1471 1471
intro 12231
intro 12232
mp 12130 1471 12233
intro 12234
dne 12235
mp 2141 12230 12236
refl 246
law 12238
subst 12189 5 1 12237 12239
subst 12181 249 17 12188 12240
mp 12221 1471 1471
intro 12242
intro 12243
mp 12223 1471 12244
intro 12245
dne 12246
subst 2180 246 17 12241 12247
mp 2077 1471 12248
intro 12249
gen 12250
mp 12133 12180 12251
intro 12252
dne 12253
mp 37 1471 12254
intro 12255
gen 12256
mp 12092 12127 12257
intro 12258
dne 12259
intro 12260
intro 12261
gen 12262
gen 12263
intro 12264
gen 12265
mp 12049 12086 12266
mp 568 12019 12267
intro 12268
imp 12092 89
= 112 249
imp 12271 89
imp 2141 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
s 10445
= 7 12278
imp 12279 89
all 12280
imp 12281 89
* 1 12278
+ 12283 5
= 112 12284
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 12282 12289
imp 12290 89
imp 12291 89
all 12292
imp 4325 89
all 12294
imp 12295 89
all 12296
spec 455 5 1471
spec 12297 1 12298
spec 453 112 12299
= 127 9978
imp 12301 89
imp 2073 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
spec 12305 1 1471
= 127 365
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 363 12313
imp 12314 89
= 457 300
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 298 12320
imp 12321 89
= 457 388
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 386 12327
imp 12328 89
imp 12322 12329
imp 1116 12330
all 12331
all 12332
= 169 1121
imp 12334 89
all 12335
imp 12336 89
+ 1126 17
= 127 12338
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12337 12343
imp 12344 89
imp 12345 89
imp 12333 12346
imp 12347 89
imp 12348 89
imp 12315 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
spec 2139 17 1471
= 357 4394
imp 12356 89
all 12357
imp 12358 89
+ 4399 51
= 112 12360
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
imp 12359 12365
imp 12366 89
* 380 127
s 12368
= 379 12369
imp 12370 89
all 12371
imp 12372 89
* 1 12369
+ 12374 377
= 240 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12373 12380
imp 12381 89
imp 959 12382
imp 498 12383
all 12384
all 12385
imp 12386 12292
imp 12387 89
imp 12388 89
imp 12367 12389
imp 12390 89
spec 12352 5 1471
mp 12367 1471 1471
= 400 1222
imp 12394 89
all 12395
imp 12396 89
* 4438 240
s 12398
= 4513 12399
imp 12400 89
all 12401
imp 12402 89
* 1 12399
+ 12404 3754
= 457 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12403 12410
imp 12411 89
imp 5151 12412
imp 12397 12413
* 380 457
s 12415
= 379 12416
imp 12417 89
all 12418
imp 12419 89
* 1 12416
+ 12421 377
= 494 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
imp 12420 12427
imp 12428 89
imp 815 12429
imp 4203 12430
all 12431
spec 12432 5 1471
spec 12414 1 12433
= 1630 1022
imp 12435 89
all 12436
imp 12437 89
imp 5395 4484
imp 5680 12439
spec 5899 457 5900
spec 12440 458 12441
mp 498 12442 1471
spec 102 457 1471
mp 12438 12443 12444
mp 3935 12434 12445
mp 959 12446 1471
intro 12447
intro 12448
gen 12449
gen 12450
mp 12386 1471 12451
mp 12291 12452 1471
intro 12453
mp 12388 12393 12454
intro 12455
mp 12391 12392 12456
intro 12457
mp 12354 12355 12458
intro 12459
mp 2141 1471 12460
+ 503 1
* 3939 17
s 12463
= 12462 12464
imp 12465 89
all 12466
imp 12467 89
* 1 12464
+ 12469 502
= 112 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12468 12475
imp 12476 89
= 239 12464
imp 12478 89
all 12479
imp 12480 89
+ 12469 127
= 112 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12481 12487
imp 12488 89
* 4131 112
s 12490
= 1046 12491
imp 12492 89
all 12493
imp 12494 89
* 1 12491
+ 12496 240
= 127 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12495 12502
imp 12503 89
= 7 12491
imp 12505 89
all 12506
imp 12507 89
+ 12496 5
= 127 12509
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 12508 12514
imp 12515 89
imp 12516 2180
imp 12504 12517
* 4184 127
s 12519
= 169 12520
imp 12521 89
all 12522
imp 12523 89
* 1 12520
+ 12525 17
= 240 12526
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12524 12531
imp 12532 89
= 7 12520
imp 12534 89
all 12535
imp 12536 89
+ 12525 5
= 240 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12545 104
imp 12533 12546
all 12547
imp 5151 104
imp 5139 12549
all 12550
all 12551
= 494 329
imp 12553 89
all 12554
imp 12555 89
imp 12556 89
imp 327 12557
imp 12558 89
= 494 341
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 340 12564
imp 12565 89
imp 12566 104
imp 12559 12567
all 12568
all 12569
all 12570
spec 354 17 1471
spec 12571 5 12572
spec 12552 238 12573
spec 12548 112 12574
spec 12518 249 12575
mp 12489 12576 1471
= 1046 241
imp 12578 89
all 12579
imp 12580 89
= 1478 458
imp 12582 89
all 12583
imp 12584 89
* 458 112
s 12586
= 7 12587
imp 12588 89
all 12589
imp 12590 89
* 1 12587
+ 12592 5
= 127 12593
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 12591 12598
imp 12599 89
+ 1121 1
= 12601 12491
imp 12602 89
all 12603
imp 12604 89
+ 12496 1120
= 127 12606
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 12605 12611
imp 12612 89
imp 12600 12613
imp 12585 12614
imp 3935 12383
all 12616
spec 12617 127 1471
spec 12615 1 12618
spec 92 238 1471
mp 12581 12619 12620
mp 12291 12621 1471
mp 12477 12577 12622
mp 12271 12461 12623
intro 12624
mp 12274 12308 12625
intro 12626
mp 12307 1471 12627
intro 12628
gen 12629
mp 12293 12300 12630
intro 12631
dne 12632
intro 12633
mp 481 1471 1471
intro 12635
intro 12636
mp 483 1471 12637
intro 12638
dne 12639
mp 481 12634 12640
intro 12641
mp 465 1471 1471
intro 12643
intro 12644
mp 483 1471 12645
intro 12646
dne 12647
mp 465 12642 12648
intro 12649
mp 484 1471 1471
intro 12651
intro 12652
mp 486 1471 12653
intro 12654
dne 12655
mp 484 12650 12656
intro 12657
mp 486 1471 5042
intro 12659
dne 12660
mp 372 12658 12661
intro 12662
mp 487 12663 1471
mp 12277 1471 12664
intro 12665
gen 12666
mp 489 1471 12667
intro 12668
dne 12669
mp 12270 1471 12670
intro 12671
gen 12672
mp 492 1471 12673
intro 12674
dne 12675
intro 12676
gen 12677
gen 12678
mp 539 12269 12679
intro 12680
imp 316 89
all 12682
+ 759 5
= 12684 17
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 340 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
* 193 5
spec 444 12695 1471
spec 12694 17 12696
imp 348 89
all 12698
imp 12699 89
spec 12698 1 1471
= 12684 240
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 340 12706
imp 12707 89
imp 12708 348
* 685 1
+ 12710 5
= 12711 457
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
imp 4162 12716
imp 12717 89
imp 12718 4171
all 12719
= 309 494
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
imp 298 12725
imp 12726 89
= 494 300
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 298 12732
imp 12733 89
imp 12727 12734
all 12735
all 12736
spec 449 112 1471
spec 12737 17 12738
spec 12720 5 12739
spec 12709 1 12740
mp 316 12741 1471
mp 307 12701 12742
intro 12743
mp 12700 1471 12744
intro 12745
gen 12746
mp 12683 12697 12747
intro 12748
dne 12749
gen 12750
gen 12751
gen 12752
mp 456 12681 12753
intro 12754
mp 298 1471 1471
intro 12756
intro 12757
mp 315 1471 12758
intro 12759
dne 12760
mp 298 1471 12761
mp 313 1471 1471
intro 12763
intro 12764
mp 315 1471 12765
intro 12766
dne 12767
spec 331 1 1471
+ 6622 17
= 12770 42
= 759 328
spec 66 294 1471
spec 12772 1 12773
refl 309
law 12775
subst 12771 308 299 12774 12776
= 1 12770
subst 12778 309 127 1471 12776
subst 1474 309 300 12777 12779
mp 301 12769 12780
intro 12781
mp 333 1471 12782
intro 12783
gen 12784
mp 312 12768 12785
intro 12786
dne 12787
mp 304 12762 12788
intro 12789
intro 12790
gen 12791
gen 12792
gen 12793
gen 12794
mp 450 12755 12795
intro 12796
= 279 168
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
imp 278 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 443 12807
all 12808
= 7 168
imp 12810 89
all 12811
imp 12812 89
+ 529 5
= 12814 0
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12813 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
ind 443
+ 58 0
= 12826 0
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 432 12831
imp 12832 89
spec 12822 0 1471
* 193 0
+ 12835 0
= 12836 0
spec 12828 0 1471
* 6 0
+ 12839 0
= 12840 1
mul0 193
law 12842
add0 12835
law 12844
subst 12841 12835 0 12843 12845
mp 12837 12838 12846
intro 12847
mp 12830 11411 12848
intro 12849
mp 12833 12834 12850
intro 12851
mp 12824 12825 12852
+ 249 5
= 12854 261
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
imp 8873 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
mp 437 1471 1471
intro 12865
intro 12866
mp 439 1471 12867
intro 12868
dne 12869
+ 9978 5
= 12871 238
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 8964 12876
imp 12877 89
imp 12878 89
all 12879
imp 12880 89
= 6 261
imp 12882 89
= 4433 238
imp 12884 89
all 12885
imp 12886 89
+ 249 168
= 12888 261
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12887 12893
imp 12894 89
spec 12879 6 1471
imp 9805 89
= 4439 5
imp 12898 89
all 12899
imp 12900 89
imp 12897 12901
imp 4484 12902
spec 210 6 1471
spec 12903 261 12904
mp 5844 12905 1471
mp 12883 12906 1471
mp 12887 1471 12907
+ 266 6
= 12909 168
spec 12890 1 1471
+ 246 168
= 12912 1
s 279
+ 246 17
s 12915
= 12916 193
refl 12914
law 12918
subst 12917 279 17 1471 12919
addS 266 5
law 12921
subst 12913 12914 168 12920 12922
mp 12910 12911 12923
intro 12924
mp 12892 12908 12925
intro 12926
mp 12895 12896 12927
intro 12928
mp 12881 1471 12929
intro 12930
+ 249 0
= 12932 261
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 3986 12937
imp 12938 89
spec 12879 0 1471
spec 432 112 1471
mp 3986 1471 12941
* 261 193
+ 12943 0
= 12944 168
spec 12934 193 1471
* 238 6
+ 12947 0
= 12948 1
+ 266 261
+ 246 238
= 12951 1
+ 64 1
+ 64 168
= 12953 12954
= 1 238
subst 11489 6 261 1471 11719
refl 261
law 12958
subst 12956 261 6 12957 12959
+ 58 6
refl 12961
law 12962
subst 12955 6 261 12960 12963
subst 12952 12909 168 12923 12964
mulS 261 1
law 12966
add0 12943
law 12968
subst 12949 12943 12950 12967 12969
subst 12949 12950 168 12965 12970
mp 12945 12946 12971
intro 12972
mp 12936 12942 12973
intro 12974
mp 12939 12940 12975
intro 12976
mp 12881 1471 12977
intro 12978
mp 12883 12931 12979
intro 12980
dne 12981
mp 12881 1471 12982
intro 12983
gen 12984
mp 436 12870 12985
intro 12986
dne 12987
intro 12988
mp 278 1471 1471
intro 12990
intro 12991
mp 439 1471 12992
intro 12993
dne 12994
mp 278 12989 12995
mp 12864 1471 12996
intro 12997
gen 12998
mp 442 1471 12999
intro 13000
dne 13001
intro 13002
gen 13003
mp 12809 12853 13004
gen 13005
mp 445 12797 13006
intro 13007
imp 97 432
spec 175 0 1471
spec 13009 1 13010
mp 97 13011 8855
gen 13012
mp 433 13008 13013
intro 13014
= 5 51
= 17 51
= 239 4394
imp 13018 89
all 13019
imp 13020 89
+ 4399 127
= 112 13022
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
imp 13021 13027
imp 13028 89
= 112 1
imp 4407 13030
imp 13029 13031
= 169 4356
imp 13033 89
all 13034
imp 13035 89
+ 4361 17
= 127 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 13036 13042
imp 13043 89
= 7 4356
imp 13045 89
all 13046
imp 13047 89
+ 4361 5
= 127 13049
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 13048 13054
imp 13055 89
imp 13056 104
imp 13044 13057
all 13058
= 457 329
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
imp 327 13064
imp 13065 89
= 457 341
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
imp 340 13071
imp 13072 89
imp 13073 104
imp 13066 13074
all 13075
all 13076
all 13077
spec 354 5 1471
spec 13078 1 13079
spec 352 0 13080
spec 13059 17 13081
spec 13032 51 13082
mp 412 13083 1471
mp 372 13084 1471
intro 13085
mp 412 1471 1471
intro 13087
intro 13088
mp 414 1471 13089
intro 13090
dne 13091
mp 412 13086 13092
intro 13093
mp 399 1471 1471
intro 13095
intro 13096
mp 414 1471 13097
intro 13098
dne 13099
mp 399 13094 13100
intro 13101
mp 415 1471 1471
intro 13103
intro 13104
mp 417 1471 13105
intro 13106
dne 13107
mp 415 13102 13108
intro 13109
mp 417 1471 5042
intro 13111
dne 13112
mp 372 13110 13113
intro 13114
mp 418 13115 1471
mp 13017 1471 13116
intro 13117
gen 13118
mp 420 1471 13119
intro 13120
dne 13121
mp 13016 1471 13122
intro 13123
gen 13124
mp 423 1471 13125
intro 13126
dne 13127
intro 13128
gen 13129
mp 427 13015 13130
intro 13131
+ 759 17
= 13133 240
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 327 13138
imp 13139 89
+ 6790 112
= 13141 457
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 6603 13146
imp 13147 89
= 7 5956
imp 13149 89
all 13150
imp 13151 89
+ 6790 5
= 13153 457
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13152 13158
imp 13159 89
imp 13160 1527
imp 13148 13161
+ 6802 17
= 13163 494
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
imp 5995 13168
imp 13169 89
= 7 5991
imp 13171 89
all 13172
imp 13173 89
+ 6802 5
= 13175 494
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13174 13180
imp 13181 89
imp 13182 104
imp 13170 13183
all 13184
= 267 902
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 265 13190
imp 13191 89
= 279 902
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 278 13197
imp 13198 89
imp 13199 104
imp 13192 13200
all 13201
all 13202
spec 291 127 1471
spec 13203 293 13204
spec 13185 5 13205
spec 13162 1 13206
+ 5961 5
= 457 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13152 13213
imp 13214 89
imp 13215 13160
+ 6824 5
= 13217 494
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 806 13222
imp 13223 89
imp 815 13224
all 13225
= 902 300
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 298 13231
imp 13232 89
= 309 902
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 298 13238
imp 13239 89
imp 13233 13240
all 13241
all 13242
spec 320 127 1471
spec 13243 112 13244
spec 13226 17 13245
spec 13216 5 13246
mp 336 13247 1471
mp 13140 13207 13248
spec 13216 1 13246
mp 348 13250 1471
mp 12708 13249 13251
intro 13252
intro 13253
gen 13254
gen 13255
gen 13256
gen 13257
gen 13258
mp 355 13132 13259
intro 13260
mp 306 1471 12758
intro 13262
dne 13263
mp 298 1471 13264
spec 13135 1 1471
= 12770 1
subst 13267 300 127 6540 12777
mp 310 13266 13268
intro 13269
mp 13137 1471 13270
intro 13271
gen 13272
mp 303 6533 13273
intro 13274
dne 13275
mp 313 13265 13276
intro 13277
intro 13278
gen 13279
gen 13280
gen 13281
gen 13282
mp 321 13261 13283
intro 13284
imp 251 89
all 13286
= 247 12915
= 3783 5633
imp 13289 2078
spec 3792 17 3793
spec 13290 246 13291
+ 10445 127
= 13293 1
+ 9978 112
+ 10445 112
= 13295 13296
imp 627 1527
imp 121 13298
spec 214 5 1471
spec 13299 1 13300
= 400 241
imp 13302 89
all 13303
imp 13304 89
= 239 458
imp 13306 89
all 13307
imp 13308 89
+ 502 112
= 13310 457
+ 9978 127
= 13312 457
imp 13313 204
imp 13311 13314
imp 13309 13315
= 1046 1022
imp 13317 89
all 13318
imp 13319 89
+ 1120 127
= 13321 494
* 458 1
+ 13323 240
= 13324 494
imp 13325 204
imp 13322 13326
imp 13320 13327
all 13328
= 1478 1222
imp 13330 89
all 13331
imp 13332 89
+ 2115 240
= 13334 902
* 1022 1
+ 13336 17
= 13337 902
imp 13338 204
imp 13335 13339
imp 13333 13340
all 13341
all 13342
= 239 1187
imp 13344 89
all 13345
imp 13346 89
+ 1223 112
= 13348 935
* 1222 1
+ 13350 17
= 13351 935
imp 13352 204
imp 13349 13353
imp 13347 13354
all 13355
all 13356
all 13357
= 247 1036
= 250 1036
imp 13360 204
imp 13359 13361
imp 245 13362
all 13363
all 13364
all 13365
all 13366
spec 259 240 1471
spec 13367 127 13368
spec 13358 17 13369
spec 13343 112 13370
spec 13329 1 13371
spec 13316 5 13372
mp 13305 13373 1471
mp 251 13374 1471
mp 248 13375 1471
mp 108 13301 13376
= 1046 458
imp 13378 89
all 13379
imp 13380 89
= 13293 457
= 13295 457
imp 13383 627
imp 13382 13384
imp 13381 13385
= 1478 1022
imp 13387 89
all 13388
imp 13389 89
+ 1120 240
= 13391 494
+ 13323 127
= 13393 494
imp 13394 204
imp 13392 13395
imp 13390 13396
all 13397
= 1023 1222
imp 13399 89
all 13400
imp 13401 89
+ 2115 457
= 13403 902
imp 13404 13339
imp 13402 13405
all 13406
all 13407
spec 13358 112 13369
spec 13408 17 13409
spec 13398 5 13410
spec 13386 1 13411
mp 245 13412 1471
mp 248 13413 1471
mp 251 13414 1471
mp 204 13377 13415
subst 1477 5 1 13416 1587
subst 1591 1 5 13417 1974
refl 12915
law 13419
subst 13297 5 1 13418 13420
= 1 13310
refl 250
law 13423
subst 13422 250 240 1471 13424
subst 3629 250 12915 13421 13425
subst 13294 240 12915 13426 1471
mp 13288 13292 13427
mp 2077 1471 13428
intro 13429
gen 13430
mp 13287 1471 13431
intro 13432
dne 13433
mp 37 1471 13434
intro 13435
gen 13436
mp 270 1471 13437
intro 13438
dne 13439
intro 13440
mp 283 1471 1471
intro 13442
intro 13443
mp 285 1471 13444
intro 13445
dne 13446
mp 283 13441 13447
intro 13448
mp 285 1471 12992
intro 13450
dne 13451
mp 278 13449 13452
intro 13453
mp 286 13454 1471
intro 13455
mp 271 1471 1471
intro 13457
intro 13458
mp 273 1471 13459
intro 13460
dne 13461
mp 271 13456 13462
intro 13463
mp 265 1471 1471
intro 13465
intro 13466
mp 273 1471 13467
intro 13468
dne 13469
mp 265 13464 13470
intro 13471
mp 274 13472 1471
intro 13473
intro 13474
gen 13475
gen 13476
gen 13477
gen 13478
mp 292 13285 13479
intro 13480
s 13293
+ 13482 1
= 13483 13293
imp 13484 89
all 13485
imp 13486 89
spec 181 247 1471
+ 13310 1
= 13489 13293
imp 13490 89
all 13491
imp 13492 89
= 13483 13310
imp 13494 89
all 13495
imp 13496 89
+ 12586 240
s 13498
+ 13499 1
* 458 17
+ 13501 127
= 13500 13502
imp 13503 89
all 13504
imp 13505 89
+ 13502 1
= 13507 5
imp 13508 89
all 13509
imp 13510 89
= 13500 5
imp 13512 89
all 13513
imp 13514 89
imp 13511 13515
imp 13506 13516
* 1022 127
+ 13518 457
s 13519
+ 13520 1
= 13521 17
imp 13522 89
all 13523
imp 13524 89
= 13521 5
imp 13526 89
all 13527
imp 13528 89
imp 108 13529
imp 13525 13530
all 13531
s 247
spec 125 13533 1471
spec 13532 250 13534
spec 13517 247 13535
+ 10445 241
+ 13537 1
= 13538 13310
imp 13539 89
all 13540
imp 13541 89
= 13483 13537
imp 13543 89
all 13544
imp 13545 89
+ 12586 458
= 13500 13547
imp 13548 89
all 13549
imp 13550 89
+ 13547 1
= 13552 5
imp 13553 89
all 13554
imp 13555 89
imp 13556 13515
imp 13551 13557
spec 13532 12951 13534
spec 13558 250 13559
+ 10445 238
+ 13561 1
= 13562 13537
imp 13563 89
all 13564
imp 13565 89
= 13483 13561
imp 13567 89
all 13568
imp 13569 89
+ 12586 241
= 13500 13571
imp 13572 89
all 13573
imp 13574 89
+ 13571 1
= 13576 5
imp 13577 89
all 13578
imp 13579 89
imp 13580 13515
imp 13575 13581
+ 246 261
spec 13532 13583 13534
spec 13582 12951 13584
= 13533 13583
= 13482 1
imp 13587 13515
spec 110 13533 1471
spec 13588 13583 13589
= 1 13561
addS 246 112
law 13592
refl 13583
law 13594
subst 13591 13583 13533 13593 13595
mp 13586 13590 13596
mp 13570 13585 13597
+ 10445 1
= 13599 10445
imp 13600 89
all 13601
imp 13602 89
+ 12586 1
= 13604 12586
imp 13605 89
all 13606
imp 13607 89
+ 12586 5
= 13576 13609
imp 13610 89
all 13611
imp 13612 89
imp 2040 13613
imp 13608 13614
+ 13518 1
= 13616 13518
imp 13617 89
all 13618
imp 13619 89
+ 13518 17
+ 13621 1
+ 13518 5
= 13622 13623
imp 13624 89
all 13625
imp 13626 89
imp 108 13627
imp 13620 13628
all 13629
+ 4904 1
= 13631 112
imp 13632 89
all 13633
imp 13634 89
+ 4904 17
+ 13636 1
= 13637 135
imp 13638 89
all 13639
imp 13640 89
imp 108 13641
imp 13635 13642
all 13643
all 13644
spec 144 246 1471
spec 13645 246 13646
spec 13630 261 13647
spec 13615 238 13648
spec 92 246 1471
mp 13603 13649 13650
mp 245 13651 1471
mp 13566 13598 13652
mp 13546 13560 13653
+ 502 1
= 13655 13310
imp 13656 89
all 13657
imp 13658 89
= 13538 502
imp 13660 89
all 13661
imp 13662 89
= 13552 13501
imp 13664 89
all 13665
imp 13666 89
+ 13501 1
= 13668 5
imp 13669 89
all 13670
imp 13671 89
imp 13672 13556
imp 13667 13673
+ 13518 1022
+ 13675 1
= 13676 17
imp 13677 89
all 13678
imp 13679 89
= 13676 5
imp 13681 89
all 13682
imp 13683 89
imp 108 13684
imp 13680 13685
all 13686
spec 125 12951 1471
spec 13687 249 13688
spec 13674 250 13689
* 241 168
+ 13691 1
= 13692 502
imp 13693 89
all 13694
imp 13695 89
= 13538 13691
imp 13697 89
all 13698
imp 13699 89
* 458 261
= 13552 13701
imp 13702 89
all 13703
imp 13704 89
+ 13701 1
= 13706 5
imp 13707 89
all 13708
imp 13709 89
imp 13710 13556
imp 13705 13711
spec 13687 12947 13688
spec 13712 249 13713
= 12951 12947
= 13537 1
imp 13716 13556
spec 110 12951 1471
spec 13717 12947 13718
= 1 13691
mulS 238 5
law 13721
refl 12947
law 13723
subst 13720 12947 12951 13722 13724
mp 13715 13719 13725
mp 13700 13714 13726
= 13706 1120
imp 13728 89
all 13729
imp 13730 89
imp 4484 13731
imp 12585 13732
= 1023 1022
imp 13734 89
all 13735
imp 13736 89
* 1022 17
+ 13738 1
= 13739 2115
imp 13740 89
all 13741
imp 13742 89
imp 108 13743
imp 13737 13744
all 13745
= 1624 112
imp 13747 89
all 13748
imp 13749 89
* 1222 17
+ 13751 1
= 13752 148
imp 13753 89
all 13754
imp 13755 89
imp 108 13756
imp 13750 13757
all 13758
all 13759
spec 157 238 1471
spec 13760 238 13761
spec 13746 6 13762
spec 13733 1 13763
mp 12581 13764 12620
mp 186 13765 1471
mp 13696 13727 13766
mp 13663 13690 13767
= 250 250
spec 13657 17 1471
mp 13769 13770 13424
intro 13771
mp 13659 13768 13772
mp 13542 13654 13773
mp 13497 13536 13774
= 250 247
= 13310 1
imp 13777 13511
spec 110 250 1471
spec 13778 247 13779
= 1 13293
refl 247
law 13782
subst 13781 247 240 1471 13783
subst 13777 240 247 13784 1471
mp 13776 13780 13785
mp 13493 13775 13786
mp 13487 13488 13787
intro 13788
mp 186 13789 12011
intro 13790
dne 13791
intro 13792
intro 13793
intro 13794
gen 13795
gen 13796
gen 13797
gen 13798
gen 13799
gen 13800
mp 260 13481 13801
intro 13802
imp 1591 89
spec 209 5 9086
imp 635 627
spec 206 5 1471
spec 13806 1 13807
mp 200 13808 1471
mp 204 13805 13809
spec 11619 1 11620
subst 1591 1 5 1471 1974
mp 104 13811 13812
mp 108 1471 13813
intro 13814
mp 13804 13810 13815
intro 13816
gen 13817
gen 13818
mp 237 13803 13819
intro 13820
imp 117 89
= 221 220
* 112 193
= 220 13824
= 17 112
imp 13825 13826
imp 1311 13827
= 13824 221
= 112 5
imp 13829 13830
imp 6685 13831
all 13832
spec 226 5 1471
spec 13833 17 13834
spec 13828 1 13835
imp 11446 672
spec 206 17 1471
spec 13837 5 13838
mp 13822 13839 1471
mp 683 13836 13840
* 112 6
= 1 13842
refl 220
law 13844
subst 13843 220 221 1471 13845
mp 13823 13841 13846
subst 1477 5 17 13847 1587
mp 37 1471 13848
intro 13849
= 13824 220
imp 13851 2077
imp 132 13852
* 127 193
= 13854 221
= 127 5
imp 13855 13856
imp 5623 13857
all 13858
spec 226 17 1471
spec 13859 5 13860
spec 13853 1 13861
mp 117 13862 1471
mp 222 13863 1471
mp 37 1471 13864
intro 13865
mp 13822 13850 13866
intro 13867
dne 13868
intro 13869
gen 13870
gen 13871
gen 13872
mp 230 13821 13873
intro 13874
= 11039 0
= 127 128
= 1 7403
refl 8229
law 13879
subst 13878 8229 112 8233 13880
subst 13877 0 1 11357 13881
subst 2180 113 17 1471 13882
intro 13883
= 12953 0
= 7892 0
imp 13886 191
spec 218 64 1471
spec 13887 1 13888
+ 2189 5
= 13890 1
= 1 11455
mulS 1 5
law 13893
refl 11039
law 13895
subst 13892 11039 12953 13894 13896
subst 13891 11039 0 1471 13897
mp 13885 13889 13898
mp 191 13884 13899
intro 13900
+ 13842 11039
+ 13842 0
= 13902 13903
+ 1 11455
= 13905 9843
= 11455 0
imp 13906 13907
+ 1 11460
= 13909 13
= 11460 5
imp 13910 13911
all 13912
spec 46 11039 1471
spec 13913 0 13914
spec 13908 13842 13915
* 127 168
+ 13917 11455
= 13918 1
* 113 6
* 5438 168
= 13921 1
* 17 6
* 112 168
= 13924 1
+ 13917 0
= 1 13926
add0 13842
law 13928
refl 13903
law 13930
subst 13927 13903 13842 13929 13931
= 1 13917
refl 13842
law 13934
subst 13933 13842 13923 1471 13935
subst 13925 13842 13903 13932 13936
* 1 168
= 13921 13938
refl 13920
law 13940
subst 13939 113 17 1471 13941
subst 13922 13923 13903 13937 13942
+ 7851 112
+ 64 13944
+ 1 13945
= 1 13921
* 5633 7385
+ 5 127
* 13949 9790
= 13950 1
+ 1 64
+ 13952 13944
+ 10071 1
+ 5 7892
= 13954 13955
spec 22 64 7166
spec 13956 13944 13957
* 1 7385
* 112 7385
+ 13959 13960
* 5 9790
* 127 9790
+ 13962 13963
= 13964 1
+ 13952 13960
+ 10071 13963
= 13967 13954
= 13963 1
+ 112 7851
spec 7622 7851 7623
+ 8063 148
* 127 51
+ 13973 146
= 13974 1
+ 112 148
+ 127 146
= 13977 128
refl 13976
law 13979
subst 13978 148 7851 8606 13980
= 13974 10381
spec 53 112 1471
refl 13972
law 13984
subst 13982 8063 112 13983 13985
subst 13975 13976 13970 13981 13986
* 127 428
+ 13973 1589
= 13988 13989
spec 10149 51 10150
spec 13990 5 13991
subst 13969 13972 13970 13987 13992
subst 13969 13970 13944 13971 13993
refl 13966
law 13995
subst 13968 13960 13944 13994 13996
+ 1 13963
= 13964 13998
= 13962 1
+ 52 64
+ 7217 2189
+ 1 2189
= 14002 14003
refl 14001
law 14005
subst 14004 52 1 7279 14006
spec 7286 5 7287
subst 14000 14001 13952 14007 14008
refl 13961
law 14010
subst 13999 13959 13952 14009 14011
subst 13965 13966 13953 13997 14012
* 13949 1
+ 59 1589
= 14014 14015
spec 79 112 7297
spec 14016 7385 14017
subst 13951 13961 13953 14013 14018
subst 13951 13953 13946 13958 14019
* 5633 6
* 13949 168
= 14022 14014
refl 14021
law 14024
subst 14023 6 7385 9827 14025
spec 7622 1 7623
subst 13939 113 5633 14027 13941
subst 13922 14021 13948 14026 14028
subst 13922 13948 13946 14020 14029
subst 13947 13920 13946 14030 13941
+ 13944 13952
+ 7874 127
+ 14033 10071
= 14034 1
+ 64 112
+ 1 14036
+ 7851 14037
+ 2189 127
+ 5 14039
+ 7874 14040
= 14041 1
+ 7851 14036
+ 1 14043
+ 7874 14039
+ 5 14045
= 14046 8
+ 7874 7892
+ 2189 9241
= 14048 14049
spec 10273 64 10274
spec 14050 112 14051
refl 14044
law 14053
subst 14047 14043 13945 14052 14054
spec 10273 1 10274
spec 9243 14036 14056
subst 14042 14044 13946 14055 14057
+ 112 13952
+ 7851 14059
+ 127 10071
+ 7874 14061
= 14062 9241
= 14061 1
+ 112 64
+ 1 14065
+ 127 2189
+ 5 14067
= 14068 8
spec 7622 64 7623
refl 14066
law 14071
subst 14069 14065 14036 14070 14072
spec 7644 64 7645
subst 14064 14066 14037 14073 14074
refl 14060
law 14076
subst 14063 14059 14037 14075 14077
+ 14033 1
+ 7874 128
= 14079 14080
+ 7989 5
+ 14082 1
= 14083 10269
all 14084
spec 23 7851 1471
spec 14085 112 14086
spec 14081 13952 14087
subst 14035 14060 14038 14078 14088
subst 14035 14038 13946 14058 14089
+ 13944 11039
+ 14033 11455
= 14092 14079
= 11455 1
= 11455 59
subst 14095 6 7385 9827 13896
subst 14094 13959 13952 14009 14096
refl 14091
law 14098
subst 14093 11039 13952 14097 14099
= 13918 13905
= 13917 1
= 13917 1589
subst 14103 6 7385 9827 13935
subst 14102 13960 13944 13994 14104
refl 13902
law 14106
subst 14101 13842 13944 14105 14107
subst 13919 14091 14032 14100 14108
subst 13919 14032 13946 14090 14109
subst 13919 13946 13920 14031 14110
subst 13919 13920 13903 13943 14111
mp 13904 13916 14112
mp 13876 13901 14113
mp 2077 1471 14114
intro 14115
gen 14116
mp 116 1471 14117
intro 14118
dne 14119
intro 14120
intro 14121
gen 14122
gen 14123
gen 14124
mp 227 13875 14125
intro 14126
+ 5 193
= 14128 0
= 193 0
imp 14129 14130
imp 217 14131
all 14132
= 9843 0
= 0 0
imp 14134 14135
ind 217
refl 0
law 14138
intro 14139
mp 14136 14137 14140
= 9 0
nz 8
law 14143
s 18
= 14145 1
+ 17 6
= 1 14147
addS 5 1
law 14149
refl 14128
law 14151
subst 14148 14128 9 14150 14152
subst 14146 14128 0 1471 14153
mp 14142 14144 14154
intro 14155
dne 14156
intro 14157
intro 14158
gen 14159
mp 14133 14141 14160
gen 14161
mp 219 14127 14162
intro 14163
spec 5899 1 5900
spec 8849 5 14165
spec 4725 1 4726
mp 108 14167 1471
mp 187 14168 1471
mp 186 14166 14169
mp 204 14170 1471
mp 5881 5882 14171
intro 14172
dne 14173
intro 14174
intro 14175
gen 14176
gen 14177
mp 215 14164 14178
intro 14179
mp 192 11354 1471
spec 1303 1 1471
+ 238 5
= 14183 1
= 1 133
refl 135
law 14186
subst 14185 135 17 1471 14187
subst 7039 17 135 14188 7046
= 14183 128
+ 51 5633
+ 112 193
+ 127 6
= 1 14193
= 14193 1
+ 112 428
+ 127 7385
= 14197 1
+ 51 113
+ 51 5438
= 14200 428
refl 14199
law 14202
subst 14201 113 5633 14027 14203
+ 127 428
+ 51 128
= 14205 14206
spec 7634 51 7635
spec 14207 1 14208
subst 14198 14199 14191 14204 14209
= 14193 128
refl 14192
law 14212
subst 14211 193 428 9857 14213
subst 14195 14196 14191 14210 14214
subst 14194 14192 14191 14215 14213
+ 8018 1
+ 7366 5
= 14218 1
+ 7366 1
= 14220 14206
spec 9256 112 9257
spec 14221 1 14222
subst 14219 14199 14191 14204 14223
= 14183 13
refl 400
law 14226
subst 14225 261 8018 8243 14227
subst 14184 14217 14191 14224 14228
subst 14184 14191 14192 14216 14229
subst 14190 193 5 10593 14230
subst 14184 135 17 14189 14231
mp 1264 14182 14232
intro 14233
mp 1305 1471 14234
intro 14235
gen 14236
mp 196 14181 14237
intro 14238
dne 14239
mp 1267 1471 14240
intro 14241
= 112 113
= 1 8229
refl 9813
law 14245
subst 14244 9813 17 10219 14246
subst 14243 0 1 11357 14247
subst 13030 25 5 1471 14248
mp 37 1471 14249
intro 14250
dne 14251
mp 1267 1471 14252
intro 14253
mp 192 14242 14254
intro 14255
dne 14256
mp 1267 1471 14257
intro 14258
gen 14259
mp 107 1471 14260
intro 14261
dne 14262
intro 14263
intro 14264
gen 14265
gen 14266
mp 211 14180 14267
intro 14268
= 8 168
imp 14270 89
all 14271
imp 14272 89
imp 569 14273
all 14274
imp 206 14275
all 14276
imp 97 89
imp 14278 11384
all 14279
ind 206
mp 97 1471 8855
intro 14282
dne 14283
intro 14284
gen 14285
mp 14280 14281 14286
= 25 261
imp 14288 89
all 14289
imp 14290 89
spec 175 1 1471
spec 174 17 14292
spec 13837 1 1471
= 239 6
imp 14295 89
all 14296
imp 14297 89
imp 848 14298
spec 175 17 1471
spec 14299 1 14300
mp 121 14301 1471
subst 5896 193 5 10593 14302
mp 1267 1471 14303
intro 14304
mp 635 14294 14305
mp 627 14293 14306
subst 11442 193 5 10593 14307
mp 14291 1471 14308
intro 14309
gen 14310
mp 196 14181 14311
intro 14312
dne 14313
mp 14273 1471 14314
intro 14315
spec 97 6 1471
subst 11368 0 1 11357 14317
mp 14273 1471 14318
intro 14319
mp 192 14316 14320
intro 14321
dne 14322
intro 14323
gen 14324
intro 14325
gen 14326
mp 14277 14287 14327
mp 207 14269 14328
intro 14329
imp 14130 89
= 6 193
imp 14332 89
all 14333
imp 14334 89
imp 14331 14335
imp 198 14336
all 14337
imp 14135 89
= 0 193
imp 14340 89
all 14341
imp 14342 89
imp 14339 14343
ind 198
mp 14135 1471 14139
intro 14346
dne 14347
intro 14348
mp 14344 14345 14349
= 193 193
spec 14333 1 1471
refl 193
law 14353
mp 14351 14352 14354
intro 14355
intro 14356
intro 14357
gen 14358
mp 14338 14350 14359
mp 199 14330 14360
intro 14361
mp 186 14166 1471
spec 110 1 1471
spec 109 5 14364
subst 1477 5 1 1471 1587
mp 1591 14365 14366
mp 204 14363 14367
mp 5881 5882 14368
intro 14369
intro 14370
gen 14371
gen 14372
mp 190 14362 14373
intro 14374
nz 1
law 14376
= 14128 9811
+ 1 6
= 14379 9843
= 6 0
imp 14380 14381
+ 1 168
= 14383 13
= 168 5
imp 14384 14385
all 14386
spec 46 193 1471
spec 14387 0 14388
spec 14382 5 14389
= 14147 1
= 1 9813
refl 9811
law 14393
subst 14392 9811 5 9817 14394
subst 9789 5 9811 14395 1471
+ 17 7385
= 14397 1
+ 17 428
= 14399 9799
spec 7475 51 7476
spec 14400 1 14401
subst 14398 8707 9786 9797 14402
= 14147 25
subst 14404 193 428 9857 14152
subst 14391 8706 9786 14403 14405
subst 14391 9786 7 9832 14406
subst 14391 7 9811 14396 14407
mp 14378 14390 14408
mp 14130 14377 14409
mp 89 1471 14410
intro 14411
gen 14412
mp 179 1471 14413
intro 14414
dne 14415
intro 14416
gen 14417
mp 182 14375 14418
intro 14419
spec 11729 1 1471
+ 261 5
= 14422 193
= 1 135
refl 25
law 14425
subst 14424 25 5 1471 14426
subst 1477 5 25 14427 1587
= 14422 1
+ 51 42
s 25
s 135
= 1 14432
= 14432 1
+ 42 51
+ 5 112
+ 14436 51
= 14437 1
+ 1 9790
spec 8708 17 8710
+ 1 9808
+ 5 8225
= 14442 8
refl 14441
law 14444
subst 14443 9808 9790 10214 14445
+ 14436 1
= 14447 7473
spec 22 17 7166
spec 14448 51 14449
subst 14438 14441 14439 14446 14450
subst 14438 14439 14430 14440 14451
s 42
= 1 14437
+ 42 0
s 14455
+ 14436 0
s 14457
= 14458 193
add0 42
law 14460
refl 14456
law 14462
subst 14459 14455 42 14461 14463
addS 42 0
law 14465
subst 14438 14456 14453 14464 14466
refl 14435
law 14468
subst 14454 14435 14453 14467 14469
= 14432 193
spec 5634 1 5635
refl 14431
law 14473
subst 14471 25 42 14472 14474
subst 14434 14453 14435 14470 14475
subst 14434 14435 14430 14452 14476
subst 14433 14431 14430 14477 14474
+ 8018 5
= 14479 1
+ 51 135
= 14481 428
refl 9799
law 14483
subst 14482 25 42 14472 14484
= 14217 14199
spec 9256 17 9257
spec 14486 1 14487
subst 14480 9799 14430 14485 14488
= 14422 13
refl 169
law 14491
subst 14490 168 9790 10229 14492
subst 14429 9798 14430 14489 14493
subst 14429 14430 14431 14478 14494
subst 14423 25 5 14428 14495
mp 170 14421 14496
intro 14497
mp 11731 1471 14498
intro 14499
gen 14500
mp 107 1471 14501
intro 14502
dne 14503
intro 14504
gen 14505
gen 14506
mp 176 14420 14507
intro 14508
spec 130 1 1471
+ 113 5
= 14511 18
= 7941 113
= 5438 112
imp 14513 14514
= 5307 8
= 5306 5
imp 14516 14517
all 14518
spec 40 113 1471
spec 14519 17 14520
spec 14515 5 14521
+ 5438 17
= 14523 1
+ 1 14436
+ 133 5
= 1 14526
= 14526 1
+ 17 127
+ 14529 5
= 14530 1
+ 5 5633
spec 32 112 7491
+ 17 5438
= 14534 25
refl 7473
law 14536
subst 14535 113 5633 14027 14537
+ 14529 1
+ 17 128
= 14539 14540
spec 7124 112 7125
spec 14541 1 14542
subst 14531 7473 14532 14538 14543
subst 14531 14532 14525 14533 14544
= 14526 13
spec 7622 5 7623
refl 159
law 14548
subst 14546 135 14436 14547 14549
subst 14528 14447 14525 14545 14550
subst 14527 159 14525 14551 14549
+ 5633 5
+ 13949 17
= 14554 1
+ 1 135
+ 5 133
= 14557 8
refl 14556
law 14559
subst 14558 135 14436 14547 14560
+ 13949 1
= 14562 7643
spec 22 112 7166
spec 14563 5 14564
subst 14555 14556 14525 14561 14565
= 14523 42
refl 14511
law 14568
subst 14567 113 5633 14027 14569
subst 14524 14553 14525 14566 14570
subst 14524 14525 159 14552 14571
subst 14524 159 18 1471 14572
mp 14512 14522 14573
mp 114 14510 14574
intro 14575
mp 132 1471 14576
intro 14577
gen 14578
mp 162 1471 14579
intro 14580
dne 14581
intro 14582
gen 14583
gen 14584
gen 14585
mp 167 14509 14586
intro 14587
* 240 112
+ 14589 1
= 14590 146
imp 14591 89
all 14592
imp 14593 89
* 457 127
+ 14595 1
= 14596 14589
imp 14597 89
all 14598
imp 14599 89
+ 7851 1589
+ 14589 14601
= 14602 146
spec 14598 14601 1471
+ 7874 64
+ 14595 14605
= 14606 2223
= 1 7012
refl 764
law 14609
subst 14608 764 127 1471 14610
subst 3645 127 764 14611 3808
* 7012 5
+ 7874 14613
+ 14595 14614
* 7012 1
= 14615 14616
= 1 5438
refl 113
law 14619
subst 14618 113 17 1471 14620
subst 7039 17 113 14621 7046
= 14615 1
+ 7851 7989
+ 3577 14624
+ 64 14625
* 764 113
* 7012 5438
= 1 14628
= 14628 1
+ 5 240
* 14631 5633
+ 17 457
* 14633 13949
= 14634 1
+ 64 7851
+ 3577 7989
+ 14636 14637
+ 2189 7874
* 127 457
+ 3215 14640
+ 14639 14641
= 14642 1
+ 7851 14637
+ 64 14644
+ 7874 14641
+ 2189 14646
= 14647 7892
+ 7874 7094
+ 3215 9241
= 14649 14650
spec 10273 3577 10274
spec 14651 7989 14652
refl 14645
law 14654
subst 14648 14644 14625 14653 14655
+ 14639 1
= 14657 14049
spec 8009 7851 8010
spec 14658 14637 14659
subst 14643 14645 14626 14656 14660
* 5 5633
* 240 5633
+ 14662 14663
* 17 13949
* 457 13949
+ 14665 14666
= 14667 1
+ 14636 14663
+ 14639 14666
= 14670 14657
= 14666 1
+ 7382 14589
+ 3223 14595
= 14674 1
+ 3577 14589
+ 3215 14595
= 14677 7094
spec 2200 112 2201
refl 14676
law 14680
subst 14678 14589 7989 14679 14681
+ 1 14595
= 14674 14683
refl 14673
law 14685
subst 14684 7382 3577 7707 14686
subst 14675 14676 14637 14682 14687
* 457 8
+ 3223 2172
= 14689 14690
* 494 8
+ 2233 2171
= 14692 14693
all 14694
spec 74 240 1471
spec 14695 1 14696
spec 14691 112 14697
subst 14672 14673 14637 14688 14698
refl 14669
law 14700
subst 14671 14663 14637 14699 14701
+ 1 14666
= 14667 14703
= 14665 1
+ 59 7851
+ 69 7874
= 14707 10093
refl 14706
law 14709
subst 14708 59 64 9301 14710
spec 7234 1 7235
spec 72 112 14712
subst 14705 14706 14636 14711 14713
refl 14664
law 14715
subst 14704 14662 14636 14714 14716
subst 14668 14669 14638 14702 14717
* 14633 1
+ 70 2172
= 14719 14720
* 135 1
+ 601 59
= 14722 14723
all 14724
spec 80 5 1471
spec 14725 240 14726
spec 14721 5633 14727
subst 14635 14664 14638 14718 14728
subst 14635 14638 14626 14661 14729
* 14631 113
* 14633 5438
= 14732 14719
refl 14731
law 14734
subst 14733 113 5633 14027 14735
* 1 5438
= 14628 14737
spec 7328 5 7329
refl 14627
law 14740
subst 14738 764 14631 14739 14741
subst 14630 14731 14632 14736 14742
subst 14630 14632 14626 14730 14743
subst 14629 14627 14626 14744 14741
+ 3577 7851
+ 64 14746
+ 7989 14747
+ 3215 7874
+ 2189 14749
+ 14640 14750
= 14751 1
+ 7989 14746
+ 64 14753
+ 14640 14749
+ 2189 14755
= 14756 7892
= 14755 1
+ 7989 7851
+ 3577 14759
+ 14640 7874
+ 3215 14761
= 14762 7094
+ 14640 1
+ 1 14640
= 14764 14765
spec 15 7989 1471
spec 14766 7851 14767
refl 14760
law 14769
subst 14763 14759 14624 14768 14770
+ 14640 7094
+ 3215 14764
= 14772 14773
* 240 494
+ 14775 8
+ 14775 1
+ 5 14777
= 14776 14778
all 14779
spec 34 7989 1471
spec 14780 3577 14781
spec 14774 7851 14782
subst 14758 14760 14625 14771 14783
refl 14754
law 14785
subst 14757 14753 14625 14784 14786
+ 14640 7892
+ 2189 14764
= 14788 14789
spec 14780 64 14781
spec 14790 14746 14791
subst 14752 14754 14626 14787 14792
* 764 1
+ 7851 14794
+ 7989 14795
+ 14640 14614
= 14797 14764
= 14614 1
+ 64 3577
+ 7851 14800
+ 2189 3215
+ 7874 14802
= 14803 1
+ 7851 3577
+ 64 14805
+ 7874 3215
+ 2189 14807
= 14808 7892
spec 10094 3577 10095
refl 14806
law 14811
subst 14809 14805 14746 14810 14812
spec 14050 3577 14051
subst 14804 14806 14747 14813 14814
= 14614 9241
= 14613 1
* 14631 1
* 14633 5
= 14819 1
+ 59 7382
+ 69 3223
= 14822 1
+ 64 7382
+ 2189 3223
= 14825 7892
refl 14824
law 14827
subst 14826 7382 3577 7707 14828
= 14822 7711
refl 14821
law 14831
subst 14830 59 64 9301 14832
subst 14823 14824 14800 14829 14833
spec 14721 1 14727
subst 14820 14821 14800 14834 14835
= 14613 64
refl 14794
law 14838
subst 14837 764 14631 14739 14839
subst 14817 14818 14800 14836 14840
refl 14795
law 14842
subst 14816 14794 14800 14841 14843
subst 14799 14801 14747 14815 14844
refl 14796
law 14846
subst 14798 14795 14747 14845 14847
+ 1 14614
= 14615 14849
+ 14589 14795
refl 14851
law 14852
subst 14850 14589 7989 14679 14853
subst 14623 14796 14748 14848 14854
subst 14623 14748 14626 14793 14855
subst 14623 14626 14627 14745 14856
subst 14617 113 17 14622 14857
subst 14607 764 127 14612 14858
mp 14603 14604 14859
intro 14860
mp 14600 1471 14861
intro 14862
gen 14863
mp 116 1471 14864
intro 14865
dne 14866
mp 14594 1471 14867
intro 14868
gen 14869
mp 131 1471 14870
intro 14871
dne 14872
intro 14873
intro 14874
gen 14875
gen 14876
gen 14877
gen 14878
mp 158 14588 14879
intro 14880
+ 1177 1
= 14882 133
imp 14883 89
all 14884
imp 14885 89
+ 457 127
+ 14887 1
= 14888 1177
imp 14889 89
all 14890
imp 14891 89
+ 1177 8
= 14893 133
spec 14890 8 1471
+ 14887 18
= 14896 5633
+ 7012 1
= 14896 14898
= 14896 1
+ 112 240
+ 5 14901
+ 1 14902
+ 764 113
+ 7012 5438
= 1 14905
= 14905 1
+ 14631 5633
+ 14633 13949
= 14909 1
+ 1 14901
+ 5 14911
spec 32 14901 7491
+ 240 5633
+ 5 14914
+ 457 13949
+ 17 14916
= 14917 25
= 14916 1
+ 1 1177
+ 5 14887
= 14921 8
spec 7328 112 7329
refl 14920
law 14924
subst 14922 1177 14901 14923 14925
+ 457 8
+ 5 1030
= 14927 14928
+ 494 8
+ 5 1630
= 14930 14931
all 14932
spec 34 240 1471
spec 14933 1 14934
spec 14929 112 14935
subst 14919 14920 14911 14926 14936
refl 14915
law 14938
subst 14918 14914 14911 14937 14939
+ 14633 1
+ 17 1030
= 14941 14942
spec 7124 240 7125
spec 14943 5633 14944
subst 14910 14915 14912 14940 14945
subst 14910 14912 14903 14913 14946
+ 14631 113
+ 14633 5438
= 14949 14941
refl 14948
law 14951
subst 14950 113 5633 14027 14952
+ 1 5438
= 14905 14954
refl 14904
law 14956
subst 14955 764 14631 14739 14957
subst 14907 14948 14908 14953 14958
subst 14907 14908 14903 14947 14959
subst 14906 14904 14903 14960 14957
+ 14901 13
+ 127 457
+ 14963 7175
= 14964 1
+ 1 14631
+ 112 14966
+ 5 14633
+ 127 14968
= 14969 1
+ 112 14631
+ 1 14971
+ 127 14633
+ 5 14973
= 14974 8
+ 127 25
= 14976 14540
spec 7634 5 7635
spec 14977 240 14978
refl 14972
law 14980
subst 14975 14971 14902 14979 14981
spec 7644 14631 7645
subst 14970 14972 14903 14982 14983
+ 240 13
+ 112 14985
+ 457 7175
+ 127 14987
= 14988 128
= 14987 1
+ 1 764
+ 5 7012
= 14992 8
refl 14991
law 14994
subst 14993 764 14631 14739 14995
spec 14929 5 14935
subst 14990 14991 14966 14996 14997
refl 14986
law 14999
subst 14989 14985 14966 14998 15000
+ 14963 1
+ 127 1030
= 15002 15003
+ 764 1
= 15005 7631
all 15006
spec 23 112 1471
spec 15007 240 15008
spec 15004 13 15009
subst 14965 14986 14967 15001 15010
subst 14965 14967 14903 14984 15011
+ 14901 8
+ 14963 18
= 15014 15002
refl 15013
law 15016
subst 15015 8 13 7433 15017
+ 1 18
= 14896 15019
refl 14893
law 15021
subst 15020 1177 14901 14923 15022
subst 14900 15013 14962 15018 15023
subst 14900 14962 14903 15012 15024
subst 14900 14903 14904 14961 15025
subst 14899 113 17 14622 15026
subst 14897 764 127 14612 15027
mp 14894 14895 15028
intro 15029
mp 14892 1471 15030
intro 15031
gen 15032
mp 116 1471 15033
intro 15034
dne 15035
mp 14886 1471 15036
intro 15037
gen 15038
mp 131 1471 15039
intro 15040
dne 15041
intro 15042
intro 15043
gen 15044
gen 15045
gen 15046
gen 15047
mp 145 14881 15048
intro 15049
= 7642 17
spec 11642 8 1471
+ 240 18
= 15053 1
= 15053 13
= 1 5306
subst 15056 5438 112 1471 5445
refl 112
law 15058
subst 9042 112 5438 15057 15059
+ 1 13949
+ 5306 5
= 1 15062
= 15062 1
+ 5630 5
= 15065 1
+ 5 3783
spec 32 127 7491
+ 17 764
= 15069 25
spec 7398 1 7399
refl 7643
law 15072
subst 15070 128 3783 15071 15073
+ 5630 1
+ 17 5355
= 15075 15076
spec 7124 127 7125
spec 15077 1 15078
subst 15066 7643 15067 15074 15079
subst 15066 15067 15061 15068 15080
= 15062 13
spec 7398 5 7399
refl 7941
law 15084
subst 15082 5438 13949 15083 15085
subst 15064 14562 15061 15081 15086
subst 15063 7941 15061 15087 15085
+ 127 13
+ 240 7175
= 15090 1
+ 5 5306
= 15092 8
refl 14954
law 15094
subst 15093 5438 13949 15083 15095
all 14929
spec 34 127 1471
spec 15097 1 15098
spec 7633 5 15099
subst 15091 14954 15061 15096 15100
= 15053 5355
refl 7642
law 15103
subst 15102 8 13 7433 15104
subst 15054 15089 15061 15101 15105
subst 15054 15061 7941 15088 15106
subst 15055 5438 112 15060 15107
subst 15054 113 17 14622 15108
mp 15051 15052 15109
intro 15110
mp 11644 1471 15111
intro 15112
gen 15113
mp 116 1471 15114
intro 15115
dne 15116
mp 6685 1471 15117
intro 15118
gen 15119
mp 116 1471 15120
intro 15121
dne 15122
intro 15123
intro 15124
gen 15125
gen 15126
gen 15127
mp 126 15050 15128
intro 15129
= 9811 1
spec 106 0 1471
= 9813 1
subst 15133 5 1 1471 9817
mp 15131 15132 15134
intro 15135
intro 15136
gen 15137
gen 15138
mp 111 15130 15139
intro 15140
= 9838 193
spec 100 51 1471
= 1 6
subst 15144 193 428 9857 14354
subst 9842 428 193 15145 9840
mp 15142 15143 15146
intro 15147
gen 15148
mp 103 15141 15149
intro 15150
spec 95 1 1471
spec 3 1 1471
mp 3 15152 15153
intro 15154
gen 15155
mp 98 15151 15156
intro 15157
= 9843 1
spec 90 0 1471
mp 15159 15160 9847
intro 15161
gen 15162
mp 93 15158 15163
intro 15164
* 69 193
* 17 221
= 15166 15167
imp 84 15168
all 15169
* 59 0
* 1 0
* 5 15172
= 15171 15173
ind 84
* 69 0
= 15176 1
* 5 0
* 17 0
= 15179 70
= 1 15178
mul0 1
law 15182
refl 15172
law 15184
subst 15181 15172 0 15183 15185
refl 15178
law 15187
subst 15180 0 15172 15186 15188
= 1 15179
mul0 5
law 15191
subst 15190 15178 0 15192 15188
subst 2090 15178 15173 15189 15193
mul0 59
law 15195
subst 15177 0 15173 15194 15196
mp 15174 15175 15197
* 657 6
= 15199 1
+ 82 69
* 657 5
+ 15202 657
= 15203 1
+ 83 69
+ 10516 657
= 15206 1
+ 59 5
* 17 15208
+ 69 17
* 112 15210
= 15211 601
= 1 13923
mulS 5 1
law 15214
refl 221
law 15216
subst 15213 221 15208 15215 15217
refl 15209
law 15219
subst 15212 15208 221 15218 15220
= 1 15211
+ 69 1
* 112 15223
+ 10516 601
= 15224 15225
spec 8077 59 8078
spec 15226 5 15227
subst 15222 15209 15205 15228 15220
subst 15207 15209 15167 15221 15229
= 15203 9595
refl 15201
law 15232
subst 15231 82 83 1471 15233
subst 15204 15205 15167 15230 15234
mulS 69 1
law 15236
subst 15200 15201 15167 15235 15237
intro 15238
gen 15239
mp 15170 15198 15240
gen 15241
gen 15242
mp 87 15165 15243
intro 15244
+ 112 17
* 15246 5
= 15247 1
* 1 18
* 5 15246
= 15250 1
+ 9209 64
+ 7851 2189
= 15253 1
+ 70 64
+ 148 2189
+ 148 1
= 15256 15257
spec 66 1 1471
spec 65 5 15259
refl 15255
law 15261
subst 15258 64 59 15260 15262
= 15253 14003
spec 65 17 15259
refl 15252
law 15266
subst 15264 9209 70 15265 15267
subst 15254 15255 77 15263 15268
* 5 113
+ 7851 59
= 15270 15271
spec 73 17 7271
spec 15272 5 15273
subst 15251 15252 77 15269 15274
* 15246 1
* 1 15246
= 15276 15277
spec 66 18 1471
spec 15278 1 15279
subst 15248 15249 77 15275 15280
gen 15281
gen 15282
gen 15283
mp 81 15245 15284
intro 15285
* 17 14128
+ 69 220
= 15287 15288
imp 72 15289
all 15290
* 5 9843
+ 59 15178
= 15292 15293
ind 72
* 17 9811
= 15296 1
= 69 1
+ 59 0
+ 69 0
= 15300 15223
refl 15299
law 15302
subst 15301 0 15178 15193 15303
= 1 15300
add0 59
law 15306
subst 15305 15299 59 15307 15303
subst 15298 15299 15293 15304 15308
= 15296 70
refl 15292
law 15311
subst 15310 9843 1 9847 15312
subst 15297 59 15293 15309 15313
mp 15294 15295 15314
* 112 14147
= 15316 1
* 17 9
* 112 14145
= 15319 1
+ 68 17
* 112 18
+ 15322 112
= 15323 1
+ 71 17
+ 657 148
+ 15326 112
= 15327 1
+ 70 17
+ 69 15329
+ 148 112
+ 657 15331
+ 657 1
= 15332 15333
mulS 17 1
law 15335
subst 13843 220 15329 15336 13845
refl 15330
law 15338
subst 15334 15329 220 15337 15339
+ 15326 1
+ 657 15257
= 15341 15342
+ 1475 5
+ 15344 1
+ 1475 8
= 15345 15346
all 15347
spec 23 69 1471
spec 15348 70 15349
spec 15343 17 15350
subst 15328 15330 15288 15340 15351
= 15323 5633
refl 15321
law 15354
subst 15353 68 71 1471 15355
subst 15324 15325 15288 15352 15356
mulS 17 8
law 15358
subst 15320 15321 15288 15357 15359
= 15316 601
refl 15287
law 15362
subst 15361 14128 9 14150 15363
subst 15317 15318 15288 15360 15364
intro 15365
gen 15366
mp 15291 15315 15367
gen 15368
gen 15369
mp 75 15286 15370
intro 15371
= 221 12695
imp 65 15373
all 15374
= 15172 48
ind 65
= 15178 1
* 0 5
= 1 15379
spec 49 1 1471
refl 48
law 15382
subst 15380 48 0 15381 15383
subst 15378 0 48 15384 15183
mp 15376 15377 15385
= 13923 1
= 15210 1
+ 64 5
= 1 4741
spec 62 1 1471
spec 61 5 15391
refl 12695
law 15393
subst 15390 12695 15389 15392 15394
= 15210 42
refl 15208
law 15397
subst 15396 59 64 1471 15398
subst 15388 15389 12695 15395 15399
subst 15387 15208 12695 15400 15215
intro 15401
gen 15402
mp 15375 15386 15403
gen 15404
mp 67 15372 15405
intro 15406
* 6 193
+ 221 193
= 15408 15409
imp 61 15410
all 15411
+ 15172 0
= 12835 15413
ind 61
= 12839 1
+ 15178 0
= 1 15417
add0 15172
law 15419
refl 15413
law 15421
subst 15418 15413 15172 15420 15422
subst 2090 15172 15413 15423 15186
subst 15416 0 15413 15424 12843
mp 15414 15415 15425
* 168 6
= 15427 1
+ 377 168
= 15429 1
+ 60 6
+ 69 5
+ 15432 168
= 15433 1
+ 60 5
s 15435
+ 15432 17
s 15437
= 15438 1
+ 15208 1
s 15440
+ 15210 5
s 15442
= 15443 1
+ 15208 193
+ 15210 6
= 15446 14379
refl 15445
law 15448
subst 15447 15208 221 15218 15449
= 1 15446
addS 15208 1
law 15452
subst 15451 15445 15441 15453 15449
subst 15444 15445 15409 15450 15454
= 15438 193
+ 15432 1
+ 15223 5
= 15457 15458
+ 747 1
+ 15333 5
= 15460 15461
all 15462
spec 29 59 1471
spec 15463 1 15464
spec 15459 5 15465
refl 15436
law 15467
subst 15456 15435 15440 15466 15468
subst 15439 15441 15409 15455 15469
addS 60 5
law 15471
subst 15434 15436 15409 15470 15472
= 15429 14383
subst 15474 58 60 1471 12963
subst 15430 15431 15409 15473 15475
mulS 6 1
law 15477
subst 15428 12961 15409 15476 15478
intro 15479
gen 15480
mp 15412 15426 15481
gen 15482
mp 63 15407 15483
intro 15484
* 51 193
= 15486 193
imp 56 15487
all 15488
* 51 0
= 15490 0
ind 56
mul0 51
law 15493
mp 15491 15492 15494
* 51 6
= 15496 1
+ 55 51
+ 358 51
= 15499 1
+ 55 0
s 15501
+ 358 0
s 15503
= 15504 1
s 55
= 359 193
refl 15506
law 15508
subst 15507 55 1 1471 15509
= 15504 193
add0 55
law 15512
refl 15502
law 15514
subst 15511 15501 55 15513 15515
subst 15505 15506 193 15510 15516
addS 55 0
law 15518
subst 15500 15502 193 15517 15519
mulS 51 1
law 15521
subst 15497 15498 193 15520 15522
intro 15523
gen 15524
mp 15489 15495 15525
mp 57 15485 15526
intro 15527
= 7217 1
+ 15172 1
+ 15178 5
= 15531 1
= 15531 13
refl 15530
law 15534
subst 15533 15172 0 15183 15535
subst 15532 2 1 15153 15536
mulS 1 0
law 15538
subst 15529 15530 1 15537 15539
gen 15540
mp 54 15528 15541
intro 15542
* 0 193
= 15544 0
imp 49 15545
all 15546
* 0 0
= 15548 0
ind 49
mul0 0
law 15551
mp 15549 15550 15552
* 0 6
= 15554 1
+ 48 0
+ 15379 0
= 15557 1
add0 48
law 15559
subst 15558 48 0 1471 15560
mulS 0 1
law 15562
subst 15555 15556 0 15561 15563
intro 15564
gen 15565
mp 15547 15553 15566
mp 50 15543 15567
intro 15568
= 113 25
imp 15570 2077
= 128 8
imp 15572 13856
all 15573
spec 40 17 1471
spec 15574 5 15575
spec 15571 1 15576
= 135 1
= 14436 1
spec 14 5 9839
subst 15579 13 8 15580 1471
subst 15578 42 8 15581 14472
mp 36 15577 15582
intro 15583
gen 15584
gen 15585
gen 15586
mp 47 15569 15587
intro 15588
+ 17 193
= 15590 14128
imp 15591 37
imp 38 15592
all 15593
= 9811 9843
imp 15595 104
ind 38
subst 15133 9843 1 9847 1471
subst 1527 9811 1 15598 14395
intro 15599
mp 15596 15597 15600
= 14431 9
inj 25 8
law 15603
+ 112 6
= 15605 1
subst 15606 14128 9 14150 1471
= 1 15605
addS 17 1
law 15609
refl 15590
law 15611
subst 15608 15590 14431 15610 15612
subst 14434 15590 9 15607 15613
mp 15602 15604 15614
mp 36 1471 15615
intro 15616
intro 15617
gen 15618
mp 15594 15601 15619
gen 15620
gen 15621
mp 41 15589 15622
intro 15623
+ 112 18
= 15625 1
+ 15246 5
= 15627 1
+ 7175 1
+ 17 112
+ 15630 1
= 15631 7919
spec 7124 17 7125
spec 15632 1 15633
= 15627 13
spec 5634 5 5635
refl 19
law 15637
subst 15635 18 7175 15636 15638
subst 15628 15629 31 15634 15639
= 1 15627
+ 15246 1
= 15642 7918
spec 7943 5 7944
spec 15643 1 15644
subst 15641 19 20 15645 15638
subst 15626 19 31 15640 15646
gen 15647
gen 15648
gen 15649
mp 35 15624 15650
intro 15651
+ 17 13
+ 135 17
= 1 15654
spec 7943 1 7944
spec 7123 5 15656
refl 26
law 15658
subst 15655 26 15653 15657 15659
= 15625 113
refl 20
law 15662
subst 15661 8 13 7433 15663
subst 15626 15653 26 15660 15664
subst 15628 20 26 15665 15645
gen 15666
gen 15667
gen 15668
mp 30 15652 15669
intro 15670
+ 18 193
+ 17 14128
= 15672 15673
imp 21 15674
all 15675
+ 8 0
+ 5 9843
= 15677 15678
ind 21
+ 18 0
= 15681 1
= 18 25
= 1 9811
refl 9843
law 15685
subst 15684 9843 1 9847 15686
refl 8
law 15688
subst 15683 1 9843 15687 15689
add0 8
law 15691
subst 15682 8 15678 15690 15692
mp 15679 15680 15693
+ 15246 6
= 15695 1
s 19
s 15627
= 15698 1
s 20
s 15625
= 15701 1
+ 17 9
+ 112 14145
= 15704 113
refl 15703
law 15706
subst 15705 9 14128 14153 15707
= 1 15704
addS 17 8
law 15710
subst 15709 15703 15700 15711 15707
subst 15702 15703 15673 15708 15712
= 15698 193
refl 15697
law 15715
subst 15714 19 20 1471 15716
subst 15699 15700 15673 15713 15717
addS 18 1
law 15719
subst 15696 15697 15673 15718 15720
intro 15721
gen 15722
mp 15676 15694 15723
gen 15724
gen 15725
mp 24 15671 15726
intro 15727
= 14128 9781
imp 14 15729
all 15730
= 9843 2
ind 14
+ 0 5
= 1 15734
refl 2
law 15736
subst 15735 2 1 15153 15737
subst 15131 1 2 15738 9847
mp 15732 15733 15739
s 13
= 1 9784
spec 11 1 1471
spec 10 5 15743
subst 15742 9781 15741 15744 9859
= 14145 193
refl 9
law 15747
subst 15746 8 13 1471 15748
subst 14146 15741 9781 15745 15749
subst 14391 9 9781 15750 14150
intro 15751
gen 15752
mp 15731 15740 15753
gen 15754
mp 16 15728 15755
intro 15756
+ 6 193
s 14128
= 15758 15759
imp 10 15760
all 15761
+ 193 0
= 15763 9844
ind 10
+ 6 0
= 15766 1
subst 14332 1 9843 15687 14354
add0 193
law 15769
subst 15767 193 9844 15768 15770
mp 15764 15765 15771
+ 168 6
= 15773 1
s 7
s 9787
= 15776 1
s 9
s 14145
= 15779 193
refl 15778
law 15781
subst 15780 9 14128 14153 15782
= 15776 193
refl 15775
law 15785
subst 15784 7 9 1471 15786
subst 15777 15778 15759 15783 15787
addS 6 1
law 15789
subst 15774 15775 15759 15788 15790
intro 15791
gen 15792
mp 15762 15772 15793
gen 15794
mp 12 15757 15795
intro 15796
+ 0 193
= 15798 193
imp 3 15799
all 15800
+ 0 0
= 15802 0
ind 3
add0 0
law 15805
mp 15803 15804 15806
+ 0 6
= 15808 1
s 2
s 15734
= 15811 193
refl 15810
law 15813
subst 15812 2 1 1471 15814
addS 0 1
law 15816
subst 15809 15810 193 15815 15817
intro 15818
gen 15819
mp 15801 15807 15820
mp 4 15797 15821"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n2 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n2 = (n3 * n4)))))))))) :=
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
