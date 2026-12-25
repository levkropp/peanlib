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
v n8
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
v n6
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
v n5
s 103
+ 104 3
= 105 39
imp 106 9
all 107
imp 108 9
= 3 0
imp 109 110
+ 39 3
= 112 103
imp 113 9
all 114
imp 115 9
v n7
+ 117 32
= 118 25
v n13
= 24 120
imp 121 9
all 122
imp 123 9
imp 124 68
all 125
all 126
v n11
s 128
* 129 5
s 130
= 105 131
imp 132 9
all 133
imp 134 9
* 3 131
+ 136 103
= 13 137
imp 138 9
all 139
imp 140 9
imp 141 9
imp 135 142
imp 143 9
imp 144 9
imp 127 145
imp 146 9
imp 147 9
imp 22 148
imp 149 9
imp 150 9
all 151
imp 152 9
imp 153 9
all 154
imp 155 9
v n12
= 24 157
imp 158 9
all 159
imp 160 9
imp 161 68
all 162
all 163
v n10
s 165
* 166 5
s 167
= 73 168
imp 169 9
all 170
imp 171 9
* 3 168
+ 173 39
= 13 174
imp 175 9
all 176
imp 177 9
imp 178 9
imp 172 179
imp 180 9
imp 181 9
imp 164 182
imp 183 9
imp 184 9
imp 22 185
imp 186 9
imp 187 9
all 188
imp 189 9
imp 190 9
all 191
imp 192 9
s 32
+ 194 3
= 195 77
imp 196 9
all 197
imp 198 9
+ 82 32
= 13 200
imp 201 9
all 202
imp 203 9
imp 204 9
imp 199 205
imp 206 9
imp 207 9
imp 71 208
imp 209 9
imp 210 9
imp 22 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
* 5 3
* 220 39
= 221 13
imp 222 9
imp 219 223
imp 224 9
imp 225 9
imp 193 226
imp 227 9
imp 228 9
imp 156 229
imp 230 9
imp 231 9
imp 119 232
imp 233 9
imp 234 9
all 235
imp 236 9
imp 237 9
all 238
imp 239 9
imp 240 9
all 241
imp 242 9
imp 243 9
all 244
imp 245 9
imp 116 246
imp 247 9
imp 111 248
imp 249 9
= 13 220
imp 251 9
imp 250 252
imp 253 9
imp 254 9
imp 102 255
imp 256 9
imp 257 9
all 258
imp 259 9
imp 260 9
all 261
imp 262 9
imp 263 110
all 264
= 24 5
imp 266 9
all 267
imp 268 9
imp 265 269
imp 269 265
imp 271 9
imp 270 272
imp 273 9
all 274
all 275"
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
s 51
+ 238 1
* 51 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
= 169 0
imp 255 89
all 256
imp 257 89
* 168 112
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 127 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
* 168 5
s 274
+ 275 1
s 168
* 277 112
s 278
= 276 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 274
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
imp 273 292
imp 258 293
all 294
all 295
imp 254 89
imp 296 297
imp 298 89
imp 299 89
imp 254 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 305 89
all 306
imp 307 89
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 112 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 173 108
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 112
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 121 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 112
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 260 1
+ 395 5
= 396 127
imp 397 89
all 398
imp 399 89
imp 400 89
imp 264 401
imp 402 89
imp 403 273
all 404
all 405
all 406
all 407
imp 273 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 197
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 112 17
* 426 59
* 148 70
= 427 428
all 429
all 430
all 431
all 432
= 309 127
imp 434 89
all 435
imp 436 89
= 8 127
imp 438 89
all 439
imp 440 89
v n5
= 59 442
imp 443 89
all 444
imp 445 89
imp 441 446
imp 322 447
all 448
= 25 112
imp 450 89
all 451
imp 452 89
* 168 442
s 454
* 455 5
* 376 442
s 457
* 458 1
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 234 467
imp 453 468
imp 449 469
imp 437 470
all 471
all 472
all 473
all 474
s 70
* 5 476
+ 477 1
* 17 478
s 479
s 69
* 481 476
= 480 482
all 483
all 484
all 485
= 59 112
imp 487 89
all 488
imp 489 89
imp 204 490
imp 322 491
all 492
= 7 112
imp 494 89
all 495
imp 496 89
* 6 127
s 498
* 499 1
* 376 127
s 501
* 502 17
s 503
= 500 504
imp 505 89
all 506
imp 507 89
imp 497 508
all 509
imp 510 89
all 511
imp 512 89
imp 493 513
imp 318 514
all 515
all 516
s 381
+ 426 5
* 518 519
+ 17 520
* 1 519
+ 522 17
* 523 376
+ 524 5
= 521 525
all 526
all 527
all 528
all 529
= 169 502
imp 531 89
all 532
imp 533 89
* 1 502
+ 535 17
= 442 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 534 541
imp 542 89
* 502 1
= 544 5
imp 545 89
all 546
imp 547 89
+ 442 5
= 549 536
imp 550 89
all 551
imp 552 89
imp 553 89
imp 534 554
imp 555 89
imp 548 556
imp 543 557
all 558
all 559
all 560
all 561
all 562
= 309 112
imp 564 89
all 565
imp 566 89
= 59 127
imp 568 89
all 569
imp 570 89
imp 357 571
imp 322 572
all 573
= 5 536
imp 575 89
all 576
imp 577 89
imp 578 89
imp 534 579
imp 580 89
= 169 442
imp 582 89
all 583
imp 584 89
v n6
* 168 586
s 587
= 7 588
imp 589 89
all 590
imp 591 89
v n7
* 1 588
+ 594 5
= 593 595
imp 596 89
all 597
imp 598 89
imp 599 89
imp 592 600
imp 601 89
= 112 595
imp 603 89
all 604
imp 605 89
imp 606 89
imp 592 607
imp 608 89
imp 602 609
imp 585 610
all 611
all 612
imp 613 89
imp 581 614
imp 615 89
imp 616 89
all 617
imp 618 89
imp 357 619
imp 574 620
imp 567 621
all 622
all 623
all 624
all 625
imp 273 441
all 627
all 628
all 629
all 630
s 127
+ 632 1
s 442
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 442
* 632 1
+ 642 17
= 643 442
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 376
imp 654 89
all 655
imp 656 89
+ 381 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 382 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 380 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 273 403
all 679
all 680
all 681
all 682
= 7 502
imp 684 89
all 685
imp 686 89
+ 535 5
= 442 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 543 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 602 721
imp 585 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 364 729
imp 322 730
all 731
all 732
all 733
all 734
+ 376 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 586
imp 751 89
all 752
imp 753 89
* 168 593
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 273
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 602
imp 585 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 442 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 602
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 293
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 254 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 586
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 293
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 254 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 0 0
imp 186 890
+ 127 112
= 892 442
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 293
all 899
all 900
+ 634 1
s 761
* 903 5
s 904
= 902 905
imp 906 89
all 907
imp 908 89
* 1 905
+ 910 442
= 17 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 909 916
imp 917 89
imp 918 89
imp 901 919
imp 920 89
imp 921 89
imp 254 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
= 169 794
imp 931 89
all 932
imp 933 89
imp 934 293
all 935
all 936
s 593
* 938 5
s 939
= 633 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 127
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 937 954
imp 955 89
imp 956 89
imp 254 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
= 169 761
imp 966 89
all 967
imp 968 89
imp 969 293
all 970
all 971
* 844 5
s 973
= 736 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 112
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
imp 987 89
imp 972 988
imp 989 89
imp 990 89
imp 254 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 59 0
= 1000 17
imp 1001 89
imp 999 1002
imp 1003 89
imp 1004 89
imp 965 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 893 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 204 1025
imp 1026 89
imp 891 1027
imp 1028 89
imp 186 1029
all 1030
all 1031
+ 442 112
= 1033 586
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 293
all 1040
all 1041
s 794
* 1043 5
s 1044
= 902 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 442
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 254 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
= 633 905
imp 1071 89
all 1072
imp 1073 89
+ 910 127
= 17 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1074 1080
imp 1081 89
imp 1082 89
imp 901 1083
imp 1084 89
imp 1085 89
imp 254 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
* 59 127
= 1095 17
+ 938 1
= 1097 586
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 586 1
= 1104 593
imp 1105 89
all 1106
imp 1107 89
+ 794 112
= 1109 894
v n15
= 169 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 293
all 1116
all 1117
v n13
s 1119
* 1120 5
s 1121
= 902 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 442
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1118 1136
imp 1137 89
imp 1138 89
imp 254 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
v n14
= 169 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 293
all 1153
all 1154
v n12
s 1156
* 1157 5
s 1158
= 633 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 127
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1155 1173
imp 1174 89
imp 1175 89
imp 254 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
* 59 761
= 1185 17
imp 1186 89
imp 999 1187
imp 1188 89
imp 1189 89
imp 1184 1190
imp 1191 89
imp 1192 89
imp 1147 1193
imp 1194 89
imp 1195 89
imp 1110 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1108 1210
imp 1211 89
imp 1103 1212
imp 1213 89
imp 1096 1214
imp 999 1215
imp 1094 1216
imp 1070 1217
imp 1034 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
= 7 0
imp 1227 89
all 1228
imp 1229 89
= 51 0
imp 1230 1231
+ 0 112
= 1233 127
= 902 940
imp 1235 89
all 1236
imp 1237 89
+ 945 442
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 937 1247
imp 1248 89
imp 1249 89
imp 254 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 241
imp 1259 89
all 1260
imp 1261 89
+ 246 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 296 1271
imp 1272 89
imp 1273 89
imp 254 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
* 59 51
= 1283 17
imp 1284 89
imp 999 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1258 1291
imp 1292 89
imp 1293 89
imp 1234 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 97 1308
imp 1309 89
imp 1232 1310
imp 1311 89
all 1312
imp 186 89
imp 1314 204
all 1315
all 1316
= 736 241
imp 1318 89
all 1319
imp 1320 89
+ 246 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 296 1330
imp 1331 89
imp 1332 89
imp 254 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 1 51
imp 1341 1342
all 1343
= 736 857
imp 1345 89
all 1346
imp 1347 89
+ 862 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 851 1357
imp 1358 89
imp 1359 89
imp 254 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 593
imp 1369 89
all 1370
imp 1371 89
imp 1372 293
all 1373
all 1374
* 634 5
s 1376
= 736 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 112
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1375 1391
imp 1392 89
imp 1393 89
imp 254 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
* 168 1
= 5 1403
imp 1404 89
imp 1402 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1368 1410
all 1411
all 1412
= 633 1377
imp 1414 89
all 1415
imp 1416 89
+ 1382 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1375 1426
imp 1427 89
imp 1428 89
imp 254 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1402 104
imp 1437 1438
all 1439
all 1440
all 1441
imp 999 1096
imp 1094 1443
imp 1070 1444
imp 1034 1445
imp 1214 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 376 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 442
imp 1463 89
all 1464
imp 1465 89
+ 593 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 293
all 1473
all 1474
s 1035
* 1476 5
s 1477
= 902 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 442
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 254 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1156
imp 1504 89
all 1505
imp 1506 89
imp 1507 293
all 1508
all 1509
s 894
* 1511 5
s 1512
= 633 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 127
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1510 1527
imp 1528 89
imp 1529 89
imp 254 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 442
= 1539 17
imp 1540 89
imp 999 1541
imp 1542 89
imp 1543 89
imp 1538 1544
imp 1545 89
imp 1546 89
imp 1503 1547
imp 1548 89
imp 1549 89
imp 1468 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1466 1564
imp 1565 89
imp 1462 1566
imp 1567 89
= 902 632
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 633 442
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 293
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 633 1589
imp 1590 89
all 1591
imp 1592 89
* 1 1589
+ 1594 127
= 17 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 1593 1600
imp 1601 89
imp 1602 89
imp 1586 1603
imp 1604 89
imp 1605 89
imp 254 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1096 89
imp 999 1615
imp 1616 89
imp 1617 89
imp 1614 1618
imp 1619 89
imp 1620 89
imp 1503 1621
imp 1622 89
imp 1623 89
imp 1579 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1577 1638
imp 1639 89
imp 1573 1640
imp 1641 89
s 634
+ 1643 1
= 1644 632
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 903
= 169 1120
imp 1651 89
all 1652
imp 1653 89
imp 1654 293
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 902 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 442
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1657 1674
imp 1675 89
imp 1676 89
imp 254 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 442 127
* 59 1686
= 1687 17
imp 1688 89
imp 999 1689
imp 1690 89
imp 1691 89
imp 1614 1692
imp 1693 89
imp 1694 89
imp 1685 1695
imp 1696 89
imp 1697 89
imp 1650 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 638 1712
imp 1713 89
imp 1649 1714
imp 1715 89
imp 1642 1716
imp 1568 1717
imp 1456 1718
all 1719
all 1720
all 1721
all 1722
all 1723
imp 843 322
all 1725
all 1726
= 736 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1094 1618
imp 1733 89
imp 1734 89
imp 1070 1735
imp 1736 89
imp 1737 89
imp 1034 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 453 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 633 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 586 112
= 1771 593
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 442
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1510 1785
imp 1786 89
imp 1787 89
imp 254 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 633 1045
imp 1797 89
all 1798
imp 1799 89
+ 1050 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1042 1809
imp 1810 89
imp 1811 89
imp 254 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 1544
imp 1821 89
imp 1822 89
imp 1796 1823
imp 1824 89
imp 1825 89
imp 1772 1826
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
imp 1770 1840
imp 1841 89
imp 1766 1842
imp 1843 89
imp 1765 191
imp 1820 1618
imp 1846 89
imp 1847 89
imp 1796 1848
imp 1849 89
imp 1850 89
imp 1772 1851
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
imp 1770 1865
imp 1866 89
imp 1845 1867
imp 1868 89
imp 1869 104
imp 1844 1870
all 1871
all 1872
all 1873
all 1874
imp 180 1231
= 892 127
imp 965 1288
imp 1878 89
imp 1879 89
imp 1258 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1876 1899
imp 1900 89
all 1901
= 633 376
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 593
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 293
all 1918
all 1919
s 1043
* 1921 5
s 1922
= 633 1923
imp 1924 89
all 1925
imp 1926 89
* 1 1923
+ 1928 127
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1927 1934
imp 1935 89
imp 1936 89
imp 1920 1937
imp 1938 89
imp 1939 89
imp 254 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1618
imp 1949 89
imp 1950 89
imp 1796 1951
imp 1952 89
imp 1953 89
imp 1913 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1911 1968
imp 1969 89
imp 1907 1970
imp 1971 89
+ 855 1
= 1973 376
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 736 632
imp 1979 89
all 1980
imp 1981 89
= 1912 938
= 902 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 442
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1987 1993
imp 1994 89
imp 1995 89
imp 1586 1996
imp 1997 89
imp 1998 89
imp 254 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1948 1692
imp 2008 89
imp 2009 89
imp 2007 2010
imp 2011 89
imp 2012 89
imp 1983 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1982 2027
imp 2028 89
imp 1978 2029
imp 2030 89
imp 1972 2031
imp 1844 2032
all 2033
all 2034
all 2035
all 2036
imp 1756 89
all 2038
imp 2039 89
all 2040
all 2041
= 633 974
imp 2043 89
all 2044
imp 2045 89
+ 979 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 972 2055
imp 2056 89
imp 2057 89
imp 254 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 1460 191
imp 1538 1618
imp 2068 89
imp 2069 89
imp 1503 2070
imp 2071 89
imp 2072 89
imp 1468 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1466 2087
imp 2088 89
imp 2067 2089
imp 2090 89
= 17 59
imp 2092 89
imp 2091 2093
imp 2094 89
imp 2095 89
imp 2066 2096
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
all 2107
all 2108
imp 1756 322
imp 453 2110
all 2111
all 2112
all 2113
imp 1101 191
imp 1184 1618
imp 2116 89
imp 2117 89
imp 1147 2118
imp 2119 89
imp 2120 89
imp 1110 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 1108 2135
imp 2136 89
imp 2115 2137
imp 2138 89
= 127 59
imp 2140 89
imp 2139 2141
imp 2142 89
imp 2143 89
imp 1094 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2091 2092
imp 2066 2153
imp 2152 2154
all 2155
all 2156
all 2157
all 2158
all 2159
+ 844 1
= 2161 442
imp 2162 89
all 2163
imp 2164 89
imp 2165 191
+ 442 1
= 2167 586
imp 2168 89
all 2169
imp 2170 89
+ 761 112
= 2172 794
= 902 1159
imp 2174 89
all 2175
imp 2176 89
+ 1164 442
= 17 2178
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2177 2183
imp 2184 89
imp 2185 89
imp 1155 2186
imp 2187 89
imp 2188 89
imp 254 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
= 633 1478
imp 2198 89
all 2199
imp 2200 89
+ 1483 127
= 17 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
imp 2209 89
imp 1475 2210
imp 2211 89
imp 2212 89
imp 254 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 1618
imp 2222 89
imp 2223 89
imp 2197 2224
imp 2225 89
imp 2226 89
imp 2173 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2171 2241
imp 2242 89
imp 2166 2243
imp 2244 89
imp 2245 2093
imp 2246 89
imp 2247 89
imp 965 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 108
imp 1844 2257
all 2258
all 2259
all 2260
all 2261
imp 2104 322
imp 453 2263
all 2264
all 2265
all 2266
imp 2104 191
imp 1731 2268
all 2269
all 2270
all 2271
all 2268
imp 186 2273
imp 2273 186
hyp
imp 204 89
spec 236 1 2276
spec 235 5 2278
= 2161 127
imp 2280 89
all 2281
imp 2282 89
imp 2283 191
= 128 586
imp 2285 89
all 2286
imp 2287 89
= 1467 794
imp 2197 2070
imp 2290 89
imp 2291 89
imp 2289 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 2288 2306
imp 2307 89
imp 2284 2308
imp 2309 89
imp 2310 2093
imp 2311 89
imp 2312 89
imp 2066 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
spec 2108 5 2276
spec 2324 1 2325
= 0 1
imp 2327 89
imp 322 2328
spec 189 0 2276
spec 2329 1 2330
imp 2256 322
imp 1770 2332
= 25 442
imp 2334 89
all 2335
imp 2336 89
= 1097 127
imp 2338 89
all 2339
imp 2340 89
imp 2341 191
= 128 593
imp 2343 89
all 2344
imp 2345 89
= 1467 894
imp 1147 2070
imp 2348 89
imp 2349 89
imp 2347 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2346 2364
imp 2365 89
imp 2342 2366
imp 2367 89
imp 2368 2093
imp 2369 89
imp 2370 89
imp 2066 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 322
imp 2337 2380
all 2381
spec 2266 17 2276
spec 2382 5 2383
spec 2333 1 2384
mp 453 2385 2276
mp 2104 2386 2276
mp 322 2331 2387
= 1 5
refl 1
law 2390
subst 2389 1 0 2276 2391
mp 2327 2388 2392
intro 2393
imp 2256 191
spec 2395 1 2276
mp 2104 2396 2276
mp 191 2394 2397
mp 89 2276 2398
intro 2399
gen 2400
mp 2106 2326 2401
intro 2402
dne 2403
intro 2404
mp 2277 2279 2405
intro 2406
mp 2275 2276 2407
imp 1765 2395
= 902 17
imp 2410 89
all 2411
imp 2412 89
imp 2379 191
imp 2413 2414
all 2415
spec 2271 17 2276
spec 2416 5 2417
spec 2409 1 2418
mp 1731 2419 2276
mp 2104 2420 2276
intro 2421
gen 2422
intro 2423
mp 2274 2408 2424
intro 2425
gen 2426
gen 2427
intro 2428
imp 1402 89
all 2430
spec 888 5 2276
= 17 1
* 1 0
mul0 1
law 2435
imp 1765 890
imp 1820 1005
imp 2438 89
imp 2439 89
imp 1796 2440
imp 2441 89
imp 2442 89
imp 1772 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 1770 2457
imp 2458 89
imp 2437 2459
imp 2460 89
= 112 59
imp 2462 89
imp 2245 2463
imp 2464 89
imp 2465 89
imp 965 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
+ 903 1
= 2475 593
imp 2476 89
all 2477
imp 2478 89
imp 2479 191
+ 593 1
= 2481 761
imp 2482 89
all 2483
imp 2484 89
+ 894 112
= 2486 1035
v n16
= 169 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 293
all 2493
all 2494
s 1148
* 2496 5
s 2497
= 902 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 442
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
imp 2511 89
imp 2495 2512
imp 2513 89
imp 2514 89
imp 254 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
= 633 1122
imp 2524 89
all 2525
imp 2526 89
+ 1127 127
= 17 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 2535 89
imp 1118 2536
imp 2537 89
imp 2538 89
imp 254 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 1618
imp 2548 89
imp 2549 89
imp 2523 2550
imp 2551 89
imp 2552 89
imp 2487 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2485 2567
imp 2568 89
imp 2480 2569
imp 2570 89
= 442 59
imp 2572 89
imp 2571 2573
imp 2574 89
imp 2575 89
imp 1820 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2245 2462
imp 965 2585
imp 2584 2586
all 2587
+ 1043 1
= 2589 761
imp 2590 89
all 2591
imp 2592 89
imp 2593 191
+ 761 1
= 2595 794
imp 2596 89
all 2597
imp 2598 89
+ 1035 112
= 2600 1156
v n17
= 169 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 293
all 2607
all 2608
s 1111
* 2610 5
s 2611
= 902 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 442
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 2625 89
imp 2609 2626
imp 2627 89
imp 2628 89
imp 254 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 633 2498
imp 2638 89
all 2639
imp 2640 89
+ 2503 127
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 89
imp 2495 2650
imp 2651 89
imp 2652 89
imp 254 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 1618
imp 2662 89
imp 2663 89
imp 2637 2664
imp 2665 89
imp 2666 89
imp 2601 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2599 2681
imp 2682 89
imp 2594 2683
imp 2684 89
imp 2685 2141
imp 2686 89
imp 2687 89
imp 1538 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2139 2092
imp 1094 2697
imp 2696 2698
all 2699
all 2700
+ 1511 1
= 2702 586
imp 2703 89
all 2704
imp 2705 89
imp 2706 191
= 1104 894
imp 2708 89
all 2709
imp 2710 89
= 1109 1119
v n18
= 169 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 293
all 2718
all 2719
s 2488
* 2721 5
s 2722
= 902 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 442
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 2736 89
imp 2720 2737
imp 2738 89
imp 2739 89
imp 254 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 2118
imp 2749 89
imp 2750 89
imp 2712 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2711 2765
imp 2766 89
imp 2707 2767
imp 2768 89
imp 2769 2141
imp 2770 89
imp 2771 89
imp 1094 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
= 2475 127
imp 2781 89
all 2782
imp 2783 89
imp 2784 191
= 128 761
imp 2786 89
all 2787
imp 2788 89
= 1467 1035
imp 2523 2070
imp 2791 89
imp 2792 89
imp 2790 2793
imp 2794 89
imp 2795 89
all 2796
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
imp 2789 2807
imp 2808 89
imp 2785 2809
imp 2810 89
imp 2811 2092
imp 2066 2812
imp 2780 2813
all 2814
all 2815
all 2816
spec 2159 112 2276
spec 2817 17 2818
spec 2701 5 2819
spec 2588 1 2820
spec 2155 0 2821
mp 2474 2822 2276
mp 1402 2823 2276
= 902 5
imp 2825 89
all 2826
imp 2827 89
imp 2828 890
= 8 442
imp 2830 89
all 2831
imp 2832 89
= 892 761
imp 1503 1008
imp 2835 89
imp 2836 89
imp 2834 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2833 2851
imp 2852 89
imp 2829 2853
imp 2854 89
imp 2828 2855
spec 1031 112 2276
spec 2856 17 2857
mp 1765 2858 2276
mp 2461 2824 2859
subst 2433 2434 0 2436 2860
mp 1461 2276 2861
intro 2862
gen 2863
mp 2431 2432 2864
intro 2865
dne 2866
intro 2867
intro 2868
gen 2869
gen 2870
gen 2871
mp 2272 2429 2872
intro 2873
imp 1869 89
all 2875
imp 2413 191
= 1033 761
imp 1503 1735
imp 2879 89
imp 2880 89
imp 2878 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2337 2895
imp 2896 89
imp 2877 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
spec 2041 17 2276
spec 2902 5 2903
imp 108 322
imp 318 2905
all 2906
spec 125 51 2276
spec 2907 1 2908
spec 2906 5 2909
imp 2091 322
imp 1466 2911
= 25 586
imp 2913 89
all 2914
imp 2915 89
= 2161 17
imp 2917 89
all 2918
imp 2919 89
imp 2920 191
= 1033 794
imp 2197 1735
imp 2923 89
imp 2924 89
imp 2922 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2916 2939
imp 2940 89
imp 2921 2941
imp 2942 89
imp 2943 322
imp 2916 2944
all 2945
spec 2113 112 2276
spec 2946 17 2947
spec 2912 1 2948
mp 1770 2949 2276
mp 1869 2950 2276
mp 322 2910 2951
imp 2139 2093
imp 2953 89
imp 2954 89
imp 1094 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 108
imp 1568 2964
imp 2165 1461
imp 2221 1544
imp 2967 89
imp 2968 89
imp 2197 2969
imp 2970 89
imp 2971 89
imp 2173 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2171 2986
imp 2987 89
imp 2966 2988
imp 2989 89
imp 2571 2093
imp 2991 89
imp 2992 89
imp 1820 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 108
imp 2990 3002
all 3003
= 1097 112
imp 3005 89
all 3006
imp 3007 89
imp 3008 1461
= 113 593
imp 3010 89
all 3011
imp 3012 89
= 1771 894
imp 1147 1823
imp 3015 89
imp 3016 89
imp 3014 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3013 3031
imp 3032 89
imp 3009 3033
imp 3034 89
= 2589 442
imp 3036 89
all 3037
imp 3038 89
imp 3039 191
= 2167 794
imp 3041 89
all 3042
imp 3043 89
= 2172 1156
imp 2637 2224
imp 3046 89
imp 3047 89
imp 3045 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3044 3062
imp 3063 89
imp 3040 3064
imp 3065 89
imp 3066 2093
imp 3067 89
imp 3068 89
imp 965 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 108
imp 3035 3078
all 3079
all 3080
spec 2261 112 2276
spec 3081 17 3082
spec 3004 1 3083
spec 2965 5 3084
mp 1869 3085 2276
mp 2474 3086 2276
mp 204 2952 3087
mp 318 2276 3088
intro 3089
gen 3090
mp 2876 2904 3091
intro 3092
dne 3093
intro 3094
intro 3095
gen 3096
gen 3097
gen 3098
mp 2267 2874 3099
intro 3100
imp 999 89
all 3102
spec 888 17 2276
* 51 112
+ 3105 1
= 3106 17
imp 3107 89
all 3108
imp 3109 89
= 113 3105
imp 3111 89
all 3112
imp 3113 89
* 51 127
= 128 3115
imp 3116 89
all 3117
imp 3118 89
+ 3115 1
= 3120 5
imp 3121 89
all 3122
imp 3123 89
imp 3124 706
imp 3119 3125
= 2167 17
imp 3127 89
all 3128
imp 3129 89
= 2167 5
imp 3131 89
all 3132
imp 3133 89
imp 108 3134
imp 3130 3135
all 3136
* 51 17
spec 125 17 2276
spec 3137 3138 3139
spec 3126 5 3140
= 17 3138
= 112 1
imp 3143 706
spec 110 17 2276
spec 3144 3138 3145
= 1 3105
spec 56 17 2276
refl 3138
law 3149
subst 3147 3138 17 3148 3150
mp 3142 3146 3151
mp 3114 3141 3152
* 5 112
+ 3154 1
= 3155 17
imp 3156 89
all 3157
imp 3158 89
= 3106 3154
imp 3160 89
all 3161
imp 3162 89
* 17 127
= 3120 3164
imp 3165 89
all 3166
imp 3167 89
+ 3164 1
= 3169 5
imp 3170 89
all 3171
imp 3172 89
imp 3173 3124
imp 3168 3174
* 51 442
+ 3176 1
= 3177 17
imp 3178 89
all 3179
imp 3180 89
= 3177 5
imp 3182 89
all 3183
imp 3184 89
imp 108 3185
imp 3181 3186
all 3187
* 1 17
spec 125 3138 2276
spec 3188 3189 3190
spec 3175 5 3191
= 113 112
imp 3193 89
all 3194
imp 3195 89
= 3120 69
imp 3197 89
all 3198
imp 3199 89
imp 706 3200
imp 318 3201
+ 3138 1
= 3203 148
imp 3204 89
all 3205
imp 3206 89
imp 108 3207
imp 567 3208
all 3209
all 3210
spec 157 51 2276
spec 3211 1 3212
spec 3210 17 3213
spec 3202 17 3214
= 736 940
imp 3216 89
all 3217
imp 3218 89
+ 945 112
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 89
imp 937 3228
imp 3229 89
imp 3230 89
imp 254 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 322
spec 1726 112 2276
spec 3240 1 3241
mp 999 3242 2276
mp 322 3215 3243
spec 92 17 2276
mp 3196 3244 3245
mp 3163 3192 3246
= 3189 5
= 3154 1
imp 3249 3173
spec 110 3189 2276
spec 3250 5 3251
= 1 17
= 17 0
imp 1460 3254
* 59 586
= 3256 17
imp 3257 89
imp 999 3258
imp 3259 89
imp 3260 89
imp 1538 3261
imp 3262 89
imp 3263 89
imp 1503 3264
imp 3265 89
imp 3266 89
imp 1468 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 1466 3281
imp 3282 89
imp 3255 3283
imp 3284 89
imp 2139 2463
imp 3286 89
imp 3287 89
imp 1094 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 2571 2141
imp 3297 89
imp 3298 89
imp 1820 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 2245 2092
imp 965 3308
imp 3307 3309
imp 2685 2573
imp 3311 89
imp 3312 89
imp 1538 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 2139 2462
imp 1094 3322
imp 3321 3323
all 3324
= 2702 794
imp 3326 89
all 3327
imp 3328 89
imp 3329 191
+ 794 1
= 3331 894
imp 3332 89
all 3333
imp 3334 89
+ 1156 112
= 3336 1119
= 633 2612
imp 3338 89
all 3339
imp 3340 89
+ 2617 127
= 17 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 2609 3350
imp 3351 89
imp 3352 89
imp 254 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 1618
imp 3362 89
imp 3363 89
imp 2748 3364
imp 3365 89
imp 3366 89
imp 3337 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3335 3381
imp 3382 89
imp 3330 3383
imp 3384 89
imp 3385 2141
imp 3386 89
imp 3387 89
imp 2221 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 2571 2092
imp 1820 3397
imp 3396 3398
all 3399
all 3400
+ 1476 1
= 3402 586
imp 3403 89
all 3404
imp 3405 89
imp 3406 191
= 1104 1035
imp 3408 89
all 3409
imp 3410 89
= 1109 1148
v n19
= 169 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 293
all 3418
all 3419
s 2602
* 3421 5
s 3422
= 902 3423
imp 3424 89
all 3425
imp 3426 89
* 1 3423
+ 3428 442
= 17 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3427 3434
imp 3435 89
imp 3436 89
imp 3420 3437
imp 3438 89
imp 3439 89
imp 254 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 2118
imp 3449 89
imp 3450 89
imp 3412 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3411 3465
imp 3466 89
imp 3407 3467
imp 3468 89
imp 3469 2141
imp 3470 89
imp 3471 89
imp 1094 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
= 2589 127
imp 3481 89
all 3482
imp 3483 89
imp 3484 191
= 128 794
imp 3486 89
all 3487
imp 3488 89
= 1467 1156
imp 2637 2070
imp 3491 89
imp 3492 89
imp 3490 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3489 3507
imp 3508 89
imp 3485 3509
imp 3510 89
imp 3511 2092
imp 2066 3512
imp 3480 3513
all 3514
all 3515
all 3516
spec 2159 127 2276
spec 3517 112 3518
spec 3401 5 3519
spec 3325 1 3520
spec 3310 17 3521
mp 3296 3522 2276
mp 999 3523 2276
mp 3285 3524 2276
refl 5
law 3526
subst 3253 5 3189 3525 3527
mp 3248 3252 3528
mp 3159 3247 3529
mp 3110 3153 3530
mp 117 2276 3531
intro 3532
gen 3533
mp 3103 3104 3534
intro 3535
dne 3536
intro 3537
intro 3538
gen 3539
gen 3540
gen 3541
gen 3542
mp 2262 3101 3543
intro 3544
= 112 69
= 127 426
= 442 1
* 127 112
= 64 3549
= 2161 905
imp 3551 89
all 3552
imp 3553 89
+ 910 586
= 17 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 3554 3560
imp 3561 89
imp 3562 89
imp 901 3563
imp 3564 89
imp 3565 89
imp 254 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
= 736 1045
imp 3575 89
all 3576
imp 3577 89
+ 1050 112
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
imp 3586 89
imp 1042 3587
imp 3588 89
imp 3589 89
imp 254 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 2433
imp 1070 3599
= 736 1513
imp 3601 89
all 3602
imp 3603 89
+ 1518 112
= 17 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3612 89
imp 1510 3613
imp 3614 89
imp 3615 89
imp 254 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 104
imp 1538 3625
all 3626
spec 1441 442 2276
spec 3627 5 3628
spec 3600 112 3629
mp 1094 3630 2276
mp 3574 3631 2276
subst 3253 5 112 3632 3527
* 127 1
= 3634 3549
imp 1101 3254
imp 1184 3261
imp 3637 89
imp 3638 89
imp 1147 3639
imp 3640 89
imp 3641 89
imp 1110 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 1108 3656
imp 3657 89
imp 3636 3658
imp 3659 89
imp 2479 1461
imp 2547 1544
imp 3662 89
imp 3663 89
imp 2523 3664
imp 3665 89
imp 3666 89
imp 2487 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 2485 3681
imp 3682 89
imp 3661 3683
imp 3684 89
imp 2571 104
imp 3685 3686
imp 2593 1461
imp 2661 1544
imp 3689 89
imp 3690 89
imp 2637 3691
imp 3692 89
imp 3693 89
imp 2601 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 2599 3708
imp 3709 89
imp 3688 3710
imp 3711 89
imp 2685 104
imp 3712 3713
all 3714
= 2702 112
imp 3716 89
all 3717
imp 3718 89
imp 3719 1461
= 113 894
imp 3721 89
all 3722
imp 3723 89
= 1771 1119
imp 2748 1823
imp 3726 89
imp 3727 89
imp 3725 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3724 3742
imp 3743 89
imp 3720 3744
imp 3745 89
imp 3719 191
imp 2748 1848
imp 3748 89
imp 3749 89
imp 3725 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3724 3764
imp 3765 89
imp 3747 3766
imp 3767 89
imp 3768 104
imp 3746 3769
all 3770
all 3771
spec 1874 586 2276
spec 3772 442 3773
spec 3715 1 3774
spec 3687 17 3775
mp 2139 3776 2276
mp 3660 3777 2276
subst 2389 1 17 3778 2391
refl 426
law 3780
subst 3635 17 1 3779 3781
subst 3550 112 5 3633 3782
subst 3548 59 426 3783 2276
intro 3784
mp 2140 2276 2276
intro 3786
intro 3787
mp 2142 2276 3788
intro 3789
dne 3790
mp 2140 3785 3791
intro 3792
mp 2139 2276 2276
intro 3794
intro 3795
mp 2142 2276 3796
intro 3797
dne 3798
mp 2139 3793 3799
intro 3800
mp 2143 2276 2276
intro 3802
intro 3803
mp 2145 2276 3804
intro 3805
dne 3806
mp 2143 3801 3807
intro 3808
mp 1094 2276 2276
intro 3810
intro 3811
mp 2145 2276 3812
intro 3813
dne 3814
mp 1094 3809 3815
intro 3816
mp 2146 3817 2276
mp 3547 2276 3818
intro 3819
gen 3820
mp 2148 2276 3821
intro 3822
dne 3823
mp 3546 2276 3824
intro 3825
gen 3826
mp 2151 2276 3827
intro 3828
dne 3829
intro 3830
intro 3831
intro 3832
gen 3833
gen 3834
gen 3835
gen 3836
gen 3837
mp 2160 3545 3838
intro 3839
imp 3239 89
all 3841
spec 888 112 2276
= 309 442
imp 3844 89
all 3845
imp 3846 89
= 0 127
imp 3848 89
= 2 442
imp 3850 89
all 3851
imp 3852 89
imp 2328 322
imp 97 3854
spec 210 0 2276
spec 3855 127 3856
spec 97 127 2276
mp 3853 3857 3858
= 0 17
spec 2329 17 2330
imp 3624 322
spec 1726 586 2276
spec 3862 17 3863
mp 1070 3864 2276
mp 567 3861 3865
= 1 112
refl 17
law 3868
subst 3867 17 0 2276 3869
mp 3860 3866 3870
intro 3871
= 82 0
= 1 442
refl 127
law 3875
subst 3874 127 0 2276 3876
* 69 0
= 3878 1
* 64 0
mul0 64
law 3881
= 3878 2434
= 70 3189
spec 66 5 2276
spec 3884 1 3885
refl 1000
law 3887
subst 3883 59 64 3886 3888
subst 3879 3880 0 3882 3889
subst 3873 0 127 3877 3890
* 69 442
= 1 3892
= 442 0
imp 2479 3894
* 59 794
= 3896 17
imp 3897 89
imp 999 3898
imp 3899 89
imp 3900 89
imp 2547 3901
imp 3902 89
imp 3903 89
imp 2523 3904
imp 3905 89
imp 3906 89
imp 2487 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 2485 3921
imp 3922 89
imp 3895 3923
imp 3924 89
+ 586 127
= 3926 593
= 2161 1513
imp 3928 89
all 3929
imp 3930 89
+ 1518 586
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
imp 3939 89
imp 1510 3940
imp 3941 89
imp 3942 89
imp 254 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
* 70 442
= 3952 112
imp 3239 3953
imp 1070 3954
imp 3951 3955
imp 3927 3956
imp 3925 3957
= 586 0
imp 2593 3959
* 59 894
= 3961 17
imp 3962 89
imp 999 3963
imp 3964 89
imp 3965 89
imp 2661 3966
imp 3967 89
imp 3968 89
imp 2637 3969
imp 3970 89
imp 3971 89
imp 2601 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 2599 3986
imp 3987 89
imp 3960 3988
imp 3989 89
+ 593 442
= 3991 761
= 1097 1478
imp 3993 89
all 3994
imp 3995 89
+ 1483 593
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
imp 4004 89
imp 1475 4005
imp 4006 89
imp 4007 89
imp 254 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
= 736 905
imp 4017 89
all 4018
imp 4019 89
+ 910 112
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 901 4029
imp 4030 89
imp 4031 89
imp 254 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 3256 127
imp 4040 4041
imp 1538 4042
imp 4016 4043
imp 3992 4044
imp 3990 4045
all 4046
= 593 0
imp 3329 4048
* 59 1035
= 4050 17
imp 4051 89
imp 999 4052
imp 4053 89
imp 4054 89
imp 3361 4055
imp 4056 89
imp 4057 89
imp 2748 4058
imp 4059 89
imp 4060 89
imp 3337 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 3335 4075
imp 4076 89
imp 4049 4077
imp 4078 89
+ 761 586
= 4080 794
* 59 593
= 4082 17
imp 3598 4083
imp 2221 4084
imp 2197 4085
imp 4081 4086
imp 4079 4087
all 4088
all 4089
= 3402 894
imp 4091 89
all 4092
imp 4093 89
= 761 0
imp 4094 4095
+ 894 1
= 4097 1035
imp 4098 89
all 4099
imp 4100 89
+ 1119 112
= 4102 1148
= 633 2723
imp 4104 89
all 4105
imp 4106 89
+ 2728 127
= 17 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4107 4113
imp 4114 89
imp 4115 89
imp 2720 4116
imp 4117 89
imp 4118 89
imp 254 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
* 59 1156
= 4128 17
imp 4129 89
imp 999 4130
imp 4131 89
imp 4132 89
imp 4127 4133
imp 4134 89
imp 4135 89
imp 3448 4136
imp 4137 89
imp 4138 89
imp 4103 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 4101 4153
imp 4154 89
imp 4096 4155
imp 4156 89
imp 999 1186
imp 1184 4158
imp 1147 4159
imp 1110 4160
imp 4157 4161
all 4162
all 4163
all 4164
+ 1157 1
= 4166 1035
imp 4167 89
all 4168
imp 4169 89
imp 4170 1102
+ 1035 1
= 4172 1156
imp 4173 89
all 4174
imp 4175 89
+ 1148 112
= 4177 1111
v n20
= 169 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 293
all 4184
all 4185
s 2713
* 4187 5
s 4188
= 902 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 442
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
imp 4202 89
imp 4186 4203
imp 4204 89
imp 4205 89
imp 254 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
= 633 3423
imp 4215 89
all 4216
imp 4217 89
+ 3428 127
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 3420 4227
imp 4228 89
imp 4229 89
imp 254 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 1190
imp 4239 89
imp 4240 89
imp 4214 4241
imp 4242 89
imp 4243 89
imp 4178 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4176 4258
imp 4259 89
imp 4171 4260
imp 4261 89
imp 2547 1443
imp 2523 4263
imp 2487 4264
imp 4262 4265
all 4266
all 4267
all 4268
all 4269
+ 1120 1
= 4271 586
imp 4272 89
all 4273
imp 4274 89
imp 4275 1102
= 1104 1119
imp 4277 89
all 4278
imp 4279 89
= 1109 2488
v n21
= 169 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 293
all 4287
all 4288
s 3413
* 4290 5
s 4291
= 902 4292
imp 4293 89
all 4294
imp 4295 89
* 1 4292
+ 4297 442
= 17 4298
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
imp 4296 4303
imp 4304 89
imp 4305 89
imp 4289 4306
imp 4307 89
imp 4308 89
imp 254 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 1193
imp 4318 89
imp 4319 89
imp 4281 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4280 4334
imp 4335 89
imp 4276 4336
imp 4337 89
= 1033 1156
imp 2637 1444
imp 4339 4340
imp 4338 4341
all 4342
all 4343
all 4344
all 4345
all 4346
spec 1453 586 2276
spec 4347 442 4348
spec 4270 127 4349
spec 4165 112 4350
spec 4090 17 4351
spec 4047 5 4352
spec 3958 1 4353
mp 1214 4354 2276
mp 1034 4355 2276
mp 1070 4356 2276
mp 1094 4357 2276
mp 999 4358 2276
refl 1095
law 4360
subst 3893 1095 17 4359 4361
subst 3143 1095 0 3891 4362
mp 3254 3872 4363
intro 4364
refl 0
law 4366
subst 191 0 127 2276 4367
mp 1102 4365 4368
intro 4369
mp 3849 3859 4370
mp 3847 2276 4371
intro 4372
gen 4373
mp 3103 3104 4374
intro 4375
dne 4376
mp 437 2276 4377
intro 4378
gen 4379
mp 3842 3843 4380
intro 4381
dne 4382
mp 567 2276 4383
intro 4384
gen 4385
mp 3842 3843 4386
intro 4387
dne 4388
mp 318 2276 4389
intro 4390
gen 4391
mp 452 2276 4392
intro 4393
dne 4394
intro 4395
intro 4396
gen 4397
gen 4398
gen 4399
mp 2114 3840 4400
intro 4401
spec 888 1 2276
imp 2256 89
all 4404
imp 4405 89
imp 2963 89
all 4407
imp 4408 89
= 426 59
imp 4410 89
imp 2245 4411
imp 4412 89
imp 4413 89
imp 965 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
spec 4407 59 2276
= 902 974
imp 4424 89
all 4425
imp 4426 89
+ 979 442
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4427 4433
imp 4434 89
imp 4435 89
imp 972 4436
imp 4437 89
imp 4438 89
imp 254 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
= 69 70
imp 4448 89
imp 2091 4449
imp 4450 89
imp 4451 89
imp 4447 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
spec 4420 5 2276
= 59 59
imp 4459 89
imp 1869 4460
imp 4461 89
imp 4462 89
imp 1437 4463
imp 4464 89
spec 4455 1 2276
mp 1437 2276 2276
mp 1869 2276 2276
refl 59
law 4469
mp 4459 4468 4470
intro 4471
mp 4462 4467 4472
intro 4473
mp 4465 4466 4474
intro 4475
mp 4457 4458 4476
intro 4477
mp 4422 4423 4478
intro 4479
mp 4409 2276 4480
intro 4481
gen 4482
mp 2876 2904 4483
intro 4484
dne 4485
mp 4406 2276 4486
intro 4487
gen 4488
mp 887 4403 4489
intro 4490
dne 4491
gen 4492
gen 4493
mp 2109 4402 4494
intro 4495
s 376
+ 4497 1
= 4498 17
imp 4499 89
all 4500
imp 4501 89
imp 4502 191
= 25 376
imp 4504 89
all 4505
imp 4506 89
= 1033 844
= 902 1923
imp 4509 89
all 4510
imp 4511 89
+ 1928 442
= 17 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
imp 4520 89
imp 1920 4521
imp 4522 89
imp 4523 89
imp 254 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 1735
imp 4533 89
imp 4534 89
imp 4508 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4507 4549
imp 4550 89
imp 4503 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
all 4556
imp 2041 4557
all 4558
imp 318 191
= 25 0
imp 4561 89
all 4562
imp 4563 89
= 1033 0
= 902 241
imp 4566 89
all 4567
imp 4568 89
+ 246 442
= 17 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 89
imp 296 4578
imp 4579 89
imp 4580 89
imp 254 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 1735
imp 4590 89
imp 4591 89
imp 4565 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4564 4606
imp 4607 89
imp 4560 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
all 4613
ind 2041
imp 322 890
imp 216 89
all 4617
imp 4618 89
= 892 0
imp 4589 1008
imp 4621 89
imp 4622 89
imp 4620 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4619 4637
imp 4638 89
imp 4616 4639
imp 4640 89
spec 4611 0 2276
imp 322 4641
spec 1031 0 2276
spec 4643 1 4644
spec 3855 1 3856
spec 97 1 2276
mp 97 4646 4647
subst 191 0 1 2276 4367
mp 191 2276 4649
intro 4650
mp 2328 4648 4651
mp 322 4645 4652
mp 4641 4642 4653
intro 4654
mp 4613 2276 4655
intro 4656
imp 322 1231
imp 4589 1880
imp 4659 89
imp 4660 89
imp 4620 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4619 4675
imp 4676 89
imp 4658 4677
imp 4678 89
spec 4611 51 2276
spec 1312 0 2276
subst 4679 0 1 2392 4681
mp 4679 4680 4682
intro 4683
mp 4613 2276 4684
intro 4685
mp 192 4657 4686
intro 4687
dne 4688
gen 4689
mp 4614 4615 4690
spec 198 1 2276
mp 192 4692 2276
= 1973 112
imp 4694 89
all 4695
imp 4696 89
imp 4697 191
= 113 632
imp 4699 89
all 4700
imp 4701 89
= 1771 938
imp 2007 1848
imp 4704 89
imp 4705 89
imp 4703 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4702 4720
imp 4721 89
imp 4698 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
= 633 17
imp 4728 89
all 4729
imp 4730 89
imp 4731 191
= 25 127
imp 4733 89
all 4734
imp 4735 89
= 1033 593
imp 1796 1735
imp 4738 89
imp 4739 89
imp 4737 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4736 4754
imp 4755 89
imp 4732 4756
imp 4757 89
imp 4758 89
all 4759
spec 2902 1 2276
= 1644 127
imp 4762 89
all 4763
imp 4764 89
imp 4765 191
= 128 634
imp 4767 89
all 4768
imp 4769 89
= 1467 903
imp 1685 2070
imp 4772 89
imp 4773 89
imp 4771 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4770 4788
imp 4789 89
imp 4766 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
= 902 376
imp 4796 89
all 4797
imp 4798 89
imp 4799 191
= 736 442
imp 4801 89
all 4802
imp 4803 89
= 1912 761
imp 1503 1951
imp 4806 89
imp 4807 89
imp 4805 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4804 4822
imp 4823 89
imp 4800 4824
imp 4825 89
imp 4826 89
all 4827
imp 2943 89
all 4829
imp 4830 89
spec 4831 6 2276
s 844
+ 4833 1
= 4834 442
imp 4835 89
all 4836
imp 4837 89
imp 4838 191
= 2167 844
imp 4840 89
all 4841
imp 4842 89
= 2172 1043
= 169 2496
imp 4845 89
all 4846
imp 4847 89
imp 4848 293
all 4849
all 4850
s 1157
* 4852 5
s 4853
= 902 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 442
= 17 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 4867 89
imp 4851 4868
imp 4869 89
imp 4870 89
imp 254 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4879 2224
imp 4880 89
imp 4881 89
imp 4844 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4843 4896
imp 4897 89
imp 4839 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4765 216
imp 1538 1692
imp 4905 89
imp 4906 89
imp 1685 4907
imp 4908 89
imp 4909 89
imp 4771 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4770 4924
imp 4925 89
imp 4904 4926
imp 4927 89
spec 4901 8 2276
= 4834 5
imp 4930 89
all 4931
imp 4932 89
= 18 0
imp 4933 4934
= 8 844
imp 4936 89
all 4937
imp 4938 89
= 892 1043
+ 586 442
* 59 4941
= 4942 17
imp 4943 89
imp 999 4944
imp 4945 89
imp 4946 89
imp 965 4947
imp 4948 89
imp 4949 89
imp 4879 4950
imp 4951 89
imp 4952 89
imp 4940 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4939 4967
imp 4968 89
imp 4935 4969
imp 4970 89
= 1 127
refl 112
law 4973
subst 4972 112 168 2276 4974
= 902 112
imp 4976 89
all 4977
imp 4978 89
imp 4979 1461
= 113 442
imp 4981 89
all 4982
imp 4983 89
= 1771 761
imp 1503 1823
imp 4986 89
imp 4987 89
imp 4985 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 4984 5002
imp 5003 89
imp 4980 5004
imp 5005 89
imp 2283 3254
imp 2197 3264
imp 5008 89
imp 5009 89
imp 2289 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 2288 5024
imp 5025 89
imp 5007 5026
imp 5027 89
= 2161 632
imp 5029 89
all 5030
imp 5031 89
imp 5032 191
= 633 586
imp 5034 89
all 5035
imp 5036 89
= 1578 794
imp 2197 1621
imp 5039 89
imp 5040 89
imp 5038 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5037 5055
imp 5056 89
imp 5033 5057
imp 5058 89
= 4834 632
imp 5060 89
all 5061
imp 5062 89
imp 5063 4561
= 633 844
imp 5065 89
all 5066
imp 5067 89
= 1578 1043
* 59 3926
= 5070 17
imp 5071 89
imp 999 5072
imp 5073 89
imp 5074 89
imp 1614 5075
imp 5076 89
imp 5077 89
imp 4879 5078
imp 5079 89
imp 5080 89
imp 5069 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5068 5095
imp 5096 89
imp 5064 5097
imp 5098 89
imp 5059 5099
imp 5028 5100
= 1097 442
imp 5102 89
all 5103
imp 5104 89
imp 5105 1461
= 2167 593
imp 5107 89
all 5108
imp 5109 89
= 2172 894
imp 1147 2969
imp 5112 89
imp 5113 89
imp 5111 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5110 5128
imp 5129 89
imp 5106 5130
imp 5131 89
= 1097 634
imp 5133 89
all 5134
imp 5135 89
imp 5136 191
= 902 593
imp 5138 89
all 5139
imp 5140 89
+ 903 112
= 5142 894
= 633 1660
imp 5144 89
all 5145
imp 5146 89
+ 1665 127
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5147 5153
imp 5154 89
imp 5155 89
imp 1657 5156
imp 5157 89
imp 5158 89
imp 254 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 1618
imp 5168 89
imp 5169 89
imp 1147 5170
imp 5171 89
imp 5172 89
imp 5143 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5141 5187
imp 5188 89
imp 5137 5189
imp 5190 89
s 938
+ 5192 1
= 5193 634
imp 5194 89
all 5195
imp 5196 89
imp 5197 216
= 902 938
imp 5199 89
all 5200
imp 5201 89
= 5142 1511
= 169 2610
imp 5204 89
all 5205
imp 5206 89
imp 5207 293
all 5208
all 5209
s 1120
* 5211 5
s 5212
= 902 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 442
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 89
imp 5210 5227
imp 5228 89
imp 5229 89
imp 254 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5167 1692
imp 5239 89
imp 5240 89
imp 5238 5241
imp 5242 89
imp 5243 89
imp 5203 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5202 5258
imp 5259 89
imp 5198 5260
imp 5261 89
imp 5191 5262
imp 5132 5263
all 5264
= 2475 112
imp 5266 89
all 5267
imp 5268 89
imp 5269 1461
= 113 761
imp 5271 89
all 5272
imp 5273 89
= 1771 1035
imp 2523 1823
imp 5276 89
imp 5277 89
imp 5275 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5274 5292
imp 5293 89
imp 5270 5294
imp 5295 89
= 2475 376
imp 5297 89
all 5298
imp 5299 89
imp 5300 191
= 736 761
imp 5302 89
all 5303
imp 5304 89
= 1912 1035
imp 2523 1951
imp 5307 89
imp 5308 89
imp 5306 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5305 5323
imp 5324 89
imp 5301 5325
imp 5326 89
s 903
+ 5328 1
= 5329 376
imp 5330 89
all 5331
imp 5332 89
imp 5333 216
= 736 903
imp 5335 89
all 5336
imp 5337 89
= 1912 1476
= 169 2721
imp 5340 89
all 5341
imp 5342 89
imp 5343 293
all 5344
all 5345
s 2496
* 5347 5
s 5348
= 902 5349
imp 5350 89
all 5351
imp 5352 89
* 1 5349
+ 5354 442
= 17 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5353 5360
imp 5361 89
imp 5362 89
imp 5346 5363
imp 5364 89
imp 5365 89
imp 254 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 2010
imp 5375 89
imp 5376 89
imp 5339 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5338 5391
imp 5392 89
imp 5334 5393
imp 5394 89
imp 5327 5395
imp 5296 5396
all 5397
all 5398
spec 2036 127 2276
spec 5399 17 5400
spec 5265 5 5401
spec 5101 1 5402
mp 5006 5403 2276
mp 4826 5404 2276
subst 4971 168 112 4975 5405
mp 4928 4929 5406
intro 5407
mp 4903 2276 5408
intro 5409
gen 5410
mp 4828 4832 5411
intro 5412
dne 5413
mp 4795 2276 5414
intro 5415
gen 5416
mp 4760 4761 5417
intro 5418
dne 5419
mp 4727 2276 5420
intro 5421
gen 5422
mp 196 4693 5423
intro 5424
dne 5425
mp 4556 2276 5426
intro 5427
+ 277 1
= 5429 5
imp 5430 89
all 5431
imp 5432 89
imp 5433 1231
= 8 168
imp 5435 89
all 5436
imp 5437 89
= 892 634
= 169 1511
imp 5440 89
all 5441
imp 5442 89
imp 5443 293
all 5444
all 5445
* 5328 5
s 5447
= 902 5448
imp 5449 89
all 5450
imp 5451 89
* 1 5448
+ 5453 442
= 17 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5452 5459
imp 5460 89
imp 5461 89
imp 5446 5462
imp 5463 89
imp 5464 89
imp 254 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 1880
imp 5474 89
imp 5475 89
imp 5439 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5438 5490
imp 5491 89
imp 5434 5492
imp 5493 89
spec 4554 51 2276
= 4498 5
imp 5496 89
all 5497
imp 5498 89
imp 5499 1231
= 8 376
imp 5501 89
all 5502
imp 5503 89
= 892 844
imp 4532 1880
imp 5506 89
imp 5507 89
imp 5505 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5504 5522
imp 5523 89
imp 5500 5524
imp 5525 89
spec 1312 6 2276
subst 5526 0 1 2392 5527
mp 5494 5495 5528
intro 5529
mp 4556 2276 5530
intro 5531
mp 192 5428 5532
intro 5533
dne 5534
gen 5535
intro 5536
gen 5537
mp 4559 4691 5538
mp 2042 4496 5539
intro 5540
imp 1765 89
= 112 17
imp 5543 89
= 17 112
imp 5545 89
imp 3143 89
= 633 5
imp 5548 89
all 5549
imp 5550 89
imp 5547 5551
imp 706 5552
spec 210 17 2276
spec 5553 112 5554
imp 2828 89
imp 5556 2833
spec 1316 112 2276
spec 5557 17 5558
mp 5542 5559 2276
mp 1770 5555 5560
subst 3867 17 112 2276 3869
mp 5543 2276 5562
intro 5563
mp 5546 5561 5564
imp 1648 4934
imp 1614 4947
imp 5567 89
imp 5568 89
imp 1685 5569
imp 5570 89
imp 5571 89
imp 1650 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 638 5586
imp 5587 89
imp 5566 5588
imp 5589 89
imp 1572 1461
imp 1614 1544
imp 5592 89
imp 5593 89
imp 1503 5594
imp 5595 89
imp 5596 89
imp 1579 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 1577 5611
imp 5612 89
imp 5591 5613
imp 5614 89
+ 632 5
= 5616 442
= 112 0
imp 2165 5618
imp 4083 89
imp 999 5620
imp 5621 89
imp 5622 89
imp 2221 5623
imp 5624 89
imp 5625 89
imp 2197 5626
imp 5627 89
imp 5628 89
imp 2173 5629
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
imp 2171 5643
imp 5644 89
imp 5619 5645
imp 5646 89
= 2161 634
imp 5648 89
all 5649
imp 5650 89
imp 5651 191
= 902 586
imp 5653 89
all 5654
imp 5655 89
= 5142 794
imp 2197 5170
imp 5658 89
imp 5659 89
imp 5657 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5656 5674
imp 5675 89
imp 5652 5676
imp 5677 89
= 4834 634
imp 5679 89
all 5680
imp 5681 89
= 113 0
imp 5682 5683
= 902 844
imp 5685 89
all 5686
imp 5687 89
= 5142 1043
+ 593 127
* 59 5690
= 5691 17
imp 5692 89
imp 999 5693
imp 5694 89
imp 5695 89
imp 5167 5696
imp 5697 89
imp 5698 89
imp 4879 5699
imp 5700 89
imp 5701 89
imp 5689 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5688 5716
imp 5717 89
imp 5684 5718
imp 5719 89
imp 5678 5720
imp 5647 5721
imp 5617 5722
+ 634 17
= 5724 586
imp 1101 1461
imp 1184 1544
imp 5727 89
imp 5728 89
imp 1147 5729
imp 5730 89
imp 5731 89
imp 1110 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 1108 5746
imp 5747 89
imp 5726 5748
imp 5749 89
= 1097 844
imp 5751 89
all 5752
imp 5753 89
imp 5754 191
= 2161 593
imp 5756 89
all 5757
imp 5758 89
+ 1043 112
= 5760 894
= 633 4854
imp 5762 89
all 5763
imp 5764 89
+ 4859 127
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5765 5771
imp 5772 89
imp 5773 89
imp 4851 5774
imp 5775 89
imp 5776 89
imp 254 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 1618
imp 5786 89
imp 5787 89
imp 1147 5788
imp 5789 89
imp 5790 89
imp 5761 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5759 5805
imp 5806 89
imp 5755 5807
imp 5808 89
= 5193 844
imp 5810 89
all 5811
imp 5812 89
imp 5813 216
= 2161 938
imp 5815 89
all 5816
imp 5817 89
= 5760 1511
imp 5785 1692
imp 5820 89
imp 5821 89
imp 5238 5822
imp 5823 89
imp 5824 89
imp 5819 5825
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
imp 5836 89
all 5837
imp 5838 89
imp 5818 5839
imp 5840 89
imp 5814 5841
imp 5842 89
imp 5809 5843
imp 5750 5844
imp 5725 5845
all 5846
+ 844 17
= 5848 593
= 2475 938
imp 5850 89
all 5851
imp 5852 89
imp 5853 191
= 1097 761
imp 5855 89
all 5856
imp 5857 89
+ 1511 112
= 5859 1035
= 633 5213
imp 5861 89
all 5862
imp 5863 89
+ 5218 127
= 17 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
imp 5872 89
imp 5210 5873
imp 5874 89
imp 5875 89
imp 254 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 1618
imp 5885 89
imp 5886 89
imp 2523 5887
imp 5888 89
imp 5889 89
imp 5860 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5858 5904
imp 5905 89
imp 5854 5906
imp 5907 89
= 5329 938
imp 5909 89
all 5910
imp 5911 89
imp 5912 216
= 1097 903
imp 5914 89
all 5915
imp 5916 89
= 5859 1476
imp 5884 1692
imp 5919 89
imp 5920 89
imp 5374 5921
imp 5922 89
imp 5923 89
imp 5918 5924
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
imp 5935 89
all 5936
imp 5937 89
imp 5917 5938
imp 5939 89
imp 5913 5940
imp 5941 89
imp 5908 5942
imp 3685 5943
imp 5849 5944
all 5945
all 5946
= 1455 761
imp 3484 1461
imp 2637 1547
imp 5950 89
imp 5951 89
imp 3490 5952
imp 5953 89
imp 5954 89
all 5955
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
imp 3489 5966
imp 5967 89
imp 5949 5968
imp 5969 89
= 2589 632
imp 5971 89
all 5972
imp 5973 89
imp 5974 191
= 633 794
imp 5976 89
all 5977
imp 5978 89
= 1578 1156
imp 2637 1621
imp 5981 89
imp 5982 89
imp 5980 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5979 5997
imp 5998 89
imp 5975 5999
imp 6000 89
+ 1921 1
= 6002 632
imp 6003 89
all 6004
imp 6005 89
imp 6006 216
= 633 1043
imp 6008 89
all 6009
imp 6010 89
= 1578 1157
= 169 3421
imp 6013 89
all 6014
imp 6015 89
imp 6016 293
all 6017
all 6018
s 2610
* 6020 5
s 6021
= 902 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 442
= 17 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
imp 6035 89
imp 6019 6036
imp 6037 89
imp 6038 89
imp 254 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 1695
imp 6048 89
imp 6049 89
imp 6012 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6011 6064
imp 6065 89
imp 6007 6066
imp 6067 89
imp 6001 6068
imp 5970 6069
imp 5948 6070
all 6071
all 6072
all 6073
spec 1723 127 2276
spec 6074 112 6075
spec 5947 1 6076
spec 5847 17 6077
spec 5723 5 6078
mp 1908 6079 2276
mp 3285 6080 2276
mp 5615 6081 2276
mp 5590 2276 6082
intro 6083
gen 6084
mp 1910 5565 6085
intro 6086
dne 6087
mp 2031 2276 6088
intro 6089
imp 1648 191
imp 1685 1621
imp 6092 89
imp 6093 89
imp 1650 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 638 6108
imp 6109 89
imp 6091 6110
imp 6111 89
= 1 18
= 13 51
= 736 112
imp 6115 89
all 6116
imp 6117 89
imp 6118 1231
= 1771 586
imp 1820 1288
imp 6121 89
imp 6122 89
imp 1070 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 3196 6140
imp 6141 89
imp 6119 6142
imp 6143 89
imp 6118 1461
imp 1070 1823
imp 6146 89
imp 6147 89
imp 6120 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 3196 6162
imp 6163 89
imp 6145 6164
imp 6165 89
= 633 127
imp 6167 89
all 6168
imp 6169 89
imp 6170 3254
= 128 127
imp 6172 89
all 6173
imp 6174 89
= 1467 593
imp 1796 3264
imp 6177 89
imp 6178 89
imp 6176 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6175 6193
imp 6194 89
imp 6171 6195
imp 6196 89
imp 6170 191
imp 1796 2070
imp 6199 89
imp 6200 89
imp 6176 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6175 6215
imp 6216 89
imp 6198 6217
imp 6218 89
imp 6219 2433
imp 6197 6220
= 902 442
imp 6222 89
all 6223
imp 6224 89
imp 6225 1461
= 2167 442
imp 6227 89
all 6228
imp 6229 89
= 2172 761
imp 1503 2969
imp 6232 89
imp 6233 89
imp 6231 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
all 6246
imp 6247 89
imp 6230 6248
imp 6249 89
imp 6226 6250
imp 6251 89
imp 6225 191
imp 1503 2224
imp 6254 89
imp 6255 89
imp 6231 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6230 6270
imp 6271 89
imp 6253 6272
imp 6273 89
imp 6274 104
imp 6252 6275
all 6276
= 2161 112
imp 6278 89
all 6279
imp 6280 89
imp 6281 1461
= 113 586
imp 6283 89
all 6284
imp 6285 89
= 1771 794
imp 2197 1823
imp 6288 89
imp 6289 89
imp 6287 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6286 6304
imp 6305 89
imp 6282 6306
imp 6307 89
imp 6281 191
imp 2197 1848
imp 6310 89
imp 6311 89
imp 6287 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6286 6326
imp 6327 89
imp 6309 6328
imp 6329 89
imp 6330 104
imp 6308 6331
all 6332
all 6333
spec 1874 17 2276
spec 6334 17 6335
spec 6277 5 6336
spec 6221 51 6337
= 7 127
imp 6339 89
all 6340
imp 6341 89
imp 6342 3254
= 1467 127
imp 1258 3264
imp 6345 89
imp 6346 89
imp 6344 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 706 6361
imp 6362 89
imp 6343 6363
imp 6364 89
subst 6365 112 17 2276 2276
mp 6166 6338 6366
spec 1901 17 2276
mp 6144 6367 6368
subst 3253 5 51 6369 3527
= 309 51
imp 1642 191
imp 1572 6372
imp 2943 191
imp 2920 6374
all 6375
spec 1760 112 2276
spec 6376 168 6377
spec 6373 1 6378
= 7 632
imp 6380 89
all 6381
imp 6382 89
subst 4972 112 17 2276 4974
spec 92 168 2276
subst 6383 17 112 6384 6385
mp 1906 6379 6386
mp 1972 6387 2276
subst 2389 1 0 6388 2391
add0 51
law 6390
subst 6371 0 1 6389 6391
subst 6114 51 5 6370 6392
refl 8
law 6394
subst 6113 8 51 6393 6395
imp 6383 1231
= 1578 127
imp 1614 1288
imp 6399 89
imp 6400 89
imp 1258 6401
imp 6402 89
imp 6403 89
imp 6398 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 5551 6418
imp 6419 89
imp 6397 6420
imp 6421 89
= 376 193
refl 168
law 6424
subst 6423 17 112 6384 6425
spec 1901 168 2276
subst 6422 168 376 6426 6427
subst 6112 51 8 6396 6428
mp 2031 2276 6429
intro 6430
mp 5544 6090 6431
intro 6432
dne 6433
mp 2031 2276 6434
intro 6435
= 13 0
imp 2091 191
imp 1460 6438
spec 6376 17 6377
spec 6439 5 6440
mp 1765 6441 2276
mp 1844 6442 2276
subst 3253 5 0 6443 3527
= 2 0
= 113 376
imp 6446 89
all 6447
imp 6448 89
imp 706 2828
imp 1460 6450
= 2161 5
imp 6452 89
all 6453
imp 6454 89
imp 108 6455
imp 2920 6456
all 6457
spec 125 376 2276
spec 6458 17 6459
spec 6451 168 6460
mp 1765 6461 2276
spec 102 17 2276
mp 6449 6462 6463
mp 1906 6379 6464
mp 1972 6465 2276
subst 2389 1 0 6466 2391
add0 0
law 6468
subst 6445 0 1 6467 6469
subst 6437 0 5 6444 6470
subst 6113 8 0 6471 6395
= 1644 5
imp 6473 89
all 6474
imp 6475 89
imp 6476 890
= 8 634
imp 6478 89
all 6479
imp 6480 89
= 892 903
imp 1685 1008
imp 6483 89
imp 6484 89
imp 6482 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6481 6499
imp 6500 89
imp 6477 6501
imp 6502 89
imp 6476 6503
spec 1031 376 2276
spec 6504 168 6505
= 1644 6
imp 6507 89
all 6508
imp 6509 89
imp 2828 6510
spec 175 376 2276
spec 6511 17 6512
mp 1765 6513 2276
mp 1977 6506 6514
subst 6112 0 8 6472 6515
mp 2031 2276 6516
intro 6517
mp 5542 6436 6518
intro 6519
dne 6520
intro 6521
intro 6522
gen 6523
gen 6524
gen 6525
gen 6526
mp 2037 5541 6527
intro 6528
= 169 17
imp 6530 89
all 6531
imp 6532 89
imp 6533 1231
= 25 17
imp 6535 89
all 6536
imp 6537 89
= 1033 442
imp 1094 1288
imp 6540 89
imp 6541 89
imp 930 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6538 6559
imp 6560 89
imp 6534 6561
imp 6562 89
* 52 51
= 6564 1
+ 5 0
= 6566 5
+ 17 0
= 6568 17
= 1283 5
imp 6570 6144
imp 1341 6571
imp 1437 6572
imp 1437 6573
imp 6569 6574
+ 112 0
= 6576 112
imp 6170 1231
imp 1538 1288
imp 6579 89
imp 6580 89
imp 1796 6581
imp 6582 89
imp 6583 89
imp 6176 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6175 6598
imp 6599 89
imp 6578 6600
imp 6601 89
imp 1284 6602
imp 1341 6603
imp 2066 6604
imp 4447 6605
imp 6577 6606
all 6607
+ 127 0
= 6609 127
imp 6225 1231
imp 2221 1288
imp 6612 89
imp 6613 89
imp 1503 6614
imp 6615 89
imp 6616 89
imp 6231 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6230 6631
imp 6632 89
imp 6611 6633
imp 6634 89
imp 1284 6635
imp 1341 6636
imp 965 6637
imp 1258 6638
imp 6610 6639
all 6640
all 6641
= 2161 586
imp 6643 89
all 6644
imp 6645 89
imp 6646 1231
= 1104 586
imp 6648 89
all 6649
imp 6650 89
= 1109 794
imp 1184 1288
imp 6653 89
imp 6654 89
imp 2197 6655
imp 6656 89
imp 6657 89
imp 6652 6658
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
imp 6651 6672
imp 6673 89
imp 6647 6674
imp 6675 89
imp 1284 6676
imp 999 6677
imp 1094 6678
imp 930 6679
imp 6539 6680
all 6681
all 6682
all 6683
= 1097 593
imp 6685 89
all 6686
imp 6687 89
imp 6688 1102
= 2481 593
imp 6690 89
all 6691
imp 6692 89
= 2486 894
imp 2547 1190
imp 6695 89
imp 6696 89
imp 1147 6697
imp 6698 89
imp 6699 89
imp 6694 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6693 6714
imp 6715 89
imp 6689 6716
imp 6717 89
imp 1096 6718
imp 999 6719
imp 1820 6720
imp 1070 6721
imp 6120 6722
all 6723
all 6724
all 6725
all 6726
= 2475 586
imp 6728 89
all 6729
imp 6730 89
imp 6731 1102
= 1104 761
imp 6733 89
all 6734
imp 6735 89
= 1109 1035
imp 2523 1193
imp 6738 89
imp 6739 89
imp 6737 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6736 6754
imp 6755 89
imp 6732 6756
imp 6757 89
imp 1096 6758
imp 999 6759
imp 1094 6760
imp 1796 6761
imp 4737 6762
all 6763
all 6764
all 6765
all 6766
all 6767
spec 1225 5 2276
spec 6768 5 6769
spec 6727 51 6770
spec 6684 0 6771
spec 6642 1 6772
spec 6608 1 6773
spec 6575 51 6774
add0 5
law 6776
mp 6567 6775 6777
mp 843 6778 2276
mp 843 6779 2276
mp 308 6780 2276
* 5 51
* 6782 51
= 6783 1
spec 53 1 2276
= 6783 52
refl 6564
law 6787
subst 6786 52 1 6785 6788
subst 6784 52 1 6785 6789
mp 6565 6781 6790
mp 6563 2276 6791
intro 6792
gen 6793
mp 887 4403 6794
intro 6795
dne 6796
gen 6797
mp 1902 6529 6798
intro 6799
imp 4040 89
all 6801
spec 888 127 2276
= 127 112
= 442 127
= 69 193
imp 6806 89
all 6807
= 59 0
imp 6809 89
spec 198 59 2276
= 0 59
spec 2329 59 2330
= 309 148
imp 6814 89
all 6815
imp 6816 89
imp 322 6817
imp 567 6818
spec 329 5 2276
spec 6819 1 6820
spec 3862 5 3863
mp 1820 6822 2276
mp 318 6821 6823
mp 322 6824 3243
mp 326 6813 6825
= 1 69
subst 6827 59 0 2276 4470
mp 6812 6826 6828
intro 6829
mp 6810 6811 6830
= 586 442
* 586 193
* 442 193
= 6833 6834
* 593 193
= 6836 6833
= 593 586
imp 6837 6838
* 761 193
= 6840 221
= 761 5
imp 6841 6842
all 6843
spec 229 586 2276
spec 6844 442 6845
spec 6839 1 6846
* 593 1
* 586 1
= 6848 6849
* 593 426
= 6851 1
* 69 586
* 442 69
* 426 593
= 6855 1
= 127 1
* 426 586
= 6858 1
* 17 442
* 5 6860
* 586 426
= 1 6862
= 6862 1
* 5 17
* 442 6865
* 17 112
* 586 6867
= 6868 1
* 442 17
* 5 6870
* 586 112
* 17 6872
= 6873 70
* 1 586
= 6849 6875
spec 66 442 2276
spec 6876 17 6877
refl 6871
law 6879
subst 6874 6870 6860 6878 6880
* 5 442
* 6882 17
* 17 586
* 6884 1
* 17 6849
= 6885 6886
* 148 1
* 112 59
= 6888 6889
all 6890
spec 86 5 2276
spec 6891 442 6892
spec 6887 17 6893
* 442 5
* 6895 17
* 586 17
* 6897 112
* 1 112
= 6898 6899
spec 6876 5 6877
refl 6896
law 6902
subst 6900 6895 6882 6901 6903
= 1 6898
* 6897 1
* 586 70
= 6906 6907
* 593 5
* 6909 1
* 593 59
= 6910 6911
all 6912
spec 86 442 2276
spec 6913 5 6914
spec 6908 17 6915
subst 6905 6896 6866 6916 6903
subst 6869 6896 6883 6904 6917
subst 6869 6883 6871 6894 6918
subst 6869 6871 6861 6881 6919
= 6862 6849
= 331 6899
spec 66 17 2276
spec 6922 5 6923
refl 6854
law 6925
subst 6921 69 6865 6924 6926
subst 6864 6866 6861 6920 6927
subst 6863 6854 6861 6928 6926
* 6865 442
* 6867 1
* 17 331
= 6931 6932
spec 6891 17 6892
spec 6933 442 6934
= 6858 6875
refl 3892
law 6937
subst 6936 69 6865 6924 6938
subst 6859 6930 6861 6935 6939
subst 6859 6861 6854 6929 6940
= 1 6858
= 2161 1478
imp 6943 89
all 6944
imp 6945 89
+ 1483 586
= 17 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6946 6952
imp 6953 89
imp 6954 89
imp 1475 6955
imp 6956 89
imp 6957 89
imp 254 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
= 5690 761
imp 2593 3894
imp 2661 3901
imp 6969 89
imp 6970 89
imp 2637 6971
imp 6972 89
imp 6973 89
imp 2601 6974
imp 6975 89
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 2599 6988
imp 6989 89
imp 6968 6990
imp 6991 89
imp 3329 3959
imp 3361 3966
imp 6994 89
imp 6995 89
imp 2748 6996
imp 6997 89
imp 6998 89
imp 3337 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 3335 7013
imp 7014 89
imp 6993 7015
imp 7016 89
+ 761 442
= 7018 794
= 1097 1159
imp 7020 89
all 7021
imp 7022 89
+ 1164 593
= 17 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 7031 89
imp 1155 7032
imp 7033 89
imp 7034 89
imp 254 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
* 331 586
= 7044 127
imp 4040 7045
imp 6966 7046
imp 7043 7047
imp 7019 7048
imp 7017 7049
imp 4094 4048
imp 4127 4055
imp 7052 89
imp 7053 89
imp 3448 7054
imp 7055 89
imp 7056 89
imp 4103 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 4101 7071
imp 7072 89
imp 7051 7073
imp 7074 89
+ 794 586
= 7076 894
= 2475 1122
imp 7078 89
all 7079
imp 7080 89
+ 1127 761
= 17 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
imp 7089 89
imp 1118 7090
imp 7091 89
imp 7092 89
imp 254 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
= 4082 442
imp 3598 7102
imp 1184 7103
imp 7101 7104
imp 7077 7105
imp 7075 7106
all 7107
imp 4170 4095
imp 4238 4133
imp 7110 89
imp 7111 89
imp 4214 7112
imp 7113 89
imp 7114 89
imp 4178 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 4176 7129
imp 7130 89
imp 7109 7131
imp 7132 89
+ 894 593
= 7134 1035
imp 3624 1186
imp 2547 7136
imp 2523 7137
imp 7135 7138
imp 7133 7139
all 7140
all 7141
= 4271 1156
imp 7143 89
all 7144
imp 7145 89
= 794 0
imp 7146 7147
+ 1156 1
= 7149 1119
imp 7150 89
all 7151
imp 7152 89
+ 1111 112
= 7154 2488
= 633 4189
imp 7156 89
all 7157
imp 7158 89
+ 4194 127
= 17 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
imp 4186 7168
imp 7169 89
imp 7170 89
imp 254 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
* 59 1119
= 7180 17
imp 7181 89
imp 999 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 7187 89
imp 4317 7188
imp 7189 89
imp 7190 89
imp 7155 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7153 7205
imp 7206 89
imp 7148 7207
imp 7208 89
imp 999 3897
imp 2661 7210
imp 2637 7211
imp 2601 7212
imp 7209 7213
all 7214
all 7215
all 7216
+ 2496 1
= 7218 1119
imp 7219 89
all 7220
imp 7221 89
imp 7222 1102
+ 1119 1
= 7224 1148
imp 7225 89
all 7226
imp 7227 89
+ 2488 112
= 7229 2602
v n22
= 169 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 293
all 7236
all 7237
s 4179
* 7239 5
s 7240
= 902 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 442
= 17 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
imp 7254 89
imp 7238 7255
imp 7256 89
imp 7257 89
imp 254 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
= 633 4292
imp 7267 89
all 7268
imp 7269 89
+ 4297 127
= 17 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7270 7276
imp 7277 89
imp 7278 89
imp 4289 7279
imp 7280 89
imp 7281 89
imp 254 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 1190
imp 7291 89
imp 7292 89
imp 7266 7293
imp 7294 89
imp 7295 89
imp 7230 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7228 7310
imp 7311 89
imp 7223 7312
imp 7313 89
imp 3361 1443
imp 2748 7315
imp 3337 7316
imp 7314 7317
all 7318
all 7319
all 7320
all 7321
+ 2610 1
= 7323 586
imp 7324 89
all 7325
imp 7326 89
imp 7327 1102
= 1104 1111
imp 7329 89
all 7330
imp 7331 89
= 1109 2713
v n23
= 169 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 293
all 7339
all 7340
s 4282
* 7342 5
s 7343
= 902 7344
imp 7345 89
all 7346
imp 7347 89
* 1 7344
+ 7349 442
= 17 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7348 7355
imp 7356 89
imp 7357 89
imp 7341 7358
imp 7359 89
imp 7360 89
imp 254 7361
imp 7362 89
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
all 7367
imp 7368 89
imp 7369 1193
imp 7370 89
imp 7371 89
imp 7333 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
all 7384
imp 7385 89
imp 7332 7386
imp 7387 89
imp 7328 7388
imp 7389 89
= 1033 1148
imp 3448 1444
imp 7391 7392
imp 7390 7393
all 7394
all 7395
all 7396
all 7397
all 7398
spec 1453 761 2276
spec 7399 593 7400
spec 7322 442 7401
spec 7217 127 7402
spec 7142 112 7403
spec 7108 17 7404
spec 7050 5 7405
mp 6992 7406 2276
mp 6967 7407 2276
mp 6966 7408 2276
mp 1796 7409 2276
mp 965 7410 2276
subst 6942 3892 112 7411 6938
subst 6857 3892 6854 6941 7412
* 331 593
= 7414 127
imp 4040 7415
imp 6966 7416
imp 7043 7417
imp 7019 7418
imp 4079 7419
= 1185 442
imp 3598 7421
imp 1184 7422
imp 7101 7423
imp 7077 7424
imp 4157 7425
all 7426
imp 4170 7147
imp 4238 7185
imp 7429 89
imp 7430 89
imp 4214 7431
imp 7432 89
imp 7433 89
imp 4178 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 4176 7448
imp 7449 89
imp 7428 7450
imp 7451 89
imp 3624 3897
imp 2547 7453
imp 2523 7454
imp 7135 7455
imp 7452 7456
all 7457
all 7458
= 894 0
imp 7146 7460
* 59 1148
= 7462 17
imp 7463 89
imp 999 7464
imp 7465 89
imp 7466 89
imp 7179 7467
imp 7468 89
imp 7469 89
imp 4317 7470
imp 7471 89
imp 7472 89
imp 7155 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7153 7487
imp 7488 89
imp 7461 7489
imp 7490 89
imp 999 3962
imp 2661 7492
imp 2637 7493
imp 2601 7494
imp 7491 7495
all 7496
all 7497
all 7498
spec 7322 586 7401
spec 7499 127 7500
spec 7459 112 7501
spec 7427 17 7502
spec 7420 5 7503
mp 3990 7504 2276
mp 6967 7505 2276
mp 6966 7506 2276
mp 1796 7507 2276
mp 965 7508 2276
subst 6856 112 6854 7413 7509
* 5 6884
= 1 6855
* 6865 586
spec 6933 586 6934
* 1 593
= 6855 7515
refl 6853
law 7517
subst 7516 69 6865 6924 7518
subst 6856 7513 7511 7514 7519
subst 7512 6853 7511 7520 7518
* 586 6865
* 593 6867
= 7523 1
* 5 6897
* 593 112
* 17 7526
= 7527 70
= 6848 7515
spec 66 586 2276
spec 7529 17 7530
refl 7525
law 7532
subst 7528 6897 6884 7531 7533
* 5 586
* 7535 17
* 17 593
* 7537 1
* 17 6848
= 7538 7539
spec 6891 586 6892
spec 7540 17 7541
* 586 5
* 7543 17
* 593 17
* 7545 112
= 7546 6899
spec 7529 5 7530
refl 7544
law 7549
subst 7547 7543 7535 7548 7550
= 1 7546
* 7545 1
* 593 70
= 7553 7554
* 761 5
* 7556 1
* 761 59
= 7557 7558
all 7559
spec 86 586 2276
spec 7560 5 7561
spec 7555 17 7562
subst 7552 7544 7522 7563 7550
subst 7524 7544 7536 7551 7564
subst 7524 7536 7525 7542 7565
subst 7524 7525 7511 7534 7566
= 6851 6848
* 586 69
refl 7569
law 7570
subst 7568 69 6865 6924 7571
subst 6852 7522 7511 7567 7572
subst 6852 7511 6853 7521 7573
subst 6852 6853 6854 7510 7574
subst 6850 69 193 2276 7575
mp 6835 6847 7576
mp 6832 2276 7577
intro 7578
gen 7579
mp 6808 6831 7580
intro 7581
dne 7582
mp 6805 2276 7583
intro 7584
gen 7585
mp 3103 3104 7586
intro 7587
dne 7588
mp 6804 2276 7589
intro 7590
gen 7591
mp 6802 6803 7592
intro 7593
dne 7594
mp 5543 2276 7595
intro 7596
gen 7597
mp 6802 6803 7598
intro 7599
dne 7600
mp 37 2276 7601
intro 7602
gen 7603
mp 1769 5560 7604
intro 7605
dne 7606
mp 104 2276 7607
intro 7608
spec 6439 1 6440
mp 1765 7610 2276
mp 1869 7611 2276
subst 2389 1 0 7612 2391
subst 2433 0 1 7613 6443
mp 104 2276 7614
intro 7615
mp 5542 7609 7616
intro 7617
dne 7618
intro 7619
intro 7620
gen 7621
gen 7622
gen 7623
gen 7624
mp 1875 6800 7625
intro 7626
mp 1732 2276 2276
intro 7628
intro 7629
mp 1755 2276 7630
intro 7631
dne 7632
mp 1731 7633 2276
intro 7634
intro 7635
gen 7636
gen 7637
gen 7638
mp 1761 7627 7639
intro 7640
imp 1368 322
all 7642
imp 1726 7643
all 7644
imp 1341 322
all 7646
ind 1726
spec 1343 1 2276
mp 1341 7649 2276
subst 2389 1 51 7650 2391
spec 313 0 2276
subst 322 51 1 7651 7652
intro 7653
gen 7654
mp 7647 7648 7655
= 169 938
imp 7657 89
all 7658
imp 7659 89
imp 7660 293
all 7661
all 7662
* 1643 5
s 7664
= 736 7665
imp 7666 89
all 7667
imp 7668 89
* 1 7665
+ 7670 112
= 17 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7669 7676
imp 7677 89
imp 7678 89
imp 7663 7679
imp 7680 89
imp 7681 89
imp 254 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
= 5 381
imp 7691 89
imp 999 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7690 7697
spec 1412 5 2276
spec 7698 1 7699
mp 1368 7700 2276
subst 3253 5 1403 2276 3527
= 309 376
imp 7703 89
all 7704
imp 7705 89
= 309 632
imp 7707 89
all 7708
imp 7709 89
= 309 639
imp 7711 89
all 7712
imp 7713 89
imp 322 7714
imp 7710 7715
spec 329 168 2276
spec 7716 1 7717
spec 313 17 2276
mp 7706 7718 7719
imp 999 322
spec 7721 1 2276
mp 1402 7722 2276
mp 322 7720 7723
subst 322 1403 5 7702 7724
intro 7725
mp 1404 2276 2276
intro 7727
intro 7728
mp 1406 2276 7729
intro 7730
dne 7731
mp 1404 7726 7732
intro 7733
mp 1402 2276 2276
intro 7735
intro 7736
mp 1406 2276 7737
intro 7738
dne 7739
mp 1402 7734 7740
intro 7741
mp 1407 7742 2276
mp 318 2276 7743
intro 7744
gen 7745
mp 1409 7701 7746
intro 7747
dne 7748
intro 7749
gen 7750
intro 7751
gen 7752
mp 7645 7656 7753
mp 1727 7641 7754
intro 7755
imp 5682 4934
imp 5167 4947
imp 7758 89
imp 7759 89
imp 4879 7760
imp 7761 89
imp 7762 89
imp 5689 7763
imp 7764 89
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 5688 7777
imp 7778 89
imp 7757 7779
imp 7780 89
+ 112 17
= 7782 0
imp 5813 7783
+ 593 586
* 59 7785
= 7786 17
imp 7787 89
imp 999 7788
imp 7789 89
imp 7790 89
imp 5785 7791
imp 7792 89
imp 7793 89
imp 5238 7794
imp 7795 89
imp 7796 89
imp 5819 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 5818 7811
imp 7812 89
imp 7784 7813
imp 7814 89
imp 5912 4620
+ 761 593
* 59 7817
= 7818 17
imp 7819 89
imp 999 7820
imp 7821 89
imp 7822 89
imp 5884 7823
imp 7824 89
imp 7825 89
imp 5374 7826
imp 7827 89
imp 7828 89
imp 5918 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 5917 7843
imp 7844 89
imp 7816 7845
imp 7846 89
* 634 1
* 973 7848
* 7849 892
* 938 17
= 7850 7851
* 903 112
s 7853
+ 7854 1
= 7855 5448
imp 7856 89
all 7857
imp 7858 89
+ 5453 7853
= 17 7860
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 7859 7865
imp 7866 89
imp 7867 89
imp 5446 7868
imp 7869 89
imp 7870 89
imp 254 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
* 1043 127
s 7880
+ 7881 1
= 7882 1923
imp 7883 89
all 7884
imp 7885 89
+ 1928 7880
= 17 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
imp 7894 89
imp 1920 7895
imp 7896 89
imp 7897 89
imp 254 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
* 1511 442
s 7907
+ 7908 1
= 7909 1589
imp 7910 89
all 7911
imp 7912 89
+ 1594 7907
= 17 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7913 7919
imp 7920 89
imp 7921 89
imp 1586 7922
imp 7923 89
imp 7924 89
imp 254 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
all 7931
imp 7932 89
+ 844 634
= 7934 938
+ 938 844
= 7936 903
* 1476 586
s 7938
+ 7939 1
= 7940 1660
imp 7941 89
all 7942
imp 7943 89
+ 1665 7938
= 17 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7944 7950
imp 7951 89
imp 7952 89
imp 1657 7953
imp 7954 89
imp 7955 89
imp 254 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
= 736 1923
imp 7965 89
all 7966
imp 7967 89
+ 1928 112
= 17 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
imp 7976 89
imp 1920 7977
imp 7978 89
imp 7979 89
imp 254 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
* 7851 1
* 7989 1686
= 7990 7853
= 6002 903
imp 7992 89
all 7993
imp 7994 89
= 1686 0
imp 7995 7996
= 2475 1043
imp 7998 89
all 7999
imp 8000 89
+ 1476 112
= 8002 1157
= 633 5349
imp 8004 89
all 8005
imp 8006 89
+ 5354 127
= 17 8008
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 8007 8013
imp 8014 89
imp 8015 89
imp 5346 8016
imp 8017 89
imp 8018 89
imp 254 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
+ 794 761
* 59 8028
= 8029 17
imp 8030 89
imp 999 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
imp 8036 89
imp 6047 8037
imp 8038 89
imp 8039 89
imp 8003 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8001 8054
imp 8055 89
imp 7997 8056
imp 8057 89
imp 7991 8058
imp 7988 8059
imp 7933 8060
imp 7964 8061
imp 7937 8062
+ 903 938
= 8064 1043
* 1157 593
s 8066
+ 8067 1
= 8068 4854
imp 8069 89
all 8070
imp 8071 89
+ 4859 8066
= 17 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8072 8078
imp 8079 89
imp 8080 89
imp 4851 8081
imp 8082 89
imp 8083 89
imp 254 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
= 736 1589
imp 8093 89
all 8094
imp 8095 89
+ 1594 112
= 17 8097
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 8096 8102
imp 8103 89
imp 8104 89
imp 1586 8105
imp 8106 89
imp 8107 89
imp 254 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
= 4942 7880
+ 1587 1
= 8118 1043
imp 8119 89
all 8120
imp 8121 89
= 4941 0
imp 8122 8123
= 2589 1511
imp 8125 89
all 8126
imp 8127 89
+ 1157 112
= 8129 1120
= 169 4187
imp 8131 89
all 8132
imp 8133 89
imp 8134 293
all 8135
all 8136
s 2721
* 8138 5
s 8139
= 902 8140
imp 8141 89
all 8142
imp 8143 89
* 1 8140
+ 8145 442
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8144 8151
imp 8152 89
imp 8153 89
imp 8137 8154
imp 8155 89
imp 8156 89
imp 254 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
= 633 6022
imp 8166 89
all 8167
imp 8168 89
+ 6027 127
= 17 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8169 8175
imp 8176 89
imp 8177 89
imp 6019 8178
imp 8179 89
imp 8180 89
imp 254 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
+ 894 794
* 59 8190
= 8191 17
imp 8192 89
imp 999 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8198 89
imp 8165 8199
imp 8200 89
imp 8201 89
imp 8130 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8128 8216
imp 8217 89
imp 8124 8218
imp 8219 89
imp 8117 8220
imp 8116 8221
imp 5167 8222
imp 8092 8223
imp 8065 8224
all 8225
+ 1043 903
= 8227 1511
= 736 1660
imp 8229 89
all 8230
imp 8231 89
+ 1665 112
= 17 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8232 8238
imp 8239 89
imp 8240 89
imp 1657 8241
imp 8242 89
imp 8243 89
imp 254 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
+ 1658 1
= 8253 1511
imp 8254 89
all 8255
imp 8256 89
= 7785 0
imp 8257 8258
= 2702 1476
imp 8260 89
all 8261
imp 8262 89
+ 1120 112
= 8264 2496
= 169 4290
imp 8266 89
all 8267
imp 8268 89
imp 8269 293
all 8270
all 8271
s 3421
* 8273 5
s 8274
= 902 8275
imp 8276 89
all 8277
imp 8278 89
* 1 8275
+ 8280 442
= 17 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8279 8286
imp 8287 89
imp 8288 89
imp 8272 8289
imp 8290 89
imp 8291 89
imp 254 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
= 633 8140
imp 8301 89
all 8302
imp 8303 89
+ 8145 127
= 17 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8304 8310
imp 8311 89
imp 8312 89
imp 8137 8313
imp 8314 89
imp 8315 89
imp 254 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
all 8322
imp 8323 89
+ 1035 894
* 59 8325
= 8326 17
imp 8327 89
imp 999 8328
imp 8329 89
imp 8330 89
imp 8324 8331
imp 8332 89
imp 8333 89
imp 8300 8334
imp 8335 89
imp 8336 89
imp 8265 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8263 8351
imp 8352 89
imp 8259 8353
imp 8354 89
imp 7787 8355
imp 8252 8356
imp 5785 8357
imp 5238 8358
imp 8228 8359
all 8360
all 8361
+ 4852 1
= 8363 1476
imp 8364 89
all 8365
imp 8366 89
= 7817 0
imp 8367 8368
= 3402 1157
imp 8370 89
all 8371
imp 8372 89
+ 2496 112
= 8374 2610
= 169 7239
imp 8376 89
all 8377
imp 8378 89
imp 8379 293
all 8380
all 8381
s 4187
* 8383 5
s 8384
= 902 8385
imp 8386 89
all 8387
imp 8388 89
* 1 8385
+ 8390 442
= 17 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8389 8396
imp 8397 89
imp 8398 89
imp 8382 8399
imp 8400 89
imp 8401 89
imp 254 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
= 633 8275
imp 8411 89
all 8412
imp 8413 89
+ 8280 127
= 17 8415
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 8414 8420
imp 8421 89
imp 8422 89
imp 8272 8423
imp 8424 89
imp 8425 89
imp 254 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
+ 1156 1035
* 59 8435
= 8436 17
imp 8437 89
imp 999 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
imp 8443 89
imp 8410 8444
imp 8445 89
imp 8446 89
imp 8375 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 8373 8461
imp 8462 89
imp 8369 8463
imp 8464 89
imp 7819 8465
imp 999 8466
imp 5884 8467
imp 5374 8468
imp 5918 8469
all 8470
all 8471
all 8472
+ 5211 1
= 8474 1157
imp 8475 89
all 8476
imp 8477 89
imp 8478 1102
= 4166 1120
imp 8480 89
all 8481
imp 8482 89
+ 2610 112
= 8484 2721
= 169 7342
imp 8486 89
all 8487
imp 8488 89
imp 8489 293
all 8490
all 8491
s 4290
* 8493 5
s 8494
= 902 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 442
= 17 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
imp 8508 89
imp 8492 8509
imp 8510 89
imp 8511 89
imp 254 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
= 633 8385
imp 8521 89
all 8522
imp 8523 89
+ 8390 127
= 17 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8524 8530
imp 8531 89
imp 8532 89
imp 8382 8533
imp 8534 89
imp 8535 89
imp 254 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 1190
imp 8545 89
imp 8546 89
imp 8520 8547
imp 8548 89
imp 8549 89
imp 8485 8550
imp 8551 89
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 8483 8564
imp 8565 89
imp 8479 8566
imp 8567 89
imp 1096 8568
imp 999 8569
imp 8027 8570
imp 6047 8571
imp 8003 8572
all 8573
all 8574
all 8575
all 8576
= 1033 1120
+ 5347 1
= 8579 586
imp 8580 89
all 8581
imp 8582 89
imp 8583 1102
= 1104 2496
imp 8585 89
all 8586
imp 8587 89
= 1109 3421
s 7231
= 169 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 293
all 8595
all 8596
s 7239
* 8598 5
s 8599
= 902 8600
imp 8601 89
all 8602
imp 8603 89
* 1 8600
+ 8605 442
= 17 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8604 8611
imp 8612 89
imp 8613 89
imp 8597 8614
imp 8615 89
imp 8616 89
imp 254 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 1193
imp 8626 89
imp 8627 89
imp 8589 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8588 8642
imp 8643 89
imp 8584 8644
imp 8645 89
imp 1096 8646
imp 999 8647
imp 1094 8648
imp 8165 8649
imp 8578 8650
all 8651
all 8652
all 8653
all 8654
all 8655
spec 1225 938 2276
spec 8656 844 8657
spec 8577 892 8658
spec 8473 634 8659
spec 8362 7851 8660
spec 8226 973 8661
spec 8063 7848 8662
= 7936 1
+ 844 442
s 8665
+ 938 586
s 8667
= 8668 193
refl 8666
law 8670
subst 8669 8665 593 2276 8671
+ 442 586
+ 51 8673
+ 51 8674
= 1 8668
= 8668 1
+ 8674 51
+ 586 593
+ 51 8679
+ 8680 51
= 8681 1
+ 8673 51
+ 51 8683
+ 8679 51
+ 51 8685
= 8686 309
= 8685 1
+ 51 586
+ 442 8689
+ 586 309
+ 51 1104
= 8691 8692
+ 593 8
+ 5 2481
= 8694 8695
all 8696
spec 34 442 2276
spec 8697 51 8698
spec 8693 586 8699
+ 586 51
+ 442 8701
+ 593 51
+ 586 8703
= 8704 1104
+ 1 593
= 2481 8706
spec 15 586 2276
spec 8707 51 8708
refl 8702
law 8710
subst 8705 8701 8689 8709 8711
+ 8679 1
+ 586 2481
= 8713 8714
+ 593 5
+ 8716 1
= 8717 8694
all 8718
spec 23 442 2276
spec 8719 586 8720
spec 8715 51 8721
subst 8688 8702 8690 8712 8722
subst 8688 8690 8674 8700 8723
refl 8684
law 8725
subst 8687 8683 8674 8724 8726
+ 8680 1
+ 51 8713
= 8728 8729
+ 51 5
+ 8731 1
+ 51 8
= 8732 8733
all 8734
spec 23 51 2276
spec 8735 8673 8736
spec 8730 51 8737
subst 8682 8684 8675 8727 8738
s 8674
= 1 8681
+ 8674 0
s 8742
+ 8680 0
s 8744
= 8745 193
add0 8674
law 8747
refl 8743
law 8749
subst 8746 8742 8674 8748 8750
addS 8674 0
law 8752
subst 8682 8743 8740 8751 8753
refl 8678
law 8755
subst 8741 8678 8740 8754 8756
= 8667 1
+ 8689 442
+ 51 593
+ 8760 586
= 8761 1
+ 51 4941
+ 51 7785
= 8764 309
spec 8707 442 8708
refl 8763
law 8767
subst 8765 4941 8673 8766 8768
+ 8760 1
+ 51 2481
= 8770 8771
spec 8735 586 8736
spec 8772 442 8773
subst 8762 8763 8674 8769 8774
+ 1 586
= 8667 8776
= 938 1
= 1 8703
= 8703 1
+ 586 0
s 8781
+ 593 0
s 8783
= 8784 193
add0 586
law 8786
refl 8782
law 8788
subst 8785 8781 586 8787 8789
addS 586 0
law 8791
subst 8780 8782 844 8790 8792
refl 8701
law 8794
subst 8779 8701 844 8793 8795
subst 8778 8701 8689 8709 8796
refl 8665
law 8798
subst 8777 844 8689 8797 8799
subst 8758 8759 8674 8775 8800
subst 8669 8665 8674 8801 8671
subst 8677 8740 8678 8757 8802
subst 8677 8678 8675 8739 8803
subst 8676 8666 8675 8804 8671
+ 51 442
+ 8689 8806
+ 8760 8689
= 8808 1
+ 586 8806
+ 51 8810
+ 593 8689
+ 51 8812
= 8813 309
= 8812 1
+ 593 309
= 8816 8771
+ 761 8
+ 5 2595
= 8818 8819
all 8820
spec 34 586 2276
spec 8821 51 8822
spec 8817 442 8823
subst 8815 8763 8674 8769 8824
refl 8811
law 8826
subst 8814 8810 8674 8825 8827
spec 8772 8806 8773
subst 8809 8811 8675 8828 8829
+ 8689 634
+ 8760 844
= 8832 8770
= 844 1
+ 442 51
= 1104 8776
spec 15 442 2276
spec 8836 51 8837
= 1 8701
= 8701 1
+ 442 0
s 8841
= 8782 193
add0 442
law 8844
refl 8842
law 8846
subst 8843 8841 442 8845 8847
addS 442 0
law 8849
subst 8840 8842 634 8848 8850
refl 8835
law 8852
subst 8839 8835 634 8851 8853
subst 8834 8835 8806 8838 8854
refl 8831
law 8856
subst 8833 634 8806 8855 8857
+ 1 844
= 7936 8859
refl 7934
law 8861
subst 8860 844 8689 8797 8862
subst 8664 8831 8807 8858 8863
subst 8664 8807 8675 8830 8864
subst 8664 8675 8666 8805 8865
subst 8664 8666 938 8672 8866
mp 7935 8663 8867
= 736 1478
imp 8869 89
all 8870
imp 8871 89
+ 1483 112
= 17 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8872 8878
imp 8879 89
imp 8880 89
imp 1475 8881
imp 8882 89
imp 8883 89
imp 254 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
* 1476 112
s 8893
+ 8894 1
= 8895 1660
imp 8896 89
all 8897
imp 8898 89
+ 1665 8893
= 17 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 89
imp 1657 8908
imp 8909 89
imp 8910 89
imp 254 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8892 8919
spec 884 593 2276
spec 8920 17 8921
mp 1796 8922 2276
mp 7933 8868 8923
* 1511 112
s 8925
+ 8926 1
= 8927 1589
imp 8928 89
all 8929
imp 8930 89
+ 1594 8925
= 17 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8931 8937
imp 8938 89
imp 8939 89
imp 1586 8940
imp 8941 89
imp 8942 89
imp 254 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 3624 8951
spec 884 586 2276
spec 8952 5 8953
mp 1820 8954 2276
mp 7906 8924 8955
* 1043 112
s 8957
+ 8958 1
= 8959 1923
imp 8960 89
all 8961
imp 8962 89
+ 1928 8957
= 17 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8963 8969
imp 8970 89
imp 8971 89
imp 1920 8972
imp 8973 89
imp 8974 89
imp 254 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 3598 8983
spec 884 442 2276
spec 8984 1 8985
mp 4040 8986 2276
mp 7879 8956 8987
* 7851 973
* 8989 1686
= 8990 1
* 5 7848
* 8992 127
* 844 8993
* 973 1
* 8995 112
* 634 8996
+ 8994 8997
* 17 973
* 8999 442
* 938 9000
* 7851 5
* 9002 127
* 844 9003
+ 9001 9004
= 9005 1
* 844 17
* 634 17
+ 9007 9008
* 938 112
* 844 112
+ 9010 9011
* 193 112
= 9012 9013
= 1 761
= 1 8667
subst 9016 8665 593 2276 8799
refl 593
law 9018
subst 9015 593 8665 9017 9019
= 9012 1
+ 6860 6884
+ 17 9022
+ 17 9023
* 8666 17
* 8668 112
= 1 9026
= 9026 1
* 8675 17
+ 51 8680
* 9030 112
= 9031 1
* 8674 17
+ 3138 9033
* 8680 112
+ 3105 9035
= 9036 1
+ 17 9033
+ 112 9035
= 9039 113
= 9035 1
* 8673 17
+ 3138 9042
* 8679 112
+ 3105 9044
= 9045 1
+ 17 9042
+ 112 9044
= 9048 113
= 9044 1
+ 6870 6897
+ 6872 7526
= 9052 1
+ 6860 6897
* 112 586
+ 9055 7526
+ 9055 1
= 9056 9057
refl 9054
law 9059
subst 9058 6897 6884 7531 9060
+ 1 7526
= 9052 9062
refl 9051
law 9064
subst 9063 6870 6860 6878 9065
subst 9053 9054 9022 9061 9066
* 8679 1
+ 6849 6848
= 9068 9069
* 8716 1
+ 6848 59
= 9071 9072
all 9073
spec 80 442 2276
spec 9074 586 9075
spec 9070 17 9076
subst 9050 9051 9022 9067 9077
refl 9047
law 9079
subst 9049 9042 9022 9078 9080
+ 1 9044
= 9045 9082
refl 9043
law 9084
subst 9083 3138 17 3148 9085
subst 9046 9047 9023 9081 9086
* 8680 1
+ 55 9068
= 9088 9089
* 8731 1
+ 55 59
= 9091 9092
all 9093
spec 80 51 2276
spec 9094 8673 9095
spec 9090 17 9096
subst 9041 9043 9023 9087 9097
refl 9038
law 9099
subst 9040 9033 9023 9098 9100
+ 1 9035
= 9036 9102
refl 9034
law 9104
subst 9103 3138 17 3148 9105
subst 9037 9038 9024 9101 9106
* 9030 1
+ 55 9088
= 9108 9109
spec 9094 8674 9095
spec 9110 17 9111
subst 9032 9034 9024 9107 9112
= 9026 6899
refl 9025
law 9115
subst 9114 8666 8675 8804 9116
subst 9028 9029 9024 9113 9117
subst 9027 9025 9024 9118 9116
+ 17 6884
+ 17 6860
+ 9120 9121
* 112 593
+ 112 9123
+ 112 9055
+ 9124 9125
= 9126 1
+ 6884 9121
+ 17 9128
+ 9123 9125
+ 112 9130
= 9131 113
= 9130 1
+ 6884 6860
+ 17 9134
+ 9123 9055
+ 112 9136
= 9137 113
+ 9123 1
+ 1 9123
= 9139 9140
spec 15 6884 2276
spec 9141 6860 9142
refl 9135
law 9144
subst 9138 9134 9022 9143 9145
+ 9123 113
+ 112 9139
= 9147 9148
* 127 761
+ 9150 8
+ 9150 1
+ 5 9152
= 9151 9153
all 9154
spec 34 6884 2276
spec 9155 17 9156
spec 9149 6860 9157
subst 9133 9135 9023 9146 9158
refl 9129
law 9160
subst 9132 9128 9023 9159 9161
+ 9124 1
= 9163 9148
+ 127 5
+ 9165 1
+ 127 8
= 9166 9167
all 9168
spec 23 17 2276
spec 9169 6884 9170
spec 9164 9121 9171
subst 9127 9129 9024 9162 9172
+ 9120 9008
+ 9124 9011
= 9175 9163
= 9011 1
* 8806 17
* 8689 112
= 9179 1
+ 3138 6870
+ 3105 6872
= 9182 1
+ 17 6870
+ 112 6872
= 9185 113
refl 9184
law 9187
subst 9186 6870 6860 6878 9188
+ 1 6872
= 9182 9190
refl 9181
law 9192
subst 9191 3138 17 3148 9193
subst 9183 9184 9121 9189 9194
* 8689 1
+ 55 6849
= 9196 9197
spec 9094 442 9095
spec 9198 17 9199
subst 9180 9181 9121 9195 9200
= 9011 6899
refl 9008
law 9203
subst 9202 634 8806 8855 9204
subst 9177 9178 9121 9201 9205
refl 9174
law 9207
subst 9176 9008 9121 9206 9208
+ 1 9011
= 9012 9210
= 9010 1
* 8689 17
* 8760 112
= 9214 1
+ 3138 6897
+ 3105 7526
= 9217 1
+ 17 6897
+ 112 7526
= 9220 113
refl 9219
law 9222
subst 9221 6897 6884 7531 9223
= 9217 9062
refl 9216
law 9226
subst 9225 3138 17 3148 9227
subst 9218 9219 9120 9224 9228
* 8760 1
+ 55 6848
= 9230 9231
spec 9094 586 9095
spec 9232 17 9233
subst 9215 9216 9120 9229 9234
= 9010 6899
refl 9007
law 9237
subst 9236 844 8689 8797 9238
subst 9212 9213 9120 9235 9239
refl 9009
law 9241
subst 9211 9007 9120 9240 9242
subst 9021 9174 9122 9209 9243
subst 9021 9122 9024 9173 9244
subst 9021 9024 9025 9119 9245
subst 9014 8665 593 9020 9246
* 938 1
+ 9248 9004
= 9249 9012
= 1 9000
+ 586 634
= 9252 593
imp 2479 1102
imp 2523 6697
imp 9255 89
imp 9256 89
imp 2487 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 2485 9271
imp 9272 89
imp 9254 9273
imp 9274 89
+ 593 844
= 9276 761
imp 7988 3953
imp 1796 9278
imp 6966 9279
imp 9277 9280
imp 6992 9281
+ 761 938
= 9283 794
imp 8116 4041
imp 2221 9285
imp 7043 9286
imp 9284 9287
imp 7017 9288
all 9289
+ 794 903
= 9291 894
imp 8252 4083
imp 1184 9293
imp 1147 9294
imp 9292 9295
imp 7075 9296
all 9297
all 9298
imp 2547 4158
imp 2523 9300
imp 2487 9301
imp 7133 9302
all 9303
all 9304
all 9305
imp 7146 1102
imp 7179 1190
imp 9308 89
imp 9309 89
imp 4317 9310
imp 9311 89
imp 9312 89
imp 7155 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 7153 9327
imp 9328 89
imp 9307 9329
imp 9330 89
imp 2661 1443
imp 2637 9332
imp 2601 9333
imp 9331 9334
all 9335
all 9336
all 9337
all 9338
= 7218 586
imp 9340 89
all 9341
imp 9342 89
imp 9343 1102
= 1104 1148
imp 9345 89
all 9346
imp 9347 89
= 1109 2602
imp 7266 1193
imp 9350 89
imp 9351 89
imp 9349 9352
imp 9353 89
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9348 9366
imp 9367 89
imp 9344 9368
imp 9369 89
= 1033 1119
imp 2748 1444
imp 9371 9372
imp 9370 9373
all 9374
all 9375
all 9376
all 9377
all 9378
spec 1453 593 2276
spec 9379 586 9380
spec 9339 127 9381
spec 9306 634 9382
spec 9299 17 9383
spec 9290 5 9384
spec 9282 7848 9385
mp 9275 9386 2276
= 9276 1
subst 9016 8665 8674 8801 8799
= 9276 2481
refl 9252
law 9391
subst 9390 634 8806 8855 9392
subst 9388 8810 8674 8825 9393
subst 9388 8674 8665 9389 9394
subst 9388 8665 593 2276 9395
mp 9253 9387 9396
mp 1796 9397 2276
mp 1820 9398 2276
mp 7879 9399 8987
refl 8993
law 9401
subst 9251 8993 17 9400 9402
* 844 1
+ 9010 9404
= 9405 9012
= 1 9003
= 8665 593
imp 5853 5618
imp 5884 5623
imp 9410 89
imp 9411 89
imp 2523 9412
imp 9413 89
imp 9414 89
imp 5860 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 5858 9429
imp 9430 89
imp 9409 9431
imp 9432 89
= 2589 903
imp 9434 89
all 9435
imp 9436 89
imp 9437 1102
= 2475 794
imp 9439 89
all 9440
imp 9441 89
= 8002 1156
imp 8027 1190
imp 9444 89
imp 9445 89
imp 2637 9446
imp 9447 89
imp 9448 89
imp 9443 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9442 9463
imp 9464 89
imp 9438 9465
imp 9466 89
= 8667 761
* 7989 127
= 9469 112
imp 3598 9470
imp 7933 9471
imp 6966 9472
imp 9468 9473
imp 9467 9474
= 2702 1043
imp 9476 89
all 9477
imp 9478 89
imp 9479 3894
= 2589 894
imp 9481 89
all 9482
imp 9483 89
= 8129 1119
imp 8189 3901
imp 9486 89
imp 9487 89
imp 2748 9488
imp 9489 89
imp 9490 89
imp 9485 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9484 9505
imp 9506 89
imp 9480 9507
imp 9508 89
+ 903 593
= 9510 794
= 1539 127
imp 3624 9512
imp 5167 9513
imp 7043 9514
imp 9511 9515
imp 9509 9516
all 9517
= 3402 1511
imp 9519 89
all 9520
imp 9521 89
imp 9522 3959
= 2702 1035
imp 9524 89
all 9525
imp 9526 89
= 8264 1148
imp 8324 3966
imp 9529 89
imp 9530 89
imp 3448 9531
imp 9532 89
imp 9533 89
imp 9528 9534
imp 9535 89
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 9527 9548
imp 9549 89
imp 9523 9550
imp 9551 89
+ 1043 761
= 9553 894
imp 8892 3257
imp 5785 9555
imp 1147 9556
imp 9554 9557
imp 9552 9558
all 9559
all 9560
= 4166 1476
imp 9562 89
all 9563
imp 9564 89
imp 9565 4048
= 3402 1156
imp 9567 89
all 9568
imp 9569 89
= 8374 1111
imp 8434 4055
imp 9572 89
imp 9573 89
imp 4214 9574
imp 9575 89
imp 9576 89
imp 9571 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
all 9589
imp 9590 89
imp 9570 9591
imp 9592 89
imp 9566 9593
imp 9594 89
imp 999 4083
imp 5884 9596
imp 2523 9597
imp 5860 9598
imp 9595 9599
all 9600
all 9601
all 9602
= 4271 1157
imp 9604 89
all 9605
imp 9606 89
imp 9607 1102
= 4166 1119
imp 9609 89
all 9610
imp 9611 89
= 8484 2488
imp 4317 8547
imp 9614 89
imp 9615 89
imp 9613 9616
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9612 9630
imp 9631 89
imp 9608 9632
imp 9633 89
imp 8027 1443
imp 2637 9635
imp 9443 9636
imp 9634 9637
all 9638
all 9639
all 9640
all 9641
spec 9379 844 9380
spec 9642 112 9643
spec 9603 442 9644
spec 9561 17 9645
spec 9518 973 9646
spec 9475 1 9647
mp 9433 9648 2276
mp 9408 9649 2276
mp 1796 9650 2276
mp 7906 9651 8955
mp 4040 9652 2276
refl 8996
law 9654
subst 9407 8996 17 9653 9655
subst 9406 17 8996 9656 9242
subst 9250 17 8993 9403 9657
subst 9006 9009 7851 9247 9658
* 1 3154
* 112 442
* 5 9661
* 1 9662
* 442 586
* 112 9664
* 5 9665
* 1 9666
* 5 9055
* 1 9668
* 5 127
* 1 9670
* 127 442
* 5 9672
* 1 9673
* 127 9664
* 5 9675
* 1 9676
* 127 586
* 5 9678
* 1 9679
+ 9677 9680
+ 9674 9681
+ 9671 9682
+ 9669 9683
+ 9667 9684
+ 9663 9685
+ 9660 9686
= 1 9005
+ 9667 9669
+ 9663 9689
+ 9660 9690
+ 9683 9691
* 17 9664
* 5 9693
* 586 593
* 442 9695
* 17 9696
* 5 9697
* 442 593
* 17 9699
* 5 9700
+ 9698 9701
+ 9694 9702
+ 6861 9703
* 5 3164
* 17 9678
* 5 9706
* 127 9695
* 17 9708
* 5 9709
* 127 593
* 17 9711
* 5 9712
+ 9710 9713
+ 9707 9714
+ 9705 9715
+ 9704 9716
= 9717 1
+ 9669 9682
+ 9667 9719
+ 9663 9720
+ 9660 9721
+ 9671 9722
+ 9713 9703
+ 9710 9724
+ 9707 9725
+ 9705 9726
+ 6861 9727
= 9728 1
+ 9671 9721
+ 9660 9730
+ 6861 9726
+ 9705 9732
+ 9705 1
= 9733 9734
= 9732 1
+ 9671 9720
+ 9663 9737
+ 6861 9725
+ 9707 9739
+ 9707 1
= 9740 9741
= 9739 1
+ 9671 9719
+ 9667 9744
+ 6861 9724
+ 9710 9746
+ 9710 1
= 9747 9748
+ 9713 1
+ 6861 9750
+ 6861 1
+ 9713 9752
= 9751 9753
* 17 9055
+ 9755 8
+ 9755 1
+ 5 9757
= 9756 9758
all 9759
spec 34 9671 2276
spec 9760 9669 9761
spec 9754 9682 9762
refl 9745
law 9764
subst 9749 9744 9684 9763 9765
+ 6861 9748
+ 9710 9752
= 9767 9768
spec 9760 9667 9761
spec 9769 9719 9770
subst 9743 9745 9685 9766 9771
refl 9738
law 9773
subst 9742 9737 9685 9772 9774
+ 6861 9741
+ 9707 9752
= 9776 9777
spec 9760 9663 9761
spec 9778 9720 9779
subst 9736 9738 9686 9775 9780
refl 9731
law 9782
subst 9735 9730 9686 9781 9783
+ 6861 9734
+ 9705 9752
= 9785 9786
spec 9760 9660 9761
spec 9787 9721 9788
subst 9729 9731 9687 9784 9789
+ 9682 9691
+ 9671 9791
+ 9703 9716
+ 6861 9793
= 9794 9752
= 9793 1
+ 9669 9681
+ 9667 9797
+ 9663 9798
+ 9660 9799
+ 9674 9800
+ 9713 9702
+ 9710 9802
+ 9707 9803
+ 9705 9804
+ 9694 9805
= 9806 1
+ 9674 9799
+ 9660 9808
+ 9694 9804
+ 9705 9810
= 9811 9734
= 9810 1
+ 9674 9798
+ 9663 9814
+ 9694 9803
+ 9707 9816
= 9817 9741
= 9816 1
+ 9674 9797
+ 9667 9820
+ 9694 9802
+ 9710 9822
= 9823 9748
+ 9694 9750
+ 9694 1
+ 9713 9826
= 9825 9827
* 112 9695
* 17 9829
+ 9830 8
+ 9830 1
+ 5 9832
= 9831 9833
all 9834
spec 34 9674 2276
spec 9835 9669 9836
spec 9828 9681 9837
refl 9821
law 9839
subst 9824 9820 9719 9838 9840
+ 9694 9748
+ 9710 9826
= 9842 9843
spec 9835 9667 9836
spec 9844 9797 9845
subst 9819 9821 9720 9841 9846
refl 9815
law 9848
subst 9818 9814 9720 9847 9849
+ 9694 9741
+ 9707 9826
= 9851 9852
spec 9835 9663 9836
spec 9853 9798 9854
subst 9813 9815 9721 9850 9855
refl 9809
law 9857
subst 9812 9808 9721 9856 9858
+ 9694 9734
+ 9705 9826
= 9860 9861
spec 9835 9660 9836
spec 9862 9799 9863
subst 9807 9809 9722 9859 9864
+ 9681 9691
+ 9674 9866
+ 9702 9716
+ 9694 9868
= 9869 9826
= 9868 1
+ 9669 9680
+ 9667 9872
+ 9663 9873
+ 9660 9874
+ 9677 9875
+ 9713 9701
+ 9710 9877
+ 9707 9878
+ 9705 9879
+ 9698 9880
= 9881 1
+ 9677 9874
+ 9660 9883
+ 9698 9879
+ 9705 9885
= 9886 9734
= 9885 1
+ 9677 9873
+ 9663 9889
+ 9698 9878
+ 9707 9891
= 9892 9741
= 9891 1
+ 9677 9872
+ 9667 9895
+ 9698 9877
+ 9710 9897
= 9898 9748
+ 9698 9750
+ 9698 1
+ 9713 9901
= 9900 9902
* 593 761
* 586 9904
* 112 9905
* 17 9906
+ 9907 8
+ 9907 1
+ 5 9909
= 9908 9910
all 9911
spec 34 9677 2276
spec 9912 9669 9913
spec 9903 9680 9914
refl 9896
law 9916
subst 9899 9895 9797 9915 9917
+ 9698 9748
+ 9710 9901
= 9919 9920
spec 9912 9667 9913
spec 9921 9872 9922
subst 9894 9896 9798 9918 9923
refl 9890
law 9925
subst 9893 9889 9798 9924 9926
+ 9698 9741
+ 9707 9901
= 9928 9929
spec 9912 9663 9913
spec 9930 9873 9931
subst 9888 9890 9799 9927 9932
refl 9884
law 9934
subst 9887 9883 9799 9933 9935
+ 9698 9734
+ 9705 9901
= 9937 9938
spec 9912 9660 9913
spec 9939 9874 9940
subst 9882 9884 9800 9936 9941
+ 9680 9691
+ 9677 9943
+ 9701 9716
+ 9698 9945
= 9946 9901
= 9945 1
+ 9680 9690
+ 9660 9949
+ 9701 9715
+ 9705 9951
= 9952 9734
= 9951 1
+ 9680 9689
+ 9663 9955
+ 9701 9714
+ 9707 9957
= 9958 9741
= 9957 1
+ 9680 9669
+ 9667 9961
+ 9701 9713
+ 9710 9963
= 9964 9748
+ 9701 1
+ 1 9701
= 9966 9967
spec 15 9680 2276
spec 9968 9669 9969
refl 9962
law 9971
subst 9965 9961 9872 9970 9972
+ 9701 9748
+ 9710 9966
= 9974 9975
* 586 761
* 112 9977
* 17 9978
+ 9979 8
+ 9979 1
+ 5 9981
= 9980 9982
all 9983
spec 34 9680 2276
spec 9984 9667 9985
spec 9976 9669 9986
subst 9960 9962 9873 9973 9987
refl 9956
law 9989
subst 9959 9955 9873 9988 9990
+ 9701 9741
+ 9707 9966
= 9992 9993
spec 9984 9663 9985
spec 9994 9689 9995
subst 9954 9956 9874 9991 9996
refl 9950
law 9998
subst 9953 9949 9874 9997 9999
+ 9701 9734
+ 9705 9966
= 10001 10002
spec 9984 9660 9985
spec 10003 9690 10004
subst 9948 9950 9875 10000 10005
refl 9944
law 10007
subst 9947 9943 9875 10006 10008
+ 9702 1
+ 9698 9966
= 10010 10011
+ 9907 5
+ 10013 1
= 10014 9908
all 10015
spec 23 9677 2276
spec 10016 9680 10017
spec 10012 9691 10018
subst 9871 9944 9876 10009 10019
subst 9871 9876 9800 9942 10020
refl 9867
law 10022
subst 9870 9866 9800 10021 10023
+ 9703 1
+ 9694 10010
= 10025 10026
+ 9830 5
+ 10028 1
= 10029 9831
all 10030
spec 23 9674 2276
spec 10031 9681 10032
spec 10027 9691 10033
subst 9796 9867 9801 10024 10034
subst 9796 9801 9722 9865 10035
refl 9792
law 10037
subst 9795 9791 9722 10036 10038
+ 9704 1
+ 6861 10025
= 10040 10041
+ 9755 5
+ 10043 1
= 10044 9756
all 10045
spec 23 9671 2276
spec 10046 9682 10047
spec 10042 9691 10048
subst 9718 9792 9723 10039 10049
subst 9718 9723 9687 9790 10050
+ 9683 8997
+ 9704 9004
= 10053 10040
= 9004 1
+ 9660 9669
* 8806 10056
+ 9705 9713
* 8689 10058
= 10059 1
+ 9663 9667
+ 10056 10061
+ 9707 9710
+ 10058 10063
= 10064 1
+ 9669 10061
+ 9660 10066
+ 9713 10063
+ 9705 10068
= 10069 9734
= 10068 1
+ 9669 9667
+ 9663 10072
+ 9713 9710
+ 9707 10074
= 10075 9741
+ 1 9713
= 9750 10077
spec 15 9669 2276
spec 10078 9667 10079
refl 10073
law 10081
subst 10076 10072 9689 10080 10082
+ 9713 9741
+ 9707 9750
= 10084 10085
* 442 761
* 112 10087
* 17 10088
+ 10089 8
+ 10089 1
+ 5 10091
= 10090 10092
all 10093
spec 34 9669 2276
spec 10094 9663 10095
spec 10086 9667 10096
subst 10071 10073 9690 10083 10097
refl 10067
law 10099
subst 10070 10066 9690 10098 10100
+ 10058 1
+ 9705 9750
= 10102 10103
* 17 9661
+ 10105 5
+ 10106 1
+ 10105 8
= 10107 10108
all 10109
spec 23 9660 2276
spec 10110 9669 10111
spec 10104 10061 10112
subst 10065 10067 9691 10101 10113
* 51 10056
* 442 10056
+ 10115 10116
* 51 10058
* 586 10058
+ 10118 10119
= 10120 1
+ 10056 10116
+ 10058 10119
= 10123 10102
= 10119 1
* 442 9660
* 442 9669
+ 10126 10127
* 586 9705
* 586 9713
+ 10129 10130
= 10131 1
+ 9663 10127
+ 9707 10130
= 10134 9741
= 10130 1
* 442 9668
* 1 10137
* 586 9712
* 5 10139
= 10140 59
= 10139 1
* 442 9055
* 5 10143
* 586 9711
* 17 10145
= 10146 70
= 10145 1
* 9661 586
* 9678 1
* 127 6849
= 10150 10151
* 6895 1
* 442 59
= 10153 10154
all 10155
spec 86 112 2276
spec 10156 442 10157
spec 10152 586 10158
* 442 112
* 10160 586
* 586 127
* 10162 593
= 10163 7515
spec 6876 112 6877
refl 10161
law 10166
subst 10164 10160 9661 10165 10167
= 1 10163
* 10162 1
* 586 3634
= 10170 10171
spec 6913 112 6914
spec 10172 586 10173
subst 10169 10161 10143 10174 10167
subst 10148 10161 10149 10168 10175
subst 10148 10149 9665 10159 10176
refl 10144
law 10178
subst 10147 10143 9665 10177 10179
* 6882 9055
spec 6887 9055 6893
* 6895 9055
* 6897 9711
* 1 9711
= 10184 10185
refl 10183
law 10187
subst 10186 6895 6882 6901 10188
= 1 10184
spec 6908 9055 6915
subst 10190 10183 10137 10191 10188
subst 10142 10183 10181 10189 10192
subst 10142 10181 10144 10182 10193
subst 10142 10144 9666 10180 10194
refl 10138
law 10196
subst 10141 10137 9666 10195 10197
* 1 442
* 10199 9668
* 7535 1
* 5 6849
= 10201 10202
spec 86 1 2276
spec 85 442 10204
spec 10203 9668 10205
* 442 1
* 10207 9668
* 7543 9712
* 1 9712
= 10209 10210
spec 6876 1 6877
refl 10208
law 10213
subst 10211 10207 10199 10212 10214
= 1 10209
* 7543 1
* 586 59
= 10217 10218
spec 6913 1 6914
spec 10219 9668 10220
subst 10216 10208 10127 10221 10214
subst 10136 10208 10200 10215 10222
subst 10136 10200 10138 10206 10223
subst 10136 10138 9667 10198 10224
refl 10133
law 10226
subst 10135 10127 9667 10225 10227
+ 1 10130
= 10131 10229
= 10129 1
* 442 3154
* 1 10232
* 586 3164
* 5 10234
= 10235 59
= 10234 1
* 5 10160
* 17 10162
= 10239 70
refl 10238
law 10241
subst 10240 10160 9661 10165 10242
* 6882 112
spec 6887 112 6893
* 6895 112
* 6897 127
* 1 127
= 10247 10248
refl 10246
law 10250
subst 10249 6895 6882 6901 10251
= 1 10247
spec 6908 112 6915
subst 10253 10246 10232 10254 10251
subst 10237 10246 10244 10252 10255
subst 10237 10244 10238 10245 10256
subst 10237 10238 9662 10243 10257
refl 10233
law 10259
subst 10236 10232 9662 10258 10260
* 10199 3154
spec 10203 3154 10205
* 10207 3154
* 7543 3164
* 1 3164
= 10265 10266
refl 10264
law 10268
subst 10267 10207 10199 10212 10269
= 1 10265
spec 10219 3154 10220
subst 10271 10264 10126 10272 10269
subst 10231 10264 10262 10270 10273
subst 10231 10262 10233 10263 10274
subst 10231 10233 9663 10261 10275
refl 10128
law 10277
subst 10230 10126 9663 10276 10278
subst 10132 10133 10061 10228 10279
* 586 9734
+ 10129 6849
= 10281 10282
* 593 8
+ 6909 6848
= 10284 10285
all 10286
spec 74 442 2276
spec 10287 9660 10288
spec 10283 9669 10289
subst 10125 10128 10061 10280 10290
refl 10122
law 10292
subst 10124 10116 10061 10291 10293
+ 1 10119
= 10120 10295
= 10118 1
* 51 9660
* 51 9669
+ 10298 10299
* 51 9705
* 51 9713
+ 10301 10302
= 10303 1
+ 9660 10299
+ 9705 10302
= 10306 9734
spec 56 9669 2276
refl 10305
law 10309
subst 10307 10299 9669 10308 10310
+ 1 10302
= 10303 10312
spec 56 9660 2276
refl 10300
law 10315
subst 10313 10298 9660 10314 10316
subst 10304 10305 10056 10311 10317
* 51 9734
+ 10301 55
= 10319 10320
* 51 8
+ 240 55
= 10322 10323
all 10324
spec 74 51 2276
spec 10325 9660 10326
spec 10321 9669 10327
subst 10297 10300 10056 10318 10328
refl 10117
law 10330
subst 10296 10115 10056 10329 10331
subst 10121 10122 10062 10294 10332
spec 9198 10056 9199
subst 10060 10117 10062 10333 10334
subst 10060 10062 9691 10114 10335
* 8806 8996
* 8689 9003
= 10338 9196
= 9003 1
* 1 7535
+ 64 10341
* 10342 112
* 5 7537
+ 6865 10344
* 10345 127
= 10346 1
* 64 112
* 10341 112
+ 10348 10349
* 6865 127
* 10344 127
+ 10351 10352
= 10353 1
+ 9660 10349
+ 9705 10352
= 10356 9734
= 10352 1
* 7535 112
* 1 10359
* 7537 127
* 5 10361
= 10362 59
= 10361 1
* 5 6872
* 593 127
* 17 10366
= 10367 70
spec 7529 112 7530
refl 10365
law 10370
subst 10368 6872 9055 10369 10371
spec 7540 112 7541
subst 10364 10365 9668 10372 10373
refl 10360
law 10375
subst 10363 10359 9668 10374 10376
* 10344 1
* 5 7538
= 10378 10379
spec 85 7535 10204
spec 10380 112 10381
subst 10358 10360 9669 10377 10382
refl 10355
law 10384
subst 10357 10349 9669 10383 10385
+ 1 10352
= 10353 10387
* 6865 1
* 5 70
= 10389 10390
spec 85 5 10204
spec 10391 112 10392
refl 10350
law 10394
subst 10388 10348 9660 10393 10395
subst 10354 10355 10056 10386 10396
* 10345 1
+ 10389 10378
= 10398 10399
+ 6867 5
* 10401 1
+ 6931 59
= 10402 10403
all 10404
spec 80 64 2276
spec 10405 10341 10406
spec 10400 112 10407
subst 10347 10350 10056 10397 10408
= 9003 10248
= 9002 1
+ 5 7535
* 10412 1
+ 17 7537
* 10414 5
= 10415 1
+ 59 10201
* 7537 5
+ 69 10418
= 10419 1
+ 64 10201
+ 6865 10418
+ 6865 1
= 10422 10423
= 10418 1
* 5 6875
* 5 593
* 17 10427
= 10428 1
* 64 586
spec 10391 586 10392
* 69 593
= 10432 7515
refl 3256
law 10434
subst 10433 59 64 3886 10435
= 1 10432
spec 6891 1 6892
spec 84 586 10438
subst 10437 3256 10426 10439 10435
subst 10429 3256 10430 10436 10440
subst 10429 10430 10341 10431 10441
* 17 6909
= 10443 70
spec 7529 1 7530
refl 10202
law 10446
subst 10444 6849 6875 10445 10447
spec 7540 1 7541
subst 10425 10202 10426 10448 10449
subst 10425 10426 10341 10442 10450
refl 10421
law 10452
subst 10424 10201 10341 10451 10453
+ 1 10418
= 10419 10455
refl 10417
law 10457
subst 10456 59 64 3886 10458
subst 10420 10421 10342 10454 10459
* 10414 1
+ 70 7538
= 10461 10462
* 135 1
+ 331 59
= 10464 10465
all 10466
spec 80 5 2276
spec 10467 7535 10468
spec 10463 1 10469
subst 10416 10417 10342 10460 10470
= 9002 64
= 7851 1
* 8689 5
* 8760 17
= 10475 1
+ 240 7543
+ 3138 7545
= 10478 1
+ 5 7543
+ 17 7545
= 10481 25
refl 10480
law 10483
subst 10482 7543 7535 7548 10484
+ 1 7545
= 10478 10486
spec 56 5 2276
refl 10477
law 10489
subst 10487 240 5 10488 10490
subst 10479 10480 10412 10485 10491
spec 9232 5 9233
subst 10476 10477 10412 10492 10493
= 7851 3189
refl 973
law 10496
subst 10495 844 8689 8797 10497
subst 10473 10474 10412 10494 10498
refl 8995
law 10500
subst 10472 973 10412 10499 10501
subst 10411 10413 10342 10471 10502
subst 10410 8995 10342 10503 9655
subst 10340 10343 10056 10409 10504
refl 10337
law 10506
subst 10339 8996 10056 10505 10507
* 1 9003
= 9004 10509
refl 8997
law 10511
subst 10510 634 8806 8855 10512
subst 10055 10337 10057 10508 10513
subst 10055 10057 9691 10336 10514
refl 10052
law 10516
subst 10054 8997 9691 10515 10517
+ 1 9004
= 9005 10519
= 9001 1
+ 9671 9674
* 8689 10522
+ 6861 9694
* 8760 10524
= 10525 1
+ 10522 9681
+ 10524 1
+ 6861 9826
= 10528 10529
spec 10046 9674 10047
spec 10530 9681 10531
* 51 10522
* 586 10522
+ 10533 10534
* 51 10524
* 593 10524
+ 10536 10537
= 10538 1
+ 10522 10534
+ 10524 10537
= 10541 10528
= 10537 1
+ 9680 9677
spec 9968 9677 9969
* 586 9671
* 586 9674
+ 10546 10547
* 593 6861
* 593 9694
+ 10549 10550
= 10551 1
+ 9680 10547
+ 9701 10550
= 10554 9966
= 10550 1
* 586 9673
* 1 10557
* 593 9693
* 5 10559
= 10560 59
= 10559 1
* 586 9672
* 5 10563
* 593 9664
* 17 10565
= 10566 70
= 10565 1
* 586 442
* 127 10569
* 593 586
* 442 10571
= 10572 10207
spec 7529 442 7530
refl 10570
law 10575
subst 10573 10569 9664 10574 10576
* 9678 442
* 9699 1
* 442 6848
= 10579 10580
all 10219
spec 86 127 2276
spec 10582 586 10583
spec 10581 442 10584
* 10162 442
* 593 442
* 10587 586
= 10588 6875
spec 7529 127 7530
refl 10586
law 10591
subst 10589 10162 9678 10590 10592
= 1 10588
* 10587 1
* 593 10207
= 10595 10596
spec 7560 127 7561
spec 10597 442 10598
subst 10594 10586 10563 10599 10592
subst 10568 10586 10578 10593 10600
subst 10568 10578 10570 10585 10601
subst 10568 10570 9675 10577 10602
refl 10564
law 10604
subst 10567 10563 9675 10603 10605
* 7535 9672
spec 7540 9672 7541
* 7543 9672
* 7545 9664
* 1 9664
= 10610 10611
refl 10609
law 10613
subst 10612 7543 7535 7548 10614
= 1 10610
spec 7555 9672 7562
subst 10616 10609 10557 10617 10614
subst 10562 10609 10607 10615 10618
subst 10562 10607 10564 10608 10619
subst 10562 10564 9676 10606 10620
refl 10558
law 10622
subst 10561 10557 9676 10621 10623
* 6875 9673
* 10427 1
* 5 6848
= 10626 10627
spec 85 586 10204
spec 10628 9673 10629
* 6849 9673
* 6909 9693
* 1 9693
= 10632 10633
refl 10631
law 10635
subst 10634 6849 6875 10445 10636
= 1 10632
spec 7560 1 7561
spec 6912 9673 10639
subst 10638 10631 10547 10640 10636
subst 10556 10631 10625 10637 10641
subst 10556 10625 10558 10630 10642
subst 10556 10558 9677 10624 10643
refl 10553
law 10645
subst 10555 10547 9677 10644 10646
+ 1 10550
= 10551 10648
= 10549 1
* 586 9670
* 1 10651
* 593 6860
* 5 10653
= 10654 59
= 10653 1
* 5 10162
* 17 10587
= 10658 70
refl 10657
law 10660
subst 10659 10162 9678 10590 10661
* 7535 127
spec 7540 127 7541
* 7543 127
* 7545 442
= 10666 10199
refl 10665
law 10668
subst 10667 7543 7535 7548 10669
= 1 10666
spec 7555 127 7562
subst 10671 10665 10651 10672 10669
subst 10656 10665 10663 10670 10673
subst 10656 10663 10657 10664 10674
subst 10656 10657 9679 10662 10675
refl 10652
law 10677
subst 10655 10651 9679 10676 10678
* 6875 9670
spec 10628 9670 10629
* 6849 9670
* 6909 6860
* 1 6860
= 10683 10684
refl 10682
law 10686
subst 10685 6849 6875 10445 10687
= 1 10683
spec 6912 9670 10639
subst 10689 10682 10546 10690 10687
subst 10650 10682 10680 10688 10691
subst 10650 10680 10652 10681 10692
subst 10650 10652 9680 10679 10693
refl 10548
law 10695
subst 10649 10546 9680 10694 10696
subst 10552 10553 10544 10647 10697
* 593 9752
+ 10549 6848
= 10699 10700
* 761 8
* 761 1
+ 7556 10703
= 10702 10704
all 10705
spec 74 586 2276
spec 10706 9671 10707
spec 10701 9674 10708
subst 10543 10548 10544 10698 10709
subst 10543 10544 9681 10545 10710
refl 10540
law 10712
subst 10542 10534 9681 10711 10713
+ 1 10537
= 10538 10715
= 10536 1
* 51 9671
* 51 9674
+ 10718 10719
* 51 6861
* 51 9694
+ 10721 10722
= 10723 1
+ 9671 10719
+ 6861 10722
= 10726 9752
spec 56 9674 2276
refl 10725
law 10729
subst 10727 10719 9674 10728 10730
+ 1 10722
= 10723 10732
spec 56 9671 2276
refl 10720
law 10735
subst 10733 10718 9671 10734 10736
subst 10724 10725 10522 10731 10737
* 51 9752
+ 10721 55
= 10739 10740
spec 10325 9671 10326
spec 10741 9674 10742
subst 10717 10720 10522 10738 10743
refl 10535
law 10745
subst 10716 10533 10522 10744 10746
subst 10539 10540 10527 10714 10747
spec 9232 10522 9233
subst 10526 10535 10527 10748 10749
subst 10526 10527 9683 10532 10750
* 8689 8993
* 8760 9000
= 10753 9230
= 9000 1
* 1 6882
+ 64 10756
* 10757 127
+ 6865 7511
* 10759 442
= 10760 1
* 64 127
* 10756 127
+ 10762 10763
* 7511 442
+ 6930 10765
= 10766 1
+ 9671 10763
+ 6861 10765
= 10769 9752
= 10765 1
* 6882 127
* 1 10772
* 6884 442
* 5 10774
= 10775 59
= 10774 1
* 442 127
* 5 10778
* 17 10569
= 10780 70
spec 6876 127 6877
refl 10779
law 10783
subst 10781 10778 9672 10782 10784
spec 6887 127 6893
subst 10777 10779 9673 10785 10786
refl 10773
law 10788
subst 10776 10772 9673 10787 10789
* 7511 1
* 5 6885
= 10791 10792
spec 85 6882 10204
spec 10793 127 10794
subst 10771 10773 9674 10790 10795
refl 10768
law 10797
subst 10770 10763 9674 10796 10798
+ 1 10765
= 10766 10800
spec 10391 127 10392
refl 10764
law 10803
subst 10801 10762 9671 10802 10804
subst 10767 10768 10522 10799 10805
* 10759 1
+ 10389 10791
= 10807 10808
spec 10405 10756 10406
spec 10809 127 10810
subst 10761 10764 10522 10806 10811
= 9000 10199
= 8999 1
+ 1 10199
* 5 10815
* 17 10412
= 10817 1
* 5 10199
+ 59 10819
* 17 7535
+ 69 10821
= 10822 1
+ 64 10819
+ 6865 10821
= 10825 10423
= 10821 1
* 64 442
spec 10391 442 10392
= 6853 6875
refl 1539
law 10831
subst 10830 59 64 3886 10832
= 1 6853
spec 84 442 10438
subst 10834 1539 10819 10835 10832
subst 10827 1539 10828 10833 10836
subst 10827 10828 10756 10829 10837
refl 10824
law 10839
subst 10826 10819 10756 10838 10840
+ 1 10821
= 10822 10842
refl 10820
law 10844
subst 10843 59 64 3886 10845
subst 10823 10824 10757 10841 10846
* 112 8
+ 148 331
= 10848 10849
all 10850
spec 74 5 2276
spec 10851 1 10852
spec 72 10199 10853
subst 10818 10820 10757 10847 10854
= 8999 70
= 973 1
* 8806 1
= 10474 1
+ 55 10207
= 10477 1
+ 1 10207
= 10480 8
refl 10862
law 10864
subst 10863 10207 10199 10212 10865
+ 1 7543
= 10477 10867
spec 56 1 2276
refl 10860
law 10870
subst 10868 55 1 10869 10871
subst 10861 10862 10815 10866 10872
spec 9198 1 9199
subst 10859 10860 10815 10873 10874
= 973 64
refl 7848
law 10877
subst 10876 634 8806 8855 10878
subst 10857 10858 10815 10875 10879
refl 8992
law 10881
subst 10856 7848 10815 10880 10882
subst 10814 10816 10757 10855 10883
subst 10813 8992 10757 10884 9402
subst 10755 10758 10522 10812 10885
refl 10752
law 10887
subst 10754 8993 10522 10886 10888
* 1 9000
= 9001 10890
refl 8994
law 10892
subst 10891 844 8689 8797 10893
subst 10521 10752 10523 10889 10894
subst 10521 10523 9683 10751 10895
refl 8998
law 10897
subst 10520 8994 9683 10896 10898
subst 9006 10052 9692 10518 10899
subst 9006 9692 9687 10051 10900
subst 9688 8998 9687 10901 10898
* 5 9664
* 1 10903
+ 10904 10341
+ 10756 10905
+ 64 10906
+ 112 127
* 10907 10908
* 17 9695
* 5 10910
+ 10911 10344
+ 7511 10912
+ 6865 10913
+ 127 442
* 10914 10915
= 10916 1
+ 9660 9671
+ 10918 9721
+ 9705 6861
+ 10920 9726
= 10921 1
+ 10920 1
= 10923 9786
spec 10110 9671 10111
spec 10924 9721 10925
subst 10922 9731 9687 9784 10926
* 64 10908
* 10906 10908
+ 10928 10929
* 6865 10915
* 10913 10915
+ 10931 10932
= 10933 1
+ 10918 10929
+ 10920 10932
= 10936 10923
= 10932 1
+ 9663 9674
+ 10939 9798
+ 9707 9694
+ 10941 9803
= 10942 1
+ 10941 1
= 10944 9852
* 112 9699
* 17 10946
+ 10947 5
+ 10948 1
+ 10947 8
= 10949 10950
all 10951
spec 23 9663 2276
spec 10952 9674 10953
spec 10945 9798 10954
subst 10943 9815 9721 9850 10955
* 10756 10908
* 10905 10908
+ 10957 10958
* 7511 10915
* 10912 10915
+ 10960 10961
= 10962 1
+ 10939 10958
+ 10941 10961
= 10965 10944
= 10961 1
+ 9667 9677
+ 10968 9872
+ 9710 9698
+ 10970 9877
= 10971 1
+ 10970 1
= 10973 9920
* 442 9904
* 112 10975
* 17 10976
+ 10977 5
+ 10978 1
+ 10977 8
= 10979 10980
all 10981
spec 23 9667 2276
spec 10982 9677 10983
spec 10974 9872 10984
subst 10972 9896 9798 9918 10985
* 10904 10908
* 10341 10908
+ 10987 10988
* 10911 10915
* 10344 10915
+ 10990 10991
= 10992 1
+ 10968 10988
+ 10970 10991
= 10995 10973
= 10991 1
* 10341 127
+ 10349 10998
* 10344 442
+ 10352 11000
= 11001 1
+ 9669 10998
+ 9713 11000
= 11004 9750
= 11000 1
* 1 10663
* 7537 442
* 5 11008
= 11009 59
= 11008 1
subst 11011 10657 9679 10662 10664
refl 11007
law 11013
subst 11010 10663 9679 11012 11014
spec 10380 127 10381
subst 11006 11007 9680 11015 11016
refl 11003
law 11018
subst 11005 10998 9680 11017 11019
+ 1 11000
= 11001 11021
refl 10999
law 11023
subst 11022 10349 9669 10383 11024
subst 11002 11003 9872 11020 11025
* 10344 128
+ 10352 10378
= 11027 11028
* 112 761
* 17 11030
* 11031 8
* 11031 5
* 11031 1
+ 11033 11034
= 11032 11035
all 11036
spec 74 10341 2276
spec 11037 112 11038
spec 11029 127 11039
subst 10997 10999 9872 11026 11040
refl 10994
law 11042
subst 10996 10988 9872 11041 11043
+ 1 10991
= 10992 11045
= 10990 1
* 10904 112
* 10904 127
+ 11048 11049
* 10911 127
* 10911 442
+ 11051 11052
= 11053 1
+ 9667 11049
+ 9710 11052
= 11056 9748
= 11052 1
* 10903 127
* 1 11059
* 10910 442
* 5 11061
= 11062 59
= 11061 1
* 9664 127
* 5 11065
* 9695 442
* 17 11067
= 11068 70
= 11067 1
* 442 9678
* 586 9699
= 11072 1
* 9672 586
* 9664 1
* 442 6849
= 11075 11076
spec 10582 442 10583
spec 11077 586 11078
* 10778 586
* 10569 593
= 11081 7515
refl 11080
law 11083
subst 11082 10778 9672 10782 11084
= 1 11081
* 10569 1
* 586 10207
= 11087 11088
spec 6913 127 6914
spec 11089 586 11090
subst 11086 11080 11071 11091 11084
subst 11073 11080 11074 11085 11092
subst 11073 11074 9675 11079 11093
* 442 10162
* 586 10587
= 11096 6849
refl 11095
law 11098
subst 11097 10162 9678 10590 11099
* 9695 1
* 586 6848
= 11101 11102
spec 6913 586 6914
spec 11103 127 11104
subst 11070 11095 11071 11100 11105
subst 11070 11071 9675 11094 11106
refl 11066
law 11108
subst 11069 11065 9675 11107 11109
* 10910 1
* 17 11101
= 11111 11112
spec 6891 9664 6892
spec 11113 127 11114
subst 11064 11066 9676 11110 11115
refl 11060
law 11117
subst 11063 11059 9676 11116 11118
* 10911 1
* 5 11111
= 11120 11121
spec 85 10903 10204
spec 11122 127 11123
subst 11058 11060 9677 11119 11124
refl 11055
law 11126
subst 11057 11049 9677 11125 11127
+ 1 11052
= 11053 11129
= 11051 1
* 10903 112
* 1 11132
* 10910 127
* 5 11134
= 11135 59
= 11134 1
* 9664 112
* 5 11138
* 9695 127
* 17 11140
= 11141 70
= 11140 1
* 442 6872
* 586 10366
= 11145 6849
refl 11144
law 11147
subst 11146 6872 9055 10369 11148
spec 11103 112 11104
subst 11143 11144 10143 11149 11150
subst 11143 10143 9665 10177 11151
refl 11139
law 11153
subst 11142 11138 9665 11152 11154
spec 11113 112 11114
subst 11137 11139 9666 11155 11156
refl 11133
law 11158
subst 11136 11132 9666 11157 11159
spec 11122 112 11123
subst 11131 11133 9667 11160 11161
refl 11050
law 11163
subst 11130 11048 9667 11162 11164
subst 11054 11055 10968 11128 11165
* 10911 128
+ 11051 11120
= 11167 11168
* 112 9904
* 17 11170
* 11171 8
* 11171 5
* 11171 1
+ 11173 11174
= 11172 11175
all 11176
spec 74 10904 2276
spec 11177 112 11178
spec 11169 127 11179
subst 11047 11050 10968 11166 11180
refl 10989
law 11182
subst 11046 10987 10968 11181 11183
subst 10993 10994 10969 11044 11184
* 10912 1
+ 11120 10378
= 11186 11187
+ 11171 5
* 11189 1
+ 11174 59
= 11190 11191
all 11192
spec 80 10904 2276
spec 11193 10341 11194
spec 11188 10908 11195
subst 10967 10989 10969 11185 11196
subst 10967 10969 9798 10986 11197
refl 10964
law 11199
subst 10966 10958 9798 11198 11200
+ 1 10961
= 10962 11202
= 10960 1
* 10756 112
+ 11205 10763
* 7511 127
+ 11207 10765
= 11208 1
+ 9663 10763
+ 9707 10765
= 11211 9741
refl 11210
law 11213
subst 11212 10763 9674 10796 11214
= 11208 10800
= 11207 1
* 1 10244
* 6884 127
* 5 11219
= 11220 59
= 11219 1
subst 11222 10238 9662 10243 10245
refl 11218
law 11224
subst 11221 10244 9662 11223 11225
spec 10793 112 10794
subst 11217 11218 9663 11226 11227
refl 11206
law 11229
subst 11216 11205 9663 11228 11230
subst 11209 11210 10939 11215 11231
* 7511 128
+ 11207 10791
= 11233 11234
* 17 9123
* 11236 8
* 11236 5
* 11236 1
+ 11238 11239
= 11237 11240
all 11241
spec 74 10756 2276
spec 11242 112 11243
spec 11235 127 11244
subst 11204 11206 10939 11232 11245
refl 10959
law 11247
subst 11203 10957 10939 11246 11248
subst 10963 10964 10940 11201 11249
* 10913 1
+ 10791 11186
= 11251 11252
+ 11236 5
* 11254 1
+ 11239 59
= 11255 11256
all 11257
spec 80 10756 2276
spec 11258 10905 11259
spec 11253 10908 11260
subst 10938 10959 10940 11250 11261
subst 10938 10940 9721 10956 11262
refl 10935
law 11264
subst 10937 10929 9721 11263 11265
+ 1 10932
= 10933 11267
= 10931 1
+ 10348 10762
+ 10351 6930
= 11271 1
+ 9660 10762
+ 9705 6930
= 11274 9734
refl 11273
law 11276
subst 11275 10762 9671 10802 11277
+ 1 6930
= 11271 11279
refl 11270
law 11281
subst 11280 10348 9660 10393 11282
subst 11272 11273 10918 11278 11283
* 6865 128
+ 10351 10389
= 11285 11286
* 6867 8
* 6867 5
+ 11289 6931
= 11288 11290
all 11291
spec 74 64 2276
spec 11292 112 11293
spec 11287 127 11294
subst 11269 11270 10918 11284 11295
refl 10930
law 11297
subst 11268 10928 10918 11296 11298
subst 10934 10935 10919 11266 11299
* 10914 1
+ 10389 11251
= 11301 11302
spec 10405 10906 10406
spec 11303 10908 11304
subst 10917 10930 10919 11300 11305
subst 10917 10919 9687 10927 11306
* 10907 892
* 10914 1686
= 11309 11301
+ 1 442
= 2167 11311
spec 15 127 2276
spec 11312 112 11313
refl 11308
law 11315
subst 11310 892 10908 11314 11316
* 1 1686
= 8990 11318
= 8989 1
* 10412 10815
* 10414 10412
= 11322 1
+ 10757 10905
+ 10759 1
+ 7511 1
+ 6865 11326
= 11325 11327
+ 10401 1
+ 6867 8
= 11329 11330
all 11331
spec 23 64 2276
spec 11332 10756 11333
spec 11328 10905 11334
* 7535 10815
+ 10816 11336
* 7537 10412
+ 10817 11338
= 11339 1
+ 10757 11336
+ 10759 11338
= 11342 11325
= 11338 1
+ 10341 10904
+ 10344 1
+ 1 10344
= 11346 11347
spec 15 10341 2276
spec 11348 10904 11349
* 7535 10199
+ 10201 11351
* 7537 7535
+ 10418 11353
= 11354 1
+ 10341 11351
+ 10344 11353
= 11357 11346
= 11353 1
* 5 10611
* 5 9695
* 17 11361
= 11362 1
* 64 9664
spec 10391 9664 10392
* 59 9664
* 69 9695
* 1 9695
= 11367 11368
refl 11366
law 11370
subst 11369 59 64 3886 11371
= 1 11367
spec 84 9664 10438
subst 11373 11366 11360 11374 11371
subst 11363 11366 11364 11372 11375
subst 11363 11364 10904 11365 11376
* 586 10199
* 5 11378
* 593 7535
* 17 11380
= 11381 70
= 11380 1
* 1 10569
* 5 10571
= 11385 59
refl 11384
law 11387
subst 11386 10569 9664 10574 11388
* 6875 442
spec 10628 442 10629
* 6849 442
* 6909 586
= 11393 6875
refl 11392
law 11395
subst 11394 6849 6875 10445 11396
= 1 11393
spec 6912 442 10639
subst 11398 11392 11378 11399 11396
subst 11383 11392 11390 11397 11400
subst 11383 11390 11384 11391 11401
subst 11383 11384 10611 11389 11402
refl 11379
law 11404
subst 11382 11378 10611 11403 11405
spec 7540 10199 7541
subst 11359 11379 11360 11406 11407
subst 11359 11360 10904 11377 11408
refl 11356
law 11410
subst 11358 11351 10904 11409 11411
+ 1 11353
= 11354 11413
refl 11352
law 11415
subst 11414 10201 10341 10451 11416
subst 11355 11356 11345 11412 11417
* 7537 8
+ 10418 7538
= 11419 11420
* 11030 8
* 11030 5
* 11030 1
+ 11423 11424
= 11422 11425
all 11426
spec 74 7535 2276
spec 11427 1 11428
spec 11421 10199 11429
subst 11344 11352 11345 11418 11430
subst 11344 11345 10905 11350 11431
refl 11341
law 11433
subst 11343 11336 10905 11432 11434
+ 1 11338
= 11339 11436
refl 11337
law 11438
subst 11437 10816 10757 10855 11439
subst 11340 11341 11324 11435 11440
spec 10463 10815 10469
subst 11323 11337 11324 11441 11442
subst 11323 11324 10907 11335 11443
* 10412 7848
* 10414 973
= 11446 10461
refl 11445
law 11448
subst 11447 7848 10815 10880 11449
* 1 973
= 8989 11451
refl 7849
law 11453
subst 11452 973 10412 10499 11454
subst 11320 11445 11321 11450 11455
subst 11320 11321 10907 11444 11456
refl 7850
law 11458
subst 11319 7849 10907 11457 11459
subst 8991 11308 10909 11317 11460
subst 8991 10909 9687 11307 11461
subst 8991 9687 8998 10902 11462
subst 8991 8998 7851 9659 11463
mp 7852 8988 11464
mp 7847 2276 11465
intro 11466
gen 11467
mp 6802 6803 11468
intro 11469
dne 11470
mp 7815 2276 11471
intro 11472
gen 11473
mp 6802 6803 11474
intro 11475
dne 11476
mp 7781 2276 11477
intro 11478
gen 11479
mp 6802 6803 11480
intro 11481
dne 11482
intro 11483
intro 11484
intro 11485
gen 11486
gen 11487
gen 11488
gen 11489
gen 11490
mp 1724 7756 11491
intro 11492
mp 1211 2276 2276
intro 11494
intro 11495
mp 1213 2276 11496
intro 11497
dne 11498
spec 1106 112 2276
mp 1034 11500 2276
intro 11501
mp 1108 11499 11502
= 3892 112
= 6858 127
* 3549 593
= 11506 442
* 10778 761
= 11508 586
* 10569 794
= 11510 1
= 1 593
= 2589 1122
imp 11513 89
all 11514
imp 11515 89
+ 1127 794
= 17 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11516 11522
imp 11523 89
imp 11524 89
imp 1118 11525
imp 11526 89
imp 11527 89
imp 254 11528
imp 11529 89
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
= 2702 2498
imp 11537 89
all 11538
imp 11539 89
+ 2503 894
= 17 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11540 11546
imp 11547 89
imp 11548 89
imp 2495 11549
imp 11550 89
imp 11551 89
imp 254 11552
imp 11553 89
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
= 736 2498
imp 11561 89
all 11562
imp 11563 89
+ 2503 112
= 17 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11564 11570
imp 11571 89
imp 11572 89
imp 2495 11573
imp 11574 89
imp 11575 89
imp 254 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
= 593 1
imp 11584 11585
imp 11560 11586
= 736 2612
imp 11588 89
all 11589
imp 11590 89
+ 2617 112
= 17 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11591 11597
imp 11598 89
imp 11599 89
imp 2609 11600
imp 11601 89
imp 11602 89
imp 254 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
imp 11611 104
imp 3361 11612
all 11613
spec 1441 894 2276
spec 11614 586 11615
spec 11587 17 11616
mp 11536 11617 2276
mp 1147 11618 2276
refl 586
law 11620
subst 11512 586 17 11619 11621
* 10199 794
= 11623 112
= 1 586
= 2475 1159
imp 11626 89
all 11627
imp 11628 89
+ 1164 761
= 17 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11629 11635
imp 11636 89
imp 11637 89
imp 1155 11638
imp 11639 89
imp 11640 89
imp 254 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
= 736 1122
imp 11650 89
all 11651
imp 11652 89
+ 1127 112
= 17 11654
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11653 11659
imp 11660 89
imp 11661 89
imp 1118 11662
imp 11663 89
imp 11664 89
imp 254 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
= 586 1
imp 11673 11674
imp 11536 11675
imp 11584 104
imp 2661 11677
all 11678
spec 1441 794 2276
spec 11679 442 11680
spec 11676 5 11681
mp 11649 11682 2276
mp 1184 11683 2276
refl 442
law 11685
subst 11625 442 5 11684 11686
* 70 794
= 11688 112
= 1097 1513
imp 11690 89
all 11691
imp 11692 89
+ 1518 593
= 17 11694
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
imp 11693 11699
imp 11700 89
imp 11701 89
imp 1510 11702
imp 11703 89
imp 11704 89
imp 254 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
= 2475 1478
imp 11714 89
all 11715
imp 11716 89
+ 1483 761
= 17 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11717 11723
imp 11724 89
imp 11725 89
imp 1475 11726
imp 11727 89
imp 11728 89
imp 254 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 8892 3548
imp 11737 11738
= 736 1159
imp 11740 89
all 11741
imp 11742 89
+ 1164 112
= 17 11744
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 11743 11749
imp 11750 89
imp 11751 89
imp 1155 11752
imp 11753 89
imp 11754 89
imp 254 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
imp 11763 104
imp 1184 11764
all 11765
spec 1441 593 2276
spec 11766 127 11767
spec 11739 1 11768
mp 11713 11769 2276
imp 585 293
all 11771
all 11772
* 376 5
s 11774
= 633 11775
imp 11776 89
all 11777
imp 11778 89
* 1 11775
+ 11780 127
= 17 11781
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
imp 11779 11786
imp 11787 89
imp 11788 89
imp 11773 11789
imp 11790 89
imp 11791 89
imp 254 11792
imp 11793 89
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
imp 11799 89
+ 794 593
= 1109 11801
+ 1 127
+ 1 761
= 11803 11804
= 127 761
imp 11805 11806
= 11311 13
= 442 5
imp 11808 11809
all 11810
spec 46 112 2276
spec 11811 593 11812
spec 11807 794 11813
+ 894 127
= 11815 1
+ 894 761
= 1 11817
refl 11801
law 11819
subst 11818 11801 894 2276 11820
subst 11816 894 11801 11821 2276
mp 11802 11814 11822
subst 11800 112 593 11823 2276
mp 3624 11770 11824
subst 3874 127 1 11825 3876
subst 11689 1 127 11826 2276
subst 11624 5 442 11687 11827
subst 11511 17 586 11622 11828
intro 11829
mp 1186 2276 2276
intro 11831
intro 11832
mp 1188 2276 11833
intro 11834
dne 11835
mp 1186 11830 11836
intro 11837
mp 999 2276 2276
intro 11839
intro 11840
mp 1188 2276 11841
intro 11842
dne 11843
mp 999 11838 11844
intro 11845
mp 1189 2276 2276
intro 11847
intro 11848
mp 1191 2276 11849
intro 11850
dne 11851
mp 1189 11846 11852
intro 11853
mp 1184 2276 2276
intro 11855
intro 11856
mp 1191 2276 11857
intro 11858
dne 11859
mp 1184 11854 11860
intro 11861
mp 1192 2276 2276
intro 11863
intro 11864
mp 1194 2276 11865
intro 11866
dne 11867
mp 1192 11862 11868
intro 11869
mp 1147 2276 2276
intro 11871
intro 11872
mp 1194 2276 11873
intro 11874
dne 11875
mp 1147 11870 11876
intro 11877
mp 1195 2276 2276
intro 11879
intro 11880
mp 1197 2276 11881
intro 11882
dne 11883
mp 1195 11878 11884
intro 11885
mp 1110 2276 2276
intro 11887
intro 11888
mp 1197 2276 11889
intro 11890
dne 11891
mp 1110 11886 11892
intro 11893
mp 1198 11894 2276
mp 11509 2276 11895
intro 11896
gen 11897
mp 1200 2276 11898
intro 11899
dne 11900
mp 11507 2276 11901
intro 11902
gen 11903
mp 1203 2276 11904
intro 11905
dne 11906
mp 11505 2276 11907
intro 11908
gen 11909
mp 1206 2276 11910
intro 11911
dne 11912
mp 11504 2276 11913
intro 11914
gen 11915
mp 1209 11503 11916
intro 11917
dne 11918
intro 11919
intro 11920
intro 11921
intro 11922
intro 11923
gen 11924
gen 11925
gen 11926
gen 11927
gen 11928
gen 11929
gen 11930
mp 1454 11493 11931
intro 11932
= 633 7665
imp 11934 89
all 11935
imp 11936 89
+ 7670 127
= 17 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 11937 11943
imp 11944 89
imp 11945 89
imp 7663 11946
imp 11947 89
imp 11948 89
imp 254 11949
imp 11950 89
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 7690 104
imp 11957 11958
all 11959
all 11960
imp 1441 11961
all 11962
imp 1341 104
imp 1282 11964
all 11965
all 11966
ind 1441
spec 1343 5 2276
mp 1282 11969 2276
subst 2433 51 1 7651 11970
intro 11971
intro 11972
gen 11973
gen 11974
mp 11967 11968 11975
= 17 381
imp 11977 89
imp 999 11978
imp 11979 89
imp 11980 89
all 11981
= 169 903
imp 11983 89
all 11984
imp 11985 89
imp 11986 293
all 11987
all 11988
* 4833 5
s 11990
= 736 11991
imp 11992 89
all 11993
imp 11994 89
* 1 11991
+ 11996 112
= 17 11997
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
imp 11995 12002
imp 12003 89
imp 12004 89
imp 11989 12005
imp 12006 89
imp 12007 89
imp 254 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
= 5 642
imp 12017 89
imp 3239 12018
imp 12019 89
imp 12020 89
all 12021
imp 12022 89
imp 12016 12023
spec 1412 17 2276
spec 12024 5 12025
mp 11957 12026 2276
= 17 642
imp 12028 89
imp 3239 12029
imp 12030 89
imp 12031 89
all 12032
= 633 11991
imp 12034 89
all 12035
imp 12036 89
+ 11996 127
= 17 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12037 12043
imp 12044 89
imp 12045 89
imp 11989 12046
imp 12047 89
imp 12048 89
imp 254 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
= 169 1043
imp 12058 89
all 12059
imp 12060 89
imp 12061 293
all 12062
all 12063
* 5192 5
s 12065
= 736 12066
imp 12067 89
all 12068
imp 12069 89
* 1 12066
+ 12071 112
= 17 12072
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
imp 12070 12077
imp 12078 89
imp 12079 89
imp 12064 12080
imp 12081 89
imp 12082 89
imp 254 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
= 5 7848
imp 12092 89
imp 4040 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12091 12098
spec 1412 112 2276
spec 12099 5 12100
mp 12057 12101 2276
= 9008 1
mp 12028 2276 2276
intro 12104
intro 12105
mp 12030 2276 12106
intro 12107
dne 12108
subst 3867 17 642 12109 3869
= 9008 7848
imp 4040 2433
imp 930 12112
imp 3598 104
imp 1820 12114
all 12115
spec 12116 5 2276
spec 12113 1 12117
= 112 639
imp 12119 89
imp 965 12120
mp 965 2276 2276
intro 12122
intro 12123
mp 12121 2276 12124
intro 12125
dne 12126
mp 965 12118 12127
mp 3239 2276 2276
intro 12129
intro 12130
mp 12030 2276 12131
intro 12132
dne 12133
mp 3239 12128 12134
refl 639
law 12136
subst 12111 5 1 12135 12137
subst 12103 642 17 12110 12138
mp 12119 2276 2276
intro 12140
intro 12141
mp 12121 2276 12142
intro 12143
dne 12144
subst 6857 639 17 12139 12145
mp 5543 2276 12146
intro 12147
gen 12148
mp 12033 12102 12149
intro 12150
dne 12151
mp 37 2276 12152
intro 12153
gen 12154
mp 11982 12027 12155
intro 12156
dne 12157
intro 12158
intro 12159
gen 12160
gen 12161
intro 12162
gen 12163
mp 11963 11976 12164
mp 1442 11933 12165
intro 12166
imp 11982 89
= 112 642
imp 12169 89
imp 3239 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
s 9008
= 7 12176
imp 12177 89
all 12178
imp 12179 89
* 1 12176
+ 12181 5
= 112 12182
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 12180 12187
imp 12188 89
imp 12189 89
all 12190
= 442 266
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 264 12196
imp 12197 89
imp 12198 89
all 12199
imp 12200 89
all 12201
spec 413 5 2276
spec 12202 1 12203
spec 411 112 12204
= 127 7848
imp 12206 89
imp 4040 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
spec 12210 1 2276
= 127 247
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 245 12218
imp 12219 89
= 586 266
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 264 12225
imp 12226 89
= 586 285
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 283 12232
imp 12233 89
imp 12227 12234
imp 969 12235
all 12236
all 12237
= 169 974
imp 12239 89
all 12240
imp 12241 89
+ 979 17
= 127 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12242 12248
imp 12249 89
imp 12250 89
imp 12238 12251
imp 12252 89
imp 12253 89
imp 12220 12254
imp 12255 89
imp 12256 89
all 12257
imp 12258 89
spec 3237 17 2276
s 3138
= 239 12261
imp 12262 89
all 12263
imp 12264 89
* 1 12261
+ 12266 51
= 112 12267
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
imp 12265 12272
imp 12273 89
* 277 127
s 12275
= 276 12276
imp 12277 89
all 12278
imp 12279 89
* 1 12276
+ 12281 274
= 442 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12280 12287
imp 12288 89
imp 818 12289
imp 1372 12290
all 12291
all 12292
imp 12293 12190
imp 12294 89
imp 12295 89
imp 12274 12296
imp 12297 89
spec 12257 5 2276
mp 12274 2276 2276
= 7 458
imp 12301 89
all 12302
imp 12303 89
* 1 458
+ 12305 5
= 586 12306
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
imp 12304 12311
imp 12312 89
+ 11775 1
* 4497 442
s 12315
= 12314 12316
imp 12317 89
all 12318
imp 12319 89
* 1 12316
+ 12321 11774
= 586 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 12320 12327
imp 12328 89
imp 12313 12329
imp 5338 12330
* 277 586
s 12332
= 276 12333
imp 12334 89
all 12335
imp 12336 89
* 1 12333
+ 12338 274
= 593 12339
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12337 12344
imp 12345 89
imp 602 12346
imp 12061 12347
all 12348
spec 12349 5 2276
spec 12331 1 12350
= 2481 938
imp 12352 89
all 12353
imp 12354 89
= 2595 5
imp 12356 89
all 12357
imp 12358 89
= 736 5
imp 12360 89
all 12361
imp 12362 89
imp 12359 12363
imp 5305 12364
imp 108 5551
imp 4731 12366
all 12367
spec 125 6 2276
spec 12368 586 12369
spec 12365 844 12370
mp 1372 12371 2276
spec 102 586 2276
mp 12355 12372 12373
mp 7660 12351 12374
mp 818 12375 2276
intro 12376
intro 12377
gen 12378
gen 12379
mp 12293 2276 12380
mp 12189 12381 2276
intro 12382
mp 12295 12300 12383
intro 12384
mp 12298 12299 12385
intro 12386
mp 12259 12260 12387
intro 12388
mp 3239 2276 12389
+ 1377 1
* 1643 17
s 12392
= 12391 12393
imp 12394 89
all 12395
imp 12396 89
* 1 12393
+ 12398 1376
= 112 12399
imp 12400 89
all 12401
imp 12402 89
imp 12403 89
imp 12397 12404
imp 12405 89
= 633 12393
imp 12407 89
all 12408
imp 12409 89
+ 12398 127
= 112 12411
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 12410 12416
imp 12417 89
* 4833 112
s 12419
= 902 12420
imp 12421 89
all 12422
imp 12423 89
* 1 12420
+ 12425 442
= 127 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12424 12431
imp 12432 89
= 7 12420
imp 12434 89
all 12435
imp 12436 89
+ 12425 5
= 127 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12437 12443
imp 12444 89
imp 12445 6857
imp 12433 12446
* 5192 127
s 12448
= 169 12449
imp 12450 89
all 12451
imp 12452 89
* 1 12449
+ 12454 17
= 442 12455
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
imp 12453 12460
imp 12461 89
= 7 12449
imp 12463 89
all 12464
imp 12465 89
+ 12454 5
= 442 12467
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
imp 12466 12472
imp 12473 89
imp 12474 104
imp 12462 12475
all 12476
= 169 458
imp 12478 89
all 12479
imp 12480 89
+ 12305 17
= 586 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12481 12487
imp 12488 89
imp 12313 104
imp 12489 12490
all 12491
all 12492
= 593 536
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
imp 534 12498
imp 12499 89
= 593 688
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 687 12505
imp 12506 89
imp 12507 104
imp 12500 12508
all 12509
all 12510
all 12511
spec 701 17 2276
spec 12512 5 12513
spec 12493 632 12514
spec 12477 112 12515
spec 12447 642 12516
mp 12418 12517 2276
= 902 634
imp 12519 89
all 12520
imp 12521 89
= 2161 844
imp 12523 89
all 12524
imp 12525 89
s 9011
= 7 12527
imp 12528 89
all 12529
imp 12530 89
* 1 12527
+ 12532 5
= 127 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12531 12538
imp 12539 89
+ 974 1
= 12541 12420
imp 12542 89
all 12543
imp 12544 89
+ 12425 973
= 127 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12545 12551
imp 12552 89
imp 12540 12553
imp 12526 12554
imp 7660 12290
all 12556
spec 12557 127 2276
spec 12555 1 12558
spec 92 632 2276
mp 12522 12559 12560
mp 12189 12561 2276
mp 12406 12518 12562
mp 12169 12390 12563
intro 12564
mp 12172 12213 12565
intro 12566
mp 12212 2276 12567
intro 12568
gen 12569
mp 12191 12205 12570
intro 12571
dne 12572
intro 12573
mp 1356 2276 2276
intro 12575
intro 12576
mp 1358 2276 12577
intro 12578
dne 12579
mp 1356 12574 12580
intro 12581
mp 851 2276 2276
intro 12583
intro 12584
mp 1358 2276 12585
intro 12586
dne 12587
mp 851 12582 12588
intro 12589
mp 1359 2276 2276
intro 12591
intro 12592
mp 1361 2276 12593
intro 12594
dne 12595
mp 1359 12590 12596
intro 12597
mp 254 2276 2276
intro 12599
intro 12600
mp 1361 2276 12601
intro 12602
dne 12603
mp 254 12598 12604
intro 12605
mp 1362 12606 2276
mp 12175 2276 12607
intro 12608
gen 12609
mp 1364 2276 12610
intro 12611
dne 12612
mp 12168 2276 12613
intro 12614
gen 12615
mp 1367 2276 12616
intro 12617
dne 12618
intro 12619
gen 12620
gen 12621
mp 1413 12167 12622
intro 12623
= 5 51
= 17 51
= 633 12261
imp 12627 89
all 12628
imp 12629 89
+ 12266 127
= 112 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12630 12636
imp 12637 89
= 7 12261
imp 12639 89
all 12640
imp 12641 89
+ 12266 5
= 112 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
imp 12642 12648
imp 12649 89
imp 12650 3143
imp 12638 12651
s 3105
= 169 12653
imp 12654 89
all 12655
imp 12656 89
* 1 12653
+ 12658 17
= 127 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12657 12664
imp 12665 89
= 7 12653
imp 12667 89
all 12668
imp 12669 89
+ 12658 5
= 127 12671
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12670 12676
imp 12677 89
imp 12678 104
imp 12666 12679
all 12680
= 586 536
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 534 12686
imp 12687 89
= 586 688
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 687 12693
imp 12694 89
imp 12695 104
imp 12688 12696
all 12697
all 12698
all 12699
spec 701 5 2276
spec 12700 1 12701
spec 699 0 12702
spec 12681 17 12703
spec 12652 51 12704
mp 1329 12705 2276
mp 254 12706 2276
intro 12707
mp 1329 2276 2276
intro 12709
intro 12710
mp 1331 2276 12711
intro 12712
dne 12713
mp 1329 12708 12714
intro 12715
mp 296 2276 2276
intro 12717
intro 12718
mp 1331 2276 12719
intro 12720
dne 12721
mp 296 12716 12722
intro 12723
mp 1332 2276 2276
intro 12725
intro 12726
mp 1334 2276 12727
intro 12728
dne 12729
mp 1332 12724 12730
intro 12731
mp 1334 2276 12601
intro 12733
dne 12734
mp 254 12732 12735
intro 12736
mp 1335 12737 2276
mp 12626 2276 12738
intro 12739
gen 12740
mp 1337 2276 12741
intro 12742
dne 12743
mp 12625 2276 12744
intro 12745
gen 12746
mp 1340 2276 12747
intro 12748
dne 12749
intro 12750
gen 12751
mp 1344 12624 12752
intro 12753
mp 2277 2279 2276
mp 186 2276 12755
intro 12756
dne 12757
intro 12758
gen 12759
gen 12760
mp 1317 12754 12761
intro 12762
imp 258 1231
= 2 17
imp 12765 89
all 12766
imp 12767 89
= 1233 442
imp 930 1291
imp 12770 89
imp 12771 89
imp 12769 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
all 12784
imp 12785 89
imp 12768 12786
imp 12787 89
imp 12764 12788
imp 12789 89
* 55 51
= 12791 1
+ 0 5
= 12793 5
+ 0 17
= 12795 17
= 12791 5
= 736 0
imp 12798 89
all 12799
imp 12800 89
imp 12801 1231
= 2 112
imp 12803 89
all 12804
imp 12805 89
= 1233 586
imp 1070 1291
imp 12808 89
imp 12809 89
imp 12807 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 12806 12824
imp 12825 89
imp 12802 12826
imp 12827 89
imp 12797 12828
imp 1402 12829
imp 308 12830
imp 1437 12831
imp 12796 12832
= 1233 112
= 633 0
imp 12835 89
all 12836
imp 12837 89
imp 12838 1231
= 2 127
imp 12840 89
all 12841
imp 12842 89
= 1233 593
imp 1796 1291
imp 12845 89
imp 12846 89
imp 12844 12847
imp 12848 89
imp 12849 89
all 12850
imp 12851 89
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
imp 12843 12861
imp 12862 89
imp 12839 12863
imp 12864 89
imp 1284 12865
imp 999 12866
imp 1282 12867
imp 4447 12868
imp 12834 12869
all 12870
+ 0 127
= 12872 127
= 902 0
imp 12874 89
all 12875
imp 12876 89
imp 12877 1231
= 1233 761
imp 1503 1291
imp 12880 89
imp 12881 89
imp 12879 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 12893 89
all 12894
imp 12895 89
imp 3853 12896
imp 12897 89
imp 12878 12898
imp 12899 89
imp 1284 12900
imp 3239 12901
imp 1282 12902
imp 1258 12903
imp 12873 12904
all 12905
all 12906
= 2161 0
imp 12908 89
all 12909
imp 12910 89
imp 12911 1231
= 2 586
imp 12913 89
all 12914
imp 12915 89
= 1233 794
imp 2197 1291
imp 12918 89
imp 12919 89
imp 12917 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12916 12934
imp 12935 89
imp 12912 12936
imp 12937 89
imp 1284 12938
imp 999 12939
imp 1282 12940
imp 930 12941
imp 12769 12942
all 12943
all 12944
all 12945
= 1097 0
imp 12947 89
all 12948
imp 12949 89
imp 12950 1102
= 2 593
imp 12952 89
all 12953
imp 12954 89
= 1233 894
imp 1282 1190
imp 12957 89
imp 12958 89
imp 1147 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
imp 12955 12976
imp 12977 89
imp 12951 12978
imp 12979 89
imp 1096 12980
imp 999 12981
imp 1282 12982
imp 1070 12983
imp 12807 12984
all 12985
all 12986
all 12987
all 12988
spec 6768 0 6769
spec 12989 51 12990
spec 12946 5 12991
spec 12907 1 12992
spec 12871 51 12993
spec 12833 1 12994
spec 3 5 2276
mp 12794 12995 12996
mp 843 12997 2276
mp 308 12998 2276
mp 843 12999 2276
* 240 51
= 13001 1
= 13001 52
refl 12791
law 13004
subst 13003 55 1 10869 13005
subst 13002 52 1 6785 13006
mp 12792 13000 13007
mp 12790 2276 13008
intro 13009
gen 13010
mp 887 4403 13011
intro 13012
dne 13013
gen 13014
mp 1313 12763 13015
intro 13016
spec 181 586 2276
= 2481 5
imp 13019 89
all 13020
imp 13021 89
= 2475 5
imp 13023 89
all 13024
imp 13025 89
imp 13022 13026
imp 2479 13027
= 2589 17
imp 13029 89
all 13030
imp 13031 89
= 2589 5
imp 13033 89
all 13034
imp 13035 89
imp 108 13036
imp 13032 13037
all 13038
spec 125 844 2276
spec 13039 442 13040
spec 13028 586 13041
mp 1101 13042 2276
mp 1108 13043 11502
mp 6688 13018 13044
intro 13045
dne 13046
intro 13047
mp 1103 2276 13048
imp 3598 5620
imp 13050 89
imp 13051 89
imp 2221 13052
imp 13053 89
imp 13054 89
imp 2197 13055
imp 13056 89
imp 13057 89
imp 4081 13058
imp 13059 89
imp 13060 89
all 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
spec 1208 112 2276
imp 4041 89
imp 4040 13071
imp 13072 89
imp 13073 89
imp 1538 13074
imp 13075 89
imp 13076 89
imp 4016 13077
imp 13078 89
imp 13079 89
imp 3992 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
spec 13067 17 2276
imp 3953 89
imp 3239 13090
imp 13091 89
imp 13092 89
imp 1070 13093
imp 13094 89
imp 13095 89
imp 3951 13096
imp 13097 89
imp 13098 89
imp 3927 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
spec 13086 5 2276
spec 13102 1 2276
mp 1034 2276 2276
mp 1070 2276 2276
mp 1096 11839 2276
intro 13109
mp 1617 3810 13110
intro 13111
mp 1734 13108 13112
intro 13113
mp 1737 13107 13114
intro 13115
mp 1740 13106 13116
intro 13117
mp 13104 13105 13118
intro 13119
mp 13088 13089 13120
intro 13121
mp 13069 13070 13122
intro 13123
intro 13124
mp 1211 13049 13125
intro 13126
intro 13127
intro 13128
intro 13129
intro 13130
intro 13131
gen 13132
gen 13133
gen 13134
gen 13135
gen 13136
gen 13137
gen 13138
mp 1226 13017 13139
intro 13140
intro 4367
mp 891 2276 13142
spec 181 5 2276
imp 108 12363
imp 1731 13145
spec 12368 1 12369
spec 13146 5 13147
mp 186 13148 2276
mp 204 13149 2276
mp 6533 13144 13150
intro 13151
dne 13152
intro 13153
mp 1026 13143 13154
intro 13155
intro 13156
gen 13157
gen 13158
mp 1032 13141 13159
intro 13160
imp 1368 89
all 13162
imp 13163 89
imp 888 13164
all 13165
imp 1341 89
all 13167
imp 13168 89
ind 888
spec 13167 51 2276
mp 308 13171 2276
intro 13172
mp 13169 13170 13173
imp 7690 89
all 13175
imp 13176 89
spec 13175 58 2276
* 634 112
s 13179
+ 13180 1
= 13181 7665
imp 13182 89
all 13183
imp 13184 89
+ 7670 13179
= 17 13186
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13185 13191
imp 13192 89
imp 13193 89
imp 7663 13194
imp 13195 89
imp 13196 89
imp 254 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 1402 13205
spec 884 5 2276
spec 13206 1 13207
mp 843 13208 2276
mp 882 13178 13209
intro 13210
mp 13177 2276 13211
intro 13212
gen 13213
mp 887 2276 13214
intro 13215
dne 13216
intro 13217
gen 13218
mp 13166 13174 13219
mp 889 13161 13220
intro 13221
* 634 127
s 13223
+ 13224 1
= 13225 7665
imp 13226 89
all 13227
imp 13228 89
+ 7670 13223
= 17 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13229 13235
imp 13236 89
imp 13237 89
imp 7663 13238
imp 13239 89
imp 13240 89
imp 254 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
* 844 442
s 13250
+ 13251 1
= 13252 11991
imp 13253 89
all 13254
imp 13255 89
+ 11996 13250
= 17 13257
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
imp 13256 13262
imp 13263 89
imp 13264 89
imp 11989 13265
imp 13266 89
imp 13267 89
imp 254 13268
imp 13269 89
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
all 13274
imp 13275 89
= 7 455
imp 13277 89
all 13278
imp 13279 89
* 1 455
+ 13281 5
= 586 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 13280 13287
imp 13288 89
imp 13289 273
imp 11986 13290
all 13291
all 13292
imp 13293 89
imp 13264 13294
imp 13295 89
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
all 13300
imp 602 273
imp 12061 13302
all 13303
all 13304
imp 13305 89
imp 12079 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
* 376 17
= 794 763
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 760 13320
imp 13321 89
imp 13322 273
imp 754 13323
all 13324
all 13325
imp 13326 89
imp 750 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
all 13333
imp 13334 89
all 13335
all 13336
spec 786 5 2276
spec 13337 1 13338
spec 784 376 13339
spec 13314 13315 13340
* 938 586
s 13342
+ 13343 1
= 13344 12066
imp 13345 89
all 13346
imp 13347 89
+ 12071 13342
= 17 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 13348 13354
imp 13355 89
imp 13356 89
imp 12064 13357
imp 13358 89
imp 13359 89
imp 254 13360
imp 13361 89
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
* 903 593
s 13369
+ 13370 1
= 13371 5448
imp 13372 89
all 13373
imp 13374 89
+ 5453 13369
= 17 13376
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
imp 13375 13381
imp 13382 89
imp 13383 89
imp 5446 13384
imp 13385 89
imp 13386 89
imp 254 13387
imp 13388 89
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
= 112 247
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 245 13400
imp 13401 89
= 442 285
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 283 13407
imp 13408 89
imp 12198 13409
imp 12061 13410
all 13411
all 13412
= 112 13349
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13348 13418
imp 13419 89
imp 13420 89
imp 13413 13421
imp 13422 89
imp 13423 89
imp 13402 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
spec 13393 5 2276
spec 13427 1 2276
= 239 12653
imp 13432 89
all 13433
imp 13434 89
+ 12658 51
= 127 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13435 13441
imp 13442 89
= 309 844
imp 13444 89
all 13445
imp 13446 89
= 309 938
imp 13448 89
all 13449
imp 13450 89
s 3115
= 7 13452
imp 13453 89
all 13454
imp 13455 89
* 1 13452
+ 13457 5
= 442 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13456 13463
imp 13464 89
imp 13465 12650
imp 13451 13466
spec 13292 0 2276
spec 13467 51 13468
spec 313 442 2276
mp 13447 13469 13470
mp 13443 13471 2276
mp 254 2276 13472
= 5 593
imp 13474 89
* 277 442
s 13476
= 276 13477
imp 13478 89
all 13479
imp 13480 89
* 1 13477
+ 13482 274
= 586 13483
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 13481 13488
imp 13489 89
= 5429 903
imp 13491 89
all 13492
imp 13493 89
= 4498 1043
imp 13495 89
all 13496
imp 13497 89
* 4497 586
s 13499
= 7 13500
imp 13501 89
all 13502
imp 13503 89
* 1 13500
+ 13505 5
= 593 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13504 13511
imp 13512 89
* 4497 127
s 13514
= 7 13515
imp 13516 89
all 13517
imp 13518 89
* 1 13515
+ 13520 5
= 442 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13519 13526
imp 13527 89
imp 13513 13528
imp 13498 13529
imp 770 13289
imp 5443 13531
all 13532
spec 13533 6 2276
spec 13530 58 13534
= 4498 6
imp 13536 89
all 13537
imp 13538 89
imp 12363 13539
spec 175 6 2276
spec 13540 593 13541
mp 969 13542 2276
mp 13494 13535 13543
= 736 794
imp 13545 89
all 13546
imp 13547 89
* 376 586
s 13549
= 7 13550
imp 13551 89
all 13552
imp 13553 89
* 1 13550
+ 13555 5
= 593 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 13554 13561
imp 13562 89
= 12314 13500
imp 13564 89
all 13565
imp 13566 89
+ 13505 11774
= 593 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13563 13575
imp 13548 13576
* 277 593
s 13578
= 276 13579
imp 13580 89
all 13581
imp 13582 89
* 1 13579
+ 13584 274
= 761 13585
imp 13586 89
all 13587
imp 13588 89
imp 13589 89
imp 13583 13590
imp 13591 89
imp 770 13592
imp 898 13593
all 13594
spec 13595 5 2276
spec 13577 1 13596
mp 969 13597 2276
all 13533
imp 1917 804
all 13600
all 13601
= 736 1043
imp 13603 89
all 13604
imp 13605 89
imp 695 13563
imp 13606 13607
imp 13602 13608
* 168 794
s 13610
= 7 13611
imp 13612 89
all 13613
imp 13614 89
* 1 13611
+ 13616 5
= 894 13617
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
imp 13615 13622
imp 13623 89
imp 13624 770
imp 1583 13625
all 13626
all 13627
imp 13289 770
imp 5443 13629
imp 13628 13630
all 13631
* 168 894
s 13633
= 7 13634
imp 13635 89
all 13636
imp 13637 89
* 1 13634
+ 13639 5
= 1035 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13638 13645
imp 13646 89
imp 13647 803
imp 585 13648
all 13649
all 13650
imp 602 803
imp 811 13652
imp 13651 13653
all 13654
all 13655
* 168 1035
s 13657
= 7 13658
imp 13659 89
all 13660
imp 13661 89
* 1 13658
+ 13663 5
= 1156 13664
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 13662 13669
imp 13670 89
= 894 595
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
imp 592 13676
imp 13677 89
imp 13671 13678
imp 585 13679
all 13680
all 13681
= 761 714
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 712 13687
imp 13688 89
imp 13689 13624
imp 811 13690
imp 13682 13691
all 13692
all 13693
all 13694
* 168 1156
s 13696
= 7 13697
imp 13698 89
all 13699
imp 13700 89
* 1 13697
+ 13702 5
= 1119 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13701 13708
imp 13709 89
imp 13710 602
imp 585 13711
all 13712
all 13713
imp 818 13647
imp 811 13715
imp 13714 13716
all 13717
all 13718
all 13719
all 13720
= 1148 796
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 793 13726
imp 13727 89
imp 13728 602
imp 585 13729
all 13730
all 13731
= 1156 595
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
imp 592 13737
imp 13738 89
imp 818 13739
imp 811 13740
imp 13732 13741
all 13742
all 13743
all 13744
all 13745
all 13746
spec 827 442 2276
spec 13747 127 13748
spec 13721 112 13749
spec 13695 17 13750
spec 13656 938 13751
spec 13632 5 13752
spec 13609 1 13753
mp 13599 13754 2276
mp 11986 13755 2276
mp 273 13756 2276
mp 13289 13598 13757
mp 13490 13544 13758
intro 13759
= 25 761
imp 13761 89
all 13762
imp 13763 89
imp 2433 89
imp 13765 12363
imp 121 13766
spec 210 5 2276
spec 13767 593 13768
= 736 6
imp 13770 89
all 13771
imp 13772 89
imp 13773 121
spec 345 5 2276
spec 13774 593 13775
mp 11986 13776 2276
mp 13764 13769 13777
mp 13475 13778 2276
mp 969 13760 13779
mp 292 2276 13780
intro 13781
* 6 17
s 13783
+ 13784 1
s 6
* 13786 127
s 13787
= 13785 13788
imp 13789 89
all 13790
imp 13791 89
* 1 13788
+ 13793 13783
= 442 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13792 13799
imp 13800 89
subst 3253 5 593 2276 3527
+ 1045 1
* 1921 127
s 13804
= 13803 13805
imp 13806 89
all 13807
imp 13808 89
* 1 13805
+ 13810 1044
= 442 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13809 13816
imp 13817 89
= 7 7854
imp 13819 89
all 13820
imp 13821 89
* 1 7854
+ 13823 5
= 127 13824
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 13822 13829
imp 13830 89
= 1097 7854
imp 13832 89
all 13833
imp 13834 89
+ 13823 593
= 127 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13835 13841
imp 13842 89
= 2475 7881
imp 13844 89
all 13845
imp 13846 89
* 1 7881
+ 13848 761
= 442 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 13847 13854
imp 13855 89
= 7 7881
imp 13857 89
all 13858
imp 13859 89
+ 13848 5
= 442 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13860 13866
imp 13867 89
imp 13868 11585
imp 13856 13869
= 169 7908
imp 13871 89
all 13872
imp 13873 89
* 1 7908
+ 13875 17
= 586 13876
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13874 13881
imp 13882 89
= 7 7908
imp 13884 89
all 13885
imp 13886 89
+ 13875 5
= 586 13888
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13887 13893
imp 13894 89
imp 13895 104
imp 13883 13896
all 13897
= 169 13550
imp 13899 89
all 13900
imp 13901 89
+ 13555 17
= 593 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 13902 13908
imp 13909 89
imp 13563 104
imp 13910 13911
all 13912
all 13913
= 761 536
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 534 13919
imp 13920 89
= 761 688
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 687 13926
imp 13927 89
imp 13928 104
imp 13921 13929
all 13930
all 13931
all 13932
spec 701 112 2276
spec 13933 17 13934
spec 13914 593 13935
spec 13898 586 13936
spec 13870 1 13937
* 903 442
s 13939
= 1097 13940
imp 13941 89
all 13942
imp 13943 89
* 1 13940
+ 13945 593
= 586 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13944 13951
imp 13952 89
= 2475 903
imp 13954 89
all 13955
imp 13956 89
= 2589 1043
imp 13958 89
all 13959
imp 13960 89
* 1043 586
s 13962
= 7 13963
imp 13964 89
all 13965
imp 13966 89
* 1 13963
+ 13968 5
= 593 13969
imp 13970 89
all 13971
imp 13972 89
imp 13973 89
imp 13967 13974
imp 13975 89
imp 13976 13868
imp 13961 13977
spec 13533 593 2276
spec 13978 586 13979
spec 92 938 2276
mp 13957 13980 13981
mp 13953 13982 2276
mp 13843 13938 13983
= 169 499
imp 13985 89
all 13986
imp 13987 89
* 1 499
+ 13989 17
= 442 13990
imp 13991 89
all 13992
imp 13993 89
imp 13994 89
imp 13988 13995
imp 13996 89
subst 13997 5 593 2276 2276
mp 13831 13984 13998
subst 13818 586 1 13999 2276
subst 13801 593 5 13802 14000
mp 292 2276 14001
intro 14002
mp 13475 13782 14003
intro 14004
dne 14005
intro 14006
intro 14007
gen 14008
gen 14009
mp 11989 2276 14010
mp 13264 14011 2276
intro 14012
mp 13267 13473 14013
intro 14014
mp 13270 13431 14015
intro 14016
mp 13429 13430 14017
intro 14018
intro 14019
mp 13293 2276 2276
intro 14021
intro 14022
mp 13295 2276 14023
intro 14024
dne 14025
mp 13293 14020 14026
intro 14027
mp 13264 2276 2276
intro 14029
intro 14030
mp 13295 2276 14031
intro 14032
dne 14033
mp 13264 14028 14034
intro 14035
mp 13296 14036 2276
mp 13395 2276 14037
intro 14038
gen 14039
mp 13298 2276 14040
intro 14041
dne 14042
mp 13368 2276 14043
intro 14044
gen 14045
mp 13301 13341 14046
intro 14047
dne 14048
intro 14049
mp 750 2276 2276
intro 14051
intro 14052
mp 833 2276 14053
intro 14054
dne 14055
mp 750 14050 14056
intro 14057
mp 831 2276 2276
intro 14059
intro 14060
mp 833 2276 14061
intro 14062
dne 14063
mp 831 14058 14064
intro 14065
mp 834 2276 2276
intro 14067
intro 14068
mp 836 2276 14069
intro 14070
dne 14071
mp 834 14066 14072
intro 14073
mp 836 2276 12601
intro 14075
dne 14076
mp 254 14074 14077
intro 14078
mp 837 14079 2276
mp 13276 2276 14080
intro 14081
gen 14082
mp 839 2276 14083
intro 14084
dne 14085
mp 13249 2276 14086
intro 14087
gen 14088
mp 842 2276 14089
intro 14090
dne 14091
intro 14092
gen 14093
gen 14094
mp 885 13222 14095
intro 14096
* 376 593
s 14098
= 7 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 5
= 761 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
imp 14112 89
all 14113
imp 803 89
all 14115
imp 14116 89
= 894 266
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 264 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
all 14127
spec 413 586 2276
spec 14128 442 14129
spec 14117 5 14130
= 169 14099
imp 14132 89
all 14133
imp 14134 89
+ 14104 17
= 761 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
* 632 761
s 14144
= 7 14145
imp 14146 89
all 14147
imp 14148 89
* 1 14145
+ 14150 5
= 794 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14149 14156
imp 14157 89
* 632 586
s 14159
= 169 14160
imp 14161 89
all 14162
imp 14163 89
* 1 14160
+ 14165 17
= 593 14166
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 14164 14171
imp 14172 89
= 7 14160
imp 14174 89
all 14175
imp 14176 89
+ 14165 5
= 593 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14177 14183
imp 14184 89
imp 14185 104
imp 14173 14186
* 634 593
s 14188
= 169 14189
imp 14190 89
all 14191
imp 14192 89
* 1 14189
+ 14194 17
= 761 14195
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
imp 14193 14200
imp 14201 89
= 7 14189
imp 14203 89
all 14204
imp 14205 89
+ 14194 5
= 761 14207
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 14206 14212
imp 14213 89
imp 14214 104
imp 14202 14215
all 14216
* 376 761
s 14218
= 169 14219
imp 14220 89
all 14221
imp 14222 89
* 1 14219
+ 14224 17
= 794 14225
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
imp 14223 14230
imp 14231 89
= 7 14219
imp 14233 89
all 14234
imp 14235 89
+ 14224 5
= 794 14237
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
imp 14236 14242
imp 14243 89
imp 14244 104
imp 14232 14245
all 14246
all 14247
= 894 536
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 534 14253
imp 14254 89
= 894 688
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 687 14260
imp 14261 89
imp 14262 104
imp 14255 14263
all 14264
all 14265
all 14266
spec 701 442 2276
spec 14267 127 14268
spec 14248 17 14269
spec 14217 1 14270
spec 14187 5 14271
imp 14158 14185
imp 1577 14273
imp 754 13625
all 14275
spec 14276 17 2276
spec 14274 1 14277
mp 1911 14278 2276
mp 14112 14279 2276
mp 12313 14272 14280
mp 12489 14281 2276
subst 14158 1 5 14282 2276
mp 14143 2276 14283
intro 14284
gen 14285
mp 14114 14131 14286
intro 14287
dne 14288
intro 14289
intro 14290
intro 14291
gen 14292
gen 14293
gen 14294
gen 14295
gen 14296
gen 14297
gen 14298
mp 828 14097 14299
intro 14300
imp 441 361
imp 322 14302
all 14303
+ 442 17
+ 14305 1
= 14306 5
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14304 14311
imp 14312 89
imp 14313 89
imp 322 14314
imp 14315 89
imp 14316 89
all 14317
+ 1771 1
= 14319 5
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 364 14324
imp 14325 89
imp 14326 89
imp 322 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
spec 374 113 2276
spec 14332 5 14333
imp 803 273
imp 1372 14335
all 14336
all 14337
imp 14338 89
imp 1425 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 770 721
imp 754 14348
all 14349
all 14350
imp 14351 89
all 14352
imp 2833 361
imp 322 14354
all 14355
= 1104 5
imp 14357 89
all 14358
imp 14359 89
imp 803 721
imp 1372 14361
all 14362
all 14363
imp 14364 89
all 14365
imp 14366 89
imp 14360 14367
imp 14356 14368
imp 322 14369
imp 13624 721
imp 585 14371
all 14372
all 14373
imp 14374 89
all 14375
imp 14376 89
imp 13022 14377
imp 364 14378
imp 322 14379
all 14380
= 1035 595
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 592 14386
imp 14387 89
imp 14388 721
imp 585 14389
all 14390
all 14391
imp 14392 89
all 14393
imp 14394 89
imp 12359 14395
imp 364 14396
imp 322 14397
all 14398
all 14399
spec 734 127 2276
spec 14400 112 14401
spec 14381 17 14402
spec 14370 1 14403
mp 322 14404 2276
mp 14304 14405 2276
= 2167 14305
imp 14407 89
all 14408
imp 14409 89
= 1104 1771
imp 14411 89
all 14412
imp 14413 89
imp 14323 14360
imp 14414 14415
= 2481 17
imp 14417 89
all 14418
imp 14419 89
imp 108 13022
imp 14420 14421
all 14422
spec 125 127 2276
spec 14423 9165 14424
spec 14416 1 14425
= 9165 9165
spec 14408 5 2276
refl 9165
law 14429
mp 14427 14428 14430
intro 14431
mp 14410 14426 14432
mp 14310 14433 2276
mp 3134 14406 14434
imp 13624 273
imp 969 14436
all 14437
all 14438
imp 14439 89
imp 4435 14440
imp 14441 89
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
all 14446
imp 14447 89
= 633 13180
imp 14449 89
all 14450
imp 14451 89
* 1 13180
+ 14453 127
= 5 14454
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 14452 14459
imp 14460 89
= 127 13282
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 13280 14466
imp 14467 89
= 112 13282
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 13280 14473
imp 14474 89
imp 14468 14475
imp 1372 14476
all 14477
all 14478
imp 14479 89
imp 14461 14480
imp 14481 89
imp 14482 89
all 14483
imp 2833 490
imp 322 14485
all 14486
= 8 586
imp 14488 89
all 14489
imp 14490 89
imp 14491 571
imp 322 14492
all 14493
* 844 127
s 14495
= 169 14496
imp 14497 89
all 14498
imp 14499 89
* 1 14496
+ 14501 17
= 5 14502
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
imp 14500 14507
imp 14508 89
= 442 595
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 592 14514
imp 14515 89
imp 14516 609
imp 969 14517
all 14518
all 14519
imp 14520 89
imp 14509 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 357 14526
imp 14494 14527
imp 567 14528
imp 357 446
imp 322 14530
all 14531
= 5 12482
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 12481 14537
imp 14538 89
= 586 763
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 760 14544
imp 14545 89
= 112 763
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 760 14551
imp 14552 89
imp 14546 14553
imp 585 14554
all 14555
all 14556
imp 14557 89
imp 14539 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 441 14563
imp 14532 14564
imp 437 14565
all 14566
spec 625 1 2276
spec 624 5 14568
spec 14567 112 14569
spec 14529 17 14570
mp 318 14571 2276
mp 14487 14572 2276
= 14319 17
imp 14574 89
all 14575
imp 14576 89
= 113 1771
imp 14578 89
all 14579
imp 14580 89
= 128 5690
imp 14582 89
all 14583
imp 14584 89
+ 5690 1
= 14586 5
imp 14587 89
all 14588
imp 14589 89
imp 14590 706
imp 14585 14591
spec 3137 14305 3139
spec 14592 5 14593
+ 17 442
= 14595 14305
spec 14579 442 2276
+ 1 112
= 113 14598
spec 15 17 2276
spec 14599 442 14600
mp 14596 14597 14601
intro 14602
mp 14581 14594 14603
mp 14577 14604 2276
mp 117 14573 14605
= 2161 940
imp 14607 89
all 14608
imp 14609 89
+ 945 586
= 17 14611
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14610 14616
imp 14617 89
imp 13647 273
imp 934 14619
all 14620
all 14621
imp 14622 89
imp 14618 14623
imp 14624 89
imp 14625 89
all 14626
imp 14627 89
imp 14628 89
all 14629
imp 14630 89
spec 14629 1 2276
imp 803 14475
imp 1372 14633
all 14634
all 14635
imp 14636 89
imp 14461 14637
imp 14638 89
spec 14443 17 2276
mp 14461 2276 2276
= 442 13556
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
imp 13554 14646
imp 14647 89
= 127 13556
imp 14649 89
all 14650
imp 14651 89
imp 14652 89
imp 13554 14653
imp 14654 89
imp 14648 14655
imp 5305 14656
= 442 763
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 760 14662
imp 14663 89
imp 14546 14664
imp 934 14665
all 14666
spec 14667 5 2276
spec 14657 1 14668
mp 1372 14669 2276
* 376 794
s 14671
= 7 14672
imp 14673 89
all 14674
imp 14675 89
* 1 14672
+ 14677 5
= 894 14678
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 14676 14683
imp 14684 89
imp 14685 14648
imp 5305 14686
imp 13647 14546
imp 934 14688
all 14689
spec 14690 5 2276
spec 14687 1 14691
mp 1372 14692 2276
mp 803 14693 2276
mp 14468 14670 14694
intro 14695
intro 14696
gen 14697
gen 14698
mp 14636 14641 14699
intro 14700
mp 14639 14640 14701
intro 14702
mp 14445 14632 14703
intro 14704
intro 14705
mp 14479 2276 2276
intro 14707
intro 14708
mp 14481 2276 14709
intro 14710
dne 14711
mp 14479 14706 14712
intro 14713
intro 14641
intro 14715
mp 14481 2276 14716
intro 14717
dne 14718
mp 14461 14714 14719
intro 14720
mp 14482 14721 2276
mp 14631 2276 14722
intro 14723
gen 14724
mp 14484 14606 14725
intro 14726
dne 14727
mp 14448 2276 14728
intro 14729
gen 14730
mp 14353 14435 14731
intro 14732
dne 14733
intro 14734
mp 14310 2276 2276
intro 14736
intro 14737
mp 14312 2276 14738
intro 14739
dne 14740
mp 14310 14735 14741
intro 14742
mp 14304 2276 2276
intro 14744
intro 14745
mp 14312 2276 14746
intro 14747
dne 14748
mp 14304 14743 14749
intro 14750
mp 14313 2276 2276
intro 14752
intro 14753
mp 14315 2276 14754
intro 14755
dne 14756
mp 14313 14751 14757
intro 14758
mp 322 2276 2276
intro 14760
intro 14761
mp 14315 2276 14762
intro 14763
dne 14764
mp 322 14759 14765
intro 14766
mp 14316 14767 2276
mp 14347 2276 14768
intro 14769
gen 14770
mp 14318 14334 14771
intro 14772
dne 14773
gen 14774
gen 14775
gen 14776
gen 14777
mp 787 14301 14778
intro 14779
= 169 127
imp 14781 89
all 14782
imp 14783 89
imp 770 14475
imp 14784 14785
all 14786
all 14787
imp 14788 89
all 14789
imp 14790 89
imp 357 14791
all 14792
spec 14792 5 2276
spec 92 5 2276
mp 6538 14794 14795
intro 14796
= 169 632
imp 14798 89
all 14799
imp 14800 89
imp 14801 14785
all 14802
all 14803
imp 14804 89
all 14805
imp 14806 89
imp 497 14807
imp 14792 14808
all 14809
imp 258 722
all 14811
all 14812
imp 14813 89
all 14814
imp 14815 89
imp 12768 14816
ind 14792
= 0 266
imp 14819 89
all 14820
imp 14821 89
imp 14822 89
imp 264 14823
imp 14824 89
imp 13289 14825
imp 258 14826
all 14827
all 14828
spec 14814 0 2276
imp 97 12363
imp 12801 14831
spec 12368 0 12369
spec 14832 5 14833
mp 258 14834 2276
spec 97 5 2276
mp 12768 14835 14836
mp 6533 13144 14837
intro 14838
dne 14839
intro 14840
intro 14841
gen 14842
gen 14843
mp 14829 14830 14844
intro 14845
intro 14846
mp 14817 14818 14847
mp 357 2276 2276
= 169 634
imp 14850 89
all 14851
imp 14852 89
imp 803 609
imp 14853 14854
all 14855
all 14856
imp 14857 89
all 14858
imp 14859 89
imp 13563 89
all 14861
imp 770 89
all 14863
imp 14864 89
= 794 266
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 264 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
all 14875
spec 413 442 2276
spec 14876 127 14877
spec 14865 5 14878
imp 13624 14553
imp 848 14880
all 14881
all 14882
imp 14883 89
all 14884
imp 14885 89
* 632 442
s 14887
= 169 14888
imp 14889 89
all 14890
imp 14891 89
* 1 14888
+ 14893 17
= 5 14894
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 14892 14899
imp 14900 89
imp 14664 14553
imp 754 14902
all 14903
all 14904
imp 14905 89
imp 14901 14906
imp 14907 89
imp 14908 89
all 14909
= 59 586
imp 14911 89
all 14912
imp 14913 89
imp 2833 14914
imp 322 14915
all 14916
* 634 586
s 14918
= 169 14919
imp 14920 89
all 14921
imp 14922 89
* 1 14919
+ 14924 17
= 5 14925
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
imp 14923 14930
imp 14931 89
= 586 796
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 793 14937
imp 14938 89
= 112 796
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 793 14944
imp 14945 89
imp 14939 14946
imp 1372 14947
all 14948
all 14949
imp 14950 89
imp 14932 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
imp 2833 14956
imp 14917 14957
imp 3847 14958
= 309 586
imp 14960 89
all 14961
imp 14962 89
= 59 593
imp 14964 89
all 14965
imp 14966 89
imp 357 14967
imp 322 14968
all 14969
= 5 14136
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14135 14975
imp 14976 89
= 593 13617
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 13615 14982
imp 14983 89
= 112 13617
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 13615 14989
imp 14990 89
imp 14984 14991
imp 585 14992
all 14993
all 14994
imp 14995 89
imp 14977 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
imp 14491 15001
imp 14970 15002
imp 14963 15003
all 15004
= 761 595
imp 15006 89
all 15007
imp 15008 89
imp 15009 89
imp 592 15010
imp 15011 89
imp 15012 609
imp 585 15013
all 15014
all 15015
imp 15016 89
imp 581 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
imp 357 15022
imp 574 15023
imp 567 15024
all 15025
all 15026
spec 625 5 2276
spec 15027 112 15028
spec 15005 17 15029
spec 14959 1 15030
mp 437 15031 2276
= 8 593
imp 15033 89
all 15034
imp 15035 89
imp 15036 14914
imp 322 15037
spec 15038 1 2276
mp 322 15039 2276
imp 3134 108
imp 2337 15041
spec 125 1 2276
spec 124 112 15043
spec 15042 442 15044
mp 441 15045 2276
mp 2288 15046 2276
mp 14491 15040 15047
intro 15048
intro 15049
gen 15050
mp 449 15032 15051
= 2481 127
imp 15053 89
all 15054
imp 15055 89
imp 12359 108
imp 13764 15057
spec 124 586 15043
spec 15058 112 15059
* 632 593
s 15061
= 7 15062
imp 15063 89
all 15064
imp 15065 89
* 1 15062
+ 15067 5
= 761 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 15066 15073
imp 15074 89
= 8 761
imp 15076 89
all 15077
imp 15078 89
imp 15075 15079
= 8 794
imp 15081 89
all 15082
imp 15083 89
imp 803 15084
all 15085
= 8 894
imp 15087 89
all 15088
imp 15089 89
imp 14124 15090
all 15091
all 15092
spec 630 586 2276
spec 15093 442 15094
spec 15086 17 15095
spec 15080 1 15096
mp 13563 15097 2276
mp 15036 15060 15098
mp 15056 15099 2276
mp 441 15052 15100
imp 13647 14946
imp 7660 15102
all 15103
all 15104
imp 15105 89
all 15106
imp 15107 89
spec 15106 1 2276
= 5 442
imp 15110 89
= 736 593
imp 15112 89
all 15113
imp 15114 89
= 586 14237
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 14236 15120
imp 15121 89
= 127 14237
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
imp 14236 15127
imp 15128 89
imp 15122 15129
imp 15115 15130
= 442 13617
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 13615 15136
imp 15137 89
imp 14984 15138
imp 969 15139
all 15140
spec 15141 5 2276
spec 15131 1 15142
mp 754 15143 2276
* 376 894
s 15145
= 7 15146
imp 15147 89
all 15148
imp 15149 89
* 1 15146
+ 15151 5
= 1035 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15150 15157
imp 15158 89
imp 15159 15122
imp 15115 15160
imp 13671 14984
imp 969 15162
all 15163
spec 15164 5 2276
spec 15161 1 15165
mp 754 15166 2276
mp 13624 15167 2276
mp 14664 15144 15168
intro 15169
spec 13767 442 13768
spec 13774 442 13775
mp 848 15172 2276
mp 2916 15171 15173
mp 15111 15174 2276
mp 754 15170 15175
mp 14553 2276 15176
intro 15177
* 6 761
s 15179
= 169 15180
imp 15181 89
all 15182
imp 15183 89
* 1 15180
+ 15185 17
= 127 15186
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 15184 15191
imp 15192 89
subst 3253 5 442 2276 3527
* 844 794
s 15195
= 7 15196
imp 15197 89
all 15198
imp 15199 89
* 1 15196
+ 15201 5
= 894 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15200 15207
imp 15208 89
* 938 761
s 15210
= 7 15211
imp 15212 89
all 15213
imp 15214 89
* 1 15211
+ 15216 5
= 127 15217
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 15215 15222
imp 15223 89
= 633 15196
imp 15225 89
all 15226
imp 15227 89
+ 15201 127
= 894 15229
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 15228 15234
imp 15235 89
* 938 894
s 15237
= 902 15238
imp 15239 89
all 15240
imp 15241 89
* 1 15238
+ 15243 442
= 1035 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15242 15249
imp 15250 89
= 7 15238
imp 15252 89
all 15253
imp 15254 89
+ 15243 5
= 1035 15256
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
imp 15255 15261
imp 15262 89
imp 15263 6857
imp 15251 15264
* 903 1035
s 15266
= 169 15267
imp 15268 89
all 15269
imp 15270 89
* 1 15267
+ 15272 17
= 1156 15273
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
imp 15271 15278
imp 15279 89
= 7 15267
imp 15281 89
all 15282
imp 15283 89
+ 15272 5
= 1156 15285
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
imp 15284 15290
imp 15291 89
imp 15292 104
imp 15280 15293
all 15294
* 376 1156
s 15296
= 169 15297
imp 15298 89
all 15299
imp 15300 89
* 1 15297
+ 15302 17
= 1119 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15301 15308
imp 15309 89
= 7 15297
imp 15311 89
all 15312
imp 15313 89
+ 15302 5
= 1119 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
imp 15314 15320
imp 15321 89
imp 15322 104
imp 15310 15323
all 15324
all 15325
= 1148 536
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 534 15331
imp 15332 89
= 1148 688
imp 15334 89
all 15335
imp 15336 89
imp 15337 89
imp 687 15338
imp 15339 89
imp 15340 104
imp 15333 15341
all 15342
all 15343
all 15344
spec 701 794 2276
spec 15345 761 15346
spec 15326 442 15347
spec 15295 112 15348
spec 15265 1 15349
mp 15236 15350 2276
mp 15209 15351 2276
subst 15224 112 1 15352 2276
intro 15353
* 6 894
s 15355
= 169 15356
imp 15357 89
all 15358
imp 15359 89
* 1 15356
+ 15361 17
= 1035 15362
imp 15363 89
all 15364
imp 15365 89
imp 15366 89
imp 15360 15367
imp 15368 89
subst 11625 442 5 15194 11686
subst 15369 5 442 15370 2276
mp 15209 15354 15371
subst 15193 442 5 15194 15372
mp 14553 2276 15373
intro 15374
mp 15111 15178 15375
intro 15376
dne 15377
intro 15378
intro 15379
gen 15380
gen 15381
mp 14883 15109 15382
intro 15383
intro 15384
mp 14905 2276 2276
intro 15386
intro 15387
mp 14907 2276 15388
intro 15389
dne 15390
mp 14905 15385 15391
intro 15392
mp 14901 2276 2276
intro 15394
intro 15395
mp 14907 2276 15396
intro 15397
dne 15398
mp 14901 15393 15399
intro 15400
mp 14908 15401 2276
mp 15108 2276 15402
intro 15403
gen 15404
mp 14910 15101 15405
intro 15406
dne 15407
mp 14886 2276 15408
intro 15409
gen 15410
mp 14862 14879 15411
intro 15412
dne 15413
mp 14860 2276 15414
intro 15415
gen 15416
mp 14790 14849 15417
intro 15418
dne 15419
intro 15420
= 25 168
imp 15422 89
all 15423
imp 15424 89
imp 186 108
imp 15425 15426
spec 124 193 15043
spec 15427 17 15428
spec 102 1 2276
mp 102 15429 15430
mp 497 15431 2276
mp 357 15421 15432
intro 15433
intro 15434
gen 15435
mp 14810 14848 15436
mp 14793 14797 15437
intro 15438
intro 15439
intro 15440
gen 15441
gen 15442
gen 15443
gen 15444
mp 735 14780 15445
intro 15446
+ 544 5
= 15448 442
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 687 15453
imp 15454 89
+ 544 17
= 15456 442
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
imp 534 15461
imp 15462 89
= 736 14888
imp 15464 89
all 15465
imp 15466 89
* 14888 1
+ 15468 112
= 15469 586
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 15467 15474
imp 15475 89
= 7 14888
imp 15477 89
all 15478
imp 15479 89
+ 15468 5
= 15481 586
imp 15482 89
all 15483
imp 15484 89
imp 15485 89
imp 15480 15486
imp 15487 89
imp 15488 2433
imp 15476 15489
* 14919 1
+ 15491 17
= 15492 593
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 14923 15497
imp 15498 89
= 7 14919
imp 15500 89
all 15501
imp 15502 89
+ 15491 5
= 15504 593
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
imp 15503 15509
imp 15510 89
imp 15511 104
imp 15499 15512
all 15513
= 658 761
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 657 15519
imp 15520 89
= 382 761
imp 15522 89
all 15523
imp 15524 89
imp 15525 89
imp 380 15526
imp 15527 89
imp 15528 104
imp 15521 15529
all 15530
all 15531
spec 677 127 2276
spec 15532 259 15533
spec 15514 5 15534
spec 15490 1 15535
+ 14893 5
= 586 15537
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15480 15542
imp 15543 89
imp 15544 15488
* 588 1
+ 15546 5
= 15547 593
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 592 15552
imp 15553 89
imp 602 15554
all 15555
= 761 266
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 264 15561
imp 15562 89
= 396 761
imp 15564 89
all 15565
imp 15566 89
imp 15567 89
imp 264 15568
imp 15569 89
imp 15563 15570
all 15571
all 15572
spec 682 127 2276
spec 15573 112 15574
spec 15556 17 15575
spec 15545 5 15576
mp 543 15577 2276
mp 15463 15536 15578
spec 15545 1 15576
mp 695 15580 2276
mp 15455 15579 15581
intro 15582
intro 15583
gen 15584
gen 15585
gen 15586
gen 15587
gen 15588
mp 702 15447 15589
intro 15590
mp 264 2276 2276
intro 15592
intro 15593
mp 272 2276 15594
intro 15595
dne 15596
mp 264 2276 15597
mp 270 2276 2276
intro 15599
intro 15600
mp 272 2276 15601
intro 15602
dne 15603
spec 15458 1 2276
* 502 5
+ 15606 17
= 15607 1
subst 3874 127 266 2276 3876
= 15607 42
= 544 535
spec 66 260 2276
spec 15611 1 15612
refl 396
law 15614
subst 15610 395 265 15613 15615
subst 15608 266 127 15609 15616
mp 397 15605 15617
intro 15618
mp 15460 2276 15619
intro 15620
gen 15621
mp 269 15604 15622
intro 15623
dne 15624
mp 400 15598 15625
intro 15626
intro 15627
gen 15628
gen 15629
gen 15630
gen 15631
mp 683 15591 15632
intro 15633
imp 644 89
all 15635
+ 639 17
= 640 15637
= 11803 14598
imp 15639 6804
spec 11811 17 11812
spec 15640 639 15641
+ 9008 127
= 15643 1
+ 7848 112
+ 9008 112
= 15645 15646
imp 357 2433
imp 121 15648
spec 214 5 2276
spec 15649 1 15650
= 736 634
imp 15652 89
all 15653
imp 15654 89
+ 1376 112
= 15656 586
+ 7848 127
= 15658 586
imp 15659 204
imp 15657 15660
imp 5068 15661
+ 973 127
= 15663 593
+ 9404 442
= 15665 593
imp 15666 204
imp 15664 15667
imp 5202 15668
all 15669
= 2161 903
imp 15671 89
all 15672
imp 15673 89
+ 939 442
= 15675 761
+ 9248 17
= 15677 761
imp 15678 204
imp 15676 15679
imp 15674 15680
all 15681
all 15682
+ 904 112
= 15684 794
* 903 1
+ 15686 17
= 15687 794
imp 15688 204
imp 15685 15689
imp 6011 15690
all 15691
all 15692
all 15693
= 640 894
= 643 894
imp 15696 204
imp 15695 15697
imp 638 15698
all 15699
all 15700
all 15701
all 15702
spec 652 442 2276
spec 15703 127 15704
spec 15694 17 15705
spec 15683 112 15706
spec 15670 1 15707
spec 15662 5 15708
mp 15655 15709 2276
mp 644 15710 2276
mp 641 15711 2276
mp 108 15651 15712
= 15643 586
= 15645 586
imp 15715 357
imp 15714 15716
imp 5688 15717
+ 973 442
= 15719 593
+ 9404 127
= 15721 593
imp 15722 204
imp 15720 15723
imp 5818 15724
all 15725
+ 939 586
= 15727 761
imp 15728 15679
imp 5917 15729
all 15730
all 15731
spec 15694 112 15705
spec 15732 17 15733
spec 15726 5 15734
spec 15718 1 15735
mp 638 15736 2276
mp 641 15737 2276
mp 644 15738 2276
mp 204 15713 15739
subst 3253 5 1 15740 3527
subst 2389 1 5 15741 2391
refl 15637
law 15743
subst 15647 5 1 15742 15744
= 1 15656
refl 643
law 15747
subst 15746 643 442 2276 15748
subst 11674 643 15637 15745 15749
subst 15644 442 15637 15750 2276
mp 15638 15642 15751
mp 5543 2276 15752
intro 15753
gen 15754
mp 15636 2276 15755
intro 15756
dne 15757
mp 37 2276 15758
intro 15759
gen 15760
mp 661 2276 15761
intro 15762
dne 15763
intro 15764
mp 669 2276 2276
intro 15766
intro 15767
mp 671 2276 15768
intro 15769
dne 15770
mp 669 15765 15771
intro 15772
mp 380 2276 2276
intro 15774
intro 15775
mp 671 2276 15776
intro 15777
dne 15778
mp 380 15773 15779
intro 15780
mp 672 15781 2276
intro 15782
mp 662 2276 2276
intro 15784
intro 15785
mp 664 2276 15786
intro 15787
dne 15788
mp 662 15783 15789
intro 15790
mp 657 2276 2276
intro 15792
intro 15793
mp 664 2276 15794
intro 15795
dne 15796
mp 657 15791 15797
intro 15798
mp 665 15799 2276
intro 15800
intro 15801
gen 15802
gen 15803
gen 15804
gen 15805
mp 678 15634 15806
intro 15807
s 15643
+ 15809 1
= 15810 15643
imp 15811 89
all 15812
imp 15813 89
spec 181 640 2276
+ 15656 1
= 15816 15643
imp 15817 89
all 15818
imp 15819 89
= 15810 15656
imp 15821 89
all 15822
imp 15823 89
+ 9011 442
s 15825
+ 15826 1
+ 9007 127
= 15827 15828
imp 15829 89
all 15830
imp 15831 89
+ 15828 1
= 15833 5
imp 15834 89
all 15835
imp 15836 89
= 15827 5
imp 15838 89
all 15839
imp 15840 89
imp 15837 15841
imp 15832 15842
* 938 127
+ 15844 586
s 15845
+ 15846 1
= 15847 17
imp 15848 89
all 15849
imp 15850 89
= 15847 5
imp 15852 89
all 15853
imp 15854 89
imp 108 15855
imp 15851 15856
all 15857
s 640
spec 125 15859 2276
spec 15858 643 15860
spec 15843 640 15861
+ 9008 634
+ 15863 1
= 15864 15656
imp 15865 89
all 15866
imp 15867 89
= 15810 15863
imp 15869 89
all 15870
imp 15871 89
+ 9011 844
= 15827 15873
imp 15874 89
all 15875
imp 15876 89
+ 15873 1
= 15878 5
imp 15879 89
all 15880
imp 15881 89
imp 15882 15841
imp 15877 15883
+ 639 632
spec 15858 15885 15860
spec 15884 643 15886
+ 9008 632
+ 15888 1
= 15889 15863
imp 15890 89
all 15891
imp 15892 89
= 15810 15888
imp 15894 89
all 15895
imp 15896 89
+ 9011 634
= 15827 15898
imp 15899 89
all 15900
imp 15901 89
+ 15898 1
= 15903 5
imp 15904 89
all 15905
imp 15906 89
imp 15907 15841
imp 15902 15908
+ 639 376
spec 15858 15910 15860
spec 15909 15885 15911
= 15859 15910
= 15809 1
imp 15914 15841
spec 110 15859 2276
spec 15915 15910 15916
= 1 15888
addS 639 112
law 15919
refl 15910
law 15921
subst 15918 15910 15859 15920 15922
mp 15913 15917 15923
mp 15897 15912 15924
+ 9008 1
= 15926 9008
imp 15927 89
all 15928
imp 15929 89
+ 9011 1
= 15931 9011
imp 15932 89
all 15933
imp 15934 89
+ 9011 5
= 15903 15936
imp 15937 89
all 15938
imp 15939 89
imp 2828 15940
imp 15935 15941
+ 15844 1
= 15943 15844
imp 15944 89
all 15945
imp 15946 89
+ 15844 17
+ 15948 1
+ 15844 5
= 15949 15950
imp 15951 89
all 15952
imp 15953 89
imp 108 15954
imp 15947 15955
all 15956
+ 13939 1
= 15958 112
imp 15959 89
all 15960
imp 15961 89
+ 13939 17
+ 15963 1
= 15964 135
imp 15965 89
all 15966
imp 15967 89
imp 108 15968
imp 15962 15969
all 15970
all 15971
spec 144 639 2276
spec 15972 639 15973
spec 15957 376 15974
spec 15942 632 15975
spec 92 639 2276
mp 15930 15976 15977
mp 638 15978 2276
mp 15893 15925 15979
mp 15872 15887 15980
+ 1376 1
= 15982 15656
imp 15983 89
all 15984
imp 15985 89
= 15864 1376
imp 15987 89
all 15988
imp 15989 89
= 15878 9007
imp 15991 89
all 15992
imp 15993 89
+ 9007 1
= 15995 5
imp 15996 89
all 15997
imp 15998 89
imp 15999 15882
imp 15994 16000
+ 15844 938
+ 16002 1
= 16003 17
imp 16004 89
all 16005
imp 16006 89
= 16003 5
imp 16008 89
all 16009
imp 16010 89
imp 108 16011
imp 16007 16012
all 16013
spec 125 15885 2276
spec 16014 642 16015
spec 16001 643 16016
* 634 168
+ 16018 1
= 16019 1376
imp 16020 89
all 16021
imp 16022 89
= 15864 16018
imp 16024 89
all 16025
imp 16026 89
* 844 376
= 15878 16028
imp 16029 89
all 16030
imp 16031 89
+ 16028 1
= 16033 5
imp 16034 89
all 16035
imp 16036 89
imp 16037 15882
imp 16032 16038
* 632 6
spec 16014 16040 16015
spec 16039 642 16041
= 15885 16040
= 15863 1
imp 16044 15882
spec 110 15885 2276
spec 16045 16040 16046
= 1 16018
mulS 632 5
law 16049
refl 16040
law 16051
subst 16048 16040 15885 16050 16052
mp 16043 16047 16053
mp 16027 16042 16054
= 16033 973
imp 16056 89
all 16057
imp 16058 89
imp 12363 16059
imp 12526 16060
= 1097 938
imp 16062 89
all 16063
imp 16064 89
+ 7851 1
= 16066 939
imp 16067 89
all 16068
imp 16069 89
imp 108 16070
imp 16065 16071
all 16072
* 903 17
+ 16074 1
= 16075 148
imp 16076 89
all 16077
imp 16078 89
imp 108 16079
imp 5269 16080
all 16081
all 16082
spec 157 632 2276
spec 16083 632 16084
spec 16073 6 16085
spec 16061 1 16086
mp 12522 16087 12560
mp 186 16088 2276
mp 16023 16055 16089
mp 15990 16017 16090
= 643 643
spec 15984 17 2276
mp 16092 16093 15748
intro 16094
mp 15986 16091 16095
mp 15868 15981 16096
mp 15824 15862 16097
= 643 640
= 15656 1
imp 16100 15837
spec 110 643 2276
spec 16101 640 16102
= 1 15643
refl 640
law 16105
subst 16104 640 442 2276 16106
subst 16100 442 640 16107 2276
mp 16099 16103 16108
mp 15820 16098 16109
mp 15814 15815 16110
intro 16111
mp 186 16112 12755
intro 16113
dne 16114
intro 16115
intro 16116
intro 16117
gen 16118
gen 16119
gen 16120
gen 16121
gen 16122
gen 16123
mp 653 15808 16124
intro 16125
+ 5 265
= 16127 127
spec 2335 265 2276
* 5 502
+ 17 16130
= 16131 1
= 25 42
spec 15 5 2276
spec 16133 265 16134
subst 16132 266 127 15609 16135
mp 16128 16129 16136
intro 16137
mp 2337 2276 16138
intro 16139
gen 16140
mp 269 15604 16141
intro 16142
dne 16143
intro 16144
gen 16145
gen 16146
gen 16147
gen 16148
mp 631 16126 16149
intro 16150
* 6 442
s 16152
* 16153 1
* 14888 17
s 16155
= 16154 16156
imp 16157 89
all 16158
imp 16159 89
imp 6342 16160
all 16161
imp 16162 89
all 16163
imp 204 446
imp 322 16165
all 16166
* 6 586
s 16168
* 16169 1
* 13550 17
s 16171
= 16170 16172
imp 16173 89
all 16174
imp 16175 89
imp 497 16176
all 16177
imp 16178 89
all 16179
imp 16180 89
imp 16167 16181
imp 437 16182
spec 516 17 2276
spec 16183 5 16184
mp 567 16185 2276
mp 574 16186 2276
+ 14893 112
= 5 16188
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 15467 16193
imp 16194 89
imp 770 14553
imp 754 16196
all 16197
all 16198
imp 16199 89
imp 16195 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
s 15606
* 501 442
+ 16207 17
* 16206 16208
+ 442 16209
= 16210 536
imp 16211 89
all 16212
imp 16213 89
imp 16214 89
imp 534 16215
imp 16216 89
* 14919 112
s 16218
* 14918 593
+ 16220 127
* 16219 16221
+ 593 16222
= 16223 595
imp 16224 89
all 16225
imp 16226 89
imp 16227 89
imp 592 16228
imp 16229 89
imp 602 16230
imp 585 16231
all 16232
all 16233
imp 16234 89
imp 16217 16235
imp 16236 89
s 395
* 259 127
+ 16239 5
* 16238 16240
+ 127 16241
spec 16203 16242 2276
= 25 501
imp 16244 89
all 16245
imp 16246 89
imp 121 13773
spec 175 5 2276
spec 16248 259 16249
= 128 501
imp 16251 89
all 16252
imp 16253 89
imp 3134 121
imp 4984 16255
= 128 17
imp 16257 89
all 16258
imp 16259 89
imp 108 706
imp 16260 16261
all 16262
spec 125 5 2276
spec 16263 112 16264
spec 16256 259 16265
mp 4736 16266 2276
= 3120 501
imp 16268 89
all 16269
imp 16270 89
= 2167 3176
imp 16272 89
all 16273
imp 16274 89
imp 3185 3134
imp 16275 16276
= 1104 17
imp 16278 89
all 16279
imp 16280 89
imp 108 14360
imp 16281 16282
all 16283
spec 125 112 2276
spec 16284 3105 16285
spec 16277 259 16286
= 112 3105
imp 6857 3134
spec 110 112 2276
spec 16289 3105 16290
= 1 3115
spec 56 112 2276
refl 3105
law 16294
subst 16292 3105 112 16293 16295
mp 16288 16291 16296
mp 3119 16287 16297
= 3177 639
imp 16299 89
all 16300
imp 16301 89
imp 3134 16302
imp 7710 16303
= 309 634
imp 16305 89
all 16306
imp 16307 89
= 3203 1376
imp 16309 89
all 16310
imp 16311 89
imp 108 16312
imp 16308 16313
all 16314
spec 3211 168 3212
spec 16315 112 16316
spec 16304 112 16317
mp 7706 16318 7719
spec 92 112 2276
mp 6175 16319 16320
mp 16271 16298 16321
mp 16254 16267 16322
mp 16247 16250 16323
mp 534 2276 16324
* 1 16240
+ 16326 127
* 16327 260
+ 16328 5
= 16242 16329
spec 16212 16327 2276
s 544
* 16332 16208
+ 442 16333
* 1 16208
+ 16335 442
* 16336 502
+ 16337 17
= 16334 16338
s 15468
* 14887 586
+ 16341 5
* 16340 16342
+ 586 16343
* 1 16342
+ 16345 586
* 16346 14888
+ 16347 5
= 16344 16348
all 16349
s 15491
* 14918 17
+ 16352 5
* 16351 16353
+ 17 16354
* 1 16353
+ 16356 17
* 16357 14919
+ 16358 5
= 16355 16359
all 16360
all 16361
spec 529 259 2276
spec 16362 127 16363
spec 16350 5 16364
spec 16339 1 16365
mp 16330 16331 16366
intro 16367
mp 16214 16325 16368
intro 16369
mp 16217 2276 16370
= 15546 16222
imp 16372 89
all 16373
imp 16374 89
* 14099 1
= 16376 5
imp 16377 89
all 16378
imp 16379 89
+ 761 5
= 16381 14136
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 14135 16386
imp 16387 89
imp 16380 16388
imp 14143 16389
+ 16341 112
* 16156 16391
= 169 14145
imp 16393 89
all 16394
imp 16395 89
+ 14150 17
= 794 16397
imp 16398 89
all 16399
imp 16400 89
imp 16401 89
imp 16396 16402
imp 16403 89
* 14145 1
= 16405 5
imp 16406 89
all 16407
imp 16408 89
+ 794 5
= 16410 16397
imp 16411 89
all 16412
imp 16413 89
imp 16414 89
imp 16396 16415
imp 16416 89
imp 16409 16417
imp 16404 16418
all 16419
= 169 14672
imp 16421 89
all 16422
imp 16423 89
+ 14677 17
= 894 16425
imp 16426 89
all 16427
imp 16428 89
imp 16429 89
imp 16424 16430
imp 16431 89
* 14672 1
= 16433 5
imp 16434 89
all 16435
imp 16436 89
+ 894 5
= 16438 16425
imp 16439 89
all 16440
imp 16441 89
imp 16442 89
imp 16424 16443
imp 16444 89
imp 16437 16445
imp 16432 16446
all 16447
all 16448
= 1035 536
imp 16450 89
all 16451
imp 16452 89
imp 16453 89
imp 534 16454
imp 16455 89
+ 1035 5
= 16457 536
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 534 16462
imp 16463 89
imp 548 16464
imp 16456 16465
all 16466
all 16467
all 16468
spec 562 586 2276
spec 16469 442 16470
spec 16449 5 16471
spec 16420 1 16472
spec 16390 16392 16473
mp 602 16474 2276
= 15546 16219
imp 16476 89
all 16477
imp 16478 89
* 844 593
s 16480
* 16481 127
s 16482
= 16376 16483
imp 16484 89
all 16485
imp 16486 89
* 16483 5
= 16376 16488
imp 16489 89
all 16490
imp 16491 89
imp 16487 16492
= 16405 17
imp 16494 89
all 16495
imp 16496 89
= 16405 69
imp 16498 89
all 16499
imp 16500 89
imp 16497 16501
all 16502
spec 342 16153 2276
spec 16503 16156 16504
spec 16493 16391 16505
= 7 586
imp 16507 89
all 16508
imp 16509 89
* 6 593
s 16511
* 16512 1
= 16513 16483
imp 16514 89
all 16515
imp 16516 89
imp 16510 16517
spec 16518 5 2276
mp 585 16519 2276
mp 16479 16506 16520
mp 16375 16475 16521
intro 16522
intro 16523
gen 16524
gen 16525
mp 16234 16371 16526
intro 16527
mp 16237 16243 16528
intro 16529
mp 16205 2276 16530
intro 16531
gen 16532
mp 16164 16187 16533
intro 16534
dne 16535
intro 16536
intro 16537
intro 16538
gen 16539
gen 16540
gen 16541
gen 16542
mp 626 16151 16543
intro 16544
mp 534 2276 2276
intro 16546
intro 16547
mp 542 2276 16548
intro 16549
dne 16550
mp 534 2276 16551
mp 540 2276 2276
intro 16553
intro 16554
mp 542 2276 16555
intro 16556
dne 16557
+ 586 17
= 16559 16188
imp 16560 89
all 16561
imp 16562 89
= 15468 17
imp 16564 89
all 16565
+ 14924 127
= 1467 16567
imp 16568 89
all 16569
imp 16570 89
* 8 14888
+ 16572 112
= 16559 16573
spec 16569 8 2276
* 18 14919
+ 16576 127
= 14598 16577
* 5 14888
+ 16579 112
subst 11512 586 16580 2276 11621
* 17 14919
+ 16582 127
+ 16583 1
= 16584 16577
* 14919 5
= 1 16586
refl 15468
law 16588
subst 16587 15468 17 2276 16589
subst 3867 17 15468 16590 3869
+ 16583 16586
= 16592 1
* 1 9672
+ 6882 112
+ 9673 16595
+ 5 16596
+ 10199 16597
+ 16594 16598
+ 1 16599
= 1 16577
= 16577 1
+ 9673 6882
+ 5 16603
+ 10199 16604
+ 16594 16605
+ 1 16606
+ 16607 112
+ 9693 6884
+ 17 16609
+ 7535 16610
+ 10903 16611
+ 5 16612
+ 16613 127
= 16614 1
+ 16606 112
+ 1 16616
+ 16612 127
+ 5 16618
= 16619 8
= 16618 1
+ 16605 112
+ 16594 16622
+ 16611 127
+ 10903 16624
+ 10903 1
= 16625 16626
= 16624 1
+ 16604 112
+ 10199 16629
+ 16610 127
+ 7535 16631
+ 7535 1
= 16632 16633
= 16631 1
+ 16603 112
+ 5 16636
+ 16609 127
+ 17 16638
= 16639 25
+ 16609 1
+ 6884 1
+ 9693 16642
= 16641 16643
+ 9829 5
+ 16645 1
+ 9829 8
= 16646 16647
all 16648
spec 23 9673 2276
spec 16649 6882 16650
spec 16644 112 16651
refl 16637
law 16653
subst 16640 16636 16596 16652 16654
+ 16610 1
+ 17 16641
= 16656 16657
+ 112 8
= 159 16659
all 16660
spec 23 5 2276
spec 16661 16603 16662
spec 16658 112 16663
subst 16635 16637 16597 16655 16664
refl 16630
law 16666
subst 16634 16629 16597 16665 16667
+ 16611 1
+ 7535 16656
= 16669 16670
+ 7537 5
+ 16672 1
+ 7537 8
= 16673 16674
all 16675
spec 23 10199 2276
spec 16676 16604 16677
spec 16671 112 16678
subst 16628 16630 16598 16668 16679
refl 16623
law 16681
subst 16627 16622 16598 16680 16682
+ 16612 1
+ 10903 16669
= 16684 16685
+ 10910 5
+ 16687 1
+ 10910 8
= 16688 16689
all 16690
spec 23 16594 2276
spec 16691 16605 16692
spec 16686 112 16693
subst 16621 16623 16599 16683 16694
refl 16617
law 16696
subst 16620 16616 16599 16695 16697
+ 16613 1
+ 5 16684
= 16699 16700
spec 23 1 2276
spec 22 16606 16702
spec 16701 112 16703
subst 16615 16617 16600 16698 16704
= 16577 11803
= 16576 1
+ 9672 442
+ 51 16708
* 13 16709
+ 5 17
+ 9664 586
+ 51 16712
* 16711 16713
= 16714 1
+ 16594 10199
+ 1 16716
+ 16717 16604
+ 10903 7535
+ 5 16719
+ 16720 16610
= 16721 1
+ 16716 16604
+ 1 16723
+ 16719 16610
+ 5 16725
= 16726 8
+ 16719 1
+ 10903 16633
= 16728 16729
spec 16691 10199 16692
spec 16730 16604 16731
refl 16724
law 16733
subst 16727 16723 16606 16732 16734
+ 16720 1
+ 5 16728
= 16736 16737
spec 22 16716 16702
spec 16738 16604 16739
subst 16722 16724 16607 16735 16740
* 1 16709
* 5 16709
+ 16742 16743
* 5 16713
* 17 16713
+ 16745 16746
= 16747 1
+ 16717 16743
+ 16720 16746
= 16750 16736
= 16746 1
* 5 16708
+ 6782 16753
* 17 51
* 17 16712
+ 16755 16756
= 16757 1
+ 5 16753
+ 17 16756
= 16760 25
+ 9664 1
* 17 16762
+ 9693 70
= 16763 16764
spec 10851 9672 10852
spec 16765 442 16766
refl 16759
law 16768
subst 16761 16753 16603 16767 16769
+ 1 16756
= 16757 16771
spec 53 5 2276
refl 16754
law 16774
subst 16772 6782 5 16773 16775
subst 16758 16759 16604 16770 16776
* 17 309
+ 16755 70
= 16778 16779
spec 10851 51 10852
spec 16780 16708 16781
subst 16752 16754 16604 16777 16782
refl 16749
law 16784
subst 16751 16743 16604 16783 16785
+ 1 16746
= 16747 16787
= 16745 1
* 1 16708
+ 52 16790
* 5 16712
+ 6782 16792
= 16793 1
+ 1 16790
+ 5 16792
= 16796 8
* 5 16762
+ 10903 59
= 16798 16799
spec 74 1 2276
spec 73 9672 16801
spec 16800 442 16802
refl 16795
law 16804
subst 16797 16790 16716 16803 16805
+ 1 16792
= 16793 16807
refl 16791
law 16809
subst 16808 52 1 6785 16810
subst 16794 16795 16717 16806 16811
* 5 309
+ 6782 59
= 16813 16814
spec 73 51 16801
spec 16815 16708 16816
subst 16789 16791 16717 16812 16817
refl 16744
law 16819
subst 16788 16742 16717 16818 16820
subst 16748 16749 16718 16786 16821
* 16711 1
+ 59 70
= 16823 16824
spec 80 1 2276
spec 79 5 16826
spec 16825 16709 16827
subst 16715 16744 16718 16822 16828
subst 16715 16718 16607 16741 16829
* 13 14888
* 16711 14919
= 16832 16823
= 14919 1
+ 16708 51
+ 16712 51
= 16836 1
+ 9672 8806
+ 9664 309
+ 51 16762
= 16839 16840
+ 9695 8
+ 9695 1
+ 5 16843
= 16842 16844
all 16845
spec 34 9672 2276
spec 16846 51 16847
spec 16841 442 16848
+ 9672 8835
+ 9664 8701
= 16851 16762
refl 16850
law 16853
subst 16852 8835 8806 8838 16854
+ 16712 1
+ 9664 1104
= 16856 16857
+ 9695 5
+ 16859 1
= 16860 16842
all 16861
spec 23 9672 2276
spec 16862 442 16863
spec 16858 51 16864
subst 16837 16850 16838 16855 16865
subst 16837 16838 16709 16849 16866
s 16708
= 1 16836
+ 16708 0
s 16870
+ 16712 0
s 16872
= 16873 193
add0 16708
law 16875
refl 16871
law 16877
subst 16874 16870 16708 16876 16878
addS 16708 0
law 16880
subst 16837 16871 16868 16879 16881
refl 16835
law 16883
subst 16869 16835 16868 16882 16884
= 14919 193
= 14918 1
+ 51 127
* 16888 442
* 8806 586
= 16890 1
+ 442 9672
spec 8836 9672 8837
+ 3176 9672
* 51 586
+ 16895 9664
+ 1 9664
= 16896 16897
spec 56 442 2276
refl 16894
law 16900
subst 16898 3176 442 16899 16901
= 10858 10860
spec 9094 127 9095
spec 16903 442 16904
subst 16891 16894 16892 16902 16905
subst 16891 16892 16708 16893 16906
= 14918 6875
= 634 1
+ 127 51
spec 11312 51 11313
= 1 8835
= 8835 1
s 6609
= 8842 193
add0 127
law 16916
refl 16914
law 16918
subst 16915 6609 127 16917 16919
addS 127 0
law 16921
subst 16913 16914 632 16920 16922
refl 16910
law 16924
subst 16912 16910 632 16923 16925
subst 16909 16910 16888 16911 16926
refl 14887
law 16928
subst 16908 632 16888 16927 16929
subst 16887 16889 16708 16907 16930
refl 14888
law 16932
subst 16886 14887 16708 16931 16933
subst 16834 16868 16835 16885 16934
subst 16834 16835 16709 16867 16935
refl 16831
law 16937
subst 16833 14888 16709 16936 16938
= 16576 14924
spec 16133 1 16134
refl 16572
law 16942
subst 16940 8 13 16941 16943
subst 16707 16831 16710 16939 16944
subst 16707 16710 16607 16830 16945
refl 16573
law 16947
subst 16706 16572 16607 16946 16948
subst 16602 16608 16600 16705 16949
subst 16601 16573 16600 16950 16948
+ 16597 16717
+ 6884 127
+ 9693 16953
+ 17 16954
+ 16955 16720
= 16956 1
+ 10199 16596
+ 16594 16958
+ 1 16959
+ 5 16960
+ 7535 16954
+ 10903 16962
+ 5 16963
+ 17 16964
= 16965 1
+ 5 16959
+ 1 16967
+ 17 16963
+ 5 16969
= 16970 8
= 16969 1
+ 5 16958
+ 16594 16973
+ 17 16962
+ 10903 16975
= 16976 16626
+ 17 16633
+ 7535 25
= 16978 16979
+ 5 113
= 16659 16981
all 16982
spec 34 5 2276
spec 16983 10199 16984
spec 16980 16596 16985
refl 16974
law 16987
subst 16977 16973 16598 16986 16988
+ 17 16626
+ 10903 25
= 16990 16991
spec 16983 16594 16984
spec 16992 16958 16993
subst 16972 16974 16599 16989 16994
refl 16968
law 16996
subst 16971 16967 16599 16995 16997
spec 16983 1 16984
spec 32 16959 16999
subst 16966 16968 16600 16998 17000
+ 16596 16717
+ 5 17002
+ 16954 16720
+ 17 17004
= 17005 25
= 17004 1
+ 10199 16595
+ 16594 17008
+ 1 17009
+ 9673 17010
+ 7535 16953
+ 10903 17012
+ 5 17013
+ 9693 17014
= 17015 1
+ 9673 17009
+ 1 17017
+ 9693 17013
+ 5 17019
= 17020 8
= 17019 1
+ 9673 17008
+ 16594 17023
+ 9693 17012
+ 10903 17025
= 17026 16626
+ 9693 16633
+ 9693 1
+ 7535 17029
= 17028 17030
+ 9829 1
+ 5 17032
= 16647 17033
all 17034
spec 34 9673 2276
spec 17035 10199 17036
spec 17031 16595 17037
refl 17024
law 17039
subst 17027 17023 16958 17038 17040
+ 9693 16626
+ 10903 17029
= 17042 17043
spec 17035 16594 17036
spec 17044 17008 17045
subst 17022 17024 16959 17041 17046
refl 17018
law 17048
subst 17021 17017 16959 17047 17049
+ 9693 8
+ 5 17029
= 17051 17052
spec 17035 1 17036
spec 17053 17009 17054
subst 17016 17018 16960 17050 17055
+ 16595 16717
+ 9673 17057
+ 16953 16720
+ 9693 17059
= 17060 17029
= 17059 1
+ 10199 112
+ 16594 17063
+ 1 17064
+ 6882 17065
+ 7535 127
+ 10903 17067
+ 5 17068
+ 6884 17069
= 17070 1
+ 6882 17064
+ 1 17072
+ 6884 17068
+ 5 17074
= 17075 8
= 17074 1
+ 6882 17063
+ 16594 17078
+ 6884 17067
+ 10903 17080
= 17081 16626
+ 6884 16633
+ 7535 16642
= 17083 17084
+ 9123 8
+ 5 9139
= 17086 17087
all 17088
spec 34 6882 2276
spec 17089 10199 17090
spec 17085 112 17091
refl 17079
law 17093
subst 17082 17078 17008 17092 17094
+ 6884 16626
+ 10903 16642
= 17096 17097
spec 17089 16594 17090
spec 17098 17063 17099
subst 17077 17079 17009 17095 17100
refl 17073
law 17102
subst 17076 17072 17009 17101 17103
+ 6884 8
+ 5 16642
= 17105 17106
spec 17089 1 17090
spec 17107 17064 17108
subst 17071 17073 17010 17104 17109
+ 112 16717
+ 6882 17111
+ 127 16720
+ 6884 17113
= 17114 16642
= 17113 1
+ 112 16716
+ 1 17117
+ 127 16719
+ 5 17119
= 17120 8
= 17119 1
+ 112 10199
+ 16594 17123
+ 127 7535
+ 10903 17125
= 17126 16626
= 128 11803
spec 15 112 2276
spec 17128 10199 17129
refl 17124
law 17131
subst 17127 17123 17063 17130 17132
+ 127 16626
+ 10903 128
= 17134 17135
+ 442 8
+ 5 2167
= 17137 17138
all 17139
spec 34 112 2276
spec 17140 16594 17141
spec 17136 10199 17142
subst 17122 17124 17064 17133 17143
refl 17118
law 17145
subst 17121 17117 17064 17144 17146
+ 5 128
= 9167 17148
spec 17140 1 17141
spec 17149 16716 17150
subst 17116 17118 17065 17147 17151
refl 17112
law 17153
subst 17115 17111 17065 17152 17154
+ 16953 1
+ 6884 128
= 17156 17157
+ 9123 5
+ 17159 1
= 17160 17086
all 17161
spec 23 6882 2276
spec 17162 112 17163
spec 17158 16717 17164
subst 17062 17112 17066 17155 17165
subst 17062 17066 17010 17110 17166
refl 17058
law 17168
subst 17061 17057 17010 17167 17169
+ 16954 1
+ 9693 17156
= 17171 17172
spec 16649 16595 16650
spec 17173 16717 17174
subst 17007 17058 17011 17170 17175
subst 17007 17011 16960 17056 17176
refl 17003
law 17178
subst 17006 17002 16960 17177 17179
+ 16955 1
+ 17 17171
= 17181 17182
spec 16661 16596 16662
spec 17183 16717 17184
subst 16957 17003 16961 17180 17185
subst 16957 16961 16600 17001 17186
+ 16597 15468
+ 16955 16586
= 17189 17181
= 16586 1
* 16709 1
* 16713 5
= 17193 1
* 16708 1
+ 55 17195
* 16712 5
+ 240 17197
= 17198 1
+ 1 17195
+ 5 17197
= 17201 8
= 17197 1
* 9672 1
+ 17204 10207
* 9664 5
+ 17206 7543
= 17207 1
+ 16594 10207
+ 10903 7543
= 17210 16626
refl 17209
law 17212
subst 17211 10207 10199 10212 17213
= 17207 10867
= 17206 1
* 127 10199
* 442 7535
= 17218 1
* 10248 442
* 6882 1
* 5 10207
= 17221 17222
spec 85 127 10204
spec 17223 442 17224
* 3634 442
* 6895 586
= 17227 6875
= 10207 10199
spec 66 127 2276
spec 17229 1 17230
refl 17226
law 17232
subst 17228 3634 10248 17231 17233
= 1 17227
spec 10582 1 10583
spec 10155 442 17236
subst 17235 17226 17217 17237 17233
subst 17219 17226 17220 17234 17238
subst 17219 17220 16594 17225 17239
* 127 10207
* 442 7543
= 17242 10207
refl 17241
law 17244
subst 17243 10207 10199 10212 17245
spec 11077 1 11078
subst 17216 17241 17217 17246 17247
subst 17216 17217 16594 17240 17248
refl 17205
law 17250
subst 17215 17204 16594 17249 17251
subst 17208 17209 16716 17214 17252
* 16712 1
+ 11075 6849
= 17254 17255
* 16859 1
+ 11101 59
= 17257 17258
all 17259
spec 80 9672 2276
spec 17260 442 17261
spec 17256 1 17262
subst 17203 17205 16716 17253 17263
refl 17200
law 17265
subst 17202 17195 16716 17264 17266
+ 1 17197
= 17198 17268
refl 17196
law 17270
subst 17269 55 1 10869 17271
subst 17199 17200 16717 17267 17272
* 16713 1
+ 55 17254
= 17274 17275
spec 9094 16708 9095
spec 17276 1 17277
subst 17194 17196 16717 17273 17278
= 16586 64
subst 17280 14888 16709 16936 16589
subst 17191 17192 16717 17279 17281
refl 17188
law 17283
subst 17190 15468 16717 17282 17284
+ 1 16586
= 16592 17286
= 16583 1
= 16583 11803
= 16582 1
= 16582 70
refl 16579
law 17292
subst 17291 14888 16709 16936 17293
subst 17290 16743 16604 16783 17294
refl 16580
law 17296
subst 17289 16579 16604 17295 17297
subst 17288 16629 16597 16665 17298
+ 16580 15468
refl 17300
law 17301
subst 17287 16580 16597 17299 17302
subst 16593 17188 16952 17285 17303
subst 16593 16952 16600 17187 17304
subst 16593 16600 16573 16951 17305
subst 16585 15468 17 16591 17306
subst 16578 16580 586 16581 17307
mp 16574 16575 17308
intro 17309
mp 16571 2276 17310
intro 17311
gen 17312
mp 16566 2276 17313
intro 17314
dne 17315
mp 16563 2276 17316
intro 17317
gen 17318
mp 539 16558 17319
intro 17320
dne 17321
mp 553 16552 17322
intro 17323
intro 17324
intro 17325
gen 17326
gen 17327
gen 17328
gen 17329
gen 17330
mp 563 16545 17331
intro 17332
+ 3549 17
* 737 17334
+ 112 17335
= 17336 1
* 1 6867
* 112 112
* 17 17339
* 1 17340
+ 17 6867
+ 5 17342
+ 17341 17343
+ 17338 17344
+ 9660 17345
+ 64 17346
* 5 17334
+ 17348 112
* 17349 632
+ 17350 17
= 1 17351
= 17351 1
+ 17341 17342
+ 17338 17354
+ 9660 17355
+ 64 17356
+ 17357 5
* 112 127
* 5 17359
* 127 127
* 112 17361
* 5 17362
+ 112 17359
+ 17363 17364
+ 17360 17365
+ 9705 17366
+ 6865 17367
+ 17368 17
= 17369 1
+ 17356 5
+ 64 17371
+ 17367 17
+ 6865 17373
= 17374 10423
= 17373 1
+ 17355 5
+ 9660 17377
+ 17366 17
+ 9705 17379
= 17380 9734
= 17379 1
+ 17354 5
+ 17338 17383
+ 17365 17
+ 17360 17385
+ 17360 1
= 17386 17387
= 17385 1
+ 17342 5
+ 17341 17390
+ 17364 17
+ 17363 17392
+ 17363 1
= 17393 17394
= 17392 1
+ 5 6867
+ 17 17397
+ 112 25
+ 17 113
= 17399 17400
all 17149
spec 34 17 2276
spec 17402 5 17403
spec 17401 6867 17404
+ 17 10401
+ 17359 17
+ 112 17407
= 17408 113
+ 17359 1
+ 1 17359
= 17410 17411
spec 15 6867 2276
spec 17412 5 17413
refl 17406
law 17415
subst 17409 10401 17397 17414 17416
+ 17364 1
+ 112 17410
= 17418 17419
spec 9169 6867 9170
spec 17420 5 17421
subst 17396 17406 17398 17417 17422
subst 17396 17398 17343 17405 17423
refl 17391
law 17425
subst 17395 17390 17343 17424 17426
+ 17365 1
+ 17363 17418
= 17428 17429
* 442 442
* 127 17431
* 17 17432
+ 17433 5
+ 17434 1
+ 17433 8
= 17435 17436
all 17437
spec 23 17341 2276
spec 17438 17342 17439
spec 17430 5 17440
subst 17389 17391 17344 17427 17441
refl 17384
law 17443
subst 17388 17383 17344 17442 17444
+ 17366 1
+ 17360 17428
= 17446 17447
* 17 9672
+ 17449 5
+ 17450 1
+ 17449 8
= 17451 17452
all 17453
spec 23 17338 2276
spec 17454 17354 17455
spec 17448 5 17456
subst 17382 17384 17345 17445 17457
refl 17378
law 17459
subst 17381 17377 17345 17458 17460
+ 17367 1
+ 9705 17446
= 17462 17463
spec 10110 17355 10111
spec 17464 5 17465
subst 17376 17378 17346 17461 17466
refl 17372
law 17468
subst 17375 17371 17346 17467 17469
+ 17368 1
+ 6865 17462
= 17471 17472
spec 11332 17356 11333
spec 17473 5 17474
subst 17370 17372 17347 17470 17475
= 17351 42
= 17350 1
+ 17338 17
+ 64 17479
+ 51 112
* 17480 17481
+ 17360 112
+ 6865 17483
* 17484 16888
= 17485 1
+ 64 9660
+ 17487 17355
+ 6865 9705
+ 17489 1
+ 6865 9734
= 17490 17491
spec 11332 9660 11333
spec 17492 17355 17493
* 64 17481
* 17479 17481
+ 17495 17496
* 6865 16888
* 17483 16888
+ 17498 17499
= 17500 1
+ 17487 17496
+ 17489 17499
= 17503 17490
= 17499 1
+ 17338 17341
+ 17506 17342
+ 17360 17363
+ 17508 1
+ 17360 17394
= 17509 17510
spec 17454 17341 17455
spec 17511 17342 17512
* 17338 17481
* 17 17481
+ 17514 17515
* 17360 16888
* 112 16888
+ 17517 17518
= 17519 1
+ 17506 17515
+ 17508 17518
= 17522 17509
= 17518 1
+ 16755 6867
* 112 51
+ 17526 17359
= 17527 17411
spec 53 17 2276
refl 17525
law 17530
subst 17528 16755 17 17529 17531
* 112 309
+ 17526 331
= 17533 17534
* 127 8
* 127 5
+ 17537 3634
= 17536 17538
all 17539
spec 74 17 2276
spec 17540 51 17541
spec 17535 112 17542
subst 17524 17525 17342 17532 17543
refl 17521
law 17545
subst 17523 17515 17342 17544 17546
+ 1 17518
= 17519 17548
= 17517 1
* 17338 51
* 17338 112
+ 17551 17552
* 17360 51
* 17360 127
+ 17554 17555
= 17556 1
+ 17338 17552
+ 17360 17555
= 17559 17387
= 17555 1
* 6867 112
* 1 17562
* 17359 127
* 5 17564
= 17565 59
* 17359 1
* 112 3634
= 17567 17568
* 17537 1
* 127 59
= 17570 17571
all 17572
spec 86 17 2276
spec 17573 112 17574
spec 17569 112 17575
refl 17563
law 17577
subst 17566 17562 17340 17576 17578
* 17360 1
* 5 17567
= 17580 17581
spec 85 6867 10204
spec 17582 112 17583
subst 17561 17563 17341 17579 17584
refl 17558
law 17586
subst 17560 17552 17341 17585 17587
+ 1 17555
= 17556 17589
spec 53 17338 2276
refl 17553
law 17592
subst 17590 17551 17338 17591 17593
subst 17557 17558 17506 17588 17594
* 17360 309
+ 17554 17580
= 17596 17597
* 17449 8
* 17449 5
* 17449 1
+ 17600 17601
= 17599 17602
all 17603
spec 74 17338 2276
spec 17604 51 17605
spec 17598 112 17606
subst 17550 17553 17506 17595 17607
refl 17516
law 17609
subst 17549 17514 17506 17608 17610
subst 17520 17521 17507 17547 17611
* 17483 1
+ 17580 331
= 17613 17614
* 17450 1
+ 17601 59
= 17616 17617
all 17618
spec 80 17338 2276
spec 17619 17 17620
spec 17615 17481 17621
subst 17505 17516 17507 17612 17622
subst 17505 17507 17355 17513 17623
refl 17502
law 17625
subst 17504 17496 17355 17624 17626
+ 1 17499
= 17500 17628
= 17498 1
* 64 51
+ 17631 10348
* 6865 51
+ 17633 10351
= 17634 1
+ 64 10348
+ 6865 10351
= 17637 10423
refl 17636
law 17639
subst 17638 10348 9660 10393 17640
+ 1 10351
= 17634 17642
spec 53 64 2276
refl 17632
law 17645
subst 17643 17631 64 17644 17646
subst 17635 17636 17487 17641 17647
* 6865 309
+ 17633 10389
= 17649 17650
spec 11292 51 11293
spec 17651 112 17652
subst 17630 17632 17487 17648 17653
refl 17497
law 17655
subst 17629 17495 17487 17654 17656
subst 17501 17502 17488 17627 17657
* 17484 1
+ 10389 17613
= 17659 17660
spec 10405 17479 10406
spec 17661 17481 17662
subst 17486 17497 17488 17658 17663
subst 17486 17488 17357 17494 17664
* 17480 376
* 17484 632
= 17667 17659
= 632 1
+ 112 51
spec 17128 51 17129
= 1 16910
= 16910 1
s 6576
= 16914 193
add0 112
law 17676
refl 17674
law 17678
subst 17675 6576 112 17677 17679
addS 112 0
law 17681
subst 17673 17674 376 17680 17682
refl 17670
law 17684
subst 17672 17670 376 17683 17685
subst 17669 17670 17481 17671 17686
refl 17666
law 17688
subst 17668 376 17481 17687 17689
* 1 632
= 17350 17691
= 17349 1
+ 64 17338
+ 17694 17
+ 6865 17360
+ 17696 1
+ 6865 17387
= 17697 17698
spec 11332 17338 11333
spec 17699 17 17700
= 17349 14598
= 17348 1
* 1 17397
* 5 25
+ 6865 59
= 17705 17706
spec 73 5 16801
spec 17707 6867 17708
= 17348 59
= 17334 1
= 17334 42
= 3634 10248
spec 66 112 2276
spec 17713 17 17714
refl 519
law 17716
subst 17712 426 6867 17715 17717
subst 17711 10401 17397 17414 17718
refl 522
law 17720
subst 17710 519 17397 17719 17721
subst 17703 17704 17694 17709 17722
refl 523
law 17724
subst 17702 522 17694 17723 17725
subst 17693 17695 17480 17701 17726
refl 524
law 17728
subst 17692 523 17480 17727 17729
subst 17478 17666 17482 17690 17730
subst 17478 17482 17357 17665 17731
refl 525
law 17733
subst 17477 524 17357 17732 17734
subst 17353 17358 17347 17476 17735
subst 17352 525 17347 17736 17734
+ 17341 17397
+ 17338 17738
+ 9660 17739
+ 64 17740
+ 17 17741
+ 17 17359
+ 17363 17743
+ 17360 17744
+ 9705 17745
+ 6865 17746
+ 112 17747
= 17748 1
+ 17 17740
+ 64 17750
+ 112 17746
+ 6865 17752
= 17753 10423
= 17752 1
+ 17 17739
+ 9660 17756
+ 112 17745
+ 9705 17758
= 17759 9734
= 17758 1
+ 17 17738
+ 17338 17762
+ 112 17744
+ 17360 17764
= 17765 17387
= 17764 1
+ 17341 17398
+ 112 17743
+ 17363 17769
= 17770 17394
refl 17768
law 17772
subst 17771 17398 17343 17405 17773
+ 112 17394
+ 17363 113
= 17775 17776
spec 17402 17341 17403
spec 17777 17397 17778
subst 17767 17768 17344 17774 17779
refl 17763
law 17781
subst 17766 17762 17344 17780 17782
+ 112 17387
+ 17360 113
= 17784 17785
spec 17402 17338 17403
spec 17786 17738 17787
subst 17761 17763 17345 17783 17788
refl 17757
law 17790
subst 17760 17756 17345 17789 17791
+ 112 9734
+ 9705 113
= 17793 17794
spec 17402 9660 17403
spec 17795 17739 17796
subst 17755 17757 17346 17792 17797
refl 17751
law 17799
subst 17754 17750 17346 17798 17800
+ 112 10423
+ 6865 113
= 17802 17803
spec 17402 64 17403
spec 17804 17740 17805
subst 17749 17751 17347 17801 17806
= 17336 113
= 17335 1
+ 1 6899
+ 51 17810
* 17811 17397
+ 5 9670
+ 51 17813
* 17814 17743
= 17815 1
+ 9660 17506
+ 64 17817
+ 17397 17818
+ 9705 17508
+ 6865 17820
+ 17743 17821
= 17822 1
+ 17341 6867
+ 17338 17824
+ 9660 17825
+ 64 17826
+ 5 17827
+ 17363 17359
+ 17360 17829
+ 9705 17830
+ 6865 17831
+ 17 17832
= 17833 1
+ 5 17826
+ 64 17835
+ 17 17831
+ 6865 17837
= 17838 10423
= 17837 1
+ 5 17825
+ 9660 17841
+ 17 17830
+ 9705 17843
= 17844 9734
= 17843 1
+ 5 17824
+ 17338 17847
+ 17 17829
+ 17360 17849
= 17850 17387
+ 17 17394
+ 17363 25
= 17852 17853
spec 16983 17341 16984
spec 17854 6867 17855
refl 17848
law 17857
subst 17851 17847 17738 17856 17858
+ 17 17387
+ 17360 25
= 17860 17861
spec 16983 17338 16984
spec 17862 17824 17863
subst 17846 17848 17739 17859 17864
refl 17842
law 17866
subst 17845 17841 17739 17865 17867
+ 17 9734
+ 9705 25
= 17869 17870
spec 16983 9660 16984
spec 17871 17825 17872
subst 17840 17842 17740 17868 17873
refl 17836
law 17875
subst 17839 17835 17740 17874 17876
+ 17 10423
+ 6865 25
= 17878 17879
spec 16983 64 16984
spec 17880 17826 17881
subst 17834 17836 17741 17877 17882
+ 6867 17818
+ 5 17884
+ 17359 17821
+ 17 17886
= 17887 25
= 17886 1
+ 6867 17817
+ 64 17890
+ 17359 17820
+ 6865 17892
= 17893 10423
= 17892 1
+ 6867 17506
+ 9660 17896
+ 17359 17508
+ 9705 17898
= 17899 9734
= 17898 1
+ 6867 17341
+ 17338 17902
+ 17359 17363
+ 17360 17904
= 17905 17387
spec 17412 17341 17413
refl 17903
law 17908
subst 17906 17902 17824 17907 17909
+ 17359 17387
+ 17360 17410
= 17911 17912
+ 9672 8
+ 9672 1
+ 5 17915
= 17914 17916
all 17917
spec 34 6867 2276
spec 17918 17338 17919
spec 17913 17341 17920
subst 17901 17903 17825 17910 17921
refl 17897
law 17923
subst 17900 17896 17825 17922 17924
+ 17359 9734
+ 9705 17410
= 17926 17927
spec 17918 9660 17919
spec 17928 17506 17929
subst 17895 17897 17826 17925 17930
refl 17891
law 17932
subst 17894 17890 17826 17931 17933
+ 17359 10423
+ 6865 17410
= 17935 17936
spec 17918 64 17919
spec 17937 17817 17938
subst 17889 17891 17827 17934 17939
refl 17885
law 17941
subst 17888 17884 17827 17940 17942
+ 17743 1
+ 17 17410
= 17944 17945
spec 16661 6867 16662
spec 17946 17818 17947
subst 17823 17885 17828 17943 17948
subst 17823 17828 17741 17883 17949
* 51 17397
* 17810 17397
+ 17951 17952
* 51 17743
* 17813 17743
+ 17954 17955
= 17956 1
+ 17397 17952
+ 17743 17955
= 17959 17944
= 17955 1
+ 9660 17341
+ 17694 17962
+ 9705 17363
+ 17696 17964
= 17965 1
+ 17338 17962
+ 64 17967
+ 17360 17964
+ 6865 17969
= 17970 10423
+ 17360 9734
+ 9705 17387
= 17972 17973
+ 17449 1
+ 5 17975
= 17452 17976
all 17977
spec 34 17338 2276
spec 17978 9660 17979
spec 17974 17341 17980
refl 17968
law 17982
subst 17971 17967 17817 17981 17983
spec 17699 17962 17700
subst 17966 17968 17818 17984 17985
* 6899 17397
+ 17704 17987
* 5 17743
* 9670 17743
+ 17989 17990
= 17991 1
+ 17694 17987
+ 17696 17990
= 17994 17697
= 17990 1
* 6899 5
* 6899 6867
+ 17997 17998
* 9670 17
* 9670 17359
+ 18000 18001
= 18002 1
+ 9660 17998
+ 9705 18001
= 18005 9734
= 18001 1
* 112 6867
* 1 18008
* 127 17359
* 5 18010
= 18011 59
= 18010 1
* 426 112
* 3549 127
= 18015 10248
refl 18014
law 18017
subst 18016 426 6867 17715 18018
= 1 18015
* 3549 1
* 127 331
= 18021 18022
spec 10156 17 10157
spec 18023 112 18024
subst 18020 18014 18008 18025 18018
subst 18013 18014 17562 18019 18026
subst 18013 17562 17340 17576 18027
refl 18009
law 18029
subst 18012 18008 17340 18028 18030
* 9670 1
* 5 3634
= 18032 18033
spec 85 112 10204
spec 18034 6867 18035
subst 18007 18009 17341 18031 18036
refl 18004
law 18038
subst 18006 17998 17341 18037 18039
+ 1 18001
= 18002 18041
= 18000 1
* 1 148
* 5 146
= 18045 59
spec 17713 5 17714
refl 18044
law 18048
subst 18046 148 3154 18047 18049
spec 18034 5 18035
subst 18043 18044 9660 18050 18051
refl 17999
law 18053
subst 18042 17997 9660 18052 18054
subst 18003 18004 17962 18040 18055
* 9670 25
+ 18000 18032
= 18057 18058
* 6860 8
* 6860 5
* 6860 1
+ 18061 18062
= 18060 18063
all 18064
spec 74 6899 2276
spec 18065 5 18066
spec 18059 6867 18067
subst 17996 17999 17962 18056 18068
refl 17993
law 18070
subst 17995 17987 17962 18069 18071
+ 1 17990
= 17991 18073
refl 17988
law 18075
subst 18074 17704 17694 17709 18076
subst 17992 17993 17963 18072 18077
* 17813 1
+ 59 18032
= 18079 18080
spec 79 6899 16826
spec 18081 17397 18082
subst 17961 17988 17963 18078 18083
subst 17961 17963 17818 17986 18084
refl 17958
law 18086
subst 17960 17952 17818 18085 18087
+ 1 17955
= 17956 18089
= 17954 1
* 51 6867
+ 240 18092
* 51 17359
+ 3138 18094
= 18095 1
+ 5 18092
+ 17 18094
= 18098 25
spec 56 6867 2276
refl 18097
law 18101
subst 18099 18092 6867 18100 18102
+ 1 18094
= 18095 18104
refl 18093
law 18106
subst 18105 240 5 10488 18107
subst 18096 18097 17397 18103 18108
* 51 25
+ 3138 55
= 18110 18111
spec 10325 5 10326
spec 18112 6867 18113
subst 18091 18093 17397 18109 18114
refl 17953
law 18116
subst 18090 17951 17397 18115 18117
subst 17957 17958 17819 18088 18118
* 17814 1
+ 55 18079
= 18120 18121
spec 9094 17810 9095
spec 18122 17397 18123
subst 17816 17953 17819 18119 18124
subst 17816 17819 17741 17950 18125
* 17811 519
* 17814 17334
= 18128 18120
refl 18127
law 18130
subst 18129 519 17397 17719 18131
* 1 17334
= 17335 18133
= 737 1
+ 17810 51
+ 17813 51
= 18137 1
+ 51 6899
+ 1 18139
+ 5 309
= 18141 8733
spec 34 1 2276
spec 33 51 18143
spec 18142 6899 18144
+ 6899 51
+ 1 18146
+ 9670 51
+ 5 18148
= 18149 8
+ 9670 1
+ 1 9670
= 18151 18152
spec 15 6899 2276
spec 18153 51 18154
refl 18147
law 18156
subst 18150 18146 18139 18155 18157
+ 17813 1
+ 5 18151
= 18159 18160
spec 22 6899 16702
spec 18161 51 18162
subst 18138 18147 18140 18158 18163
subst 18138 18140 17811 18145 18164
s 17810
= 1 18137
+ 17810 0
s 18168
+ 17813 0
s 18170
= 18171 193
add0 17810
law 18173
refl 18169
law 18175
subst 18172 18168 17810 18174 18176
addS 17810 0
law 18178
subst 18138 18169 18166 18177 18179
refl 18136
law 18181
subst 18167 18136 18166 18180 18182
= 737 193
= 639 1
* 17481 1
* 16888 5
= 18187 1
+ 55 331
+ 240 17537
= 18190 1
+ 1 331
+ 5 17537
= 18193 8
spec 17713 1 17714
refl 18192
law 18196
subst 18194 331 6899 18195 18197
+ 1 17537
= 18190 18199
refl 18189
law 18201
subst 18200 55 1 10869 18202
subst 18191 18192 17810 18198 18203
* 16888 1
+ 55 3634
= 18205 18206
spec 9094 112 9095
spec 18207 1 18208
subst 18188 18189 17810 18204 18209
= 639 64
refl 381
law 18212
subst 18211 376 17481 17687 18213
subst 18185 18186 17810 18210 18214
refl 518
law 18216
subst 18184 381 17810 18215 18217
subst 18135 18166 18136 18183 18218
subst 18135 18136 17811 18165 18219
refl 520
law 18221
subst 18134 518 17811 18220 18222
subst 17809 18127 17812 18132 18223
subst 17809 17812 17741 18126 18224
refl 521
law 18226
subst 17808 520 17741 18225 18227
subst 17337 17742 17347 17807 18228
subst 17337 17347 525 17737 18229
gen 18230
gen 18231
gen 18232
gen 18233
mp 530 17333 18234
intro 18235
imp 497 16160
all 18237
imp 18238 89
all 18239
imp 18240 89
imp 204 18241
all 18242
spec 18242 1 2276
spec 92 1 2276
mp 92 18244 18245
intro 18246
imp 380 16160
all 18248
imp 18249 89
all 18250
imp 18251 89
imp 234 18252
imp 18242 18253
all 18254
imp 1230 508
all 18256
imp 18257 89
all 18258
imp 18259 89
imp 97 18260
ind 18242
* 6 112
s 18263
* 18264 1
* 260 0
s 18266
= 18265 18267
imp 18268 89
all 18269
imp 18270 89
imp 1230 18271
all 18272
spec 18258 0 2276
spec 181 1 2276
imp 97 186
imp 258 18276
all 13146
spec 125 193 2276
spec 18278 0 18279
spec 18277 1 18280
mp 1230 18281 2276
mp 97 18282 4647
mp 180 18275 18283
intro 18284
dne 18285
intro 18286
gen 18287
mp 18273 18274 18288
intro 18289
intro 18290
mp 18261 18262 18291
spec 15427 5 15428
mp 102 18293 15430
mp 234 18294 2276
mp 204 2276 18295
* 14919 17
s 18297
= 16170 18298
imp 18299 89
all 18300
imp 18301 89
imp 6383 18302
all 18303
imp 18304 89
all 18305
imp 18306 89
* 458 5
= 18308 16340
imp 18309 89
all 18310
imp 18311 89
imp 18312 89
all 18313
* 588 5
= 18315 16351
imp 18316 89
all 18317
imp 18318 89
imp 18319 89
all 18320
imp 18321 89
imp 6342 18322
imp 6175 18323
imp 14917 18324
imp 3847 18325
imp 14491 14967
imp 322 18327
all 18328
* 756 5
s 16376
= 18330 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
imp 234 18338
imp 2337 18339
imp 18329 18340
imp 14963 18341
all 18342
= 309 593
imp 18344 89
all 18345
imp 18346 89
= 59 761
imp 18348 89
all 18349
imp 18350 89
imp 441 18351
imp 322 18352
all 18353
* 789 5
* 14219 1
s 18356
= 18355 18357
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 234 18364
imp 453 18365
imp 18354 18366
imp 18347 18367
all 18368
all 18369
spec 474 112 2276
spec 18370 17 18371
spec 18343 17 18372
spec 18326 5 18373
mp 437 18374 2276
mp 449 18375 2276
mp 3196 18376 3245
mp 811 18377 2276
= 7 634
imp 18379 89
all 18380
imp 18381 89
* 16481 17
s 18383
= 16513 18384
imp 18385 89
all 18386
imp 18387 89
imp 18382 18388
all 18389
imp 18390 89
all 18391
imp 18392 89
= 7 844
imp 18394 89
all 18395
imp 18396 89
* 15180 1
* 15211 17
s 18399
= 18398 18400
imp 18401 89
all 18402
imp 18403 89
imp 18397 18404
all 18405
imp 18406 89
all 18407
imp 18408 89
* 127 18384
+ 18410 17
* 16481 18411
s 18412
= 16513 18413
imp 18414 89
all 18415
imp 18416 89
imp 18382 18417
all 18418
* 17 16340
+ 18420 1
spec 18407 18421 2276
* 789 1
= 18423 5
imp 18424 89
all 18425
imp 18426 89
s 16586
* 16219 18428
* 112 18428
+ 18430 5
* 14919 18431
s 18432
= 1 18413
* 16481 1
s 18435
* 127 18436
+ 18437 1
* 16481 18438
s 18439
* 16483 18436
= 18440 18441
* 15211 1
s 18443
* 5 18444
+ 18445 1
* 15211 18446
s 18447
* 15211 5
s 18449
* 18450 18444
= 18448 18451
all 18452
spec 485 14919 2276
spec 18453 112 18454
spec 18442 5 18455
refl 18433
law 18457
subst 18434 18433 18429 18456 18458
imp 4972 89
* 16483 18384
= 16513 18461
imp 18462 89
all 18463
imp 18464 89
* 15211 442
s 18466
= 18423 18467
imp 18468 89
all 18469
imp 18470 89
* 18467 5
= 18423 18472
imp 18473 89
all 18474
imp 18475 89
imp 18471 18476
= 16433 17
imp 18478 89
all 18479
imp 18480 89
= 16433 69
imp 18482 89
all 18483
imp 18484 89
imp 18481 18485
all 18486
* 193 586
s 18488
spec 342 18489 2276
spec 18487 16219 18490
spec 18477 18428 18491
= 7 442
imp 18493 89
all 18494
imp 18495 89
= 18398 18467
imp 18497 89
all 18498
imp 18499 89
imp 16510 18500
spec 18501 1 2276
spec 210 1 2276
spec 209 127 18503
spec 345 1 2276
spec 344 127 18505
mp 18382 18506 2276
mp 2833 18504 18507
mp 18460 18508 2276
mp 18496 18502 18509
mp 16517 18492 18510
mp 18465 2276 18511
intro 18512
* 15211 112
s 18514
* 18467 18515
= 18398 18516
imp 18517 89
all 18518
imp 18519 89
subst 2389 1 127 2276 2391
* 844 761
s 18522
* 18523 1
= 18524 5
imp 18525 89
all 18526
imp 18527 89
* 18428 16219
= 1 18461
* 16483 1
* 1 16483
= 18531 18532
spec 66 16219 2276
spec 18533 18428 18534
refl 18429
law 18536
subst 18530 18429 18529 18535 18537
* 14189 1
= 18539 18384
imp 18540 89
all 18541
imp 18542 89
= 18524 18515
imp 18544 89
all 18545
imp 18546 89
* 18515 5
= 18524 18548
imp 18549 89
all 18550
imp 18551 89
imp 18547 18552
* 938 794
s 18554
* 18555 1
= 18556 17
imp 18557 89
all 18558
imp 18559 89
= 18556 69
imp 18561 89
all 18562
imp 18563 89
imp 18560 18564
all 18565
spec 342 14160 2276
spec 18566 18428 18567
spec 18553 16219 18568
* 14160 17
= 18570 18428
spec 18541 17 2276
mp 18571 18572 2276
intro 18573
mp 18543 18569 18574
subst 18528 18529 18429 18538 18575
subst 18520 127 1 18521 18576
mp 18465 2276 18577
intro 18578
mp 18460 18513 18579
intro 18580
dne 18581
subst 18427 18429 18433 18459 18582
intro 18583
gen 18584
mp 18419 18422 18585
intro 18586
mp 18409 2276 18587
intro 18588
gen 18589
mp 18311 2276 18590
intro 18591
dne 18592
mp 18393 2276 18593
intro 18594
gen 18595
mp 18314 18378 18596
intro 18597
dne 18598
mp 18307 2276 18599
intro 18600
gen 18601
mp 18240 18296 18602
intro 18603
dne 18604
intro 18605
intro 18606
gen 18607
mp 18255 18292 18608
mp 18243 18247 18609
intro 18610
intro 18611
gen 18612
gen 18613
mp 517 18236 18614
intro 18615
s 148
* 17 18617
+ 18618 5
* 112 18619
s 18620
= 18621 1
* 17 17
* 5 18623
* 1 18624
+ 3189 6865
+ 18625 18626
+ 51 18627
s 426
* 18629 18617
= 1 18630
= 18630 1
+ 51 6865
+ 51 3189
* 18633 18634
+ 51 6867
+ 51 3154
* 18636 18637
= 18638 1
+ 18625 6865
+ 18634 18640
* 5 17340
+ 18642 6867
+ 18637 18643
= 18644 1
+ 3189 18640
+ 51 18646
+ 3154 18643
+ 51 18648
= 18649 309
+ 18642 1
+ 3154 18651
+ 18642 3155
= 18652 18653
+ 3164 8
+ 5 3169
= 18655 18656
all 18657
spec 34 3189 2276
spec 18658 18625 18659
spec 18654 6865 18660
refl 18647
law 18662
subst 18650 18646 18627 18661 18663
+ 18637 1
+ 51 3155
= 18665 18666
spec 8735 3189 8736
spec 18667 18640 18668
subst 18645 18647 18628 18664 18669
* 51 18634
* 6865 18634
+ 18671 18672
* 51 18637
* 6867 18637
+ 18674 18675
= 18676 1
+ 18634 18672
+ 18637 18675
= 18679 18665
= 18675 1
+ 6865 18625
+ 6867 1
+ 1 6867
= 18683 18684
spec 15 6865 2276
spec 18685 18625 18686
* 6865 3189
+ 17633 18688
* 6867 51
* 6867 3154
+ 18690 18691
= 18692 1
+ 6865 18688
+ 6867 18691
= 18695 18683
= 18691 1
* 1 18623
* 5 18698
* 5 17339
* 17 18700
= 18701 1
* 64 18623
spec 10391 18623 10392
* 59 18623
* 69 17339
* 1 17339
= 18706 18707
refl 18705
law 18709
subst 18708 59 64 3886 18710
= 1 18706
spec 84 18623 10438
subst 18712 18705 18699 18713 18710
subst 18702 18705 18703 18711 18714
subst 18702 18703 18625 18704 18715
* 17 3189
* 5 18717
* 112 3154
* 17 18719
= 18720 70
= 18719 1
* 3189 17
* 3154 1
* 5 331
= 18724 18725
spec 85 17 10204
spec 18726 17 18727
* 70 17
* 148 112
= 18730 6899
spec 6922 1 6923
refl 18729
law 18733
subst 18731 70 3189 18732 18734
= 1 18730
spec 17573 1 17574
spec 6890 17 18737
subst 18736 18729 18717 18738 18734
subst 18722 18729 18723 18735 18739
subst 18722 18723 18698 18728 18740
refl 18718
law 18742
subst 18721 18717 18698 18741 18743
spec 6933 3189 6934
subst 18697 18718 18699 18744 18745
subst 18697 18699 18625 18716 18746
refl 18694
law 18748
subst 18696 18688 18625 18747 18749
+ 1 18691
= 18692 18751
spec 53 6865 2276
refl 18689
law 18754
subst 18752 17633 6865 18753 18755
subst 18693 18694 18682 18750 18756
* 6867 309
+ 18690 6931
= 18758 18759
* 17359 8
* 17359 5
+ 18762 17567
= 18761 18763
all 18764
spec 74 6865 2276
spec 18765 51 18766
spec 18760 3189 18767
subst 18681 18689 18682 18757 18768
subst 18681 18682 18640 18687 18769
refl 18678
law 18771
subst 18680 18672 18640 18770 18772
+ 1 18675
= 18676 18774
= 18674 1
* 51 51
* 51 3189
+ 18777 18778
* 51 3154
+ 18777 18780
= 18781 1
+ 51 18778
+ 51 18780
= 18784 309
spec 56 3189 2276
refl 18783
law 18787
subst 18785 18778 3189 18786 18788
+ 1 18780
= 18781 18790
spec 56 51 2276
refl 18779
law 18793
subst 18791 18777 51 18792 18794
subst 18782 18783 18634 18789 18795
* 51 309
+ 18777 55
= 18797 18798
spec 10325 51 10326
spec 18799 3189 18800
subst 18776 18779 18634 18796 18801
refl 18673
law 18803
subst 18775 18671 18634 18802 18804
subst 18677 18678 18641 18773 18805
* 18636 1
+ 55 6931
= 18807 18808
spec 9094 6865 9095
spec 18809 18634 18810
subst 18639 18673 18641 18806 18811
subst 18639 18641 18628 18670 18812
* 18633 476
* 18636 18617
= 18815 18807
= 18617 1
+ 3189 51
+ 1 3154
= 3155 18819
spec 15 3189 2276
spec 18820 51 18821
s 3189
+ 3154 51
= 1 18824
= 18824 1
+ 3189 0
s 18827
+ 3154 0
s 18829
= 18830 193
add0 3189
law 18832
refl 18828
law 18834
subst 18831 18827 3189 18833 18835
addS 3189 0
law 18837
subst 18826 18828 18823 18836 18838
refl 18818
law 18840
subst 18825 18818 18823 18839 18841
= 18617 193
refl 476
law 18844
subst 18843 70 3189 18732 18845
subst 18817 18823 18818 18842 18846
subst 18817 18818 18634 18822 18847
refl 18814
law 18849
subst 18816 476 18634 18848 18850
* 1 18617
= 18630 18852
= 18629 1
+ 6865 51
spec 18685 51 18686
s 6865
+ 6867 51
= 1 18858
= 18858 1
+ 6865 0
s 18861
+ 6867 0
s 18863
= 18864 193
add0 6865
law 18866
refl 18862
law 18868
subst 18865 18861 6865 18867 18869
addS 6865 0
law 18871
subst 18860 18862 18857 18870 18872
refl 18855
law 18874
subst 18859 18855 18857 18873 18875
= 18629 193
refl 481
law 18878
subst 18877 69 6865 6924 18879
subst 18854 18857 18855 18876 18880
subst 18854 18855 18633 18856 18881
refl 482
law 18883
subst 18853 481 18633 18882 18884
subst 18632 18814 18635 18851 18885
subst 18632 18635 18628 18813 18886
subst 18631 482 18628 18887 18884
+ 18627 51
+ 3154 6867
+ 18642 18890
+ 18891 51
= 18892 1
+ 51 18626
+ 18625 18894
+ 18642 309
+ 51 18651
= 18896 18897
* 17 17362
+ 18899 8
+ 18899 1
+ 5 18901
= 18900 18902
all 18903
spec 34 18625 2276
spec 18904 51 18905
spec 18898 18626 18906
+ 18626 51
+ 18625 18908
+ 18890 51
+ 18642 18910
= 18911 18651
= 18910 1
+ 3189 18633
+ 3154 309
= 18915 18666
spec 18658 51 18659
spec 18916 6865 18917
+ 3189 18855
+ 3154 18858
= 18920 3155
refl 18919
law 18922
subst 18921 18855 18633 18856 18923
+ 18890 1
+ 3154 18683
= 18925 18926
+ 3164 5
+ 18928 1
= 18929 18655
all 18930
spec 23 3189 2276
spec 18931 6865 18932
spec 18927 51 18933
subst 18913 18919 18914 18924 18934
subst 18913 18914 18894 18918 18935
refl 18909
law 18937
subst 18912 18908 18894 18936 18938
+ 18891 1
+ 18642 18925
= 18940 18941
+ 18899 5
+ 18943 1
= 18944 18900
all 18945
spec 23 18625 2276
spec 18946 18626 18947
spec 18942 51 18948
subst 18893 18909 18895 18939 18949
subst 18893 18895 18628 18907 18950
s 18627
= 1 18892
+ 18627 0
s 18954
+ 18891 0
s 18956
= 18957 193
add0 18627
law 18959
refl 18955
law 18961
subst 18958 18954 18627 18960 18962
addS 18627 0
law 18964
subst 18893 18955 18952 18963 18965
refl 18889
law 18967
subst 18953 18889 18952 18966 18968
= 18621 193
= 18620 1
* 1 6865
+ 18972 5
+ 1 18973
* 17 18974
* 5 6867
+ 18976 17
+ 5 18977
* 112 18978
= 18979 1
* 17 18973
+ 70 18981
* 112 18977
+ 148 18983
= 18984 1
+ 3189 18981
+ 3154 18983
= 18987 3155
= 18983 1
* 17 18972
+ 18990 69
* 112 18976
+ 18992 426
= 18993 1
+ 18625 69
+ 18642 426
= 18996 18651
refl 18995
law 18998
subst 18997 69 6865 6924 18999
+ 1 426
= 18993 19001
= 18992 1
* 17 6865
* 1 19004
* 5 18008
= 19006 59
= 18008 1
* 6865 17
spec 6933 17 6934
* 69 17
= 18014 6899
refl 19011
law 19013
subst 19012 69 6865 6924 19014
= 1 18014
* 426 1
* 112 70
= 19017 19018
spec 17573 5 17574
spec 19019 17 19020
subst 19016 19011 19004 19021 19014
subst 19008 19011 19009 19015 19022
subst 19008 19009 18624 19010 19023
refl 19005
law 19025
subst 19007 19004 18624 19024 19026
* 3189 6865
spec 18726 6865 18727
* 70 6865
* 148 6867
= 19031 17338
refl 19030
law 19033
subst 19032 70 3189 18732 19034
= 1 19031
spec 6890 6865 18737
subst 19036 19030 18990 19037 19034
subst 19003 19030 19028 19035 19038
subst 19003 19028 19005 19029 19039
subst 19003 19005 18625 19027 19040
refl 18991
law 19042
subst 19002 18990 18625 19041 19043
subst 18994 18995 18640 19000 19044
+ 18976 1
* 112 19046
+ 18992 331
= 19047 19048
spec 17540 18972 17541
spec 19049 5 19050
subst 18989 18991 18640 19045 19051
refl 18986
law 19053
subst 18988 18981 18640 19052 19054
+ 1 18983
= 18984 19056
refl 18982
law 19058
subst 19057 70 3189 18732 19059
subst 18985 18986 18646 19055 19060
spec 17540 1 17541
spec 10850 18973 19062
subst 18980 18982 18646 19061 19063
subst 18980 18646 18627 18661 19064
= 18620 331
= 18619 1
+ 18973 1
+ 18977 5
= 19069 1
+ 18972 13
+ 18976 8
+ 5 19046
= 19072 19073
* 17 17359
+ 19075 8
+ 19075 1
+ 5 19077
= 19076 19078
all 19079
spec 34 18972 2276
spec 19080 1 19081
spec 19074 5 19082
+ 18972 8
+ 18976 18
= 19085 19046
refl 19084
law 19087
subst 19086 8 13 16941 19088
+ 18977 1
+ 18976 25
= 19090 19091
+ 19075 5
+ 19093 1
= 19094 19076
all 19095
spec 23 18972 2276
spec 19096 5 19097
spec 19092 1 19098
subst 19070 19084 19071 19089 19099
subst 19070 19071 18974 19083 19100
= 18619 13
= 18618 1
* 5 18634
* 17 18637
= 19105 1
+ 5 18972
spec 16133 18972 16134
* 5 3189
+ 6782 19109
* 17 3154
+ 16755 19111
= 19112 1
+ 5 19109
+ 17 19111
= 19115 25
= 19111 1
* 64 17
spec 10391 17 10392
* 59 17
* 69 112
= 19121 6899
refl 19120
law 19123
subst 19122 59 64 3886 19124
= 1 19121
spec 84 17 10438
subst 19126 19120 19109 19127 19124
subst 19117 19120 19118 19125 19128
subst 19117 19118 18972 19119 19129
refl 19114
law 19131
subst 19116 19109 18972 19130 19132
+ 1 19111
= 19112 19134
refl 19110
law 19136
subst 19135 6782 5 16773 19137
subst 19113 19114 19107 19133 19138
spec 16780 3189 16781
subst 19106 19110 19107 19139 19140
subst 19106 19107 18973 19108 19141
= 18618 70
refl 477
law 19144
subst 19143 476 18634 18848 19145
subst 19103 19104 18973 19142 19146
refl 478
law 19148
subst 19102 477 18973 19147 19149
subst 19067 19068 18974 19101 19150
refl 479
law 19152
subst 19066 478 18974 19151 19153
subst 18971 18975 18627 19065 19154
refl 480
law 19156
subst 18970 479 18627 19155 19157
subst 18622 18952 18889 18969 19158
subst 18622 18889 18628 18951 19159
subst 18622 18628 482 18888 19160
gen 19161
gen 19162
gen 19163
mp 486 18616 19164
intro 19165
* 13550 5
* 14160 1
s 19168
= 19167 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
all 19174
imp 19175 89
= 58 442
imp 19177 89
all 19178
spec 14916 193 2276
spec 313 1 2276
mp 313 19180 19181
imp 706 186
imp 14784 19183
spec 18278 17 18279
spec 19184 112 19185
+ 193 5
= 19187 17
spec 495 5 2276
+ 6 17
= 19190 1
+ 51 13
+ 168 5
= 1 19193
= 19193 1
+ 51 17
+ 19196 5
= 19197 1
+ 51 18
= 19199 309
refl 8733
law 19201
subst 19200 8 13 16941 19202
+ 19196 1
+ 51 25
= 19204 19205
spec 8735 5 8736
spec 19206 1 19207
subst 19198 8733 19192 19203 19208
= 19193 13
= 168 1
+ 5 51
spec 16133 51 16134
+ 17 51
= 1 19214
= 19214 1
s 6566
s 6568
= 19218 193
refl 19217
law 19220
subst 19219 6566 5 6777 19221
addS 5 0
law 19223
subst 19216 19217 6 19222 19224
refl 19212
law 19226
subst 19215 19212 6 19225 19227
subst 19211 19212 8731 19213 19228
refl 7
law 19230
subst 19210 6 8731 19229 19231
subst 19195 8732 19192 19209 19232
subst 19194 7 19192 19233 19231
+ 309 5
spec 8735 1 8736
spec 8734 5 19236
= 19190 42
= 6 1
+ 1 51
spec 15 1 2276
spec 14 51 19241
= 1 19212
= 19212 1
+ 1 0
s 19245
= 19217 193
add0 1
law 19248
refl 19246
law 19250
subst 19247 19245 1 19249 19251
addS 1 0
law 19253
subst 19244 19246 193 19252 19254
refl 19240
law 19256
subst 19243 19240 193 19255 19257
subst 19239 19240 309 19242 19258
refl 19187
law 19260
subst 19238 193 309 19259 19261
subst 19191 19235 19192 19237 19262
subst 19191 19192 7 19234 19263
subst 19191 7 17 2276 19264
mp 19188 19189 19265
intro 19266
mp 497 19186 19267
mp 1770 19268 2276
mp 6342 19182 19269
* 15062 5
s 18539
= 19271 19272
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
* 13550 1
* 13549 13549
* 13549 19281
s 19282
= 19280 19283
imp 19284 89
all 19285
= 309 13549
imp 19287 89
all 19288
imp 19289 89
spec 424 454 2276
spec 7716 442 7717
mp 7706 19292 7719
mp 14963 19293 2276
mp 19290 19291 19294
* 634 761
s 19296
* 19297 5
s 18524
= 19298 19299
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
all 19304
imp 19305 89
* 632 17
* 632 15061
* 19307 19308
+ 19309 5
* 15062 19310
= 19311 19272
imp 19312 89
all 19313
imp 19314 89
* 376 13549
* 11774 19316
+ 19317 1
spec 19304 19318 2276
* 13550 19318
* 14160 19317
s 19321
= 19320 19322
spec 19313 19317 2276
= 19311 1
* 13550 19317
+ 19326 19280
* 15062 19309
+ 19328 19271
= 19329 1
+ 19326 19283
* 15061 15061
* 15061 19332
s 19333
+ 19328 19334
= 19335 1
* 587 19317
s 19337
+ 19326 19338
* 14098 19309
s 19340
+ 19328 19341
= 19342 1
+ 13550 587
* 19344 19317
s 19345
+ 15062 14098
* 19347 19309
s 19348
* 1 19309
s 19350
= 19349 19351
= 1 14189
= 14189 1
+ 376 168
* 19355 586
s 19356
+ 632 376
* 19358 593
s 19359
= 19360 1
+ 13549 587
s 19362
= 1 19347
+ 15062 1
+ 15061 1
s 19366
= 19365 19367
spec 11 13549 2276
spec 19368 587 19369
refl 19344
law 19371
subst 19364 19344 19363 19370 19372
= 19360 193
* 19358 1
+ 642 381
= 19375 19376
+ 634 5
* 19378 1
+ 7848 59
= 19379 19380
all 19381
spec 80 376 2276
spec 19382 168 19383
spec 19377 586 19384
refl 19357
law 19386
subst 19374 19356 19362 19385 19387
subst 19361 19363 19344 19373 19388
s 7515
= 14189 19390
s 1455
= 1 19358
addS 376 17
law 19394
refl 19355
law 19396
subst 19393 19355 19392 19395 19397
= 634 193
+ 632 112
= 1 19400
refl 1455
law 19402
subst 19401 1455 127 2276 19403
refl 632
law 19405
subst 19399 127 1455 19404 19406
subst 16909 19392 19355 19398 19407
refl 14160
law 19409
subst 19391 632 19355 19408 19410
subst 19354 19357 19344 19389 19411
subst 19353 14160 19344 19412 19410
refl 19346
law 19414
subst 19352 19344 14160 19413 19415
+ 19326 19337
s 19417
+ 19328 19340
s 19419
= 19420 193
= 1 19348
* 19347 1
* 15062 1
* 14098 1
+ 19424 19425
= 19423 19426
+ 19297 5
* 19428 1
* 19297 1
+ 19430 59
= 19429 19431
all 19432
spec 80 13550 2276
spec 19433 587 19434
spec 19427 19317 19435
refl 19345
law 19437
subst 19422 19345 19417 19436 19438
refl 19418
law 19440
subst 19421 19417 19345 19439 19441
addS 19326 19337
law 19443
subst 19343 19418 19346 19442 19444
subst 19343 19346 19322 19416 19445
+ 19328 193
= 19335 19447
= 1 19340
= 19340 1
* 168 11774
* 586 19316
* 19451 19452
* 593 19308
* 1 19454
= 19455 19333
* 376 19307
= 1 19457
= 19457 1
* 376 274
* 632 13315
= 19461 642
refl 19460
law 19463
subst 19462 274 586 2276 19464
+ 18976 3154
+ 6865 19466
+ 5 19467
= 1 19461
= 19461 1
+ 5 6865
* 17481 19471
* 16888 17342
= 19473 1
+ 19471 19466
+ 17342 1
+ 17 18683
= 19476 19477
spec 16661 6865 16662
spec 19478 19466 19479
* 51 19471
* 112 19471
+ 19481 19482
* 51 17342
* 127 17342
+ 19484 19485
= 19486 1
+ 19471 19482
+ 17342 19485
= 19489 19476
= 19485 1
+ 3154 18976
+ 1 3164
= 3169 19493
spec 15 3154 2276
spec 19494 18976 19495
* 112 6865
+ 148 19497
* 127 6867
+ 146 19499
= 19500 1
+ 3154 19497
+ 3164 19499
= 19503 3169
= 19499 1
* 5 426
* 17 3549
= 19507 70
refl 19506
law 19509
subst 19508 426 6867 17715 19510
* 3154 17
* 3164 1
* 17 3634
= 19513 19514
spec 6891 112 6892
spec 19515 17 19516
* 148 17
* 146 112
= 19519 6899
refl 19518
law 19521
subst 19520 148 3154 18047 19522
= 1 19519
* 146 1
* 127 70
= 19525 19526
spec 10156 5 10157
spec 19527 17 19528
subst 19524 19518 19497 19529 19522
subst 19505 19518 19512 19523 19530
subst 19505 19512 19506 19517 19531
subst 19505 19506 18976 19511 19532
refl 19502
law 19534
subst 19504 19497 18976 19533 19535
+ 1 19499
= 19500 19537
refl 19498
law 19539
subst 19538 148 3154 18047 19540
subst 19501 19502 19492 19536 19541
* 127 25
+ 146 3634
= 19543 19544
* 442 8
+ 6895 10207
= 19546 19547
all 19548
spec 74 112 2276
spec 19549 5 19550
spec 19545 6865 19551
subst 19491 19498 19492 19542 19552
subst 19491 19492 19466 19496 19553
refl 19488
law 19555
subst 19490 19482 19466 19554 19556
+ 1 19485
= 19486 19558
= 19484 1
* 51 6865
+ 240 19561
+ 3138 18092
= 19563 1
+ 5 19561
+ 17 18092
= 19566 25
spec 56 6865 2276
refl 19565
law 19569
subst 19567 19561 6865 19568 19570
+ 1 18092
= 19563 19572
refl 19562
law 19574
subst 19573 240 5 10488 19575
subst 19564 19565 19471 19571 19576
spec 18112 6865 18113
subst 19560 19562 19471 19577 19578
refl 19483
law 19580
subst 19559 19481 19471 19579 19581
subst 19487 19488 19475 19557 19582
spec 18207 19471 18208
subst 19474 19483 19475 19583 19584
subst 19474 19475 19468 19480 19585
* 17481 274
* 16888 13315
= 19588 18205
= 13315 1
* 19196 5
* 17481 17
= 19592 1
+ 240 69
+ 3138 426
= 19595 1
+ 5 69
+ 17 426
= 19598 25
refl 19597
law 19600
subst 19599 69 6865 6924 19601
= 19595 19001
refl 19594
law 19604
subst 19603 240 5 10488 19605
subst 19596 19597 19471 19602 19606
= 18186 18189
spec 9094 17 9095
spec 19608 5 19609
subst 19593 19594 19471 19607 19610
= 13315 3189
= 376 1
spec 14599 51 14600
= 1 17670
= 17670 1
= 17674 193
add0 17
law 19618
refl 19218
law 19620
subst 19617 6568 17 19619 19621
addS 17 0
law 19623
subst 19616 19218 168 19622 19624
refl 19214
law 19626
subst 19615 19214 168 19625 19627
subst 19613 19214 19196 19614 19628
refl 274
law 19630
subst 19612 168 19196 19629 19631
subst 19590 19591 19471 19611 19632
refl 19587
law 19634
subst 19589 274 19471 19633 19635
* 1 13315
= 19461 19637
subst 19638 376 17481 17687 19464
subst 19470 19587 19472 19636 19639
subst 19470 19472 19468 19586 19640
subst 19469 19460 19468 19641 19464
+ 5 3154
* 19196 19643
+ 17 3164
* 17481 19645
= 19646 1
+ 6865 18976
+ 19643 19648
+ 6867 19075
+ 19645 19650
= 19651 1
+ 3154 19648
+ 5 19653
+ 3164 19650
+ 17 19655
= 19656 25
= 19655 1
+ 6865 19492
+ 3164 19075
+ 6867 19660
= 19661 18683
refl 19659
law 19663
subst 19662 19492 19466 19496 19664
+ 3164 18683
+ 6867 3169
= 19666 19667
+ 9661 8
+ 9661 1
+ 5 19670
= 19669 19671
all 19672
spec 34 3154 2276
spec 19673 6865 19674
spec 19668 18976 19675
subst 19658 19659 19467 19665 19676
refl 19654
law 19678
subst 19657 19653 19467 19677 19679
+ 19645 1
+ 17 3169
= 19681 19682
spec 16661 3154 16662
spec 19683 19648 19684
subst 19652 19654 19468 19680 19685
* 51 19643
* 17 19643
+ 19687 19688
* 51 19645
* 112 19645
+ 19690 19691
= 19692 1
+ 19643 19688
+ 19645 19691
= 19695 19681
= 19691 1
+ 69 19111
* 112 3164
+ 426 19699
= 19700 1
+ 6865 19111
+ 6867 19699
= 19703 18683
= 19699 1
* 6865 112
spec 6933 112 6934
* 426 127
= 19708 10248
refl 19121
law 19710
subst 19709 69 6865 6924 19711
= 1 19708
spec 19019 112 19020
subst 19713 19121 19111 19714 19711
subst 19705 19121 19706 19712 19715
subst 19705 19706 18976 19707 19716
refl 19702
law 19718
subst 19704 19111 18976 19717 19719
+ 1 19699
= 19700 19721
refl 19698
law 19723
subst 19722 69 6865 6924 19724
subst 19701 19702 19648 19720 19725
* 112 25
+ 426 331
= 19727 19728
spec 17540 5 17541
spec 19729 3154 19730
subst 19697 19698 19648 19726 19731
refl 19694
law 19733
subst 19696 19688 19648 19732 19734
+ 1 19691
= 19692 19736
= 19690 1
+ 240 18780
* 51 3164
+ 3138 19740
= 19741 1
+ 5 18780
+ 17 19740
= 19744 25
spec 56 3154 2276
refl 19743
law 19747
subst 19745 18780 3154 19746 19748
+ 1 19740
= 19741 19750
refl 19739
law 19752
subst 19751 240 5 10488 19753
subst 19742 19743 19643 19749 19754
spec 18112 3154 18113
subst 19738 19739 19643 19755 19756
refl 19689
law 19758
subst 19737 19687 19643 19757 19759
subst 19693 19694 19649 19735 19760
spec 19608 19643 19609
subst 19647 19689 19649 19761 19762
subst 19647 19649 19468 19686 19763
* 19196 11774
* 17481 19307
= 19766 18186
= 19307 1
* 17481 5
* 16888 17
= 19770 1
+ 240 148
+ 3138 146
= 19773 1
+ 5 148
+ 17 146
= 19776 25
refl 19775
law 19778
subst 19777 148 3154 18047 19779
+ 1 146
= 19773 19781
refl 19772
law 19783
subst 19782 240 5 10488 19784
subst 19774 19775 19643 19780 19785
spec 18207 5 18208
subst 19771 19772 19643 19786 19787
= 19307 3189
refl 11774
law 19790
subst 19789 376 17481 17687 19791
subst 19768 19769 19643 19788 19792
refl 19765
law 19794
subst 19767 11774 19643 19793 19795
* 1 19307
= 19457 19797
refl 19451
law 19799
subst 19798 168 19196 19629 19800
subst 19459 19765 19644 19796 19801
subst 19459 19644 19468 19764 19802
subst 19459 19468 19460 19642 19803
subst 19459 19460 13549 19465 19804
subst 19458 19451 13549 19805 19800
* 15061 1
= 19807 19333
= 1 19454
= 19454 1
* 586 376
* 19811 13549
* 593 632
* 19813 15061
* 1 15061
= 19814 19815
spec 7529 376 7530
refl 19812
law 19818
subst 19816 19811 13549 19817 19819
= 1 19814
* 19813 1
* 593 642
= 19822 19823
spec 7560 376 7561
spec 19824 13549 19825
subst 19821 19812 19452 19826 19819
subst 19810 19812 19281 19820 19827
refl 19452
law 19829
subst 19809 19452 19281 19828 19830
refl 19282
law 19832
subst 19808 19281 19452 19831 19833
subst 19456 13549 19451 19806 19834
* 19307 1
* 14098 19836
* 19457 6848
= 19837 19838
* 14144 59
* 639 10703
= 19840 19841
all 19842
* 9008 59
* 1376 70
= 19844 19845
all 19846
all 19847
spec 432 168 2276
spec 19848 586 19849
spec 19843 11774 19850
spec 19839 19316 19851
subst 19450 19453 19282 19835 19852
refl 19337
law 19854
subst 19449 19337 19282 19853 19855
refl 19331
law 19857
subst 19448 19282 19337 19856 19858
subst 19336 19339 19322 19446 19859
+ 19328 1
= 19329 19861
refl 19327
law 19863
subst 19862 19280 19283 2276 19864
subst 19330 19331 19322 19860 19865
+ 19309 1
* 15062 19867
+ 19328 19424
= 19868 19869
* 19297 8
+ 19298 19430
= 19871 19872
all 19873
spec 74 13550 2276
spec 19874 19317 19875
spec 19870 1 19876
subst 19325 19327 19322 19866 19877
mp 19323 19324 19878
intro 19879
mp 19315 19319 19880
intro 19881
mp 19306 2276 19882
intro 19883
gen 19884
mp 19286 19295 19885
intro 19886
dne 19887
mp 19279 2276 19888
intro 19889
gen 19890
mp 19179 19270 19891
intro 19892
dne 19893
mp 19176 2276 19894
intro 19895
gen 19896
mp 233 2276 19897
intro 19898
dne 19899
intro 19900
intro 19901
intro 19902
intro 19903
gen 19904
gen 19905
gen 19906
gen 19907
mp 475 19166 19908
intro 19909
* 3549 69
= 19911 1
* 112 83
* 112 69
* 127 19914
= 19915 1
* 112 10390
* 146 148
= 1 19918
spec 19527 70 19528
refl 428
law 19921
subst 19919 428 19917 19920 19922
= 19915 3634
= 19914 1
* 17 148
= 1 19926
= 19926 1
= 19926 70
refl 10390
law 19930
subst 19929 70 3189 18732 19931
subst 19928 19109 18972 19130 19932
subst 19927 10390 18972 19933 19931
* 17 64
= 19497 1
* 1 69
= 19506 59
refl 19937
law 19939
subst 19938 69 6865 6924 19940
* 3189 5
spec 18726 5 18727
* 70 5
= 19518 3189
refl 19944
law 19946
subst 19945 70 3189 18732 19947
= 1 19518
spec 6890 5 18737
subst 19949 19944 19935 19950 19947
subst 19936 19944 19942 19948 19951
subst 19936 19942 19937 19943 19952
subst 19936 19937 18972 19941 19953
= 19914 331
refl 83
law 19956
subst 19955 59 64 3886 19957
subst 19925 19935 18972 19954 19958
subst 19925 18972 10390 19934 19959
refl 19913
law 19961
subst 19924 83 10390 19960 19962
subst 19916 19917 428 19923 19963
spec 18023 59 18024
subst 19912 19913 428 19964 19965
gen 19966
gen 19967
gen 19968
gen 19969
mp 433 19910 19970
intro 19971
spec 415 1 2276
mp 322 19973 2276
* 17 18623
s 19975
= 1403 19976
imp 19977 89
all 19978
imp 19979 89
s 59
* 6 19981
= 19982 419
spec 19978 19981 2276
s 64
* 193 19985
* 1 1
* 1 19987
s 19988
= 19986 19989
subst 3253 5 193 2276 3527
* 6 5
s 19992
* 13786 19993
= 19994 1
+ 19987 19988
+ 19987 19996
+ 19987 19997
+ 1 19998
+ 1 19999
+ 1 20000
+ 51 20001
+ 51 20002
* 193 193
* 193 20004
s 20005
* 6 6
* 6 20007
s 20008
= 1 20009
= 20009 1
+ 20002 51
+ 417 418
+ 417 20013
+ 417 20014
+ 5 20015
+ 5 20016
+ 5 20017
+ 51 20018
+ 20019 51
= 20020 1
+ 20001 51
+ 51 20022
+ 20018 51
+ 51 20024
= 20025 309
= 20024 1
+ 51 20000
+ 1 20028
spec 18142 20000 18144
+ 20000 51
+ 1 20031
+ 20017 51
+ 5 20033
= 20034 8
= 20033 1
+ 51 19999
+ 1 20037
spec 18142 19999 18144
+ 19999 51
+ 1 20040
+ 20016 51
+ 5 20042
= 20043 8
= 20042 1
+ 51 19998
+ 1 20046
spec 18142 19998 18144
+ 19998 51
+ 1 20049
+ 20015 51
+ 5 20051
= 20052 8
= 20051 1
+ 51 19997
+ 19987 20055
+ 417 309
+ 417 1
+ 51 20058
= 20057 20059
+ 18623 8
+ 18623 1
+ 5 20062
= 20061 20063
all 20064
spec 34 19987 2276
spec 20065 51 20066
spec 20060 19997 20067
+ 19997 51
+ 19987 20069
+ 20014 51
+ 417 20071
= 20072 20058
= 20071 1
+ 51 19996
+ 19987 20075
spec 20060 19996 20067
+ 19996 51
+ 19987 20078
+ 20013 51
+ 417 20080
= 20081 20058
= 20080 1
+ 51 19988
+ 19987 20084
spec 20060 19988 20067
+ 19988 51
+ 19987 20087
+ 418 51
+ 417 20089
= 20090 20058
+ 418 1
+ 1 418
= 20092 20093
spec 15 19988 2276
spec 20094 51 20095
refl 20088
law 20097
subst 20091 20087 20084 20096 20098
+ 20013 1
+ 417 20092
= 20100 20101
+ 18623 5
+ 20103 1
= 20104 20061
all 20105
spec 23 19987 2276
spec 20106 19988 20107
spec 20102 51 20108
subst 20083 20088 20085 20099 20109
subst 20083 20085 20075 20086 20110
refl 20079
law 20112
subst 20082 20078 20075 20111 20113
+ 20014 1
+ 417 20100
= 20115 20116
spec 20106 19996 20107
spec 20117 51 20118
subst 20074 20079 20076 20114 20119
subst 20074 20076 20055 20077 20120
refl 20070
law 20122
subst 20073 20069 20055 20121 20123
+ 20015 1
+ 417 20115
= 20125 20126
spec 20106 19997 20107
spec 20127 51 20128
subst 20054 20070 20056 20124 20129
subst 20054 20056 20046 20068 20130
refl 20050
law 20132
subst 20053 20049 20046 20131 20133
+ 20016 1
+ 5 20125
= 20135 20136
spec 22 19998 16702
spec 20137 51 20138
subst 20045 20050 20047 20134 20139
subst 20045 20047 20037 20048 20140
refl 20041
law 20142
subst 20044 20040 20037 20141 20143
+ 20017 1
+ 5 20135
= 20145 20146
spec 22 19999 16702
spec 20147 51 20148
subst 20036 20041 20038 20144 20149
subst 20036 20038 20028 20039 20150
refl 20032
law 20152
subst 20035 20031 20028 20151 20153
+ 20018 1
+ 5 20145
= 20155 20156
spec 22 20000 16702
spec 20157 51 20158
subst 20027 20032 20029 20154 20159
subst 20027 20029 20002 20030 20160
refl 20023
law 20162
subst 20026 20022 20002 20161 20163
+ 20019 1
+ 51 20155
= 20165 20166
spec 8735 20001 8736
spec 20167 51 20168
subst 20021 20023 20003 20164 20169
s 20002
= 1 20020
+ 20002 0
s 20173
+ 20019 0
s 20175
= 20176 193
add0 20002
law 20178
refl 20174
law 20180
subst 20177 20173 20002 20179 20181
addS 20002 0
law 20183
subst 20021 20174 20171 20182 20184
refl 20012
law 20186
subst 20172 20012 20171 20185 20187
= 20009 193
= 20008 1
+ 1 19987
+ 1 20191
+ 51 20192
* 309 20193
+ 5 417
+ 5 20195
+ 51 20196
* 8731 20197
= 20198 1
+ 1 19997
+ 20193 20200
+ 5 20014
+ 20197 20202
= 20203 1
+ 20192 20200
+ 51 20205
+ 20196 20202
+ 51 20207
= 20208 309
= 20207 1
+ 20191 20200
+ 1 20211
+ 20195 20202
+ 5 20213
= 20214 8
= 20213 1
+ 19987 20200
+ 1 20217
+ 417 20202
+ 5 20219
= 20220 8
+ 417 8
+ 5 20058
= 20222 20223
spec 20065 1 20066
spec 20224 19997 20225
refl 20218
law 20227
subst 20221 20217 19999 20226 20228
+ 20195 1
= 20230 20223
spec 22 19987 16702
spec 20231 20200 20232
subst 20216 20218 20000 20229 20233
refl 20212
law 20235
subst 20215 20211 20000 20234 20236
+ 20196 1
+ 5 20230
= 20238 20239
spec 22 20191 16702
spec 20240 20200 20241
subst 20210 20212 20001 20237 20242
refl 20206
law 20244
subst 20209 20205 20001 20243 20245
+ 20197 1
+ 51 20238
= 20247 20248
spec 8735 20192 8736
spec 20249 20200 20250
subst 20204 20206 20002 20246 20251
* 51 20193
* 1 20193
+ 20253 20254
* 51 20197
* 5 20197
+ 20256 20257
= 20258 1
+ 20193 20254
+ 20197 20257
= 20261 20247
= 20257 1
* 1 20192
+ 52 20264
* 5 20196
+ 6782 20266
= 20267 1
+ 1 20264
+ 5 20266
= 20270 8
= 20266 1
* 1 20191
+ 19987 20273
* 5 20195
+ 417 20275
= 20276 20058
* 5 8
+ 417 59
= 20278 20279
spec 73 1 16801
spec 20280 19987 20281
refl 20274
law 20283
subst 20277 20273 19996 20282 20284
spec 20280 20191 20281
subst 20272 20274 19997 20285 20286
refl 20269
law 20288
subst 20271 20264 19997 20287 20289
+ 1 20266
= 20267 20291
refl 20265
law 20293
subst 20292 52 1 6785 20294
subst 20268 20269 20200 20290 20295
spec 16815 20192 16816
subst 20263 20265 20200 20296 20297
refl 20260
law 20299
subst 20262 20254 20200 20298 20300
+ 1 20257
= 20258 20302
= 20256 1
* 51 20192
+ 18777 20305
* 51 20196
+ 18777 20307
= 20308 1
+ 51 20305
+ 51 20307
= 20311 309
= 20307 1
* 51 20191
+ 55 20314
* 51 20195
+ 240 20316
= 20317 1
+ 1 20314
+ 5 20316
= 20320 8
= 20316 1
* 51 19987
+ 55 20323
* 51 417
+ 240 20325
= 20326 1
+ 1 20323
+ 5 20325
= 20329 8
spec 56 19987 2276
refl 20328
law 20332
subst 20330 20323 19987 20331 20333
+ 1 20325
= 20326 20335
refl 20324
law 20337
subst 20336 55 1 10869 20338
subst 20327 20328 20191 20334 20339
spec 10325 1 10326
spec 10324 19987 20341
subst 20322 20324 20191 20340 20342
refl 20319
law 20344
subst 20321 20314 20191 20343 20345
+ 1 20316
= 20317 20347
refl 20315
law 20349
subst 20348 55 1 10869 20350
subst 20318 20319 20192 20346 20351
spec 10324 20191 20341
subst 20313 20315 20192 20352 20353
refl 20310
law 20355
subst 20312 20305 20192 20354 20356
+ 1 20307
= 20308 20358
refl 20306
law 20360
subst 20359 18777 51 18792 20361
subst 20309 20310 20193 20357 20362
spec 18799 20192 18800
subst 20304 20306 20193 20363 20364
refl 20255
law 20366
subst 20303 20253 20193 20365 20367
subst 20259 20260 20201 20301 20368
spec 9094 1 9095
spec 9093 20193 20370
subst 20199 20255 20201 20369 20371
subst 20199 20201 20002 20252 20372
* 309 20004
* 8731 20007
= 20375 9091
= 20007 1
* 309 309
* 8731 8731
= 20379 1
+ 309 20191
spec 8734 20191 19236
* 1 309
+ 18797 20383
* 51 8731
* 5 8731
+ 20385 20386
= 20387 1
+ 309 20383
+ 8731 20386
= 20390 8732
= 20386 1
+ 52 19987
+ 6782 417
+ 1 417
= 20394 20395
refl 20393
law 20397
subst 20396 52 1 6785 20398
spec 16815 1 16816
subst 20392 20393 20191 20399 20400
refl 20389
law 20402
subst 20391 20383 20191 20401 20403
+ 1 20386
= 20387 20405
= 20385 1
+ 18777 240
= 20408 1
+ 51 55
+ 51 240
= 20411 309
refl 20410
law 20413
subst 20412 55 1 10869 20414
+ 1 240
= 20408 20416
refl 18798
law 20418
subst 20417 18777 51 18792 20419
subst 20409 20410 309 20415 20420
spec 18799 1 18800
subst 20407 18798 309 20421 20422
refl 20384
law 20424
subst 20406 18797 309 20423 20425
subst 20388 20389 20381 20404 20426
spec 9093 309 20370
subst 20380 20384 20381 20427 20428
subst 20380 20381 20193 20382 20429
* 309 193
* 8731 6
= 20432 9091
refl 20431
law 20434
subst 20433 193 309 19259 20435
* 1 6
= 20007 20437
refl 20004
law 20439
subst 20438 193 309 19259 20440
subst 20377 20431 20378 20436 20441
subst 20377 20378 20193 20430 20442
refl 20374
law 20444
subst 20376 20004 20193 20443 20445
* 1 20007
= 20008 20447
refl 20005
law 20449
subst 20448 193 309 19259 20450
subst 20190 20374 20194 20446 20451
subst 20190 20194 20002 20373 20452
refl 20006
law 20454
subst 20189 20005 20002 20453 20455
subst 20011 20171 20012 20188 20456
subst 20011 20012 20003 20170 20457
subst 20010 20006 20003 20458 20455
+ 51 309
+ 51 20191
* 20460 20461
+ 51 8731
+ 51 20195
* 20463 20464
= 20465 1
+ 1 20200
+ 51 20467
+ 20461 20468
+ 5 20202
+ 51 20470
+ 20464 20471
= 20472 1
+ 20191 20468
+ 51 20474
+ 20195 20471
+ 51 20476
= 20477 309
= 20476 1
+ 19987 20468
+ 1 20480
+ 417 20471
+ 5 20482
= 20483 8
= 20482 1
+ 19987 20467
+ 51 20486
+ 417 20470
+ 51 20488
= 20489 309
= 20488 1
spec 20224 20200 20225
subst 20491 20218 20000 20229 20492
refl 20487
law 20494
subst 20490 20486 20000 20493 20495
spec 20060 20467 20067
subst 20485 20487 20028 20496 20497
refl 20481
law 20499
subst 20484 20480 20028 20498 20500
spec 20231 20468 20232
subst 20479 20481 20029 20501 20502
subst 20479 20029 20002 20030 20503
refl 20475
law 20505
subst 20478 20474 20002 20504 20506
+ 20464 1
+ 51 20230
= 20508 20509
spec 8735 20191 8736
spec 20510 20468 20511
subst 20473 20475 20003 20507 20512
* 51 20461
* 309 20461
+ 20514 20515
* 51 20464
* 8731 20464
+ 20517 20518
= 20519 1
+ 20461 20515
+ 20464 20518
= 20522 20508
= 20518 1
+ 1 19996
+ 20461 20525
+ 5 20013
+ 20464 20527
= 20528 1
+ 20191 20525
+ 51 20530
+ 20195 20527
+ 51 20532
= 20533 309
= 20532 1
+ 19987 20525
+ 1 20536
+ 417 20527
+ 5 20538
= 20539 8
spec 20224 19996 20225
refl 20537
law 20542
subst 20540 20536 20200 20541 20543
spec 20231 20525 20232
subst 20535 20537 20467 20544 20545
refl 20531
law 20547
subst 20534 20530 20467 20546 20548
spec 20510 20525 20511
subst 20529 20531 20468 20549 20550
* 1 20461
+ 20514 20552
* 5 20464
+ 20517 20554
= 20555 1
+ 20461 20552
+ 20464 20554
= 20558 20508
= 20554 1
+ 52 20273
+ 6782 20275
= 20562 1
+ 1 20273
+ 5 20275
= 20565 8
refl 20564
law 20567
subst 20566 20273 19996 20282 20568
+ 1 20275
= 20562 20570
refl 20561
law 20572
subst 20571 52 1 6785 20573
subst 20563 20564 20525 20569 20574
spec 16815 20191 16816
subst 20560 20561 20525 20575 20576
refl 20557
law 20578
subst 20559 20552 20525 20577 20579
+ 1 20554
= 20555 20581
= 20517 1
+ 18777 20314
+ 18777 20316
= 20585 1
+ 51 20314
+ 51 20316
= 20588 309
refl 20587
law 20590
subst 20589 20314 20191 20343 20591
= 20585 20347
refl 20584
law 20594
subst 20593 18777 51 18792 20595
subst 20586 20587 20461 20592 20596
spec 18799 20191 18800
subst 20583 20584 20461 20597 20598
refl 20553
law 20600
subst 20582 20514 20461 20599 20601
subst 20556 20557 20526 20580 20602
spec 9093 20461 20370
subst 20524 20553 20526 20603 20604
subst 20524 20526 20468 20551 20605
refl 20521
law 20607
subst 20523 20515 20468 20606 20608
+ 1 20518
= 20519 20610
refl 20516
law 20612
subst 20611 20514 20461 20599 20613
subst 20520 20521 20469 20609 20614
* 20463 1
+ 55 9091
= 20616 20617
spec 9094 309 9095
spec 20618 20461 20619
subst 20466 20516 20469 20615 20620
subst 20466 20469 20003 20513 20621
* 193 1
s 20623
* 20460 20624
* 20463 19993
= 20626 20616
= 19993 1
+ 20191 51
+ 20195 51
= 20630 1
+ 51 19987
+ 1 20632
spec 18142 19987 18144
+ 19987 51
+ 1 20635
+ 417 51
+ 5 20637
= 20638 8
= 20058 20395
spec 15 19987 2276
spec 20640 51 20641
refl 20636
law 20643
subst 20639 20635 20632 20642 20644
spec 20231 51 20232
subst 20631 20636 20633 20645 20646
subst 20631 20633 20461 20634 20647
s 20191
= 1 20630
+ 20191 0
s 20651
+ 20195 0
s 20653
= 20654 193
add0 20191
law 20656
refl 20652
law 20658
subst 20655 20651 20191 20657 20659
addS 20191 0
law 20661
subst 20631 20652 20649 20660 20662
refl 20629
law 20664
subst 20650 20629 20649 20663 20665
= 19993 193
= 19992 1
* 309 1
* 8731 5
= 20670 1
+ 55 19987
+ 240 417
= 20673 20395
refl 20672
law 20675
subst 20674 55 1 10869 20676
spec 9093 1 20370
subst 20671 20672 20191 20677 20678
= 19992 64
refl 20623
law 20681
subst 20680 193 309 19259 20682
subst 20668 20669 20191 20679 20683
refl 20624
law 20685
subst 20667 20623 20191 20684 20686
subst 20628 20649 20629 20666 20687
subst 20628 20629 20461 20648 20688
refl 20625
law 20690
subst 20627 20624 20461 20689 20691
* 1 19993
= 19994 20693
s 193
= 13786 1
+ 309 51
+ 8731 51
= 20698 1
+ 51 19240
+ 51 19212
= 20701 309
refl 20700
law 20703
subst 20702 19240 309 19242 20704
spec 8734 51 19236
subst 20699 20700 20460 20705 20706
s 309
= 1 20698
+ 309 0
s 20710
+ 8731 0
s 20712
= 20713 193
add0 309
law 20715
refl 20711
law 20717
subst 20714 20710 309 20716 20718
addS 309 0
law 20720
subst 20699 20711 20708 20719 20721
refl 20697
law 20723
subst 20709 20697 20708 20722 20724
= 13786 193
refl 20695
law 20727
subst 20726 193 309 19259 20728
subst 20696 20708 20697 20725 20729
subst 20696 20697 20460 20707 20730
* 20695 20624
refl 20732
law 20733
subst 20694 20695 20460 20731 20734
subst 19995 20625 20462 20692 20735
subst 19995 20462 20003 20622 20736
subst 19995 20003 20006 20459 20737
subst 19990 193 5 19991 20738
mp 19983 19984 20739
intro 20740
mp 19980 2276 20741
intro 20742
gen 20743
mp 196 19974 20744
intro 20745
dne 20746
intro 20747
gen 20748
mp 425 19972 20749
intro 20750
mp 322 2331 2276
mp 2327 20752 2392
intro 20753
mp 192 4692 20754
intro 20755
gen 20756
mp 416 20751 20757
intro 20758
imp 403 89
all 20760
= 15448 17
imp 20762 89
all 20763
imp 20764 89
imp 20765 89
imp 687 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
* 193 5
spec 393 20772 2276
spec 20771 17 20773
imp 695 89
all 20775
imp 20776 89
spec 20775 1 2276
imp 15455 695
* 455 1
+ 20780 5
= 20781 586
imp 20782 89
all 20783
imp 20784 89
imp 20785 89
imp 13280 20786
imp 20787 89
imp 20788 13289
all 20789
= 396 593
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
imp 264 20795
imp 20796 89
= 593 266
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 264 20802
imp 20803 89
imp 20797 20804
all 20805
all 20806
spec 407 112 2276
spec 20807 17 20808
spec 20790 5 20809
spec 20779 1 20810
mp 403 20811 2276
mp 273 20778 20812
intro 20813
mp 20777 2276 20814
intro 20815
gen 20816
mp 20761 20774 20817
intro 20818
dne 20819
gen 20820
gen 20821
gen 20822
mp 414 20759 20823
intro 20824
mp 402 2276 15594
intro 20826
dne 20827
mp 264 2276 20828
mp 400 2276 2276
intro 20830
intro 20831
mp 402 2276 20832
intro 20833
dne 20834
spec 538 1 2276
= 1 15607
subst 20837 396 127 2276 15615
subst 3548 396 266 15616 20838
mp 267 20836 20839
intro 20840
mp 540 2276 20841
intro 20842
gen 20843
mp 399 20835 20844
intro 20845
dne 20846
mp 270 20829 20847
intro 20848
intro 20849
gen 20850
gen 20851
gen 20852
gen 20853
mp 408 20825 20854
intro 20855
= 382 168
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 380 20861
imp 20862 89
imp 20863 89
all 20864
imp 20865 89
imp 392 20866
all 20867
= 7 168
imp 20869 89
all 20870
imp 20871 89
+ 1403 5
= 20873 0
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
imp 20872 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
ind 392
+ 58 0
= 20885 0
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
imp 313 20890
imp 20891 89
spec 20881 0 2276
mp 313 2276 19181
* 193 0
+ 20895 0
= 20896 0
spec 20887 0 2276
* 6 0
+ 20899 0
= 20900 1
mul0 193
law 20902
add0 20895
law 20904
subst 20901 20895 0 20903 20905
mp 20897 20898 20906
intro 20907
mp 20889 20894 20908
intro 20909
mp 20892 20893 20910
intro 20911
mp 20883 20884 20912
+ 642 5
= 20914 376
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
imp 6383 20919
imp 20920 89
imp 20921 89
all 20922
imp 20923 89
mp 386 2276 2276
intro 20925
intro 20926
mp 388 2276 20927
intro 20928
dne 20929
+ 7848 5
= 20931 632
imp 20932 89
all 20933
imp 20934 89
imp 20935 89
imp 18382 20936
imp 20937 89
imp 20938 89
all 20939
imp 20940 89
= 6 376
imp 20942 89
= 5429 632
imp 20944 89
all 20945
imp 20946 89
+ 642 168
= 20948 376
imp 20949 89
all 20950
imp 20951 89
imp 20952 89
imp 20947 20953
imp 20954 89
spec 20939 6 2276
imp 19211 89
imp 20957 5499
imp 12363 20958
spec 210 6 2276
spec 20959 376 20960
mp 14801 20961 2276
mp 20943 20962 2276
mp 20947 2276 20963
+ 381 6
= 20965 168
spec 20950 1 2276
+ 639 168
= 20968 1
s 382
s 15637
= 20971 193
refl 20970
law 20973
subst 20972 382 17 2276 20974
addS 381 5
law 20976
subst 20969 20970 168 20975 20977
mp 20966 20967 20978
intro 20979
mp 20952 20964 20980
intro 20981
mp 20955 20956 20982
intro 20983
mp 20941 2276 20984
intro 20985
+ 642 0
= 20987 376
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
imp 7710 20992
imp 20993 89
spec 20939 0 2276
spec 313 112 2276
mp 7710 2276 20996
* 376 193
+ 20998 0
= 20999 168
spec 20989 193 2276
+ 16040 0
= 21002 1
+ 381 376
= 15885 1
+ 64 1
+ 64 168
= 21006 21007
= 1 632
= 1 168
refl 6
law 21011
subst 21010 6 376 2276 21012
refl 376
law 21014
subst 21009 376 6 21013 21015
+ 58 6
refl 21017
law 21018
subst 21008 6 376 21016 21019
subst 21005 20965 168 20978 21020
mulS 376 1
law 21022
add0 20998
law 21024
subst 21003 20998 21004 21023 21025
subst 21003 21004 168 21021 21026
mp 21000 21001 21027
intro 21028
mp 20991 20997 21029
intro 21030
mp 20994 20995 21031
intro 21032
mp 20941 2276 21033
intro 21034
mp 20943 20986 21035
intro 21036
dne 21037
mp 20941 2276 21038
intro 21039
gen 21040
mp 385 20930 21041
intro 21042
dne 21043
intro 21044
mp 388 2276 15776
intro 21046
dne 21047
mp 380 21045 21048
mp 20924 2276 21049
intro 21050
gen 21051
mp 391 2276 21052
intro 21053
dne 21054
intro 21055
gen 21056
mp 20868 20913 21057
gen 21058
mp 394 20856 21059
intro 21060
imp 5504 361
imp 322 21062
all 21063
imp 21064 365
imp 21065 89
imp 21066 89
imp 322 21067
imp 21068 89
imp 21069 89
all 21070
imp 21071 89
imp 373 21072
all 21073
imp 4619 361
imp 322 21075
all 21076
imp 21077 200
imp 21078 89
imp 21079 89
imp 322 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
ind 373
= 59 168
imp 21087 89
all 21088
imp 21089 89
imp 4619 21090
imp 322 21091
all 21092
imp 102 89
imp 21093 21094
imp 21095 89
imp 21096 89
imp 313 21097
imp 21098 89
spec 21083 193 2276
= 309 0
imp 21101 89
all 21102
imp 21103 89
spec 181 0 2276
spec 2906 0 2909
mp 322 21106 2276
mp 4619 21107 2276
mp 21104 21105 21108
intro 21109
dne 21110
intro 21111
intro 21112
gen 21113
mp 21093 2276 21114
mp 102 21115 15430
intro 21116
mp 21096 20894 21117
intro 21118
mp 21099 21100 21119
intro 21120
mp 21085 21086 21121
= 8 632
imp 21123 89
all 21124
imp 21125 89
imp 21126 361
imp 322 21127
all 21128
imp 706 89
imp 21129 21130
imp 21131 89
imp 21132 89
imp 322 21133
imp 21134 89
imp 21135 89
all 21136
imp 21137 89
* 5 168
= 309 21139
imp 21140 89
all 21141
imp 21142 89
* 17 376
= 59 21144
imp 21145 89
all 21146
imp 21147 89
imp 5504 21148
imp 322 21149
all 21150
= 113 21139
imp 21152 89
all 21153
imp 21154 89
imp 21155 89
imp 21151 21156
imp 21157 89
imp 21158 89
imp 21143 21159
imp 21160 89
spec 21136 20437 2276
= 309 168
imp 21163 89
all 21164
imp 21165 89
spec 329 1 2276
spec 328 6 21167
mp 322 21168 2276
spec 313 5 2276
mp 21166 21169 21170
mp 21143 2276 21171
imp 21010 89
= 70 112
imp 21174 89
all 21175
imp 21176 89
= 70 148
imp 21178 89
all 21179
imp 21180 89
imp 21177 21181
spec 342 1 2276
spec 341 5 21183
spec 21182 168 21184
imp 441 490
imp 322 21186
spec 21187 1 2276
mp 322 21188 2276
spec 344 17 18505
spec 209 168 18503
mp 5504 21191 2276
mp 21173 21192 2276
mp 380 21190 21193
mp 357 21189 21194
mp 361 21185 21195
mp 21148 2276 21196
intro 21197
= 64 21139
spec 21146 5 2276
= 3189 21144
subst 2389 1 168 2276 2391
* 1 376
= 381 21203
spec 66 168 2276
spec 21204 5 21205
subst 21201 168 1 21202 21206
mp 21199 21200 21207
intro 21208
mp 21148 2276 21209
intro 21210
mp 21173 21198 21211
intro 21212
dne 21213
intro 21214
intro 21215
gen 21216
mp 21151 2276 21217
= 8 21139
imp 21219 89
all 21220
imp 21221 89
spec 3137 1 3139
spec 16262 20437 21223
mp 121 21224 2276
spec 352 1 2276
spec 351 6 21226
mp 21166 21227 21170
mp 21222 21225 21228
mp 21155 21218 21229
intro 21230
mp 21158 21172 21231
intro 21232
mp 21161 21162 21233
intro 21234
intro 21235
mp 121 2276 2276
intro 21237
intro 21238
mp 366 2276 21239
intro 21240
dne 21241
mp 121 21236 21242
intro 21243
mp 364 2276 2276
intro 21245
intro 21246
mp 366 2276 21247
intro 21248
dne 21249
mp 364 21244 21250
intro 21251
mp 367 2276 2276
intro 21253
intro 21254
mp 369 2276 21255
intro 21256
dne 21257
mp 367 21252 21258
intro 21259
mp 369 2276 14762
intro 21261
dne 21262
mp 322 21260 21263
intro 21264
mp 370 21265 2276
mp 21138 2276 21266
intro 21267
gen 21268
mp 372 2276 21269
intro 21270
dne 21271
intro 21272
gen 21273
mp 21074 21122 21274
gen 21275
mp 375 21061 21276
intro 21277
+ 16755 1
= 21279 69
imp 21280 89
all 21281
imp 21282 89
= 25 16755
imp 21284 89
all 21285
imp 21286 89
= 113 17526
imp 21288 89
all 21289
imp 21290 89
+ 17526 1
= 21292 5
imp 21293 89
all 21294
imp 21295 89
imp 21296 121
imp 21291 21297
spec 16263 6782 16264
spec 21298 59 21299
= 5 6782
imp 2433 121
spec 110 5 2276
spec 21302 6782 21303
= 1 16755
refl 6782
law 21306
subst 21305 6782 5 16773 21307
mp 21301 21304 21308
mp 21287 21300 21309
= 21292 148
imp 21311 89
all 21312
imp 21313 89
imp 322 21314
imp 3196 21315
= 147 17537
imp 21317 89
all 21318
imp 21319 89
imp 108 21320
imp 6175 21321
all 21322
= 2167 112
imp 21324 89
all 21325
imp 21326 89
+ 6870 1
= 21328 148
imp 21329 89
all 21330
imp 21331 89
imp 108 21332
imp 21327 21333
all 21334
all 21335
spec 157 5 2276
spec 21336 5 21337
spec 21323 51 21338
spec 21316 1 21339
mp 6538 21340 14795
mp 322 21341 2276
mp 21283 21310 21342
intro 21343
gen 21344
gen 21345
mp 353 21278 21346
intro 21347
+ 19214 1
= 21349 19212
imp 21350 89
all 21351
imp 21352 89
= 9166 18
imp 21354 89
all 21355
imp 21356 89
imp 21357 16260
all 21358
spec 166 5 2276
spec 21359 1 21360
spec 164 51 21361
= 169 19212
imp 21363 89
all 21364
imp 21365 89
= 21349 168
imp 21367 89
all 21368
imp 21369 89
+ 17670 1
= 21371 376
imp 21372 89
all 21373
imp 21374 89
= 21371 5
imp 21376 89
all 21377
imp 21378 89
imp 12363 21379
imp 21375 21380
+ 16910 1
= 21382 17
imp 21383 89
all 21384
imp 21385 89
= 21382 5
imp 21387 89
all 21388
imp 21389 89
imp 108 21390
imp 21386 21391
all 21392
spec 125 19212 2276
spec 21393 6 21394
spec 21381 19240 21395
= 19212 6
imp 19216 21379
spec 110 19212 2276
spec 21398 6 21399
subst 21010 6 8731 19229 21012
subst 19216 8731 6 21401 19213
mp 21397 21400 21402
mp 21370 21396 21403
= 7 19212
imp 21405 89
all 21406
imp 21407 89
= 736 168
imp 21409 89
all 21410
imp 21411 89
imp 186 12363
imp 21412 21413
spec 12368 193 12369
spec 21414 19240 21415
mp 173 21416 2276
= 193 19240
imp 19239 186
spec 110 193 2276
spec 21419 19240 21420
subst 19243 19240 309 19242 19257
subst 19239 309 19240 21422 19259
mp 21418 21421 21423
mp 21408 21417 21424
mp 21366 21404 21425
mp 21353 21362 21426
intro 21427
gen 21428
gen 21429
mp 346 21348 21430
intro 21431
= 3634 426
imp 21433 89
all 21434
imp 21435 89
* 112 64
= 21437 69
spec 21434 64 2276
* 127 6865
= 21440 1
* 331 5
* 17537 17
= 21443 3189
refl 21442
law 21445
subst 21444 331 17 2276 21446
= 1 21443
spec 10156 1 10157
spec 17572 5 21449
subst 21448 21442 21437 21450 21446
subst 21441 21442 69 21447 21451
mp 21438 21439 21452
intro 21453
mp 21436 2276 21454
intro 21455
gen 21456
mp 334 2276 21457
intro 21458
dne 21459
intro 21460
gen 21461
gen 21462
gen 21463
mp 343 21432 21464
intro 21465
+ 18777 1
= 21467 69
imp 21468 89
all 21469
imp 21470 89
= 309 18777
imp 21472 89
all 21473
imp 21474 89
= 21467 5
imp 21476 89
all 21477
imp 21478 89
imp 21479 322
imp 21475 21480
spec 2907 18777 2908
spec 21481 59 21482
= 51 18777
= 51 1
imp 21485 322
spec 110 51 2276
spec 21486 18777 21487
= 1 18777
refl 18777
law 21490
subst 21489 18777 51 18792 21491
mp 21484 21488 21492
mp 21475 21483 21493
= 21467 148
imp 21495 89
all 21496
imp 21497 89
imp 322 21498
imp 567 21499
= 3203 17537
imp 21501 89
all 21502
imp 21503 89
imp 108 21504
imp 437 21505
all 21506
spec 3211 5 3212
spec 21507 51 21508
spec 21500 1 21509
mp 318 21510 2276
mp 322 21511 2276
mp 21471 21494 21512
intro 21513
intro 21514
gen 21515
gen 21516
mp 330 21466 21517
intro 21518
imp 97 313
spec 175 0 2276
spec 21520 1 21521
mp 97 21522 4647
gen 21523
mp 314 21519 21524
intro 21525
= 51 247
imp 21527 89
all 21528
imp 21529 89
imp 21530 89
imp 245 21531
imp 21532 89
= 51 266
imp 21534 89
all 21535
imp 21536 89
imp 21537 89
imp 264 21538
imp 21539 89
= 51 285
imp 21541 89
all 21542
imp 21543 89
imp 21544 89
imp 283 21545
imp 21546 89
imp 21540 21547
imp 258 21548
all 21549
all 21550
imp 21533 89
imp 21551 21552
imp 21553 89
imp 21554 89
imp 21533 21555
imp 21556 89
imp 21557 89
all 21558
imp 21559 89
spec 306 51 2276
s 18777
= 239 21562
imp 21563 89
all 21564
imp 21565 89
* 1 21562
+ 21567 51
= 51 21568
imp 21569 89
all 21570
imp 21571 89
imp 21572 89
imp 21566 21573
imp 21574 89
* 168 51
s 21576
= 7 21577
imp 21578 89
all 21579
imp 21580 89
* 1 21577
+ 21582 5
= 51 21583
imp 21584 89
all 21585
imp 21586 89
imp 21587 89
imp 21581 21588
imp 21589 89
* 277 51
s 21591
= 276 21592
imp 21593 89
all 21594
imp 21595 89
* 1 21592
+ 21597 274
= 51 21598
imp 21599 89
all 21600
imp 21601 89
imp 21602 89
imp 21596 21603
imp 21604 89
imp 21590 21605
imp 258 21606
all 21607
all 21608
imp 21575 89
imp 21609 21610
imp 21611 89
imp 21612 89
imp 21575 21613
imp 21614 89
spec 21558 51 2276
+ 238 0
= 21617 21562
spec 21564 0 2276
= 21617 1
+ 51 51
= 1 21562
= 21562 1
= 1 21621
= 21621 1
+ 51 0
s 21626
= 21627 193
refl 21627
law 21629
subst 21628 21626 51 6391 21630
addS 51 0
law 21632
subst 21625 21627 238 21631 21633
refl 21621
law 21635
subst 21624 21621 238 21634 21636
= 21562 193
refl 21562
law 21639
subst 21638 18777 51 18792 21640
subst 21623 238 21621 21637 21641
subst 21622 21562 21621 21642 21640
+ 21621 0
add0 21621
law 21645
= 21617 19245
refl 21617
law 21648
subst 21647 238 21621 21637 21649
subst 21620 21644 21621 21646 21650
subst 21620 21621 21562 21643 21651
mp 21618 21619 21652
intro 21653
mp 21566 2276 21654
* 0 21562
+ 21656 51
= 51 21657
spec 21570 0 2276
= 1 21657
= 21657 1
+ 0 51
spec 3 51 2276
= 21657 19240
= 21656 1
* 0 21621
spec 49 21621 2276
= 21656 48
refl 21656
law 21669
subst 21668 21562 21621 21642 21670
subst 21665 21666 0 21667 21671
refl 21657
law 21673
subst 21664 21656 0 21672 21674
subst 21661 21662 51 21663 21675
subst 21660 21657 51 21676 21674
mp 21658 21659 21677
intro 21678
mp 21572 21655 21679
intro 21680
mp 21575 2276 21681
mp 21609 2276 14844
mp 21575 21683 21681
intro 21684
mp 21612 21682 21685
intro 21686
mp 21615 21616 21687
intro 21688
mp 21560 21561 21689
intro 21690
mp 308 21526 21691
intro 21692
imp 2389 89
spec 209 5 18503
imp 365 357
spec 206 5 2276
spec 21696 1 21697
mp 200 21698 2276
mp 204 21695 21699
spec 21302 1 21303
subst 2389 1 5 2276 2391
mp 104 21701 21702
mp 108 2276 21703
intro 21704
mp 21694 21700 21705
intro 21706
gen 21707
gen 21708
mp 237 21693 21709
intro 21710
imp 117 89
= 221 220
* 112 193
= 220 21714
imp 21715 5545
imp 1770 21716
= 21714 221
= 112 5
imp 21718 21719
imp 16260 21720
all 21721
spec 226 5 2276
spec 21722 17 21723
spec 21717 1 21724
imp 21130 441
spec 206 17 2276
spec 21726 5 21727
mp 21712 21728 2276
mp 453 21725 21729
* 112 6
= 1 21731
refl 220
law 21733
subst 21732 220 221 2276 21734
mp 21713 21730 21735
subst 3253 5 17 21736 3527
mp 37 2276 21737
intro 21738
= 21714 220
imp 21740 5543
imp 132 21741
* 127 193
= 21743 221
= 127 5
imp 21744 21745
imp 3130 21746
all 21747
spec 226 17 2276
spec 21748 5 21749
spec 21742 1 21750
mp 117 21751 2276
mp 222 21752 2276
mp 37 2276 21753
intro 21754
mp 21712 21739 21755
intro 21756
dne 21757
intro 21758
gen 21759
gen 21760
gen 21761
mp 230 21711 21762
intro 21763
= 20437 0
= 127 128
= 1 6609
refl 6576
law 21768
subst 21767 6576 112 17677 21769
subst 21766 0 1 2392 21770
subst 6857 113 17 2276 21771
intro 21772
= 21006 0
= 10423 0
imp 21775 191
spec 218 64 2276
spec 21776 1 21777
+ 6865 5
= 21779 1
= 1 21139
mulS 1 5
law 21782
refl 20437
law 21784
subst 21781 20437 21006 21783 21785
subst 21780 20437 0 2276 21786
mp 21774 21778 21787
mp 191 21773 21788
intro 21789
+ 21731 20437
+ 21731 0
= 21791 21792
+ 1 21139
= 21794 19245
= 21139 0
imp 21795 21796
+ 1 21144
= 21798 13
= 21144 5
imp 21799 21800
all 21801
spec 46 20437 2276
spec 21802 0 21803
spec 21797 21731 21804
* 127 168
+ 21806 21139
= 21807 1
* 113 6
* 9165 168
= 21810 1
* 17 6
* 112 168
= 21813 1
+ 21806 0
= 1 21815
add0 21731
law 21817
refl 21792
law 21819
subst 21816 21792 21731 21818 21820
= 1 21806
refl 21731
law 21823
subst 21822 21731 21812 2276 21824
subst 21814 21731 21792 21821 21825
* 1 168
= 21810 21827
refl 21809
law 21829
subst 21828 113 17 2276 21830
subst 21811 21812 21792 21826 21831
+ 3154 112
+ 64 21833
+ 1 21834
= 1 21810
* 14598 8731
+ 5 127
* 21838 19196
= 21839 1
+ 1 64
+ 21841 21833
+ 19471 1
+ 5 10423
= 21843 21844
spec 22 64 16702
spec 21845 21833 21846
* 1 8731
* 112 8731
+ 21848 21849
* 5 19196
* 127 19196
+ 21851 21852
= 21853 1
+ 21841 21849
+ 19471 21852
= 21856 21843
= 21852 1
+ 112 3154
spec 17128 3154 17129
+ 17526 148
* 127 51
+ 21862 146
= 21863 1
+ 112 148
+ 127 146
= 21866 128
refl 21865
law 21868
subst 21867 148 3154 18047 21869
= 21863 19781
spec 53 112 2276
refl 21861
law 21873
subst 21871 17526 112 21872 21874
subst 21864 21865 21859 21870 21875
* 127 309
+ 21862 3634
= 21877 21878
spec 19549 51 19550
spec 21879 5 21880
subst 21858 21861 21859 21876 21881
subst 21858 21859 21833 21860 21882
refl 21855
law 21884
subst 21857 21849 21833 21883 21885
+ 1 21852
= 21853 21887
= 21851 1
+ 52 64
+ 6782 6865
+ 1 6865
= 21891 21892
refl 21890
law 21894
subst 21893 52 1 6785 21895
spec 16815 5 16816
subst 21889 21890 21841 21896 21897
refl 21850
law 21899
subst 21888 21848 21841 21898 21900
subst 21854 21855 21842 21886 21901
* 21838 1
+ 59 3634
= 21903 21904
spec 79 112 16826
spec 21905 8731 21906
subst 21840 21850 21842 21902 21907
subst 21840 21842 21835 21847 21908
* 14598 6
* 21838 168
= 21911 21903
refl 21910
law 21913
subst 21912 6 8731 19229 21914
spec 17128 1 17129
subst 21828 113 14598 21916 21830
subst 21811 21910 21837 21915 21917
subst 21811 21837 21835 21909 21918
subst 21836 21809 21835 21919 21830
+ 21833 21841
+ 3164 127
+ 21922 19471
= 21923 1
+ 64 112
+ 1 21925
+ 3154 21926
+ 6865 127
+ 5 21928
+ 3164 21929
= 21930 1
+ 3154 21925
+ 1 21932
+ 3164 21928
+ 5 21934
= 21935 8
+ 3164 10423
+ 6865 3169
= 21937 21938
spec 19673 64 19674
spec 21939 112 21940
refl 21933
law 21942
subst 21936 21932 21834 21941 21943
spec 19673 1 19674
spec 18657 21925 21945
subst 21931 21933 21835 21944 21946
+ 112 21841
+ 3154 21948
+ 127 19471
+ 3164 21950
= 21951 3169
= 21950 1
+ 112 64
+ 1 21954
+ 127 6865
+ 5 21956
= 21957 8
spec 17128 64 17129
refl 21955
law 21960
subst 21958 21954 21925 21959 21961
spec 17149 64 17150
subst 21953 21955 21926 21962 21963
refl 21949
law 21965
subst 21952 21948 21926 21964 21966
+ 21922 1
+ 3164 128
= 21968 21969
+ 9661 5
+ 21971 1
= 21972 19669
all 21973
spec 23 3154 2276
spec 21974 112 21975
spec 21970 21841 21976
subst 21924 21949 21927 21967 21977
subst 21924 21927 21835 21947 21978
+ 21833 20437
+ 21922 21139
= 21981 21968
= 21139 1
= 21139 59
subst 21984 6 8731 19229 21785
subst 21983 21848 21841 21898 21985
refl 21980
law 21987
subst 21982 20437 21841 21986 21988
= 21807 21794
= 21806 1
= 21806 3634
subst 21992 6 8731 19229 21824
subst 21991 21849 21833 21883 21993
refl 21791
law 21995
subst 21990 21731 21833 21994 21996
subst 21808 21980 21921 21989 21997
subst 21808 21921 21835 21979 21998
subst 21808 21835 21809 21920 21999
subst 21808 21809 21792 21832 22000
mp 21793 21805 22001
mp 21765 21790 22002
mp 5543 2276 22003
intro 22004
gen 22005
mp 116 2276 22006
intro 22007
dne 22008
intro 22009
intro 22010
gen 22011
gen 22012
gen 22013
mp 227 21764 22014
intro 22015
+ 5 193
= 22017 0
= 193 0
imp 22018 22019
imp 217 22020
all 22021
= 19245 0
imp 22023 890
ind 217
mp 22024 22025 13142
= 9 0
nz 8
law 22028
s 18
= 22030 1
+ 17 6
= 1 22032
addS 5 1
law 22034
refl 22017
law 22036
subst 22033 22017 9 22035 22037
subst 22031 22017 0 2276 22038
mp 22027 22029 22039
intro 22040
dne 22041
intro 22042
intro 22043
gen 22044
mp 22022 22026 22045
gen 22046
mp 219 22016 22047
intro 22048
spec 13767 1 13768
mp 108 22050 2276
mp 187 22051 2276
mp 186 13148 22052
mp 204 22053 2276
mp 6533 13144 22054
intro 22055
dne 22056
intro 22057
intro 22058
gen 22059
gen 22060
mp 215 22049 22061
intro 22062
spec 1763 1 2276
= 5616 1
= 1 133
refl 135
law 22067
subst 22066 135 17 2276 22068
subst 3867 17 135 22069 3869
= 5616 128
+ 51 14598
+ 112 193
+ 127 6
= 1 22074
= 22074 1
+ 112 309
+ 127 8731
= 22078 1
+ 51 113
+ 51 9165
= 22081 309
refl 22080
law 22083
subst 22082 113 14598 21916 22084
+ 127 309
+ 51 128
= 22086 22087
spec 17140 51 17141
spec 22088 1 22089
subst 22079 22080 22072 22085 22090
= 22074 128
refl 22073
law 22093
subst 22092 193 309 19259 22094
subst 22076 22077 22072 22091 22095
subst 22075 22073 22072 22096 22094
+ 17481 1
+ 16888 5
= 22099 1
+ 16888 1
= 22101 22087
spec 8735 112 8736
spec 22102 1 22103
subst 22100 22080 22072 22085 22104
= 5616 13
refl 736
law 22107
subst 22106 376 17481 17687 22108
subst 22065 22098 22072 22105 22109
subst 22065 22072 22073 22097 22110
subst 22071 193 5 19991 22111
subst 22065 135 17 22070 22112
mp 1728 22064 22113
intro 22114
mp 1765 2276 22115
intro 22116
gen 22117
mp 196 4693 22118
intro 22119
dne 22120
mp 1731 2276 22121
intro 22122
= 112 113
= 1 6576
refl 6568
law 22126
subst 22125 6568 17 19619 22127
subst 22124 0 1 2392 22128
subst 3143 25 5 2276 22129
mp 37 2276 22130
intro 22131
dne 22132
mp 1731 2276 22133
intro 22134
mp 192 22123 22135
intro 22136
dne 22137
mp 1731 2276 22138
intro 22139
gen 22140
mp 107 2276 22141
intro 22142
dne 22143
intro 22144
intro 22145
gen 22146
gen 22147
mp 211 22063 22148
intro 22149
imp 1314 5438
all 22151
imp 206 22152
all 22153
imp 97 89
imp 22155 4619
all 22156
ind 206
mp 97 2276 4647
intro 22159
dne 22160
intro 22161
gen 22162
mp 22157 22158 22163
spec 175 1 2276
spec 174 17 22165
spec 21726 1 2276
= 633 6
imp 22168 89
all 22169
imp 22170 89
imp 706 22171
spec 175 17 2276
spec 22172 1 22173
mp 121 22174 2276
subst 5551 193 5 19991 22175
mp 1731 2276 22176
intro 22177
mp 365 22167 22178
mp 357 22166 22179
subst 21126 193 5 19991 22180
mp 4507 2276 22181
intro 22182
gen 22183
mp 196 4693 22184
intro 22185
dne 22186
mp 5438 2276 22187
intro 22188
spec 97 6 2276
subst 5504 0 1 2392 22190
mp 5438 2276 22191
intro 22192
mp 192 22189 22193
intro 22194
dne 22195
intro 22196
gen 22197
intro 22198
gen 22199
mp 22154 22164 22200
mp 207 22150 22201
intro 22202
imp 22019 89
= 6 193
imp 22205 89
all 22206
imp 22207 89
imp 22204 22208
imp 198 22209
all 22210
imp 890 89
= 0 193
imp 22213 89
all 22214
imp 22215 89
imp 22212 22216
ind 198
mp 890 2276 4367
intro 22219
dne 22220
intro 22221
mp 22217 22218 22222
= 193 193
spec 22206 1 2276
refl 193
law 22226
mp 22224 22225 22227
intro 22228
intro 22229
intro 22230
gen 22231
mp 22211 22223 22232
mp 199 22203 22233
intro 22234
spec 110 1 2276
spec 109 5 22236
subst 3253 5 1 2276 3527
mp 2389 22237 22238
mp 204 13149 22239
mp 6533 13144 22240
intro 22241
intro 22242
gen 22243
gen 22244
mp 190 22235 22245
intro 22246
nz 1
law 22248
= 22017 6566
+ 1 6
= 22251 19245
= 6 0
imp 22252 22253
+ 1 168
= 22255 13
= 168 5
imp 22256 22257
all 22258
spec 46 193 2276
spec 22259 0 22260
spec 22254 5 22261
= 22032 1
= 1 6568
refl 6566
law 22265
subst 22264 6566 5 6777 22266
subst 19195 5 6566 22267 2276
+ 17 8731
= 22269 1
+ 17 309
= 22271 19205
spec 16983 51 16984
spec 22272 1 22273
subst 22270 8733 19192 19203 22274
= 22032 25
subst 22276 193 309 19259 22037
subst 22263 18141 19192 22275 22277
subst 22263 19192 7 19234 22278
subst 22263 7 6566 22268 22279
mp 22250 22262 22280
mp 22019 22249 22281
mp 89 2276 22282
intro 22283
gen 22284
mp 179 2276 22285
intro 22286
dne 22287
intro 22288
gen 22289
mp 182 22247 22290
intro 22291
spec 21410 1 2276
+ 376 5
= 22294 193
= 1 135
refl 25
law 22297
subst 22296 25 5 2276 22298
subst 3253 5 25 22299 3527
= 22294 1
+ 51 42
s 25
s 135
= 1 22304
= 22304 1
+ 42 51
+ 5 112
+ 22308 51
= 22309 1
+ 1 19196
spec 18142 17 18144
+ 1 19214
+ 5 17670
= 22314 8
refl 22313
law 22316
subst 22315 19214 19196 19614 22317
+ 22308 1
= 22319 16981
spec 22 17 16702
spec 22320 51 22321
subst 22310 22313 22311 22318 22322
subst 22310 22311 22302 22312 22323
s 42
= 1 22309
+ 42 0
s 22327
+ 22308 0
s 22329
= 22330 193
add0 42
law 22332
refl 22328
law 22334
subst 22331 22327 42 22333 22335
addS 42 0
law 22337
subst 22310 22328 22325 22336 22338
refl 22307
law 22340
subst 22326 22307 22325 22339 22341
= 22304 193
spec 14599 1 14600
refl 22303
law 22345
subst 22343 25 42 22344 22346
subst 22306 22325 22307 22342 22347
subst 22306 22307 22302 22324 22348
subst 22305 22303 22302 22349 22346
+ 17481 5
= 22351 1
+ 51 135
= 22353 309
refl 19205
law 22355
subst 22354 25 42 22344 22356
= 22098 22080
spec 8735 17 8736
spec 22358 1 22359
subst 22352 19205 22302 22357 22360
= 22294 13
refl 169
law 22363
subst 22362 168 19196 19629 22364
subst 22301 19204 22302 22361 22365
subst 22301 22302 22303 22350 22366
subst 22295 25 5 22300 22367
mp 170 22293 22368
intro 22369
mp 21412 2276 22370
intro 22371
gen 22372
mp 107 2276 22373
intro 22374
dne 22375
intro 22376
gen 22377
gen 22378
mp 176 22292 22379
intro 22380
spec 130 1 2276
+ 113 5
= 22383 18
= 9166 113
= 9165 112
imp 22385 22386
= 14306 8
= 14305 5
imp 22388 22389
all 22390
spec 40 113 2276
spec 22391 17 22392
spec 22387 5 22393
+ 9165 17
= 22395 1
+ 1 22308
+ 133 5
= 1 22398
= 22398 1
+ 17 127
+ 22401 5
= 22402 1
+ 5 14598
spec 32 112 16999
+ 17 9165
= 22406 25
refl 16981
law 22408
subst 22407 113 14598 21916 22409
+ 22401 1
+ 17 128
= 22411 22412
spec 16661 112 16662
spec 22413 1 22414
subst 22403 16981 22404 22410 22415
subst 22403 22404 22397 22405 22416
= 22398 13
spec 17128 5 17129
refl 159
law 22420
subst 22418 135 22308 22419 22421
subst 22400 22319 22397 22417 22422
subst 22399 159 22397 22423 22421
+ 14598 5
+ 21838 17
= 22426 1
+ 1 135
+ 5 133
= 22429 8
refl 22428
law 22431
subst 22430 135 22308 22419 22432
+ 21838 1
= 22434 17148
spec 22 112 16702
spec 22435 5 22436
subst 22427 22428 22397 22433 22437
= 22395 42
refl 22383
law 22440
subst 22439 113 14598 21916 22441
subst 22396 22425 22397 22438 22442
subst 22396 22397 159 22424 22443
subst 22396 159 18 2276 22444
mp 22384 22394 22445
mp 114 22382 22446
intro 22447
mp 132 2276 22448
intro 22449
gen 22450
mp 162 2276 22451
intro 22452
dne 22453
intro 22454
gen 22455
gen 22456
gen 22457
mp 167 22381 22458
intro 22459
+ 10160 1
= 22461 146
imp 22462 89
all 22463
imp 22464 89
+ 10162 1
= 22466 10160
imp 22467 89
all 22468
imp 22469 89
+ 3154 3634
+ 10160 22471
= 22472 146
spec 22468 22471 2276
+ 3164 64
+ 10162 22475
= 22476 6899
= 1 16559
refl 549
law 22479
subst 22478 549 127 2276 22480
subst 3874 127 549 22481 3876
* 16559 5
+ 3164 22483
+ 10162 22484
* 16559 1
= 22485 22486
= 1 9165
refl 113
law 22489
subst 22488 113 17 2276 22490
subst 3867 17 113 22491 3869
= 22485 1
+ 3154 9661
+ 10199 22494
+ 64 22495
* 549 113
* 16559 9165
= 1 22498
= 22498 1
+ 5 442
* 22501 14598
+ 17 586
* 22503 21838
= 22504 1
+ 64 3154
+ 10199 9661
+ 22506 22507
+ 6865 3164
+ 7535 9678
+ 22509 22510
= 22511 1
+ 3154 22507
+ 64 22513
+ 3164 22510
+ 6865 22515
= 22516 10423
+ 3164 16633
+ 7535 3169
= 22518 22519
spec 19673 10199 19674
spec 22520 9661 22521
refl 22514
law 22523
subst 22517 22513 22495 22522 22524
+ 22509 1
= 22526 21938
spec 11332 3154 11333
spec 22527 22507 22528
subst 22512 22514 22496 22525 22529
* 5 14598
* 442 14598
+ 22531 22532
* 17 21838
* 586 21838
+ 22534 22535
= 22536 1
+ 22506 22532
+ 22509 22535
= 22539 22526
= 22535 1
+ 10207 10160
+ 7543 10162
= 22543 1
+ 10199 10160
+ 7535 10162
= 22546 16633
refl 22545
law 22548
subst 22547 10160 9661 10165 22549
+ 1 10162
= 22543 22551
refl 22542
law 22553
subst 22552 10207 10199 10212 22554
subst 22544 22545 22507 22550 22555
* 586 8
+ 7543 6849
= 22557 22558
spec 10287 1 10288
spec 22559 112 22560
subst 22541 22542 22507 22556 22561
refl 22538
law 22563
subst 22540 22532 22507 22562 22564
+ 1 22535
= 22536 22566
= 22534 1
+ 59 3154
+ 69 3164
= 22570 19493
refl 22569
law 22572
subst 22571 59 64 3886 22573
spec 72 112 10853
subst 22568 22569 22506 22574 22575
refl 22533
law 22577
subst 22567 22531 22506 22576 22578
subst 22537 22538 22508 22565 22579
* 22503 1
+ 70 6849
= 22581 22582
spec 10467 442 10468
spec 22583 14598 22584
subst 22505 22533 22508 22580 22585
subst 22505 22508 22496 22530 22586
* 22501 113
* 22503 9165
= 22589 22581
refl 22588
law 22591
subst 22590 113 14598 21916 22592
* 1 9165
= 22498 22594
spec 8836 5 8837
refl 22497
law 22597
subst 22595 549 22501 22596 22598
subst 22500 22588 22502 22593 22599
subst 22500 22502 22496 22587 22600
subst 22499 22497 22496 22601 22598
+ 10199 3154
+ 64 22603
+ 9661 22604
+ 7535 3164
+ 6865 22606
+ 9678 22607
= 22608 1
+ 9661 22603
+ 64 22610
+ 9678 22606
+ 6865 22612
= 22613 10423
= 22612 1
+ 9661 3154
+ 10199 22616
+ 9678 3164
+ 7535 22618
= 22619 16633
+ 9678 1
+ 1 9678
= 22621 22622
spec 15 9661 2276
spec 22623 3154 22624
refl 22617
law 22626
subst 22620 22616 22494 22625 22627
+ 9678 16633
+ 7535 22621
= 22629 22630
+ 9699 8
+ 9699 1
+ 5 22633
= 22632 22634
all 22635
spec 34 9661 2276
spec 22636 10199 22637
spec 22631 3154 22638
subst 22615 22617 22495 22628 22639
refl 22611
law 22641
subst 22614 22610 22495 22640 22642
+ 9678 10423
+ 6865 22621
= 22644 22645
spec 22636 64 22637
spec 22646 22603 22647
subst 22609 22611 22496 22643 22648
* 549 1
+ 3154 22650
+ 9661 22651
+ 9678 22484
= 22653 22621
= 22484 1
+ 64 10199
+ 3154 22656
+ 6865 7535
+ 3164 22658
= 22659 1
+ 3154 10199
+ 64 22661
+ 3164 7535
+ 6865 22663
= 22664 10423
spec 19494 10199 19495
refl 22662
law 22667
subst 22665 22661 22603 22666 22668
spec 21939 10199 21940
subst 22660 22662 22604 22669 22670
= 22484 3169
= 22483 1
* 22501 1
* 22503 5
= 22675 1
+ 59 10207
+ 69 7543
= 22678 1
+ 64 10207
+ 6865 7543
= 22681 10423
refl 22680
law 22683
subst 22682 10207 10199 10212 22684
= 22678 10867
refl 22677
law 22687
subst 22686 59 64 3886 22688
subst 22679 22680 22656 22685 22689
spec 22583 1 22584
subst 22676 22677 22656 22690 22691
= 22483 64
refl 22650
law 22694
subst 22693 549 22501 22596 22695
subst 22673 22674 22656 22692 22696
refl 22651
law 22698
subst 22672 22650 22656 22697 22699
subst 22655 22657 22604 22671 22700
refl 22652
law 22702
subst 22654 22651 22604 22701 22703
+ 1 22484
= 22485 22705
+ 10160 22651
refl 22707
law 22708
subst 22706 10160 9661 10165 22709
subst 22493 22652 22605 22704 22710
subst 22493 22605 22496 22649 22711
subst 22493 22496 22497 22602 22712
subst 22487 113 17 22492 22713
subst 22477 549 127 22482 22714
mp 22473 22474 22715
intro 22716
mp 22470 2276 22717
intro 22718
gen 22719
mp 116 2276 22720
intro 22721
dne 22722
mp 22465 2276 22723
intro 22724
gen 22725
mp 131 2276 22726
intro 22727
dne 22728
intro 22729
intro 22730
gen 22731
gen 22732
gen 22733
gen 22734
mp 158 22460 22735
intro 22736
+ 1033 1
= 22738 133
imp 22739 89
all 22740
imp 22741 89
+ 3926 1
= 22743 1033
imp 22744 89
all 22745
imp 22746 89
+ 1033 8
= 22748 133
spec 22745 8 2276
+ 3926 18
= 22751 14598
+ 16559 1
= 22751 22753
= 22751 1
+ 112 442
+ 5 22756
+ 1 22757
+ 549 113
+ 16559 9165
= 1 22760
= 22760 1
+ 22501 14598
+ 22503 21838
= 22764 1
+ 1 22756
+ 5 22766
spec 32 22756 16999
+ 442 14598
+ 5 22769
+ 586 21838
+ 17 22771
= 22772 25
= 22771 1
+ 1 1033
+ 5 3926
= 22776 8
spec 8836 112 8837
refl 22775
law 22779
subst 22777 1033 22756 22778 22780
+ 586 8
+ 5 1104
= 22782 22783
spec 8697 1 8698
spec 22784 112 22785
subst 22774 22775 22766 22781 22786
refl 22770
law 22788
subst 22773 22769 22766 22787 22789
+ 22503 1
+ 17 1104
= 22791 22792
spec 16661 442 16662
spec 22793 14598 22794
subst 22765 22770 22767 22790 22795
subst 22765 22767 22758 22768 22796
+ 22501 113
+ 22503 9165
= 22799 22791
refl 22798
law 22801
subst 22800 113 14598 21916 22802
+ 1 9165
= 22760 22804
refl 22759
law 22806
subst 22805 549 22501 22596 22807
subst 22762 22798 22763 22803 22808
subst 22762 22763 22758 22797 22809
subst 22761 22759 22758 22810 22807
+ 22756 13
+ 127 586
+ 22813 16711
= 22814 1
+ 1 22501
+ 112 22816
+ 5 22503
+ 127 22818
= 22819 1
+ 112 22501
+ 1 22821
+ 127 22503
+ 5 22823
= 22824 8
+ 127 25
= 22826 22412
spec 17140 5 17141
spec 22827 442 22828
refl 22822
law 22830
subst 22825 22821 22757 22829 22831
spec 17149 22501 17150
subst 22820 22822 22758 22832 22833
+ 442 13
+ 112 22835
+ 586 16711
+ 127 22837
= 22838 128
= 22837 1
+ 1 549
+ 5 16559
= 22842 8
refl 22841
law 22844
subst 22843 549 22501 22596 22845
spec 22784 5 22785
subst 22840 22841 22816 22846 22847
refl 22836
law 22849
subst 22839 22835 22816 22848 22850
+ 22813 1
+ 127 1104
= 22852 22853
+ 549 1
= 22855 17137
all 22856
spec 23 112 2276
spec 22857 442 22858
spec 22854 13 22859
subst 22815 22836 22817 22851 22860
subst 22815 22817 22758 22834 22861
+ 22756 8
+ 22813 18
= 22864 22852
refl 22863
law 22866
subst 22865 8 13 16941 22867
+ 1 18
= 22751 22869
refl 22748
law 22871
subst 22870 1033 22756 22778 22872
subst 22755 22863 22812 22868 22873
subst 22755 22812 22758 22862 22874
subst 22755 22758 22759 22811 22875
subst 22754 113 17 22492 22876
subst 22752 549 127 22482 22877
mp 22749 22750 22878
intro 22879
mp 22747 2276 22880
intro 22881
gen 22882
mp 116 2276 22883
intro 22884
dne 22885
mp 22742 2276 22886
intro 22887
gen 22888
mp 131 2276 22889
intro 22890
dne 22891
intro 22892
intro 22893
gen 22894
gen 22895
gen 22896
gen 22897
mp 145 22737 22898
intro 22899
= 9167 17
spec 21325 8 2276
+ 442 18
= 22903 1
= 22903 13
= 1 14305
subst 22906 9165 112 2276 14430
subst 4972 112 9165 22907 4974
+ 1 21838
+ 14305 5
= 1 22910
= 22910 1
+ 14595 5
= 22913 1
+ 5 11803
spec 32 127 16999
+ 17 549
= 22917 25
spec 11312 1 11313
refl 17148
law 22920
subst 22918 128 11803 22919 22921
+ 14595 1
+ 17 2167
= 22923 22924
spec 16661 127 16662
spec 22925 1 22926
subst 22914 17148 22915 22922 22927
subst 22914 22915 22909 22916 22928
= 22910 13
spec 11312 5 11313
refl 9166
law 22932
subst 22930 9165 21838 22931 22933
subst 22912 22434 22909 22929 22934
subst 22911 9166 22909 22935 22933
+ 127 13
+ 442 16711
= 22938 1
+ 5 14305
= 22940 8
refl 22804
law 22942
subst 22941 9165 21838 22931 22943
all 22784
spec 34 127 2276
spec 22945 1 22946
spec 17139 5 22947
subst 22939 22804 22909 22944 22948
= 22903 2167
refl 9167
law 22951
subst 22950 8 13 16941 22952
subst 22904 22937 22909 22949 22953
subst 22904 22909 9166 22936 22954
subst 22905 9165 112 22908 22955
subst 22904 113 17 22492 22956
mp 22901 22902 22957
intro 22958
mp 21327 2276 22959
intro 22960
gen 22961
mp 116 2276 22962
intro 22963
dne 22964
mp 16260 2276 22965
intro 22966
gen 22967
mp 116 2276 22968
intro 22969
dne 22970
intro 22971
intro 22972
gen 22973
gen 22974
gen 22975
mp 126 22900 22976
intro 22977
= 6566 1
spec 106 0 2276
= 6568 1
subst 22981 5 1 2276 6777
mp 22979 22980 22982
intro 22983
intro 22984
gen 22985
gen 22986
mp 111 22978 22987
intro 22988
= 19240 193
spec 100 51 2276
= 1 6
subst 22992 193 309 19259 22227
subst 19244 309 193 22993 19242
mp 22990 22991 22994
intro 22995
gen 22996
mp 103 22989 22997
intro 22998
spec 95 1 2276
spec 3 1 2276
mp 3 23000 23001
intro 23002
gen 23003
mp 98 22999 23004
intro 23005
= 19245 1
spec 90 0 2276
mp 23007 23008 19249
intro 23009
gen 23010
mp 93 23006 23011
intro 23012
* 69 193
* 17 221
= 23014 23015
imp 84 23016
all 23017
* 5 2434
= 1000 23019
ind 84
* 5 0
* 17 0
= 23023 70
= 1 23022
refl 2434
law 23026
subst 23025 2434 0 2436 23027
refl 23022
law 23029
subst 23024 0 2434 23028 23030
= 1 23023
mul0 5
law 23033
subst 23032 23022 0 23034 23030
subst 2327 23022 23019 23031 23035
mul0 59
law 23037
subst 3879 0 23019 23036 23038
mp 23020 23021 23039
* 426 6
= 23041 1
+ 82 69
* 426 5
+ 23044 426
= 23045 1
+ 83 69
+ 19914 426
= 23048 1
+ 59 5
* 17 23050
+ 69 17
* 112 23052
= 23053 331
= 1 21812
mulS 5 1
law 23056
refl 221
law 23058
subst 23055 221 23050 23057 23059
refl 23051
law 23061
subst 23054 23050 221 23060 23062
= 1 23053
+ 69 1
* 112 23065
+ 19914 331
= 23066 23067
spec 17540 59 17541
spec 23068 5 23069
subst 23064 23051 23047 23070 23062
subst 23049 23051 23015 23063 23071
= 23045 19001
refl 23043
law 23074
subst 23073 82 83 2276 23075
subst 23046 23047 23015 23072 23076
mulS 69 1
law 23078
subst 23042 23043 23015 23077 23079
intro 23080
gen 23081
mp 23018 23040 23082
gen 23083
gen 23084
mp 87 23013 23085
intro 23086
* 7782 5
= 23088 1
* 1 18
* 5 7782
= 23091 1
+ 3189 64
+ 3154 6865
= 23094 1
+ 70 64
+ 148 6865
+ 148 1
= 23097 23098
spec 66 1 2276
spec 65 5 23100
refl 23096
law 23102
subst 23099 64 59 23101 23103
= 23094 21892
spec 65 17 23100
refl 23093
law 23107
subst 23105 3189 70 23106 23108
subst 23095 23096 77 23104 23109
* 5 113
+ 3154 59
= 23111 23112
spec 73 17 16801
spec 23113 5 23114
subst 23092 23093 77 23110 23115
* 7782 1
* 1 7782
= 23117 23118
spec 66 18 2276
spec 23119 1 23120
subst 23089 23090 77 23116 23121
gen 23122
gen 23123
gen 23124
mp 81 23087 23125
intro 23126
* 17 22017
+ 69 220
= 23128 23129
imp 72 23130
all 23131
* 5 19245
+ 59 23022
= 23133 23134
ind 72
* 17 6566
= 23137 1
= 69 1
+ 59 0
+ 69 0
= 23141 23065
refl 23140
law 23143
subst 23142 0 23022 23035 23144
= 1 23141
add0 59
law 23147
subst 23146 23140 59 23148 23144
subst 23139 23140 23134 23145 23149
= 23137 70
refl 23133
law 23152
subst 23151 19245 1 19249 23153
subst 23138 59 23134 23150 23154
mp 23135 23136 23155
* 112 22032
= 23157 1
* 17 9
* 112 22030
= 23160 1
+ 68 17
* 112 18
+ 23163 112
= 23164 1
+ 71 17
+ 426 148
+ 23167 112
= 23168 1
+ 70 17
+ 69 23170
+ 148 112
+ 426 23172
+ 426 1
= 23173 23174
mulS 17 1
law 23176
subst 21732 220 23170 23177 21734
refl 23171
law 23179
subst 23175 23170 220 23178 23180
+ 23167 1
+ 426 23098
= 23182 23183
+ 3549 5
+ 23185 1
+ 3549 8
= 23186 23187
all 23188
spec 23 69 2276
spec 23189 70 23190
spec 23184 17 23191
subst 23169 23171 23129 23181 23192
= 23164 14598
refl 23162
law 23195
subst 23194 68 71 2276 23196
subst 23165 23166 23129 23193 23197
mulS 17 8
law 23199
subst 23161 23162 23129 23198 23200
= 23157 331
refl 23128
law 23203
subst 23202 22017 9 22035 23204
subst 23158 23159 23129 23201 23205
intro 23206
gen 23207
mp 23132 23156 23208
gen 23209
gen 23210
mp 75 23127 23211
intro 23212
= 221 20772
imp 65 23214
all 23215
= 2434 48
ind 65
= 23022 1
* 0 5
= 1 23220
spec 49 1 2276
refl 48
law 23223
subst 23221 48 0 23222 23224
subst 23219 0 48 23225 2436
mp 23217 23218 23226
= 21812 1
= 23052 1
+ 64 5
= 1 13783
spec 62 1 2276
spec 61 5 23232
refl 20772
law 23234
subst 23231 20772 23230 23233 23235
= 23052 42
refl 23050
law 23238
subst 23237 59 64 2276 23239
subst 23229 23230 20772 23236 23240
subst 23228 23050 20772 23241 23057
intro 23242
gen 23243
mp 23216 23227 23244
gen 23245
mp 67 23213 23246
intro 23247
* 6 193
+ 221 193
= 23249 23250
imp 61 23251
all 23252
+ 2434 0
= 20895 23254
ind 61
= 20899 1
+ 23022 0
= 1 23258
add0 2434
law 23260
refl 23254
law 23262
subst 23259 23254 2434 23261 23263
subst 2327 2434 23254 23264 23028
subst 23257 0 23254 23265 20903
mp 23255 23256 23266
* 168 6
= 23268 1
+ 274 168
= 23270 1
+ 60 6
+ 69 5
+ 23273 168
= 23274 1
+ 60 5
s 23276
+ 23273 17
s 23278
= 23279 1
+ 23050 1
s 23281
+ 23052 5
s 23283
= 23284 1
+ 23050 193
+ 23052 6
= 23287 22251
refl 23286
law 23289
subst 23288 23050 221 23060 23290
= 1 23287
addS 23050 1
law 23293
subst 23292 23286 23282 23294 23290
subst 23285 23286 23250 23291 23295
= 23279 193
+ 23273 1
+ 23065 5
= 23298 23299
+ 519 1
+ 23174 5
= 23301 23302
all 23303
spec 29 59 2276
spec 23304 1 23305
spec 23300 5 23306
refl 23277
law 23308
subst 23297 23276 23281 23307 23309
subst 23280 23282 23250 23296 23310
addS 60 5
law 23312
subst 23275 23277 23250 23311 23313
= 23270 22255
subst 23315 58 60 2276 21019
subst 23271 23272 23250 23314 23316
mulS 6 1
law 23318
subst 23269 21017 23250 23317 23319
intro 23320
gen 23321
mp 23253 23267 23322
gen 23323
mp 63 23248 23324
intro 23325
* 51 193
= 23327 193
imp 56 23328
all 23329
* 51 0
= 23331 0
ind 56
mul0 51
law 23334
mp 23332 23333 23335
* 51 6
= 23337 1
+ 55 51
+ 240 51
= 23340 1
+ 55 0
s 23342
+ 240 0
s 23344
= 23345 1
s 55
= 241 193
refl 23347
law 23349
subst 23348 55 1 2276 23350
= 23345 193
add0 55
law 23353
refl 23343
law 23355
subst 23352 23342 55 23354 23356
subst 23346 23347 193 23351 23357
addS 55 0
law 23359
subst 23341 23343 193 23358 23360
mulS 51 1
law 23362
subst 23338 23339 193 23361 23363
intro 23364
gen 23365
mp 23330 23336 23366
mp 57 23326 23367
intro 23368
= 6782 1
+ 2434 1
+ 23022 5
= 23372 1
= 23372 13
refl 23371
law 23375
subst 23374 2434 0 2436 23376
subst 23373 2 1 23001 23377
mulS 1 0
law 23379
subst 23370 23371 1 23378 23380
gen 23381
mp 54 23369 23382
intro 23383
* 0 193
= 23385 0
imp 49 23386
all 23387
* 0 0
= 23389 0
ind 49
mul0 0
law 23392
mp 23390 23391 23393
* 0 6
= 23395 1
+ 48 0
+ 23220 0
= 23398 1
add0 48
law 23400
subst 23399 48 0 2276 23401
mulS 0 1
law 23403
subst 23396 23397 0 23402 23404
intro 23405
gen 23406
mp 23388 23394 23407
mp 50 23384 23408
intro 23409
= 113 25
imp 23411 5543
= 128 8
imp 23413 21745
all 23414
spec 40 17 2276
spec 23415 5 23416
spec 23412 1 23417
= 135 1
= 22308 1
spec 14 5 19241
subst 23420 13 8 23421 2276
subst 23419 42 8 23422 22344
mp 36 23418 23423
intro 23424
gen 23425
gen 23426
gen 23427
mp 47 23410 23428
intro 23429
+ 17 193
= 23431 22017
imp 23432 37
imp 38 23433
all 23434
= 6566 19245
imp 23436 104
ind 38
subst 22981 19245 1 19249 2276
subst 2433 6566 1 23439 22267
intro 23440
mp 23437 23438 23441
= 22303 9
inj 25 8
law 23444
+ 112 6
= 23446 1
subst 23447 22017 9 22035 2276
= 1 23446
addS 17 1
law 23450
refl 23431
law 23452
subst 23449 23431 22303 23451 23453
subst 22306 23431 9 23448 23454
mp 23443 23445 23455
mp 36 2276 23456
intro 23457
intro 23458
gen 23459
mp 23435 23442 23460
gen 23461
gen 23462
mp 41 23430 23463
intro 23464
+ 112 18
= 23466 1
+ 7782 5
= 23468 1
+ 16711 1
+ 17 112
+ 23471 1
= 23472 17400
spec 16661 17 16662
spec 23473 1 23474
= 23468 13
spec 14599 5 14600
refl 19
law 23478
subst 23476 18 16711 23477 23479
subst 23469 23470 31 23475 23480
= 1 23468
+ 7782 1
= 23483 17399
spec 9169 5 9170
spec 23484 1 23485
subst 23482 19 20 23486 23479
subst 23467 19 31 23481 23487
gen 23488
gen 23489
gen 23490
mp 35 23465 23491
intro 23492
+ 17 13
+ 135 17
= 1 23495
spec 9169 1 9170
spec 16660 5 23497
refl 26
law 23499
subst 23496 26 23494 23498 23500
= 23466 113
refl 20
law 23503
subst 23502 8 13 16941 23504
subst 23467 23494 26 23501 23505
subst 23469 20 26 23506 23486
gen 23507
gen 23508
gen 23509
mp 30 23493 23510
intro 23511
+ 18 193
+ 17 22017
= 23513 23514
imp 21 23515
all 23516
+ 8 0
+ 5 19245
= 23518 23519
ind 21
+ 18 0
= 23522 1
= 18 25
= 1 6566
refl 19245
law 23526
subst 23525 19245 1 19249 23527
subst 23524 1 19245 23528 6395
add0 8
law 23530
subst 23523 8 23519 23529 23531
mp 23520 23521 23532
+ 7782 6
= 23534 1
s 19
s 23468
= 23537 1
s 20
s 23466
= 23540 1
+ 17 9
+ 112 22030
= 23543 113
refl 23542
law 23545
subst 23544 9 22017 22038 23546
= 1 23543
addS 17 8
law 23549
subst 23548 23542 23539 23550 23546
subst 23541 23542 23514 23547 23551
= 23537 193
refl 23536
law 23554
subst 23553 19 20 2276 23555
subst 23538 23539 23514 23552 23556
addS 18 1
law 23558
subst 23535 23536 23514 23557 23559
intro 23560
gen 23561
mp 23517 23533 23562
gen 23563
gen 23564
mp 24 23512 23565
intro 23566
= 22017 19187
imp 14 23568
all 23569
= 19245 2
ind 14
= 1 12793
refl 2
law 23574
subst 23573 2 1 23001 23575
subst 22979 1 2 23576 19249
mp 23571 23572 23577
s 13
= 1 19190
spec 11 1 2276
spec 10 5 23581
subst 23580 19187 23579 23582 19261
= 22030 193
refl 9
law 23585
subst 23584 8 13 2276 23586
subst 22031 23579 19187 23583 23587
subst 22263 9 19187 23588 22035
intro 23589
gen 23590
mp 23570 23578 23591
gen 23592
mp 16 23567 23593
intro 23594
+ 6 193
s 22017
= 23596 23597
imp 10 23598
all 23599
+ 193 0
= 23601 19246
ind 10
+ 6 0
= 23604 1
subst 22205 1 19245 23528 22227
add0 193
law 23607
subst 23605 193 19246 23606 23608
mp 23602 23603 23609
+ 168 6
= 23611 1
s 7
s 19193
= 23614 1
s 9
s 22030
= 23617 193
refl 23616
law 23619
subst 23618 9 22017 22038 23620
= 23614 193
refl 23613
law 23623
subst 23622 7 9 2276 23624
subst 23615 23616 23597 23621 23625
addS 6 1
law 23627
subst 23612 23613 23597 23626 23628
intro 23629
gen 23630
mp 23600 23610 23631
gen 23632
mp 12 23595 23633
intro 23634
+ 0 193
= 23636 193
imp 3 23637
all 23638
+ 0 0
= 23640 0
ind 3
mp 23641 23642 6469
+ 0 6
= 23644 1
s 2
s 12793
= 23647 193
refl 23646
law 23649
subst 23648 2 1 2276 23650
addS 0 1
law 23652
subst 23645 23646 193 23651 23653
intro 23654
gen 23655
mp 23639 23643 23656
mp 4 23635 23657"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 9
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 4 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4)))))) → (n2 = 0))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4)))))) → (n2 = 0))))))) :=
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
