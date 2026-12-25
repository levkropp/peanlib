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
z
s 9
s 10
+ 11 1
* 10 3
s 13
= 12 14
imp 15 5
all 16
imp 17 5
* 1 14
+ 19 10
= 0 20
imp 21 5
all 22
imp 23 5
imp 24 5
imp 18 25
imp 26 5
s 0
+ 28 1
v n11
= 29 30
imp 31 5
all 32
imp 33 5
s 3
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
+ 45 3
= 44 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 43 51
imp 52 5
* 28 3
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
v n9
s 79
* 80 3
s 81
= 78 82
imp 83 5
all 84
imp 85 5
* 1 82
+ 87 44
= 0 88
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
v n6
s 108
+ 109 1
v n7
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
v n10
+ 123 37
= 124 79
v n14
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
v n12
s 137
* 138 3
s 139
= 136 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 134
= 0 146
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
v n15
= 29 166
imp 167 5
all 168
imp 169 5
imp 170 73
all 171
all 172
v n13
s 174
* 175 3
s 176
= 78 177
imp 178 5
all 179
imp 180 5
* 1 177
+ 182 44
= 0 183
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
v n8
= 29 203
imp 204 5
all 205
imp 206 5
imp 207 73
all 208
all 209
s 37
+ 211 1
* 109 3
s 213
= 212 214
imp 215 5
all 216
imp 217 5
* 1 214
+ 219 37
= 0 220
imp 221 5
all 222
imp 223 5
imp 224 5
imp 218 225
imp 226 5
imp 227 5
imp 210 228
imp 229 5
imp 230 5
imp 27 231
imp 232 5
imp 233 5
all 234
imp 235 5
imp 236 5
all 237
imp 238 5
* 3 1
* 240 44
= 241 0
imp 242 5
imp 239 243
imp 244 5
imp 245 5
imp 202 246
imp 247 5
imp 248 5
imp 165 249
imp 250 5
imp 251 5
imp 125 252
imp 253 5
imp 254 5
all 255
imp 256 5
imp 257 5
all 258
imp 259 5
imp 260 5
all 261
imp 262 5
imp 263 5
all 264
imp 265 5
imp 122 266
imp 267 5
imp 117 268
imp 269 5
= 37 240
imp 271 5
imp 270 272
imp 273 5
imp 274 5
imp 107 275
imp 276 5
imp 277 5
all 278
imp 279 5
imp 280 5
all 281
imp 282 5
= 136 111
imp 284 5
all 285
imp 286 5
imp 287 116
= 118 134
imp 289 5
all 290
imp 291 5
= 124 203
= 29 174
imp 294 5
all 295
imp 296 5
imp 297 73
all 298
all 299
s 30
* 301 3
s 302
= 136 303
imp 304 5
all 305
imp 306 5
* 1 303
+ 308 134
= 0 309
imp 310 5
all 311
imp 312 5
imp 313 5
imp 307 314
imp 315 5
imp 316 5
imp 300 317
imp 318 5
imp 319 5
imp 27 320
imp 321 5
imp 322 5
all 323
imp 324 5
imp 325 5
all 326
imp 327 5
imp 328 249
imp 329 5
imp 330 5
imp 293 331
imp 332 5
imp 333 5
all 334
imp 335 5
imp 336 5
all 337
imp 338 5
imp 339 5
all 340
imp 341 5
imp 342 5
all 343
imp 344 5
imp 292 345
imp 346 5
imp 288 347
imp 348 5
= 0 240
imp 350 5
imp 349 351
imp 352 5
imp 353 5
imp 107 354
imp 355 5
imp 356 5
all 357
imp 358 5
imp 359 5
all 360
imp 361 5
imp 362 8
imp 283 363
all 364
all 365
imp 8 366
all 367
all 368
all 369"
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
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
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
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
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
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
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
imp 770 266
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
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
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
imp 247 874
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
= 892 435
v n10
= 169 894
imp 895 89
all 896
imp 897 89
imp 898 286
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
+ 910 435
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
imp 247 922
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
imp 934 286
all 935
all 936
s 590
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
imp 247 957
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
imp 969 286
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
imp 247 991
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
+ 435 112
= 1033 583
v n11
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 286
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
+ 1050 435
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
imp 247 1062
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
imp 247 1086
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
= 1097 583
imp 1098 89
all 1099
imp 1100 89
= 127 0
imp 1101 1102
+ 583 1
= 1104 590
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
imp 1115 286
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
+ 1127 435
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
imp 247 1139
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
imp 1152 286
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
imp 247 1176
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
+ 945 435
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
imp 247 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
= 633 234
imp 1259 89
all 1260
imp 1261 89
+ 239 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1262 1268
imp 1269 89
imp 1270 89
imp 289 1271
imp 1272 89
imp 1273 89
imp 247 1274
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
= 736 234
imp 1318 89
all 1319
imp 1320 89
+ 239 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 289 1330
imp 1331 89
imp 1332 89
imp 247 1333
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
imp 247 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 590
imp 1369 89
all 1370
imp 1371 89
imp 1372 286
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
imp 247 1394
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
imp 247 1429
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
+ 369 17
= 1455 127
= 902 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 435
imp 1463 89
all 1464
imp 1465 89
+ 590 112
= 1467 761
= 169 1119
imp 1469 89
all 1470
imp 1471 89
imp 1472 286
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
+ 1483 435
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
imp 247 1495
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
imp 1507 286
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
imp 247 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 435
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
= 633 435
imp 1574 89
all 1575
imp 1576 89
+ 938 112
= 1578 761
= 169 1157
imp 1580 89
all 1581
imp 1582 89
imp 1583 286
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
imp 247 1606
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
imp 1654 286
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
+ 1665 435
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
imp 247 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 435 127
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
imp 843 315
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
imp 446 1752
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
+ 583 112
= 1771 590
= 902 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 435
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
imp 247 1788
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
imp 247 1812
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
= 633 369
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 736 127
imp 1908 89
all 1909
imp 1910 89
+ 844 112
= 1912 590
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 286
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
imp 247 1940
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
= 1973 369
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
+ 1594 435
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
imp 247 1999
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
imp 1101 191
imp 1184 1618
imp 2044 89
imp 2045 89
imp 1147 2046
imp 2047 89
imp 2048 89
imp 1110 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 1108 2063
imp 2064 89
imp 2043 2065
imp 2066 89
= 127 59
imp 2068 89
imp 2067 2069
imp 2070 89
imp 2071 89
imp 1094 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 633 974
imp 2081 89
all 2082
imp 2083 89
+ 979 127
= 17 2085
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 2084 2090
imp 2091 89
imp 2092 89
imp 972 2093
imp 2094 89
imp 2095 89
imp 247 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 1460 191
imp 1538 1618
imp 2106 89
imp 2107 89
imp 1503 2108
imp 2109 89
imp 2110 89
imp 1468 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 1466 2125
imp 2126 89
imp 2105 2127
imp 2128 89
= 17 59
imp 2129 2130
imp 2104 2131
imp 2080 2132
all 2133
all 2134
all 2135
all 2136
all 2137
= 17 0
imp 1648 2139
* 59 583
= 2141 17
imp 2142 89
imp 999 2143
imp 2144 89
imp 2145 89
imp 1614 2146
imp 2147 89
imp 2148 89
imp 1685 2149
imp 2150 89
imp 2151 89
imp 1650 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 638 2166
imp 2167 89
imp 2140 2168
imp 2169 89
= 17 8
imp 1642 2171
imp 1568 2172
imp 2170 2173
all 2174
all 2175
all 2176
all 2177
all 2178
= 1973 112
imp 2180 89
all 2181
imp 2182 89
imp 2183 191
= 113 632
imp 2185 89
all 2186
imp 2187 89
= 1771 938
imp 2007 1848
imp 2190 89
imp 2191 89
imp 2189 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2188 2206
imp 2207 89
imp 2184 2208
imp 2209 89
imp 2210 108
imp 1844 2211
all 2212
all 2213
all 2214
all 2215
+ 435 17
s 2217
+ 2218 1
= 2219 127
imp 2220 89
all 2221
imp 2222 89
imp 2223 191
= 128 2217
imp 2225 89
all 2226
imp 2227 89
+ 761 435
= 1467 2229
+ 1119 894
= 169 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 286
all 2236
all 2237
+ 1035 761
s 2239
* 2240 5
s 2241
= 902 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 435
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
imp 2238 2256
imp 2257 89
imp 2258 89
imp 247 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 2108
imp 2268 89
imp 2269 89
imp 2230 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2228 2284
imp 2285 89
imp 2224 2286
imp 2287 89
imp 2288 121
all 2289
all 2290
imp 1756 2291
all 2292
all 2293
all 2294
= 902 112
imp 2296 89
all 2297
imp 2298 89
imp 2299 1461
= 113 435
imp 2301 89
all 2302
imp 2303 89
= 1771 761
imp 1503 1823
imp 2306 89
imp 2307 89
imp 2305 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2304 2322
imp 2323 89
imp 2300 2324
imp 2325 89
imp 1869 108
imp 2326 2327
all 2328
all 2329
imp 117 2330
all 2331
all 2332
all 2333
= 736 905
imp 2335 89
all 2336
imp 2337 89
+ 910 112
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2346 89
imp 901 2347
imp 2348 89
imp 2349 89
imp 247 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
hyp
spec 888 127 2361
+ 844 1
= 2363 590
imp 2364 89
all 2365
imp 2366 89
imp 2367 191
+ 590 1
= 2369 583
imp 2370 89
all 2371
imp 2372 89
+ 894 112
= 2374 794
= 902 1159
imp 2376 89
all 2377
imp 2378 89
+ 1164 435
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
imp 1155 2388
imp 2389 89
imp 2390 89
imp 247 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
= 633 1122
imp 2400 89
all 2401
imp 2402 89
+ 1127 127
= 17 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2411 89
imp 1118 2412
imp 2413 89
imp 2414 89
imp 247 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 1618
imp 2424 89
imp 2425 89
imp 2399 2426
imp 2427 89
imp 2428 89
imp 2375 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2373 2443
imp 2444 89
imp 2368 2445
imp 2446 89
imp 2447 89
all 2448
= 1097 17
imp 2450 89
all 2451
imp 2452 89
imp 2453 191
= 25 590
imp 2455 89
all 2456
imp 2457 89
= 1033 894
imp 1147 1735
imp 2460 89
imp 2461 89
imp 2459 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2458 2476
imp 2477 89
imp 2454 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
spec 2041 127 2361
spec 2483 435 2484
= 2363 761
imp 2486 89
all 2487
imp 2488 89
imp 2489 191
+ 761 1
= 2491 583
imp 2492 89
all 2493
imp 2494 89
+ 1035 112
= 2496 794
v n16
= 169 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 286
all 2503
all 2504
s 1148
* 2506 5
s 2507
= 633 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 127
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
imp 2521 89
imp 2505 2522
imp 2523 89
imp 2524 89
imp 247 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 1618
imp 2534 89
imp 2535 89
imp 2399 2536
imp 2537 89
imp 2538 89
imp 2497 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2495 2553
imp 2554 89
imp 2490 2555
imp 2556 89
imp 2557 89
all 2558
spec 2483 583 2484
+ 435 1
= 2561 127
imp 2562 89
all 2563
imp 2564 89
+ 419 1
= 2566 127
imp 2567 89
all 2568
imp 2569 89
= 2561 419
imp 2571 89
all 2572
imp 2573 89
* 127 112
= 1104 2575
imp 2576 89
all 2577
imp 2578 89
+ 2575 1
= 2580 5
imp 2581 89
all 2582
imp 2583 89
= 1104 5
imp 2585 89
all 2586
imp 2587 89
imp 2584 2588
imp 2579 2589
= 2369 17
imp 2591 89
all 2592
imp 2593 89
= 2369 5
imp 2595 89
all 2596
imp 2597 89
imp 108 2598
imp 2594 2599
all 2600
spec 125 127 2361
spec 2601 69 2602
spec 2590 112 2603
= 127 69
= 435 1
imp 2606 2588
spec 110 127 2361
spec 2607 69 2608
= 1097 761
imp 2610 89
all 2611
imp 2612 89
imp 2613 1461
= 2491 590
imp 2615 89
all 2616
imp 2617 89
= 2496 894
imp 2533 1544
imp 2620 89
imp 2621 89
imp 1147 2622
imp 2623 89
imp 2624 89
imp 2619 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2618 2639
imp 2640 89
imp 2614 2641
imp 2642 89
+ 1043 1
= 2644 894
imp 2645 89
all 2646
imp 2647 89
imp 2648 191
+ 894 1
= 2650 794
imp 2651 89
all 2652
imp 2653 89
+ 1119 112
= 2655 1156
v n17
= 169 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 286
all 2662
all 2663
s 1111
* 2665 5
s 2666
= 902 2667
imp 2668 89
all 2669
imp 2670 89
* 1 2667
+ 2672 435
= 17 2673
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 2671 2678
imp 2679 89
imp 2680 89
imp 2664 2681
imp 2682 89
imp 2683 89
imp 247 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
v n18
= 169 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 286
all 2698
all 2699
s 2498
* 2701 5
s 2702
= 633 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 127
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
imp 2716 89
imp 2700 2717
imp 2718 89
imp 2719 89
imp 247 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 1618
imp 2729 89
imp 2730 89
imp 2692 2731
imp 2732 89
imp 2733 89
imp 2656 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2654 2748
imp 2749 89
imp 2649 2750
imp 2751 89
= 583 59
imp 2753 89
imp 2752 2754
imp 2755 89
imp 2756 89
imp 1184 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
+ 1511 1
= 2766 1035
imp 2767 89
all 2768
imp 2769 89
imp 2770 191
+ 1035 1
= 2772 894
imp 2773 89
all 2774
imp 2775 89
+ 1148 112
= 2777 1119
= 902 2703
imp 2779 89
all 2780
imp 2781 89
+ 2708 435
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 89
imp 2700 2791
imp 2792 89
imp 2793 89
imp 247 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
v n19
= 169 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 286
all 2808
all 2809
s 2657
* 2811 5
s 2812
= 633 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 127
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 89
imp 2810 2827
imp 2828 89
imp 2829 89
imp 247 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 1618
imp 2839 89
imp 2840 89
imp 2802 2841
imp 2842 89
imp 2843 89
imp 2778 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2776 2858
imp 2859 89
imp 2771 2860
imp 2861 89
= 590 59
imp 2863 89
imp 2862 2864
imp 2865 89
imp 2866 89
imp 2423 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
= 2363 1478
imp 2876 89
all 2877
imp 2878 89
+ 1483 583
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2879 2885
imp 2886 89
imp 2887 89
imp 1475 2888
imp 2889 89
imp 2890 89
imp 247 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
+ 903 1
= 2900 794
imp 2901 89
all 2902
imp 2903 89
imp 2904 191
+ 794 1
= 2906 761
imp 2907 89
all 2908
imp 2909 89
+ 1156 112
= 2911 1035
= 902 2508
imp 2913 89
all 2914
imp 2915 89
+ 2513 435
= 17 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
imp 2924 89
imp 2505 2925
imp 2926 89
imp 2927 89
imp 247 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
= 633 2667
imp 2937 89
all 2938
imp 2939 89
+ 2672 127
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
imp 2948 89
imp 2664 2949
imp 2950 89
imp 2951 89
imp 247 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 1618
imp 2961 89
imp 2962 89
imp 2936 2963
imp 2964 89
imp 2965 89
imp 2912 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2910 2980
imp 2981 89
imp 2905 2982
imp 2983 89
= 435 324
imp 2984 2985
imp 2899 2986
imp 2875 2987
+ 1476 1
= 2989 1156
imp 2990 89
all 2991
imp 2992 89
imp 2993 191
+ 1156 1
= 2995 1035
imp 2996 89
all 2997
imp 2998 89
+ 1111 112
= 3000 1148
= 902 2813
imp 3002 89
all 3003
imp 3004 89
+ 2818 435
= 17 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 3013 89
imp 2810 3014
imp 3015 89
imp 3016 89
imp 247 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
v n20
= 169 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 286
all 3031
all 3032
s 2693
* 3034 5
s 3035
= 633 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 127
= 17 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
imp 3049 89
imp 3033 3050
imp 3051 89
imp 3052 89
imp 247 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 1618
imp 3062 89
imp 3063 89
imp 3025 3064
imp 3065 89
imp 3066 89
imp 3001 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 2999 3081
imp 3082 89
imp 2994 3083
imp 3084 89
= 761 59
imp 3086 89
imp 3085 3087
imp 3088 89
imp 3089 89
imp 2533 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 2752 2753
imp 1184 3099
imp 3098 3100
all 3101
+ 1157 1
= 3103 1119
imp 3104 89
all 3105
imp 3106 89
imp 3107 191
+ 1119 1
= 3109 1156
imp 3110 89
all 3111
imp 3112 89
+ 2498 112
= 3114 1111
= 902 3036
imp 3116 89
all 3117
imp 3118 89
+ 3041 435
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 3033 3128
imp 3129 89
imp 3130 89
imp 247 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
v n21
= 169 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 286
all 3145
all 3146
s 2803
* 3148 5
s 3149
= 633 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 127
= 17 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
imp 3163 89
imp 3147 3164
imp 3165 89
imp 3166 89
imp 247 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 1618
imp 3176 89
imp 3177 89
imp 3139 3178
imp 3179 89
imp 3180 89
imp 3115 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3113 3195
imp 3196 89
imp 3108 3197
imp 3198 89
imp 3199 2069
imp 3200 89
imp 3201 89
imp 2960 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 2862 2130
imp 2423 3211
imp 3210 3212
all 3213
all 3214
+ 1120 1
= 3216 583
imp 3217 89
all 3218
imp 3219 89
imp 3220 191
= 1104 1119
imp 3222 89
all 3223
imp 3224 89
= 1109 2498
= 902 3150
imp 3227 89
all 3228
imp 3229 89
+ 3155 435
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 3238 89
imp 3147 3239
imp 3240 89
imp 3241 89
imp 247 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 2046
imp 3251 89
imp 3252 89
imp 3226 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3225 3267
imp 3268 89
imp 3221 3269
imp 3270 89
imp 3271 2069
imp 3272 89
imp 3273 89
imp 1094 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
= 2989 127
imp 3283 89
all 3284
imp 3285 89
imp 3286 191
= 128 1035
imp 3288 89
all 3289
imp 3290 89
= 1467 1148
imp 3025 2108
imp 3293 89
imp 3294 89
imp 3292 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3291 3309
imp 3310 89
imp 3287 3311
imp 3312 89
imp 3313 2130
imp 2104 3314
imp 3282 3315
all 3316
all 3317
all 3318
spec 2137 583 2361
spec 3319 590 3320
spec 3215 127 3321
spec 3102 17 3322
spec 2988 5 3323
mp 2765 3324 2361
mp 1796 3325 2361
mp 2643 3326 2361
mp 2605 2609 3327
mp 2574 2604 3328
+ 148 1
= 3330 127
imp 3331 89
all 3332
imp 3333 89
= 2566 148
imp 3335 89
all 3336
imp 3337 89
= 2580 146
imp 3339 89
all 3340
imp 3341 89
= 147 5
imp 3343 89
all 3344
imp 3345 89
imp 3346 2584
imp 3342 3347
* 435 127
+ 3349 1
= 3350 17
imp 3351 89
all 3352
imp 3353 89
= 3350 5
imp 3355 89
all 3356
imp 3357 89
imp 108 3358
imp 3354 3359
all 3360
spec 125 69 2361
spec 3361 70 3362
spec 3348 112 3363
= 113 112
imp 3365 89
all 3366
imp 3367 89
= 128 127
imp 3369 89
all 3370
imp 3371 89
* 127 5
= 2580 3373
imp 3374 89
all 3375
imp 3376 89
imp 121 3377
imp 3372 3378
= 2561 435
imp 3380 89
all 3381
imp 3382 89
* 435 17
+ 3384 1
* 435 5
= 3385 3386
imp 3387 89
all 3388
imp 3389 89
imp 108 3390
imp 3383 3391
all 3392
= 1104 112
imp 3394 89
all 3395
imp 3396 89
* 583 17
+ 3398 1
= 3399 148
imp 3400 89
all 3401
imp 3402 89
imp 108 3403
imp 3397 3404
all 3405
all 3406
spec 157 17 2361
spec 3407 17 3408
spec 3393 5 3409
spec 3379 1 3410
spec 92 17 2361
mp 3368 3411 3412
imp 2904 2139
imp 2960 2146
imp 3415 89
imp 3416 89
imp 2936 3417
imp 3418 89
imp 3419 89
imp 2912 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 2910 3434
imp 3435 89
imp 3414 3436
imp 3437 89
= 1097 794
imp 3439 89
all 3440
imp 3441 89
imp 3442 191
= 2906 590
imp 3444 89
all 3445
imp 3446 89
= 2911 894
imp 1147 2963
imp 3449 89
imp 3450 89
imp 3448 3451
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
imp 3447 3465
imp 3466 89
imp 3443 3467
imp 3468 89
imp 3469 121
imp 3438 3470
imp 2648 1461
imp 2728 1544
imp 3473 89
imp 3474 89
imp 2692 3475
imp 3476 89
imp 3477 89
imp 2656 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 2654 3492
imp 3493 89
imp 3472 3494
imp 3495 89
= 2900 894
imp 3497 89
all 3498
imp 3499 89
imp 3500 191
= 2650 761
imp 3502 89
all 3503
imp 3504 89
= 2655 1035
imp 2936 2731
imp 3507 89
imp 3508 89
imp 3506 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3505 3523
imp 3524 89
imp 3501 3525
imp 3526 89
imp 3527 108
imp 3496 3528
all 3529
= 2766 112
imp 3531 89
all 3532
imp 3533 89
imp 3534 1461
= 113 894
imp 3536 89
all 3537
imp 3538 89
= 1771 1119
imp 2802 1823
imp 3541 89
imp 3542 89
imp 3540 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3539 3557
imp 3558 89
imp 3535 3559
imp 3560 89
= 2644 112
imp 3562 89
all 3563
imp 3564 89
imp 3565 191
= 113 794
imp 3567 89
all 3568
imp 3569 89
= 1771 1156
imp 2692 1848
imp 3572 89
imp 3573 89
imp 3571 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3570 3588
imp 3589 89
imp 3566 3590
imp 3591 89
imp 3592 108
imp 3561 3593
all 3594
all 3595
imp 2618 3596
= 2906 17
imp 3598 89
all 3599
imp 3600 89
= 2989 112
imp 3602 89
all 3603
imp 3604 89
imp 3605 1461
= 113 1035
imp 3607 89
all 3608
imp 3609 89
= 1771 1148
imp 3025 1823
imp 3612 89
imp 3613 89
imp 3611 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3610 3628
imp 3629 89
imp 3606 3630
imp 3631 89
imp 3632 2327
all 3633
all 3634
imp 3601 3635
all 3636
spec 2333 583 2361
spec 3637 435 3638
spec 3597 590 3639
mp 2373 3640 2361
spec 3530 5 3641
spec 3471 1 3642
mp 2643 3643 2361
mp 2557 3644 2361
mp 108 3413 3645
mp 3338 3364 3646
= 70 112
= 148 1
imp 3649 3346
spec 110 70 2361
spec 3650 112 3651
= 1 127
= 435 59
imp 3654 89
imp 3527 3655
imp 3656 89
imp 3657 89
imp 1184 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
= 2644 1035
imp 3667 89
all 3668
imp 3669 89
imp 3670 191
= 2772 794
imp 3672 89
all 3673
imp 3674 89
= 2777 1156
imp 2692 2841
imp 3677 89
imp 3678 89
imp 3676 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3675 3693
imp 3694 89
imp 3671 3695
imp 3696 89
imp 3697 2754
imp 3698 89
imp 3699 89
imp 2423 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
= 127 324
imp 3469 3709
imp 2899 3710
imp 3708 3711
= 2766 1156
imp 3713 89
all 3714
imp 3715 89
imp 3716 191
= 2995 894
imp 3718 89
all 3719
imp 3720 89
= 3000 1119
imp 2802 3064
imp 3723 89
imp 3724 89
imp 3722 3725
imp 3726 89
imp 3727 89
all 3728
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
imp 3721 3739
imp 3740 89
imp 3717 3741
imp 3742 89
imp 3743 2864
imp 3744 89
imp 3745 89
imp 2533 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3527 3654
imp 1184 3755
imp 3754 3756
all 3757
= 2989 1119
imp 3759 89
all 3760
imp 3761 89
imp 3762 191
= 3109 1035
imp 3764 89
all 3765
imp 3766 89
= 3114 1148
imp 3025 3178
imp 3769 89
imp 3770 89
imp 3768 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3767 3785
imp 3786 89
imp 3763 3787
imp 3788 89
imp 3789 2069
imp 3790 89
imp 3791 89
imp 2960 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3697 2130
imp 2423 3801
imp 3800 3802
all 3803
all 3804
= 3103 583
imp 3806 89
all 3807
imp 3808 89
imp 3809 191
= 1104 1156
imp 3811 89
all 3812
imp 3813 89
= 1109 1111
imp 3139 2046
imp 3816 89
imp 3817 89
imp 3815 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3814 3832
imp 3833 89
imp 3810 3834
imp 3835 89
imp 3836 2069
imp 3837 89
imp 3838 89
imp 1094 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
= 2766 127
imp 3848 89
all 3849
imp 3850 89
imp 3851 191
= 128 894
imp 3853 89
all 3854
imp 3855 89
= 1467 1119
imp 2802 2108
imp 3858 89
imp 3859 89
imp 3857 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3856 3874
imp 3875 89
imp 3852 3876
imp 3877 89
imp 3878 2130
imp 2104 3879
imp 3847 3880
all 3881
all 3882
all 3883
spec 2137 435 2361
spec 3884 590 3885
spec 3805 112 3886
spec 3758 17 3887
spec 3712 1 3888
mp 3666 3889 2361
mp 1796 3890 2361
mp 2557 3891 2361
refl 112
law 3893
subst 3653 112 70 3892 3894
mp 3648 3652 3895
mp 3334 3647 3896
mp 2570 3329 3897
mp 2565 2361 3898
intro 3899
gen 3900
mp 2559 2560 3901
intro 3902
dne 3903
mp 132 2361 3904
intro 3905
gen 3906
mp 2449 2485 3907
intro 3908
dne 3909
mp 117 2361 3910
intro 3911
gen 3912
mp 2360 2362 3913
intro 3914
dne 3915
intro 3916
intro 3917
gen 3918
gen 3919
intro 3920
gen 3921
gen 3922
gen 3923
intro 3924
+ 583 5
s 3926
+ 3927 1
= 3928 127
imp 3929 89
all 3930
imp 3931 89
imp 3932 1461
= 128 3926
imp 3934 89
all 3935
imp 3936 89
+ 794 127
= 1467 3938
+ 1148 794
= 169 3940
imp 3941 89
all 3942
imp 3943 89
imp 3944 286
all 3945
all 3946
+ 1156 590
s 3948
* 3949 5
s 3950
= 902 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 435
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
imp 3964 89
imp 3947 3965
imp 3966 89
imp 3967 89
imp 247 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 1547
imp 3977 89
imp 3978 89
imp 3939 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3937 3993
imp 3994 89
imp 3933 3995
imp 3996 89
+ 590 17
s 3998
+ 3999 1
= 4000 435
imp 4001 89
all 4002
imp 4003 89
imp 4004 191
= 2561 3998
imp 4006 89
all 4007
imp 4008 89
+ 761 112
+ 894 435
= 4010 4011
+ 1111 894
= 169 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 286
all 4018
all 4019
+ 1119 761
s 4021
* 4022 5
s 4023
= 902 4024
imp 4025 89
all 4026
imp 4027 89
* 1 4024
+ 4029 435
= 17 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4028 4035
imp 4036 89
imp 4037 89
imp 4020 4038
imp 4039 89
imp 4040 89
imp 247 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
= 633 1478
imp 4050 89
all 4051
imp 4052 89
+ 1483 127
= 17 4054
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 4053 4059
imp 4060 89
imp 4061 89
imp 1475 4062
imp 4063 89
imp 4064 89
imp 247 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 1618
imp 4074 89
imp 4075 89
imp 4049 4076
imp 4077 89
imp 4078 89
imp 4012 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4009 4093
imp 4094 89
imp 4005 4095
imp 4096 89
imp 4097 706
+ 761 17
s 4099
+ 4100 1
= 4101 583
imp 4102 89
all 4103
imp 4104 89
imp 4105 191
= 1104 4099
imp 4107 89
all 4108
imp 4109 89
+ 1035 435
= 1109 4111
+ 2498 894
= 169 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 286
all 4118
all 4119
+ 1148 761
s 4121
* 4122 5
s 4123
= 902 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 435
= 17 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
imp 4137 89
imp 4120 4138
imp 4139 89
imp 4140 89
imp 247 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 2046
imp 4150 89
imp 4151 89
imp 4112 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4110 4166
imp 4167 89
imp 4106 4168
imp 4169 89
= 2561 5
imp 4171 89
all 4172
imp 4173 89
imp 4170 4174
all 4175
= 2363 127
imp 4177 89
all 4178
imp 4179 89
imp 4180 2139
= 128 583
imp 4182 89
all 4183
imp 4184 89
= 1467 794
imp 1538 2146
imp 4187 89
imp 4188 89
imp 2399 4189
imp 4190 89
imp 4191 89
imp 4186 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4185 4206
imp 4207 89
imp 4181 4208
imp 4209 89
= 1097 435
imp 4211 89
all 4212
imp 4213 89
imp 4214 191
= 2561 590
imp 4216 89
all 4217
imp 4218 89
= 4010 894
imp 1147 4076
imp 4221 89
imp 4222 89
imp 4220 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4219 4237
imp 4238 89
imp 4215 4239
imp 4240 89
+ 794 17
s 4242
+ 4243 1
= 4244 590
imp 4245 89
all 4246
imp 4247 89
imp 4248 191
= 2369 4242
imp 4250 89
all 4251
imp 4252 89
+ 1156 435
= 2374 4254
+ 2657 894
= 169 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 286
all 4261
all 4262
+ 1111 761
s 4264
* 4265 5
s 4266
= 902 4267
imp 4268 89
all 4269
imp 4270 89
* 1 4267
+ 4272 435
= 17 4273
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 4271 4278
imp 4279 89
imp 4280 89
imp 4263 4281
imp 4282 89
imp 4283 89
imp 247 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 2426
imp 4293 89
imp 4294 89
imp 4255 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4253 4309
imp 4310 89
imp 4249 4311
imp 4312 89
imp 4313 121
all 4314
all 4315
imp 4241 4316
= 2900 17
imp 4318 89
all 4319
imp 4320 89
imp 4321 191
= 25 761
imp 4323 89
all 4324
imp 4325 89
= 1033 1035
imp 2936 1735
imp 4328 89
imp 4329 89
imp 4327 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4326 4344
imp 4345 89
imp 4322 4346
imp 4347 89
+ 894 17
s 4349
+ 4350 1
= 4351 127
imp 4352 89
all 4353
imp 4354 89
imp 4355 191
= 128 4349
imp 4357 89
all 4358
imp 4359 89
+ 1119 435
= 1467 4361
+ 2693 894
= 169 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 286
all 4368
all 4369
+ 2498 761
s 4371
* 4372 5
s 4373
= 902 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 435
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 4387 89
imp 4370 4388
imp 4389 89
imp 4390 89
imp 247 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 2108
imp 4400 89
imp 4401 89
imp 4362 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4360 4416
imp 4417 89
imp 4356 4418
imp 4419 89
imp 4420 121
all 4421
all 4422
imp 4348 4423
all 4424
spec 2294 435 2361
spec 4425 112 4426
spec 4317 17 4427
mp 4210 4428 2361
spec 4176 1 4429
spec 4098 5 4430
= 7 435
imp 4432 89
all 4433
imp 4434 89
imp 4435 2139
= 4010 127
imp 4073 2146
imp 4438 89
imp 4439 89
imp 1258 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4174 4457
imp 4458 89
imp 4436 4459
imp 4460 89
= 1 3926
refl 2561
law 4463
subst 4462 2561 127 2361 4464
subst 4461 127 2561 4465 2361
mp 3997 4431 4466
mp 117 2361 4467
intro 4468
gen 4469
mp 2564 2361 4470
intro 4471
dne 4472
intro 4473
intro 4474
gen 4475
gen 4476
intro 4477
gen 4478
gen 4479
gen 4480
mp 2334 3925 4481
intro 4482
+ 435 168
s 4484
+ 4485 1
= 4486 127
imp 4487 89
all 4488
imp 4489 89
imp 4490 191
= 128 4484
imp 4492 89
all 4493
imp 4494 89
+ 761 634
= 1467 4496
+ 1119 1511
= 169 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 286
all 4503
all 4504
+ 1035 903
s 4506
* 4507 5
s 4508
= 902 4509
imp 4510 89
all 4511
imp 4512 89
* 1 4509
+ 4514 435
= 17 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
imp 4522 89
imp 4505 4523
imp 4524 89
imp 4525 89
imp 247 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 2108
imp 4535 89
imp 4536 89
imp 4497 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4495 4551
imp 4552 89
imp 4491 4553
imp 4554 89
imp 4555 121
all 4556
imp 2290 4557
all 4558
+ 127 0
s 4560
+ 4561 1
= 4562 112
imp 4563 89
all 4564
imp 4565 89
imp 4566 191
= 113 4560
imp 4568 89
all 4569
imp 4570 89
+ 590 0
= 1771 4572
+ 1156 0
= 169 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 286
all 4579
all 4580
+ 894 0
s 4582
* 4583 5
s 4584
= 902 4585
imp 4586 89
all 4587
imp 4588 89
* 1 4585
+ 4590 435
= 17 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4589 4596
imp 4597 89
imp 4598 89
imp 4581 4599
imp 4600 89
imp 4601 89
imp 247 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 1848
imp 4611 89
imp 4612 89
imp 4573 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4571 4627
imp 4628 89
imp 4567 4629
imp 4630 89
imp 4631 108
all 4632
ind 2290
= 17 1
imp 4635 121
spec 110 5 2361
spec 4636 1 4637
imp 1460 2139
imp 1503 4189
imp 4640 89
imp 4641 89
imp 1468 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 1466 4656
imp 4657 89
imp 4639 4658
imp 4659 89
imp 2129 4635
imp 4660 4661
= 2363 435
imp 4663 89
all 4664
imp 4665 89
imp 4666 1461
= 2561 583
imp 4668 89
all 4669
imp 4670 89
= 4010 794
imp 4073 1544
imp 4673 89
imp 4674 89
imp 2399 4675
imp 4676 89
imp 4677 89
imp 4672 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4671 4692
imp 4693 89
imp 4667 4694
imp 4695 89
imp 4666 191
imp 2399 4076
imp 4698 89
imp 4699 89
imp 4672 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4671 4714
imp 4715 89
imp 4697 4716
imp 4717 89
imp 4718 104
imp 4696 4719
all 4720
= 1097 112
imp 4722 89
all 4723
imp 4724 89
imp 4725 1461
= 113 590
imp 4727 89
all 4728
imp 4729 89
= 1771 894
imp 1147 1823
imp 4732 89
imp 4733 89
imp 4731 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4730 4748
imp 4749 89
imp 4726 4750
imp 4751 89
imp 4725 191
imp 1147 1848
imp 4754 89
imp 4755 89
imp 4731 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4730 4770
imp 4771 89
imp 4753 4772
imp 4773 89
imp 4774 104
imp 4752 4775
all 4776
all 4777
spec 1874 112 2361
spec 4778 17 4779
spec 4721 5 4780
spec 4662 1 4781
mp 1844 4782 2361
= 7 127
imp 4784 89
all 4785
imp 4786 89
imp 4787 1461
= 1467 127
imp 1258 1547
imp 4790 89
imp 4791 89
imp 4789 4792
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
imp 706 4806
imp 4807 89
imp 4788 4808
imp 4809 89
+ 112 0
add0 112
law 4812
subst 4810 4811 112 4813 2361
mp 1869 4783 4814
mp 104 4638 4815
intro 4816
gen 4817
mp 4633 4634 4818
s 1771
+ 4820 1
= 4821 435
imp 4822 89
all 4823
imp 4824 89
imp 4825 191
= 2561 1771
imp 4827 89
all 4828
imp 4829 89
+ 794 583
= 4010 4831
+ 1148 1035
= 169 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 286
all 4838
all 4839
+ 1156 794
s 4841
* 4842 5
s 4843
= 902 4844
imp 4845 89
all 4846
imp 4847 89
* 1 4844
+ 4849 435
= 17 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4848 4855
imp 4856 89
imp 4857 89
imp 4840 4858
imp 4859 89
imp 4860 89
imp 247 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 4076
imp 4870 89
imp 4871 89
imp 4832 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4830 4886
imp 4887 89
imp 4826 4888
imp 4889 89
imp 4890 89
all 4891
+ 590 127
s 4893
+ 4894 1
= 4895 17
imp 4896 89
all 4897
imp 4898 89
imp 4899 191
= 25 4893
imp 4901 89
all 4902
imp 4903 89
+ 894 590
= 1033 4905
+ 1111 1156
= 169 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 286
all 4912
all 4913
s 2231
* 4915 5
s 4916
= 902 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 435
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 4930 89
imp 4914 4931
imp 4932 89
imp 4933 89
imp 247 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 1735
imp 4943 89
imp 4944 89
imp 4906 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4904 4959
imp 4960 89
imp 4900 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
+ 127 5
spec 2041 4967 2361
spec 4966 112 4968
= 128 17
imp 4970 89
all 4971
imp 4972 89
= 2561 17
imp 4974 89
all 4975
imp 4976 89
imp 108 4174
imp 4977 4978
= 1104 17
imp 4980 89
all 4981
imp 4982 89
imp 108 2588
imp 4983 4984
all 4985
spec 125 112 2361
spec 4986 1 4987
spec 4979 5 4988
= 4895 583
imp 4990 89
all 4991
imp 4992 89
imp 4993 191
= 1104 4893
imp 4995 89
all 4996
imp 4997 89
= 1109 4905
imp 4942 2046
imp 5000 89
imp 5001 89
imp 4999 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 4998 5016
imp 5017 89
imp 4994 5018
imp 5019 89
imp 5020 4174
spec 5021 1 2361
mp 4890 5022 2361
mp 706 4989 5023
s 4820
+ 5025 1
= 5026 435
imp 5027 89
all 5028
imp 5029 89
imp 5030 1461
= 2561 4820
imp 5032 89
all 5033
imp 5034 89
s 4831
= 4010 5036
s 4833
= 169 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 286
all 5043
all 5044
s 4842
* 5046 5
s 5047
= 902 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 435
= 17 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
imp 5061 89
imp 5045 5062
imp 5063 89
imp 5064 89
imp 247 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 4675
imp 5074 89
imp 5075 89
imp 5037 5076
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
imp 5035 5090
imp 5091 89
imp 5031 5092
imp 5093 89
imp 4993 1461
imp 1184 1544
imp 5096 89
imp 5097 89
imp 4942 5098
imp 5099 89
imp 5100 89
imp 4999 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 4998 5115
imp 5116 89
imp 5095 5117
imp 5118 89
s 4894
+ 5120 1
= 5121 583
imp 5122 89
all 5123
imp 5124 89
imp 5125 191
= 1104 4894
imp 5127 89
all 5128
imp 5129 89
s 4905
= 1109 5131
s 4907
= 169 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 286
all 5138
all 5139
s 4915
* 5141 5
s 5142
= 902 5143
imp 5144 89
all 5145
imp 5146 89
* 1 5143
+ 5148 435
= 17 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5147 5154
imp 5155 89
imp 5156 89
imp 5140 5157
imp 5158 89
imp 5159 89
imp 247 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 2046
imp 5169 89
imp 5170 89
imp 5132 5171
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
imp 5130 5185
imp 5186 89
imp 5126 5187
imp 5188 89
imp 5189 108
imp 5119 5190
s 2229
+ 5192 1
= 5193 590
imp 5194 89
all 5195
imp 5196 89
imp 5197 1461
= 2369 2229
imp 5199 89
all 5200
imp 5201 89
= 2374 2239
+ 2498 1119
= 169 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 286
all 5209
all 5210
* 5038 5
s 5212
= 902 5213
imp 5214 89
all 5215
imp 5216 89
* 1 5213
+ 5218 435
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5217 5224
imp 5225 89
imp 5226 89
imp 5211 5227
imp 5228 89
imp 5229 89
imp 247 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 2423 1544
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
s 5192
+ 5263 1
= 5264 590
imp 5265 89
all 5266
imp 5267 89
imp 5268 191
= 2369 5192
imp 5270 89
all 5271
imp 5272 89
= 2374 2240
s 5204
= 169 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 286
all 5280
all 5281
s 5038
* 5283 5
s 5284
= 902 5285
imp 5286 89
all 5287
imp 5288 89
* 1 5285
+ 5290 435
= 17 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5289 5296
imp 5297 89
imp 5298 89
imp 5282 5299
imp 5300 89
imp 5301 89
imp 247 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 2426
imp 5311 89
imp 5312 89
imp 5274 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5273 5327
imp 5328 89
imp 5269 5329
imp 5330 89
imp 5331 108
imp 5262 5332
all 5333
+ 5036 1
= 5335 112
imp 5336 89
all 5337
imp 5338 89
imp 5339 1461
= 113 4831
imp 5341 89
all 5342
imp 5343 89
= 1771 4841
+ 2657 1148
= 169 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 286
all 5351
all 5352
* 5133 5
s 5354
= 902 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 435
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
imp 5368 89
imp 5353 5369
imp 5370 89
imp 5371 89
imp 247 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 1823
imp 5381 89
imp 5382 89
imp 5345 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5344 5397
imp 5398 89
imp 5340 5399
imp 5400 89
s 5036
+ 5402 1
= 5403 112
imp 5404 89
all 5405
imp 5406 89
imp 5407 191
= 113 5036
imp 5409 89
all 5410
imp 5411 89
= 1771 4842
s 5346
= 169 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 286
all 5419
all 5420
s 5133
* 5422 5
s 5423
= 902 5424
imp 5425 89
all 5426
imp 5427 89
* 1 5424
+ 5429 435
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5428 5435
imp 5436 89
imp 5437 89
imp 5421 5438
imp 5439 89
imp 5440 89
imp 247 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 1848
imp 5450 89
imp 5451 89
imp 5413 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5412 5466
imp 5467 89
imp 5408 5468
imp 5469 89
imp 5470 108
imp 5401 5471
all 5472
all 5473
spec 2215 2217 2361
spec 5474 127 5475
spec 5334 1 5476
spec 5191 5 5477
mp 4890 5478 2361
= 7 583
imp 5480 89
all 5481
imp 5482 89
imp 5483 2139
= 1109 127
imp 1184 2146
imp 5486 89
imp 5487 89
imp 1258 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 2588 5505
imp 5506 89
imp 5484 5507
imp 5508 89
+ 583 369
= 5510 1
+ 17 435
+ 51 5512
= 1 4820
= 4820 1
+ 5512 51
+ 112 583
+ 5517 51
= 5518 1
+ 51 435
+ 17 5520
+ 112 302
+ 51 113
= 5522 5523
+ 127 8
+ 5 128
= 5525 5526
all 5527
spec 34 17 2361
spec 5528 51 5529
spec 5524 435 5530
+ 435 51
+ 17 5532
+ 583 51
+ 112 5534
= 5535 113
+ 1 583
= 1104 5537
spec 15 435 2361
spec 5538 51 5539
refl 5533
law 5541
subst 5536 5532 5520 5540 5542
+ 5517 1
+ 112 1104
= 5544 5545
+ 4967 1
= 5547 5525
all 5548
spec 23 17 2361
spec 5549 435 5550
spec 5546 51 5551
subst 5519 5533 5521 5543 5552
subst 5519 5521 5513 5531 5553
s 5512
= 1 5518
+ 5512 0
s 5557
+ 5517 0
s 5559
= 5560 193
add0 5512
law 5562
refl 5558
law 5564
subst 5561 5557 5512 5563 5565
addS 5512 0
law 5567
subst 5519 5558 5555 5566 5568
refl 5516
law 5570
subst 5556 5516 5555 5569 5571
= 4820 193
spec 5538 17 5539
refl 2218
law 5575
subst 5573 2217 5512 5574 5576
subst 5515 5555 5516 5572 5577
subst 5515 5516 5513 5554 5578
subst 5514 2218 5513 5579 5576
+ 51 17
+ 435 5581
+ 51 112
+ 583 5583
= 5584 1
+ 51 2217
+ 51 1771
= 5587 302
refl 5586
law 5589
subst 5588 2217 5512 5574 5590
+ 583 302
+ 51 1104
= 5592 5593
+ 590 8
+ 5 2369
= 5595 5596
all 5597
spec 34 435 2361
spec 5598 51 5599
spec 5594 17 5600
subst 5585 5586 5513 5591 5601
= 5510 1104
= 369 1
+ 17 51
+ 1 112
= 113 5606
spec 15 17 2361
spec 5607 51 5608
+ 112 51
= 1 5610
= 5610 1
+ 17 0
s 5613
s 4811
= 5615 193
add0 17
law 5617
refl 5614
law 5619
subst 5616 5613 17 5618 5620
addS 17 0
law 5622
subst 5612 5614 168 5621 5623
refl 5605
law 5625
subst 5611 5605 168 5624 5626
subst 5604 5605 5581 5609 5627
refl 4484
law 5629
subst 5603 168 5581 5628 5630
subst 5511 5582 5513 5602 5631
subst 5511 5513 2218 5580 5632
subst 5509 4484 2218 5633 2361
mp 5094 5479 5634
mp 204 5024 5635
mp 4973 2361 5636
intro 5637
gen 5638
mp 4892 4969 5639
intro 5640
dne 5641
intro 5642
gen 5643
intro 5644
gen 5645
mp 4559 4819 5646
intro 5647
gen 5648
gen 5649
gen 5650
mp 2295 4483 5651
intro 5652
imp 2139 89
= 112 193
imp 5655 89
all 5656
spec 198 17 2361
mp 5654 5658 2361
= 2363 17
imp 5660 89
all 5661
imp 5662 89
imp 5663 191
= 25 583
imp 5665 89
all 5666
imp 5667 89
= 1033 794
imp 2399 1735
imp 5670 89
imp 5671 89
imp 5669 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5668 5686
imp 5687 89
imp 5664 5688
imp 5689 89
imp 5690 89
all 5691
spec 2483 1 2484
spec 130 1 2361
= 4967 1
= 1 112
= 2363 168
imp 5697 89
all 5698
imp 5699 89
= 112 0
imp 5700 5701
+ 634 112
= 5703 794
= 169 1511
imp 5705 89
all 5706
imp 5707 89
imp 5708 286
all 5709
all 5710
s 903
* 5712 5
s 5713
= 633 5714
imp 5715 89
all 5716
imp 5717 89
* 1 5714
+ 5719 127
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5718 5725
imp 5726 89
imp 5727 89
imp 5711 5728
imp 5729 89
imp 5730 89
imp 247 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
* 59 590
= 5740 17
imp 5741 89
imp 999 5742
imp 5743 89
imp 5744 89
imp 5739 5745
imp 5746 89
imp 5747 89
imp 2399 5748
imp 5749 89
imp 5750 89
imp 5704 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 754 5765
imp 5766 89
imp 5702 5767
imp 5768 89
s 844
+ 5770 1
= 5771 168
imp 5772 89
all 5773
imp 5774 89
imp 5775 2139
= 5703 1043
= 169 2506
imp 5778 89
all 5779
imp 5780 89
imp 5781 286
all 5782
all 5783
s 1157
* 5785 5
s 5786
= 902 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 435
= 17 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
imp 5800 89
imp 5784 5801
imp 5802 89
imp 5803 89
imp 247 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5739 2146
imp 5813 89
imp 5814 89
imp 5812 5815
imp 5816 89
imp 5817 89
imp 5777 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
imp 848 5832
imp 5833 89
imp 5776 5834
imp 5835 89
s 938
+ 5837 1
= 5838 369
imp 5839 89
all 5840
imp 5841 89
imp 5842 5701
= 736 938
imp 5844 89
all 5845
imp 5846 89
= 1912 1511
= 169 2665
imp 5849 89
all 5850
imp 5851 89
imp 5852 286
all 5853
all 5854
s 1120
* 5856 5
s 5857
= 902 5858
imp 5859 89
all 5860
imp 5861 89
* 1 5858
+ 5863 435
= 17 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
imp 5871 89
imp 5855 5872
imp 5873 89
imp 5874 89
imp 247 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 1948 5745
imp 5884 89
imp 5885 89
imp 5883 5886
imp 5887 89
imp 5888 89
imp 5848 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5847 5903
imp 5904 89
imp 5843 5905
imp 5906 89
= 1097 369
imp 5908 89
all 5909
imp 5910 89
imp 5911 191
= 736 590
imp 5913 89
all 5914
imp 5915 89
= 1912 894
imp 1147 1951
imp 5918 89
imp 5919 89
imp 5917 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5916 5934
imp 5935 89
imp 5912 5936
imp 5937 89
= 112 8
imp 5938 5939
imp 4752 5940
imp 5907 5941
+ 5712 1
= 5943 632
imp 5944 89
all 5945
imp 5946 89
imp 5947 1102
= 633 903
imp 5949 89
all 5950
imp 5951 89
= 1578 1476
= 169 2701
imp 5954 89
all 5955
imp 5956 89
imp 5957 286
all 5958
all 5959
s 2506
* 5961 5
s 5962
= 902 5963
imp 5964 89
all 5965
imp 5966 89
* 1 5963
+ 5968 435
= 17 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5967 5974
imp 5975 89
imp 5976 89
imp 5960 5977
imp 5978 89
imp 5979 89
imp 247 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 1614 1190
imp 5989 89
imp 5990 89
imp 5988 5991
imp 5992 89
imp 5993 89
imp 5953 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 5952 6008
imp 6009 89
imp 5948 6010
imp 6011 89
= 2900 127
imp 6013 89
all 6014
imp 6015 89
imp 6016 1461
= 128 761
imp 6018 89
all 6019
imp 6020 89
= 1467 1035
imp 2936 1547
imp 6023 89
imp 6024 89
imp 6022 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6021 6039
imp 6040 89
imp 6017 6041
imp 6042 89
= 2900 632
imp 6044 89
all 6045
imp 6046 89
imp 6047 191
= 633 761
imp 6049 89
all 6050
imp 6051 89
= 1578 1035
imp 2936 1621
imp 6054 89
imp 6055 89
imp 6053 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6052 6070
imp 6071 89
imp 6048 6072
imp 6073 89
= 127 8
imp 6074 6075
imp 6043 6076
imp 6012 6077
all 6078
+ 1921 1
= 6080 634
imp 6081 89
all 6082
imp 6083 89
imp 6084 2139
= 902 1043
imp 6086 89
all 6087
imp 6088 89
+ 903 112
= 6090 1157
= 169 2811
imp 6092 89
all 6093
imp 6094 89
imp 6095 286
all 6096
all 6097
s 2665
* 6099 5
s 6100
= 902 6101
imp 6102 89
all 6103
imp 6104 89
* 1 6101
+ 6106 435
= 17 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6105 6112
imp 6113 89
imp 6114 89
imp 6098 6115
imp 6116 89
imp 6117 89
imp 247 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
= 633 1660
imp 6127 89
all 6128
imp 6129 89
+ 1665 127
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6130 6136
imp 6137 89
imp 6138 89
imp 1657 6139
imp 6140 89
imp 6141 89
imp 247 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 2146
imp 6151 89
imp 6152 89
imp 6126 6153
imp 6154 89
imp 6155 89
imp 6091 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6089 6170
imp 6171 89
imp 6085 6172
imp 6173 89
= 2644 435
imp 6175 89
all 6176
imp 6177 89
imp 6178 1461
= 2561 794
imp 6180 89
all 6181
imp 6182 89
= 4010 1156
imp 2692 4675
imp 6185 89
imp 6186 89
imp 6184 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6183 6201
imp 6202 89
imp 6179 6203
imp 6204 89
= 2644 634
imp 6206 89
all 6207
imp 6208 89
imp 6209 191
= 902 794
imp 6211 89
all 6212
imp 6213 89
= 6090 1156
imp 6150 1618
imp 6216 89
imp 6217 89
imp 2692 6218
imp 6219 89
imp 6220 89
imp 6215 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6214 6235
imp 6236 89
imp 6210 6237
imp 6238 89
imp 6239 2171
imp 6205 6240
imp 6174 6241
all 6242
all 6243
+ 1587 1
= 6245 632
imp 6246 89
all 6247
imp 6248 89
imp 6249 2139
= 633 1511
imp 6251 89
all 6252
imp 6253 89
= 1578 1120
= 169 3034
imp 6256 89
all 6257
imp 6258 89
imp 6259 286
all 6260
all 6261
s 2701
* 6263 5
s 6264
= 902 6265
imp 6266 89
all 6267
imp 6268 89
* 1 6265
+ 6270 435
= 17 6271
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
imp 6269 6276
imp 6277 89
imp 6278 89
imp 6262 6279
imp 6280 89
imp 6281 89
imp 247 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
all 6288
imp 6289 89
imp 6290 2149
imp 6291 89
imp 6292 89
imp 6255 6293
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
imp 6304 89
all 6305
imp 6306 89
imp 6254 6307
imp 6308 89
imp 6250 6309
imp 6310 89
imp 3851 1461
imp 2802 1547
imp 6313 89
imp 6314 89
imp 3857 6315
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
imp 6326 89
all 6327
imp 6328 89
imp 3856 6329
imp 6330 89
imp 6312 6331
imp 6332 89
= 2766 632
imp 6334 89
all 6335
imp 6336 89
imp 6337 191
= 633 894
imp 6339 89
all 6340
imp 6341 89
= 1578 1119
imp 2802 1621
imp 6344 89
imp 6345 89
imp 6343 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6342 6360
imp 6361 89
imp 6338 6362
imp 6363 89
imp 6364 2171
imp 6333 6365
imp 6311 6366
all 6367
all 6368
all 6369
spec 2178 435 2361
spec 6370 5 6371
spec 6244 17 6372
spec 6079 1 6373
spec 5942 112 6374
= 5838 5
imp 6376 89
all 6377
imp 6378 89
imp 6379 5701
= 8 938
imp 6381 89
all 6382
imp 6383 89
= 892 1511
imp 965 5745
imp 6386 89
imp 6387 89
imp 5883 6388
imp 6389 89
imp 6390 89
imp 6385 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6384 6405
imp 6406 89
imp 6380 6407
imp 6408 89
subst 6409 127 6 2361 2361
mp 5836 6375 6410
mp 5690 6411 2361
= 1097 5
imp 6413 89
all 6414
imp 6415 89
imp 6416 1102
= 8 590
imp 6418 89
all 6419
imp 6420 89
= 892 894
imp 965 1190
imp 6423 89
imp 6424 89
imp 1147 6425
imp 6426 89
imp 6427 89
imp 6422 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6421 6442
imp 6443 89
imp 6417 6444
imp 6445 89
subst 6446 127 6 2361 2361
mp 5769 6412 6447
refl 17
law 6449
subst 5696 17 5606 6448 6450
+ 1 127
= 128 6452
spec 15 112 2361
spec 6453 1 6454
subst 5695 5606 17 6451 6455
mp 114 5694 6456
intro 6457
mp 132 2361 6458
intro 6459
gen 6460
mp 5692 5693 6461
intro 6462
dne 6463
mp 117 2361 6464
intro 6465
gen 6466
mp 5657 5659 6467
intro 6468
dne 6469
mp 108 2361 6470
intro 6471
= 1 5
= 1973 0
imp 6474 89
all 6475
imp 6476 89
imp 6477 1231
= 2 632
imp 6479 89
all 6480
imp 6481 89
= 1233 938
imp 2007 1291
imp 6484 89
imp 6485 89
imp 6483 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6482 6500
imp 6501 89
imp 6478 6502
imp 6503 89
imp 6477 191
imp 1282 1618
imp 6506 89
imp 6507 89
imp 2007 6508
imp 6509 89
imp 6510 89
imp 6483 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6482 6525
imp 6526 89
imp 6505 6527
imp 6528 89
= 1644 0
imp 6530 89
all 6531
imp 6532 89
imp 6533 1461
= 2 634
imp 6535 89
all 6536
imp 6537 89
= 1233 903
imp 1282 1544
imp 6540 89
imp 6541 89
imp 1685 6542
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
imp 6533 191
imp 1685 6508
imp 6565 89
imp 6566 89
imp 6539 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 6538 6581
imp 6582 89
imp 6564 6583
imp 6584 89
imp 6585 104
imp 6563 6586
= 5771 0
imp 6588 89
all 6589
imp 6590 89
imp 6591 1461
= 2 844
imp 6593 89
all 6594
imp 6595 89
= 1233 1043
imp 5812 6542
imp 6598 89
imp 6599 89
imp 6597 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6596 6614
imp 6615 89
imp 6592 6616
imp 6617 89
imp 6591 191
imp 5812 6508
imp 6620 89
imp 6621 89
imp 6597 6622
imp 6623 89
imp 6624 89
all 6625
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
imp 6596 6636
imp 6637 89
imp 6619 6638
imp 6639 89
imp 6640 104
imp 6618 6641
all 6642
= 5838 112
imp 6644 89
all 6645
imp 6646 89
imp 6647 1461
= 113 938
imp 6649 89
all 6650
imp 6651 89
= 1771 1511
imp 5883 1823
imp 6654 89
imp 6655 89
imp 6653 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6652 6670
imp 6671 89
imp 6648 6672
imp 6673 89
imp 6647 191
imp 5883 1848
imp 6676 89
imp 6677 89
imp 6653 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6652 6692
imp 6693 89
imp 6675 6694
imp 6695 89
imp 6696 104
imp 6674 6697
all 6698
all 6699
spec 1874 369 2361
spec 6700 0 6701
spec 6643 1 6702
spec 6587 51 6703
= 1644 5
imp 6705 89
all 6706
imp 6707 89
imp 6708 1461
= 8 634
imp 6710 89
all 6711
imp 6712 89
= 892 903
imp 965 1544
imp 6715 89
imp 6716 89
imp 1685 6717
imp 6718 89
imp 6719 89
imp 6714 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
imp 6713 6734
imp 6735 89
imp 6709 6736
imp 6737 89
subst 6738 17 0 2361 2361
mp 6529 6704 6739
spec 1312 369 2361
mp 6504 6740 6741
refl 1
law 6743
subst 6473 1 51 6742 6744
= 633 0
imp 6746 89
all 6747
imp 6748 89
imp 6749 1231
= 2 127
imp 6751 89
all 6752
imp 6753 89
= 1233 590
imp 1796 1291
imp 6756 89
imp 6757 89
imp 6755 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6754 6772
imp 6773 89
imp 6750 6774
imp 6775 89
imp 6749 1461
imp 1796 6542
imp 6778 89
imp 6779 89
imp 6755 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6754 6794
imp 6795 89
imp 6777 6796
imp 6797 89
= 902 0
imp 6799 89
all 6800
imp 6801 89
imp 6802 2139
= 2 435
imp 6804 89
all 6805
imp 6806 89
= 1233 761
imp 1282 2146
imp 6809 89
imp 6810 89
imp 1503 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6807 6828
imp 6829 89
imp 6803 6830
imp 6831 89
imp 6802 191
imp 1503 6508
imp 6834 89
imp 6835 89
imp 6808 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6807 6850
imp 6851 89
imp 6833 6852
imp 6853 89
imp 6854 4635
imp 6832 6855
= 2363 0
imp 6857 89
all 6858
imp 6859 89
imp 6860 1461
= 2 583
imp 6862 89
all 6863
imp 6864 89
= 1233 794
imp 2399 6542
imp 6867 89
imp 6868 89
imp 6866 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
imp 6865 6883
imp 6884 89
imp 6861 6885
imp 6886 89
imp 6860 191
imp 2399 6508
imp 6889 89
imp 6890 89
imp 6866 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6865 6905
imp 6906 89
imp 6888 6907
imp 6908 89
imp 6909 104
imp 6887 6910
all 6911
spec 4778 0 4779
spec 6912 5 6913
spec 6856 51 6914
= 902 5
imp 6916 89
all 6917
imp 6918 89
imp 6919 2139
= 8 435
imp 6921 89
all 6922
imp 6923 89
= 892 761
imp 965 2146
imp 6926 89
imp 6927 89
imp 1503 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6924 6945
imp 6946 89
imp 6920 6947
imp 6948 89
subst 6949 17 0 2361 2361
mp 6798 6915 6950
spec 1312 112 2361
mp 6776 6951 6952
subst 4635 51 1 6745 6953
mp 104 4638 6954
mp 108 2361 6955
intro 6956
mp 5654 6472 6957
intro 6958
dne 6959
intro 6960
intro 6961
gen 6962
gen 6963
gen 6964
gen 6965
mp 2216 5653 6966
intro 6967
= 5771 634
imp 6969 89
all 6970
imp 6971 89
imp 6972 5701
= 902 844
imp 6974 89
all 6975
imp 6976 89
= 6090 1043
imp 6150 5745
imp 6979 89
imp 6980 89
imp 5812 6981
imp 6982 89
imp 6983 89
imp 6978 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6977 6998
imp 6999 89
imp 6973 7000
imp 7001 89
imp 6972 191
imp 5812 6218
imp 7004 89
imp 7005 89
imp 6978 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 6977 7020
imp 7021 89
imp 7003 7022
imp 7023 89
= 112 1
imp 7024 7025
imp 7002 7026
= 5838 844
imp 7028 89
all 7029
imp 7030 89
imp 7031 1461
= 2363 938
imp 7033 89
all 7034
imp 7035 89
+ 1043 112
= 7037 1511
= 633 5787
imp 7039 89
all 7040
imp 7041 89
+ 5792 127
= 17 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7042 7048
imp 7049 89
imp 7050 89
imp 5784 7051
imp 7052 89
imp 7053 89
imp 247 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 1544
imp 7063 89
imp 7064 89
imp 5883 7065
imp 7066 89
imp 7067 89
imp 7038 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7036 7082
imp 7083 89
imp 7032 7084
imp 7085 89
imp 7031 191
imp 7062 1618
imp 7088 89
imp 7089 89
imp 5883 7090
imp 7091 89
imp 7092 89
imp 7038 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7036 7107
imp 7108 89
imp 7087 7109
imp 7110 89
imp 7111 104
imp 7086 7112
all 7113
= 5943 112
imp 7115 89
all 7116
imp 7117 89
imp 7118 1461
= 113 903
imp 7120 89
all 7121
imp 7122 89
= 1771 1476
imp 5988 1823
imp 7125 89
imp 7126 89
imp 7124 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7123 7141
imp 7142 89
imp 7119 7143
imp 7144 89
imp 7118 191
imp 5988 1848
imp 7147 89
imp 7148 89
imp 7124 7149
imp 7150 89
imp 7151 89
all 7152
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
imp 7123 7163
imp 7164 89
imp 7146 7165
imp 7166 89
imp 7167 104
imp 7145 7168
all 7169
all 7170
spec 1874 632 2361
spec 7171 369 7172
spec 7114 17 7173
spec 7027 8 7174
mp 2170 7175 2361
imp 4666 2139
imp 2399 4440
imp 7178 89
imp 7179 89
imp 4672 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 4671 7194
imp 7195 89
imp 7177 7196
imp 7197 89
= 2363 634
imp 7199 89
all 7200
imp 7201 89
imp 7202 191
= 902 583
imp 7204 89
all 7205
imp 7206 89
= 6090 794
imp 2399 6218
imp 7209 89
imp 7210 89
imp 7208 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7207 7225
imp 7226 89
imp 7203 7227
imp 7228 89
= 25 0
imp 6972 7230
+ 583 127
* 59 7232
= 7233 17
imp 7234 89
imp 999 7235
imp 7236 89
imp 7237 89
imp 6150 7238
imp 7239 89
imp 7240 89
imp 5812 7241
imp 7242 89
imp 7243 89
imp 6978 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 6977 7258
imp 7259 89
imp 7231 7260
imp 7261 89
imp 7229 7262
imp 7198 7263
imp 1101 1461
imp 1147 5098
imp 7266 89
imp 7267 89
imp 1110 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
imp 7281 89
imp 1108 7282
imp 7283 89
imp 7265 7284
imp 7285 89
= 1097 844
imp 7287 89
all 7288
imp 7289 89
imp 7290 191
= 7037 894
imp 1147 7090
imp 7293 89
imp 7294 89
imp 7292 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 2367 7309
imp 7310 89
imp 7291 7311
imp 7312 89
imp 7031 216
imp 7062 1692
imp 7315 89
imp 7316 89
imp 5883 7317
imp 7318 89
imp 7319 89
imp 7038 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7036 7334
imp 7335 89
imp 7314 7336
imp 7337 89
imp 7313 7338
imp 7286 7339
all 7340
= 2900 112
imp 7342 89
all 7343
imp 7344 89
imp 7345 1461
= 113 761
imp 7347 89
all 7348
imp 7349 89
= 1771 1035
imp 2936 1823
imp 7352 89
imp 7353 89
imp 7351 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 7350 7368
imp 7369 89
imp 7346 7370
imp 7371 89
= 2900 369
imp 7373 89
all 7374
imp 7375 89
imp 7376 191
= 736 761
imp 7378 89
all 7379
imp 7380 89
= 1912 1035
imp 2936 1951
imp 7383 89
imp 7384 89
imp 7382 7385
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
imp 7381 7399
imp 7400 89
imp 7377 7401
imp 7402 89
= 5943 369
imp 7404 89
all 7405
imp 7406 89
imp 7407 216
= 736 903
imp 7409 89
all 7410
imp 7411 89
= 1912 1476
imp 5988 2010
imp 7414 89
imp 7415 89
imp 7413 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7412 7430
imp 7431 89
imp 7408 7432
imp 7433 89
imp 7403 7434
imp 7372 7435
all 7436
all 7437
spec 2036 127 2361
spec 7438 112 7439
spec 7341 5 7440
spec 7264 1 7441
mp 1568 7442 2361
mp 1642 7443 2361
mp 1716 7176 7444
intro 7445
intro 7446
intro 7447
gen 7448
gen 7449
gen 7450
gen 7451
gen 7452
mp 2179 6968 7453
intro 7454
= 112 69
= 127 419
= 64 2575
= 1 17
= 2363 905
imp 7460 89
all 7461
imp 7462 89
+ 910 583
= 17 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
imp 901 7472
imp 7473 89
imp 7474 89
imp 247 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
= 736 1045
imp 7484 89
all 7485
imp 7486 89
+ 1050 112
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 89
imp 1042 7496
imp 7497 89
imp 7498 89
imp 247 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 4635
imp 1070 7508
= 736 1513
imp 7510 89
all 7511
imp 7512 89
+ 1518 112
= 17 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7513 7519
imp 7520 89
imp 7521 89
imp 1510 7522
imp 7523 89
imp 7524 89
imp 247 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 104
imp 1538 7534
all 7535
spec 1441 435 2361
spec 7536 5 7537
spec 7509 112 7538
mp 1094 7539 2361
mp 7483 7540 2361
refl 5
law 7542
subst 7459 5 112 7541 7543
* 127 1
= 7545 2575
imp 1101 2139
imp 1147 5488
imp 7548 89
imp 7549 89
imp 1110 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 1108 7564
imp 7565 89
imp 7547 7566
imp 7567 89
= 2900 590
imp 7569 89
all 7570
imp 7571 89
imp 7572 1461
= 2369 761
imp 7574 89
all 7575
imp 7576 89
= 2374 1035
imp 2936 5241
imp 7579 89
imp 7580 89
imp 7578 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
all 7593
imp 7594 89
imp 7577 7595
imp 7596 89
imp 7573 7597
imp 7598 89
imp 7572 191
imp 2936 2426
imp 7601 89
imp 7602 89
imp 7578 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7577 7617
imp 7618 89
imp 7600 7619
imp 7620 89
imp 7621 104
imp 7599 7622
= 2644 761
imp 7624 89
all 7625
imp 7626 89
imp 7627 1461
= 2491 794
imp 7629 89
all 7630
imp 7631 89
= 2496 1156
imp 2692 2622
imp 7634 89
imp 7635 89
imp 7633 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7632 7650
imp 7651 89
imp 7628 7652
imp 7653 89
imp 7627 191
imp 2692 2536
imp 7656 89
imp 7657 89
imp 7633 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7632 7672
imp 7673 89
imp 7655 7674
imp 7675 89
imp 7676 104
imp 7654 7677
all 7678
imp 3534 191
imp 2802 1848
imp 7681 89
imp 7682 89
imp 3540 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 3539 7697
imp 7698 89
imp 7680 7699
imp 7700 89
imp 7701 104
imp 3561 7702
all 7703
all 7704
spec 1874 583 2361
spec 7705 435 7706
spec 7679 1 7707
spec 7623 17 7708
mp 2067 7709 2361
mp 7568 7710 2361
subst 6473 1 17 7711 6744
refl 419
law 7713
subst 7546 17 1 7712 7714
subst 7458 112 5 7544 7715
subst 2606 59 419 7716 2361
intro 7717
mp 2068 2361 2361
intro 7719
intro 7720
mp 2070 2361 7721
intro 7722
dne 7723
mp 2068 7718 7724
intro 7725
mp 2067 2361 2361
intro 7727
intro 7728
mp 2070 2361 7729
intro 7730
dne 7731
mp 2067 7726 7732
intro 7733
mp 2071 2361 2361
intro 7735
intro 7736
mp 2073 2361 7737
intro 7738
dne 7739
mp 2071 7734 7740
intro 7741
mp 1094 2361 2361
intro 7743
intro 7744
mp 2073 2361 7745
intro 7746
dne 7747
mp 1094 7742 7748
intro 7749
mp 2074 7750 2361
mp 7457 2361 7751
intro 7752
gen 7753
mp 2076 2361 7754
intro 7755
dne 7756
mp 7456 2361 7757
intro 7758
gen 7759
mp 2079 2361 7760
intro 7761
dne 7762
intro 7763
intro 7764
intro 7765
gen 7766
gen 7767
gen 7768
gen 7769
gen 7770
mp 2138 7455 7771
intro 7772
s 369
+ 7774 1
= 7775 17
imp 7776 89
all 7777
imp 7778 89
imp 7779 191
= 25 369
imp 7781 89
all 7782
imp 7783 89
= 1033 844
= 902 1923
imp 7786 89
all 7787
imp 7788 89
+ 1928 435
= 17 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7789 7795
imp 7796 89
imp 7797 89
imp 1920 7798
imp 7799 89
imp 7800 89
imp 247 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 1735
imp 7810 89
imp 7811 89
imp 7785 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7784 7826
imp 7827 89
imp 7780 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
all 7833
imp 2041 7834
all 7835
imp 311 191
imp 7230 89
all 7838
imp 7839 89
= 1033 0
= 902 234
imp 7842 89
all 7843
imp 7844 89
+ 239 435
= 17 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
imp 7853 89
imp 289 7854
imp 7855 89
imp 7856 89
imp 247 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 1735
imp 7866 89
imp 7867 89
imp 7841 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7840 7882
imp 7883 89
imp 7837 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
all 7889
ind 2041
imp 315 890
imp 216 89
all 7893
imp 7894 89
= 892 0
imp 7865 1008
imp 7897 89
imp 7898 89
imp 7896 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7895 7913
imp 7914 89
imp 7892 7915
imp 7916 89
spec 7887 0 2361
imp 315 7917
spec 1031 0 2361
spec 7919 1 7920
= 0 1
imp 7922 89
imp 7923 315
imp 97 7924
spec 210 0 2361
spec 7925 1 7926
spec 97 1 2361
mp 97 7927 7928
refl 0
law 7930
subst 191 0 1 2361 7931
mp 191 2361 7932
intro 7933
mp 7923 7929 7934
mp 315 7921 7935
mp 7917 7918 7936
intro 7937
mp 7889 2361 7938
intro 7939
imp 315 1231
imp 7865 1880
imp 7942 89
imp 7943 89
imp 7896 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7895 7958
imp 7959 89
imp 7941 7960
imp 7961 89
spec 7887 51 2361
subst 6473 1 0 2361 6744
spec 1312 0 2361
subst 7962 0 1 7964 7965
mp 7962 7963 7966
intro 7967
mp 7889 2361 7968
intro 7969
mp 192 7940 7970
intro 7971
dne 7972
gen 7973
mp 7890 7891 7974
spec 198 1 2361
mp 192 7976 2361
imp 2210 89
all 7978
imp 7979 89
= 633 17
imp 7981 89
all 7982
imp 7983 89
imp 7984 191
= 25 127
imp 7986 89
all 7987
imp 7988 89
= 1033 590
imp 1796 1735
imp 7991 89
imp 7992 89
imp 7990 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 7989 8007
imp 8008 89
imp 7985 8009
imp 8010 89
imp 8011 89
all 8012
= 902 17
imp 8014 89
all 8015
imp 8016 89
imp 8017 191
= 25 435
imp 8019 89
all 8020
imp 8021 89
= 1033 761
imp 1503 1735
imp 8024 89
imp 8025 89
imp 8023 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8022 8040
imp 8041 89
imp 8018 8042
imp 8043 89
imp 8044 89
all 8045
imp 8046 89
spec 8047 1 2361
= 1644 127
imp 8049 89
all 8050
imp 8051 89
imp 8052 191
= 128 634
imp 8054 89
all 8055
imp 8056 89
= 1467 903
imp 1685 2108
imp 8059 89
imp 8060 89
imp 8058 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8057 8075
imp 8076 89
imp 8053 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
= 902 369
imp 8083 89
all 8084
imp 8085 89
imp 8086 191
= 736 435
imp 8088 89
all 8089
imp 8090 89
= 1912 761
imp 1503 1951
imp 8093 89
imp 8094 89
imp 8092 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
imp 8091 8109
imp 8110 89
imp 8087 8111
imp 8112 89
imp 8113 89
all 8114
imp 5692 89
spec 8116 6 2361
= 5771 435
imp 8118 89
all 8119
imp 8120 89
imp 8121 191
= 2561 844
imp 8123 89
all 8124
imp 8125 89
= 4010 1043
imp 5812 4076
imp 8128 89
imp 8129 89
imp 8127 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8126 8144
imp 8145 89
imp 8122 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8052 216
imp 1538 1692
imp 8153 89
imp 8154 89
imp 1685 8155
imp 8156 89
imp 8157 89
imp 8058 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8057 8172
imp 8173 89
imp 8152 8174
imp 8175 89
spec 8149 8 2361
= 5771 5
imp 8178 89
all 8179
imp 8180 89
= 18 0
imp 8181 8182
= 8 844
imp 8184 89
all 8185
imp 8186 89
= 892 1043
+ 583 435
* 59 8189
= 8190 17
imp 8191 89
imp 999 8192
imp 8193 89
imp 8194 89
imp 965 8195
imp 8196 89
imp 8197 89
imp 5812 8198
imp 8199 89
imp 8200 89
imp 8188 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8187 8215
imp 8216 89
imp 8183 8217
imp 8218 89
subst 3653 112 168 2361 3894
= 2363 632
imp 8221 89
all 8222
imp 8223 89
imp 8224 191
= 633 583
imp 8226 89
all 8227
imp 8228 89
= 1578 794
imp 2399 1621
imp 8231 89
imp 8232 89
imp 8230 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
all 8245
imp 8246 89
imp 8229 8247
imp 8248 89
imp 8225 8249
imp 8250 89
= 5771 632
imp 8252 89
all 8253
imp 8254 89
imp 8255 7230
= 633 844
imp 8257 89
all 8258
imp 8259 89
= 1578 1043
imp 1614 7238
imp 8262 89
imp 8263 89
imp 5812 8264
imp 8265 89
imp 8266 89
imp 8261 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 8260 8281
imp 8282 89
imp 8256 8283
imp 8284 89
imp 8251 8285
imp 4210 8286
imp 4214 1461
imp 1147 4675
imp 8289 89
imp 8290 89
imp 4220 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 4219 8305
imp 8306 89
imp 8288 8307
imp 8308 89
= 1097 634
imp 8310 89
all 8311
imp 8312 89
imp 8313 191
= 902 590
imp 8315 89
all 8316
imp 8317 89
= 6090 894
imp 1147 6218
imp 8320 89
imp 8321 89
imp 8319 8322
imp 8323 89
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8318 8336
imp 8337 89
imp 8314 8338
imp 8339 89
= 5838 634
imp 8341 89
all 8342
imp 8343 89
imp 8344 216
= 902 938
imp 8346 89
all 8347
imp 8348 89
= 6090 1511
imp 6150 1692
imp 8351 89
imp 8352 89
imp 5883 8353
imp 8354 89
imp 8355 89
imp 8350 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8349 8370
imp 8371 89
imp 8345 8372
imp 8373 89
imp 8340 8374
imp 8309 8375
all 8376
spec 7438 17 7439
spec 8377 5 8378
spec 8287 1 8379
mp 2326 8380 2361
mp 8113 8381 2361
subst 8219 168 112 8220 8382
mp 8176 8177 8383
intro 8384
mp 8151 2361 8385
intro 8386
gen 8387
mp 8115 8117 8388
intro 8389
dne 8390
mp 8082 2361 8391
intro 8392
gen 8393
mp 8013 8048 8394
intro 8395
dne 8396
mp 7980 2361 8397
intro 8398
gen 8399
mp 196 7977 8400
intro 8401
dne 8402
mp 7833 2361 8403
intro 8404
+ 270 1
= 8406 5
imp 8407 89
all 8408
imp 8409 89
imp 8410 1231
= 8 168
imp 8412 89
all 8413
imp 8414 89
= 892 634
= 902 5714
imp 8417 89
all 8418
imp 8419 89
+ 5719 435
= 17 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8420 8426
imp 8427 89
imp 8428 89
imp 5711 8429
imp 8430 89
imp 8431 89
imp 247 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 1880
imp 8441 89
imp 8442 89
imp 8416 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8415 8457
imp 8458 89
imp 8411 8459
imp 8460 89
spec 7831 51 2361
= 7775 5
imp 8463 89
all 8464
imp 8465 89
imp 8466 1231
= 8 369
imp 8468 89
all 8469
imp 8470 89
= 892 844
imp 7809 1880
imp 8473 89
imp 8474 89
imp 8472 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8471 8489
imp 8490 89
imp 8467 8491
imp 8492 89
spec 1312 6 2361
subst 8493 0 1 7964 8494
mp 8461 8462 8495
intro 8496
mp 7833 2361 8497
intro 8498
mp 192 8405 8499
intro 8500
dne 8501
gen 8502
intro 8503
gen 8504
mp 7836 7975 8505
mp 2042 7773 8506
intro 8507
imp 1765 89
= 112 17
imp 8510 89
= 17 112
imp 8512 89
imp 7025 89
= 633 5
imp 8515 89
all 8516
imp 8517 89
imp 8514 8518
imp 706 8519
spec 210 17 2361
spec 8520 112 8521
imp 6919 89
imp 8523 6924
spec 1316 112 2361
spec 8524 17 8525
mp 8509 8526 2361
mp 1770 8522 8527
subst 5696 17 112 2361 6450
mp 8510 2361 8529
intro 8530
mp 8513 8528 8531
imp 1648 8182
imp 1614 8195
imp 8534 89
imp 8535 89
imp 1685 8536
imp 8537 89
imp 8538 89
imp 1650 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 638 8553
imp 8554 89
imp 8533 8555
imp 8556 89
imp 1572 1461
imp 1614 1544
imp 8559 89
imp 8560 89
imp 1503 8561
imp 8562 89
imp 8563 89
imp 1579 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 1577 8578
imp 8579 89
imp 8558 8580
imp 8581 89
+ 632 5
= 8583 435
imp 4666 5701
imp 4073 5745
imp 8586 89
imp 8587 89
imp 2399 8588
imp 8589 89
imp 8590 89
imp 4672 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 4671 8605
imp 8606 89
imp 8585 8607
imp 8608 89
= 113 0
imp 6972 8610
* 59 4893
= 8612 17
imp 8613 89
imp 999 8614
imp 8615 89
imp 8616 89
imp 6150 8617
imp 8618 89
imp 8619 89
imp 5812 8620
imp 8621 89
imp 8622 89
imp 6978 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 6977 8637
imp 8638 89
imp 8611 8639
imp 8640 89
imp 7229 8641
imp 8609 8642
imp 8584 8643
+ 634 17
= 8645 583
imp 8646 7340
all 8647
+ 844 17
= 8649 590
= 2900 938
imp 8651 89
all 8652
imp 8653 89
imp 8654 191
+ 1511 112
= 8656 1035
= 633 5858
imp 8658 89
all 8659
imp 8660 89
+ 5863 127
= 17 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8661 8667
imp 8668 89
imp 8669 89
imp 5855 8670
imp 8671 89
imp 8672 89
imp 247 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 1618
imp 8682 89
imp 8683 89
imp 2936 8684
imp 8685 89
imp 8686 89
imp 8657 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 2613 8701
imp 8702 89
imp 8655 8703
imp 8704 89
= 5943 938
imp 8706 89
all 8707
imp 8708 89
imp 8709 216
= 1097 903
imp 8711 89
all 8712
imp 8713 89
= 8656 1476
imp 8681 1692
imp 8716 89
imp 8717 89
imp 5988 8718
imp 8719 89
imp 8720 89
imp 8715 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8714 8735
imp 8736 89
imp 8710 8737
imp 8738 89
imp 8705 8739
imp 7599 8740
imp 8650 8741
all 8742
all 8743
= 1455 761
= 2644 127
imp 8746 89
all 8747
imp 8748 89
imp 8749 1461
= 128 794
imp 8751 89
all 8752
imp 8753 89
= 1467 1156
imp 2692 1547
imp 8756 89
imp 8757 89
imp 8755 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8754 8772
imp 8773 89
imp 8750 8774
imp 8775 89
= 2644 632
imp 8777 89
all 8778
imp 8779 89
imp 8780 191
= 633 794
imp 8782 89
all 8783
imp 8784 89
= 1578 1156
imp 2692 1621
imp 8787 89
imp 8788 89
imp 8786 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8785 8803
imp 8804 89
imp 8781 8805
imp 8806 89
= 6080 632
imp 8808 89
all 8809
imp 8810 89
imp 8811 216
= 633 1043
imp 8813 89
all 8814
imp 8815 89
= 1578 1157
imp 6126 1695
imp 8818 89
imp 8819 89
imp 8817 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8816 8834
imp 8835 89
imp 8812 8836
imp 8837 89
imp 8807 8838
imp 8776 8839
imp 8745 8840
all 8841
all 8842
all 8843
spec 1723 127 2361
spec 8844 112 8845
spec 8744 1 8846
spec 8648 17 8847
spec 8644 5 8848
mp 1908 8849 2361
mp 4660 8850 2361
mp 8582 8851 2361
mp 8557 2361 8852
intro 8853
gen 8854
mp 1910 8532 8855
intro 8856
dne 8857
mp 2031 2361 8858
intro 8859
imp 1648 191
imp 1685 1621
imp 8862 89
imp 8863 89
imp 1650 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 638 8878
imp 8879 89
imp 8861 8880
imp 8881 89
= 1 18
= 13 51
= 736 112
imp 8885 89
all 8886
imp 8887 89
imp 8888 1231
= 1771 583
imp 1820 1288
imp 8891 89
imp 8892 89
imp 1070 8893
imp 8894 89
imp 8895 89
imp 8890 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 3368 8910
imp 8911 89
imp 8889 8912
imp 8913 89
imp 8888 1461
imp 1070 1823
imp 8916 89
imp 8917 89
imp 8890 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 3368 8932
imp 8933 89
imp 8915 8934
imp 8935 89
= 633 127
imp 8937 89
all 8938
imp 8939 89
imp 8940 2139
= 1467 590
imp 1796 4189
imp 8943 89
imp 8944 89
imp 8942 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 3372 8959
imp 8960 89
imp 8941 8961
imp 8962 89
imp 8940 191
imp 1796 2108
imp 8965 89
imp 8966 89
imp 8942 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 3372 8981
imp 8982 89
imp 8964 8983
imp 8984 89
imp 8985 4635
imp 8963 8986
= 902 435
imp 8988 89
all 8989
imp 8990 89
imp 8991 1461
= 4010 761
imp 1503 4675
imp 8994 89
imp 8995 89
imp 8993 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 3383 9010
imp 9011 89
imp 8992 9012
imp 9013 89
imp 8991 191
imp 1503 4076
imp 9016 89
imp 9017 89
imp 8993 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
all 9030
imp 9031 89
imp 3383 9032
imp 9033 89
imp 9015 9034
imp 9035 89
imp 9036 104
imp 9014 9037
all 9038
= 2363 112
imp 9040 89
all 9041
imp 9042 89
imp 9043 1461
= 113 583
imp 9045 89
all 9046
imp 9047 89
= 1771 794
imp 2399 1823
imp 9050 89
imp 9051 89
imp 9049 9052
imp 9053 89
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9048 9066
imp 9067 89
imp 9044 9068
imp 9069 89
imp 9043 191
imp 2399 1848
imp 9072 89
imp 9073 89
imp 9049 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
all 9086
imp 9087 89
imp 9048 9088
imp 9089 89
imp 9071 9090
imp 9091 89
imp 9092 104
imp 9070 9093
all 9094
all 9095
spec 1874 17 2361
spec 9096 17 9097
spec 9039 5 9098
spec 8987 51 9099
imp 4787 2139
imp 1258 4189
imp 9102 89
imp 9103 89
imp 4789 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 706 9118
imp 9119 89
imp 9101 9120
imp 9121 89
subst 9122 112 17 2361 2361
mp 8936 9100 9123
spec 1901 17 2361
mp 8914 9124 9125
subst 7459 5 51 9126 7543
= 302 51
imp 1642 191
imp 1572 9129
imp 5690 191
imp 5663 9131
all 9132
spec 1760 112 2361
spec 9133 168 9134
spec 9130 1 9135
= 7 632
imp 9137 89
all 9138
imp 9139 89
subst 3653 112 17 2361 3894
spec 92 168 2361
subst 9140 17 112 9141 9142
mp 1906 9136 9143
mp 1972 9144 2361
subst 6473 1 0 9145 6744
add0 51
law 9147
subst 9128 0 1 9146 9148
subst 8884 51 5 9127 9149
refl 8
law 9151
subst 8883 8 51 9150 9152
imp 9140 1231
= 1578 127
imp 1614 1288
imp 9156 89
imp 9157 89
imp 1258 9158
imp 9159 89
imp 9160 89
imp 9155 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 8518 9175
imp 9176 89
imp 9154 9177
imp 9178 89
= 369 193
refl 168
law 9181
subst 9180 17 112 9141 9182
spec 1901 168 2361
subst 9179 168 369 9183 9184
subst 8882 51 8 9153 9185
mp 2031 2361 9186
intro 9187
mp 8511 8860 9188
intro 9189
dne 9190
mp 2031 2361 9191
intro 9192
= 13 0
imp 2129 191
imp 1460 9195
spec 9133 17 9134
spec 9196 5 9197
mp 1765 9198 2361
mp 1844 9199 2361
subst 7459 5 0 9200 7543
= 2 0
= 113 369
imp 9203 89
all 9204
imp 9205 89
imp 706 6919
imp 1460 9207
= 2363 5
imp 9209 89
all 9210
imp 9211 89
imp 108 9212
imp 5663 9213
all 9214
spec 125 369 2361
spec 9215 17 9216
spec 9208 168 9217
mp 1765 9218 2361
spec 102 17 2361
mp 9206 9219 9220
mp 1906 9136 9221
mp 1972 9222 2361
subst 6473 1 0 9223 6744
add0 0
law 9225
subst 9202 0 1 9224 9226
subst 9194 0 5 9201 9227
subst 8883 8 0 9228 9152
imp 6708 890
imp 1685 1008
imp 9231 89
imp 9232 89
imp 6714 9233
imp 9234 89
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 6713 9247
imp 9248 89
imp 9230 9249
imp 9250 89
imp 6708 9251
spec 1031 369 2361
spec 9252 168 9253
= 1644 6
imp 9255 89
all 9256
imp 9257 89
imp 6919 9258
spec 175 369 2361
spec 9259 17 9260
mp 1765 9261 2361
mp 1977 9254 9262
subst 8882 0 8 9229 9263
mp 2031 2361 9264
intro 9265
mp 8509 9193 9266
intro 9267
dne 9268
intro 9269
intro 9270
gen 9271
gen 9272
gen 9273
gen 9274
mp 2037 8508 9275
intro 9276
spec 888 1 2361
= 169 17
imp 9279 89
all 9280
imp 9281 89
imp 9282 1231
= 25 17
imp 9284 89
all 9285
imp 9286 89
= 1033 435
imp 1094 1288
imp 9289 89
imp 9290 89
imp 930 9291
imp 9292 89
imp 9293 89
imp 9288 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9287 9308
imp 9309 89
imp 9283 9310
imp 9311 89
* 52 51
= 9313 1
+ 5 0
= 9315 5
= 5613 17
= 1283 5
imp 9318 8914
imp 1341 9319
imp 1437 9320
imp 1437 9321
imp 9317 9322
= 4811 112
= 902 974
imp 9325 89
all 9326
imp 9327 89
+ 979 435
= 17 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9328 9334
imp 9335 89
imp 9336 89
imp 972 9337
imp 9338 89
imp 9339 89
imp 247 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
all 9346
imp 9347 89
imp 8940 1231
imp 1538 1288
imp 9350 89
imp 9351 89
imp 1796 9352
imp 9353 89
imp 9354 89
imp 8942 9355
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
imp 9366 89
all 9367
imp 9368 89
imp 3372 9369
imp 9370 89
imp 9349 9371
imp 9372 89
imp 1284 9373
imp 1341 9374
imp 2104 9375
imp 9348 9376
imp 9324 9377
all 9378
= 4560 127
imp 8991 1231
imp 4073 1288
imp 9382 89
imp 9383 89
imp 1503 9384
imp 9385 89
imp 9386 89
imp 8993 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 3383 9401
imp 9402 89
imp 9381 9403
imp 9404 89
imp 1284 9405
imp 1341 9406
imp 965 9407
imp 1258 9408
imp 9380 9409
all 9410
all 9411
= 2363 583
imp 9413 89
all 9414
imp 9415 89
imp 9416 1231
= 1104 583
imp 9418 89
all 9419
imp 9420 89
= 1109 794
imp 1184 1288
imp 9423 89
imp 9424 89
imp 2399 9425
imp 9426 89
imp 9427 89
imp 9422 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9421 9442
imp 9443 89
imp 9417 9444
imp 9445 89
imp 1284 9446
imp 999 9447
imp 1094 9448
imp 930 9449
imp 9288 9450
all 9451
all 9452
all 9453
= 1097 590
imp 9455 89
all 9456
imp 9457 89
imp 9458 1102
= 2369 590
imp 9460 89
all 9461
imp 9462 89
= 2374 894
imp 2423 1190
imp 9465 89
imp 9466 89
imp 1147 9467
imp 9468 89
imp 9469 89
imp 9464 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9463 9484
imp 9485 89
imp 9459 9486
imp 9487 89
imp 1096 9488
imp 999 9489
imp 1820 9490
imp 1070 9491
imp 8890 9492
all 9493
all 9494
all 9495
all 9496
= 2900 583
imp 9498 89
all 9499
imp 9500 89
imp 9501 1102
= 1104 761
imp 9503 89
all 9504
imp 9505 89
= 1109 1035
imp 2936 1193
imp 9508 89
imp 9509 89
imp 9507 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9506 9524
imp 9525 89
imp 9502 9526
imp 9527 89
imp 1096 9528
imp 999 9529
imp 1094 9530
imp 1796 9531
imp 7990 9532
all 9533
all 9534
all 9535
all 9536
all 9537
spec 1225 5 2361
spec 9538 5 9539
spec 9497 51 9540
spec 9454 0 9541
spec 9412 1 9542
spec 9379 1 9543
spec 9323 51 9544
add0 5
law 9546
mp 9316 9545 9547
mp 843 9548 2361
mp 843 9549 2361
mp 301 9550 2361
* 5 51
* 9552 51
= 9553 1
spec 53 1 2361
= 9553 52
refl 9313
law 9557
subst 9556 52 1 9555 9558
subst 9554 52 1 9555 9559
mp 9314 9551 9560
mp 9312 2361 9561
intro 9562
gen 9563
mp 887 9278 9564
intro 9565
dne 9566
gen 9567
mp 1902 9277 9568
intro 9569
= 127 112
imp 999 89
all 9572
spec 888 17 2361
= 435 127
= 69 193
imp 9576 89
all 9577
= 59 0
imp 9579 89
spec 198 59 2361
= 0 59
imp 315 7923
spec 189 0 2361
spec 9583 59 9584
= 302 148
imp 9586 89
all 9587
imp 9588 89
imp 315 9589
imp 564 9590
spec 322 5 2361
spec 9591 1 9592
imp 7533 315
spec 1726 583 2361
spec 9594 5 9595
mp 1820 9596 2361
mp 311 9593 9597
= 736 940
imp 9599 89
all 9600
imp 9601 89
+ 945 112
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 89
imp 937 9611
imp 9612 89
imp 9613 89
imp 247 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 315
spec 1726 112 2361
spec 9623 1 9624
mp 999 9625 2361
mp 315 9598 9626
mp 319 9585 9627
= 1 69
refl 59
law 9630
subst 9629 59 0 2361 9631
mp 9582 9628 9632
intro 9633
mp 9580 9581 9634
= 583 435
* 583 193
* 435 193
= 9637 9638
* 590 193
= 9640 9637
= 590 583
imp 9641 9642
* 761 193
= 9644 221
= 761 5
imp 9645 9646
all 9647
spec 229 583 2361
spec 9648 435 9649
spec 9643 1 9650
* 590 1
* 583 1
= 9652 9653
* 590 419
= 9655 1
* 69 583
* 435 69
* 419 590
= 9659 1
= 127 1
* 69 435
* 419 583
= 9663 1
* 17 435
* 5 9665
* 583 419
= 1 9667
= 9667 1
* 5 17
* 435 9670
* 17 112
* 583 9672
= 9673 1
* 5 3384
* 583 112
* 17 9676
= 9677 70
* 1 583
= 9653 9679
spec 66 435 2361
spec 9680 17 9681
refl 9675
law 9683
subst 9678 3384 9665 9682 9684
* 5 435
* 9686 17
* 17 583
* 9688 1
* 17 9653
= 9689 9690
* 148 1
* 112 59
= 9692 9693
all 9694
spec 86 5 2361
spec 9695 435 9696
spec 9691 17 9697
* 3386 17
* 3398 112
* 1 112
= 9700 9701
spec 9680 5 9681
refl 9699
law 9704
subst 9702 3386 9686 9703 9705
= 1 9700
* 3398 1
* 583 70
= 9708 9709
* 590 5
* 9711 1
* 590 59
= 9712 9713
all 9714
spec 86 435 2361
spec 9715 5 9716
spec 9710 17 9717
subst 9707 9699 9671 9718 9705
subst 9674 9699 9687 9706 9719
subst 9674 9687 9675 9698 9720
subst 9674 9675 9666 9685 9721
= 9667 9653
= 324 9701
spec 66 17 2361
spec 9724 5 9725
refl 9658
law 9727
subst 9723 69 9670 9726 9728
subst 9669 9671 9666 9722 9729
subst 9668 9658 9666 9730 9728
* 9670 435
* 9672 1
* 17 324
= 9733 9734
spec 9695 17 9696
spec 9735 435 9736
= 9663 9679
refl 9662
law 9739
subst 9738 69 9670 9726 9740
subst 9664 9732 9666 9737 9741
subst 9664 9666 9658 9731 9742
= 1 9663
= 4893 761
= 435 0
imp 7627 9746
* 59 794
= 9748 17
imp 9749 89
imp 999 9750
imp 9751 89
imp 9752 89
imp 2533 9753
imp 9754 89
imp 9755 89
imp 2692 9756
imp 9757 89
imp 9758 89
imp 7633 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
imp 7632 9773
imp 9774 89
imp 9747 9775
imp 9776 89
= 2766 794
imp 9778 89
all 9779
imp 9780 89
= 583 0
imp 9781 9782
= 2906 894
imp 9784 89
all 9785
imp 9786 89
= 2911 1119
* 59 894
= 9789 17
imp 9790 89
imp 999 9791
imp 9792 89
imp 9793 89
imp 2960 9794
imp 9795 89
imp 9796 89
imp 2802 9797
imp 9798 89
imp 9799 89
imp 9788 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9787 9814
imp 9815 89
imp 9783 9816
imp 9817 89
= 2229 794
= 1097 1159
imp 9820 89
all 9821
imp 9822 89
+ 1164 590
= 17 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9823 9829
imp 9830 89
imp 9831 89
imp 1155 9832
imp 9833 89
imp 9834 89
imp 247 9835
imp 9836 89
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
all 9841
imp 9842 89
* 324 583
= 9844 127
imp 2358 9845
imp 2899 9846
imp 9843 9847
imp 9819 9848
imp 9818 9849
= 2989 894
imp 9851 89
all 9852
imp 9853 89
= 590 0
imp 9854 9855
= 2650 1035
imp 9857 89
all 9858
imp 9859 89
= 2655 1148
* 59 1035
= 9862 17
imp 9863 89
imp 999 9864
imp 9865 89
imp 9866 89
imp 2728 9867
imp 9868 89
imp 9869 89
imp 3025 9870
imp 9871 89
imp 9872 89
imp 9861 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9860 9887
imp 9888 89
imp 9856 9889
imp 9890 89
= 4831 894
= 2900 1122
imp 9893 89
all 9894
imp 9895 89
+ 1127 761
= 17 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9896 9902
imp 9903 89
imp 9904 89
imp 1118 9905
imp 9906 89
imp 9907 89
imp 247 9908
imp 9909 89
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
= 5740 435
imp 7507 9917
imp 1184 9918
imp 9916 9919
imp 9892 9920
imp 9891 9921
all 9922
= 3103 1035
imp 9924 89
all 9925
imp 9926 89
= 761 0
imp 9927 9928
= 2772 1156
imp 9930 89
all 9931
imp 9932 89
= 2777 1111
* 59 1156
= 9935 17
imp 9936 89
imp 999 9937
imp 9938 89
imp 9939 89
imp 2838 9940
imp 9941 89
imp 9942 89
imp 3139 9943
imp 9944 89
imp 9945 89
imp 9934 9946
imp 9947 89
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9933 9960
imp 9961 89
imp 9929 9962
imp 9963 89
= 4905 1035
imp 7533 1186
imp 2423 9966
imp 2936 9967
imp 9965 9968
imp 9964 9969
all 9970
all 9971
= 3216 1156
imp 9973 89
all 9974
imp 9975 89
= 794 0
imp 9976 9977
= 2995 1119
imp 9979 89
all 9980
imp 9981 89
= 3000 2498
* 59 1119
= 9984 17
imp 9985 89
imp 999 9986
imp 9987 89
imp 9988 89
imp 3061 9989
imp 9990 89
imp 9991 89
imp 3250 9992
imp 9993 89
imp 9994 89
imp 9983 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 9982 10009
imp 10010 89
imp 9978 10011
imp 10012 89
imp 999 9749
imp 2533 10014
imp 2692 10015
imp 7633 10016
imp 10013 10017
all 10018
all 10019
all 10020
+ 2506 1
= 10022 1119
imp 10023 89
all 10024
imp 10025 89
imp 10026 1102
= 3109 1148
imp 10028 89
all 10029
imp 10030 89
= 3114 2657
v n22
= 169 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 286
all 10038
all 10039
s 3026
* 10041 5
s 10042
= 902 10043
imp 10044 89
all 10045
imp 10046 89
* 1 10043
+ 10048 435
= 17 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
imp 10047 10054
imp 10055 89
imp 10056 89
imp 10040 10057
imp 10058 89
imp 10059 89
imp 247 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 3175 1190
imp 10069 89
imp 10070 89
imp 10068 10071
imp 10072 89
imp 10073 89
imp 10032 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10031 10088
imp 10089 89
imp 10027 10090
imp 10091 89
imp 2960 1443
imp 2802 10093
imp 9788 10094
imp 10092 10095
all 10096
all 10097
all 10098
all 10099
+ 2665 1
= 10101 583
imp 10102 89
all 10103
imp 10104 89
imp 10105 1102
= 1104 1111
imp 10107 89
all 10108
imp 10109 89
= 1109 2693
v n23
= 169 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 286
all 10117
all 10118
s 3140
* 10120 5
s 10121
= 902 10122
imp 10123 89
all 10124
imp 10125 89
* 1 10122
+ 10127 435
= 17 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10126 10133
imp 10134 89
imp 10135 89
imp 10119 10136
imp 10137 89
imp 10138 89
imp 247 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 1193
imp 10148 89
imp 10149 89
imp 10111 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10110 10164
imp 10165 89
imp 10106 10166
imp 10167 89
= 1033 1148
imp 3025 1444
imp 10169 10170
imp 10168 10171
all 10172
all 10173
all 10174
all 10175
all 10176
spec 1453 761 2361
spec 10177 590 10178
spec 10100 435 10179
spec 10021 127 10180
spec 9972 112 10181
spec 9923 17 10182
spec 9850 5 10183
mp 9777 10184 2361
mp 9745 10185 2361
mp 2899 10186 2361
mp 1796 10187 2361
mp 965 10188 2361
subst 9744 9662 112 10189 9740
subst 9661 9662 9658 9743 10190
imp 7627 9782
imp 2533 9794
imp 10193 89
imp 10194 89
imp 2692 10195
imp 10196 89
imp 10197 89
imp 7633 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 7632 10212
imp 10213 89
imp 10192 10214
imp 10215 89
imp 9781 9855
imp 2960 9867
imp 10218 89
imp 10219 89
imp 2802 10220
imp 10221 89
imp 10222 89
imp 9788 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 9787 10237
imp 10238 89
imp 10217 10239
imp 10240 89
* 324 590
= 10242 127
imp 2358 10243
imp 2899 10244
imp 9843 10245
imp 9819 10246
imp 10241 10247
imp 9854 9928
imp 2728 9940
imp 10250 89
imp 10251 89
imp 3025 10252
imp 10253 89
imp 10254 89
imp 9861 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 9860 10269
imp 10270 89
imp 10249 10271
imp 10272 89
= 1185 435
imp 7507 10274
imp 1184 10275
imp 9916 10276
imp 9892 10277
imp 10273 10278
all 10279
imp 9927 9977
imp 2838 9989
imp 10282 89
imp 10283 89
imp 3139 10284
imp 10285 89
imp 10286 89
imp 9934 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
all 10299
imp 10300 89
imp 9933 10301
imp 10302 89
imp 10281 10303
imp 10304 89
imp 7533 9749
imp 2423 10306
imp 2936 10307
imp 9965 10308
imp 10305 10309
all 10310
all 10311
= 894 0
imp 9976 10313
* 59 1148
= 10315 17
imp 10316 89
imp 999 10317
imp 10318 89
imp 10319 89
imp 3061 10320
imp 10321 89
imp 10322 89
imp 3250 10323
imp 10324 89
imp 10325 89
imp 9983 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 9982 10340
imp 10341 89
imp 10314 10342
imp 10343 89
imp 999 9790
imp 2533 10345
imp 2692 10346
imp 7633 10347
imp 10344 10348
all 10349
all 10350
all 10351
spec 10100 583 10179
spec 10352 127 10353
spec 10312 112 10354
spec 10280 17 10355
spec 10248 5 10356
mp 10216 10357 2361
mp 9745 10358 2361
mp 2899 10359 2361
mp 1796 10360 2361
mp 965 10361 2361
subst 9660 112 9658 10191 10362
* 5 9688
= 1 9659
* 9670 583
spec 9735 583 9736
* 1 590
= 9659 10368
refl 9657
law 10370
subst 10369 69 9670 9726 10371
subst 9660 10366 10364 10367 10372
subst 10365 9657 10364 10373 10371
* 583 9670
* 590 9672
= 10376 1
* 5 3398
* 590 112
* 17 10379
= 10380 70
= 9652 10368
spec 66 583 2361
spec 10382 17 10383
refl 10378
law 10385
subst 10381 3398 9688 10384 10386
* 5 583
* 10388 17
* 17 590
* 10390 1
* 17 9652
= 10391 10392
spec 9695 583 9696
spec 10393 17 10394
* 583 5
* 10396 17
* 590 17
* 10398 112
= 10399 9701
spec 10382 5 10383
refl 10397
law 10402
subst 10400 10396 10388 10401 10403
= 1 10399
* 10398 1
* 590 70
= 10406 10407
* 761 5
* 10409 1
* 761 59
= 10410 10411
all 10412
spec 86 583 2361
spec 10413 5 10414
spec 10408 17 10415
subst 10405 10397 10375 10416 10403
subst 10377 10397 10389 10404 10417
subst 10377 10389 10378 10395 10418
subst 10377 10378 10364 10387 10419
= 9655 9652
* 583 69
refl 10422
law 10423
subst 10421 69 9670 9726 10424
subst 9656 10375 10364 10420 10425
subst 9656 10364 9657 10374 10426
subst 9656 9657 9658 10363 10427
subst 9654 69 193 2361 10428
mp 9639 9651 10429
mp 9636 2361 10430
intro 10431
gen 10432
mp 9578 9635 10433
intro 10434
dne 10435
mp 9575 2361 10436
intro 10437
gen 10438
mp 9573 9574 10439
intro 10440
dne 10441
mp 9571 2361 10442
intro 10443
gen 10444
mp 2360 2362 10445
intro 10446
dne 10447
mp 8510 2361 10448
intro 10449
gen 10450
mp 2360 2362 10451
intro 10452
dne 10453
mp 37 2361 10454
intro 10455
gen 10456
mp 1769 8527 10457
intro 10458
dne 10459
mp 104 2361 10460
intro 10461
spec 9196 1 9197
mp 1765 10463 2361
mp 1869 10464 2361
subst 6473 1 0 10465 6744
subst 4635 0 1 10466 9200
mp 104 2361 10467
intro 10468
mp 8509 10462 10469
intro 10470
dne 10471
intro 10472
intro 10473
gen 10474
gen 10475
gen 10476
gen 10477
mp 1875 9570 10478
intro 10479
mp 1732 2361 2361
intro 10481
intro 10482
mp 1755 2361 10483
intro 10484
dne 10485
mp 1731 10486 2361
intro 10487
intro 10488
gen 10489
gen 10490
gen 10491
mp 1761 10480 10492
intro 10493
imp 1368 315
all 10495
imp 1726 10496
all 10497
imp 1341 315
all 10499
ind 1726
spec 1343 1 2361
mp 1341 10502 2361
subst 6473 1 51 10503 6744
spec 306 0 2361
subst 315 51 1 10504 10505
intro 10506
gen 10507
mp 10500 10501 10508
= 169 938
imp 10510 89
all 10511
imp 10512 89
imp 10513 286
all 10514
all 10515
* 1643 5
s 10517
= 736 10518
imp 10519 89
all 10520
imp 10521 89
* 1 10518
+ 10523 112
= 17 10524
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 10522 10529
imp 10530 89
imp 10531 89
imp 10516 10532
imp 10533 89
imp 10534 89
imp 247 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
= 5 374
imp 10544 89
imp 999 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10543 10550
spec 1412 5 2361
spec 10551 1 10552
mp 1368 10553 2361
subst 7459 5 1403 2361 7543
= 302 369
imp 10556 89
all 10557
imp 10558 89
= 302 632
imp 10560 89
all 10561
imp 10562 89
= 302 639
imp 10564 89
all 10565
imp 10566 89
imp 315 10567
imp 10563 10568
spec 322 168 2361
spec 10569 1 10570
spec 306 17 2361
mp 10559 10571 10572
imp 999 315
spec 10574 1 2361
mp 1402 10575 2361
mp 315 10573 10576
subst 315 1403 5 10555 10577
intro 10578
mp 1404 2361 2361
intro 10580
intro 10581
mp 1406 2361 10582
intro 10583
dne 10584
mp 1404 10579 10585
intro 10586
mp 1402 2361 2361
intro 10588
intro 10589
mp 1406 2361 10590
intro 10591
dne 10592
mp 1402 10587 10593
intro 10594
mp 1407 10595 2361
mp 311 2361 10596
intro 10597
gen 10598
mp 1409 10554 10599
intro 10600
dne 10601
intro 10602
gen 10603
intro 10604
gen 10605
mp 10498 10509 10606
mp 1727 10494 10607
intro 10608
imp 6972 8182
imp 6150 8195
imp 10611 89
imp 10612 89
imp 5812 10613
imp 10614 89
imp 10615 89
imp 6978 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 6977 10630
imp 10631 89
imp 10610 10632
imp 10633 89
+ 112 17
= 10635 0
imp 7031 10636
+ 590 583
* 59 10638
= 10639 17
imp 10640 89
imp 999 10641
imp 10642 89
imp 10643 89
imp 7062 10644
imp 10645 89
imp 10646 89
imp 5883 10647
imp 10648 89
imp 10649 89
imp 7038 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 7036 10664
imp 10665 89
imp 10637 10666
imp 10667 89
imp 8709 7896
+ 761 590
* 59 10670
= 10671 17
imp 10672 89
imp 999 10673
imp 10674 89
imp 10675 89
imp 8681 10676
imp 10677 89
imp 10678 89
imp 5988 10679
imp 10680 89
imp 10681 89
imp 8715 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 8714 10696
imp 10697 89
imp 10669 10698
imp 10699 89
* 634 1
* 973 10701
* 10702 892
* 938 17
= 10703 10704
* 903 112
s 10706
+ 10707 1
= 10708 5714
imp 10709 89
all 10710
imp 10711 89
+ 5719 10706
= 17 10713
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
imp 10712 10718
imp 10719 89
imp 10720 89
imp 5711 10721
imp 10722 89
imp 10723 89
imp 247 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
* 1043 127
s 10733
+ 10734 1
= 10735 1923
imp 10736 89
all 10737
imp 10738 89
+ 1928 10733
= 17 10740
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
imp 10739 10745
imp 10746 89
imp 10747 89
imp 1920 10748
imp 10749 89
imp 10750 89
imp 247 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
* 1511 435
s 10760
+ 10761 1
= 10762 1589
imp 10763 89
all 10764
imp 10765 89
+ 1594 10760
= 17 10767
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 10766 10772
imp 10773 89
imp 10774 89
imp 1586 10775
imp 10776 89
imp 10777 89
imp 247 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
+ 844 634
= 10787 938
+ 938 844
= 10789 903
* 1476 583
s 10791
+ 10792 1
= 10793 1660
imp 10794 89
all 10795
imp 10796 89
+ 1665 10791
= 17 10798
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10797 10803
imp 10804 89
imp 10805 89
imp 1657 10806
imp 10807 89
imp 10808 89
imp 247 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
= 736 1923
imp 10818 89
all 10819
imp 10820 89
+ 1928 112
= 17 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10821 10827
imp 10828 89
imp 10829 89
imp 1920 10830
imp 10831 89
imp 10832 89
imp 247 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
all 10839
imp 10840 89
* 10704 1
* 10842 1686
= 10843 10706
= 6080 903
imp 10845 89
all 10846
imp 10847 89
= 1686 0
imp 10848 10849
= 2900 1043
imp 10851 89
all 10852
imp 10853 89
+ 1476 112
= 10855 1157
= 633 5963
imp 10857 89
all 10858
imp 10859 89
+ 5968 127
= 17 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10860 10866
imp 10867 89
imp 10868 89
imp 5960 10869
imp 10870 89
imp 10871 89
imp 247 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
+ 794 761
* 59 10881
= 10882 17
imp 10883 89
imp 999 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
imp 10889 89
imp 6126 10890
imp 10891 89
imp 10892 89
imp 10856 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10854 10907
imp 10908 89
imp 10850 10909
imp 10910 89
imp 10844 10911
imp 10841 10912
imp 10786 10913
imp 10817 10914
imp 10790 10915
+ 903 938
= 10917 1043
* 1157 590
s 10919
+ 10920 1
= 10921 5787
imp 10922 89
all 10923
imp 10924 89
+ 5792 10919
= 17 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10925 10931
imp 10932 89
imp 10933 89
imp 5784 10934
imp 10935 89
imp 10936 89
imp 247 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
= 736 1589
imp 10946 89
all 10947
imp 10948 89
+ 1594 112
= 17 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10949 10955
imp 10956 89
imp 10957 89
imp 1586 10958
imp 10959 89
imp 10960 89
imp 247 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
= 8190 10733
= 6245 1043
imp 10971 89
all 10972
imp 10973 89
= 8189 0
imp 10974 10975
= 2644 1511
imp 10977 89
all 10978
imp 10979 89
+ 1157 112
= 10981 1120
= 633 6101
imp 10983 89
all 10984
imp 10985 89
+ 6106 127
= 17 10987
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 10986 10992
imp 10993 89
imp 10994 89
imp 6098 10995
imp 10996 89
imp 10997 89
imp 247 10998
imp 10999 89
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
+ 894 794
* 59 11007
= 11008 17
imp 11009 89
imp 999 11010
imp 11011 89
imp 11012 89
imp 11006 11013
imp 11014 89
imp 11015 89
imp 6290 11016
imp 11017 89
imp 11018 89
imp 10982 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 10980 11033
imp 11034 89
imp 10976 11035
imp 11036 89
imp 10970 11037
imp 10969 11038
imp 6150 11039
imp 10945 11040
imp 10918 11041
all 11042
+ 1043 903
= 11044 1511
= 736 1660
imp 11046 89
all 11047
imp 11048 89
+ 1665 112
= 17 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11049 11055
imp 11056 89
imp 11057 89
imp 1657 11058
imp 11059 89
imp 11060 89
imp 247 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
all 11067
imp 11068 89
+ 1658 1
= 11070 1511
imp 11071 89
all 11072
imp 11073 89
= 10638 0
imp 11074 11075
= 2766 1476
imp 11077 89
all 11078
imp 11079 89
+ 1120 112
= 11081 2506
= 169 3148
imp 11083 89
all 11084
imp 11085 89
imp 11086 286
all 11087
all 11088
s 2811
* 11090 5
s 11091
= 902 11092
imp 11093 89
all 11094
imp 11095 89
* 1 11092
+ 11097 435
= 17 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11096 11103
imp 11104 89
imp 11105 89
imp 11089 11106
imp 11107 89
imp 11108 89
imp 247 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
= 633 6265
imp 11118 89
all 11119
imp 11120 89
+ 6270 127
= 17 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11121 11127
imp 11128 89
imp 11129 89
imp 6262 11130
imp 11131 89
imp 11132 89
imp 247 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
+ 1035 894
* 59 11142
= 11143 17
imp 11144 89
imp 999 11145
imp 11146 89
imp 11147 89
imp 11141 11148
imp 11149 89
imp 11150 89
imp 11117 11151
imp 11152 89
imp 11153 89
imp 11082 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11080 11168
imp 11169 89
imp 11076 11170
imp 11171 89
imp 10640 11172
imp 11069 11173
imp 7062 11174
imp 5883 11175
imp 11045 11176
all 11177
all 11178
+ 5785 1
= 11180 1476
imp 11181 89
all 11182
imp 11183 89
= 10670 0
imp 11184 11185
= 2989 1157
imp 11187 89
all 11188
imp 11189 89
+ 2506 112
= 11191 2665
= 169 10041
imp 11193 89
all 11194
imp 11195 89
imp 11196 286
all 11197
all 11198
s 3034
* 11200 5
s 11201
= 902 11202
imp 11203 89
all 11204
imp 11205 89
* 1 11202
+ 11207 435
= 17 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11206 11213
imp 11214 89
imp 11215 89
imp 11199 11216
imp 11217 89
imp 11218 89
imp 247 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
= 633 11092
imp 11228 89
all 11229
imp 11230 89
+ 11097 127
= 17 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 89
imp 11089 11240
imp 11241 89
imp 11242 89
imp 247 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
+ 1156 1035
* 59 11252
= 11253 17
imp 11254 89
imp 999 11255
imp 11256 89
imp 11257 89
imp 11251 11258
imp 11259 89
imp 11260 89
imp 11227 11261
imp 11262 89
imp 11263 89
imp 11192 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11190 11278
imp 11279 89
imp 11186 11280
imp 11281 89
imp 10672 11282
imp 999 11283
imp 8681 11284
imp 5988 11285
imp 8715 11286
all 11287
all 11288
all 11289
+ 5856 1
= 11291 1157
imp 11292 89
all 11293
imp 11294 89
imp 11295 1102
= 3103 1120
imp 11297 89
all 11298
imp 11299 89
+ 2665 112
= 11301 2701
= 169 10120
imp 11303 89
all 11304
imp 11305 89
imp 11306 286
all 11307
all 11308
s 3148
* 11310 5
s 11311
= 902 11312
imp 11313 89
all 11314
imp 11315 89
* 1 11312
+ 11317 435
= 17 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
imp 11325 89
imp 11309 11326
imp 11327 89
imp 11328 89
imp 247 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
= 633 11202
imp 11338 89
all 11339
imp 11340 89
+ 11207 127
= 17 11342
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 11341 11347
imp 11348 89
imp 11349 89
imp 11199 11350
imp 11351 89
imp 11352 89
imp 247 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 1190
imp 11362 89
imp 11363 89
imp 11337 11364
imp 11365 89
imp 11366 89
imp 11302 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11300 11381
imp 11382 89
imp 11296 11383
imp 11384 89
imp 1096 11385
imp 999 11386
imp 10880 11387
imp 6126 11388
imp 10856 11389
all 11390
all 11391
all 11392
all 11393
= 1033 1120
+ 5961 1
= 11396 583
imp 11397 89
all 11398
imp 11399 89
imp 11400 1102
= 1104 2506
imp 11402 89
all 11403
imp 11404 89
= 1109 2811
s 10033
= 169 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 286
all 11412
all 11413
s 10041
* 11415 5
s 11416
= 902 11417
imp 11418 89
all 11419
imp 11420 89
* 1 11417
+ 11422 435
= 17 11423
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 11421 11428
imp 11429 89
imp 11430 89
imp 11414 11431
imp 11432 89
imp 11433 89
imp 247 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
all 11440
imp 11441 89
imp 11442 1193
imp 11443 89
imp 11444 89
imp 11406 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
imp 11405 11459
imp 11460 89
imp 11401 11461
imp 11462 89
imp 1096 11463
imp 999 11464
imp 1094 11465
imp 6290 11466
imp 11395 11467
all 11468
all 11469
all 11470
all 11471
all 11472
spec 1225 938 2361
spec 11473 844 11474
spec 11394 892 11475
spec 11290 634 11476
spec 11179 10704 11477
spec 11043 973 11478
spec 10916 10701 11479
= 10789 1
+ 844 435
s 11482
+ 938 583
s 11484
= 11485 193
refl 11483
law 11487
subst 11486 11482 590 2361 11488
+ 435 583
+ 51 11490
+ 51 11491
= 1 11485
= 11485 1
+ 11491 51
+ 583 590
+ 51 11496
+ 11497 51
= 11498 1
+ 11490 51
+ 51 11500
+ 11496 51
+ 51 11502
= 11503 302
= 11502 1
+ 51 583
+ 435 11506
spec 5594 583 5600
+ 435 5534
+ 590 51
+ 583 11510
= 11511 1104
+ 1 590
= 2369 11513
spec 15 583 2361
spec 11514 51 11515
refl 11509
law 11517
subst 11512 5534 11506 11516 11518
+ 11496 1
+ 583 2369
= 11520 11521
+ 590 5
+ 11523 1
= 11524 5595
all 11525
spec 23 435 2361
spec 11526 583 11527
spec 11522 51 11528
subst 11505 11509 11507 11519 11529
subst 11505 11507 11491 11508 11530
refl 11501
law 11532
subst 11504 11500 11491 11531 11533
+ 11497 1
+ 51 11520
= 11535 11536
+ 51 5
+ 11538 1
+ 51 8
= 11539 11540
all 11541
spec 23 51 2361
spec 11542 11490 11543
spec 11537 51 11544
subst 11499 11501 11492 11534 11545
s 11491
= 1 11498
+ 11491 0
s 11549
+ 11497 0
s 11551
= 11552 193
add0 11491
law 11554
refl 11550
law 11556
subst 11553 11549 11491 11555 11557
addS 11491 0
law 11559
subst 11499 11550 11547 11558 11560
refl 11495
law 11562
subst 11548 11495 11547 11561 11563
= 11484 1
+ 11506 435
+ 51 590
+ 11567 583
= 11568 1
+ 51 8189
+ 51 10638
= 11571 302
spec 11514 435 11515
refl 11570
law 11574
subst 11572 8189 11490 11573 11575
+ 11567 1
+ 51 2369
= 11577 11578
spec 11542 583 11543
spec 11579 435 11580
subst 11569 11570 11491 11576 11581
= 11484 5537
= 938 1
= 1 11510
= 11510 1
+ 583 0
s 11587
s 4572
= 11589 193
add0 583
law 11591
refl 11588
law 11593
subst 11590 11587 583 11592 11594
addS 583 0
law 11596
subst 11586 11588 844 11595 11597
refl 5534
law 11599
subst 11585 5534 844 11598 11600
subst 11584 5534 11506 11516 11601
refl 11482
law 11603
subst 11583 844 11506 11602 11604
subst 11565 11566 11491 11582 11605
subst 11486 11482 11491 11606 11488
subst 11494 11547 11495 11564 11607
subst 11494 11495 11492 11546 11608
subst 11493 11483 11492 11609 11488
+ 11506 5520
+ 11567 11506
= 11612 1
+ 583 5520
+ 51 11614
+ 590 11506
+ 51 11616
= 11617 302
= 11616 1
+ 590 302
= 11620 11578
+ 761 8
+ 5 2491
= 11622 11623
all 11624
spec 34 583 2361
spec 11625 51 11626
spec 11621 435 11627
subst 11619 11570 11491 11576 11628
refl 11615
law 11630
subst 11618 11614 11491 11629 11631
spec 11579 5520 11580
subst 11613 11615 11492 11632 11633
+ 11506 634
+ 11567 844
= 11636 11577
= 844 1
= 1 5534
= 5534 1
+ 435 0
s 11641
= 11588 193
add0 435
law 11644
refl 11642
law 11646
subst 11643 11641 435 11645 11647
addS 435 0
law 11649
subst 11640 11642 634 11648 11650
refl 5532
law 11652
subst 11639 5532 634 11651 11653
subst 11638 5532 5520 5540 11654
refl 11635
law 11656
subst 11637 634 5520 11655 11657
+ 1 844
= 10789 11659
refl 10787
law 11661
subst 11660 844 11506 11602 11662
subst 11481 11635 11611 11658 11663
subst 11481 11611 11492 11634 11664
subst 11481 11492 11483 11610 11665
subst 11481 11483 938 11489 11666
mp 10788 11480 11667
= 736 1478
imp 11669 89
all 11670
imp 11671 89
+ 1483 112
= 17 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 11672 11678
imp 11679 89
imp 11680 89
imp 1475 11681
imp 11682 89
imp 11683 89
imp 247 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
* 1476 112
s 11693
+ 11694 1
= 11695 1660
imp 11696 89
all 11697
imp 11698 89
+ 1665 11693
= 17 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
imp 11707 89
imp 1657 11708
imp 11709 89
imp 11710 89
imp 247 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11692 11719
spec 884 590 2361
spec 11720 17 11721
mp 1796 11722 2361
mp 10786 11668 11723
* 1511 112
s 11725
+ 11726 1
= 11727 1589
imp 11728 89
all 11729
imp 11730 89
+ 1594 11725
= 17 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11731 11737
imp 11738 89
imp 11739 89
imp 1586 11740
imp 11741 89
imp 11742 89
imp 247 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 7533 11751
spec 884 583 2361
spec 11752 5 11753
mp 1820 11754 2361
mp 10759 11724 11755
* 1043 112
s 11757
+ 11758 1
= 11759 1923
imp 11760 89
all 11761
imp 11762 89
+ 1928 11757
= 17 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 11763 11769
imp 11770 89
imp 11771 89
imp 1920 11772
imp 11773 89
imp 11774 89
imp 247 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 7507 11783
spec 884 435 2361
spec 11784 1 11785
mp 2358 11786 2361
mp 10732 11756 11787
* 10704 973
* 11789 1686
= 11790 1
* 5 10701
* 11792 127
* 844 11793
* 973 1
* 11795 112
* 634 11796
+ 11794 11797
* 17 973
* 11799 435
* 938 11800
* 10704 5
* 11802 127
* 844 11803
+ 11801 11804
= 11805 1
* 844 17
* 634 17
+ 11807 11808
* 938 112
* 844 112
+ 11810 11811
* 193 112
= 11812 11813
= 1 761
= 1 11484
subst 11816 11482 590 2361 11604
refl 590
law 11818
subst 11815 590 11482 11817 11819
= 11812 1
+ 9665 9688
+ 17 11822
+ 17 11823
* 11483 17
* 11485 112
= 1 11826
= 11826 1
* 11492 17
+ 51 11497
* 11830 112
= 11831 1
* 51 17
* 11491 17
+ 11833 11834
* 51 112
* 11497 112
+ 11836 11837
= 11838 1
+ 17 11834
+ 112 11837
= 11841 113
= 11837 1
* 11490 17
+ 11833 11844
* 11496 112
+ 11836 11846
= 11847 1
+ 17 11844
+ 112 11846
= 11850 113
= 11846 1
+ 3384 3398
+ 9676 10379
= 11854 1
+ 9665 3398
* 112 583
+ 11857 10379
+ 11857 1
= 11858 11859
refl 11856
law 11861
subst 11860 3398 9688 10384 11862
+ 1 10379
= 11854 11864
refl 11853
law 11866
subst 11865 3384 9665 9682 11867
subst 11855 11856 11822 11863 11868
* 11496 1
+ 9653 9652
= 11870 11871
* 11523 1
+ 9652 59
= 11873 11874
all 11875
spec 80 435 2361
spec 11876 583 11877
spec 11872 17 11878
subst 11852 11853 11822 11869 11879
refl 11849
law 11881
subst 11851 11844 11822 11880 11882
+ 1 11846
= 11847 11884
spec 56 17 2361
refl 11845
law 11887
subst 11885 11833 17 11886 11888
subst 11848 11849 11823 11883 11889
* 11497 1
+ 55 11870
= 11891 11892
* 11538 1
+ 55 59
= 11894 11895
all 11896
spec 80 51 2361
spec 11897 11490 11898
spec 11893 17 11899
subst 11843 11845 11823 11890 11900
refl 11840
law 11902
subst 11842 11834 11823 11901 11903
+ 1 11837
= 11838 11905
refl 11835
law 11907
subst 11906 11833 17 11886 11908
subst 11839 11840 11824 11904 11909
* 11830 1
+ 55 11891
= 11911 11912
spec 11897 11491 11898
spec 11913 17 11914
subst 11832 11835 11824 11910 11915
= 11826 9701
refl 11825
law 11918
subst 11917 11483 11492 11609 11919
subst 11828 11829 11824 11916 11920
subst 11827 11825 11824 11921 11919
+ 17 9688
+ 17 9665
+ 11923 11924
* 112 590
+ 112 11926
+ 112 11857
+ 11927 11928
= 11929 1
+ 9688 11924
+ 17 11931
+ 11926 11928
+ 112 11933
= 11934 113
= 11933 1
+ 9688 9665
+ 17 11937
+ 11926 11857
+ 112 11939
= 11940 113
+ 11926 1
+ 1 11926
= 11942 11943
spec 15 9688 2361
spec 11944 9665 11945
refl 11938
law 11947
subst 11941 11937 11822 11946 11948
+ 11926 113
+ 112 11942
= 11950 11951
* 127 761
+ 11953 8
+ 11953 1
+ 5 11955
= 11954 11956
all 11957
spec 34 9688 2361
spec 11958 17 11959
spec 11952 9665 11960
subst 11936 11938 11823 11949 11961
refl 11932
law 11963
subst 11935 11931 11823 11962 11964
+ 11927 1
= 11966 11951
spec 5549 9688 5550
spec 11967 11924 11968
subst 11930 11932 11824 11965 11969
+ 11923 11808
+ 11927 11811
= 11972 11966
= 11811 1
* 5520 17
* 11506 112
= 11976 1
+ 11833 3384
+ 11836 9676
= 11979 1
+ 17 3384
+ 112 9676
= 11982 113
refl 11981
law 11984
subst 11983 3384 9665 9682 11985
+ 1 9676
= 11979 11987
refl 11978
law 11989
subst 11988 11833 17 11886 11990
subst 11980 11981 11924 11986 11991
* 11506 1
+ 55 9653
= 11993 11994
spec 11897 435 11898
spec 11995 17 11996
subst 11977 11978 11924 11992 11997
= 11811 9701
refl 11808
law 12000
subst 11999 634 5520 11655 12001
subst 11974 11975 11924 11998 12002
refl 11971
law 12004
subst 11973 11808 11924 12003 12005
+ 1 11811
= 11812 12007
= 11810 1
* 11506 17
* 11567 112
= 12011 1
+ 11833 3398
+ 11836 10379
= 12014 1
+ 17 3398
+ 112 10379
= 12017 113
refl 12016
law 12019
subst 12018 3398 9688 10384 12020
= 12014 11864
refl 12013
law 12023
subst 12022 11833 17 11886 12024
subst 12015 12016 11923 12021 12025
* 11567 1
+ 55 9652
= 12027 12028
spec 11897 583 11898
spec 12029 17 12030
subst 12012 12013 11923 12026 12031
= 11810 9701
refl 11807
law 12034
subst 12033 844 11506 11602 12035
subst 12009 12010 11923 12032 12036
refl 11809
law 12038
subst 12008 11807 11923 12037 12039
subst 11821 11971 11925 12006 12040
subst 11821 11925 11824 11970 12041
subst 11821 11824 11825 11922 12042
subst 11814 11482 590 11820 12043
* 938 1
+ 12045 11804
= 12046 11812
= 1 11800
+ 583 634
= 12049 590
imp 7572 1102
imp 2936 9467
imp 12052 89
imp 12053 89
imp 7578 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 7577 12068
imp 12069 89
imp 12051 12070
imp 12071 89
+ 590 844
= 12073 761
* 70 435
= 12075 112
imp 10841 12076
imp 1796 12077
imp 2899 12078
imp 12074 12079
imp 9777 12080
+ 761 938
= 12082 794
= 2141 127
imp 10969 12084
imp 4073 12085
imp 9843 12086
imp 12083 12087
imp 9818 12088
all 12089
+ 794 903
= 12091 894
imp 11069 5741
imp 1184 12093
imp 1147 12094
imp 12092 12095
imp 9891 12096
all 12097
all 12098
imp 999 1186
imp 2423 12100
imp 2936 12101
imp 7578 12102
imp 9964 12103
all 12104
all 12105
all 12106
imp 9976 1102
imp 3061 1190
imp 12109 89
imp 12110 89
imp 3250 12111
imp 12112 89
imp 12113 89
imp 9983 12114
imp 12115 89
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
imp 9982 12128
imp 12129 89
imp 12108 12130
imp 12131 89
imp 2533 1443
imp 2692 12133
imp 7633 12134
imp 12132 12135
all 12136
all 12137
all 12138
all 12139
= 10022 583
imp 12141 89
all 12142
imp 12143 89
imp 12144 1102
= 1104 1148
imp 12146 89
all 12147
imp 12148 89
= 1109 2657
imp 10068 1193
imp 12151 89
imp 12152 89
imp 12150 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12149 12167
imp 12168 89
imp 12145 12169
imp 12170 89
= 1033 1119
imp 2802 1444
imp 12172 12173
imp 12171 12174
all 12175
all 12176
all 12177
all 12178
all 12179
spec 1453 590 2361
spec 12180 583 12181
spec 12140 127 12182
spec 12107 634 12183
spec 12099 17 12184
spec 12090 5 12185
spec 12081 10701 12186
mp 12072 12187 2361
= 12073 1
subst 11816 11482 11491 11606 11604
= 12073 2369
refl 12049
law 12192
subst 12191 634 5520 11655 12193
subst 12189 11614 11491 11629 12194
subst 12189 11491 11482 12190 12195
subst 12189 11482 590 2361 12196
mp 12050 12188 12197
mp 1796 12198 2361
mp 1820 12199 2361
mp 10732 12200 11787
refl 11793
law 12202
subst 12048 11793 17 12201 12203
* 844 1
+ 11810 12205
= 12206 11812
= 1 11803
= 11482 590
imp 8654 5701
imp 8681 5745
imp 12211 89
imp 12212 89
imp 2936 12213
imp 12214 89
imp 12215 89
imp 8657 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 2613 12230
imp 12231 89
imp 12210 12232
imp 12233 89
= 2644 903
imp 12235 89
all 12236
imp 12237 89
imp 12238 1102
= 10855 1156
imp 10880 1190
imp 12241 89
imp 12242 89
imp 2692 12243
imp 12244 89
imp 12245 89
imp 12240 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
imp 2904 12260
imp 12261 89
imp 12239 12262
imp 12263 89
= 11484 761
* 10842 127
= 12266 112
imp 7507 12267
imp 10786 12268
imp 2899 12269
imp 12265 12270
imp 12264 12271
= 2766 1043
imp 12273 89
all 12274
imp 12275 89
imp 12276 9746
= 10981 1119
imp 11006 9753
imp 12279 89
imp 12280 89
imp 2802 12281
imp 12282 89
imp 12283 89
imp 12278 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 2648 12298
imp 12299 89
imp 12277 12300
imp 12301 89
+ 903 590
= 12303 794
= 1539 127
imp 7533 12305
imp 6150 12306
imp 9843 12307
imp 12304 12308
imp 12302 12309
all 12310
= 2989 1511
imp 12312 89
all 12313
imp 12314 89
imp 12315 9782
= 11081 1148
imp 11141 9794
imp 12318 89
imp 12319 89
imp 3025 12320
imp 12321 89
imp 12322 89
imp 12317 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 2770 12337
imp 12338 89
imp 12316 12339
imp 12340 89
+ 1043 761
= 12342 894
imp 11692 2142
imp 7062 12344
imp 1147 12345
imp 12343 12346
imp 12341 12347
all 12348
all 12349
= 3103 1476
imp 12351 89
all 12352
imp 12353 89
imp 12354 9855
= 11191 1111
imp 11251 9867
imp 12357 89
imp 12358 89
imp 3139 12359
imp 12360 89
imp 12361 89
imp 12356 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 2993 12376
imp 12377 89
imp 12355 12378
imp 12379 89
imp 999 5741
imp 8681 12381
imp 2936 12382
imp 8657 12383
imp 12380 12384
all 12385
all 12386
all 12387
= 3216 1157
imp 12389 89
all 12390
imp 12391 89
imp 12392 1102
= 11301 2498
imp 3250 11364
imp 12395 89
imp 12396 89
imp 12394 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 3107 12411
imp 12412 89
imp 12393 12413
imp 12414 89
imp 10880 1443
imp 2692 12416
imp 12240 12417
imp 12415 12418
all 12419
all 12420
all 12421
all 12422
spec 12180 844 12181
spec 12423 112 12424
spec 12388 435 12425
spec 12350 17 12426
spec 12311 973 12427
spec 12272 1 12428
mp 12234 12429 2361
mp 12209 12430 2361
mp 1796 12431 2361
mp 10759 12432 11755
mp 2358 12433 2361
refl 11796
law 12435
subst 12208 11796 17 12434 12436
subst 12207 17 11796 12437 12039
subst 12047 17 11793 12204 12438
subst 11806 11809 10704 12044 12439
* 5 112
* 1 12441
* 112 435
* 5 12443
* 1 12444
* 435 583
* 112 12446
* 5 12447
* 1 12448
* 5 11857
* 1 12450
* 5 127
* 1 12452
* 127 435
* 5 12454
* 1 12455
* 127 12446
* 5 12457
* 1 12458
* 127 583
* 5 12460
* 1 12461
+ 12459 12462
+ 12456 12463
+ 12453 12464
+ 12451 12465
+ 12449 12466
+ 12445 12467
+ 12442 12468
= 1 11805
+ 12449 12451
+ 12445 12471
+ 12442 12472
+ 12465 12473
* 17 12446
* 5 12475
* 583 590
* 435 12477
* 17 12478
* 5 12479
* 435 590
* 17 12481
* 5 12482
+ 12480 12483
+ 12476 12484
+ 9666 12485
* 17 127
* 5 12487
* 17 12460
* 5 12489
* 127 12477
* 17 12491
* 5 12492
* 127 590
* 17 12494
* 5 12495
+ 12493 12496
+ 12490 12497
+ 12488 12498
+ 12486 12499
= 12500 1
+ 12451 12464
+ 12449 12502
+ 12445 12503
+ 12442 12504
+ 12453 12505
+ 12496 12485
+ 12493 12507
+ 12490 12508
+ 12488 12509
+ 9666 12510
= 12511 1
+ 12453 12504
+ 12442 12513
+ 9666 12509
+ 12488 12515
+ 12488 1
= 12516 12517
= 12515 1
+ 12453 12503
+ 12445 12520
+ 9666 12508
+ 12490 12522
+ 12490 1
= 12523 12524
= 12522 1
+ 12453 12502
+ 12449 12527
+ 9666 12507
+ 12493 12529
+ 12493 1
= 12530 12531
+ 12496 1
+ 9666 12533
+ 9666 1
+ 12496 12535
= 12534 12536
* 17 11857
+ 12538 8
+ 12538 1
+ 5 12540
= 12539 12541
all 12542
spec 34 12453 2361
spec 12543 12451 12544
spec 12537 12464 12545
refl 12528
law 12547
subst 12532 12527 12466 12546 12548
+ 9666 12531
+ 12493 12535
= 12550 12551
spec 12543 12449 12544
spec 12552 12502 12553
subst 12526 12528 12467 12549 12554
refl 12521
law 12556
subst 12525 12520 12467 12555 12557
+ 9666 12524
+ 12490 12535
= 12559 12560
spec 12543 12445 12544
spec 12561 12503 12562
subst 12519 12521 12468 12558 12563
refl 12514
law 12565
subst 12518 12513 12468 12564 12566
+ 9666 12517
+ 12488 12535
= 12568 12569
spec 12543 12442 12544
spec 12570 12504 12571
subst 12512 12514 12469 12567 12572
+ 12464 12473
+ 12453 12574
+ 12485 12499
+ 9666 12576
= 12577 12535
= 12576 1
+ 12451 12463
+ 12449 12580
+ 12445 12581
+ 12442 12582
+ 12456 12583
+ 12496 12484
+ 12493 12585
+ 12490 12586
+ 12488 12587
+ 12476 12588
= 12589 1
+ 12456 12582
+ 12442 12591
+ 12476 12587
+ 12488 12593
= 12594 12517
= 12593 1
+ 12456 12581
+ 12445 12597
+ 12476 12586
+ 12490 12599
= 12600 12524
= 12599 1
+ 12456 12580
+ 12449 12603
+ 12476 12585
+ 12493 12605
= 12606 12531
+ 12476 12533
+ 12476 1
+ 12496 12609
= 12608 12610
* 112 12477
* 17 12612
+ 12613 8
+ 12613 1
+ 5 12615
= 12614 12616
all 12617
spec 34 12456 2361
spec 12618 12451 12619
spec 12611 12463 12620
refl 12604
law 12622
subst 12607 12603 12502 12621 12623
+ 12476 12531
+ 12493 12609
= 12625 12626
spec 12618 12449 12619
spec 12627 12580 12628
subst 12602 12604 12503 12624 12629
refl 12598
law 12631
subst 12601 12597 12503 12630 12632
+ 12476 12524
+ 12490 12609
= 12634 12635
spec 12618 12445 12619
spec 12636 12581 12637
subst 12596 12598 12504 12633 12638
refl 12592
law 12640
subst 12595 12591 12504 12639 12641
+ 12476 12517
+ 12488 12609
= 12643 12644
spec 12618 12442 12619
spec 12645 12582 12646
subst 12590 12592 12505 12642 12647
+ 12463 12473
+ 12456 12649
+ 12484 12499
+ 12476 12651
= 12652 12609
= 12651 1
+ 12451 12462
+ 12449 12655
+ 12445 12656
+ 12442 12657
+ 12459 12658
+ 12496 12483
+ 12493 12660
+ 12490 12661
+ 12488 12662
+ 12480 12663
= 12664 1
+ 12459 12657
+ 12442 12666
+ 12480 12662
+ 12488 12668
= 12669 12517
= 12668 1
+ 12459 12656
+ 12445 12672
+ 12480 12661
+ 12490 12674
= 12675 12524
= 12674 1
+ 12459 12655
+ 12449 12678
+ 12480 12660
+ 12493 12680
= 12681 12531
+ 12480 12533
+ 12480 1
+ 12496 12684
= 12683 12685
* 590 761
* 583 12687
* 112 12688
* 17 12689
+ 12690 8
+ 12690 1
+ 5 12692
= 12691 12693
all 12694
spec 34 12459 2361
spec 12695 12451 12696
spec 12686 12462 12697
refl 12679
law 12699
subst 12682 12678 12580 12698 12700
+ 12480 12531
+ 12493 12684
= 12702 12703
spec 12695 12449 12696
spec 12704 12655 12705
subst 12677 12679 12581 12701 12706
refl 12673
law 12708
subst 12676 12672 12581 12707 12709
+ 12480 12524
+ 12490 12684
= 12711 12712
spec 12695 12445 12696
spec 12713 12656 12714
subst 12671 12673 12582 12710 12715
refl 12667
law 12717
subst 12670 12666 12582 12716 12718
+ 12480 12517
+ 12488 12684
= 12720 12721
spec 12695 12442 12696
spec 12722 12657 12723
subst 12665 12667 12583 12719 12724
+ 12462 12473
+ 12459 12726
+ 12483 12499
+ 12480 12728
= 12729 12684
= 12728 1
+ 12462 12472
+ 12442 12732
+ 12483 12498
+ 12488 12734
= 12735 12517
= 12734 1
+ 12462 12471
+ 12445 12738
+ 12483 12497
+ 12490 12740
= 12741 12524
= 12740 1
+ 12462 12451
+ 12449 12744
+ 12483 12496
+ 12493 12746
= 12747 12531
+ 12483 1
+ 1 12483
= 12749 12750
spec 15 12462 2361
spec 12751 12451 12752
refl 12745
law 12754
subst 12748 12744 12655 12753 12755
+ 12483 12531
+ 12493 12749
= 12757 12758
* 583 761
* 112 12760
* 17 12761
+ 12762 8
+ 12762 1
+ 5 12764
= 12763 12765
all 12766
spec 34 12462 2361
spec 12767 12449 12768
spec 12759 12451 12769
subst 12743 12745 12656 12756 12770
refl 12739
law 12772
subst 12742 12738 12656 12771 12773
+ 12483 12524
+ 12490 12749
= 12775 12776
spec 12767 12445 12768
spec 12777 12471 12778
subst 12737 12739 12657 12774 12779
refl 12733
law 12781
subst 12736 12732 12657 12780 12782
+ 12483 12517
+ 12488 12749
= 12784 12785
spec 12767 12442 12768
spec 12786 12472 12787
subst 12731 12733 12658 12783 12788
refl 12727
law 12790
subst 12730 12726 12658 12789 12791
+ 12484 1
+ 12480 12749
= 12793 12794
+ 12690 5
+ 12796 1
= 12797 12691
all 12798
spec 23 12459 2361
spec 12799 12462 12800
spec 12795 12473 12801
subst 12654 12727 12659 12792 12802
subst 12654 12659 12583 12725 12803
refl 12650
law 12805
subst 12653 12649 12583 12804 12806
+ 12485 1
+ 12476 12793
= 12808 12809
+ 12613 5
+ 12811 1
= 12812 12614
all 12813
spec 23 12456 2361
spec 12814 12463 12815
spec 12810 12473 12816
subst 12579 12650 12584 12807 12817
subst 12579 12584 12505 12648 12818
refl 12575
law 12820
subst 12578 12574 12505 12819 12821
+ 12486 1
+ 9666 12808
= 12823 12824
+ 12538 5
+ 12826 1
= 12827 12539
all 12828
spec 23 12453 2361
spec 12829 12464 12830
spec 12825 12473 12831
subst 12501 12575 12506 12822 12832
subst 12501 12506 12469 12573 12833
+ 12465 11797
+ 12486 11804
= 12836 12823
= 11804 1
+ 12442 12451
* 5520 12839
+ 12488 12496
* 11506 12841
= 12842 1
+ 12445 12449
+ 12839 12844
+ 12490 12493
+ 12841 12846
= 12847 1
+ 12451 12844
+ 12442 12849
+ 12496 12846
+ 12488 12851
= 12852 12517
= 12851 1
+ 12451 12449
+ 12445 12855
+ 12496 12493
+ 12490 12857
= 12858 12524
+ 1 12496
= 12533 12860
spec 15 12451 2361
spec 12861 12449 12862
refl 12856
law 12864
subst 12859 12855 12471 12863 12865
+ 12496 12524
+ 12490 12533
= 12867 12868
* 435 761
* 112 12870
* 17 12871
+ 12872 8
+ 12872 1
+ 5 12874
= 12873 12875
all 12876
spec 34 12451 2361
spec 12877 12445 12878
spec 12869 12449 12879
subst 12854 12856 12472 12866 12880
refl 12850
law 12882
subst 12853 12849 12472 12881 12883
+ 12841 1
+ 12488 12533
= 12885 12886
* 17 12443
+ 12888 5
+ 12889 1
+ 12888 8
= 12890 12891
all 12892
spec 23 12442 2361
spec 12893 12451 12894
spec 12887 12844 12895
subst 12848 12850 12473 12884 12896
* 51 12839
* 435 12839
+ 12898 12899
* 51 12841
* 583 12841
+ 12901 12902
= 12903 1
+ 12839 12899
+ 12841 12902
= 12906 12885
= 12902 1
* 435 12442
* 435 12451
+ 12909 12910
* 583 12488
* 583 12496
+ 12912 12913
= 12914 1
+ 12445 12910
+ 12490 12913
= 12917 12524
= 12913 1
* 435 12450
* 1 12920
* 583 12495
* 5 12922
= 12923 59
= 12922 1
* 435 11857
* 5 12926
* 583 12494
* 17 12928
= 12929 70
= 12928 1
* 12443 583
* 12460 1
* 127 9653
= 12933 12934
* 3386 1
* 435 59
= 12936 12937
all 12938
spec 86 112 2361
spec 12939 435 12940
spec 12935 583 12941
* 435 112
* 12943 583
* 583 127
* 12945 590
= 12946 10368
spec 9680 112 9681
refl 12944
law 12949
subst 12947 12943 12443 12948 12950
= 1 12946
* 12945 1
* 583 7545
= 12953 12954
spec 9715 112 9716
spec 12955 583 12956
subst 12952 12944 12926 12957 12950
subst 12931 12944 12932 12951 12958
subst 12931 12932 12447 12942 12959
refl 12927
law 12961
subst 12930 12926 12447 12960 12962
* 9686 11857
spec 9691 11857 9697
* 3386 11857
* 3398 12494
* 1 12494
= 12967 12968
refl 12966
law 12970
subst 12969 3386 9686 9703 12971
= 1 12967
spec 9710 11857 9717
subst 12973 12966 12920 12974 12971
subst 12925 12966 12964 12972 12975
subst 12925 12964 12927 12965 12976
subst 12925 12927 12448 12963 12977
refl 12921
law 12979
subst 12924 12920 12448 12978 12980
* 1 435
* 12982 12450
* 10388 1
* 5 9653
= 12984 12985
spec 86 1 2361
spec 85 435 12987
spec 12986 12450 12988
* 435 1
* 12990 12450
* 10396 12495
* 1 12495
= 12992 12993
spec 9680 1 9681
refl 12991
law 12996
subst 12994 12990 12982 12995 12997
= 1 12992
* 10396 1
* 583 59
= 13000 13001
spec 9715 1 9716
spec 13002 12450 13003
subst 12999 12991 12910 13004 12997
subst 12919 12991 12983 12998 13005
subst 12919 12983 12921 12989 13006
subst 12919 12921 12449 12981 13007
refl 12916
law 13009
subst 12918 12910 12449 13008 13010
+ 1 12913
= 12914 13012
= 12912 1
* 435 12441
* 1 13015
* 583 12487
* 5 13017
= 13018 59
= 13017 1
* 5 12943
* 17 12945
= 13022 70
refl 13021
law 13024
subst 13023 12943 12443 12948 13025
* 9686 112
spec 9691 112 9697
* 3386 112
* 3398 127
* 1 127
= 13030 13031
refl 13029
law 13033
subst 13032 3386 9686 9703 13034
= 1 13030
spec 9710 112 9717
subst 13036 13029 13015 13037 13034
subst 13020 13029 13027 13035 13038
subst 13020 13027 13021 13028 13039
subst 13020 13021 12444 13026 13040
refl 13016
law 13042
subst 13019 13015 12444 13041 13043
* 12982 12441
spec 12986 12441 12988
* 12990 12441
* 10396 12487
* 1 12487
= 13048 13049
refl 13047
law 13051
subst 13050 12990 12982 12995 13052
= 1 13048
spec 13002 12441 13003
subst 13054 13047 12909 13055 13052
subst 13014 13047 13045 13053 13056
subst 13014 13045 13016 13046 13057
subst 13014 13016 12445 13044 13058
refl 12911
law 13060
subst 13013 12909 12445 13059 13061
subst 12915 12916 12844 13011 13062
* 583 12517
+ 12912 9653
= 13064 13065
* 590 8
+ 9711 9652
= 13067 13068
all 13069
spec 74 435 2361
spec 13070 12442 13071
spec 13066 12451 13072
subst 12908 12911 12844 13063 13073
refl 12905
law 13075
subst 12907 12899 12844 13074 13076
+ 1 12902
= 12903 13078
= 12901 1
* 51 12442
* 51 12451
+ 13081 13082
* 51 12488
* 51 12496
+ 13084 13085
= 13086 1
+ 12442 13082
+ 12488 13085
= 13089 12517
spec 56 12451 2361
refl 13088
law 13092
subst 13090 13082 12451 13091 13093
+ 1 13085
= 13086 13095
spec 56 12442 2361
refl 13083
law 13098
subst 13096 13081 12442 13097 13099
subst 13087 13088 12839 13094 13100
* 51 12517
+ 13084 55
= 13102 13103
* 51 8
+ 233 55
= 13105 13106
all 13107
spec 74 51 2361
spec 13108 12442 13109
spec 13104 12451 13110
subst 13080 13083 12839 13101 13111
refl 12900
law 13113
subst 13079 12898 12839 13112 13114
subst 12904 12905 12845 13077 13115
spec 11995 12839 11996
subst 12843 12900 12845 13116 13117
subst 12843 12845 12473 12897 13118
* 5520 11796
* 11506 11803
= 13121 11993
= 11803 1
* 1 10388
+ 64 13124
* 13125 112
* 5 10390
+ 9670 13127
* 13128 127
= 13129 1
* 64 112
* 13124 112
+ 13131 13132
* 9670 127
* 13127 127
+ 13134 13135
= 13136 1
+ 12442 13132
+ 12488 13135
= 13139 12517
= 13135 1
* 10388 112
* 1 13142
* 10390 127
* 5 13144
= 13145 59
= 13144 1
* 5 9676
* 590 127
* 17 13149
= 13150 70
spec 10382 112 10383
refl 13148
law 13153
subst 13151 9676 11857 13152 13154
spec 10393 112 10394
subst 13147 13148 12450 13155 13156
refl 13143
law 13158
subst 13146 13142 12450 13157 13159
* 13127 1
* 5 10391
= 13161 13162
spec 85 10388 12987
spec 13163 112 13164
subst 13141 13143 12451 13160 13165
refl 13138
law 13167
subst 13140 13132 12451 13166 13168
+ 1 13135
= 13136 13170
* 9670 1
* 5 70
= 13172 13173
spec 85 5 12987
spec 13174 112 13175
refl 13133
law 13177
subst 13171 13131 12442 13176 13178
subst 13137 13138 12839 13169 13179
* 13128 1
+ 13172 13161
= 13181 13182
+ 9672 5
* 13184 1
+ 9733 59
= 13185 13186
all 13187
spec 80 64 2361
spec 13188 13124 13189
spec 13183 112 13190
subst 13130 13133 12839 13180 13191
= 11803 13031
= 11802 1
+ 5 10388
* 13195 1
+ 17 10390
* 13197 5
= 13198 1
+ 59 12984
* 10390 5
+ 69 13201
= 13202 1
+ 64 12984
+ 9670 13201
+ 9670 1
= 13205 13206
= 13201 1
* 5 9679
* 5 590
* 17 13210
= 13211 1
* 64 583
spec 13174 583 13175
* 69 590
= 13215 10368
* 1 17
= 70 13217
spec 66 5 2361
spec 13218 1 13219
refl 2141
law 13221
subst 13216 59 64 13220 13222
= 1 13215
spec 9695 1 9696
spec 84 583 13225
subst 13224 2141 13209 13226 13222
subst 13212 2141 13213 13223 13227
subst 13212 13213 13124 13214 13228
* 17 9711
= 13230 70
spec 10382 1 10383
refl 12985
law 13233
subst 13231 9653 9679 13232 13234
spec 10393 1 10394
subst 13208 12985 13209 13235 13236
subst 13208 13209 13124 13229 13237
refl 13204
law 13239
subst 13207 12984 13124 13238 13240
+ 1 13201
= 13202 13242
refl 13200
law 13244
subst 13243 59 64 13220 13245
subst 13203 13204 13125 13241 13246
* 13197 1
+ 70 10391
= 13248 13249
* 135 1
+ 324 59
= 13251 13252
all 13253
spec 80 5 2361
spec 13254 10388 13255
spec 13250 1 13256
subst 13199 13200 13125 13247 13257
= 11802 64
= 10704 1
* 11506 5
* 11567 17
= 13262 1
+ 233 10396
+ 11833 10398
= 13265 1
+ 5 10396
+ 17 10398
= 13268 25
refl 13267
law 13270
subst 13269 10396 10388 10401 13271
+ 1 10398
= 13265 13273
spec 56 5 2361
refl 13264
law 13276
subst 13274 233 5 13275 13277
subst 13266 13267 13195 13272 13278
spec 12029 5 12030
subst 13263 13264 13195 13279 13280
= 10704 13217
refl 973
law 13283
subst 13282 844 11506 11602 13284
subst 13260 13261 13195 13281 13285
refl 11795
law 13287
subst 13259 973 13195 13286 13288
subst 13194 13196 13125 13258 13289
subst 13193 11795 13125 13290 12436
subst 13123 13126 12839 13192 13291
refl 13120
law 13293
subst 13122 11796 12839 13292 13294
* 1 11803
= 11804 13296
refl 11797
law 13298
subst 13297 634 5520 11655 13299
subst 12838 13120 12840 13295 13300
subst 12838 12840 12473 13119 13301
refl 12835
law 13303
subst 12837 11797 12473 13302 13304
+ 1 11804
= 11805 13306
= 11801 1
+ 12453 12456
* 11506 13309
+ 9666 12476
* 11567 13311
= 13312 1
+ 13309 12463
+ 13311 1
+ 9666 12609
= 13315 13316
spec 12829 12456 12830
spec 13317 12463 13318
* 51 13309
* 583 13309
+ 13320 13321
* 51 13311
* 590 13311
+ 13323 13324
= 13325 1
+ 13309 13321
+ 13311 13324
= 13328 13315
= 13324 1
+ 12462 12459
spec 12751 12459 12752
* 583 12453
* 583 12456
+ 13333 13334
* 590 9666
* 590 12476
+ 13336 13337
= 13338 1
+ 12462 13334
+ 12483 13337
= 13341 12749
= 13337 1
* 583 12455
* 1 13344
* 590 12475
* 5 13346
= 13347 59
= 13346 1
* 583 12454
* 5 13350
* 590 12446
* 17 13352
= 13353 70
= 13352 1
* 583 435
* 127 13356
* 590 583
* 435 13358
= 13359 12990
spec 10382 435 10383
refl 13357
law 13362
subst 13360 13356 12446 13361 13363
* 12460 435
* 12481 1
* 435 9652
= 13366 13367
all 13002
spec 86 127 2361
spec 13369 583 13370
spec 13368 435 13371
* 12945 435
* 590 435
* 13374 583
= 13375 9679
spec 10382 127 10383
refl 13373
law 13378
subst 13376 12945 12460 13377 13379
= 1 13375
* 13374 1
* 590 12990
= 13382 13383
spec 10413 127 10414
spec 13384 435 13385
subst 13381 13373 13350 13386 13379
subst 13355 13373 13365 13380 13387
subst 13355 13365 13357 13372 13388
subst 13355 13357 12457 13364 13389
refl 13351
law 13391
subst 13354 13350 12457 13390 13392
* 10388 12454
spec 10393 12454 10394
* 10396 12454
* 10398 12446
* 1 12446
= 13397 13398
refl 13396
law 13400
subst 13399 10396 10388 10401 13401
= 1 13397
spec 10408 12454 10415
subst 13403 13396 13344 13404 13401
subst 13349 13396 13394 13402 13405
subst 13349 13394 13351 13395 13406
subst 13349 13351 12458 13393 13407
refl 13345
law 13409
subst 13348 13344 12458 13408 13410
* 9679 12455
* 13210 1
* 5 9652
= 13413 13414
spec 85 583 12987
spec 13415 12455 13416
* 9653 12455
* 9711 12475
* 1 12475
= 13419 13420
refl 13418
law 13422
subst 13421 9653 9679 13232 13423
= 1 13419
spec 10413 1 10414
spec 9714 12455 13426
subst 13425 13418 13334 13427 13423
subst 13343 13418 13412 13424 13428
subst 13343 13412 13345 13417 13429
subst 13343 13345 12459 13411 13430
refl 13340
law 13432
subst 13342 13334 12459 13431 13433
+ 1 13337
= 13338 13435
= 13336 1
* 583 12452
* 1 13438
* 590 9665
* 5 13440
= 13441 59
= 13440 1
* 5 12945
* 17 13374
= 13445 70
refl 13444
law 13447
subst 13446 12945 12460 13377 13448
* 10388 127
spec 10393 127 10394
* 10396 127
* 10398 435
= 13453 12982
refl 13452
law 13455
subst 13454 10396 10388 10401 13456
= 1 13453
spec 10408 127 10415
subst 13458 13452 13438 13459 13456
subst 13443 13452 13450 13457 13460
subst 13443 13450 13444 13451 13461
subst 13443 13444 12461 13449 13462
refl 13439
law 13464
subst 13442 13438 12461 13463 13465
* 9679 12452
spec 13415 12452 13416
* 9653 12452
* 9711 9665
* 1 9665
= 13470 13471
refl 13469
law 13473
subst 13472 9653 9679 13232 13474
= 1 13470
spec 9714 12452 13426
subst 13476 13469 13333 13477 13474
subst 13437 13469 13467 13475 13478
subst 13437 13467 13439 13468 13479
subst 13437 13439 12462 13466 13480
refl 13335
law 13482
subst 13436 13333 12462 13481 13483
subst 13339 13340 13331 13434 13484
* 590 12535
+ 13336 9652
= 13486 13487
* 761 8
* 761 1
+ 10409 13490
= 13489 13491
all 13492
spec 74 583 2361
spec 13493 12453 13494
spec 13488 12456 13495
subst 13330 13335 13331 13485 13496
subst 13330 13331 12463 13332 13497
refl 13327
law 13499
subst 13329 13321 12463 13498 13500
+ 1 13324
= 13325 13502
= 13323 1
* 51 12453
* 51 12456
+ 13505 13506
* 51 9666
* 51 12476
+ 13508 13509
= 13510 1
+ 12453 13506
+ 9666 13509
= 13513 12535
spec 56 12456 2361
refl 13512
law 13516
subst 13514 13506 12456 13515 13517
+ 1 13509
= 13510 13519
spec 56 12453 2361
refl 13507
law 13522
subst 13520 13505 12453 13521 13523
subst 13511 13512 13309 13518 13524
* 51 12535
+ 13508 55
= 13526 13527
spec 13108 12453 13109
spec 13528 12456 13529
subst 13504 13507 13309 13525 13530
refl 13322
law 13532
subst 13503 13320 13309 13531 13533
subst 13326 13327 13314 13501 13534
spec 12029 13309 12030
subst 13313 13322 13314 13535 13536
subst 13313 13314 12465 13319 13537
* 11506 11793
* 11567 11800
= 13540 12027
= 11800 1
* 1 9686
+ 64 13543
* 13544 127
+ 9670 10364
* 13546 435
= 13547 1
* 64 127
* 13543 127
+ 13549 13550
* 10364 435
+ 9732 13552
= 13553 1
+ 12453 13550
+ 9666 13552
= 13556 12535
= 13552 1
* 9686 127
* 1 13559
* 9688 435
* 5 13561
= 13562 59
= 13561 1
* 5 3349
* 17 13356
= 13566 70
spec 9680 127 9681
refl 13565
law 13569
subst 13567 3349 12454 13568 13570
spec 9691 127 9697
subst 13564 13565 12455 13571 13572
refl 13560
law 13574
subst 13563 13559 12455 13573 13575
* 10364 1
* 5 9689
= 13577 13578
spec 85 9686 12987
spec 13579 127 13580
subst 13558 13560 12456 13576 13581
refl 13555
law 13583
subst 13557 13550 12456 13582 13584
+ 1 13552
= 13553 13586
spec 13174 127 13175
refl 13551
law 13589
subst 13587 13549 12453 13588 13590
subst 13554 13555 13309 13585 13591
* 13546 1
+ 13172 13577
= 13593 13594
spec 13188 13543 13189
spec 13595 127 13596
subst 13548 13551 13309 13592 13597
= 11800 12982
= 11799 1
+ 1 12982
* 5 13601
* 17 13195
= 13603 1
* 5 12982
+ 59 13605
* 17 10388
+ 69 13607
= 13608 1
+ 64 13605
+ 9670 13607
= 13611 13206
= 13607 1
* 64 435
spec 13174 435 13175
= 9657 9679
refl 1539
law 13617
subst 13616 59 64 13220 13618
= 1 9657
spec 84 435 13225
subst 13620 1539 13605 13621 13618
subst 13613 1539 13614 13619 13622
subst 13613 13614 13543 13615 13623
refl 13610
law 13625
subst 13612 13605 13543 13624 13626
+ 1 13607
= 13608 13628
refl 13606
law 13630
subst 13629 59 64 13220 13631
subst 13609 13610 13544 13627 13632
* 112 8
+ 148 324
= 13634 13635
all 13636
spec 74 5 2361
spec 13637 1 13638
spec 72 12982 13639
subst 13604 13606 13544 13633 13640
= 11799 70
= 973 1
* 5520 1
= 13261 1
+ 55 12990
= 13264 1
+ 1 12990
= 13267 8
refl 13648
law 13650
subst 13649 12990 12982 12995 13651
+ 1 10396
= 13264 13653
spec 56 1 2361
refl 13646
law 13656
subst 13654 55 1 13655 13657
subst 13647 13648 13601 13652 13658
spec 11995 1 11996
subst 13645 13646 13601 13659 13660
= 973 64
refl 10701
law 13663
subst 13662 634 5520 11655 13664
subst 13643 13644 13601 13661 13665
refl 11792
law 13667
subst 13642 10701 13601 13666 13668
subst 13600 13602 13544 13641 13669
subst 13599 11792 13544 13670 12203
subst 13542 13545 13309 13598 13671
refl 13539
law 13673
subst 13541 11793 13309 13672 13674
* 1 11800
= 11801 13676
refl 11794
law 13678
subst 13677 844 11506 11602 13679
subst 13308 13539 13310 13675 13680
subst 13308 13310 12465 13538 13681
refl 11798
law 13683
subst 13307 11794 12465 13682 13684
subst 11806 12835 12474 13305 13685
subst 11806 12474 12469 12834 13686
subst 12470 11798 12469 13687 13684
* 5 12446
* 1 13689
+ 13690 13124
+ 13543 13691
+ 64 13692
+ 112 127
* 13693 13694
* 17 12477
* 5 13696
+ 13697 13127
+ 10364 13698
+ 9670 13699
+ 127 435
* 13700 13701
= 13702 1
+ 12442 12453
+ 13704 12504
+ 12488 9666
+ 13706 12509
= 13707 1
+ 13706 1
= 13709 12569
spec 12893 12453 12894
spec 13710 12504 13711
subst 13708 12514 12469 12567 13712
* 64 13694
* 13692 13694
+ 13714 13715
* 9670 13701
* 13699 13701
+ 13717 13718
= 13719 1
+ 13704 13715
+ 13706 13718
= 13722 13709
= 13718 1
+ 12445 12456
+ 13725 12581
+ 12490 12476
+ 13727 12586
= 13728 1
+ 13727 1
= 13730 12635
* 112 12481
* 17 13732
+ 13733 5
+ 13734 1
+ 13733 8
= 13735 13736
all 13737
spec 23 12445 2361
spec 13738 12456 13739
spec 13731 12581 13740
subst 13729 12598 12504 12633 13741
* 13543 13694
* 13691 13694
+ 13743 13744
* 10364 13701
* 13698 13701
+ 13746 13747
= 13748 1
+ 13725 13744
+ 13727 13747
= 13751 13730
= 13747 1
+ 12449 12459
+ 13754 12655
+ 12493 12480
+ 13756 12660
= 13757 1
+ 13756 1
= 13759 12703
* 435 12687
* 112 13761
* 17 13762
+ 13763 5
+ 13764 1
+ 13763 8
= 13765 13766
all 13767
spec 23 12449 2361
spec 13768 12459 13769
spec 13760 12655 13770
subst 13758 12679 12581 12701 13771
* 13690 13694
* 13124 13694
+ 13773 13774
* 13697 13701
* 13127 13701
+ 13776 13777
= 13778 1
+ 13754 13774
+ 13756 13777
= 13781 13759
= 13777 1
* 13124 127
+ 13132 13784
* 13127 435
+ 13135 13786
= 13787 1
+ 12451 13784
+ 12496 13786
= 13790 12533
= 13786 1
* 1 13450
* 10390 435
* 5 13794
= 13795 59
= 13794 1
subst 13797 13444 12461 13449 13451
refl 13793
law 13799
subst 13796 13450 12461 13798 13800
spec 13163 127 13164
subst 13792 13793 12462 13801 13802
refl 13789
law 13804
subst 13791 13784 12462 13803 13805
+ 1 13786
= 13787 13807
refl 13785
law 13809
subst 13808 13132 12451 13166 13810
subst 13788 13789 12655 13806 13811
* 13127 128
+ 13135 13161
= 13813 13814
* 112 761
* 17 13816
* 13817 8
* 13817 5
* 13817 1
+ 13819 13820
= 13818 13821
all 13822
spec 74 13124 2361
spec 13823 112 13824
spec 13815 127 13825
subst 13783 13785 12655 13812 13826
refl 13780
law 13828
subst 13782 13774 12655 13827 13829
+ 1 13777
= 13778 13831
= 13776 1
* 13690 112
* 13690 127
+ 13834 13835
* 13697 127
* 13697 435
+ 13837 13838
= 13839 1
+ 12449 13835
+ 12493 13838
= 13842 12531
= 13838 1
* 13689 127
* 1 13845
* 13696 435
* 5 13847
= 13848 59
= 13847 1
* 12446 127
* 5 13851
* 12477 435
* 17 13853
= 13854 70
= 13853 1
* 435 12460
* 583 12481
= 13858 1
* 12454 583
* 12446 1
* 435 9653
= 13861 13862
spec 13369 435 13370
spec 13863 583 13864
* 3349 583
* 13356 590
= 13867 10368
refl 13866
law 13869
subst 13868 3349 12454 13568 13870
= 1 13867
* 13356 1
* 583 12990
= 13873 13874
spec 9715 127 9716
spec 13875 583 13876
subst 13872 13866 13857 13877 13870
subst 13859 13866 13860 13871 13878
subst 13859 13860 12457 13865 13879
* 435 12945
* 583 13374
= 13882 9653
refl 13881
law 13884
subst 13883 12945 12460 13377 13885
* 12477 1
* 583 9652
= 13887 13888
spec 9715 583 9716
spec 13889 127 13890
subst 13856 13881 13857 13886 13891
subst 13856 13857 12457 13880 13892
refl 13852
law 13894
subst 13855 13851 12457 13893 13895
* 13696 1
* 17 13887
= 13897 13898
spec 9695 12446 9696
spec 13899 127 13900
subst 13850 13852 12458 13896 13901
refl 13846
law 13903
subst 13849 13845 12458 13902 13904
* 13697 1
* 5 13897
= 13906 13907
spec 85 13689 12987
spec 13908 127 13909
subst 13844 13846 12459 13905 13910
refl 13841
law 13912
subst 13843 13835 12459 13911 13913
+ 1 13838
= 13839 13915
= 13837 1
* 13689 112
* 1 13918
* 13696 127
* 5 13920
= 13921 59
= 13920 1
* 12446 112
* 5 13924
* 12477 127
* 17 13926
= 13927 70
= 13926 1
* 435 9676
* 583 13149
= 13931 9653
refl 13930
law 13933
subst 13932 9676 11857 13152 13934
spec 13889 112 13890
subst 13929 13930 12926 13935 13936
subst 13929 12926 12447 12960 13937
refl 13925
law 13939
subst 13928 13924 12447 13938 13940
spec 13899 112 13900
subst 13923 13925 12448 13941 13942
refl 13919
law 13944
subst 13922 13918 12448 13943 13945
spec 13908 112 13909
subst 13917 13919 12449 13946 13947
refl 13836
law 13949
subst 13916 13834 12449 13948 13950
subst 13840 13841 13754 13914 13951
* 13697 128
+ 13837 13906
= 13953 13954
* 112 12687
* 17 13956
* 13957 8
* 13957 5
* 13957 1
+ 13959 13960
= 13958 13961
all 13962
spec 74 13690 2361
spec 13963 112 13964
spec 13955 127 13965
subst 13833 13836 13754 13952 13966
refl 13775
law 13968
subst 13832 13773 13754 13967 13969
subst 13779 13780 13755 13830 13970
* 13698 1
+ 13906 13161
= 13972 13973
+ 13957 5
* 13975 1
+ 13960 59
= 13976 13977
all 13978
spec 80 13690 2361
spec 13979 13124 13980
spec 13974 13694 13981
subst 13753 13775 13755 13971 13982
subst 13753 13755 12581 13772 13983
refl 13750
law 13985
subst 13752 13744 12581 13984 13986
+ 1 13747
= 13748 13988
= 13746 1
* 13543 112
+ 13991 13550
* 10364 127
+ 13993 13552
= 13994 1
+ 12445 13550
+ 12490 13552
= 13997 12524
refl 13996
law 13999
subst 13998 13550 12456 13582 14000
= 13994 13586
= 13993 1
* 1 13027
* 9688 127
* 5 14005
= 14006 59
= 14005 1
subst 14008 13021 12444 13026 13028
refl 14004
law 14010
subst 14007 13027 12444 14009 14011
spec 13579 112 13580
subst 14003 14004 12445 14012 14013
refl 13992
law 14015
subst 14002 13991 12445 14014 14016
subst 13995 13996 13725 14001 14017
* 10364 128
+ 13993 13577
= 14019 14020
* 17 11926
* 14022 8
* 14022 5
* 14022 1
+ 14024 14025
= 14023 14026
all 14027
spec 74 13543 2361
spec 14028 112 14029
spec 14021 127 14030
subst 13990 13992 13725 14018 14031
refl 13745
law 14033
subst 13989 13743 13725 14032 14034
subst 13749 13750 13726 13987 14035
* 13699 1
+ 13577 13972
= 14037 14038
+ 14022 5
* 14040 1
+ 14025 59
= 14041 14042
all 14043
spec 80 13543 2361
spec 14044 13691 14045
spec 14039 13694 14046
subst 13724 13745 13726 14036 14047
subst 13724 13726 12504 13742 14048
refl 13721
law 14050
subst 13723 13715 12504 14049 14051
+ 1 13718
= 13719 14053
= 13717 1
+ 13131 13549
+ 13134 9732
= 14057 1
+ 12442 13549
+ 12488 9732
= 14060 12517
refl 14059
law 14062
subst 14061 13549 12453 13588 14063
+ 1 9732
= 14057 14065
refl 14056
law 14067
subst 14066 13131 12442 13176 14068
subst 14058 14059 13704 14064 14069
* 9670 128
+ 13134 13172
= 14071 14072
* 9672 8
* 9672 5
+ 14075 9733
= 14074 14076
all 14077
spec 74 64 2361
spec 14078 112 14079
spec 14073 127 14080
subst 14055 14056 13704 14070 14081
refl 13716
law 14083
subst 14054 13714 13704 14082 14084
subst 13720 13721 13705 14052 14085
* 13700 1
+ 13172 14037
= 14087 14088
spec 13188 13692 13189
spec 14089 13694 14090
subst 13703 13716 13705 14086 14091
subst 13703 13705 12469 13713 14092
* 13693 892
* 13700 1686
= 14095 14087
+ 1 435
= 2561 14097
spec 15 127 2361
spec 14098 112 14099
refl 14094
law 14101
subst 14096 892 13694 14100 14102
* 1 1686
= 11790 14104
= 11789 1
* 13195 13601
* 13197 13195
= 14108 1
+ 13544 13691
+ 13546 1
+ 10364 1
+ 9670 14112
= 14111 14113
+ 13184 1
+ 9672 8
= 14115 14116
all 14117
spec 23 64 2361
spec 14118 13543 14119
spec 14114 13691 14120
* 10388 13601
+ 13602 14122
* 10390 13195
+ 13603 14124
= 14125 1
+ 13544 14122
+ 13546 14124
= 14128 14111
= 14124 1
+ 13124 13690
+ 13127 1
+ 1 13127
= 14132 14133
spec 15 13124 2361
spec 14134 13690 14135
* 10388 12982
+ 12984 14137
* 10390 10388
+ 13201 14139
= 14140 1
+ 13124 14137
+ 13127 14139
= 14143 14132
= 14139 1
* 5 13398
* 5 12477
* 17 14147
= 14148 1
* 64 12446
spec 13174 12446 13175
* 59 12446
* 69 12477
* 1 12477
= 14153 14154
refl 14152
law 14156
subst 14155 59 64 13220 14157
= 1 14153
spec 84 12446 13225
subst 14159 14152 14146 14160 14157
subst 14149 14152 14150 14158 14161
subst 14149 14150 13690 14151 14162
* 583 12982
* 5 14164
* 590 10388
* 17 14166
= 14167 70
= 14166 1
* 1 13356
* 5 13358
= 14171 59
refl 14170
law 14173
subst 14172 13356 12446 13361 14174
* 9679 435
spec 13415 435 13416
* 9653 435
* 9711 583
= 14179 9679
refl 14178
law 14181
subst 14180 9653 9679 13232 14182
= 1 14179
spec 9714 435 13426
subst 14184 14178 14164 14185 14182
subst 14169 14178 14176 14183 14186
subst 14169 14176 14170 14177 14187
subst 14169 14170 13398 14175 14188
refl 14165
law 14190
subst 14168 14164 13398 14189 14191
spec 10393 12982 10394
subst 14145 14165 14146 14192 14193
subst 14145 14146 13690 14163 14194
refl 14142
law 14196
subst 14144 14137 13690 14195 14197
+ 1 14139
= 14140 14199
refl 14138
law 14201
subst 14200 12984 13124 13238 14202
subst 14141 14142 14131 14198 14203
* 10390 8
+ 13201 10391
= 14205 14206
* 13816 8
* 13816 5
* 13816 1
+ 14209 14210
= 14208 14211
all 14212
spec 74 10388 2361
spec 14213 1 14214
spec 14207 12982 14215
subst 14130 14138 14131 14204 14216
subst 14130 14131 13691 14136 14217
refl 14127
law 14219
subst 14129 14122 13691 14218 14220
+ 1 14124
= 14125 14222
refl 14123
law 14224
subst 14223 13602 13544 13641 14225
subst 14126 14127 14110 14221 14226
spec 13250 13601 13256
subst 14109 14123 14110 14227 14228
subst 14109 14110 13693 14121 14229
* 13195 10701
* 13197 973
= 14232 13248
refl 14231
law 14234
subst 14233 10701 13601 13666 14235
* 1 973
= 11789 14237
refl 10702
law 14239
subst 14238 973 13195 13286 14240
subst 14106 14231 14107 14236 14241
subst 14106 14107 13693 14230 14242
refl 10703
law 14244
subst 14105 10702 13693 14243 14245
subst 11791 14094 13695 14103 14246
subst 11791 13695 12469 14093 14247
subst 11791 12469 11798 13688 14248
subst 11791 11798 10704 12440 14249
mp 10705 11788 14250
mp 10700 2361 14251
intro 14252
gen 14253
mp 2360 2362 14254
intro 14255
dne 14256
mp 10668 2361 14257
intro 14258
gen 14259
mp 2360 2362 14260
intro 14261
dne 14262
mp 10634 2361 14263
intro 14264
gen 14265
mp 2360 2362 14266
intro 14267
dne 14268
intro 14269
intro 14270
intro 14271
gen 14272
gen 14273
gen 14274
gen 14275
gen 14276
mp 1724 10609 14277
intro 14278
mp 1211 2361 2361
intro 14280
intro 14281
mp 1213 2361 14282
intro 14283
dne 14284
spec 1106 112 2361
mp 1034 14286 2361
intro 14287
mp 1108 14285 14288
= 9662 112
= 9663 127
* 2575 590
= 14292 435
* 3349 761
= 14294 583
* 13356 794
= 14296 1
= 1 590
= 2644 1122
imp 14299 89
all 14300
imp 14301 89
+ 1127 794
= 17 14303
imp 14304 89
all 14305
imp 14306 89
imp 14307 89
imp 14302 14308
imp 14309 89
imp 14310 89
imp 1118 14311
imp 14312 89
imp 14313 89
imp 247 14314
imp 14315 89
imp 14316 89
all 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
= 2766 2508
imp 14323 89
all 14324
imp 14325 89
+ 2513 894
= 17 14327
imp 14328 89
all 14329
imp 14330 89
imp 14331 89
imp 14326 14332
imp 14333 89
imp 14334 89
imp 2505 14335
imp 14336 89
imp 14337 89
imp 247 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
all 14344
imp 14345 89
= 736 2508
imp 14347 89
all 14348
imp 14349 89
+ 2513 112
= 17 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 14350 14356
imp 14357 89
imp 14358 89
imp 2505 14359
imp 14360 89
imp 14361 89
imp 247 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
= 590 1
imp 14370 14371
imp 14346 14372
= 736 2667
imp 14374 89
all 14375
imp 14376 89
+ 2672 112
= 17 14378
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 14377 14383
imp 14384 89
imp 14385 89
imp 2664 14386
imp 14387 89
imp 14388 89
imp 247 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 104
imp 2960 14398
all 14399
spec 1441 894 2361
spec 14400 583 14401
spec 14373 17 14402
mp 14322 14403 2361
mp 1147 14404 2361
refl 583
law 14406
subst 14298 583 17 14405 14407
* 12982 794
= 14409 112
= 1 583
= 2900 1159
imp 14412 89
all 14413
imp 14414 89
+ 1164 761
= 17 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14415 14421
imp 14422 89
imp 14423 89
imp 1155 14424
imp 14425 89
imp 14426 89
imp 247 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
all 14433
imp 14434 89
= 736 1122
imp 14436 89
all 14437
imp 14438 89
+ 1127 112
= 17 14440
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
imp 14439 14445
imp 14446 89
imp 14447 89
imp 1118 14448
imp 14449 89
imp 14450 89
imp 247 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
all 14457
imp 14458 89
= 583 1
imp 14459 14460
imp 14322 14461
imp 14370 104
imp 2533 14463
all 14464
spec 1441 794 2361
spec 14465 435 14466
spec 14462 5 14467
mp 14435 14468 2361
mp 1184 14469 2361
refl 435
law 14471
subst 14411 435 5 14470 14472
* 70 794
= 14474 112
= 1 435
= 1097 1513
imp 14477 89
all 14478
imp 14479 89
+ 1518 590
= 17 14481
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 14480 14486
imp 14487 89
imp 14488 89
imp 1510 14489
imp 14490 89
imp 14491 89
imp 247 14492
imp 14493 89
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
= 2900 1478
imp 14501 89
all 14502
imp 14503 89
+ 1483 761
= 17 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 14504 14510
imp 14511 89
imp 14512 89
imp 1475 14513
imp 14514 89
imp 14515 89
imp 247 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 11692 2606
imp 14524 14525
= 736 1159
imp 14527 89
all 14528
imp 14529 89
+ 1164 112
= 17 14531
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 14530 14536
imp 14537 89
imp 14538 89
imp 1155 14539
imp 14540 89
imp 14541 89
imp 247 14542
imp 14543 89
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 104
imp 1184 14551
all 14552
spec 1441 590 2361
spec 14553 127 14554
spec 14526 1 14555
mp 14500 14556 2361
imp 582 286
all 14558
all 14559
* 369 5
s 14561
= 633 14562
imp 14563 89
all 14564
imp 14565 89
* 1 14562
+ 14567 127
= 17 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14566 14573
imp 14574 89
imp 14575 89
imp 14560 14576
imp 14577 89
imp 14578 89
imp 247 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
+ 794 590
= 1109 14588
+ 1 761
= 6452 14590
= 127 761
imp 14591 14592
= 14097 13
= 435 5
imp 14594 14595
all 14596
spec 46 112 2361
spec 14597 590 14598
spec 14593 794 14599
+ 894 127
= 14601 1
+ 894 761
= 1 14603
refl 14588
law 14605
subst 14604 14588 894 2361 14606
subst 14602 894 14588 14607 2361
mp 14589 14600 14608
subst 14587 112 590 14609 2361
mp 7533 14557 14610
refl 127
law 14612
subst 14476 127 1 14611 14613
subst 14475 1 127 14614 2361
subst 14410 5 435 14473 14615
subst 14297 17 583 14408 14616
intro 14617
mp 1186 2361 2361
intro 14619
intro 14620
mp 1188 2361 14621
intro 14622
dne 14623
mp 1186 14618 14624
intro 14625
mp 999 2361 2361
intro 14627
intro 14628
mp 1188 2361 14629
intro 14630
dne 14631
mp 999 14626 14632
intro 14633
mp 1189 2361 2361
intro 14635
intro 14636
mp 1191 2361 14637
intro 14638
dne 14639
mp 1189 14634 14640
intro 14641
mp 1184 2361 2361
intro 14643
intro 14644
mp 1191 2361 14645
intro 14646
dne 14647
mp 1184 14642 14648
intro 14649
mp 1192 2361 2361
intro 14651
intro 14652
mp 1194 2361 14653
intro 14654
dne 14655
mp 1192 14650 14656
intro 14657
mp 1147 2361 2361
intro 14659
intro 14660
mp 1194 2361 14661
intro 14662
dne 14663
mp 1147 14658 14664
intro 14665
mp 1195 2361 2361
intro 14667
intro 14668
mp 1197 2361 14669
intro 14670
dne 14671
mp 1195 14666 14672
intro 14673
mp 1110 2361 2361
intro 14675
intro 14676
mp 1197 2361 14677
intro 14678
dne 14679
mp 1110 14674 14680
intro 14681
mp 1198 14682 2361
mp 14295 2361 14683
intro 14684
gen 14685
mp 1200 2361 14686
intro 14687
dne 14688
mp 14293 2361 14689
intro 14690
gen 14691
mp 1203 2361 14692
intro 14693
dne 14694
mp 14291 2361 14695
intro 14696
gen 14697
mp 1206 2361 14698
intro 14699
dne 14700
mp 14290 2361 14701
intro 14702
gen 14703
mp 1209 14289 14704
intro 14705
dne 14706
intro 14707
intro 14708
intro 14709
intro 14710
intro 14711
gen 14712
gen 14713
gen 14714
gen 14715
gen 14716
gen 14717
gen 14718
mp 1454 14279 14719
intro 14720
= 633 10518
imp 14722 89
all 14723
imp 14724 89
+ 10523 127
= 17 14726
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
imp 14725 14731
imp 14732 89
imp 14733 89
imp 10516 14734
imp 14735 89
imp 14736 89
imp 247 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
imp 10543 104
imp 14745 14746
all 14747
all 14748
imp 1441 14749
all 14750
imp 1341 104
imp 1282 14752
all 14753
all 14754
ind 1441
spec 1343 5 2361
mp 1282 14757 2361
subst 4635 51 1 10504 14758
intro 14759
intro 14760
gen 14761
gen 14762
mp 14755 14756 14763
= 17 374
imp 14765 89
imp 999 14766
imp 14767 89
imp 14768 89
all 14769
= 169 903
imp 14771 89
all 14772
imp 14773 89
imp 14774 286
all 14775
all 14776
* 5770 5
s 14778
= 736 14779
imp 14780 89
all 14781
imp 14782 89
* 1 14779
+ 14784 112
= 17 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14783 14790
imp 14791 89
imp 14792 89
imp 14777 14793
imp 14794 89
imp 14795 89
imp 247 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 14801 89
all 14802
imp 14803 89
= 5 642
imp 14805 89
imp 9622 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14804 14811
spec 1412 17 2361
spec 14812 5 14813
mp 14745 14814 2361
= 17 642
imp 14816 89
imp 9622 14817
imp 14818 89
imp 14819 89
all 14820
= 633 14779
imp 14822 89
all 14823
imp 14824 89
+ 14784 127
= 17 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14825 14831
imp 14832 89
imp 14833 89
imp 14777 14834
imp 14835 89
imp 14836 89
imp 247 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
= 169 1043
imp 14846 89
all 14847
imp 14848 89
imp 14849 286
all 14850
all 14851
* 5837 5
s 14853
= 736 14854
imp 14855 89
all 14856
imp 14857 89
* 1 14854
+ 14859 112
= 17 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14858 14865
imp 14866 89
imp 14867 89
imp 14852 14868
imp 14869 89
imp 14870 89
imp 247 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
= 5 10701
imp 14880 89
imp 2358 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14879 14886
spec 1412 112 2361
spec 14887 5 14888
mp 14845 14889 2361
= 11808 1
mp 14816 2361 2361
intro 14892
intro 14893
mp 14818 2361 14894
intro 14895
dne 14896
subst 5696 17 642 14897 6450
= 11808 10701
imp 2358 4635
imp 930 14900
imp 7507 104
imp 1820 14902
all 14903
spec 14904 5 2361
spec 14901 1 14905
= 112 639
imp 14907 89
imp 965 14908
mp 965 2361 2361
intro 14910
intro 14911
mp 14909 2361 14912
intro 14913
dne 14914
mp 965 14906 14915
mp 9622 2361 2361
intro 14917
intro 14918
mp 14818 2361 14919
intro 14920
dne 14921
mp 9622 14916 14922
refl 639
law 14924
subst 14899 5 1 14923 14925
subst 14891 642 17 14898 14926
mp 14907 2361 2361
intro 14928
intro 14929
mp 14909 2361 14930
intro 14931
dne 14932
subst 9661 639 17 14927 14933
mp 8510 2361 14934
intro 14935
gen 14936
mp 14821 14890 14937
intro 14938
dne 14939
mp 37 2361 14940
intro 14941
gen 14942
mp 14770 14815 14943
intro 14944
dne 14945
intro 14946
intro 14947
gen 14948
gen 14949
intro 14950
gen 14951
mp 14751 14764 14952
mp 1442 14721 14953
intro 14954
imp 14770 89
= 112 642
imp 14957 89
imp 9622 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
s 11808
= 7 14964
imp 14965 89
all 14966
imp 14967 89
* 1 14964
+ 14969 5
= 112 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14968 14975
imp 14976 89
imp 14977 89
all 14978
= 435 259
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
imp 257 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
all 14989
spec 406 5 2361
spec 14990 1 14991
spec 404 112 14992
= 127 10701
imp 14994 89
imp 2358 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
spec 14998 1 2361
= 127 240
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 238 15006
imp 15007 89
= 583 259
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 257 15013
imp 15014 89
= 583 278
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 276 15020
imp 15021 89
imp 15015 15022
imp 969 15023
all 15024
all 15025
= 169 974
imp 15027 89
all 15028
imp 15029 89
+ 979 17
= 127 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15030 15036
imp 15037 89
imp 15038 89
imp 15026 15039
imp 15040 89
imp 15041 89
imp 15008 15042
imp 15043 89
imp 15044 89
all 15045
imp 15046 89
spec 9620 17 2361
s 11833
= 232 15049
imp 15050 89
all 15051
imp 15052 89
* 1 15049
+ 15054 51
= 112 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15053 15060
imp 15061 89
* 270 127
s 15063
= 269 15064
imp 15065 89
all 15066
imp 15067 89
* 1 15064
+ 15069 267
= 435 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15068 15075
imp 15076 89
imp 818 15077
imp 1372 15078
all 15079
all 15080
imp 15081 14978
imp 15082 89
imp 15083 89
imp 15062 15084
imp 15085 89
spec 15045 5 2361
mp 15062 2361 2361
= 7 455
imp 15089 89
all 15090
imp 15091 89
* 1 455
+ 15093 5
= 583 15094
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
imp 15092 15099
imp 15100 89
+ 14562 1
* 7774 435
s 15103
= 15102 15104
imp 15105 89
all 15106
imp 15107 89
* 1 15104
+ 15109 14561
= 583 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15108 15115
imp 15116 89
imp 15101 15117
imp 7412 15118
* 270 583
s 15120
= 269 15121
imp 15122 89
all 15123
imp 15124 89
* 1 15121
+ 15126 267
= 590 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 15125 15132
imp 15133 89
imp 599 15134
imp 14849 15135
all 15136
spec 15137 5 2361
spec 15119 1 15138
= 2369 938
imp 15140 89
all 15141
imp 15142 89
= 2491 5
imp 15144 89
all 15145
imp 15146 89
= 736 5
imp 15148 89
all 15149
imp 15150 89
imp 15147 15151
imp 7381 15152
imp 108 8518
imp 7984 15154
all 15155
spec 125 6 2361
spec 15156 583 15157
spec 15153 844 15158
mp 1372 15159 2361
spec 102 583 2361
mp 15143 15160 15161
mp 10513 15139 15162
mp 818 15163 2361
intro 15164
intro 15165
gen 15166
gen 15167
mp 15081 2361 15168
mp 14977 15169 2361
intro 15170
mp 15083 15088 15171
intro 15172
mp 15086 15087 15173
intro 15174
mp 15047 15048 15175
intro 15176
mp 9622 2361 15177
+ 1377 1
* 1643 17
s 15180
= 15179 15181
imp 15182 89
all 15183
imp 15184 89
* 1 15181
+ 15186 1376
= 112 15187
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
imp 15185 15192
imp 15193 89
= 633 15181
imp 15195 89
all 15196
imp 15197 89
+ 15186 127
= 112 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15198 15204
imp 15205 89
* 5770 112
s 15207
= 902 15208
imp 15209 89
all 15210
imp 15211 89
* 1 15208
+ 15213 435
= 127 15214
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 15212 15219
imp 15220 89
= 7 15208
imp 15222 89
all 15223
imp 15224 89
+ 15213 5
= 127 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15225 15231
imp 15232 89
imp 15233 9661
imp 15221 15234
* 5837 127
s 15236
= 169 15237
imp 15238 89
all 15239
imp 15240 89
* 1 15237
+ 15242 17
= 435 15243
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
imp 15241 15248
imp 15249 89
= 7 15237
imp 15251 89
all 15252
imp 15253 89
+ 15242 5
= 435 15255
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 15254 15260
imp 15261 89
imp 15262 104
imp 15250 15263
all 15264
= 169 455
imp 15266 89
all 15267
imp 15268 89
+ 15093 17
= 583 15270
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 15269 15275
imp 15276 89
imp 15101 104
imp 15277 15278
all 15279
all 15280
= 590 533
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 531 15286
imp 15287 89
= 590 688
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
imp 687 15293
imp 15294 89
imp 15295 104
imp 15288 15296
all 15297
all 15298
all 15299
spec 701 17 2361
spec 15300 5 15301
spec 15281 632 15302
spec 15265 112 15303
spec 15235 642 15304
mp 15206 15305 2361
= 902 634
imp 15307 89
all 15308
imp 15309 89
= 2363 844
imp 15311 89
all 15312
imp 15313 89
s 11811
= 7 15315
imp 15316 89
all 15317
imp 15318 89
* 1 15315
+ 15320 5
= 127 15321
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 15319 15326
imp 15327 89
+ 974 1
= 15329 15208
imp 15330 89
all 15331
imp 15332 89
+ 15213 973
= 127 15334
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 15333 15339
imp 15340 89
imp 15328 15341
imp 15314 15342
imp 10513 15078
all 15344
spec 15345 127 2361
spec 15343 1 15346
spec 92 632 2361
mp 15310 15347 15348
mp 14977 15349 2361
mp 15194 15306 15350
mp 14957 15178 15351
intro 15352
mp 14960 15001 15353
intro 15354
mp 15000 2361 15355
intro 15356
gen 15357
mp 14979 14993 15358
intro 15359
dne 15360
intro 15361
mp 1356 2361 2361
intro 15363
intro 15364
mp 1358 2361 15365
intro 15366
dne 15367
mp 1356 15362 15368
intro 15369
mp 851 2361 2361
intro 15371
intro 15372
mp 1358 2361 15373
intro 15374
dne 15375
mp 851 15370 15376
intro 15377
mp 1359 2361 2361
intro 15379
intro 15380
mp 1361 2361 15381
intro 15382
dne 15383
mp 1359 15378 15384
intro 15385
mp 247 2361 2361
intro 15387
intro 15388
mp 1361 2361 15389
intro 15390
dne 15391
mp 247 15386 15392
intro 15393
mp 1362 15394 2361
mp 14963 2361 15395
intro 15396
gen 15397
mp 1364 2361 15398
intro 15399
dne 15400
mp 14956 2361 15401
intro 15402
gen 15403
mp 1367 2361 15404
intro 15405
dne 15406
intro 15407
gen 15408
gen 15409
mp 1413 14955 15410
intro 15411
= 5 51
= 17 51
= 633 15049
imp 15415 89
all 15416
imp 15417 89
+ 15054 127
= 112 15419
imp 15420 89
all 15421
imp 15422 89
imp 15423 89
imp 15418 15424
imp 15425 89
= 7 15049
imp 15427 89
all 15428
imp 15429 89
+ 15054 5
= 112 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
imp 15430 15436
imp 15437 89
imp 15438 7025
imp 15426 15439
s 11836
= 169 15441
imp 15442 89
all 15443
imp 15444 89
* 1 15441
+ 15446 17
= 127 15447
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 15445 15452
imp 15453 89
= 7 15441
imp 15455 89
all 15456
imp 15457 89
+ 15446 5
= 127 15459
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 15458 15464
imp 15465 89
imp 15466 104
imp 15454 15467
all 15468
= 583 533
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 531 15474
imp 15475 89
= 583 688
imp 15477 89
all 15478
imp 15479 89
imp 15480 89
imp 687 15481
imp 15482 89
imp 15483 104
imp 15476 15484
all 15485
all 15486
all 15487
spec 701 5 2361
spec 15488 1 15489
spec 699 0 15490
spec 15469 17 15491
spec 15440 51 15492
mp 1329 15493 2361
mp 247 15494 2361
intro 15495
mp 1329 2361 2361
intro 15497
intro 15498
mp 1331 2361 15499
intro 15500
dne 15501
mp 1329 15496 15502
intro 15503
mp 289 2361 2361
intro 15505
intro 15506
mp 1331 2361 15507
intro 15508
dne 15509
mp 289 15504 15510
intro 15511
mp 1332 2361 2361
intro 15513
intro 15514
mp 1334 2361 15515
intro 15516
dne 15517
mp 1332 15512 15518
intro 15519
mp 1334 2361 15389
intro 15521
dne 15522
mp 247 15520 15523
intro 15524
mp 1335 15525 2361
mp 15414 2361 15526
intro 15527
gen 15528
mp 1337 2361 15529
intro 15530
dne 15531
mp 15413 2361 15532
intro 15533
gen 15534
mp 1340 2361 15535
intro 15536
dne 15537
intro 15538
gen 15539
mp 1344 15412 15540
intro 15541
imp 204 89
spec 630 1 2361
spec 629 5 15544
mp 15543 15545 2361
mp 186 2361 15546
intro 15547
dne 15548
intro 15549
gen 15550
gen 15551
mp 1317 15542 15552
intro 15553
imp 251 1231
= 2 17
imp 15556 89
all 15557
imp 15558 89
= 1233 435
imp 930 1291
imp 15561 89
imp 15562 89
imp 15560 15563
imp 15564 89
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
all 15575
imp 15576 89
imp 15559 15577
imp 15578 89
imp 15555 15579
imp 15580 89
* 55 51
= 15582 1
+ 0 5
= 15584 5
+ 0 17
= 15586 17
= 15582 5
= 736 0
imp 15589 89
all 15590
imp 15591 89
imp 15592 1231
= 2 112
imp 15594 89
all 15595
imp 15596 89
= 1233 583
imp 1070 1291
imp 15599 89
imp 15600 89
imp 15598 15601
imp 15602 89
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
all 15613
imp 15614 89
imp 15597 15615
imp 15616 89
imp 15593 15617
imp 15618 89
imp 15588 15619
imp 1402 15620
imp 301 15621
imp 1437 15622
imp 15587 15623
= 1233 112
imp 1284 6776
imp 999 15626
imp 1282 15627
imp 9348 15628
imp 15625 15629
all 15630
+ 0 127
= 15632 127
imp 6802 1231
imp 1503 1291
imp 15635 89
imp 15636 89
imp 6808 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 6807 15651
imp 15652 89
imp 15634 15653
imp 15654 89
imp 1284 15655
imp 9622 15656
imp 1282 15657
imp 1258 15658
imp 15633 15659
all 15660
all 15661
imp 6860 1231
imp 2399 1291
imp 15664 89
imp 15665 89
imp 6866 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
all 15675
imp 15676 89
imp 15677 89
all 15678
imp 15679 89
imp 6865 15680
imp 15681 89
imp 15663 15682
imp 15683 89
imp 1284 15684
imp 999 15685
imp 1282 15686
imp 930 15687
imp 15560 15688
all 15689
all 15690
all 15691
= 1097 0
imp 15693 89
all 15694
imp 15695 89
imp 15696 1102
= 2 590
imp 15698 89
all 15699
imp 15700 89
= 1233 894
imp 1282 1190
imp 15703 89
imp 15704 89
imp 1147 15705
imp 15706 89
imp 15707 89
imp 15702 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15701 15722
imp 15723 89
imp 15697 15724
imp 15725 89
imp 1096 15726
imp 999 15727
imp 1282 15728
imp 1070 15729
imp 15598 15730
all 15731
all 15732
all 15733
all 15734
spec 9538 0 9539
spec 15735 51 15736
spec 15692 5 15737
spec 15662 1 15738
spec 15631 51 15739
spec 15624 1 15740
spec 3 5 2361
mp 15585 15741 15742
mp 843 15743 2361
mp 301 15744 2361
mp 843 15745 2361
* 233 51
= 15747 1
= 15747 52
refl 15582
law 15750
subst 15749 55 1 13655 15751
subst 15748 52 1 9555 15752
mp 15583 15746 15753
mp 15581 2361 15754
intro 15755
gen 15756
mp 887 9278 15757
intro 15758
dne 15759
gen 15760
mp 1313 15554 15761
intro 15762
spec 181 583 2361
= 2900 5
imp 15765 89
all 15766
imp 15767 89
imp 2598 15768
imp 7572 15769
= 2644 17
imp 15771 89
all 15772
imp 15773 89
= 2644 5
imp 15775 89
all 15776
imp 15777 89
imp 108 15778
imp 15774 15779
all 15780
spec 125 844 2361
spec 15781 435 15782
spec 15770 583 15783
mp 1101 15784 2361
mp 1108 15785 14288
mp 9458 15764 15786
intro 15787
dne 15788
intro 15789
mp 1103 2361 15790
+ 761 583
= 15792 794
imp 7507 5742
imp 15794 89
imp 15795 89
imp 4073 15796
imp 15797 89
imp 15798 89
imp 2399 15799
imp 15800 89
imp 15801 89
imp 15793 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
spec 1208 112 2361
+ 590 435
= 15815 761
= 1097 1478
imp 15817 89
all 15818
imp 15819 89
+ 1483 590
= 17 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15820 15826
imp 15827 89
imp 15828 89
imp 1475 15829
imp 15830 89
imp 15831 89
imp 247 15832
imp 15833 89
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
all 15838
imp 15839 89
imp 12084 89
imp 2358 15841
imp 15842 89
imp 15843 89
imp 1538 15844
imp 15845 89
imp 15846 89
imp 15840 15847
imp 15848 89
imp 15849 89
imp 15816 15850
imp 15851 89
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
spec 15811 17 2361
= 7232 590
= 2363 1513
imp 15861 89
all 15862
imp 15863 89
+ 1518 583
= 17 15865
imp 15866 89
all 15867
imp 15868 89
imp 15869 89
imp 15864 15870
imp 15871 89
imp 15872 89
imp 1510 15873
imp 15874 89
imp 15875 89
imp 247 15876
imp 15877 89
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 12076 89
imp 9622 15885
imp 15886 89
imp 15887 89
imp 1070 15888
imp 15889 89
imp 15890 89
imp 15884 15891
imp 15892 89
imp 15893 89
imp 15860 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
spec 15856 5 2361
spec 15897 1 2361
mp 1034 2361 2361
mp 1070 2361 2361
mp 1096 14627 2361
intro 15904
mp 1617 7743 15905
intro 15906
mp 1734 15903 15907
intro 15908
mp 1737 15902 15909
intro 15910
mp 1740 15901 15911
intro 15912
mp 15899 15900 15913
intro 15914
mp 15858 15859 15915
intro 15916
mp 15813 15814 15917
intro 15918
intro 15919
mp 1211 15791 15920
intro 15921
intro 15922
intro 15923
intro 15924
intro 15925
intro 15926
gen 15927
gen 15928
gen 15929
gen 15930
gen 15931
gen 15932
gen 15933
mp 1226 15763 15934
intro 15935
intro 7931
mp 891 2361 15937
spec 181 5 2361
imp 108 15151
imp 1731 15940
spec 15156 1 15157
spec 15941 5 15942
mp 186 15943 2361
mp 204 15944 2361
mp 9282 15939 15945
intro 15946
dne 15947
intro 15948
mp 1026 15938 15949
intro 15950
intro 15951
gen 15952
gen 15953
mp 1032 15936 15954
intro 15955
imp 1368 89
all 15957
imp 15958 89
imp 888 15959
all 15960
imp 1341 89
all 15962
imp 15963 89
ind 888
spec 15962 51 2361
mp 301 15966 2361
intro 15967
mp 15964 15965 15968
imp 10543 89
all 15970
imp 15971 89
spec 15970 58 2361
* 634 112
s 15974
+ 15975 1
= 15976 10518
imp 15977 89
all 15978
imp 15979 89
+ 10523 15974
= 17 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
imp 15988 89
imp 10516 15989
imp 15990 89
imp 15991 89
imp 247 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
all 15998
imp 15999 89
imp 1402 16000
spec 884 5 2361
spec 16001 1 16002
mp 843 16003 2361
mp 882 15973 16004
intro 16005
mp 15972 2361 16006
intro 16007
gen 16008
mp 887 2361 16009
intro 16010
dne 16011
intro 16012
gen 16013
mp 15961 15969 16014
mp 889 15956 16015
intro 16016
* 634 127
s 16018
+ 16019 1
= 16020 10518
imp 16021 89
all 16022
imp 16023 89
+ 10523 16018
= 17 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 16024 16030
imp 16031 89
imp 16032 89
imp 10516 16033
imp 16034 89
imp 16035 89
imp 247 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
* 844 435
s 16045
+ 16046 1
= 16047 14779
imp 16048 89
all 16049
imp 16050 89
+ 14784 16045
= 17 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16051 16057
imp 16058 89
imp 16059 89
imp 14777 16060
imp 16061 89
imp 16062 89
imp 247 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
= 7 452
imp 16072 89
all 16073
imp 16074 89
* 1 452
+ 16076 5
= 583 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16075 16082
imp 16083 89
imp 16084 266
imp 14774 16085
all 16086
all 16087
imp 16088 89
imp 16059 16089
imp 16090 89
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 599 266
imp 14849 16097
all 16098
all 16099
imp 16100 89
imp 14867 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
* 369 17
= 794 763
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 760 16115
imp 16116 89
imp 16117 266
imp 754 16118
all 16119
all 16120
imp 16121 89
imp 750 16122
imp 16123 89
imp 16124 89
all 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
all 16130
all 16131
spec 786 5 2361
spec 16132 1 16133
spec 784 369 16134
spec 16109 16110 16135
* 938 583
s 16137
+ 16138 1
= 16139 14854
imp 16140 89
all 16141
imp 16142 89
+ 14859 16137
= 17 16144
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16143 16149
imp 16150 89
imp 16151 89
imp 14852 16152
imp 16153 89
imp 16154 89
imp 247 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
* 903 590
s 16164
+ 16165 1
= 16166 5714
imp 16167 89
all 16168
imp 16169 89
+ 5719 16164
= 17 16171
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 16170 16176
imp 16177 89
imp 16178 89
imp 5711 16179
imp 16180 89
imp 16181 89
imp 247 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
= 112 240
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
imp 238 16195
imp 16196 89
= 435 278
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 276 16202
imp 16203 89
imp 14986 16204
imp 14849 16205
all 16206
all 16207
= 112 16144
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16143 16213
imp 16214 89
imp 16215 89
imp 16208 16216
imp 16217 89
imp 16218 89
imp 16197 16219
imp 16220 89
imp 16221 89
all 16222
imp 16223 89
spec 16188 5 2361
spec 16222 1 2361
= 232 15441
imp 16227 89
all 16228
imp 16229 89
+ 15446 51
= 127 16231
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 16230 16236
imp 16237 89
= 302 844
imp 16239 89
all 16240
imp 16241 89
= 302 938
imp 16243 89
all 16244
imp 16245 89
* 51 127
s 16247
= 7 16248
imp 16249 89
all 16250
imp 16251 89
* 1 16248
+ 16253 5
= 435 16254
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 16252 16259
imp 16260 89
imp 16261 15438
imp 16246 16262
spec 16087 0 2361
spec 16263 51 16264
spec 306 435 2361
mp 16242 16265 16266
mp 16238 16267 2361
mp 247 2361 16268
= 5 590
imp 16270 89
* 270 435
s 16272
= 269 16273
imp 16274 89
all 16275
imp 16276 89
* 1 16273
+ 16278 267
= 583 16279
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
imp 16277 16284
imp 16285 89
= 8406 903
imp 16287 89
all 16288
imp 16289 89
= 7775 1043
imp 16291 89
all 16292
imp 16293 89
* 7774 583
s 16295
= 7 16296
imp 16297 89
all 16298
imp 16299 89
* 1 16296
+ 16301 5
= 590 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
* 7774 127
s 16310
= 7 16311
imp 16312 89
all 16313
imp 16314 89
* 1 16311
+ 16316 5
= 435 16317
imp 16318 89
all 16319
imp 16320 89
imp 16321 89
imp 16315 16322
imp 16323 89
imp 16309 16324
imp 16294 16325
imp 770 16084
imp 5708 16327
all 16328
spec 16329 6 2361
spec 16326 58 16330
= 7775 6
imp 16332 89
all 16333
imp 16334 89
imp 15151 16335
spec 175 6 2361
spec 16336 590 16337
mp 969 16338 2361
mp 16290 16331 16339
= 736 794
imp 16341 89
all 16342
imp 16343 89
* 369 583
s 16345
= 7 16346
imp 16347 89
all 16348
imp 16349 89
* 1 16346
+ 16351 5
= 590 16352
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 16350 16357
imp 16358 89
= 15102 16296
imp 16360 89
all 16361
imp 16362 89
+ 16301 14561
= 590 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16363 16369
imp 16370 89
imp 16359 16371
imp 16344 16372
* 270 590
s 16374
= 269 16375
imp 16376 89
all 16377
imp 16378 89
* 1 16375
+ 16380 267
= 761 16381
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
imp 16379 16386
imp 16387 89
imp 770 16388
imp 898 16389
all 16390
spec 16391 5 2361
spec 16373 1 16392
mp 969 16393 2361
all 16329
imp 1917 804
all 16396
all 16397
= 736 1043
imp 16399 89
all 16400
imp 16401 89
imp 695 16359
imp 16402 16403
imp 16398 16404
* 168 794
s 16406
= 7 16407
imp 16408 89
all 16409
imp 16410 89
* 1 16407
+ 16412 5
= 894 16413
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 16411 16418
imp 16419 89
imp 16420 770
imp 1583 16421
all 16422
all 16423
imp 16084 770
imp 5708 16425
imp 16424 16426
all 16427
* 168 894
s 16429
= 7 16430
imp 16431 89
all 16432
imp 16433 89
* 1 16430
+ 16435 5
= 1035 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16434 16441
imp 16442 89
imp 16443 803
imp 582 16444
all 16445
all 16446
imp 599 803
imp 811 16448
imp 16447 16449
all 16450
all 16451
* 168 1035
s 16453
= 7 16454
imp 16455 89
all 16456
imp 16457 89
* 1 16454
+ 16459 5
= 1156 16460
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
imp 16458 16465
imp 16466 89
= 894 592
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
imp 589 16472
imp 16473 89
imp 16467 16474
imp 582 16475
all 16476
all 16477
= 761 714
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 712 16483
imp 16484 89
imp 16485 16420
imp 811 16486
imp 16478 16487
all 16488
all 16489
all 16490
* 168 1156
s 16492
= 7 16493
imp 16494 89
all 16495
imp 16496 89
* 1 16493
+ 16498 5
= 1119 16499
imp 16500 89
all 16501
imp 16502 89
imp 16503 89
imp 16497 16504
imp 16505 89
imp 16506 599
imp 582 16507
all 16508
all 16509
imp 818 16443
imp 811 16511
imp 16510 16512
all 16513
all 16514
all 16515
all 16516
= 1148 796
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 793 16522
imp 16523 89
imp 16524 599
imp 582 16525
all 16526
all 16527
= 1156 592
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 589 16533
imp 16534 89
imp 818 16535
imp 811 16536
imp 16528 16537
all 16538
all 16539
all 16540
all 16541
all 16542
spec 827 435 2361
spec 16543 127 16544
spec 16517 112 16545
spec 16491 17 16546
spec 16452 938 16547
spec 16428 5 16548
spec 16405 1 16549
mp 16395 16550 2361
mp 14774 16551 2361
mp 266 16552 2361
mp 16084 16394 16553
mp 16286 16340 16554
intro 16555
imp 4635 89
imp 16557 15151
imp 121 16558
spec 210 5 2361
spec 16559 590 16560
= 736 6
imp 16562 89
all 16563
imp 16564 89
imp 16565 121
spec 338 5 2361
spec 16566 590 16567
mp 14774 16568 2361
mp 4326 16561 16569
mp 16271 16570 2361
mp 969 16556 16571
mp 285 2361 16572
intro 16573
* 6 17
s 16575
+ 16576 1
s 6
* 16578 127
s 16579
= 16577 16580
imp 16581 89
all 16582
imp 16583 89
* 1 16580
+ 16585 16575
= 435 16586
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 16584 16591
imp 16592 89
subst 7459 5 590 2361 7543
+ 1045 1
* 1921 127
s 16596
= 16595 16597
imp 16598 89
all 16599
imp 16600 89
* 1 16597
+ 16602 1044
= 435 16603
imp 16604 89
all 16605
imp 16606 89
imp 16607 89
imp 16601 16608
imp 16609 89
= 7 10707
imp 16611 89
all 16612
imp 16613 89
* 1 10707
+ 16615 5
= 127 16616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16614 16621
imp 16622 89
= 1097 10707
imp 16624 89
all 16625
imp 16626 89
+ 16615 590
= 127 16628
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16627 16633
imp 16634 89
= 2900 10734
imp 16636 89
all 16637
imp 16638 89
* 1 10734
+ 16640 761
= 435 16641
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
imp 16639 16646
imp 16647 89
= 7 10734
imp 16649 89
all 16650
imp 16651 89
+ 16640 5
= 435 16653
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
imp 16652 16658
imp 16659 89
imp 16660 14371
imp 16648 16661
= 169 10761
imp 16663 89
all 16664
imp 16665 89
* 1 10761
+ 16667 17
= 583 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16666 16673
imp 16674 89
= 7 10761
imp 16676 89
all 16677
imp 16678 89
+ 16667 5
= 583 16680
imp 16681 89
all 16682
imp 16683 89
imp 16684 89
imp 16679 16685
imp 16686 89
imp 16687 104
imp 16675 16688
all 16689
= 169 16346
imp 16691 89
all 16692
imp 16693 89
+ 16351 17
= 590 16695
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 16694 16700
imp 16701 89
imp 16359 104
imp 16702 16703
all 16704
all 16705
= 761 533
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
imp 531 16711
imp 16712 89
= 761 688
imp 16714 89
all 16715
imp 16716 89
imp 16717 89
imp 687 16718
imp 16719 89
imp 16720 104
imp 16713 16721
all 16722
all 16723
all 16724
spec 701 112 2361
spec 16725 17 16726
spec 16706 590 16727
spec 16690 583 16728
spec 16662 1 16729
* 903 435
s 16731
= 1097 16732
imp 16733 89
all 16734
imp 16735 89
* 1 16732
+ 16737 590
= 583 16738
imp 16739 89
all 16740
imp 16741 89
imp 16742 89
imp 16736 16743
imp 16744 89
= 2900 903
imp 16746 89
all 16747
imp 16748 89
= 2644 1043
imp 16750 89
all 16751
imp 16752 89
* 1043 583
s 16754
= 7 16755
imp 16756 89
all 16757
imp 16758 89
* 1 16755
+ 16760 5
= 590 16761
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
imp 16759 16766
imp 16767 89
imp 16768 16660
imp 16753 16769
spec 16329 590 2361
spec 16770 583 16771
spec 92 938 2361
mp 16749 16772 16773
mp 16745 16774 2361
mp 16635 16730 16775
= 169 496
imp 16777 89
all 16778
imp 16779 89
* 1 496
+ 16781 17
= 435 16782
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 16780 16787
imp 16788 89
subst 16789 5 590 2361 2361
mp 16623 16776 16790
subst 16610 583 1 16791 2361
subst 16593 590 5 16594 16792
mp 285 2361 16793
intro 16794
mp 16271 16574 16795
intro 16796
dne 16797
intro 16798
intro 16799
gen 16800
gen 16801
mp 14777 2361 16802
mp 16059 16803 2361
intro 16804
mp 16062 16269 16805
intro 16806
mp 16065 16226 16807
intro 16808
mp 16224 16225 16809
intro 16810
intro 16811
mp 16088 2361 2361
intro 16813
intro 16814
mp 16090 2361 16815
intro 16816
dne 16817
mp 16088 16812 16818
intro 16819
mp 16059 2361 2361
intro 16821
intro 16822
mp 16090 2361 16823
intro 16824
dne 16825
mp 16059 16820 16826
intro 16827
mp 16091 16828 2361
mp 16190 2361 16829
intro 16830
gen 16831
mp 16093 2361 16832
intro 16833
dne 16834
mp 16163 2361 16835
intro 16836
gen 16837
mp 16096 16136 16838
intro 16839
dne 16840
intro 16841
mp 750 2361 2361
intro 16843
intro 16844
mp 833 2361 16845
intro 16846
dne 16847
mp 750 16842 16848
intro 16849
mp 831 2361 2361
intro 16851
intro 16852
mp 833 2361 16853
intro 16854
dne 16855
mp 831 16850 16856
intro 16857
mp 834 2361 2361
intro 16859
intro 16860
mp 836 2361 16861
intro 16862
dne 16863
mp 834 16858 16864
intro 16865
mp 836 2361 15389
intro 16867
dne 16868
mp 247 16866 16869
intro 16870
mp 837 16871 2361
mp 16071 2361 16872
intro 16873
gen 16874
mp 839 2361 16875
intro 16876
dne 16877
mp 16044 2361 16878
intro 16879
gen 16880
mp 842 2361 16881
intro 16882
dne 16883
intro 16884
gen 16885
gen 16886
mp 885 16017 16887
intro 16888
* 369 590
s 16890
= 7 16891
imp 16892 89
all 16893
imp 16894 89
* 1 16891
+ 16896 5
= 761 16897
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
imp 16895 16902
imp 16903 89
imp 16904 89
all 16905
imp 803 89
all 16907
imp 16908 89
= 894 259
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 257 16914
imp 16915 89
imp 16916 89
all 16917
imp 16918 89
all 16919
spec 406 583 2361
spec 16920 435 16921
spec 16909 5 16922
= 169 16891
imp 16924 89
all 16925
imp 16926 89
+ 16896 17
= 761 16928
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 16927 16933
imp 16934 89
* 632 761
s 16936
= 7 16937
imp 16938 89
all 16939
imp 16940 89
* 1 16937
+ 16942 5
= 794 16943
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 16941 16948
imp 16949 89
* 632 583
s 16951
= 169 16952
imp 16953 89
all 16954
imp 16955 89
* 1 16952
+ 16957 17
= 590 16958
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
imp 16956 16963
imp 16964 89
= 7 16952
imp 16966 89
all 16967
imp 16968 89
+ 16957 5
= 590 16970
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16969 16975
imp 16976 89
imp 16977 104
imp 16965 16978
* 634 590
s 16980
= 169 16981
imp 16982 89
all 16983
imp 16984 89
* 1 16981
+ 16986 17
= 761 16987
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
imp 16985 16992
imp 16993 89
= 7 16981
imp 16995 89
all 16996
imp 16997 89
+ 16986 5
= 761 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
imp 17006 104
imp 16994 17007
all 17008
* 369 761
s 17010
= 169 17011
imp 17012 89
all 17013
imp 17014 89
* 1 17011
+ 17016 17
= 794 17017
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
imp 17015 17022
imp 17023 89
= 7 17011
imp 17025 89
all 17026
imp 17027 89
+ 17016 5
= 794 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 17028 17034
imp 17035 89
imp 17036 104
imp 17024 17037
all 17038
all 17039
= 894 533
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 531 17045
imp 17046 89
= 894 688
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
imp 687 17052
imp 17053 89
imp 17054 104
imp 17047 17055
all 17056
all 17057
all 17058
spec 701 435 2361
spec 17059 127 17060
spec 17040 17 17061
spec 17009 1 17062
spec 16979 5 17063
imp 16950 16977
imp 1577 17065
imp 754 16421
all 17067
spec 17068 17 2361
spec 17066 1 17069
mp 1911 17070 2361
mp 16904 17071 2361
mp 15101 17064 17072
mp 15277 17073 2361
subst 16950 1 5 17074 2361
mp 16935 2361 17075
intro 17076
gen 17077
mp 16906 16923 17078
intro 17079
dne 17080
intro 17081
intro 17082
intro 17083
gen 17084
gen 17085
gen 17086
gen 17087
gen 17088
gen 17089
gen 17090
mp 828 16889 17091
intro 17092
imp 434 354
imp 315 17094
all 17095
+ 2217 1
= 17097 5
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17096 17102
imp 17103 89
imp 17104 89
imp 315 17105
imp 17106 89
imp 17107 89
all 17108
+ 1771 1
= 17110 5
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 357 17115
imp 17116 89
imp 17117 89
imp 315 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
spec 367 113 2361
spec 17123 5 17124
imp 803 266
imp 1372 17126
all 17127
all 17128
imp 17129 89
imp 1425 17130
imp 17131 89
imp 17132 89
all 17133
imp 17134 89
imp 17135 89
all 17136
imp 17137 89
imp 770 721
imp 754 17139
all 17140
all 17141
imp 17142 89
all 17143
imp 6924 354
imp 315 17145
all 17146
imp 803 721
imp 1372 17148
all 17149
all 17150
imp 17151 89
all 17152
imp 17153 89
imp 2588 17154
imp 17147 17155
imp 315 17156
imp 16420 721
imp 582 17158
all 17159
all 17160
imp 17161 89
all 17162
imp 17163 89
imp 2598 17164
imp 357 17165
imp 315 17166
all 17167
= 1035 592
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
imp 589 17173
imp 17174 89
imp 17175 721
imp 582 17176
all 17177
all 17178
imp 17179 89
all 17180
imp 17181 89
imp 15147 17182
imp 357 17183
imp 315 17184
all 17185
all 17186
spec 734 127 2361
spec 17187 112 17188
spec 17168 17 17189
spec 17157 1 17190
mp 315 17191 2361
mp 17096 17192 2361
= 2561 2217
imp 17194 89
all 17195
imp 17196 89
= 1104 1771
imp 17198 89
all 17199
imp 17200 89
imp 17114 2588
imp 17201 17202
spec 2601 4967 2602
spec 17203 1 17204
= 4967 4967
spec 17195 5 2361
refl 4967
law 17208
mp 17206 17207 17209
intro 17210
mp 17197 17205 17211
mp 17101 17212 2361
mp 4174 17193 17213
imp 16420 266
imp 969 17215
all 17216
all 17217
imp 17218 89
imp 9336 17219
imp 17220 89
imp 17221 89
all 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
= 633 15975
imp 17228 89
all 17229
imp 17230 89
* 1 15975
+ 17232 127
= 5 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17231 17238
imp 17239 89
= 127 16077
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
imp 16075 17245
imp 17246 89
= 112 16077
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
imp 16075 17252
imp 17253 89
imp 17247 17254
imp 1372 17255
all 17256
all 17257
imp 17258 89
imp 17240 17259
imp 17260 89
imp 17261 89
all 17262
imp 6924 487
imp 315 17264
all 17265
= 8 583
imp 17267 89
all 17268
imp 17269 89
imp 17270 568
imp 315 17271
all 17272
* 844 127
s 17274
= 169 17275
imp 17276 89
all 17277
imp 17278 89
* 1 17275
+ 17280 17
= 5 17281
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
imp 17279 17286
imp 17287 89
= 435 592
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
imp 589 17293
imp 17294 89
imp 17295 606
imp 969 17296
all 17297
all 17298
imp 17299 89
imp 17288 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 350 17305
imp 17273 17306
imp 564 17307
imp 350 439
imp 315 17309
all 17310
= 5 15270
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 15269 17316
imp 17317 89
= 583 763
imp 17319 89
all 17320
imp 17321 89
imp 17322 89
imp 760 17323
imp 17324 89
= 112 763
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 760 17330
imp 17331 89
imp 17325 17332
imp 582 17333
all 17334
all 17335
imp 17336 89
imp 17318 17337
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 434 17342
imp 17311 17343
imp 430 17344
all 17345
spec 622 1 2361
spec 621 5 17347
spec 17346 112 17348
spec 17308 17 17349
mp 311 17350 2361
mp 17266 17351 2361
= 17110 17
imp 17353 89
all 17354
imp 17355 89
= 113 1771
imp 17357 89
all 17358
imp 17359 89
= 128 4893
imp 17361 89
all 17362
imp 17363 89
+ 4893 1
= 17365 5
imp 17366 89
all 17367
imp 17368 89
imp 17369 706
imp 17364 17370
all 4979
spec 125 17 2361
spec 17372 2217 17373
spec 17371 5 17374
= 5512 2217
spec 17358 435 2361
spec 5607 435 5608
mp 17376 17377 17378
intro 17379
mp 17360 17375 17380
mp 17356 17381 2361
mp 117 17352 17382
= 2363 940
imp 17384 89
all 17385
imp 17386 89
+ 945 583
= 17 17388
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
imp 17387 17393
imp 17394 89
imp 16443 266
imp 934 17396
all 17397
all 17398
imp 17399 89
imp 17395 17400
imp 17401 89
imp 17402 89
all 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
spec 17406 1 2361
imp 803 17254
imp 1372 17410
all 17411
all 17412
imp 17413 89
imp 17240 17414
imp 17415 89
spec 17222 17 2361
mp 17240 2361 2361
= 435 16352
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
imp 16350 17423
imp 17424 89
= 127 16352
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 16350 17430
imp 17431 89
imp 17425 17432
imp 7381 17433
= 435 763
imp 17435 89
all 17436
imp 17437 89
imp 17438 89
imp 760 17439
imp 17440 89
imp 17325 17441
imp 934 17442
all 17443
spec 17444 5 2361
spec 17434 1 17445
mp 1372 17446 2361
* 369 794
s 17448
= 7 17449
imp 17450 89
all 17451
imp 17452 89
* 1 17449
+ 17454 5
= 894 17455
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 17453 17460
imp 17461 89
imp 17462 17425
imp 7381 17463
imp 16443 17325
imp 934 17465
all 17466
spec 17467 5 2361
spec 17464 1 17468
mp 1372 17469 2361
mp 803 17470 2361
mp 17247 17447 17471
intro 17472
intro 17473
gen 17474
gen 17475
mp 17413 17418 17476
intro 17477
mp 17416 17417 17478
intro 17479
mp 17224 17409 17480
intro 17481
intro 17482
mp 17258 2361 2361
intro 17484
intro 17485
mp 17260 2361 17486
intro 17487
dne 17488
mp 17258 17483 17489
intro 17490
intro 17418
intro 17492
mp 17260 2361 17493
intro 17494
dne 17495
mp 17240 17491 17496
intro 17497
mp 17261 17498 2361
mp 17408 2361 17499
intro 17500
gen 17501
mp 17263 17383 17502
intro 17503
dne 17504
mp 17227 2361 17505
intro 17506
gen 17507
mp 17144 17214 17508
intro 17509
dne 17510
intro 17511
mp 17101 2361 2361
intro 17513
intro 17514
mp 17103 2361 17515
intro 17516
dne 17517
mp 17101 17512 17518
intro 17519
mp 17096 2361 2361
intro 17521
intro 17522
mp 17103 2361 17523
intro 17524
dne 17525
mp 17096 17520 17526
intro 17527
mp 17104 2361 2361
intro 17529
intro 17530
mp 17106 2361 17531
intro 17532
dne 17533
mp 17104 17528 17534
intro 17535
mp 315 2361 2361
intro 17537
intro 17538
mp 17106 2361 17539
intro 17540
dne 17541
mp 315 17536 17542
intro 17543
mp 17107 17544 2361
mp 17138 2361 17545
intro 17546
gen 17547
mp 17109 17125 17548
intro 17549
dne 17550
gen 17551
gen 17552
gen 17553
gen 17554
mp 787 17093 17555
intro 17556
= 169 127
imp 17558 89
all 17559
imp 17560 89
imp 770 17254
imp 17561 17562
all 17563
all 17564
imp 17565 89
all 17566
imp 17567 89
imp 350 17568
all 17569
spec 17569 5 2361
spec 92 5 2361
mp 9287 17571 17572
intro 17573
= 169 632
imp 17575 89
all 17576
imp 17577 89
imp 17578 17562
all 17579
all 17580
imp 17581 89
all 17582
imp 17583 89
imp 494 17584
imp 17569 17585
all 17586
imp 251 722
all 17588
all 17589
imp 17590 89
all 17591
imp 17592 89
imp 15559 17593
ind 17569
= 0 259
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
imp 257 17600
imp 17601 89
imp 16084 17602
imp 251 17603
all 17604
all 17605
spec 17591 0 2361
imp 97 15151
imp 15592 17608
spec 15156 0 15157
spec 17609 5 17610
mp 251 17611 2361
spec 97 5 2361
mp 15559 17612 17613
mp 9282 15939 17614
intro 17615
dne 17616
intro 17617
intro 17618
gen 17619
gen 17620
mp 17606 17607 17621
intro 17622
intro 17623
mp 17594 17595 17624
mp 350 2361 2361
= 169 634
imp 17627 89
all 17628
imp 17629 89
imp 803 606
imp 17630 17631
all 17632
all 17633
imp 17634 89
all 17635
imp 17636 89
imp 16359 89
all 17638
imp 770 89
all 17640
imp 17641 89
= 794 259
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
imp 257 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
all 17652
spec 406 435 2361
spec 17653 127 17654
spec 17642 5 17655
imp 16420 17332
imp 848 17657
all 17658
all 17659
imp 17660 89
all 17661
imp 17662 89
* 632 435
s 17664
= 169 17665
imp 17666 89
all 17667
imp 17668 89
* 1 17665
+ 17670 17
= 5 17671
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 17669 17676
imp 17677 89
imp 17441 17332
imp 754 17679
all 17680
all 17681
imp 17682 89
imp 17678 17683
imp 17684 89
imp 17685 89
all 17686
= 302 435
imp 17688 89
all 17689
imp 17690 89
= 59 583
imp 17692 89
all 17693
imp 17694 89
imp 6924 17695
imp 315 17696
all 17697
* 634 583
s 17699
= 169 17700
imp 17701 89
all 17702
imp 17703 89
* 1 17700
+ 17705 17
= 5 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17704 17711
imp 17712 89
= 583 796
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 793 17718
imp 17719 89
= 112 796
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 793 17725
imp 17726 89
imp 17720 17727
imp 1372 17728
all 17729
all 17730
imp 17731 89
imp 17713 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
imp 6924 17737
imp 17698 17738
imp 17691 17739
= 302 583
imp 17741 89
all 17742
imp 17743 89
= 59 590
imp 17745 89
all 17746
imp 17747 89
imp 350 17748
imp 315 17749
all 17750
= 5 16928
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
imp 16927 17756
imp 17757 89
= 590 16413
imp 17759 89
all 17760
imp 17761 89
imp 17762 89
imp 16411 17763
imp 17764 89
= 112 16413
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
imp 16411 17770
imp 17771 89
imp 17765 17772
imp 582 17773
all 17774
all 17775
imp 17776 89
imp 17758 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17270 17782
imp 17751 17783
imp 17744 17784
all 17785
= 761 592
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 589 17791
imp 17792 89
imp 17793 606
imp 582 17794
all 17795
all 17796
imp 17797 89
imp 578 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 350 17803
imp 571 17804
imp 564 17805
all 17806
all 17807
spec 622 5 2361
spec 17808 112 17809
spec 17786 17 17810
spec 17740 1 17811
mp 430 17812 2361
imp 6421 17695
imp 315 17814
spec 17815 1 2361
mp 315 17816 2361
imp 4174 108
imp 8022 17818
spec 125 1 2361
spec 124 112 17820
spec 17819 435 17821
mp 434 17822 2361
mp 4185 17823 2361
mp 17270 17817 17824
intro 17825
intro 17826
gen 17827
mp 442 17813 17828
= 2369 127
imp 17830 89
all 17831
imp 17832 89
imp 15147 108
imp 4326 17834
spec 124 583 17820
spec 17835 112 17836
* 632 590
s 17838
= 7 17839
imp 17840 89
all 17841
imp 17842 89
* 1 17839
+ 17844 5
= 761 17845
imp 17846 89
all 17847
imp 17848 89
imp 17849 89
imp 17843 17850
imp 17851 89
= 8 761
imp 17853 89
all 17854
imp 17855 89
imp 17852 17856
= 8 794
imp 17858 89
all 17859
imp 17860 89
imp 803 17861
all 17862
= 8 894
imp 17864 89
all 17865
imp 17866 89
imp 16916 17867
all 17868
all 17869
spec 627 583 2361
spec 17870 435 17871
spec 17863 17 17872
spec 17857 1 17873
mp 16359 17874 2361
mp 6421 17837 17875
mp 17833 17876 2361
mp 434 17829 17877
imp 16443 17727
imp 10513 17879
all 17880
all 17881
imp 17882 89
all 17883
imp 17884 89
spec 17883 1 2361
= 5 435
imp 17887 89
= 583 17029
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17028 17893
imp 17894 89
= 127 17029
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
imp 17028 17900
imp 17901 89
imp 17895 17902
imp 5916 17903
= 435 16413
imp 17905 89
all 17906
imp 17907 89
imp 17908 89
imp 16411 17909
imp 17910 89
imp 17765 17911
imp 969 17912
all 17913
spec 17914 5 2361
spec 17904 1 17915
mp 754 17916 2361
* 369 894
s 17918
= 7 17919
imp 17920 89
all 17921
imp 17922 89
* 1 17919
+ 17924 5
= 1035 17925
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 17923 17930
imp 17931 89
imp 17932 17895
imp 5916 17933
imp 16467 17765
imp 969 17935
all 17936
spec 17937 5 2361
spec 17934 1 17938
mp 754 17939 2361
mp 16420 17940 2361
mp 17441 17917 17941
intro 17942
spec 16559 435 16560
spec 16566 435 16567
mp 848 17945 2361
mp 5668 17944 17946
mp 17888 17947 2361
mp 754 17943 17948
mp 17332 2361 17949
intro 17950
* 6 761
s 17952
= 169 17953
imp 17954 89
all 17955
imp 17956 89
* 1 17953
+ 17958 17
= 127 17959
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
imp 17957 17964
imp 17965 89
subst 7459 5 435 2361 7543
* 844 794
s 17968
= 7 17969
imp 17970 89
all 17971
imp 17972 89
* 1 17969
+ 17974 5
= 894 17975
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 17973 17980
imp 17981 89
* 938 761
s 17983
= 7 17984
imp 17985 89
all 17986
imp 17987 89
* 1 17984
+ 17989 5
= 127 17990
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
imp 17988 17995
imp 17996 89
= 633 17969
imp 17998 89
all 17999
imp 18000 89
+ 17974 127
= 894 18002
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
imp 18001 18007
imp 18008 89
* 938 894
s 18010
= 902 18011
imp 18012 89
all 18013
imp 18014 89
* 1 18011
+ 18016 435
= 1035 18017
imp 18018 89
all 18019
imp 18020 89
imp 18021 89
imp 18015 18022
imp 18023 89
= 7 18011
imp 18025 89
all 18026
imp 18027 89
+ 18016 5
= 1035 18029
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 18028 18034
imp 18035 89
imp 18036 9661
imp 18024 18037
* 903 1035
s 18039
= 169 18040
imp 18041 89
all 18042
imp 18043 89
* 1 18040
+ 18045 17
= 1156 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
imp 18044 18051
imp 18052 89
= 7 18040
imp 18054 89
all 18055
imp 18056 89
+ 18045 5
= 1156 18058
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 18057 18063
imp 18064 89
imp 18065 104
imp 18053 18066
all 18067
* 369 1156
s 18069
= 169 18070
imp 18071 89
all 18072
imp 18073 89
* 1 18070
+ 18075 17
= 1119 18076
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
imp 18074 18081
imp 18082 89
= 7 18070
imp 18084 89
all 18085
imp 18086 89
+ 18075 5
= 1119 18088
imp 18089 89
all 18090
imp 18091 89
imp 18092 89
imp 18087 18093
imp 18094 89
imp 18095 104
imp 18083 18096
all 18097
all 18098
= 1148 533
imp 18100 89
all 18101
imp 18102 89
imp 18103 89
imp 531 18104
imp 18105 89
= 1148 688
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
imp 687 18111
imp 18112 89
imp 18113 104
imp 18106 18114
all 18115
all 18116
all 18117
spec 701 794 2361
spec 18118 761 18119
spec 18099 435 18120
spec 18068 112 18121
spec 18038 1 18122
mp 18009 18123 2361
mp 17982 18124 2361
subst 17997 112 1 18125 2361
intro 18126
* 6 894
s 18128
= 169 18129
imp 18130 89
all 18131
imp 18132 89
* 1 18129
+ 18134 17
= 1035 18135
imp 18136 89
all 18137
imp 18138 89
imp 18139 89
imp 18133 18140
imp 18141 89
subst 14411 435 5 17967 14472
subst 18142 5 435 18143 2361
mp 17982 18127 18144
subst 17966 435 5 17967 18145
mp 17332 2361 18146
intro 18147
mp 17888 17951 18148
intro 18149
dne 18150
intro 18151
intro 18152
gen 18153
gen 18154
mp 17660 17886 18155
intro 18156
intro 18157
mp 17682 2361 2361
intro 18159
intro 18160
mp 17684 2361 18161
intro 18162
dne 18163
mp 17682 18158 18164
intro 18165
mp 17678 2361 2361
intro 18167
intro 18168
mp 17684 2361 18169
intro 18170
dne 18171
mp 17678 18166 18172
intro 18173
mp 17685 18174 2361
mp 17885 2361 18175
intro 18176
gen 18177
mp 17687 17878 18178
intro 18179
dne 18180
mp 17663 2361 18181
intro 18182
gen 18183
mp 17639 17656 18184
intro 18185
dne 18186
mp 17637 2361 18187
intro 18188
gen 18189
mp 17567 17626 18190
intro 18191
dne 18192
intro 18193
= 25 168
imp 18195 89
all 18196
imp 18197 89
imp 186 108
imp 18198 18199
spec 124 193 17820
spec 18200 17 18201
spec 102 1 2361
mp 102 18202 18203
mp 494 18204 2361
mp 350 18194 18205
intro 18206
intro 18207
gen 18208
mp 17587 17625 18209
mp 17570 17574 18210
intro 18211
intro 18212
intro 18213
gen 18214
gen 18215
gen 18216
gen 18217
mp 735 17557 18218
intro 18219
+ 541 5
= 18221 435
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
imp 687 18226
imp 18227 89
+ 541 17
= 18229 435
imp 18230 89
all 18231
imp 18232 89
imp 18233 89
imp 531 18234
imp 18235 89
= 736 17665
imp 18237 89
all 18238
imp 18239 89
* 17665 1
+ 18241 112
= 18242 583
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
imp 18240 18247
imp 18248 89
= 7 17665
imp 18250 89
all 18251
imp 18252 89
+ 18241 5
= 18254 583
imp 18255 89
all 18256
imp 18257 89
imp 18258 89
imp 18253 18259
imp 18260 89
imp 18261 4635
imp 18249 18262
* 17700 1
+ 18264 17
= 18265 590
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
imp 17704 18270
imp 18271 89
= 7 17700
imp 18273 89
all 18274
imp 18275 89
+ 18264 5
= 18277 590
imp 18278 89
all 18279
imp 18280 89
imp 18281 89
imp 18276 18282
imp 18283 89
imp 18284 104
imp 18272 18285
all 18286
= 658 761
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 657 18292
imp 18293 89
= 375 761
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
imp 373 18299
imp 18300 89
imp 18301 104
imp 18294 18302
all 18303
all 18304
spec 677 127 2361
spec 18305 252 18306
spec 18287 5 18307
spec 18263 1 18308
+ 17670 5
= 583 18310
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 18253 18315
imp 18316 89
imp 18317 18261
* 585 1
+ 18319 5
= 18320 590
imp 18321 89
all 18322
imp 18323 89
imp 18324 89
imp 589 18325
imp 18326 89
imp 599 18327
all 18328
= 761 259
imp 18330 89
all 18331
imp 18332 89
imp 18333 89
imp 257 18334
imp 18335 89
= 389 761
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
imp 257 18341
imp 18342 89
imp 18336 18343
all 18344
all 18345
spec 682 127 2361
spec 18346 112 18347
spec 18329 17 18348
spec 18318 5 18349
mp 540 18350 2361
mp 18236 18309 18351
spec 18318 1 18349
mp 695 18353 2361
mp 18228 18352 18354
intro 18355
intro 18356
gen 18357
gen 18358
gen 18359
gen 18360
gen 18361
mp 702 18220 18362
intro 18363
mp 257 2361 2361
intro 18365
intro 18366
mp 265 2361 18367
intro 18368
dne 18369
mp 257 2361 18370
mp 263 2361 2361
intro 18372
intro 18373
mp 265 2361 18374
intro 18375
dne 18376
spec 18231 1 2361
* 499 5
+ 18379 17
= 18380 1
subst 14476 127 259 2361 14613
= 18380 42
= 541 532
spec 66 253 2361
spec 18384 1 18385
refl 389
law 18387
subst 18383 388 258 18386 18388
subst 18381 259 127 18382 18389
mp 390 18378 18390
intro 18391
mp 18233 2361 18392
intro 18393
gen 18394
mp 262 18377 18395
intro 18396
dne 18397
mp 393 18371 18398
intro 18399
intro 18400
gen 18401
gen 18402
gen 18403
gen 18404
mp 683 18364 18405
intro 18406
imp 644 89
all 18408
+ 639 17
= 640 18410
= 6452 5606
imp 18412 9571
spec 14597 17 14598
spec 18413 639 18414
+ 11808 127
= 18416 1
+ 10701 112
+ 11808 112
= 18418 18419
imp 350 4635
imp 121 18421
spec 214 5 2361
spec 18422 1 18423
= 736 634
imp 18425 89
all 18426
imp 18427 89
+ 1376 112
= 18429 583
+ 10701 127
= 18431 583
imp 18432 204
imp 18430 18433
imp 8260 18434
+ 973 127
= 18436 590
+ 12205 435
= 18438 590
imp 18439 204
imp 18437 18440
imp 8349 18441
all 18442
= 2363 903
imp 18444 89
all 18445
imp 18446 89
+ 939 435
= 18448 761
+ 12045 17
= 18450 761
imp 18451 204
imp 18449 18452
imp 18447 18453
all 18454
all 18455
+ 904 112
= 18457 794
* 903 1
+ 18459 17
= 18460 794
imp 18461 204
imp 18458 18462
imp 8816 18463
all 18464
all 18465
all 18466
= 640 894
= 643 894
imp 18469 204
imp 18468 18470
imp 638 18471
all 18472
all 18473
all 18474
all 18475
spec 652 435 2361
spec 18476 127 18477
spec 18467 17 18478
spec 18456 112 18479
spec 18443 1 18480
spec 18435 5 18481
mp 18428 18482 2361
mp 644 18483 2361
mp 641 18484 2361
mp 108 18424 18485
= 18416 583
= 18418 583
imp 18488 350
imp 18487 18489
imp 6977 18490
+ 973 435
= 18492 590
+ 12205 127
= 18494 590
imp 18495 204
imp 18493 18496
imp 7036 18497
all 18498
+ 939 583
= 18500 761
imp 18501 18452
imp 8714 18502
all 18503
all 18504
spec 18467 112 18478
spec 18505 17 18506
spec 18499 5 18507
spec 18491 1 18508
mp 638 18509 2361
mp 641 18510 2361
mp 644 18511 2361
mp 204 18486 18512
subst 7459 5 1 18513 7543
subst 6473 1 5 18514 6744
refl 18410
law 18516
subst 18420 5 1 18515 18517
= 1 18429
refl 643
law 18520
subst 18519 643 435 2361 18521
subst 14460 643 18410 18518 18522
subst 18417 435 18410 18523 2361
mp 18411 18415 18524
mp 8510 2361 18525
intro 18526
gen 18527
mp 18409 2361 18528
intro 18529
dne 18530
mp 37 2361 18531
intro 18532
gen 18533
mp 661 2361 18534
intro 18535
dne 18536
intro 18537
mp 669 2361 2361
intro 18539
intro 18540
mp 671 2361 18541
intro 18542
dne 18543
mp 669 18538 18544
intro 18545
mp 373 2361 2361
intro 18547
intro 18548
mp 671 2361 18549
intro 18550
dne 18551
mp 373 18546 18552
intro 18553
mp 672 18554 2361
intro 18555
mp 662 2361 2361
intro 18557
intro 18558
mp 664 2361 18559
intro 18560
dne 18561
mp 662 18556 18562
intro 18563
mp 657 2361 2361
intro 18565
intro 18566
mp 664 2361 18567
intro 18568
dne 18569
mp 657 18564 18570
intro 18571
mp 665 18572 2361
intro 18573
intro 18574
gen 18575
gen 18576
gen 18577
gen 18578
mp 678 18407 18579
intro 18580
s 18416
+ 18582 1
= 18583 18416
imp 18584 89
all 18585
imp 18586 89
spec 181 640 2361
+ 18429 1
= 18589 18416
imp 18590 89
all 18591
imp 18592 89
= 18583 18429
imp 18594 89
all 18595
imp 18596 89
+ 11811 435
s 18598
+ 18599 1
+ 11807 127
= 18600 18601
imp 18602 89
all 18603
imp 18604 89
+ 18601 1
= 18606 5
imp 18607 89
all 18608
imp 18609 89
= 18600 5
imp 18611 89
all 18612
imp 18613 89
imp 18610 18614
imp 18605 18615
* 938 127
+ 18617 583
s 18618
+ 18619 1
= 18620 17
imp 18621 89
all 18622
imp 18623 89
= 18620 5
imp 18625 89
all 18626
imp 18627 89
imp 108 18628
imp 18624 18629
all 18630
s 640
spec 125 18632 2361
spec 18631 643 18633
spec 18616 640 18634
+ 11808 634
+ 18636 1
= 18637 18429
imp 18638 89
all 18639
imp 18640 89
= 18583 18636
imp 18642 89
all 18643
imp 18644 89
+ 11811 844
= 18600 18646
imp 18647 89
all 18648
imp 18649 89
+ 18646 1
= 18651 5
imp 18652 89
all 18653
imp 18654 89
imp 18655 18614
imp 18650 18656
+ 639 632
spec 18631 18658 18633
spec 18657 643 18659
+ 11808 632
+ 18661 1
= 18662 18636
imp 18663 89
all 18664
imp 18665 89
= 18583 18661
imp 18667 89
all 18668
imp 18669 89
+ 11811 634
= 18600 18671
imp 18672 89
all 18673
imp 18674 89
+ 18671 1
= 18676 5
imp 18677 89
all 18678
imp 18679 89
imp 18680 18614
imp 18675 18681
+ 639 369
spec 18631 18683 18633
spec 18682 18658 18684
= 18632 18683
= 18582 1
imp 18687 18614
spec 110 18632 2361
spec 18688 18683 18689
= 1 18661
addS 639 112
law 18692
refl 18683
law 18694
subst 18691 18683 18632 18693 18695
mp 18686 18690 18696
mp 18670 18685 18697
+ 11808 1
= 18699 11808
imp 18700 89
all 18701
imp 18702 89
+ 11811 1
= 18704 11811
imp 18705 89
all 18706
imp 18707 89
+ 11811 5
= 18676 18709
imp 18710 89
all 18711
imp 18712 89
imp 6919 18713
imp 18708 18714
+ 18617 1
= 18716 18617
imp 18717 89
all 18718
imp 18719 89
+ 18617 17
+ 18721 1
+ 18617 5
= 18722 18723
imp 18724 89
all 18725
imp 18726 89
imp 108 18727
imp 18720 18728
all 18729
+ 16731 1
= 18731 112
imp 18732 89
all 18733
imp 18734 89
+ 16731 17
+ 18736 1
= 18737 135
imp 18738 89
all 18739
imp 18740 89
imp 108 18741
imp 18735 18742
all 18743
all 18744
spec 144 639 2361
spec 18745 639 18746
spec 18730 369 18747
spec 18715 632 18748
spec 92 639 2361
mp 18703 18749 18750
mp 638 18751 2361
mp 18666 18698 18752
mp 18645 18660 18753
+ 1376 1
= 18755 18429
imp 18756 89
all 18757
imp 18758 89
= 18637 1376
imp 18760 89
all 18761
imp 18762 89
= 18651 11807
imp 18764 89
all 18765
imp 18766 89
+ 11807 1
= 18768 5
imp 18769 89
all 18770
imp 18771 89
imp 18772 18655
imp 18767 18773
+ 18617 938
+ 18775 1
= 18776 17
imp 18777 89
all 18778
imp 18779 89
= 18776 5
imp 18781 89
all 18782
imp 18783 89
imp 108 18784
imp 18780 18785
all 18786
spec 125 18658 2361
spec 18787 642 18788
spec 18774 643 18789
* 634 168
+ 18791 1
= 18792 1376
imp 18793 89
all 18794
imp 18795 89
= 18637 18791
imp 18797 89
all 18798
imp 18799 89
* 844 369
= 18651 18801
imp 18802 89
all 18803
imp 18804 89
+ 18801 1
= 18806 5
imp 18807 89
all 18808
imp 18809 89
imp 18810 18655
imp 18805 18811
* 632 6
spec 18787 18813 18788
spec 18812 642 18814
= 18658 18813
= 18636 1
imp 18817 18655
spec 110 18658 2361
spec 18818 18813 18819
= 1 18791
mulS 632 5
law 18822
refl 18813
law 18824
subst 18821 18813 18658 18823 18825
mp 18816 18820 18826
mp 18800 18815 18827
= 18806 973
imp 18829 89
all 18830
imp 18831 89
imp 15151 18832
imp 15314 18833
= 1097 938
imp 18835 89
all 18836
imp 18837 89
+ 10704 1
= 18839 939
imp 18840 89
all 18841
imp 18842 89
imp 108 18843
imp 18838 18844
all 18845
* 903 17
+ 18847 1
= 18848 148
imp 18849 89
all 18850
imp 18851 89
imp 108 18852
imp 7345 18853
all 18854
all 18855
spec 157 632 2361
spec 18856 632 18857
spec 18846 6 18858
spec 18834 1 18859
mp 15310 18860 15348
mp 186 18861 2361
mp 18796 18828 18862
mp 18763 18790 18863
= 643 643
spec 18757 17 2361
mp 18865 18866 18521
intro 18867
mp 18759 18864 18868
mp 18641 18754 18869
mp 18597 18635 18870
= 643 640
= 18429 1
imp 18873 18610
spec 110 643 2361
spec 18874 640 18875
= 1 18416
refl 640
law 18878
subst 18877 640 435 2361 18879
subst 18873 435 640 18880 2361
mp 18872 18876 18881
mp 18593 18871 18882
mp 18587 18588 18883
intro 18884
mp 186 18885 15546
intro 18886
dne 18887
intro 18888
intro 18889
intro 18890
gen 18891
gen 18892
gen 18893
gen 18894
gen 18895
gen 18896
mp 653 18581 18897
intro 18898
imp 6473 89
spec 210 1 2361
spec 209 5 18901
imp 358 350
spec 206 5 2361
spec 18903 1 18904
mp 200 18905 2361
mp 204 18902 18906
subst 6473 1 5 2361 6744
mp 104 4638 18908
mp 108 2361 18909
intro 18910
mp 18900 18907 18911
intro 18912
gen 18913
gen 18914
mp 631 18899 18915
intro 18916
+ 5 258
= 18918 127
spec 8020 258 2361
* 5 499
+ 17 18921
= 18922 1
= 25 42
spec 15 5 2361
spec 18924 258 18925
subst 18923 259 127 18382 18926
mp 18919 18920 18927
intro 18928
mp 8022 2361 18929
intro 18930
gen 18931
mp 262 18377 18932
intro 18933
dne 18934
intro 18935
gen 18936
gen 18937
gen 18938
gen 18939
mp 628 18917 18940
intro 18941
* 6 435
s 18943
* 18944 1
* 17665 17
s 18946
= 18945 18947
imp 18948 89
all 18949
imp 18950 89
imp 4787 18951
all 18952
imp 18953 89
all 18954
imp 204 439
imp 315 18956
all 18957
* 6 583
s 18959
* 18960 1
* 16346 17
s 18962
= 18961 18963
imp 18964 89
all 18965
imp 18966 89
imp 494 18967
all 18968
imp 18969 89
all 18970
imp 18971 89
imp 18958 18972
imp 430 18973
spec 513 17 2361
spec 18974 5 18975
mp 564 18976 2361
mp 571 18977 2361
+ 17670 112
= 5 18979
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
imp 18240 18984
imp 18985 89
imp 770 17332
imp 754 18987
all 18988
all 18989
imp 18990 89
imp 18986 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
s 18379
* 498 435
+ 18998 17
* 18997 18999
+ 435 19000
= 19001 533
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
imp 531 19006
imp 19007 89
* 17700 112
s 19009
* 17699 590
+ 19011 127
* 19010 19012
+ 590 19013
= 19014 592
imp 19015 89
all 19016
imp 19017 89
imp 19018 89
imp 589 19019
imp 19020 89
imp 599 19021
imp 582 19022
all 19023
all 19024
imp 19025 89
imp 19008 19026
imp 19027 89
s 388
* 252 127
+ 19030 5
* 19029 19031
+ 127 19032
spec 18994 19033 2361
= 25 498
imp 19035 89
all 19036
imp 19037 89
imp 121 16565
spec 175 5 2361
spec 19039 252 19040
= 128 498
imp 19042 89
all 19043
imp 19044 89
imp 4174 121
imp 2304 19046
imp 108 706
imp 4973 19048
all 19049
spec 125 5 2361
spec 19050 112 19051
spec 19047 252 19052
mp 7989 19053 2361
+ 16247 1
= 19055 498
imp 19056 89
all 19057
imp 19058 89
= 128 16247
imp 19060 89
all 19061
imp 19062 89
* 51 435
= 2561 19064
imp 19065 89
all 19066
imp 19067 89
+ 19064 1
= 19069 5
imp 19070 89
all 19071
imp 19072 89
imp 19073 4174
imp 19068 19074
spec 4986 11836 4987
spec 19075 252 19076
= 112 11836
imp 9661 4174
spec 110 112 2361
spec 19079 11836 19080
= 1 16247
spec 56 112 2361
refl 11836
law 19084
subst 19082 11836 112 19083 19085
mp 19078 19081 19086
mp 19063 19077 19087
= 19069 639
imp 19089 89
all 19090
imp 19091 89
imp 4174 19092
imp 10563 19093
= 302 634
imp 19095 89
all 19096
imp 19097 89
+ 11833 1
= 19099 1376
imp 19100 89
all 19101
imp 19102 89
imp 108 19103
imp 19098 19104
all 19105
= 19099 148
imp 19107 89
all 19108
imp 19109 89
imp 108 19110
imp 564 19111
all 19112
all 19113
spec 157 51 2361
spec 19114 168 19115
spec 19106 112 19116
spec 19094 112 19117
mp 10559 19118 10572
spec 92 112 2361
mp 3372 19119 19120
mp 19059 19088 19121
mp 19045 19054 19122
mp 19038 19041 19123
mp 531 2361 19124
* 1 19031
+ 19126 127
* 19127 253
+ 19128 5
= 19033 19129
spec 19003 19127 2361
s 541
* 19132 18999
+ 435 19133
* 1 18999
+ 19135 435
* 19136 499
+ 19137 17
= 19134 19138
s 18241
* 17664 583
+ 19141 5
* 19140 19142
+ 583 19143
* 1 19142
+ 19145 583
* 19146 17665
+ 19147 5
= 19144 19148
all 19149
s 18264
* 17699 17
+ 19152 5
* 19151 19153
+ 17 19154
* 1 19153
+ 19156 17
* 19157 17700
+ 19158 5
= 19155 19159
all 19160
all 19161
spec 526 252 2361
spec 19162 127 19163
spec 19150 5 19164
spec 19139 1 19165
mp 19130 19131 19166
intro 19167
mp 19005 19125 19168
intro 19169
mp 19008 2361 19170
= 18319 19013
imp 19172 89
all 19173
imp 19174 89
* 16891 1
= 19176 5
imp 19177 89
all 19178
imp 19179 89
+ 761 5
= 19181 16928
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
imp 16927 19186
imp 19187 89
imp 19180 19188
imp 16935 19189
+ 19141 112
* 18947 19191
= 169 16937
imp 19193 89
all 19194
imp 19195 89
+ 16942 17
= 794 19197
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 19196 19202
imp 19203 89
* 16937 1
= 19205 5
imp 19206 89
all 19207
imp 19208 89
+ 794 5
= 19210 19197
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 19196 19215
imp 19216 89
imp 19209 19217
imp 19204 19218
all 19219
= 169 17449
imp 19221 89
all 19222
imp 19223 89
+ 17454 17
= 894 19225
imp 19226 89
all 19227
imp 19228 89
imp 19229 89
imp 19224 19230
imp 19231 89
* 17449 1
= 19233 5
imp 19234 89
all 19235
imp 19236 89
+ 894 5
= 19238 19225
imp 19239 89
all 19240
imp 19241 89
imp 19242 89
imp 19224 19243
imp 19244 89
imp 19237 19245
imp 19232 19246
all 19247
all 19248
= 1035 533
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 531 19254
imp 19255 89
+ 1035 5
= 19257 533
imp 19258 89
all 19259
imp 19260 89
imp 19261 89
imp 531 19262
imp 19263 89
imp 545 19264
imp 19256 19265
all 19266
all 19267
all 19268
spec 559 583 2361
spec 19269 435 19270
spec 19249 5 19271
spec 19220 1 19272
spec 19190 19192 19273
mp 599 19274 2361
= 18319 19010
imp 19276 89
all 19277
imp 19278 89
* 844 590
s 19280
* 19281 127
s 19282
= 19176 19283
imp 19284 89
all 19285
imp 19286 89
* 19283 5
= 19176 19288
imp 19289 89
all 19290
imp 19291 89
imp 19287 19292
= 19205 17
imp 19294 89
all 19295
imp 19296 89
= 19205 69
imp 19298 89
all 19299
imp 19300 89
imp 19297 19301
all 19302
spec 335 18944 2361
spec 19303 18947 19304
spec 19293 19191 19305
* 6 590
s 19307
* 19308 1
= 19309 19283
imp 19310 89
all 19311
imp 19312 89
imp 5483 19313
spec 19314 5 2361
mp 582 19315 2361
mp 19279 19306 19316
mp 19175 19275 19317
intro 19318
intro 19319
gen 19320
gen 19321
mp 19025 19171 19322
intro 19323
mp 19028 19034 19324
intro 19325
mp 18996 2361 19326
intro 19327
gen 19328
mp 18955 18978 19329
intro 19330
dne 19331
intro 19332
intro 19333
intro 19334
gen 19335
gen 19336
gen 19337
gen 19338
mp 623 18942 19339
intro 19340
mp 531 2361 2361
intro 19342
intro 19343
mp 539 2361 19344
intro 19345
dne 19346
mp 531 2361 19347
mp 537 2361 2361
intro 19349
intro 19350
mp 539 2361 19351
intro 19352
dne 19353
+ 583 17
= 19355 18979
imp 19356 89
all 19357
imp 19358 89
= 18241 17
imp 19360 89
all 19361
+ 17705 127
= 1467 19363
imp 19364 89
all 19365
imp 19366 89
* 8 17665
+ 19368 112
= 19355 19369
spec 19365 8 2361
* 18 17700
+ 19372 127
= 5606 19373
* 5 17665
+ 19375 112
subst 14298 583 19376 2361 14407
* 17 17700
+ 19378 127
+ 19379 1
= 19380 19373
* 17700 5
= 1 19382
refl 18241
law 19384
subst 19383 18241 17 2361 19385
subst 5696 17 18241 19386 6450
+ 19379 19382
= 19388 1
* 1 12454
+ 9686 112
+ 12455 19391
+ 5 19392
+ 12982 19393
+ 19390 19394
+ 1 19395
= 1 19373
= 19373 1
+ 12455 9686
+ 5 19399
+ 12982 19400
+ 19390 19401
+ 1 19402
+ 19403 112
+ 12475 9688
+ 17 19405
+ 10388 19406
+ 13689 19407
+ 5 19408
+ 19409 127
= 19410 1
+ 19402 112
+ 1 19412
+ 19408 127
+ 5 19414
= 19415 8
= 19414 1
+ 19401 112
+ 19390 19418
+ 19407 127
+ 13689 19420
+ 13689 1
= 19421 19422
= 19420 1
+ 19400 112
+ 12982 19425
+ 19406 127
+ 10388 19427
+ 10388 1
= 19428 19429
= 19427 1
+ 19399 112
+ 5 19432
+ 19405 127
+ 17 19434
= 19435 25
+ 19405 1
+ 9688 1
+ 12475 19438
= 19437 19439
+ 12612 5
+ 19441 1
+ 12612 8
= 19442 19443
all 19444
spec 23 12455 2361
spec 19445 9686 19446
spec 19440 112 19447
refl 19433
law 19449
subst 19436 19432 19392 19448 19450
+ 19406 1
+ 17 19437
= 19452 19453
+ 112 8
= 159 19455
all 19456
spec 23 5 2361
spec 19457 19399 19458
spec 19454 112 19459
subst 19431 19433 19393 19451 19460
refl 19426
law 19462
subst 19430 19425 19393 19461 19463
+ 19407 1
+ 10388 19452
= 19465 19466
+ 10390 5
+ 19468 1
+ 10390 8
= 19469 19470
all 19471
spec 23 12982 2361
spec 19472 19400 19473
spec 19467 112 19474
subst 19424 19426 19394 19464 19475
refl 19419
law 19477
subst 19423 19418 19394 19476 19478
+ 19408 1
+ 13689 19465
= 19480 19481
+ 13696 5
+ 19483 1
+ 13696 8
= 19484 19485
all 19486
spec 23 19390 2361
spec 19487 19401 19488
spec 19482 112 19489
subst 19417 19419 19395 19479 19490
refl 19413
law 19492
subst 19416 19412 19395 19491 19493
+ 19409 1
+ 5 19480
= 19495 19496
spec 23 1 2361
spec 22 19402 19498
spec 19497 112 19499
subst 19411 19413 19396 19494 19500
= 19373 6452
= 19372 1
+ 12454 435
+ 51 19504
* 13 19505
+ 5 17
+ 12446 583
+ 51 19508
* 19507 19509
= 19510 1
+ 19390 12982
+ 1 19512
+ 19513 19400
+ 13689 10388
+ 5 19515
+ 19516 19406
= 19517 1
+ 19512 19400
+ 1 19519
+ 19515 19406
+ 5 19521
= 19522 8
+ 19515 1
+ 13689 19429
= 19524 19525
spec 19487 12982 19488
spec 19526 19400 19527
refl 19520
law 19529
subst 19523 19519 19402 19528 19530
+ 19516 1
+ 5 19524
= 19532 19533
spec 22 19512 19498
spec 19534 19400 19535
subst 19518 19520 19403 19531 19536
* 1 19505
* 5 19505
+ 19538 19539
* 5 19509
* 17 19509
+ 19541 19542
= 19543 1
+ 19513 19539
+ 19516 19542
= 19546 19532
= 19542 1
* 5 19504
+ 9552 19549
* 17 51
* 17 19508
+ 19551 19552
= 19553 1
+ 5 19549
+ 17 19552
= 19556 25
+ 12446 1
* 17 19558
+ 12475 70
= 19559 19560
spec 13637 12454 13638
spec 19561 435 19562
refl 19555
law 19564
subst 19557 19549 19399 19563 19565
+ 1 19552
= 19553 19567
spec 53 5 2361
refl 19550
law 19570
subst 19568 9552 5 19569 19571
subst 19554 19555 19400 19566 19572
* 17 302
+ 19551 70
= 19574 19575
spec 13637 51 13638
spec 19576 19504 19577
subst 19548 19550 19400 19573 19578
refl 19545
law 19580
subst 19547 19539 19400 19579 19581
+ 1 19542
= 19543 19583
= 19541 1
* 1 19504
+ 52 19586
* 5 19508
+ 9552 19588
= 19589 1
+ 1 19586
+ 5 19588
= 19592 8
* 5 19558
+ 13689 59
= 19594 19595
spec 74 1 2361
spec 73 12454 19597
spec 19596 435 19598
refl 19591
law 19600
subst 19593 19586 19512 19599 19601
+ 1 19588
= 19589 19603
refl 19587
law 19605
subst 19604 52 1 9555 19606
subst 19590 19591 19513 19602 19607
* 5 302
+ 9552 59
= 19609 19610
spec 73 51 19597
spec 19611 19504 19612
subst 19585 19587 19513 19608 19613
refl 19540
law 19615
subst 19584 19538 19513 19614 19616
subst 19544 19545 19514 19582 19617
* 19507 1
+ 59 70
= 19619 19620
spec 80 1 2361
spec 79 5 19622
spec 19621 19505 19623
subst 19511 19540 19514 19618 19624
subst 19511 19514 19403 19537 19625
* 13 17665
* 19507 17700
= 19628 19619
= 17700 1
+ 19504 51
+ 19508 51
= 19632 1
+ 12454 5520
+ 12446 302
+ 51 19558
= 19635 19636
+ 12477 8
+ 12477 1
+ 5 19639
= 19638 19640
all 19641
spec 34 12454 2361
spec 19642 51 19643
spec 19637 435 19644
+ 12454 5532
+ 12446 5534
= 19647 19558
refl 19646
law 19649
subst 19648 5532 5520 5540 19650
+ 19508 1
+ 12446 1104
= 19652 19653
+ 12477 5
+ 19655 1
= 19656 19638
all 19657
spec 23 12454 2361
spec 19658 435 19659
spec 19654 51 19660
subst 19633 19646 19634 19651 19661
subst 19633 19634 19505 19645 19662
s 19504
= 1 19632
+ 19504 0
s 19666
+ 19508 0
s 19668
= 19669 193
add0 19504
law 19671
refl 19667
law 19673
subst 19670 19666 19504 19672 19674
addS 19504 0
law 19676
subst 19633 19667 19664 19675 19677
refl 19631
law 19679
subst 19665 19631 19664 19678 19680
= 17700 193
= 17699 1
+ 51 127
* 19684 435
* 5520 583
= 19686 1
+ 435 12454
spec 5538 12454 5539
+ 19064 12454
* 51 583
+ 19691 12446
+ 1 12446
= 19692 19693
spec 56 435 2361
refl 19690
law 19696
subst 19694 19064 435 19695 19697
= 13644 13646
spec 11897 127 11898
spec 19699 435 19700
subst 19687 19690 19688 19698 19701
subst 19687 19688 19504 19689 19702
= 17699 9679
= 634 1
+ 127 51
spec 14098 51 14099
= 1 5532
= 5532 1
= 11642 193
add0 127
law 19711
refl 4561
law 19713
subst 19710 4560 127 19712 19714
addS 127 0
law 19716
subst 19709 4561 632 19715 19717
refl 19706
law 19719
subst 19708 19706 632 19718 19720
subst 19705 19706 19684 19707 19721
refl 17664
law 19723
subst 19704 632 19684 19722 19724
subst 19683 19685 19504 19703 19725
refl 17665
law 19727
subst 19682 17664 19504 19726 19728
subst 19630 19664 19631 19681 19729
subst 19630 19631 19505 19663 19730
refl 19627
law 19732
subst 19629 17665 19505 19731 19733
= 19372 17705
spec 18924 1 18925
refl 19368
law 19737
subst 19735 8 13 19736 19738
subst 19503 19627 19506 19734 19739
subst 19503 19506 19403 19626 19740
refl 19369
law 19742
subst 19502 19368 19403 19741 19743
subst 19398 19404 19396 19501 19744
subst 19397 19369 19396 19745 19743
+ 19393 19513
+ 9688 127
+ 12475 19748
+ 17 19749
+ 19750 19516
= 19751 1
+ 12982 19392
+ 19390 19753
+ 1 19754
+ 5 19755
+ 10388 19749
+ 13689 19757
+ 5 19758
+ 17 19759
= 19760 1
+ 5 19754
+ 1 19762
+ 17 19758
+ 5 19764
= 19765 8
= 19764 1
+ 5 19753
+ 19390 19768
+ 17 19757
+ 13689 19770
= 19771 19422
+ 17 19429
+ 10388 25
= 19773 19774
+ 5 113
= 19455 19776
all 19777
spec 34 5 2361
spec 19778 12982 19779
spec 19775 19392 19780
refl 19769
law 19782
subst 19772 19768 19394 19781 19783
+ 17 19422
+ 13689 25
= 19785 19786
spec 19778 19390 19779
spec 19787 19753 19788
subst 19767 19769 19395 19784 19789
refl 19763
law 19791
subst 19766 19762 19395 19790 19792
spec 19778 1 19779
spec 32 19754 19794
subst 19761 19763 19396 19793 19795
+ 19392 19513
+ 5 19797
+ 19749 19516
+ 17 19799
= 19800 25
= 19799 1
+ 12982 19391
+ 19390 19803
+ 1 19804
+ 12455 19805
+ 10388 19748
+ 13689 19807
+ 5 19808
+ 12475 19809
= 19810 1
+ 12455 19804
+ 1 19812
+ 12475 19808
+ 5 19814
= 19815 8
= 19814 1
+ 12455 19803
+ 19390 19818
+ 12475 19807
+ 13689 19820
= 19821 19422
+ 12475 19429
+ 12475 1
+ 10388 19824
= 19823 19825
+ 12612 1
+ 5 19827
= 19443 19828
all 19829
spec 34 12455 2361
spec 19830 12982 19831
spec 19826 19391 19832
refl 19819
law 19834
subst 19822 19818 19753 19833 19835
+ 12475 19422
+ 13689 19824
= 19837 19838
spec 19830 19390 19831
spec 19839 19803 19840
subst 19817 19819 19754 19836 19841
refl 19813
law 19843
subst 19816 19812 19754 19842 19844
+ 12475 8
+ 5 19824
= 19846 19847
spec 19830 1 19831
spec 19848 19804 19849
subst 19811 19813 19755 19845 19850
+ 19391 19513
+ 12455 19852
+ 19748 19516
+ 12475 19854
= 19855 19824
= 19854 1
+ 12982 112
+ 19390 19858
+ 1 19859
+ 9686 19860
+ 10388 127
+ 13689 19862
+ 5 19863
+ 9688 19864
= 19865 1
+ 9686 19859
+ 1 19867
+ 9688 19863
+ 5 19869
= 19870 8
= 19869 1
+ 9686 19858
+ 19390 19873
+ 9688 19862
+ 13689 19875
= 19876 19422
+ 9688 19429
+ 10388 19438
= 19878 19879
+ 11926 8
+ 5 11942
= 19881 19882
all 19883
spec 34 9686 2361
spec 19884 12982 19885
spec 19880 112 19886
refl 19874
law 19888
subst 19877 19873 19803 19887 19889
+ 9688 19422
+ 13689 19438
= 19891 19892
spec 19884 19390 19885
spec 19893 19858 19894
subst 19872 19874 19804 19890 19895
refl 19868
law 19897
subst 19871 19867 19804 19896 19898
+ 9688 8
+ 5 19438
= 19900 19901
spec 19884 1 19885
spec 19902 19859 19903
subst 19866 19868 19805 19899 19904
+ 112 19513
+ 9686 19906
+ 127 19516
+ 9688 19908
= 19909 19438
= 19908 1
+ 112 19512
+ 1 19912
+ 127 19515
+ 5 19914
= 19915 8
= 19914 1
+ 112 12982
+ 19390 19918
+ 127 10388
+ 13689 19920
= 19921 19422
spec 6453 12982 6454
refl 19919
law 19924
subst 19922 19918 19858 19923 19925
+ 127 19422
+ 13689 128
= 19927 19928
+ 435 8
+ 5 2561
= 19930 19931
all 19932
spec 34 112 2361
spec 19933 19390 19934
spec 19929 12982 19935
subst 19917 19919 19859 19926 19936
refl 19913
law 19938
subst 19916 19912 19859 19937 19939
spec 19933 1 19934
spec 5527 19512 19941
subst 19911 19913 19860 19940 19942
refl 19907
law 19944
subst 19910 19906 19860 19943 19945
+ 19748 1
+ 9688 128
= 19947 19948
+ 11926 5
+ 19950 1
= 19951 19881
all 19952
spec 23 9686 2361
spec 19953 112 19954
spec 19949 19513 19955
subst 19857 19907 19861 19946 19956
subst 19857 19861 19805 19905 19957
refl 19853
law 19959
subst 19856 19852 19805 19958 19960
+ 19749 1
+ 12475 19947
= 19962 19963
spec 19445 19391 19446
spec 19964 19513 19965
subst 19802 19853 19806 19961 19966
subst 19802 19806 19755 19851 19967
refl 19798
law 19969
subst 19801 19797 19755 19968 19970
+ 19750 1
+ 17 19962
= 19972 19973
spec 19457 19392 19458
spec 19974 19513 19975
subst 19752 19798 19756 19971 19976
subst 19752 19756 19396 19796 19977
+ 19393 18241
+ 19750 19382
= 19980 19972
= 19382 1
* 19505 1
* 19509 5
= 19984 1
* 19504 1
+ 55 19986
* 19508 5
+ 233 19988
= 19989 1
+ 1 19986
+ 5 19988
= 19992 8
= 19988 1
* 12454 1
+ 19995 12990
* 12446 5
+ 19997 10396
= 19998 1
+ 19390 12990
+ 13689 10396
= 20001 19422
refl 20000
law 20003
subst 20002 12990 12982 12995 20004
= 19998 13653
= 19997 1
* 127 12982
* 435 10388
= 20009 1
* 13031 435
* 9686 1
* 5 12990
= 20012 20013
spec 85 127 12987
spec 20014 435 20015
* 7545 435
* 3386 583
= 20018 9679
= 12990 12982
spec 66 127 2361
spec 20020 1 20021
refl 20017
law 20023
subst 20019 7545 13031 20022 20024
= 1 20018
spec 13369 1 13370
spec 12938 435 20027
subst 20026 20017 20008 20028 20024
subst 20010 20017 20011 20025 20029
subst 20010 20011 19390 20016 20030
* 127 12990
* 435 10396
= 20033 12990
refl 20032
law 20035
subst 20034 12990 12982 12995 20036
spec 13863 1 13864
subst 20007 20032 20008 20037 20038
subst 20007 20008 19390 20031 20039
refl 19996
law 20041
subst 20006 19995 19390 20040 20042
subst 19999 20000 19512 20005 20043
* 19508 1
+ 13861 9653
= 20045 20046
* 19655 1
+ 13887 59
= 20048 20049
all 20050
spec 80 12454 2361
spec 20051 435 20052
spec 20047 1 20053
subst 19994 19996 19512 20044 20054
refl 19991
law 20056
subst 19993 19986 19512 20055 20057
+ 1 19988
= 19989 20059
refl 19987
law 20061
subst 20060 55 1 13655 20062
subst 19990 19991 19513 20058 20063
* 19509 1
+ 55 20045
= 20065 20066
spec 11897 19504 11898
spec 20067 1 20068
subst 19985 19987 19513 20064 20069
= 19382 64
subst 20071 17665 19505 19731 19385
subst 19982 19983 19513 20070 20072
refl 19979
law 20074
subst 19981 18241 19513 20073 20075
+ 1 19382
= 19388 20077
= 19379 1
= 19379 6452
= 19378 1
= 19378 70
refl 19375
law 20083
subst 20082 17665 19505 19731 20084
subst 20081 19539 19400 19579 20085
refl 19376
law 20087
subst 20080 19375 19400 20086 20088
subst 20079 19425 19393 19461 20089
+ 19376 18241
refl 20091
law 20092
subst 20078 19376 19393 20090 20093
subst 19389 19979 19747 20076 20094
subst 19389 19747 19396 19978 20095
subst 19389 19396 19369 19746 20096
subst 19381 18241 17 19387 20097
subst 19374 19376 583 19377 20098
mp 19370 19371 20099
intro 20100
mp 19367 2361 20101
intro 20102
gen 20103
mp 19362 2361 20104
intro 20105
dne 20106
mp 19359 2361 20107
intro 20108
gen 20109
mp 536 19354 20110
intro 20111
dne 20112
mp 550 19348 20113
intro 20114
intro 20115
intro 20116
gen 20117
gen 20118
gen 20119
gen 20120
gen 20121
mp 560 19341 20122
intro 20123
+ 2575 17
* 737 20125
+ 112 20126
= 20127 1
* 1 9672
* 112 112
* 17 20130
* 1 20131
+ 17 9672
+ 5 20133
+ 20132 20134
+ 20129 20135
+ 12442 20136
+ 64 20137
* 5 20125
+ 20139 112
* 20140 632
+ 20141 17
= 1 20142
= 20142 1
+ 20132 20133
+ 20129 20145
+ 12442 20146
+ 64 20147
+ 20148 5
* 112 127
* 5 20150
* 127 127
* 112 20152
* 5 20153
+ 112 20150
+ 20154 20155
+ 20151 20156
+ 12488 20157
+ 9670 20158
+ 20159 17
= 20160 1
+ 20147 5
+ 64 20162
+ 20158 17
+ 9670 20164
= 20165 13206
= 20164 1
+ 20146 5
+ 12442 20168
+ 20157 17
+ 12488 20170
= 20171 12517
= 20170 1
+ 20145 5
+ 20129 20174
+ 20156 17
+ 20151 20176
+ 20151 1
= 20177 20178
= 20176 1
+ 20133 5
+ 20132 20181
+ 20155 17
+ 20154 20183
+ 20154 1
= 20184 20185
= 20183 1
+ 5 9672
+ 17 20188
+ 112 25
+ 17 113
= 20190 20191
spec 5528 5 5529
spec 20192 9672 20193
+ 17 13184
+ 20150 17
+ 112 20196
= 20197 113
+ 20150 1
+ 1 20150
= 20199 20200
spec 15 9672 2361
spec 20201 5 20202
refl 20195
law 20204
subst 20198 13184 20188 20203 20205
+ 20155 1
+ 112 20199
= 20207 20208
spec 5549 9672 5550
spec 20209 5 20210
subst 20187 20195 20189 20206 20211
subst 20187 20189 20134 20194 20212
refl 20182
law 20214
subst 20186 20181 20134 20213 20215
+ 20156 1
+ 20154 20207
= 20217 20218
* 435 435
* 127 20220
* 17 20221
+ 20222 5
+ 20223 1
+ 20222 8
= 20224 20225
all 20226
spec 23 20132 2361
spec 20227 20133 20228
spec 20219 5 20229
subst 20180 20182 20135 20216 20230
refl 20175
law 20232
subst 20179 20174 20135 20231 20233
+ 20157 1
+ 20151 20217
= 20235 20236
* 17 12454
+ 20238 5
+ 20239 1
+ 20238 8
= 20240 20241
all 20242
spec 23 20129 2361
spec 20243 20145 20244
spec 20237 5 20245
subst 20173 20175 20136 20234 20246
refl 20169
law 20248
subst 20172 20168 20136 20247 20249
+ 20158 1
+ 12488 20235
= 20251 20252
spec 12893 20146 12894
spec 20253 5 20254
subst 20167 20169 20137 20250 20255
refl 20163
law 20257
subst 20166 20162 20137 20256 20258
+ 20159 1
+ 9670 20251
= 20260 20261
spec 14118 20147 14119
spec 20262 5 20263
subst 20161 20163 20138 20259 20264
= 20142 42
= 20141 1
+ 20129 17
+ 64 20268
* 20269 5583
+ 20151 112
+ 9670 20271
* 20272 19684
= 20273 1
+ 64 12442
+ 20275 20146
+ 9670 12488
+ 20277 1
+ 9670 12517
= 20278 20279
spec 14118 12442 14119
spec 20280 20146 20281
* 64 5583
* 20268 5583
+ 20283 20284
* 9670 19684
* 20271 19684
+ 20286 20287
= 20288 1
+ 20275 20284
+ 20277 20287
= 20291 20278
= 20287 1
+ 20129 20132
+ 20294 20133
+ 20151 20154
+ 20296 1
+ 20151 20185
= 20297 20298
spec 20243 20132 20244
spec 20299 20133 20300
* 20129 5583
* 17 5583
+ 20302 20303
* 20151 19684
* 112 19684
+ 20305 20306
= 20307 1
+ 20294 20303
+ 20296 20306
= 20310 20297
= 20306 1
+ 19551 9672
* 112 51
+ 20314 20150
= 20315 20200
spec 53 17 2361
refl 20313
law 20318
subst 20316 19551 17 20317 20319
* 112 302
+ 20314 324
= 20321 20322
* 127 8
+ 3373 7545
= 20324 20325
all 20326
spec 74 17 2361
spec 20327 51 20328
spec 20323 112 20329
subst 20312 20313 20133 20320 20330
refl 20309
law 20332
subst 20311 20303 20133 20331 20333
+ 1 20306
= 20307 20335
= 20305 1
* 20129 51
* 20129 112
+ 20338 20339
* 20151 51
* 20151 127
+ 20341 20342
= 20343 1
+ 20129 20339
+ 20151 20342
= 20346 20178
= 20342 1
* 9672 112
* 1 20349
* 20150 127
* 5 20351
= 20352 59
* 20150 1
* 112 7545
= 20354 20355
* 3373 1
* 127 59
= 20357 20358
all 20359
spec 86 17 2361
spec 20360 112 20361
spec 20356 112 20362
refl 20350
law 20364
subst 20353 20349 20131 20363 20365
* 20151 1
* 5 20354
= 20367 20368
spec 85 9672 12987
spec 20369 112 20370
subst 20348 20350 20132 20366 20371
refl 20345
law 20373
subst 20347 20339 20132 20372 20374
+ 1 20342
= 20343 20376
spec 53 20129 2361
refl 20340
law 20379
subst 20377 20338 20129 20378 20380
subst 20344 20345 20294 20375 20381
* 20151 302
+ 20341 20367
= 20383 20384
* 20238 8
* 20238 5
* 20238 1
+ 20387 20388
= 20386 20389
all 20390
spec 74 20129 2361
spec 20391 51 20392
spec 20385 112 20393
subst 20337 20340 20294 20382 20394
refl 20304
law 20396
subst 20336 20302 20294 20395 20397
subst 20308 20309 20295 20334 20398
* 20271 1
+ 20367 324
= 20400 20401
* 20239 1
+ 20388 59
= 20403 20404
all 20405
spec 80 20129 2361
spec 20406 17 20407
spec 20402 5583 20408
subst 20293 20304 20295 20399 20409
subst 20293 20295 20146 20301 20410
refl 20290
law 20412
subst 20292 20284 20146 20411 20413
+ 1 20287
= 20288 20415
= 20286 1
* 64 51
+ 20418 13131
* 9670 51
+ 20420 13134
= 20421 1
+ 64 13131
+ 9670 13134
= 20424 13206
refl 20423
law 20426
subst 20425 13131 12442 13176 20427
+ 1 13134
= 20421 20429
spec 53 64 2361
refl 20419
law 20432
subst 20430 20418 64 20431 20433
subst 20422 20423 20275 20428 20434
* 9670 302
+ 20420 13172
= 20436 20437
spec 14078 51 14079
spec 20438 112 20439
subst 20417 20419 20275 20435 20440
refl 20285
law 20442
subst 20416 20283 20275 20441 20443
subst 20289 20290 20276 20414 20444
* 20272 1
+ 13172 20400
= 20446 20447
spec 13188 20268 13189
spec 20448 5583 20449
subst 20274 20285 20276 20445 20450
subst 20274 20276 20148 20282 20451
* 20269 369
* 20272 632
= 20454 20446
= 632 1
spec 6453 51 6454
= 1 19706
= 19706 1
= 4561 193
refl 5615
law 20461
subst 20460 4811 112 4813 20462
addS 112 0
law 20464
subst 20459 5615 369 20463 20465
refl 5610
law 20467
subst 20458 5610 369 20466 20468
subst 20456 5610 5583 20457 20469
refl 20453
law 20471
subst 20455 369 5583 20470 20472
* 1 632
= 20141 20474
= 20140 1
+ 64 20129
+ 20477 17
+ 9670 20151
+ 20479 1
+ 9670 20178
= 20480 20481
spec 14118 20129 14119
spec 20482 17 20483
= 20140 5606
= 20139 1
* 1 20188
* 5 25
+ 9670 59
= 20488 20489
spec 73 5 19597
spec 20490 9672 20491
= 20139 59
= 20125 1
= 20125 42
= 7545 13031
spec 66 112 2361
spec 20496 17 20497
refl 516
law 20499
subst 20495 419 9672 20498 20500
subst 20494 13184 20188 20203 20501
refl 519
law 20503
subst 20493 516 20188 20502 20504
subst 20486 20487 20477 20492 20505
refl 520
law 20507
subst 20485 519 20477 20506 20508
subst 20476 20478 20269 20484 20509
refl 521
law 20511
subst 20475 520 20269 20510 20512
subst 20267 20453 20270 20473 20513
subst 20267 20270 20148 20452 20514
refl 522
law 20516
subst 20266 521 20148 20515 20517
subst 20144 20149 20138 20265 20518
subst 20143 522 20138 20519 20517
+ 20132 20188
+ 20129 20521
+ 12442 20522
+ 64 20523
+ 17 20524
+ 17 20150
+ 20154 20526
+ 20151 20527
+ 12488 20528
+ 9670 20529
+ 112 20530
= 20531 1
+ 17 20523
+ 64 20533
+ 112 20529
+ 9670 20535
= 20536 13206
= 20535 1
+ 17 20522
+ 12442 20539
+ 112 20528
+ 12488 20541
= 20542 12517
= 20541 1
+ 17 20521
+ 20129 20545
+ 112 20527
+ 20151 20547
= 20548 20178
= 20547 1
+ 20132 20189
+ 112 20526
+ 20154 20552
= 20553 20185
refl 20551
law 20555
subst 20554 20189 20134 20194 20556
+ 112 20185
+ 20154 113
= 20558 20559
spec 5528 20132 5529
spec 20560 20188 20561
subst 20550 20551 20135 20557 20562
refl 20546
law 20564
subst 20549 20545 20135 20563 20565
+ 112 20178
+ 20151 113
= 20567 20568
spec 5528 20129 5529
spec 20569 20521 20570
subst 20544 20546 20136 20566 20571
refl 20540
law 20573
subst 20543 20539 20136 20572 20574
+ 112 12517
+ 12488 113
= 20576 20577
spec 5528 12442 5529
spec 20578 20522 20579
subst 20538 20540 20137 20575 20580
refl 20534
law 20582
subst 20537 20533 20137 20581 20583
+ 112 13206
+ 9670 113
= 20585 20586
spec 5528 64 5529
spec 20587 20523 20588
subst 20532 20534 20138 20584 20589
= 20127 113
= 20126 1
+ 1 9701
+ 51 20593
* 20594 20188
+ 5 12452
+ 51 20596
* 20597 20526
= 20598 1
+ 12442 20294
+ 64 20600
+ 20188 20601
+ 12488 20296
+ 9670 20603
+ 20526 20604
= 20605 1
+ 20132 9672
+ 20129 20607
+ 12442 20608
+ 64 20609
+ 5 20610
+ 20154 20150
+ 20151 20612
+ 12488 20613
+ 9670 20614
+ 17 20615
= 20616 1
+ 5 20609
+ 64 20618
+ 17 20614
+ 9670 20620
= 20621 13206
= 20620 1
+ 5 20608
+ 12442 20624
+ 17 20613
+ 12488 20626
= 20627 12517
= 20626 1
+ 5 20607
+ 20129 20630
+ 17 20612
+ 20151 20632
= 20633 20178
+ 17 20185
+ 20154 25
= 20635 20636
spec 19778 20132 19779
spec 20637 9672 20638
refl 20631
law 20640
subst 20634 20630 20521 20639 20641
+ 17 20178
+ 20151 25
= 20643 20644
spec 19778 20129 19779
spec 20645 20607 20646
subst 20629 20631 20522 20642 20647
refl 20625
law 20649
subst 20628 20624 20522 20648 20650
+ 17 12517
+ 12488 25
= 20652 20653
spec 19778 12442 19779
spec 20654 20608 20655
subst 20623 20625 20523 20651 20656
refl 20619
law 20658
subst 20622 20618 20523 20657 20659
+ 17 13206
+ 9670 25
= 20661 20662
spec 19778 64 19779
spec 20663 20609 20664
subst 20617 20619 20524 20660 20665
+ 9672 20601
+ 5 20667
+ 20150 20604
+ 17 20669
= 20670 25
= 20669 1
+ 9672 20600
+ 64 20673
+ 20150 20603
+ 9670 20675
= 20676 13206
= 20675 1
+ 9672 20294
+ 12442 20679
+ 20150 20296
+ 12488 20681
= 20682 12517
= 20681 1
+ 9672 20132
+ 20129 20685
+ 20150 20154
+ 20151 20687
= 20688 20178
spec 20201 20132 20202
refl 20686
law 20691
subst 20689 20685 20607 20690 20692
+ 20150 20178
+ 20151 20199
= 20694 20695
+ 12454 8
+ 12454 1
+ 5 20698
= 20697 20699
all 20700
spec 34 9672 2361
spec 20701 20129 20702
spec 20696 20132 20703
subst 20684 20686 20608 20693 20704
refl 20680
law 20706
subst 20683 20679 20608 20705 20707
+ 20150 12517
+ 12488 20199
= 20709 20710
spec 20701 12442 20702
spec 20711 20294 20712
subst 20678 20680 20609 20708 20713
refl 20674
law 20715
subst 20677 20673 20609 20714 20716
+ 20150 13206
+ 9670 20199
= 20718 20719
spec 20701 64 20702
spec 20720 20600 20721
subst 20672 20674 20610 20717 20722
refl 20668
law 20724
subst 20671 20667 20610 20723 20725
+ 20526 1
+ 17 20199
= 20727 20728
spec 19457 9672 19458
spec 20729 20601 20730
subst 20606 20668 20611 20726 20731
subst 20606 20611 20524 20666 20732
* 51 20188
* 20593 20188
+ 20734 20735
* 51 20526
* 20596 20526
+ 20737 20738
= 20739 1
+ 20188 20735
+ 20526 20738
= 20742 20727
= 20738 1
+ 12442 20132
+ 20477 20745
+ 12488 20154
+ 20479 20747
= 20748 1
+ 20129 20745
+ 64 20750
+ 20151 20747
+ 9670 20752
= 20753 13206
+ 20151 12517
+ 12488 20178
= 20755 20756
+ 20238 1
+ 5 20758
= 20241 20759
all 20760
spec 34 20129 2361
spec 20761 12442 20762
spec 20757 20132 20763
refl 20751
law 20765
subst 20754 20750 20600 20764 20766
spec 20482 20745 20483
subst 20749 20751 20601 20767 20768
* 9701 20188
+ 20487 20770
* 5 20526
* 12452 20526
+ 20772 20773
= 20774 1
+ 20477 20770
+ 20479 20773
= 20777 20480
= 20773 1
* 9701 5
* 9701 9672
+ 20780 20781
* 12452 17
* 12452 20150
+ 20783 20784
= 20785 1
+ 12442 20781
+ 12488 20784
= 20788 12517
= 20784 1
* 112 9672
* 1 20791
* 127 20150
* 5 20793
= 20794 59
= 20793 1
* 419 112
* 2575 127
= 20798 13031
refl 20797
law 20800
subst 20799 419 9672 20498 20801
= 1 20798
* 2575 1
* 127 324
= 20804 20805
spec 12939 17 12940
spec 20806 112 20807
subst 20803 20797 20791 20808 20801
subst 20796 20797 20349 20802 20809
subst 20796 20349 20131 20363 20810
refl 20792
law 20812
subst 20795 20791 20131 20811 20813
* 12452 1
* 5 7545
= 20815 20816
spec 85 112 12987
spec 20817 9672 20818
subst 20790 20792 20132 20814 20819
refl 20787
law 20821
subst 20789 20781 20132 20820 20822
+ 1 20784
= 20785 20824
= 20783 1
* 1 148
* 5 146
= 20828 59
spec 20496 5 20497
refl 20827
law 20831
subst 20829 148 12441 20830 20832
spec 20817 5 20818
subst 20826 20827 12442 20833 20834
refl 20782
law 20836
subst 20825 20780 12442 20835 20837
subst 20786 20787 20745 20823 20838
* 12452 25
+ 20783 20815
= 20840 20841
* 9665 8
* 9665 5
* 9665 1
+ 20844 20845
= 20843 20846
all 20847
spec 74 9701 2361
spec 20848 5 20849
spec 20842 9672 20850
subst 20779 20782 20745 20839 20851
refl 20776
law 20853
subst 20778 20770 20745 20852 20854
+ 1 20773
= 20774 20856
refl 20771
law 20858
subst 20857 20487 20477 20492 20859
subst 20775 20776 20746 20855 20860
* 20596 1
+ 59 20815
= 20862 20863
spec 79 9701 19622
spec 20864 20188 20865
subst 20744 20771 20746 20861 20866
subst 20744 20746 20601 20769 20867
refl 20741
law 20869
subst 20743 20735 20601 20868 20870
+ 1 20738
= 20739 20872
= 20737 1
* 51 9672
+ 233 20875
* 51 20150
+ 11833 20877
= 20878 1
+ 5 20875
+ 17 20877
= 20881 25
spec 56 9672 2361
refl 20880
law 20884
subst 20882 20875 9672 20883 20885
+ 1 20877
= 20878 20887
refl 20876
law 20889
subst 20888 233 5 13275 20890
subst 20879 20880 20188 20886 20891
* 51 25
+ 11833 55
= 20893 20894
spec 13108 5 13109
spec 20895 9672 20896
subst 20874 20876 20188 20892 20897
refl 20736
law 20899
subst 20873 20734 20188 20898 20900
subst 20740 20741 20602 20871 20901
* 20597 1
+ 55 20862
= 20903 20904
spec 11897 20593 11898
spec 20905 20188 20906
subst 20599 20736 20602 20902 20907
subst 20599 20602 20524 20733 20908
* 20594 516
* 20597 20125
= 20911 20903
refl 20910
law 20913
subst 20912 516 20188 20502 20914
* 1 20125
= 20126 20916
= 737 1
+ 20593 51
+ 20596 51
= 20920 1
+ 51 9701
+ 1 20922
+ 5 302
= 20924 11540
spec 34 1 2361
spec 33 51 20926
spec 20925 9701 20927
+ 9701 51
+ 1 20929
+ 12452 51
+ 5 20931
= 20932 8
+ 12452 1
+ 1 12452
= 20934 20935
spec 15 9701 2361
spec 20936 51 20937
refl 20930
law 20939
subst 20933 20929 20922 20938 20940
+ 20596 1
+ 5 20934
= 20942 20943
spec 22 9701 19498
spec 20944 51 20945
subst 20921 20930 20923 20941 20946
subst 20921 20923 20594 20928 20947
s 20593
= 1 20920
+ 20593 0
s 20951
+ 20596 0
s 20953
= 20954 193
add0 20593
law 20956
refl 20952
law 20958
subst 20955 20951 20593 20957 20959
addS 20593 0
law 20961
subst 20921 20952 20949 20960 20962
refl 20919
law 20964
subst 20950 20919 20949 20963 20965
= 737 193
= 639 1
* 5583 1
* 19684 5
= 20970 1
+ 55 324
+ 233 3373
= 20973 1
+ 1 324
+ 5 3373
= 20976 8
spec 20496 1 20497
refl 20975
law 20979
subst 20977 324 9701 20978 20980
+ 1 3373
= 20973 20982
refl 20972
law 20984
subst 20983 55 1 13655 20985
subst 20974 20975 20593 20981 20986
* 19684 1
+ 55 7545
= 20988 20989
spec 11897 112 11898
spec 20990 1 20991
subst 20971 20972 20593 20987 20992
= 639 64
refl 374
law 20995
subst 20994 369 5583 20470 20996
subst 20968 20969 20593 20993 20997
refl 515
law 20999
subst 20967 374 20593 20998 21000
subst 20918 20949 20919 20966 21001
subst 20918 20919 20594 20948 21002
refl 517
law 21004
subst 20917 515 20594 21003 21005
subst 20592 20910 20595 20915 21006
subst 20592 20595 20524 20909 21007
refl 518
law 21009
subst 20591 517 20524 21008 21010
subst 20128 20525 20138 20590 21011
subst 20128 20138 522 20520 21012
gen 21013
gen 21014
gen 21015
gen 21016
mp 527 20124 21017
intro 21018
imp 494 18951
all 21020
imp 21021 89
all 21022
imp 21023 89
imp 204 21024
all 21025
spec 21025 1 2361
spec 92 1 2361
mp 92 21027 21028
intro 21029
imp 373 18951
all 21031
imp 21032 89
all 21033
imp 21034 89
imp 450 21035
imp 21025 21036
all 21037
imp 1230 505
all 21039
imp 21040 89
all 21041
imp 21042 89
imp 97 21043
ind 21025
* 6 112
s 21046
* 21047 1
* 253 0
s 21049
= 21048 21050
imp 21051 89
all 21052
imp 21053 89
imp 1230 21054
all 21055
spec 21041 0 2361
spec 181 1 2361
imp 97 186
imp 251 21059
all 15941
spec 125 193 2361
spec 21061 0 21062
spec 21060 1 21063
mp 1230 21064 2361
mp 97 21065 7928
mp 180 21058 21066
intro 21067
dne 21068
intro 21069
gen 21070
mp 21056 21057 21071
intro 21072
intro 21073
mp 21044 21045 21074
spec 18200 5 18201
mp 102 21076 18203
mp 450 21077 2361
mp 204 2361 21078
* 17700 17
s 21080
= 18961 21081
imp 21082 89
all 21083
imp 21084 89
imp 9140 21085
all 21086
imp 21087 89
all 21088
imp 21089 89
* 455 5
= 21091 19140
imp 21092 89
all 21093
imp 21094 89
imp 21095 89
all 21096
* 585 5
= 21098 19151
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 4787 21105
imp 3372 21106
imp 17698 21107
imp 17691 21108
imp 17270 17748
imp 315 21110
all 21111
* 756 5
s 19176
= 21113 21114
imp 21115 89
all 21116
imp 21117 89
imp 21118 89
all 21119
imp 21120 89
imp 450 21121
imp 8022 21122
imp 21112 21123
imp 17744 21124
all 21125
= 302 590
imp 21127 89
all 21128
imp 21129 89
= 59 761
imp 21131 89
all 21132
imp 21133 89
imp 434 21134
imp 315 21135
all 21136
* 789 5
* 17011 1
s 21139
= 21138 21140
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 450 21147
imp 446 21148
imp 21137 21149
imp 21130 21150
all 21151
all 21152
spec 471 112 2361
spec 21153 17 21154
spec 21126 17 21155
spec 21109 5 21156
mp 430 21157 2361
mp 442 21158 2361
mp 3368 21159 3412
mp 811 21160 2361
= 7 634
imp 21162 89
all 21163
imp 21164 89
* 19281 17
s 21166
= 19309 21167
imp 21168 89
all 21169
imp 21170 89
imp 21165 21171
all 21172
imp 21173 89
all 21174
imp 21175 89
= 7 844
imp 21177 89
all 21178
imp 21179 89
* 17953 1
* 17984 17
s 21182
= 21181 21183
imp 21184 89
all 21185
imp 21186 89
imp 21180 21187
all 21188
imp 21189 89
all 21190
imp 21191 89
* 127 21167
+ 21193 17
* 19281 21194
s 21195
= 19309 21196
imp 21197 89
all 21198
imp 21199 89
imp 21165 21200
all 21201
* 17 19140
+ 21203 1
spec 21190 21204 2361
* 789 1
= 21206 5
imp 21207 89
all 21208
imp 21209 89
s 19382
* 19010 21211
* 112 21211
+ 21213 5
* 17700 21214
s 21215
= 1 21196
* 19281 1
s 21218
* 127 21219
+ 21220 1
* 19281 21221
s 21222
* 19283 21219
= 21223 21224
* 17984 1
s 21226
* 5 21227
+ 21228 1
* 17984 21229
s 21230
* 17984 5
s 21232
* 21233 21227
= 21231 21234
all 21235
spec 482 17700 2361
spec 21236 112 21237
spec 21225 5 21238
refl 21216
law 21240
subst 21217 21216 21212 21239 21241
imp 3653 89
* 19283 21167
= 19309 21244
imp 21245 89
all 21246
imp 21247 89
* 17984 435
s 21249
= 21206 21250
imp 21251 89
all 21252
imp 21253 89
* 21250 5
= 21206 21255
imp 21256 89
all 21257
imp 21258 89
imp 21254 21259
= 19233 17
imp 21261 89
all 21262
imp 21263 89
= 19233 69
imp 21265 89
all 21266
imp 21267 89
imp 21264 21268
all 21269
* 193 583
s 21271
spec 335 21272 2361
spec 21270 19010 21273
spec 21260 21211 21274
= 21181 21250
imp 21276 89
all 21277
imp 21278 89
imp 5483 21279
spec 21280 1 2361
spec 209 127 18901
spec 338 1 2361
spec 337 127 21283
mp 21165 21284 2361
mp 6924 21282 21285
mp 21243 21286 2361
mp 4435 21281 21287
mp 19313 21275 21288
mp 21248 2361 21289
intro 21290
* 17984 112
s 21292
* 21250 21293
= 21181 21294
imp 21295 89
all 21296
imp 21297 89
subst 6473 1 127 2361 6744
* 844 761
s 21300
* 21301 1
= 21302 5
imp 21303 89
all 21304
imp 21305 89
* 21211 19010
= 1 21244
* 19283 1
* 1 19283
= 21309 21310
spec 66 19010 2361
spec 21311 21211 21312
refl 21212
law 21314
subst 21308 21212 21307 21313 21315
* 16981 1
= 21317 21167
imp 21318 89
all 21319
imp 21320 89
= 21302 21293
imp 21322 89
all 21323
imp 21324 89
* 21293 5
= 21302 21326
imp 21327 89
all 21328
imp 21329 89
imp 21325 21330
* 938 794
s 21332
* 21333 1
= 21334 17
imp 21335 89
all 21336
imp 21337 89
= 21334 69
imp 21339 89
all 21340
imp 21341 89
imp 21338 21342
all 21343
spec 335 16952 2361
spec 21344 21211 21345
spec 21331 19010 21346
* 16952 17
= 21348 21211
spec 21319 17 2361
mp 21349 21350 2361
intro 21351
mp 21321 21347 21352
subst 21306 21307 21212 21316 21353
subst 21298 127 1 21299 21354
mp 21248 2361 21355
intro 21356
mp 21243 21291 21357
intro 21358
dne 21359
subst 21210 21212 21216 21242 21360
intro 21361
gen 21362
mp 21202 21205 21363
intro 21364
mp 21192 2361 21365
intro 21366
gen 21367
mp 21094 2361 21368
intro 21369
dne 21370
mp 21176 2361 21371
intro 21372
gen 21373
mp 21097 21161 21374
intro 21375
dne 21376
mp 21090 2361 21377
intro 21378
gen 21379
mp 21023 21079 21380
intro 21381
dne 21382
intro 21383
intro 21384
gen 21385
mp 21038 21075 21386
mp 21026 21030 21387
intro 21388
intro 21389
gen 21390
gen 21391
mp 514 21019 21392
intro 21393
s 148
* 17 21395
+ 21396 5
* 112 21397
s 21398
= 21399 1
* 17 17
* 5 21401
* 1 21402
+ 13217 9670
+ 21403 21404
+ 51 21405
s 419
* 21407 21395
= 1 21408
= 21408 1
+ 51 9670
+ 51 13217
* 21411 21412
+ 51 9672
+ 51 12441
* 21414 21415
= 21416 1
+ 21403 9670
+ 21412 21418
* 5 20131
+ 21420 9672
+ 21415 21421
= 21422 1
+ 13217 21418
+ 51 21424
+ 12441 21421
+ 51 21426
= 21427 302
+ 21420 1
+ 12441 21429
+ 12441 1
+ 21420 21431
= 21430 21432
+ 12487 8
+ 12487 1
+ 5 21435
= 21434 21436
all 21437
spec 34 13217 2361
spec 21438 21403 21439
spec 21433 9670 21440
refl 21425
law 21442
subst 21428 21424 21405 21441 21443
+ 21415 1
+ 51 21431
= 21445 21446
spec 11542 13217 11543
spec 21447 21418 21448
subst 21423 21425 21406 21444 21449
* 51 21412
* 9670 21412
+ 21451 21452
* 51 21415
* 9672 21415
+ 21454 21455
= 21456 1
+ 21412 21452
+ 21415 21455
= 21459 21445
= 21455 1
+ 9670 21403
+ 9672 1
+ 1 9672
= 21463 21464
spec 15 9670 2361
spec 21465 21403 21466
* 9670 13217
+ 20420 21468
* 9672 51
* 9672 12441
+ 21470 21471
= 21472 1
+ 9670 21468
+ 9672 21471
= 21475 21463
= 21471 1
* 1 21401
* 5 21478
* 5 20130
* 17 21480
= 21481 1
* 64 21401
spec 13174 21401 13175
* 59 21401
* 69 20130
* 1 20130
= 21486 21487
refl 21485
law 21489
subst 21488 59 64 13220 21490
= 1 21486
spec 84 21401 13225
subst 21492 21485 21479 21493 21490
subst 21482 21485 21483 21491 21494
subst 21482 21483 21403 21484 21495
* 17 13217
* 5 21497
* 112 12441
* 17 21499
= 21500 70
= 21499 1
* 13217 17
* 12441 1
* 5 324
= 21504 21505
spec 85 17 12987
spec 21506 17 21507
* 70 17
* 148 112
= 21510 9701
spec 9724 1 9725
refl 21509
law 21513
subst 21511 70 13217 21512 21514
= 1 21510
spec 20360 1 20361
spec 9694 17 21517
subst 21516 21509 21497 21518 21514
subst 21502 21509 21503 21515 21519
subst 21502 21503 21478 21508 21520
refl 21498
law 21522
subst 21501 21497 21478 21521 21523
spec 9735 13217 9736
subst 21477 21498 21479 21524 21525
subst 21477 21479 21403 21496 21526
refl 21474
law 21528
subst 21476 21468 21403 21527 21529
+ 1 21471
= 21472 21531
spec 53 9670 2361
refl 21469
law 21534
subst 21532 20420 9670 21533 21535
subst 21473 21474 21462 21530 21536
* 9672 302
+ 21470 9733
= 21538 21539
* 20150 8
* 20150 5
+ 21542 20354
= 21541 21543
all 21544
spec 74 9670 2361
spec 21545 51 21546
spec 21540 13217 21547
subst 21461 21469 21462 21537 21548
subst 21461 21462 21418 21467 21549
refl 21458
law 21551
subst 21460 21452 21418 21550 21552
+ 1 21455
= 21456 21554
= 21454 1
* 51 51
* 51 13217
+ 21557 21558
* 51 12441
+ 21557 21560
= 21561 1
+ 51 21558
+ 51 21560
= 21564 302
spec 56 13217 2361
refl 21563
law 21567
subst 21565 21558 13217 21566 21568
+ 1 21560
= 21561 21570
spec 56 51 2361
refl 21559
law 21573
subst 21571 21557 51 21572 21574
subst 21562 21563 21412 21569 21575
* 51 302
+ 21557 55
= 21577 21578
spec 13108 51 13109
spec 21579 13217 21580
subst 21556 21559 21412 21576 21581
refl 21453
law 21583
subst 21555 21451 21412 21582 21584
subst 21457 21458 21419 21553 21585
* 21414 1
+ 55 9733
= 21587 21588
spec 11897 9670 11898
spec 21589 21412 21590
subst 21417 21453 21419 21586 21591
subst 21417 21419 21406 21450 21592
* 21411 473
* 21414 21395
= 21595 21587
= 21395 1
+ 13217 51
+ 1 12441
= 21431 21599
spec 15 13217 2361
spec 21600 51 21601
s 13217
+ 12441 51
= 1 21604
= 21604 1
+ 13217 0
s 21607
+ 12441 0
s 21609
= 21610 193
add0 13217
law 21612
refl 21608
law 21614
subst 21611 21607 13217 21613 21615
addS 13217 0
law 21617
subst 21606 21608 21603 21616 21618
refl 21598
law 21620
subst 21605 21598 21603 21619 21621
= 21395 193
refl 473
law 21624
subst 21623 70 13217 21512 21625
subst 21597 21603 21598 21622 21626
subst 21597 21598 21412 21602 21627
refl 21594
law 21629
subst 21596 473 21412 21628 21630
* 1 21395
= 21408 21632
= 21407 1
+ 9670 51
spec 21465 51 21466
s 9670
+ 9672 51
= 1 21638
= 21638 1
+ 9670 0
s 21641
+ 9672 0
s 21643
= 21644 193
add0 9670
law 21646
refl 21642
law 21648
subst 21645 21641 9670 21647 21649
addS 9670 0
law 21651
subst 21640 21642 21637 21650 21652
refl 21635
law 21654
subst 21639 21635 21637 21653 21655
= 21407 193
refl 478
law 21658
subst 21657 69 9670 9726 21659
subst 21634 21637 21635 21656 21660
subst 21634 21635 21411 21636 21661
refl 479
law 21663
subst 21633 478 21411 21662 21664
subst 21410 21594 21413 21631 21665
subst 21410 21413 21406 21593 21666
subst 21409 479 21406 21667 21664
+ 21405 51
+ 12441 9672
+ 21420 21670
+ 21671 51
= 21672 1
+ 51 21404
+ 21403 21674
+ 21420 302
+ 51 21429
= 21676 21677
* 17 20153
+ 21679 8
+ 21679 1
+ 5 21681
= 21680 21682
all 21683
spec 34 21403 2361
spec 21684 51 21685
spec 21678 21404 21686
+ 21404 51
+ 21403 21688
+ 21670 51
+ 21420 21690
= 21691 21429
= 21690 1
+ 13217 21411
+ 12441 302
= 21695 21446
spec 21438 51 21439
spec 21696 9670 21697
+ 13217 21635
+ 12441 21638
= 21700 21431
refl 21699
law 21702
subst 21701 21635 21411 21636 21703
+ 21670 1
+ 12441 21463
= 21705 21706
+ 12487 5
+ 21708 1
= 21709 21434
all 21710
spec 23 13217 2361
spec 21711 9670 21712
spec 21707 51 21713
subst 21693 21699 21694 21704 21714
subst 21693 21694 21674 21698 21715
refl 21689
law 21717
subst 21692 21688 21674 21716 21718
+ 21671 1
+ 21420 21705
= 21720 21721
+ 21679 5
+ 21723 1
= 21724 21680
all 21725
spec 23 21403 2361
spec 21726 21404 21727
spec 21722 51 21728
subst 21673 21689 21675 21719 21729
subst 21673 21675 21406 21687 21730
s 21405
= 1 21672
+ 21405 0
s 21734
+ 21671 0
s 21736
= 21737 193
add0 21405
law 21739
refl 21735
law 21741
subst 21738 21734 21405 21740 21742
addS 21405 0
law 21744
subst 21673 21735 21732 21743 21745
refl 21669
law 21747
subst 21733 21669 21732 21746 21748
= 21399 193
= 21398 1
* 1 9670
+ 21752 5
+ 1 21753
* 17 21754
* 5 9672
+ 21756 17
+ 5 21757
* 112 21758
= 21759 1
* 17 21753
+ 70 21761
* 112 21757
+ 148 21763
= 21764 1
+ 13217 21761
+ 12441 21763
= 21767 21431
= 21763 1
* 17 21752
+ 21770 69
* 112 21756
+ 21772 419
= 21773 1
+ 21403 69
+ 21420 419
= 21776 21429
refl 21775
law 21778
subst 21777 69 9670 9726 21779
+ 1 419
= 21773 21781
= 21772 1
* 17 9670
* 1 21784
* 5 20791
= 21786 59
= 20791 1
* 9670 17
spec 9735 17 9736
* 69 17
= 20797 9701
refl 21791
law 21793
subst 21792 69 9670 9726 21794
= 1 20797
* 419 1
* 112 70
= 21797 21798
spec 20360 5 20361
spec 21799 17 21800
subst 21796 21791 21784 21801 21794
subst 21788 21791 21789 21795 21802
subst 21788 21789 21402 21790 21803
refl 21785
law 21805
subst 21787 21784 21402 21804 21806
* 13217 9670
spec 21506 9670 21507
* 70 9670
* 148 9672
= 21811 20129
refl 21810
law 21813
subst 21812 70 13217 21512 21814
= 1 21811
spec 9694 9670 21517
subst 21816 21810 21770 21817 21814
subst 21783 21810 21808 21815 21818
subst 21783 21808 21785 21809 21819
subst 21783 21785 21403 21807 21820
refl 21771
law 21822
subst 21782 21770 21403 21821 21823
subst 21774 21775 21418 21780 21824
+ 21756 1
* 112 21826
+ 21772 324
= 21827 21828
spec 20327 21752 20328
spec 21829 5 21830
subst 21769 21771 21418 21825 21831
refl 21766
law 21833
subst 21768 21761 21418 21832 21834
+ 1 21763
= 21764 21836
refl 21762
law 21838
subst 21837 70 13217 21512 21839
subst 21765 21766 21424 21835 21840
spec 20327 1 20328
spec 13636 21753 21842
subst 21760 21762 21424 21841 21843
subst 21760 21424 21405 21441 21844
= 21398 324
= 21397 1
+ 21753 1
+ 21757 5
= 21849 1
+ 21752 13
+ 21756 8
+ 5 21826
= 21852 21853
* 17 20150
+ 21855 8
+ 21855 1
+ 5 21857
= 21856 21858
all 21859
spec 34 21752 2361
spec 21860 1 21861
spec 21854 5 21862
+ 21752 8
+ 21756 18
= 21865 21826
refl 21864
law 21867
subst 21866 8 13 19736 21868
+ 21757 1
+ 21756 25
= 21870 21871
+ 21855 5
+ 21873 1
= 21874 21856
all 21875
spec 23 21752 2361
spec 21876 5 21877
spec 21872 1 21878
subst 21850 21864 21851 21869 21879
subst 21850 21851 21754 21863 21880
= 21397 13
= 21396 1
* 5 21412
* 17 21415
= 21885 1
+ 5 21752
spec 18924 21752 18925
* 5 13217
+ 9552 21889
* 17 12441
+ 19551 21891
= 21892 1
+ 5 21889
+ 17 21891
= 21895 25
= 21891 1
* 64 17
spec 13174 17 13175
* 59 17
* 69 112
= 21901 9701
refl 21900
law 21903
subst 21902 59 64 13220 21904
= 1 21901
spec 84 17 13225
subst 21906 21900 21889 21907 21904
subst 21897 21900 21898 21905 21908
subst 21897 21898 21752 21899 21909
refl 21894
law 21911
subst 21896 21889 21752 21910 21912
+ 1 21891
= 21892 21914
refl 21890
law 21916
subst 21915 9552 5 19569 21917
subst 21893 21894 21887 21913 21918
spec 19576 13217 19577
subst 21886 21890 21887 21919 21920
subst 21886 21887 21753 21888 21921
= 21396 70
refl 474
law 21924
subst 21923 473 21412 21628 21925
subst 21883 21884 21753 21922 21926
refl 475
law 21928
subst 21882 474 21753 21927 21929
subst 21847 21848 21754 21881 21930
refl 476
law 21932
subst 21846 475 21754 21931 21933
subst 21751 21755 21405 21845 21934
refl 477
law 21936
subst 21750 476 21405 21935 21937
subst 21400 21732 21669 21749 21938
subst 21400 21669 21406 21731 21939
subst 21400 21406 479 21668 21940
gen 21941
gen 21942
gen 21943
mp 483 21394 21944
intro 21945
* 16346 5
* 16952 1
s 21948
= 21947 21949
imp 21950 89
all 21951
imp 21952 89
imp 21953 89
all 21954
imp 21955 89
= 58 435
imp 21957 89
all 21958
spec 17697 193 2361
spec 306 1 2361
mp 306 21960 21961
imp 706 186
imp 17561 21963
spec 21061 17 21062
spec 21964 112 21965
+ 193 5
= 21967 17
spec 492 5 2361
+ 6 17
= 21970 1
+ 51 13
+ 168 5
= 1 21973
= 21973 1
+ 5581 5
= 21976 1
+ 51 18
= 21978 302
refl 11540
law 21980
subst 21979 8 13 19736 21981
+ 5581 1
+ 51 25
= 21983 21984
spec 11542 5 11543
spec 21985 1 21986
subst 21977 11540 21972 21982 21987
= 21973 13
= 168 1
+ 5 51
spec 18924 51 18925
= 1 5605
= 5605 1
s 9315
= 5614 193
refl 21995
law 21997
subst 21996 9315 5 9547 21998
addS 5 0
law 22000
subst 21994 21995 6 21999 22001
refl 21991
law 22003
subst 21993 21991 6 22002 22004
subst 21990 21991 11538 21992 22005
refl 7
law 22007
subst 21989 6 11538 22006 22008
subst 21975 11539 21972 21988 22009
subst 21974 7 21972 22010 22008
+ 302 5
spec 11542 1 11543
spec 11541 5 22013
= 21970 42
= 6 1
+ 1 51
spec 15 1 2361
spec 14 51 22018
= 1 21991
= 21991 1
+ 1 0
s 22022
= 21995 193
add0 1
law 22025
refl 22023
law 22027
subst 22024 22022 1 22026 22028
addS 1 0
law 22030
subst 22021 22023 193 22029 22031
refl 22017
law 22033
subst 22020 22017 193 22032 22034
subst 22016 22017 302 22019 22035
refl 21967
law 22037
subst 22015 193 302 22036 22038
subst 21971 22012 21972 22014 22039
subst 21971 21972 7 22011 22040
subst 21971 7 17 2361 22041
mp 21968 21969 22042
intro 22043
mp 494 21966 22044
mp 1770 22045 2361
mp 4787 21962 22046
* 17839 5
s 21317
= 22048 22049
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
* 16346 1
* 16345 16345
* 16345 22058
s 22059
= 22057 22060
imp 22061 89
all 22062
= 302 16345
imp 22064 89
all 22065
imp 22066 89
spec 417 451 2361
spec 10569 435 10570
mp 10559 22069 10572
mp 17744 22070 2361
mp 22067 22068 22071
* 634 761
s 22073
* 22074 5
s 21302
= 22075 22076
imp 22077 89
all 22078
imp 22079 89
imp 22080 89
all 22081
imp 22082 89
* 632 17
* 632 17838
* 22084 22085
+ 22086 5
* 17839 22087
= 22088 22049
imp 22089 89
all 22090
imp 22091 89
* 369 16345
* 14561 22093
+ 22094 1
spec 22081 22095 2361
* 16346 22095
* 16952 22094
s 22098
= 22097 22099
spec 22090 22094 2361
= 22088 1
* 16346 22094
+ 22103 22057
* 17839 22086
+ 22105 22048
= 22106 1
+ 22103 22060
* 17838 17838
* 17838 22109
s 22110
+ 22105 22111
= 22112 1
* 584 22094
s 22114
+ 22103 22115
* 16890 22086
s 22117
+ 22105 22118
= 22119 1
+ 16346 584
* 22121 22094
s 22122
+ 17839 16890
* 22124 22086
s 22125
* 1 22086
s 22127
= 22126 22128
= 1 16981
= 16981 1
+ 369 168
* 22132 583
s 22133
+ 632 369
* 22135 590
s 22136
= 22137 1
+ 16345 584
s 22139
= 1 22124
+ 17839 1
+ 17838 1
s 22143
= 22142 22144
spec 11 16345 2361
spec 22145 584 22146
refl 22121
law 22148
subst 22141 22121 22140 22147 22149
= 22137 193
* 22135 1
+ 642 374
= 22152 22153
+ 634 5
* 22155 1
+ 10701 59
= 22156 22157
all 22158
spec 80 369 2361
spec 22159 168 22160
spec 22154 583 22161
refl 22134
law 22163
subst 22151 22133 22139 22162 22164
subst 22138 22140 22121 22150 22165
s 10368
= 16981 22167
s 1455
= 1 22135
addS 369 17
law 22171
refl 22132
law 22173
subst 22170 22132 22169 22172 22174
= 634 193
+ 632 112
= 1 22177
refl 1455
law 22179
subst 22178 1455 127 2361 22180
refl 632
law 22182
subst 22176 127 1455 22181 22183
subst 19705 22169 22132 22175 22184
refl 16952
law 22186
subst 22168 632 22132 22185 22187
subst 22131 22134 22121 22166 22188
subst 22130 16952 22121 22189 22187
refl 22123
law 22191
subst 22129 22121 16952 22190 22192
+ 22103 22114
s 22194
+ 22105 22117
s 22196
= 22197 193
= 1 22125
* 22124 1
* 17839 1
* 16890 1
+ 22201 22202
= 22200 22203
+ 22074 5
* 22205 1
* 22074 1
+ 22207 59
= 22206 22208
all 22209
spec 80 16346 2361
spec 22210 584 22211
spec 22204 22094 22212
refl 22122
law 22214
subst 22199 22122 22194 22213 22215
refl 22195
law 22217
subst 22198 22194 22122 22216 22218
addS 22103 22114
law 22220
subst 22120 22195 22123 22219 22221
subst 22120 22123 22099 22193 22222
+ 22105 193
= 22112 22224
= 1 22117
= 22117 1
* 168 14561
* 583 22093
* 22228 22229
* 590 22085
* 1 22231
= 22232 22110
* 369 22084
= 1 22234
= 22234 1
* 369 267
* 632 16110
= 22238 642
refl 22237
law 22240
subst 22239 267 583 2361 22241
+ 21756 12441
+ 9670 22243
+ 5 22244
= 1 22238
= 22238 1
+ 5 9670
* 5583 22248
* 19684 20133
= 22250 1
+ 22248 22243
+ 20133 1
+ 17 21463
= 22253 22254
spec 19457 9670 19458
spec 22255 22243 22256
* 51 22248
* 112 22248
+ 22258 22259
* 51 20133
* 127 20133
+ 22261 22262
= 22263 1
+ 22248 22259
+ 20133 22262
= 22266 22253
= 22262 1
+ 12441 21756
+ 1 12487
= 21435 22270
spec 15 12441 2361
spec 22271 21756 22272
* 112 9670
+ 148 22274
* 127 9672
+ 146 22276
= 22277 1
+ 12441 22274
+ 12487 22276
= 22280 21435
= 22276 1
* 5 419
* 17 2575
= 22284 70
refl 22283
law 22286
subst 22285 419 9672 20498 22287
* 12441 17
* 12487 1
* 17 7545
= 22290 22291
spec 9695 112 9696
spec 22292 17 22293
* 148 17
* 146 112
= 22296 9701
refl 22295
law 22298
subst 22297 148 12441 20830 22299
= 1 22296
* 146 1
* 127 70
= 22302 22303
spec 12939 5 12940
spec 22304 17 22305
subst 22301 22295 22274 22306 22299
subst 22282 22295 22289 22300 22307
subst 22282 22289 22283 22294 22308
subst 22282 22283 21756 22288 22309
refl 22279
law 22311
subst 22281 22274 21756 22310 22312
+ 1 22276
= 22277 22314
refl 22275
law 22316
subst 22315 148 12441 20830 22317
subst 22278 22279 22269 22313 22318
* 127 25
+ 146 7545
= 22320 22321
* 435 8
+ 3386 12990
= 22323 22324
all 22325
spec 74 112 2361
spec 22326 5 22327
spec 22322 9670 22328
subst 22268 22275 22269 22319 22329
subst 22268 22269 22243 22273 22330
refl 22265
law 22332
subst 22267 22259 22243 22331 22333
+ 1 22262
= 22263 22335
= 22261 1
* 51 9670
+ 233 22338
+ 11833 20875
= 22340 1
+ 5 22338
+ 17 20875
= 22343 25
spec 56 9670 2361
refl 22342
law 22346
subst 22344 22338 9670 22345 22347
+ 1 20875
= 22340 22349
refl 22339
law 22351
subst 22350 233 5 13275 22352
subst 22341 22342 22248 22348 22353
spec 20895 9670 20896
subst 22337 22339 22248 22354 22355
refl 22260
law 22357
subst 22336 22258 22248 22356 22358
subst 22264 22265 22252 22334 22359
spec 20990 22248 20991
subst 22251 22260 22252 22360 22361
subst 22251 22252 22245 22257 22362
* 5583 267
* 19684 16110
= 22365 20988
= 16110 1
* 5581 5
* 5583 17
= 22369 1
+ 233 69
+ 11833 419
= 22372 1
+ 5 69
+ 17 419
= 22375 25
refl 22374
law 22377
subst 22376 69 9670 9726 22378
= 22372 21781
refl 22371
law 22381
subst 22380 233 5 13275 22382
subst 22373 22374 22248 22379 22383
= 20969 20972
spec 11897 17 11898
spec 22385 5 22386
subst 22370 22371 22248 22384 22387
= 16110 13217
refl 267
law 22390
subst 22389 168 5581 5628 22391
subst 22367 22368 22248 22388 22392
refl 22364
law 22394
subst 22366 267 22248 22393 22395
* 1 16110
= 22238 22397
subst 22398 369 5583 20470 22241
subst 22247 22364 22249 22396 22399
subst 22247 22249 22245 22363 22400
subst 22246 22237 22245 22401 22241
+ 5 12441
* 5581 22403
+ 17 12487
* 5583 22405
= 22406 1
+ 9670 21756
+ 22403 22408
+ 9672 21855
+ 22405 22410
= 22411 1
+ 12441 22408
+ 5 22413
+ 12487 22410
+ 17 22415
= 22416 25
= 22415 1
+ 9670 22269
+ 12487 21855
+ 9672 22420
= 22421 21463
refl 22419
law 22423
subst 22422 22269 22243 22273 22424
+ 12487 21463
+ 9672 21435
= 22426 22427
+ 12443 8
+ 12443 1
+ 5 22430
= 22429 22431
all 22432
spec 34 12441 2361
spec 22433 9670 22434
spec 22428 21756 22435
subst 22418 22419 22244 22425 22436
refl 22414
law 22438
subst 22417 22413 22244 22437 22439
+ 22405 1
+ 17 21435
= 22441 22442
spec 19457 12441 19458
spec 22443 22408 22444
subst 22412 22414 22245 22440 22445
* 51 22403
* 17 22403
+ 22447 22448
* 51 22405
* 112 22405
+ 22450 22451
= 22452 1
+ 22403 22448
+ 22405 22451
= 22455 22441
= 22451 1
+ 69 21891
* 112 12487
+ 419 22459
= 22460 1
+ 9670 21891
+ 9672 22459
= 22463 21463
= 22459 1
* 9670 112
spec 9735 112 9736
* 419 127
= 22468 13031
refl 21901
law 22470
subst 22469 69 9670 9726 22471
= 1 22468
spec 21799 112 21800
subst 22473 21901 21891 22474 22471
subst 22465 21901 22466 22472 22475
subst 22465 22466 21756 22467 22476
refl 22462
law 22478
subst 22464 21891 21756 22477 22479
+ 1 22459
= 22460 22481
refl 22458
law 22483
subst 22482 69 9670 9726 22484
subst 22461 22462 22408 22480 22485
* 112 25
+ 419 324
= 22487 22488
spec 20327 5 20328
spec 22489 12441 22490
subst 22457 22458 22408 22486 22491
refl 22454
law 22493
subst 22456 22448 22408 22492 22494
+ 1 22451
= 22452 22496
= 22450 1
+ 233 21560
* 51 12487
+ 11833 22500
= 22501 1
+ 5 21560
+ 17 22500
= 22504 25
spec 56 12441 2361
refl 22503
law 22507
subst 22505 21560 12441 22506 22508
+ 1 22500
= 22501 22510
refl 22499
law 22512
subst 22511 233 5 13275 22513
subst 22502 22503 22403 22509 22514
spec 20895 12441 20896
subst 22498 22499 22403 22515 22516
refl 22449
law 22518
subst 22497 22447 22403 22517 22519
subst 22453 22454 22409 22495 22520
spec 22385 22403 22386
subst 22407 22449 22409 22521 22522
subst 22407 22409 22245 22446 22523
* 5581 14561
* 5583 22084
= 22526 20969
= 22084 1
* 5583 5
* 19684 17
= 22530 1
+ 233 148
+ 11833 146
= 22533 1
+ 5 148
+ 17 146
= 22536 25
refl 22535
law 22538
subst 22537 148 12441 20830 22539
+ 1 146
= 22533 22541
refl 22532
law 22543
subst 22542 233 5 13275 22544
subst 22534 22535 22403 22540 22545
spec 20990 5 20991
subst 22531 22532 22403 22546 22547
= 22084 13217
refl 14561
law 22550
subst 22549 369 5583 20470 22551
subst 22528 22529 22403 22548 22552
refl 22525
law 22554
subst 22527 14561 22403 22553 22555
* 1 22084
= 22234 22557
refl 22228
law 22559
subst 22558 168 5581 5628 22560
subst 22236 22525 22404 22556 22561
subst 22236 22404 22245 22524 22562
subst 22236 22245 22237 22402 22563
subst 22236 22237 16345 22242 22564
subst 22235 22228 16345 22565 22560
* 17838 1
= 22567 22110
= 1 22231
= 22231 1
* 583 369
* 22571 16345
* 590 632
* 22573 17838
* 1 17838
= 22574 22575
spec 10382 369 10383
refl 22572
law 22578
subst 22576 22571 16345 22577 22579
= 1 22574
* 22573 1
* 590 642
= 22582 22583
spec 10413 369 10414
spec 22584 16345 22585
subst 22581 22572 22229 22586 22579
subst 22570 22572 22058 22580 22587
refl 22229
law 22589
subst 22569 22229 22058 22588 22590
refl 22059
law 22592
subst 22568 22058 22229 22591 22593
subst 22233 16345 22228 22566 22594
* 22084 1
* 16890 22596
* 22234 9652
= 22597 22598
* 16936 59
* 639 13490
= 22600 22601
all 22602
* 11808 59
* 1376 70
= 22604 22605
all 22606
all 22607
spec 425 168 2361
spec 22608 583 22609
spec 22603 14561 22610
spec 22599 22093 22611
subst 22227 22230 22059 22595 22612
refl 22114
law 22614
subst 22226 22114 22059 22613 22615
refl 22108
law 22617
subst 22225 22059 22114 22616 22618
subst 22113 22116 22099 22223 22619
+ 22105 1
= 22106 22621
refl 22104
law 22623
subst 22622 22057 22060 2361 22624
subst 22107 22108 22099 22620 22625
+ 22086 1
* 17839 22627
+ 22105 22201
= 22628 22629
* 22074 8
+ 22075 22207
= 22631 22632
all 22633
spec 74 16346 2361
spec 22634 22094 22635
spec 22630 1 22636
subst 22102 22104 22099 22626 22637
mp 22100 22101 22638
intro 22639
mp 22092 22096 22640
intro 22641
mp 22083 2361 22642
intro 22643
gen 22644
mp 22063 22072 22645
intro 22646
dne 22647
mp 22056 2361 22648
intro 22649
gen 22650
mp 21959 22047 22651
intro 22652
dne 22653
mp 21956 2361 22654
intro 22655
gen 22656
mp 449 2361 22657
intro 22658
dne 22659
intro 22660
intro 22661
intro 22662
intro 22663
gen 22664
gen 22665
gen 22666
gen 22667
mp 472 21946 22668
intro 22669
* 2575 69
= 22671 1
* 112 83
* 112 69
* 127 22674
= 22675 1
* 112 13173
* 146 148
= 1 22678
spec 22304 70 22305
refl 421
law 22681
subst 22679 421 22677 22680 22682
= 22675 7545
= 22674 1
* 17 148
= 1 22686
= 22686 1
= 22686 70
refl 13173
law 22690
subst 22689 70 13217 21512 22691
subst 22688 21889 21752 21910 22692
subst 22687 13173 21752 22693 22691
* 17 64
= 22274 1
* 1 69
= 22283 59
refl 22697
law 22699
subst 22698 69 9670 9726 22700
* 13217 5
spec 21506 5 21507
* 70 5
= 22295 13217
refl 22704
law 22706
subst 22705 70 13217 21512 22707
= 1 22295
spec 9694 5 21517
subst 22709 22704 22695 22710 22707
subst 22696 22704 22702 22708 22711
subst 22696 22702 22697 22703 22712
subst 22696 22697 21752 22701 22713
= 22674 324
refl 83
law 22716
subst 22715 59 64 13220 22717
subst 22685 22695 21752 22714 22718
subst 22685 21752 13173 22694 22719
refl 22673
law 22721
subst 22684 83 13173 22720 22722
subst 22676 22677 421 22683 22723
spec 20806 59 20807
subst 22672 22673 421 22724 22725
gen 22726
gen 22727
gen 22728
gen 22729
mp 426 22670 22730
intro 22731
spec 408 1 2361
mp 315 22733 2361
* 17 21401
s 22735
= 1403 22736
imp 22737 89
all 22738
imp 22739 89
s 59
* 6 22741
= 22742 412
spec 22738 22741 2361
s 64
* 193 22745
* 1 1
* 1 22747
s 22748
= 22746 22749
subst 7459 5 193 2361 7543
* 6 5
s 22752
* 16578 22753
= 22754 1
+ 22747 22748
+ 22747 22756
+ 22747 22757
+ 1 22758
+ 1 22759
+ 1 22760
+ 51 22761
+ 51 22762
* 193 193
* 193 22764
s 22765
* 6 6
* 6 22767
s 22768
= 1 22769
= 22769 1
+ 22762 51
+ 410 411
+ 410 22773
+ 410 22774
+ 5 22775
+ 5 22776
+ 5 22777
+ 51 22778
+ 22779 51
= 22780 1
+ 22761 51
+ 51 22782
+ 22778 51
+ 51 22784
= 22785 302
= 22784 1
+ 51 22760
+ 1 22788
spec 20925 22760 20927
+ 22760 51
+ 1 22791
+ 22777 51
+ 5 22793
= 22794 8
= 22793 1
+ 51 22759
+ 1 22797
spec 20925 22759 20927
+ 22759 51
+ 1 22800
+ 22776 51
+ 5 22802
= 22803 8
= 22802 1
+ 51 22758
+ 1 22806
spec 20925 22758 20927
+ 22758 51
+ 1 22809
+ 22775 51
+ 5 22811
= 22812 8
= 22811 1
+ 51 22757
+ 22747 22815
+ 410 302
+ 410 1
+ 51 22818
= 22817 22819
+ 21401 8
+ 21401 1
+ 5 22822
= 22821 22823
all 22824
spec 34 22747 2361
spec 22825 51 22826
spec 22820 22757 22827
+ 22757 51
+ 22747 22829
+ 22774 51
+ 410 22831
= 22832 22818
= 22831 1
+ 51 22756
+ 22747 22835
spec 22820 22756 22827
+ 22756 51
+ 22747 22838
+ 22773 51
+ 410 22840
= 22841 22818
= 22840 1
+ 51 22748
+ 22747 22844
spec 22820 22748 22827
+ 22748 51
+ 22747 22847
+ 411 51
+ 410 22849
= 22850 22818
+ 411 1
+ 1 411
= 22852 22853
spec 15 22748 2361
spec 22854 51 22855
refl 22848
law 22857
subst 22851 22847 22844 22856 22858
+ 22773 1
+ 410 22852
= 22860 22861
+ 21401 5
+ 22863 1
= 22864 22821
all 22865
spec 23 22747 2361
spec 22866 22748 22867
spec 22862 51 22868
subst 22843 22848 22845 22859 22869
subst 22843 22845 22835 22846 22870
refl 22839
law 22872
subst 22842 22838 22835 22871 22873
+ 22774 1
+ 410 22860
= 22875 22876
spec 22866 22756 22867
spec 22877 51 22878
subst 22834 22839 22836 22874 22879
subst 22834 22836 22815 22837 22880
refl 22830
law 22882
subst 22833 22829 22815 22881 22883
+ 22775 1
+ 410 22875
= 22885 22886
spec 22866 22757 22867
spec 22887 51 22888
subst 22814 22830 22816 22884 22889
subst 22814 22816 22806 22828 22890
refl 22810
law 22892
subst 22813 22809 22806 22891 22893
+ 22776 1
+ 5 22885
= 22895 22896
spec 22 22758 19498
spec 22897 51 22898
subst 22805 22810 22807 22894 22899
subst 22805 22807 22797 22808 22900
refl 22801
law 22902
subst 22804 22800 22797 22901 22903
+ 22777 1
+ 5 22895
= 22905 22906
spec 22 22759 19498
spec 22907 51 22908
subst 22796 22801 22798 22904 22909
subst 22796 22798 22788 22799 22910
refl 22792
law 22912
subst 22795 22791 22788 22911 22913
+ 22778 1
+ 5 22905
= 22915 22916
spec 22 22760 19498
spec 22917 51 22918
subst 22787 22792 22789 22914 22919
subst 22787 22789 22762 22790 22920
refl 22783
law 22922
subst 22786 22782 22762 22921 22923
+ 22779 1
+ 51 22915
= 22925 22926
spec 11542 22761 11543
spec 22927 51 22928
subst 22781 22783 22763 22924 22929
s 22762
= 1 22780
+ 22762 0
s 22933
+ 22779 0
s 22935
= 22936 193
add0 22762
law 22938
refl 22934
law 22940
subst 22937 22933 22762 22939 22941
addS 22762 0
law 22943
subst 22781 22934 22931 22942 22944
refl 22772
law 22946
subst 22932 22772 22931 22945 22947
= 22769 193
= 22768 1
+ 1 22747
+ 1 22951
+ 51 22952
* 302 22953
+ 5 410
+ 5 22955
+ 51 22956
* 11538 22957
= 22958 1
+ 1 22757
+ 22953 22960
+ 5 22774
+ 22957 22962
= 22963 1
+ 22952 22960
+ 51 22965
+ 22956 22962
+ 51 22967
= 22968 302
= 22967 1
+ 22951 22960
+ 1 22971
+ 22955 22962
+ 5 22973
= 22974 8
= 22973 1
+ 22747 22960
+ 1 22977
+ 410 22962
+ 5 22979
= 22980 8
+ 410 8
+ 5 22818
= 22982 22983
spec 22825 1 22826
spec 22984 22757 22985
refl 22978
law 22987
subst 22981 22977 22759 22986 22988
+ 22955 1
= 22990 22983
spec 22 22747 19498
spec 22991 22960 22992
subst 22976 22978 22760 22989 22993
refl 22972
law 22995
subst 22975 22971 22760 22994 22996
+ 22956 1
+ 5 22990
= 22998 22999
spec 22 22951 19498
spec 23000 22960 23001
subst 22970 22972 22761 22997 23002
refl 22966
law 23004
subst 22969 22965 22761 23003 23005
+ 22957 1
+ 51 22998
= 23007 23008
spec 11542 22952 11543
spec 23009 22960 23010
subst 22964 22966 22762 23006 23011
* 51 22953
* 1 22953
+ 23013 23014
* 51 22957
* 5 22957
+ 23016 23017
= 23018 1
+ 22953 23014
+ 22957 23017
= 23021 23007
= 23017 1
* 1 22952
+ 52 23024
* 5 22956
+ 9552 23026
= 23027 1
+ 1 23024
+ 5 23026
= 23030 8
= 23026 1
* 1 22951
+ 22747 23033
* 5 22955
+ 410 23035
= 23036 22818
* 5 8
+ 410 59
= 23038 23039
spec 73 1 19597
spec 23040 22747 23041
refl 23034
law 23043
subst 23037 23033 22756 23042 23044
spec 23040 22951 23041
subst 23032 23034 22757 23045 23046
refl 23029
law 23048
subst 23031 23024 22757 23047 23049
+ 1 23026
= 23027 23051
refl 23025
law 23053
subst 23052 52 1 9555 23054
subst 23028 23029 22960 23050 23055
spec 19611 22952 19612
subst 23023 23025 22960 23056 23057
refl 23020
law 23059
subst 23022 23014 22960 23058 23060
+ 1 23017
= 23018 23062
= 23016 1
* 51 22952
+ 21557 23065
* 51 22956
+ 21557 23067
= 23068 1
+ 51 23065
+ 51 23067
= 23071 302
= 23067 1
* 51 22951
+ 55 23074
* 51 22955
+ 233 23076
= 23077 1
+ 1 23074
+ 5 23076
= 23080 8
= 23076 1
* 51 22747
+ 55 23083
* 51 410
+ 233 23085
= 23086 1
+ 1 23083
+ 5 23085
= 23089 8
spec 56 22747 2361
refl 23088
law 23092
subst 23090 23083 22747 23091 23093
+ 1 23085
= 23086 23095
refl 23084
law 23097
subst 23096 55 1 13655 23098
subst 23087 23088 22951 23094 23099
spec 13108 1 13109
spec 13107 22747 23101
subst 23082 23084 22951 23100 23102
refl 23079
law 23104
subst 23081 23074 22951 23103 23105
+ 1 23076
= 23077 23107
refl 23075
law 23109
subst 23108 55 1 13655 23110
subst 23078 23079 22952 23106 23111
spec 13107 22951 23101
subst 23073 23075 22952 23112 23113
refl 23070
law 23115
subst 23072 23065 22952 23114 23116
+ 1 23067
= 23068 23118
refl 23066
law 23120
subst 23119 21557 51 21572 23121
subst 23069 23070 22953 23117 23122
spec 21579 22952 21580
subst 23064 23066 22953 23123 23124
refl 23015
law 23126
subst 23063 23013 22953 23125 23127
subst 23019 23020 22961 23061 23128
spec 11897 1 11898
spec 11896 22953 23130
subst 22959 23015 22961 23129 23131
subst 22959 22961 22762 23012 23132
* 302 22764
* 11538 22767
= 23135 11894
= 22767 1
* 302 302
* 11538 11538
= 23139 1
+ 302 22951
spec 11541 22951 22013
* 1 302
+ 21577 23143
* 51 11538
* 5 11538
+ 23145 23146
= 23147 1
+ 302 23143
+ 11538 23146
= 23150 11539
= 23146 1
+ 52 22747
+ 9552 410
+ 1 410
= 23154 23155
refl 23153
law 23157
subst 23156 52 1 9555 23158
spec 19611 1 19612
subst 23152 23153 22951 23159 23160
refl 23149
law 23162
subst 23151 23143 22951 23161 23163
+ 1 23146
= 23147 23165
= 23145 1
+ 21557 233
= 23168 1
+ 51 55
+ 51 233
= 23171 302
refl 23170
law 23173
subst 23172 55 1 13655 23174
+ 1 233
= 23168 23176
refl 21578
law 23178
subst 23177 21557 51 21572 23179
subst 23169 23170 302 23175 23180
spec 21579 1 21580
subst 23167 21578 302 23181 23182
refl 23144
law 23184
subst 23166 21577 302 23183 23185
subst 23148 23149 23141 23164 23186
spec 11896 302 23130
subst 23140 23144 23141 23187 23188
subst 23140 23141 22953 23142 23189
* 302 193
* 11538 6
= 23192 11894
refl 23191
law 23194
subst 23193 193 302 22036 23195
* 1 6
= 22767 23197
refl 22764
law 23199
subst 23198 193 302 22036 23200
subst 23137 23191 23138 23196 23201
subst 23137 23138 22953 23190 23202
refl 23134
law 23204
subst 23136 22764 22953 23203 23205
* 1 22767
= 22768 23207
refl 22765
law 23209
subst 23208 193 302 22036 23210
subst 22950 23134 22954 23206 23211
subst 22950 22954 22762 23133 23212
refl 22766
law 23214
subst 22949 22765 22762 23213 23215
subst 22771 22931 22772 22948 23216
subst 22771 22772 22763 22930 23217
subst 22770 22766 22763 23218 23215
+ 51 302
+ 51 22951
* 23220 23221
+ 51 11538
+ 51 22955
* 23223 23224
= 23225 1
+ 1 22960
+ 51 23227
+ 23221 23228
+ 5 22962
+ 51 23230
+ 23224 23231
= 23232 1
+ 22951 23228
+ 51 23234
+ 22955 23231
+ 51 23236
= 23237 302
= 23236 1
+ 22747 23228
+ 1 23240
+ 410 23231
+ 5 23242
= 23243 8
= 23242 1
+ 22747 23227
+ 51 23246
+ 410 23230
+ 51 23248
= 23249 302
= 23248 1
spec 22984 22960 22985
subst 23251 22978 22760 22989 23252
refl 23247
law 23254
subst 23250 23246 22760 23253 23255
spec 22820 23227 22827
subst 23245 23247 22788 23256 23257
refl 23241
law 23259
subst 23244 23240 22788 23258 23260
spec 22991 23228 22992
subst 23239 23241 22789 23261 23262
subst 23239 22789 22762 22790 23263
refl 23235
law 23265
subst 23238 23234 22762 23264 23266
+ 23224 1
+ 51 22990
= 23268 23269
spec 11542 22951 11543
spec 23270 23228 23271
subst 23233 23235 22763 23267 23272
* 51 23221
* 302 23221
+ 23274 23275
* 51 23224
* 11538 23224
+ 23277 23278
= 23279 1
+ 23221 23275
+ 23224 23278
= 23282 23268
= 23278 1
+ 1 22756
+ 23221 23285
+ 5 22773
+ 23224 23287
= 23288 1
+ 22951 23285
+ 51 23290
+ 22955 23287
+ 51 23292
= 23293 302
= 23292 1
+ 22747 23285
+ 1 23296
+ 410 23287
+ 5 23298
= 23299 8
spec 22984 22756 22985
refl 23297
law 23302
subst 23300 23296 22960 23301 23303
spec 22991 23285 22992
subst 23295 23297 23227 23304 23305
refl 23291
law 23307
subst 23294 23290 23227 23306 23308
spec 23270 23285 23271
subst 23289 23291 23228 23309 23310
* 1 23221
+ 23274 23312
* 5 23224
+ 23277 23314
= 23315 1
+ 23221 23312
+ 23224 23314
= 23318 23268
= 23314 1
+ 52 23033
+ 9552 23035
= 23322 1
+ 1 23033
+ 5 23035
= 23325 8
refl 23324
law 23327
subst 23326 23033 22756 23042 23328
+ 1 23035
= 23322 23330
refl 23321
law 23332
subst 23331 52 1 9555 23333
subst 23323 23324 23285 23329 23334
spec 19611 22951 19612
subst 23320 23321 23285 23335 23336
refl 23317
law 23338
subst 23319 23312 23285 23337 23339
+ 1 23314
= 23315 23341
= 23277 1
+ 21557 23074
+ 21557 23076
= 23345 1
+ 51 23074
+ 51 23076
= 23348 302
refl 23347
law 23350
subst 23349 23074 22951 23103 23351
= 23345 23107
refl 23344
law 23354
subst 23353 21557 51 21572 23355
subst 23346 23347 23221 23352 23356
spec 21579 22951 21580
subst 23343 23344 23221 23357 23358
refl 23313
law 23360
subst 23342 23274 23221 23359 23361
subst 23316 23317 23286 23340 23362
spec 11896 23221 23130
subst 23284 23313 23286 23363 23364
subst 23284 23286 23228 23311 23365
refl 23281
law 23367
subst 23283 23275 23228 23366 23368
+ 1 23278
= 23279 23370
refl 23276
law 23372
subst 23371 23274 23221 23359 23373
subst 23280 23281 23229 23369 23374
* 23223 1
+ 55 11894
= 23376 23377
spec 11897 302 11898
spec 23378 23221 23379
subst 23226 23276 23229 23375 23380
subst 23226 23229 22763 23273 23381
* 193 1
s 23383
* 23220 23384
* 23223 22753
= 23386 23376
= 22753 1
+ 22951 51
+ 22955 51
= 23390 1
+ 51 22747
+ 1 23392
spec 20925 22747 20927
+ 22747 51
+ 1 23395
+ 410 51
+ 5 23397
= 23398 8
= 22818 23155
spec 15 22747 2361
spec 23400 51 23401
refl 23396
law 23403
subst 23399 23395 23392 23402 23404
spec 22991 51 22992
subst 23391 23396 23393 23405 23406
subst 23391 23393 23221 23394 23407
s 22951
= 1 23390
+ 22951 0
s 23411
+ 22955 0
s 23413
= 23414 193
add0 22951
law 23416
refl 23412
law 23418
subst 23415 23411 22951 23417 23419
addS 22951 0
law 23421
subst 23391 23412 23409 23420 23422
refl 23389
law 23424
subst 23410 23389 23409 23423 23425
= 22753 193
= 22752 1
* 302 1
* 11538 5
= 23430 1
+ 55 22747
+ 233 410
= 23433 23155
refl 23432
law 23435
subst 23434 55 1 13655 23436
spec 11896 1 23130
subst 23431 23432 22951 23437 23438
= 22752 64
refl 23383
law 23441
subst 23440 193 302 22036 23442
subst 23428 23429 22951 23439 23443
refl 23384
law 23445
subst 23427 23383 22951 23444 23446
subst 23388 23409 23389 23426 23447
subst 23388 23389 23221 23408 23448
refl 23385
law 23450
subst 23387 23384 23221 23449 23451
* 1 22753
= 22754 23453
s 193
= 16578 1
+ 302 51
+ 11538 51
= 23458 1
+ 51 22017
+ 51 21991
= 23461 302
refl 23460
law 23463
subst 23462 22017 302 22019 23464
spec 11541 51 22013
subst 23459 23460 23220 23465 23466
s 302
= 1 23458
+ 302 0
s 23470
+ 11538 0
s 23472
= 23473 193
add0 302
law 23475
refl 23471
law 23477
subst 23474 23470 302 23476 23478
addS 302 0
law 23480
subst 23459 23471 23468 23479 23481
refl 23457
law 23483
subst 23469 23457 23468 23482 23484
= 16578 193
refl 23455
law 23487
subst 23486 193 302 22036 23488
subst 23456 23468 23457 23485 23489
subst 23456 23457 23220 23467 23490
* 23455 23384
refl 23492
law 23493
subst 23454 23455 23220 23491 23494
subst 22755 23385 23222 23452 23495
subst 22755 23222 22763 23382 23496
subst 22755 22763 22766 23219 23497
subst 22750 193 5 22751 23498
mp 22743 22744 23499
intro 23500
mp 22740 2361 23501
intro 23502
gen 23503
mp 196 22734 23504
intro 23505
dne 23506
intro 23507
gen 23508
mp 418 22732 23509
intro 23510
spec 9583 1 9584
mp 315 23512 2361
mp 7922 23513 7964
intro 23514
mp 192 7976 23515
intro 23516
gen 23517
mp 409 23511 23518
intro 23519
imp 396 89
all 23521
= 18221 17
imp 23523 89
all 23524
imp 23525 89
imp 23526 89
imp 687 23527
imp 23528 89
imp 23529 89
all 23530
imp 23531 89
* 193 5
spec 386 23533 2361
spec 23532 17 23534
imp 695 89
all 23536
imp 23537 89
spec 23536 1 2361
imp 18228 695
* 452 1
+ 23541 5
= 23542 583
imp 23543 89
all 23544
imp 23545 89
imp 23546 89
imp 16075 23547
imp 23548 89
imp 23549 16084
all 23550
= 389 590
imp 23552 89
all 23553
imp 23554 89
imp 23555 89
imp 257 23556
imp 23557 89
= 590 259
imp 23559 89
all 23560
imp 23561 89
imp 23562 89
imp 257 23563
imp 23564 89
imp 23558 23565
all 23566
all 23567
spec 400 112 2361
spec 23568 17 23569
spec 23551 5 23570
spec 23540 1 23571
mp 396 23572 2361
mp 266 23539 23573
intro 23574
mp 23538 2361 23575
intro 23576
gen 23577
mp 23522 23535 23578
intro 23579
dne 23580
gen 23581
gen 23582
gen 23583
mp 407 23520 23584
intro 23585
mp 395 2361 18367
intro 23587
dne 23588
mp 257 2361 23589
mp 393 2361 2361
intro 23591
intro 23592
mp 395 2361 23593
intro 23594
dne 23595
spec 535 1 2361
= 1 18380
subst 23598 389 127 2361 18388
subst 2606 389 259 18389 23599
mp 260 23597 23600
intro 23601
mp 537 2361 23602
intro 23603
gen 23604
mp 392 23596 23605
intro 23606
dne 23607
mp 263 23590 23608
intro 23609
intro 23610
gen 23611
gen 23612
gen 23613
gen 23614
mp 401 23586 23615
intro 23616
= 375 168
imp 23618 89
all 23619
imp 23620 89
imp 23621 89
imp 373 23622
imp 23623 89
imp 23624 89
all 23625
imp 23626 89
imp 385 23627
all 23628
= 7 168
imp 23630 89
all 23631
imp 23632 89
+ 1403 5
= 23634 0
imp 23635 89
all 23636
imp 23637 89
imp 23638 89
imp 23633 23639
imp 23640 89
imp 23641 89
all 23642
imp 23643 89
ind 385
+ 58 0
= 23646 0
imp 23647 89
all 23648
imp 23649 89
imp 23650 89
imp 306 23651
imp 23652 89
spec 23642 0 2361
mp 306 2361 21961
* 193 0
+ 23656 0
= 23657 0
spec 23648 0 2361
* 6 0
+ 23660 0
= 23661 1
mul0 193
law 23663
add0 23656
law 23665
subst 23662 23656 0 23664 23666
mp 23658 23659 23667
intro 23668
mp 23650 23655 23669
intro 23670
mp 23653 23654 23671
intro 23672
mp 23644 23645 23673
+ 642 5
= 23675 369
imp 23676 89
all 23677
imp 23678 89
imp 23679 89
imp 9140 23680
imp 23681 89
imp 23682 89
all 23683
imp 23684 89
mp 379 2361 2361
intro 23686
intro 23687
mp 381 2361 23688
intro 23689
dne 23690
+ 10701 5
= 23692 632
imp 23693 89
all 23694
imp 23695 89
imp 23696 89
imp 21165 23697
imp 23698 89
imp 23699 89
all 23700
imp 23701 89
= 6 369
imp 23703 89
= 8406 632
imp 23705 89
all 23706
imp 23707 89
+ 642 168
= 23709 369
imp 23710 89
all 23711
imp 23712 89
imp 23713 89
imp 23708 23714
imp 23715 89
spec 23700 6 2361
imp 21990 89
imp 23718 8466
imp 15151 23719
spec 210 6 2361
spec 23720 369 23721
mp 17578 23722 2361
mp 23704 23723 2361
mp 23708 2361 23724
+ 374 6
= 23726 168
spec 23711 1 2361
+ 639 168
= 23729 1
s 375
s 18410
= 23732 193
refl 23731
law 23734
subst 23733 375 17 2361 23735
addS 374 5
law 23737
subst 23730 23731 168 23736 23738
mp 23727 23728 23739
intro 23740
mp 23713 23725 23741
intro 23742
mp 23716 23717 23743
intro 23744
mp 23702 2361 23745
intro 23746
+ 642 0
= 23748 369
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
imp 10563 23753
imp 23754 89
spec 23700 0 2361
spec 306 112 2361
mp 10563 2361 23757
* 369 193
+ 23759 0
= 23760 168
spec 23750 193 2361
+ 18813 0
= 23763 1
+ 374 369
= 18658 1
+ 64 1
+ 64 168
= 23767 23768
= 1 632
= 1 168
refl 6
law 23772
subst 23771 6 369 2361 23773
refl 369
law 23775
subst 23770 369 6 23774 23776
+ 58 6
refl 23778
law 23779
subst 23769 6 369 23777 23780
subst 23766 23726 168 23739 23781
mulS 369 1
law 23783
add0 23759
law 23785
subst 23764 23759 23765 23784 23786
subst 23764 23765 168 23782 23787
mp 23761 23762 23788
intro 23789
mp 23752 23758 23790
intro 23791
mp 23755 23756 23792
intro 23793
mp 23702 2361 23794
intro 23795
mp 23704 23747 23796
intro 23797
dne 23798
mp 23702 2361 23799
intro 23800
gen 23801
mp 378 23691 23802
intro 23803
dne 23804
intro 23805
mp 381 2361 18549
intro 23807
dne 23808
mp 373 23806 23809
mp 23685 2361 23810
intro 23811
gen 23812
mp 384 2361 23813
intro 23814
dne 23815
intro 23816
gen 23817
mp 23629 23674 23818
gen 23819
mp 387 23617 23820
intro 23821
imp 8471 354
imp 315 23823
all 23824
imp 23825 358
imp 23826 89
imp 23827 89
imp 315 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 366 23833
all 23834
imp 7895 354
imp 315 23836
all 23837
imp 23838 200
imp 23839 89
imp 23840 89
imp 315 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
ind 366
= 59 168
imp 23848 89
all 23849
imp 23850 89
imp 7895 23851
imp 315 23852
all 23853
imp 102 89
imp 23854 23855
imp 23856 89
imp 23857 89
imp 306 23858
imp 23859 89
spec 23844 193 2361
= 302 0
imp 23862 89
all 23863
imp 23864 89
spec 181 0 2361
imp 108 315
imp 311 23867
all 23868
spec 125 51 2361
spec 23869 1 23870
spec 23868 0 23871
mp 315 23872 2361
mp 7895 23873 2361
mp 23865 23866 23874
intro 23875
dne 23876
intro 23877
intro 23878
gen 23879
mp 23854 2361 23880
mp 102 23881 18203
intro 23882
mp 23857 23655 23883
intro 23884
mp 23860 23861 23885
intro 23886
mp 23846 23847 23887
= 8 632
imp 23889 89
all 23890
imp 23891 89
imp 23892 354
imp 315 23893
all 23894
imp 706 89
imp 23895 23896
imp 23897 89
imp 23898 89
imp 315 23899
imp 23900 89
imp 23901 89
all 23902
imp 23903 89
* 5 168
= 302 23905
imp 23906 89
all 23907
imp 23908 89
* 17 369
= 59 23910
imp 23911 89
all 23912
imp 23913 89
imp 8471 23914
imp 315 23915
all 23916
= 113 23905
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
imp 23917 23922
imp 23923 89
imp 23924 89
imp 23909 23925
imp 23926 89
spec 23902 23197 2361
= 302 168
imp 23929 89
all 23930
imp 23931 89
spec 322 1 2361
spec 321 6 23933
mp 315 23934 2361
spec 306 5 2361
mp 23932 23935 23936
mp 23909 2361 23937
imp 23771 89
imp 3648 89
all 23940
imp 23941 89
= 70 148
imp 23943 89
all 23944
imp 23945 89
imp 23942 23946
spec 335 1 2361
spec 334 5 23948
spec 23947 168 23949
imp 434 487
imp 315 23951
spec 23952 1 2361
mp 315 23953 2361
spec 337 17 21283
spec 209 168 18901
mp 8471 23956 2361
mp 23939 23957 2361
mp 373 23955 23958
mp 350 23954 23959
mp 354 23950 23960
mp 23914 2361 23961
intro 23962
= 64 23905
spec 23912 5 2361
= 13217 23910
subst 6473 1 168 2361 6744
* 1 369
= 374 23968
spec 66 168 2361
spec 23969 5 23970
subst 23966 168 1 23967 23971
mp 23964 23965 23972
intro 23973
mp 23914 2361 23974
intro 23975
mp 23939 23963 23976
intro 23977
dne 23978
intro 23979
intro 23980
gen 23981
mp 23917 2361 23982
= 8 23905
imp 23984 89
all 23985
imp 23986 89
spec 17372 1 17373
spec 19049 23197 23988
mp 121 23989 2361
spec 345 1 2361
spec 344 6 23991
mp 23932 23992 23936
mp 23987 23990 23993
mp 23921 23983 23994
intro 23995
mp 23924 23938 23996
intro 23997
mp 23927 23928 23998
intro 23999
intro 24000
mp 121 2361 2361
intro 24002
intro 24003
mp 359 2361 24004
intro 24005
dne 24006
mp 121 24001 24007
intro 24008
mp 357 2361 2361
intro 24010
intro 24011
mp 359 2361 24012
intro 24013
dne 24014
mp 357 24009 24015
intro 24016
mp 360 2361 2361
intro 24018
intro 24019
mp 362 2361 24020
intro 24021
dne 24022
mp 360 24017 24023
intro 24024
mp 362 2361 17539
intro 24026
dne 24027
mp 315 24025 24028
intro 24029
mp 363 24030 2361
mp 23904 2361 24031
intro 24032
gen 24033
mp 365 2361 24034
intro 24035
dne 24036
intro 24037
gen 24038
mp 23835 23888 24039
gen 24040
mp 368 23822 24041
intro 24042
+ 19551 1
= 24044 69
imp 24045 89
all 24046
imp 24047 89
= 25 19551
imp 24049 89
all 24050
imp 24051 89
= 113 20314
imp 24053 89
all 24054
imp 24055 89
+ 20314 1
= 24057 5
imp 24058 89
all 24059
imp 24060 89
imp 24061 121
imp 24056 24062
spec 19050 9552 19051
spec 24063 59 24064
= 5 9552
spec 4636 9552 4637
= 1 19551
refl 9552
law 24069
subst 24068 9552 5 19569 24070
mp 24066 24067 24071
mp 24052 24065 24072
= 24057 148
imp 24074 89
all 24075
imp 24076 89
imp 315 24077
imp 3368 24078
= 147 3373
imp 24080 89
all 24081
imp 24082 89
imp 108 24083
imp 3372 24084
all 24085
= 2561 112
imp 24087 89
all 24088
imp 24089 89
= 3385 148
imp 24091 89
all 24092
imp 24093 89
imp 108 24094
imp 24090 24095
all 24096
all 24097
spec 157 5 2361
spec 24098 5 24099
spec 24086 51 24100
spec 24079 1 24101
mp 9287 24102 17572
mp 315 24103 2361
mp 24048 24073 24104
intro 24105
gen 24106
gen 24107
mp 346 24043 24108
intro 24109
+ 5605 1
= 24111 21991
imp 24112 89
all 24113
imp 24114 89
= 5547 18
imp 24116 89
all 24117
imp 24118 89
imp 24119 4973
all 24120
spec 166 5 2361
spec 24121 1 24122
spec 164 51 24123
= 169 21991
imp 24125 89
all 24126
imp 24127 89
= 24111 168
imp 24129 89
all 24130
imp 24131 89
+ 5610 1
= 24133 369
imp 24134 89
all 24135
imp 24136 89
= 24133 5
imp 24138 89
all 24139
imp 24140 89
imp 15151 24141
imp 24137 24142
+ 19706 1
= 24144 17
imp 24145 89
all 24146
imp 24147 89
= 24144 5
imp 24149 89
all 24150
imp 24151 89
imp 108 24152
imp 24148 24153
all 24154
spec 125 21991 2361
spec 24155 6 24156
spec 24143 22017 24157
= 21991 6
imp 21994 24141
spec 110 21991 2361
spec 24160 6 24161
subst 23771 6 11538 22006 23773
subst 21994 11538 6 24163 21992
mp 24159 24162 24164
mp 24132 24158 24165
= 7 21991
imp 24167 89
all 24168
imp 24169 89
= 736 168
imp 24171 89
all 24172
imp 24173 89
imp 186 15151
imp 24174 24175
spec 15156 193 15157
spec 24176 22017 24177
mp 173 24178 2361
= 193 22017
imp 22016 186
spec 110 193 2361
spec 24181 22017 24182
subst 22020 22017 302 22019 22034
subst 22016 302 22017 24184 22036
mp 24180 24183 24185
mp 24170 24179 24186
mp 24128 24166 24187
mp 24115 24124 24188
intro 24189
gen 24190
gen 24191
mp 339 24110 24192
intro 24193
= 7545 419
imp 24195 89
all 24196
imp 24197 89
* 112 64
= 24199 69
spec 24196 64 2361
* 127 9670
= 24202 1
* 324 5
* 3373 17
= 24205 13217
refl 24204
law 24207
subst 24206 324 17 2361 24208
= 1 24205
spec 12939 1 12940
spec 20359 5 24211
subst 24210 24204 24199 24212 24208
subst 24203 24204 69 24209 24213
mp 24200 24201 24214
intro 24215
mp 24198 2361 24216
intro 24217
gen 24218
mp 327 2361 24219
intro 24220
dne 24221
intro 24222
gen 24223
gen 24224
gen 24225
mp 336 24194 24226
intro 24227
+ 21557 1
= 24229 69
imp 24230 89
all 24231
imp 24232 89
= 302 21557
imp 24234 89
all 24235
imp 24236 89
= 24229 5
imp 24238 89
all 24239
imp 24240 89
imp 24241 315
imp 24237 24242
spec 23869 21557 23870
spec 24243 59 24244
= 51 21557
= 51 1
imp 24247 315
spec 110 51 2361
spec 24248 21557 24249
= 1 21557
refl 21557
law 24252
subst 24251 21557 51 21572 24253
mp 24246 24250 24254
mp 24237 24245 24255
= 24229 148
imp 24257 89
all 24258
imp 24259 89
imp 315 24260
imp 564 24261
= 19099 3373
imp 24263 89
all 24264
imp 24265 89
imp 108 24266
imp 430 24267
all 24268
spec 19114 5 19115
spec 24269 51 24270
spec 24262 1 24271
mp 311 24272 2361
mp 315 24273 2361
mp 24233 24256 24274
intro 24275
intro 24276
gen 24277
gen 24278
mp 323 24228 24279
intro 24280
imp 97 306
spec 175 0 2361
spec 24282 1 24283
mp 97 24284 7928
gen 24285
mp 307 24281 24286
intro 24287
= 51 240
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
imp 238 24293
imp 24294 89
= 51 259
imp 24296 89
all 24297
imp 24298 89
imp 24299 89
imp 257 24300
imp 24301 89
= 51 278
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 276 24307
imp 24308 89
imp 24302 24309
imp 251 24310
all 24311
all 24312
imp 24295 89
imp 24313 24314
imp 24315 89
imp 24316 89
imp 24295 24317
imp 24318 89
imp 24319 89
all 24320
imp 24321 89
spec 299 51 2361
s 21557
= 232 24324
imp 24325 89
all 24326
imp 24327 89
* 1 24324
+ 24329 51
= 51 24330
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
imp 24328 24335
imp 24336 89
* 168 51
s 24338
= 7 24339
imp 24340 89
all 24341
imp 24342 89
* 1 24339
+ 24344 5
= 51 24345
imp 24346 89
all 24347
imp 24348 89
imp 24349 89
imp 24343 24350
imp 24351 89
* 270 51
s 24353
= 269 24354
imp 24355 89
all 24356
imp 24357 89
* 1 24354
+ 24359 267
= 51 24360
imp 24361 89
all 24362
imp 24363 89
imp 24364 89
imp 24358 24365
imp 24366 89
imp 24352 24367
imp 251 24368
all 24369
all 24370
imp 24337 89
imp 24371 24372
imp 24373 89
imp 24374 89
imp 24337 24375
imp 24376 89
spec 24320 51 2361
+ 231 0
= 24379 24324
spec 24326 0 2361
= 24379 1
+ 51 51
= 1 24324
= 24324 1
= 1 24383
= 24383 1
+ 51 0
s 24388
= 24389 193
refl 24389
law 24391
subst 24390 24388 51 9148 24392
addS 51 0
law 24394
subst 24387 24389 231 24393 24395
refl 24383
law 24397
subst 24386 24383 231 24396 24398
= 24324 193
refl 24324
law 24401
subst 24400 21557 51 21572 24402
subst 24385 231 24383 24399 24403
subst 24384 24324 24383 24404 24402
+ 24383 0
add0 24383
law 24407
= 24379 22022
refl 24379
law 24410
subst 24409 231 24383 24399 24411
subst 24382 24406 24383 24408 24412
subst 24382 24383 24324 24405 24413
mp 24380 24381 24414
intro 24415
mp 24328 2361 24416
* 0 24324
+ 24418 51
= 51 24419
spec 24332 0 2361
= 1 24419
= 24419 1
+ 0 51
spec 3 51 2361
= 24419 22017
= 24418 1
* 0 24383
spec 49 24383 2361
= 24418 48
refl 24418
law 24431
subst 24430 24324 24383 24404 24432
subst 24427 24428 0 24429 24433
refl 24419
law 24435
subst 24426 24418 0 24434 24436
subst 24423 24424 51 24425 24437
subst 24422 24419 51 24438 24436
mp 24420 24421 24439
intro 24440
mp 24334 24417 24441
intro 24442
mp 24337 2361 24443
mp 24371 2361 17621
mp 24337 24445 24443
intro 24446
mp 24374 24444 24447
intro 24448
mp 24377 24378 24449
intro 24450
mp 24322 24323 24451
intro 24452
mp 301 24288 24453
intro 24454
imp 117 89
= 221 220
* 112 193
= 220 24458
imp 24459 8512
imp 1770 24460
= 24458 221
= 112 5
imp 24462 24463
imp 4973 24464
all 24465
spec 226 5 2361
spec 24466 17 24467
spec 24461 1 24468
imp 23896 434
spec 206 17 2361
spec 24470 5 24471
mp 24456 24472 2361
mp 446 24469 24473
* 112 6
= 1 24475
refl 220
law 24477
subst 24476 220 221 2361 24478
mp 24457 24474 24479
subst 7459 5 17 24480 7543
mp 37 2361 24481
intro 24482
= 24458 220
imp 24484 8510
imp 132 24485
* 127 193
= 24487 221
= 127 5
imp 24488 24489
imp 4977 24490
all 24491
spec 226 17 2361
spec 24492 5 24493
spec 24486 1 24494
mp 117 24495 2361
mp 222 24496 2361
mp 37 2361 24497
intro 24498
mp 24456 24483 24499
intro 24500
dne 24501
intro 24502
gen 24503
gen 24504
gen 24505
mp 230 24455 24506
intro 24507
= 23197 0
= 127 128
= 1 4560
refl 4811
law 24512
subst 24511 4811 112 4813 24513
subst 24510 0 1 7964 24514
subst 9661 113 17 2361 24515
intro 24516
= 23767 0
= 13206 0
imp 24519 191
spec 218 64 2361
spec 24520 1 24521
+ 9670 5
= 24523 1
= 1 23905
mulS 1 5
law 24526
refl 23197
law 24528
subst 24525 23197 23767 24527 24529
subst 24524 23197 0 2361 24530
mp 24518 24522 24531
mp 191 24517 24532
intro 24533
+ 24475 23197
+ 24475 0
= 24535 24536
+ 1 23905
= 24538 22022
= 23905 0
imp 24539 24540
+ 1 23910
= 24542 13
= 23910 5
imp 24543 24544
all 24545
spec 46 23197 2361
spec 24546 0 24547
spec 24541 24475 24548
* 127 168
+ 24550 23905
= 24551 1
* 113 6
* 4967 168
= 24554 1
* 17 6
* 112 168
= 24557 1
+ 24550 0
= 1 24559
add0 24475
law 24561
refl 24536
law 24563
subst 24560 24536 24475 24562 24564
= 1 24550
refl 24475
law 24567
subst 24566 24475 24556 2361 24568
subst 24558 24475 24536 24565 24569
* 1 168
= 24554 24571
refl 24553
law 24573
subst 24572 113 17 2361 24574
subst 24555 24556 24536 24570 24575
+ 12441 112
+ 64 24577
+ 1 24578
= 1 24554
* 5606 11538
+ 5 127
* 24582 5581
= 24583 1
+ 1 64
+ 24585 24577
+ 22248 1
+ 5 13206
= 24587 24588
spec 22 64 19498
spec 24589 24577 24590
* 1 11538
* 112 11538
+ 24592 24593
* 5 5581
* 127 5581
+ 24595 24596
= 24597 1
+ 24585 24593
+ 22248 24596
= 24600 24587
= 24596 1
+ 112 12441
spec 6453 12441 6454
+ 20314 148
* 127 51
+ 24606 146
= 24607 1
+ 112 148
+ 127 146
= 24610 128
refl 24609
law 24612
subst 24611 148 12441 20830 24613
= 24607 22541
spec 53 112 2361
refl 24605
law 24617
subst 24615 20314 112 24616 24618
subst 24608 24609 24603 24614 24619
* 127 302
+ 24606 7545
= 24621 24622
spec 22326 51 22327
spec 24623 5 24624
subst 24602 24605 24603 24620 24625
subst 24602 24603 24577 24604 24626
refl 24599
law 24628
subst 24601 24593 24577 24627 24629
+ 1 24596
= 24597 24631
= 24595 1
+ 52 64
+ 9552 9670
+ 1 9670
= 24635 24636
refl 24634
law 24638
subst 24637 52 1 9555 24639
spec 19611 5 19612
subst 24633 24634 24585 24640 24641
refl 24594
law 24643
subst 24632 24592 24585 24642 24644
subst 24598 24599 24586 24630 24645
* 24582 1
+ 59 7545
= 24647 24648
spec 79 112 19622
spec 24649 11538 24650
subst 24584 24594 24586 24646 24651
subst 24584 24586 24579 24591 24652
* 5606 6
* 24582 168
= 24655 24647
refl 24654
law 24657
subst 24656 6 11538 22006 24658
subst 24572 113 5606 6455 24574
subst 24555 24654 24581 24659 24660
subst 24555 24581 24579 24653 24661
subst 24580 24553 24579 24662 24574
+ 24577 24585
+ 12487 127
+ 24665 22248
= 24666 1
+ 64 112
+ 1 24668
+ 12441 24669
+ 9670 127
+ 5 24671
+ 12487 24672
= 24673 1
+ 12441 24668
+ 1 24675
+ 12487 24671
+ 5 24677
= 24678 8
+ 12487 13206
+ 9670 21435
= 24680 24681
spec 22433 64 22434
spec 24682 112 24683
refl 24676
law 24685
subst 24679 24675 24578 24684 24686
spec 22433 1 22434
spec 21437 24668 24688
subst 24674 24676 24579 24687 24689
+ 112 24585
+ 12441 24691
+ 127 22248
+ 12487 24693
= 24694 21435
= 24693 1
+ 112 64
+ 1 24697
+ 127 9670
+ 5 24699
= 24700 8
spec 6453 64 6454
refl 24698
law 24703
subst 24701 24697 24668 24702 24704
spec 5527 64 19941
subst 24696 24698 24669 24705 24706
refl 24692
law 24708
subst 24695 24691 24669 24707 24709
+ 24665 1
+ 12487 128
= 24711 24712
+ 12443 5
+ 24714 1
= 24715 22429
all 24716
spec 23 12441 2361
spec 24717 112 24718
spec 24713 24585 24719
subst 24667 24692 24670 24710 24720
subst 24667 24670 24579 24690 24721
+ 24577 23197
+ 24665 23905
= 24724 24711
= 23905 1
= 23905 59
subst 24727 6 11538 22006 24529
subst 24726 24592 24585 24642 24728
refl 24723
law 24730
subst 24725 23197 24585 24729 24731
= 24551 24538
= 24550 1
= 24550 7545
subst 24735 6 11538 22006 24568
subst 24734 24593 24577 24627 24736
refl 24535
law 24738
subst 24733 24475 24577 24737 24739
subst 24552 24723 24664 24732 24740
subst 24552 24664 24579 24722 24741
subst 24552 24579 24553 24663 24742
subst 24552 24553 24536 24576 24743
mp 24537 24549 24744
mp 24509 24534 24745
mp 8510 2361 24746
intro 24747
gen 24748
mp 116 2361 24749
intro 24750
dne 24751
intro 24752
intro 24753
gen 24754
gen 24755
gen 24756
mp 227 24508 24757
intro 24758
+ 5 193
= 24760 0
= 193 0
imp 24761 24762
imp 217 24763
all 24764
= 22022 0
imp 24766 890
ind 217
mp 24767 24768 15937
= 9 0
nz 8
law 24771
s 18
= 24773 1
+ 17 6
= 1 24775
addS 5 1
law 24777
refl 24760
law 24779
subst 24776 24760 9 24778 24780
subst 24774 24760 0 2361 24781
mp 24770 24772 24782
intro 24783
dne 24784
intro 24785
intro 24786
gen 24787
mp 24765 24769 24788
gen 24789
mp 219 24759 24790
intro 24791
spec 16559 1 16560
mp 108 24793 2361
mp 187 24794 2361
mp 186 15943 24795
mp 204 24796 2361
mp 9282 15939 24797
intro 24798
dne 24799
intro 24800
intro 24801
gen 24802
gen 24803
mp 215 24792 24804
intro 24805
spec 1763 1 2361
= 8583 1
= 1 133
refl 135
law 24810
subst 24809 135 17 2361 24811
subst 5696 17 135 24812 6450
= 8583 128
+ 51 5606
+ 112 193
+ 127 6
= 1 24817
= 24817 1
+ 127 11538
= 24820 1
+ 51 4967
= 24822 302
refl 5523
law 24824
subst 24823 113 5606 6455 24825
+ 127 302
+ 51 128
= 24827 24828
spec 19933 51 19934
spec 24829 1 24830
subst 24821 5523 24815 24826 24831
= 24817 128
refl 24816
law 24834
subst 24833 193 302 22036 24835
subst 24819 5522 24815 24832 24836
subst 24818 24816 24815 24837 24835
+ 5583 1
+ 19684 5
= 24840 1
+ 19684 1
= 24842 24828
spec 11542 112 11543
spec 24843 1 24844
subst 24841 5523 24815 24826 24845
= 8583 13
refl 736
law 24848
subst 24847 369 5583 20470 24849
subst 24808 24839 24815 24846 24850
subst 24808 24815 24816 24838 24851
subst 24814 193 5 22751 24852
subst 24808 135 17 24813 24853
mp 1728 24807 24854
intro 24855
mp 1765 2361 24856
intro 24857
gen 24858
mp 196 7977 24859
intro 24860
dne 24861
mp 1731 2361 24862
intro 24863
= 112 113
= 1 4811
refl 5613
law 24867
subst 24866 5613 17 5618 24868
subst 24865 0 1 7964 24869
subst 7025 25 5 2361 24870
mp 37 2361 24871
intro 24872
dne 24873
mp 1731 2361 24874
intro 24875
mp 192 24864 24876
intro 24877
dne 24878
mp 1731 2361 24879
intro 24880
gen 24881
mp 107 2361 24882
intro 24883
dne 24884
intro 24885
intro 24886
gen 24887
gen 24888
mp 211 24806 24889
intro 24890
imp 1314 8415
all 24892
imp 206 24893
all 24894
imp 97 89
imp 24896 7895
all 24897
ind 206
mp 97 2361 7928
intro 24900
dne 24901
intro 24902
gen 24903
mp 24898 24899 24904
spec 175 1 2361
spec 174 17 24906
spec 24470 1 2361
= 633 6
imp 24909 89
all 24910
imp 24911 89
imp 706 24912
spec 175 17 2361
spec 24913 1 24914
mp 121 24915 2361
subst 8518 193 5 22751 24916
mp 1731 2361 24917
intro 24918
mp 358 24908 24919
mp 350 24907 24920
subst 23892 193 5 22751 24921
mp 7784 2361 24922
intro 24923
gen 24924
mp 196 7977 24925
intro 24926
dne 24927
mp 8415 2361 24928
intro 24929
spec 97 6 2361
subst 8471 0 1 7964 24931
mp 8415 2361 24932
intro 24933
mp 192 24930 24934
intro 24935
dne 24936
intro 24937
gen 24938
intro 24939
gen 24940
mp 24895 24905 24941
mp 207 24891 24942
intro 24943
imp 24762 89
= 6 193
imp 24946 89
all 24947
imp 24948 89
imp 24945 24949
imp 198 24950
all 24951
imp 890 89
= 0 193
imp 24954 89
all 24955
imp 24956 89
imp 24953 24957
ind 198
mp 890 2361 7931
intro 24960
dne 24961
intro 24962
mp 24958 24959 24963
= 193 193
spec 24947 1 2361
refl 193
law 24967
mp 24965 24966 24968
intro 24969
intro 24970
intro 24971
gen 24972
mp 24952 24964 24973
mp 199 24944 24974
intro 24975
spec 110 1 2361
spec 109 5 24977
subst 7459 5 1 2361 7543
mp 6473 24978 24979
mp 204 15944 24980
mp 9282 15939 24981
intro 24982
intro 24983
gen 24984
gen 24985
mp 190 24976 24986
intro 24987
nz 1
law 24989
= 24760 9315
+ 1 6
= 24992 22022
= 6 0
imp 24993 24994
+ 1 168
= 24996 13
= 168 5
imp 24997 24998
all 24999
spec 46 193 2361
spec 25000 0 25001
spec 24995 5 25002
= 24775 1
= 1 5613
refl 9315
law 25006
subst 25005 9315 5 9547 25007
subst 21975 5 9315 25008 2361
+ 17 11538
= 25010 1
+ 17 302
= 25012 21984
spec 19778 51 19779
spec 25013 1 25014
subst 25011 11540 21972 21982 25015
= 24775 25
subst 25017 193 302 22036 24780
subst 25004 20924 21972 25016 25018
subst 25004 21972 7 22011 25019
subst 25004 7 9315 25009 25020
mp 24991 25003 25021
mp 24762 24990 25022
mp 89 2361 25023
intro 25024
gen 25025
mp 179 2361 25026
intro 25027
dne 25028
intro 25029
gen 25030
mp 182 24988 25031
intro 25032
spec 24172 1 2361
+ 369 5
= 25035 193
= 1 135
refl 25
law 25038
subst 25037 25 5 2361 25039
subst 7459 5 25 25040 7543
= 25035 1
+ 51 42
s 25
s 135
= 1 25045
= 25045 1
+ 42 51
+ 5 112
+ 25049 51
= 25050 1
+ 1 5581
spec 20925 17 20927
+ 1 5605
+ 5 5610
= 25055 8
refl 25054
law 25057
subst 25056 5605 5581 5609 25058
+ 25049 1
= 25060 19776
spec 22 17 19498
spec 25061 51 25062
subst 25051 25054 25052 25059 25063
subst 25051 25052 25043 25053 25064
s 42
= 1 25050
+ 42 0
s 25068
+ 25049 0
s 25070
= 25071 193
add0 42
law 25073
refl 25069
law 25075
subst 25072 25068 42 25074 25076
addS 42 0
law 25078
subst 25051 25069 25066 25077 25079
refl 25048
law 25081
subst 25067 25048 25066 25080 25082
= 25045 193
spec 5607 1 5608
refl 25044
law 25086
subst 25084 25 42 25085 25087
subst 25047 25066 25048 25083 25088
subst 25047 25048 25043 25065 25089
subst 25046 25044 25043 25090 25087
+ 5583 5
= 25092 1
+ 51 135
= 25094 302
refl 21984
law 25096
subst 25095 25 42 25085 25097
= 24839 5523
spec 11542 17 11543
spec 25099 1 25100
subst 25093 21984 25043 25098 25101
= 25035 13
refl 169
law 25104
subst 25103 168 5581 5628 25105
subst 25042 21983 25043 25102 25106
subst 25042 25043 25044 25091 25107
subst 25036 25 5 25041 25108
mp 170 25034 25109
intro 25110
mp 24174 2361 25111
intro 25112
gen 25113
mp 107 2361 25114
intro 25115
dne 25116
intro 25117
gen 25118
gen 25119
mp 176 25033 25120
intro 25121
+ 113 5
= 25123 18
= 5547 113
= 4967 112
imp 25125 25126
= 17097 8
= 2217 5
imp 25128 25129
all 25130
spec 40 113 2361
spec 25131 17 25132
spec 25127 5 25133
+ 4967 17
= 25135 1
+ 1 25049
+ 133 5
= 1 25138
= 25138 1
+ 17 127
+ 25141 5
= 25142 1
+ 5 5606
spec 32 112 19794
+ 17 4967
= 25146 25
refl 19776
law 25148
subst 25147 113 5606 6455 25149
+ 25141 1
+ 17 128
= 25151 25152
spec 19457 112 19458
spec 25153 1 25154
subst 25143 19776 25144 25150 25155
subst 25143 25144 25137 25145 25156
= 25138 13
spec 6453 5 6454
refl 159
law 25160
subst 25158 135 25049 25159 25161
subst 25140 25060 25137 25157 25162
subst 25139 159 25137 25163 25161
+ 5606 5
+ 24582 17
= 25166 1
+ 1 135
+ 5 133
= 25169 8
refl 25168
law 25171
subst 25170 135 25049 25159 25172
+ 24582 1
= 25174 5526
spec 22 112 19498
spec 25175 5 25176
subst 25167 25168 25137 25173 25177
= 25135 42
refl 25123
law 25180
subst 25179 113 5606 6455 25181
subst 25136 25165 25137 25178 25182
subst 25136 25137 159 25164 25183
subst 25136 159 18 2361 25184
mp 25124 25134 25185
mp 114 5694 25186
intro 25187
mp 132 2361 25188
intro 25189
gen 25190
mp 162 2361 25191
intro 25192
dne 25193
intro 25194
gen 25195
gen 25196
gen 25197
mp 167 25122 25198
intro 25199
+ 12943 1
= 25201 146
imp 25202 89
all 25203
imp 25204 89
+ 12945 1
= 25206 12943
imp 25207 89
all 25208
imp 25209 89
+ 12441 7545
+ 12943 25211
= 25212 146
spec 25208 25211 2361
+ 12487 64
+ 12945 25215
= 25216 9701
= 1 19355
refl 546
law 25219
subst 25218 546 127 2361 25220
subst 14476 127 546 25221 14613
* 19355 5
+ 12487 25223
+ 12945 25224
* 19355 1
= 25225 25226
= 1 4967
refl 113
law 25229
subst 25228 113 17 2361 25230
subst 5696 17 113 25231 6450
= 25225 1
+ 12441 12443
+ 12982 25234
+ 64 25235
* 546 113
* 19355 4967
= 1 25238
= 25238 1
+ 5 435
* 25241 5606
+ 17 583
* 25243 24582
= 25244 1
+ 64 12441
+ 12982 12443
+ 25246 25247
+ 9670 12487
+ 10388 12460
+ 25249 25250
= 25251 1
+ 12441 25247
+ 64 25253
+ 12487 25250
+ 9670 25255
= 25256 13206
+ 12487 19429
+ 10388 21435
= 25258 25259
spec 22433 12982 22434
spec 25260 12443 25261
refl 25254
law 25263
subst 25257 25253 25235 25262 25264
+ 25249 1
= 25266 24681
spec 14118 12441 14119
spec 25267 25247 25268
subst 25252 25254 25236 25265 25269
* 5 5606
* 435 5606
+ 25271 25272
* 17 24582
* 583 24582
+ 25274 25275
= 25276 1
+ 25246 25272
+ 25249 25275
= 25279 25266
= 25275 1
+ 12990 12943
+ 10396 12945
= 25283 1
+ 12982 12943
+ 10388 12945
= 25286 19429
refl 25285
law 25288
subst 25287 12943 12443 12948 25289
+ 1 12945
= 25283 25291
refl 25282
law 25293
subst 25292 12990 12982 12995 25294
subst 25284 25285 25247 25290 25295
* 583 8
+ 10396 9653
= 25297 25298
spec 13070 1 13071
spec 25299 112 25300
subst 25281 25282 25247 25296 25301
refl 25278
law 25303
subst 25280 25272 25247 25302 25304
+ 1 25275
= 25276 25306
= 25274 1
+ 59 12441
+ 69 12487
= 25310 22270
refl 25309
law 25312
subst 25311 59 64 13220 25313
spec 72 112 13639
subst 25308 25309 25246 25314 25315
refl 25273
law 25317
subst 25307 25271 25246 25316 25318
subst 25277 25278 25248 25305 25319
* 25243 1
+ 70 9653
= 25321 25322
spec 13254 435 13255
spec 25323 5606 25324
subst 25245 25273 25248 25320 25325
subst 25245 25248 25236 25270 25326
* 25241 113
* 25243 4967
= 25329 25321
refl 25328
law 25331
subst 25330 113 5606 6455 25332
* 1 4967
= 25238 25334
spec 5538 5 5539
refl 25237
law 25337
subst 25335 546 25241 25336 25338
subst 25240 25328 25242 25333 25339
subst 25240 25242 25236 25327 25340
subst 25239 25237 25236 25341 25338
+ 12982 12441
+ 64 25343
+ 12443 25344
+ 10388 12487
+ 9670 25346
+ 12460 25347
= 25348 1
+ 12443 25343
+ 64 25350
+ 12460 25346
+ 9670 25352
= 25353 13206
= 25352 1
+ 12443 12441
+ 12982 25356
+ 12460 12487
+ 10388 25358
= 25359 19429
+ 12460 1
+ 1 12460
= 25361 25362
spec 15 12443 2361
spec 25363 12441 25364
refl 25357
law 25366
subst 25360 25356 25234 25365 25367
+ 12460 19429
+ 10388 25361
= 25369 25370
+ 12481 8
+ 12481 1
+ 5 25373
= 25372 25374
all 25375
spec 34 12443 2361
spec 25376 12982 25377
spec 25371 12441 25378
subst 25355 25357 25235 25368 25379
refl 25351
law 25381
subst 25354 25350 25235 25380 25382
+ 12460 13206
+ 9670 25361
= 25384 25385
spec 25376 64 25377
spec 25386 25343 25387
subst 25349 25351 25236 25383 25388
* 546 1
+ 12441 25390
+ 12443 25391
+ 12460 25224
= 25393 25361
= 25224 1
+ 64 12982
+ 12441 25396
+ 9670 10388
+ 12487 25398
= 25399 1
+ 12441 12982
+ 64 25401
+ 12487 10388
+ 9670 25403
= 25404 13206
spec 22271 12982 22272
refl 25402
law 25407
subst 25405 25401 25343 25406 25408
spec 24682 12982 24683
subst 25400 25402 25344 25409 25410
= 25224 21435
= 25223 1
* 25241 1
* 25243 5
= 25415 1
+ 59 12990
+ 69 10396
= 25418 1
+ 64 12990
+ 9670 10396
= 25421 13206
refl 25420
law 25423
subst 25422 12990 12982 12995 25424
= 25418 13653
refl 25417
law 25427
subst 25426 59 64 13220 25428
subst 25419 25420 25396 25425 25429
spec 25323 1 25324
subst 25416 25417 25396 25430 25431
= 25223 64
refl 25390
law 25434
subst 25433 546 25241 25336 25435
subst 25413 25414 25396 25432 25436
refl 25391
law 25438
subst 25412 25390 25396 25437 25439
subst 25395 25397 25344 25411 25440
refl 25392
law 25442
subst 25394 25391 25344 25441 25443
+ 1 25224
= 25225 25445
+ 12943 25391
refl 25447
law 25448
subst 25446 12943 12443 12948 25449
subst 25233 25392 25345 25444 25450
subst 25233 25345 25236 25389 25451
subst 25233 25236 25237 25342 25452
subst 25227 113 17 25232 25453
subst 25217 546 127 25222 25454
mp 25213 25214 25455
intro 25456
mp 25210 2361 25457
intro 25458
gen 25459
mp 116 2361 25460
intro 25461
dne 25462
mp 25205 2361 25463
intro 25464
gen 25465
mp 131 2361 25466
intro 25467
dne 25468
intro 25469
intro 25470
gen 25471
gen 25472
gen 25473
gen 25474
mp 158 25200 25475
intro 25476
+ 1033 1
= 25478 133
imp 25479 89
all 25480
imp 25481 89
+ 7232 1
= 25483 1033
imp 25484 89
all 25485
imp 25486 89
+ 1033 8
= 25488 133
spec 25485 8 2361
+ 7232 18
= 25491 5606
+ 19355 1
= 25491 25493
= 25491 1
+ 112 435
+ 5 25496
+ 1 25497
+ 546 113
+ 19355 4967
= 1 25500
= 25500 1
+ 25241 5606
+ 25243 24582
= 25504 1
+ 1 25496
+ 5 25506
spec 32 25496 19794
+ 435 5606
+ 5 25509
+ 583 24582
+ 17 25511
= 25512 25
= 25511 1
+ 1 1033
+ 5 7232
= 25516 8
spec 5538 112 5539
refl 25515
law 25519
subst 25517 1033 25496 25518 25520
+ 583 8
+ 5 1104
= 25522 25523
spec 5598 1 5599
spec 25524 112 25525
subst 25514 25515 25506 25521 25526
refl 25510
law 25528
subst 25513 25509 25506 25527 25529
+ 25243 1
+ 17 1104
= 25531 25532
spec 19457 435 19458
spec 25533 5606 25534
subst 25505 25510 25507 25530 25535
subst 25505 25507 25498 25508 25536
+ 25241 113
+ 25243 4967
= 25539 25531
refl 25538
law 25541
subst 25540 113 5606 6455 25542
+ 1 4967
= 25500 25544
refl 25499
law 25546
subst 25545 546 25241 25336 25547
subst 25502 25538 25503 25543 25548
subst 25502 25503 25498 25537 25549
subst 25501 25499 25498 25550 25547
+ 25496 13
+ 127 583
+ 25553 19507
= 25554 1
+ 1 25241
+ 112 25556
+ 5 25243
+ 127 25558
= 25559 1
+ 112 25241
+ 1 25561
+ 127 25243
+ 5 25563
= 25564 8
+ 127 25
= 25566 25152
spec 19933 5 19934
spec 25567 435 25568
refl 25562
law 25570
subst 25565 25561 25497 25569 25571
spec 5527 25241 19941
subst 25560 25562 25498 25572 25573
+ 435 13
+ 112 25575
+ 583 19507
+ 127 25577
= 25578 128
= 25577 1
+ 1 546
+ 5 19355
= 25582 8
refl 25581
law 25584
subst 25583 546 25241 25336 25585
spec 25524 5 25525
subst 25580 25581 25556 25586 25587
refl 25576
law 25589
subst 25579 25575 25556 25588 25590
+ 25553 1
+ 127 1104
= 25592 25593
+ 546 1
= 25595 19930
all 25596
spec 23 112 2361
spec 25597 435 25598
spec 25594 13 25599
subst 25555 25576 25557 25591 25600
subst 25555 25557 25498 25574 25601
+ 25496 8
+ 25553 18
= 25604 25592
refl 25603
law 25606
subst 25605 8 13 19736 25607
+ 1 18
= 25491 25609
refl 25488
law 25611
subst 25610 1033 25496 25518 25612
subst 25495 25603 25552 25608 25613
subst 25495 25552 25498 25602 25614
subst 25495 25498 25499 25551 25615
subst 25494 113 17 25232 25616
subst 25492 546 127 25222 25617
mp 25489 25490 25618
intro 25619
mp 25487 2361 25620
intro 25621
gen 25622
mp 116 2361 25623
intro 25624
dne 25625
mp 25482 2361 25626
intro 25627
gen 25628
mp 131 2361 25629
intro 25630
dne 25631
intro 25632
intro 25633
gen 25634
gen 25635
gen 25636
gen 25637
mp 145 25477 25638
intro 25639
= 5525 17
spec 24088 8 2361
+ 435 18
= 25643 1
= 25643 13
= 1 2217
subst 25646 4967 112 2361 17209
subst 3653 112 4967 25647 3894
+ 1 24582
+ 2217 5
= 1 25650
= 25650 1
+ 5512 5
= 25653 1
+ 5 6452
spec 32 127 19794
+ 17 546
= 25657 25
spec 14098 1 14099
refl 5526
law 25660
subst 25658 128 6452 25659 25661
+ 5512 1
+ 17 2561
= 25663 25664
spec 19457 127 19458
spec 25665 1 25666
subst 25654 5526 25655 25662 25667
subst 25654 25655 25649 25656 25668
= 25650 13
spec 14098 5 14099
refl 5547
law 25672
subst 25670 4967 24582 25671 25673
subst 25652 25174 25649 25669 25674
subst 25651 5547 25649 25675 25673
+ 127 13
+ 435 19507
= 25678 1
+ 5 2217
= 25680 8
refl 25544
law 25682
subst 25681 4967 24582 25671 25683
all 25524
spec 34 127 2361
spec 25685 1 25686
spec 19932 5 25687
subst 25679 25544 25649 25684 25688
= 25643 2561
refl 5525
law 25691
subst 25690 8 13 19736 25692
subst 25644 25677 25649 25689 25693
subst 25644 25649 5547 25676 25694
subst 25645 4967 112 25648 25695
subst 25644 113 17 25232 25696
mp 25641 25642 25697
intro 25698
mp 24090 2361 25699
intro 25700
gen 25701
mp 116 2361 25702
intro 25703
dne 25704
mp 4973 2361 25705
intro 25706
gen 25707
mp 116 2361 25708
intro 25709
dne 25710
intro 25711
intro 25712
gen 25713
gen 25714
gen 25715
mp 126 25640 25716
intro 25717
= 9315 1
spec 106 0 2361
= 5613 1
subst 25721 5 1 2361 9547
mp 25719 25720 25722
intro 25723
intro 25724
gen 25725
gen 25726
mp 111 25718 25727
intro 25728
= 22017 193
spec 100 51 2361
= 1 6
subst 25732 193 302 22036 24968
subst 22021 302 193 25733 22019
mp 25730 25731 25734
intro 25735
gen 25736
mp 103 25729 25737
intro 25738
spec 95 1 2361
spec 3 1 2361
mp 3 25740 25741
intro 25742
gen 25743
mp 98 25739 25744
intro 25745
= 22022 1
spec 90 0 2361
mp 25747 25748 22026
intro 25749
gen 25750
mp 93 25746 25751
intro 25752
* 69 193
* 17 221
= 25754 25755
imp 84 25756
all 25757
* 1 0
* 5 25759
= 1000 25760
ind 84
* 69 0
= 25763 1
* 5 0
* 17 0
= 25766 70
= 1 25765
mul0 1
law 25769
refl 25759
law 25771
subst 25768 25759 0 25770 25772
refl 25765
law 25774
subst 25767 0 25759 25773 25775
= 1 25766
mul0 5
law 25778
subst 25777 25765 0 25779 25775
subst 7922 25765 25760 25776 25780
mul0 59
law 25782
subst 25764 0 25760 25781 25783
mp 25761 25762 25784
* 419 6
= 25786 1
+ 82 69
* 419 5
+ 25789 419
= 25790 1
+ 83 69
+ 22674 419
= 25793 1
+ 59 5
* 17 25795
+ 69 17
* 112 25797
= 25798 324
= 1 24556
mulS 5 1
law 25801
refl 221
law 25803
subst 25800 221 25795 25802 25804
refl 25796
law 25806
subst 25799 25795 221 25805 25807
= 1 25798
+ 69 1
* 112 25810
+ 22674 324
= 25811 25812
spec 20327 59 20328
spec 25813 5 25814
subst 25809 25796 25792 25815 25807
subst 25794 25796 25755 25808 25816
= 25790 21781
refl 25788
law 25819
subst 25818 82 83 2361 25820
subst 25791 25792 25755 25817 25821
mulS 69 1
law 25823
subst 25787 25788 25755 25822 25824
intro 25825
gen 25826
mp 25758 25785 25827
gen 25828
gen 25829
mp 87 25753 25830
intro 25831
* 10635 5
= 25833 1
* 1 18
* 5 10635
= 25836 1
+ 13217 64
+ 12441 9670
= 25839 1
+ 70 64
+ 148 9670
= 25842 3330
spec 66 1 2361
spec 65 5 25844
refl 25841
law 25846
subst 25843 64 59 25845 25847
= 25839 24636
spec 65 17 25844
refl 25838
law 25851
subst 25849 13217 70 25850 25852
subst 25840 25841 77 25848 25853
* 5 113
+ 12441 59
= 25855 25856
spec 73 17 19597
spec 25857 5 25858
subst 25837 25838 77 25854 25859
* 10635 1
* 1 10635
= 25861 25862
spec 66 18 2361
spec 25863 1 25864
subst 25834 25835 77 25860 25865
gen 25866
gen 25867
gen 25868
mp 81 25832 25869
intro 25870
* 17 24760
+ 69 220
= 25872 25873
imp 72 25874
all 25875
* 5 22022
+ 59 25765
= 25877 25878
ind 72
* 17 9315
= 25881 1
= 69 1
+ 59 0
+ 69 0
= 25885 25810
refl 25884
law 25887
subst 25886 0 25765 25780 25888
= 1 25885
add0 59
law 25891
subst 25890 25884 59 25892 25888
subst 25883 25884 25878 25889 25893
= 25881 70
refl 25877
law 25896
subst 25895 22022 1 22026 25897
subst 25882 59 25878 25894 25898
mp 25879 25880 25899
* 112 24775
= 25901 1
* 17 9
* 112 24773
= 25904 1
+ 68 17
* 112 18
+ 25907 112
= 25908 1
+ 71 17
+ 419 148
+ 25911 112
= 25912 1
+ 70 17
+ 69 25914
+ 148 112
+ 419 25916
= 25917 2566
mulS 17 1
law 25919
subst 24476 220 25914 25920 24478
refl 25915
law 25922
subst 25918 25914 220 25921 25923
+ 25911 1
+ 419 3330
= 25925 25926
+ 2575 5
+ 25928 1
+ 2575 8
= 25929 25930
all 25931
spec 23 69 2361
spec 25932 70 25933
spec 25927 17 25934
subst 25913 25915 25873 25924 25935
= 25908 5606
refl 25906
law 25938
subst 25937 68 71 2361 25939
subst 25909 25910 25873 25936 25940
mulS 17 8
law 25942
subst 25905 25906 25873 25941 25943
= 25901 324
refl 25872
law 25946
subst 25945 24760 9 24778 25947
subst 25902 25903 25873 25944 25948
intro 25949
gen 25950
mp 25876 25900 25951
gen 25952
gen 25953
mp 75 25871 25954
intro 25955
= 221 23533
imp 65 25957
all 25958
= 25759 48
ind 65
= 25765 1
* 0 5
= 1 25963
spec 49 1 2361
refl 48
law 25966
subst 25964 48 0 25965 25967
subst 25962 0 48 25968 25770
mp 25960 25961 25969
= 24556 1
= 25797 1
+ 64 5
= 1 16575
spec 62 1 2361
spec 61 5 25975
refl 23533
law 25977
subst 25974 23533 25973 25976 25978
= 25797 42
refl 25795
law 25981
subst 25980 59 64 2361 25982
subst 25972 25973 23533 25979 25983
subst 25971 25795 23533 25984 25802
intro 25985
gen 25986
mp 25959 25970 25987
gen 25988
mp 67 25956 25989
intro 25990
* 6 193
+ 221 193
= 25992 25993
imp 61 25994
all 25995
+ 25759 0
= 23656 25997
ind 61
= 23660 1
+ 25765 0
= 1 26001
add0 25759
law 26003
refl 25997
law 26005
subst 26002 25997 25759 26004 26006
subst 7922 25759 25997 26007 25773
subst 26000 0 25997 26008 23664
mp 25998 25999 26009
* 168 6
= 26011 1
+ 267 168
= 26013 1
+ 60 6
+ 69 5
+ 26016 168
= 26017 1
+ 60 5
s 26019
+ 26016 17
s 26021
= 26022 1
+ 25795 1
s 26024
+ 25797 5
s 26026
= 26027 1
+ 25795 193
+ 25797 6
= 26030 24992
refl 26029
law 26032
subst 26031 25795 221 25805 26033
= 1 26030
addS 25795 1
law 26036
subst 26035 26029 26025 26037 26033
subst 26028 26029 25993 26034 26038
= 26022 193
+ 26016 1
+ 25810 5
= 26041 26042
+ 516 1
+ 2566 5
= 26044 26045
all 26046
spec 29 59 2361
spec 26047 1 26048
spec 26043 5 26049
refl 26020
law 26051
subst 26040 26019 26024 26050 26052
subst 26023 26025 25993 26039 26053
addS 60 5
law 26055
subst 26018 26020 25993 26054 26056
= 26013 24996
subst 26058 58 60 2361 23780
subst 26014 26015 25993 26057 26059
mulS 6 1
law 26061
subst 26012 23778 25993 26060 26062
intro 26063
gen 26064
mp 25996 26010 26065
gen 26066
mp 63 25991 26067
intro 26068
* 51 193
= 26070 193
imp 56 26071
all 26072
* 51 0
= 26074 0
ind 56
mul0 51
law 26077
mp 26075 26076 26078
* 51 6
= 26080 1
+ 55 51
+ 233 51
= 26083 1
+ 55 0
s 26085
+ 233 0
s 26087
= 26088 1
s 55
= 234 193
refl 26090
law 26092
subst 26091 55 1 2361 26093
= 26088 193
add0 55
law 26096
refl 26086
law 26098
subst 26095 26085 55 26097 26099
subst 26089 26090 193 26094 26100
addS 55 0
law 26102
subst 26084 26086 193 26101 26103
mulS 51 1
law 26105
subst 26081 26082 193 26104 26106
intro 26107
gen 26108
mp 26073 26079 26109
mp 57 26069 26110
intro 26111
= 9552 1
+ 25759 1
+ 25765 5
= 26115 1
= 26115 13
refl 26114
law 26118
subst 26117 25759 0 25770 26119
subst 26116 2 1 25741 26120
mulS 1 0
law 26122
subst 26113 26114 1 26121 26123
gen 26124
mp 54 26112 26125
intro 26126
* 0 193
= 26128 0
imp 49 26129
all 26130
* 0 0
= 26132 0
ind 49
mul0 0
law 26135
mp 26133 26134 26136
* 0 6
= 26138 1
+ 48 0
+ 25963 0
= 26141 1
add0 48
law 26143
subst 26142 48 0 2361 26144
mulS 0 1
law 26146
subst 26139 26140 0 26145 26147
intro 26148
gen 26149
mp 26131 26137 26150
mp 50 26127 26151
intro 26152
= 113 25
imp 26154 8510
= 128 8
imp 26156 24489
all 26157
spec 40 17 2361
spec 26158 5 26159
spec 26155 1 26160
= 135 1
= 25049 1
spec 14 5 22018
subst 26163 13 8 26164 2361
subst 26162 42 8 26165 25085
mp 36 26161 26166
intro 26167
gen 26168
gen 26169
gen 26170
mp 47 26153 26171
intro 26172
+ 17 193
= 26174 24760
imp 26175 37
imp 38 26176
all 26177
= 9315 22022
imp 26179 104
ind 38
subst 25721 22022 1 22026 2361
subst 4635 9315 1 26182 25008
intro 26183
mp 26180 26181 26184
= 25044 9
inj 25 8
law 26187
+ 112 6
= 26189 1
subst 26190 24760 9 24778 2361
= 1 26189
addS 17 1
law 26193
refl 26174
law 26195
subst 26192 26174 25044 26194 26196
subst 25047 26174 9 26191 26197
mp 26186 26188 26198
mp 36 2361 26199
intro 26200
intro 26201
gen 26202
mp 26178 26185 26203
gen 26204
gen 26205
mp 41 26173 26206
intro 26207
+ 112 18
= 26209 1
+ 10635 5
= 26211 1
+ 19507 1
+ 17 112
+ 26214 1
= 26215 20191
spec 19457 17 19458
spec 26216 1 26217
= 26211 13
spec 5607 5 5608
refl 19
law 26221
subst 26219 18 19507 26220 26222
subst 26212 26213 31 26218 26223
= 1 26211
+ 10635 1
= 26226 20190
spec 5549 5 5550
spec 26227 1 26228
subst 26225 19 20 26229 26222
subst 26210 19 31 26224 26230
gen 26231
gen 26232
gen 26233
mp 35 26208 26234
intro 26235
+ 17 13
+ 135 17
= 1 26238
spec 5549 1 5550
spec 19456 5 26240
refl 26
law 26242
subst 26239 26 26237 26241 26243
= 26209 113
refl 20
law 26246
subst 26245 8 13 19736 26247
subst 26210 26237 26 26244 26248
subst 26212 20 26 26249 26229
gen 26250
gen 26251
gen 26252
mp 30 26236 26253
intro 26254
+ 18 193
+ 17 24760
= 26256 26257
imp 21 26258
all 26259
+ 8 0
+ 5 22022
= 26261 26262
ind 21
+ 18 0
= 26265 1
= 18 25
= 1 9315
refl 22022
law 26269
subst 26268 22022 1 22026 26270
subst 26267 1 22022 26271 9152
add0 8
law 26273
subst 26266 8 26262 26272 26274
mp 26263 26264 26275
+ 10635 6
= 26277 1
s 19
s 26211
= 26280 1
s 20
s 26209
= 26283 1
+ 17 9
+ 112 24773
= 26286 113
refl 26285
law 26288
subst 26287 9 24760 24781 26289
= 1 26286
addS 17 8
law 26292
subst 26291 26285 26282 26293 26289
subst 26284 26285 26257 26290 26294
= 26280 193
refl 26279
law 26297
subst 26296 19 20 2361 26298
subst 26281 26282 26257 26295 26299
addS 18 1
law 26301
subst 26278 26279 26257 26300 26302
intro 26303
gen 26304
mp 26260 26276 26305
gen 26306
gen 26307
mp 24 26255 26308
intro 26309
= 24760 21967
imp 14 26311
all 26312
= 22022 2
ind 14
= 1 15584
refl 2
law 26317
subst 26316 2 1 25741 26318
subst 25719 1 2 26319 22026
mp 26314 26315 26320
s 13
= 1 21970
spec 11 1 2361
spec 10 5 26324
subst 26323 21967 26322 26325 22038
= 24773 193
refl 9
law 26328
subst 26327 8 13 2361 26329
subst 24774 26322 21967 26326 26330
subst 25004 9 21967 26331 24778
intro 26332
gen 26333
mp 26313 26321 26334
gen 26335
mp 16 26310 26336
intro 26337
+ 6 193
s 24760
= 26339 26340
imp 10 26341
all 26342
+ 193 0
= 26344 22023
ind 10
+ 6 0
= 26347 1
subst 24946 1 22022 26271 24968
add0 193
law 26350
subst 26348 193 22023 26349 26351
mp 26345 26346 26352
+ 168 6
= 26354 1
s 7
s 21973
= 26357 1
s 9
s 24773
= 26360 193
refl 26359
law 26362
subst 26361 9 24760 24781 26363
= 26357 193
refl 26356
law 26366
subst 26365 7 9 2361 26367
subst 26358 26359 26340 26364 26368
addS 6 1
law 26370
subst 26355 26356 26340 26369 26371
intro 26372
gen 26373
mp 26343 26353 26374
gen 26375
mp 12 26338 26376
intro 26377
+ 0 193
= 26379 193
imp 3 26380
all 26381
+ 0 0
= 26383 0
ind 3
mp 26384 26385 9226
+ 0 6
= 26387 1
s 2
s 15584
= 26390 193
refl 26389
law 26392
subst 26391 2 1 2361 26393
addS 0 1
law 26395
subst 26388 26389 193 26394 26396
intro 26397
gen 26398
mp 26382 26386 26399
mp 4 26378 26400"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = n0) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n0 + n7) = n1) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n0) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n0 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n0 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n1) + n7) = n0)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n0 + n7) = n1) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n3 = (n5 * n6)))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n0)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n0 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
