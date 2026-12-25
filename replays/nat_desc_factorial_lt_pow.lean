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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
s 5
+ 6 0
v n1
= 7 8
imp 9 3
all 10
imp 11 3
* 5 8
s 13
= 7 14
imp 15 3
all 16
imp 17 3
v n2
* 0 14
+ 20 5
= 19 21
imp 22 3
all 23
imp 24 3
imp 25 3
imp 18 26
imp 27 3
s 19
+ 29 0
v n9
= 30 31
imp 32 3
all 33
imp 34 3
s 8
+ 36 0
v n3
* 29 38
s 39
= 37 40
imp 41 3
all 42
imp 43 3
v n4
* 0 40
+ 46 8
= 45 47
imp 48 3
all 49
imp 50 3
imp 51 3
imp 44 52
imp 53 3
* 29 8
s 55
+ 56 0
s 29
* 58 38
s 59
= 57 60
imp 61 3
all 62
imp 63 3
* 0 60
+ 65 55
= 45 66
imp 67 3
all 68
imp 69 3
imp 70 3
imp 64 71
imp 72 3
imp 54 73
imp 35 74
all 75
all 76
s 45
+ 78 0
v n7
s 80
* 81 8
s 82
= 79 83
imp 84 3
all 85
imp 86 3
* 0 83
+ 88 45
= 19 89
imp 90 3
all 91
imp 92 3
imp 93 3
imp 87 94
imp 95 3
imp 96 3
imp 77 97
imp 98 3
imp 99 3
imp 28 100
imp 101 3
imp 102 3
all 103
imp 104 3
imp 105 3
all 106
imp 107 3
v n6
s 109
+ 110 0
v n5
= 111 112
imp 113 3
all 114
imp 115 3
imp 116 2
+ 112 0
= 118 109
imp 119 3
all 120
imp 121 3
v n8
+ 123 38
= 124 31
v n14
= 30 126
imp 127 3
all 128
imp 129 3
imp 130 74
all 131
all 132
s 112
+ 134 0
v n12
s 136
* 137 8
s 138
= 135 139
imp 140 3
all 141
imp 142 3
* 0 139
+ 144 112
= 19 145
imp 146 3
all 147
imp 148 3
imp 149 3
imp 143 150
imp 151 3
imp 152 3
imp 133 153
imp 154 3
imp 155 3
imp 28 156
imp 157 3
imp 158 3
all 159
imp 160 3
imp 161 3
all 162
imp 163 3
v n13
= 30 165
imp 166 3
all 167
imp 168 3
imp 169 74
all 170
all 171
v n11
s 173
* 174 8
s 175
= 79 176
imp 177 3
all 178
imp 179 3
* 0 176
+ 181 45
= 19 182
imp 183 3
all 184
imp 185 3
imp 186 3
imp 180 187
imp 188 3
imp 189 3
imp 172 190
imp 191 3
imp 192 3
imp 28 193
imp 194 3
imp 195 3
all 196
imp 197 3
imp 198 3
all 199
imp 200 3
= 30 123
imp 202 3
all 203
imp 204 3
imp 205 74
all 206
all 207
s 38
+ 209 0
* 110 8
s 211
= 210 212
imp 213 3
all 214
imp 215 3
* 0 212
+ 217 38
= 19 218
imp 219 3
all 220
imp 221 3
imp 222 3
imp 216 223
imp 224 3
imp 225 3
imp 208 226
imp 227 3
imp 228 3
imp 28 229
imp 230 3
imp 231 3
all 232
imp 233 3
imp 234 3
all 235
imp 236 3
* 8 0
* 238 45
= 239 19
imp 240 3
imp 237 241
imp 242 3
imp 243 3
imp 201 244
imp 245 3
imp 246 3
imp 164 247
imp 248 3
imp 249 3
imp 125 250
imp 251 3
imp 252 3
all 253
imp 254 3
imp 255 3
all 256
imp 257 3
imp 258 3
all 259
imp 260 3
imp 261 3
all 262
imp 263 3
imp 122 264
imp 265 3
imp 117 266
imp 267 3
= 38 238
imp 269 3
imp 268 270
imp 271 3
imp 272 3
imp 108 273
imp 274 3
imp 275 3
all 276
imp 277 3
imp 278 3
all 279
imp 280 3
= 30 80
imp 282 3
all 283
imp 284 3
* 8 123
s 286
+ 287 0
= 288 60
imp 289 3
all 290
imp 291 3
+ 65 286
= 45 293
imp 294 3
all 295
imp 296 3
imp 297 3
imp 292 298
imp 299 3
imp 54 300
imp 285 301
all 302
all 303
* 134 8
s 305
= 210 306
imp 307 3
all 308
imp 309 3
* 0 306
+ 311 38
= 19 312
imp 313 3
all 314
imp 315 3
imp 316 3
imp 310 317
imp 318 3
imp 319 3
imp 304 320
imp 321 3
imp 322 3
imp 28 323
imp 324 3
imp 325 3
all 326
imp 327 3
imp 328 3
all 329
imp 330 3
= 30 8
imp 332 3
all 333
imp 334 3
imp 331 335
imp 281 336
all 337
all 338
imp 12 339
all 340
imp 4 341
all 342"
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
v n5
* 5 274
s 275
+ 276 1
s 168
* 278 112
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
imp 254 89
imp 297 298
imp 299 89
imp 300 89
imp 254 301
imp 302 89
imp 303 89
all 304
imp 305 89
imp 306 89
all 307
imp 308 89
all 309
= 231 6
imp 311 89
all 312
imp 313 89
all 314
= 231 17
imp 316 89
all 317
imp 318 89
= 231 69
imp 320 89
all 321
imp 322 89
imp 235 323
imp 319 324
all 325
all 326
* 112 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 69
imp 333 89
all 334
imp 335 89
imp 332 336
all 337
all 338
all 339
imp 173 108
all 341
all 342
= 25 69
imp 344 89
all 345
imp 346 89
imp 235 347
all 348
all 349
= 8 112
imp 351 89
all 352
imp 353 89
= 59 17
imp 355 89
all 356
imp 357 89
imp 354 358
imp 235 359
all 360
imp 121 89
imp 361 362
imp 363 89
imp 364 89
imp 235 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
s 112
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 17
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 386 89
all 387
imp 388 89
all 389
all 390
* 260 1
+ 392 5
= 393 127
imp 394 89
all 395
imp 396 89
imp 397 89
imp 264 398
imp 399 89
imp 400 273
all 401
all 402
all 403
all 404
imp 273 89
all 406
imp 407 89
all 408
all 409
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 235 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 231 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 274
imp 437 89
all 438
imp 439 89
imp 436 440
imp 235 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 274
s 452
* 453 5
* 373 274
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 235 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 373 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 319 512
all 513
all 514
s 378
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 373
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 274 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 274 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 231 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 354 569
imp 235 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 274
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 354 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 273 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 274
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 274
* 633 1
+ 643 17
= 644 274
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 373
imp 655 89
all 656
imp 657 89
+ 378 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 379 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 377 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 273 400
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 274 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 361 730
imp 235 731
all 732
all 733
all 734
all 735
+ 373 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 273
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 274 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 280
imp 833 89
all 834
imp 835 89
+ 285 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 273 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 254 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 274
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 254 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
* 168 5
s 909
+ 910 1
= 911 280
imp 912 89
all 913
imp 914 89
+ 285 909
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 273 923
imp 258 924
all 925
all 926
imp 927 298
imp 928 89
imp 929 89
imp 254 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 755 924
all 939
all 940
imp 941 849
imp 942 89
imp 943 89
imp 254 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 865 924
all 953
all 954
* 633 112
s 956
+ 957 1
= 958 874
imp 959 89
all 960
imp 961 89
+ 879 956
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 962 968
imp 969 89
imp 970 89
imp 955 971
imp 972 89
imp 973 89
imp 254 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 952 982
all 983
all 984
imp 952 89
all 986
imp 987 89
all 988
= 0 0
imp 186 990
+ 127 112
= 992 274
v n10
= 169 994
imp 995 89
all 996
imp 997 89
imp 998 924
all 999
all 1000
+ 635 1
s 762
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 274
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 1001 1019
imp 1020 89
imp 1021 89
imp 254 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 169 795
imp 1031 89
all 1032
imp 1033 89
imp 1034 924
all 1035
all 1036
s 591
* 1038 5
s 1039
= 634 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
imp 1053 89
imp 1037 1054
imp 1055 89
imp 1056 89
imp 254 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 762
imp 1066 89
all 1067
imp 1068 89
imp 1069 924
all 1070
all 1071
* 861 5
s 1073
= 737 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 112
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
imp 1072 1088
imp 1089 89
imp 1090 89
imp 254 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 0
= 1100 17
imp 1101 89
imp 1099 1102
imp 1103 89
imp 1104 89
imp 1065 1105
imp 1106 89
imp 1107 89
imp 1030 1108
imp 1109 89
imp 1110 89
imp 993 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 204 1125
imp 1126 89
imp 991 1127
imp 1128 89
imp 186 1129
all 1130
all 1131
+ 274 112
= 1133 584
v n11
= 169 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 924
all 1140
all 1141
s 795
* 1143 5
s 1144
= 1002 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 274
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 254 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 634 1005
imp 1171 89
all 1172
imp 1173 89
+ 1010 127
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1174 1180
imp 1181 89
imp 1182 89
imp 1001 1183
imp 1184 89
imp 1185 89
imp 254 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
* 59 127
= 1195 17
+ 1038 1
= 1197 584
imp 1198 89
all 1199
imp 1200 89
= 127 0
imp 1201 1202
+ 584 1
= 1204 591
imp 1205 89
all 1206
imp 1207 89
+ 795 112
= 1209 994
v n15
= 169 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 924
all 1216
all 1217
v n13
s 1219
* 1220 5
s 1221
= 1002 1222
imp 1223 89
all 1224
imp 1225 89
* 1 1222
+ 1227 274
= 17 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
imp 1226 1233
imp 1234 89
imp 1235 89
imp 1218 1236
imp 1237 89
imp 1238 89
imp 254 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
v n14
= 169 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 924
all 1253
all 1254
v n12
s 1256
* 1257 5
s 1258
= 634 1259
imp 1260 89
all 1261
imp 1262 89
* 1 1259
+ 1264 127
= 17 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 1255 1273
imp 1274 89
imp 1275 89
imp 254 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
* 59 762
= 1285 17
imp 1286 89
imp 1099 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 1247 1293
imp 1294 89
imp 1295 89
imp 1210 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1208 1310
imp 1311 89
imp 1203 1312
imp 1313 89
imp 1196 1314
imp 1099 1315
imp 1194 1316
imp 1170 1317
imp 1134 1318
all 1319
all 1320
all 1321
all 1322
all 1323
all 1324
all 1325
= 7 0
imp 1327 89
all 1328
imp 1329 89
= 51 0
imp 1330 1331
+ 0 112
= 1333 127
= 1002 1040
imp 1335 89
all 1336
imp 1337 89
+ 1045 274
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 1346 89
imp 1037 1347
imp 1348 89
imp 1349 89
imp 254 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
= 634 241
imp 1359 89
all 1360
imp 1361 89
+ 246 127
= 17 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1362 1368
imp 1369 89
imp 1370 89
imp 927 1371
imp 1372 89
imp 1373 89
imp 254 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
* 59 51
= 1383 17
imp 1384 89
imp 1099 1385
imp 1386 89
imp 1387 89
imp 1382 1388
imp 1389 89
imp 1390 89
imp 1358 1391
imp 1392 89
imp 1393 89
imp 1334 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 97 1408
imp 1409 89
imp 1332 1410
imp 1411 89
all 1412
imp 186 89
imp 1414 204
all 1415
all 1416
= 737 241
imp 1418 89
all 1419
imp 1420 89
+ 246 112
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 927 1430
imp 1431 89
imp 1432 89
imp 254 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 1 51
imp 1441 1442
all 1443
= 737 874
imp 1445 89
all 1446
imp 1447 89
+ 879 112
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 955 1457
imp 1458 89
imp 1459 89
imp 254 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 169 591
imp 1469 89
all 1470
imp 1471 89
imp 1472 924
all 1473
all 1474
* 635 5
s 1476
= 737 1477
imp 1478 89
all 1479
imp 1480 89
* 1 1477
+ 1482 112
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1481 1488
imp 1489 89
imp 1490 89
imp 1475 1491
imp 1492 89
imp 1493 89
imp 254 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
* 168 1
= 5 1503
imp 1504 89
imp 1502 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1468 1510
all 1511
all 1512
= 634 1477
imp 1514 89
all 1515
imp 1516 89
+ 1482 127
= 17 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
imp 1517 1523
imp 1524 89
imp 1525 89
imp 1475 1526
imp 1527 89
imp 1528 89
imp 254 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1502 104
imp 1537 1538
all 1539
all 1540
all 1541
imp 1099 1196
imp 1194 1543
imp 1170 1544
imp 1134 1545
imp 1314 1546
all 1547
all 1548
all 1549
all 1550
all 1551
all 1552
all 1553
+ 373 17
= 1555 127
= 1002 127
imp 1557 89
all 1558
imp 1559 89
= 5 0
imp 1560 1561
= 128 274
imp 1563 89
all 1564
imp 1565 89
+ 591 112
= 1567 762
= 169 1219
imp 1569 89
all 1570
imp 1571 89
imp 1572 924
all 1573
all 1574
s 1135
* 1576 5
s 1577
= 1002 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 274
= 17 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
imp 1591 89
imp 1575 1592
imp 1593 89
imp 1594 89
imp 254 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
= 169 1256
imp 1604 89
all 1605
imp 1606 89
imp 1607 924
all 1608
all 1609
s 994
* 1611 5
s 1612
= 634 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 127
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1610 1627
imp 1628 89
imp 1629 89
imp 254 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
* 59 274
= 1639 17
imp 1640 89
imp 1099 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 1646 89
imp 1603 1647
imp 1648 89
imp 1649 89
imp 1568 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1566 1664
imp 1665 89
imp 1562 1666
imp 1667 89
= 1002 633
imp 1669 89
all 1670
imp 1671 89
imp 1672 191
= 634 274
imp 1674 89
all 1675
imp 1676 89
+ 1038 112
= 1678 762
= 169 1257
imp 1680 89
all 1681
imp 1682 89
imp 1683 924
all 1684
all 1685
s 1611
* 1687 5
s 1688
= 634 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 127
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1686 1703
imp 1704 89
imp 1705 89
imp 254 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1196 89
imp 1099 1715
imp 1716 89
imp 1717 89
imp 1714 1718
imp 1719 89
imp 1720 89
imp 1603 1721
imp 1722 89
imp 1723 89
imp 1679 1724
imp 1725 89
imp 1726 89
all 1727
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
imp 1677 1738
imp 1739 89
imp 1673 1740
imp 1741 89
s 635
+ 1743 1
= 1744 633
imp 1745 89
all 1746
imp 1747 89
imp 1748 216
= 1678 1003
= 169 1220
imp 1751 89
all 1752
imp 1753 89
imp 1754 924
all 1755
all 1756
s 1576
* 1758 5
s 1759
= 1002 1760
imp 1761 89
all 1762
imp 1763 89
* 1 1760
+ 1765 274
= 17 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1773 89
imp 1757 1774
imp 1775 89
imp 1776 89
imp 254 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
+ 274 127
* 59 1786
= 1787 17
imp 1788 89
imp 1099 1789
imp 1790 89
imp 1791 89
imp 1714 1792
imp 1793 89
imp 1794 89
imp 1785 1795
imp 1796 89
imp 1797 89
imp 1750 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 639 1812
imp 1813 89
imp 1749 1814
imp 1815 89
imp 1742 1816
imp 1668 1817
imp 1556 1818
all 1819
all 1820
all 1821
all 1822
all 1823
imp 952 235
all 1825
all 1826
= 737 17
imp 1828 89
all 1829
imp 1830 89
imp 1831 191
imp 1194 1718
imp 1833 89
imp 1834 89
imp 1170 1835
imp 1836 89
imp 1837 89
imp 1134 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 447 1852
imp 1853 89
imp 1832 1854
imp 1855 89
imp 1856 191
imp 1831 1857
all 1858
all 1859
all 1860
= 634 112
imp 1862 89
all 1863
imp 1864 89
imp 1865 1561
= 113 127
imp 1867 89
all 1868
imp 1869 89
+ 584 112
= 1871 591
= 1002 1613
imp 1873 89
all 1874
imp 1875 89
+ 1618 274
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1610 1885
imp 1886 89
imp 1887 89
imp 254 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 634 1145
imp 1897 89
all 1898
imp 1899 89
+ 1150 127
= 17 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1900 1906
imp 1907 89
imp 1908 89
imp 1142 1909
imp 1910 89
imp 1911 89
imp 254 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 1644
imp 1921 89
imp 1922 89
imp 1896 1923
imp 1924 89
imp 1925 89
imp 1872 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1870 1940
imp 1941 89
imp 1866 1942
imp 1943 89
imp 1865 191
imp 1920 1718
imp 1946 89
imp 1947 89
imp 1896 1948
imp 1949 89
imp 1950 89
imp 1872 1951
imp 1952 89
imp 1953 89
all 1954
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
imp 1870 1965
imp 1966 89
imp 1945 1967
imp 1968 89
imp 1969 104
imp 1944 1970
all 1971
all 1972
all 1973
all 1974
imp 180 1331
= 992 127
imp 1065 1388
imp 1978 89
imp 1979 89
imp 1358 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 92 1997
imp 1998 89
imp 1976 1999
imp 2000 89
all 2001
= 634 373
imp 2003 89
all 2004
imp 2005 89
imp 2006 191
= 737 127
imp 2008 89
all 2009
imp 2010 89
+ 861 112
= 2012 591
= 169 1576
imp 2014 89
all 2015
imp 2016 89
imp 2017 924
all 2018
all 2019
s 1143
* 2021 5
s 2022
= 634 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 127
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 89
imp 2020 2037
imp 2038 89
imp 2039 89
imp 254 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 1718
imp 2049 89
imp 2050 89
imp 1896 2051
imp 2052 89
imp 2053 89
imp 2013 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2011 2068
imp 2069 89
imp 2007 2070
imp 2071 89
+ 872 1
= 2073 373
imp 2074 89
all 2075
imp 2076 89
imp 2077 216
= 737 633
imp 2079 89
all 2080
imp 2081 89
= 2012 1038
= 1002 1689
imp 2084 89
all 2085
imp 2086 89
+ 1694 274
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 1686 2096
imp 2097 89
imp 2098 89
imp 254 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2048 1792
imp 2108 89
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
imp 2083 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2082 2127
imp 2128 89
imp 2078 2129
imp 2130 89
imp 2072 2131
imp 1944 2132
all 2133
all 2134
all 2135
all 2136
imp 1856 89
all 2138
imp 2139 89
all 2140
all 2141
= 634 1074
imp 2143 89
all 2144
imp 2145 89
+ 1079 127
= 17 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 1072 2155
imp 2156 89
imp 2157 89
imp 254 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1560 191
imp 1638 1718
imp 2168 89
imp 2169 89
imp 1603 2170
imp 2171 89
imp 2172 89
imp 1568 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 1566 2187
imp 2188 89
imp 2167 2189
imp 2190 89
= 17 59
imp 2192 89
imp 2191 2193
imp 2194 89
imp 2195 89
imp 2166 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
all 2207
all 2208
imp 447 201
imp 117 191
imp 2211 89
imp 2210 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
all 2217
all 2218
imp 1201 191
imp 1284 1718
imp 2221 89
imp 2222 89
imp 1247 2223
imp 2224 89
imp 2225 89
imp 1210 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 1208 2240
imp 2241 89
imp 2220 2242
imp 2243 89
= 127 59
imp 2245 89
imp 2244 2246
imp 2247 89
imp 2248 89
imp 1194 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2191 2192
imp 2166 2258
imp 2257 2259
all 2260
all 2261
all 2262
all 2263
all 2264
imp 2077 191
imp 2107 2051
imp 2267 89
imp 2268 89
imp 2083 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2082 2283
imp 2284 89
imp 2266 2285
imp 2286 89
* 373 5
* 1 168
= 2288 2289
imp 2287 2290
imp 1944 2291
all 2292
all 2293
all 2294
all 2295
= 17 0
imp 1560 2297
* 59 584
= 2299 17
imp 2300 89
imp 1099 2301
imp 2302 89
imp 2303 89
imp 1638 2304
imp 2305 89
imp 2306 89
imp 1603 2307
imp 2308 89
imp 2309 89
imp 1568 2310
imp 2311 89
imp 2312 89
all 2313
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
imp 1566 2324
imp 2325 89
imp 2298 2326
imp 2327 89
imp 1672 1561
imp 1714 1644
imp 2330 89
imp 2331 89
imp 1603 2332
imp 2333 89
imp 2334 89
imp 1679 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 1677 2349
imp 2350 89
imp 2329 2351
imp 2352 89
imp 1566 1867
+ 274 1
= 2355 127
imp 2356 89
all 2357
imp 2358 89
imp 2359 191
imp 2360 89
imp 2354 2361
imp 2362 89
* 5 373
= 2364 70
imp 2363 2365
imp 2353 2366
imp 2328 2367
all 2368
all 2369
all 2370
all 2371
all 2372
+ 994 51
= 169 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 924
all 2379
all 2380
+ 762 51
s 2382
* 2383 5
s 2384
= 634 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 127
= 17 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
imp 2398 89
imp 2381 2399
imp 2400 89
imp 2401 89
imp 254 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
+ 584 51
= 1197 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 191
+ 2411 1
= 2417 591
imp 2418 89
all 2419
imp 2420 89
+ 795 51
+ 2422 112
= 2423 994
+ 1248 51
= 169 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 924
all 2430
all 2431
+ 1256 51
s 2433
* 2434 5
s 2435
= 634 2436
imp 2437 89
all 2438
imp 2439 89
* 1 2436
+ 2441 127
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
imp 2449 89
imp 2432 2450
imp 2451 89
imp 2452 89
imp 254 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 1718
imp 2462 89
imp 2463 89
imp 1247 2464
imp 2465 89
imp 2466 89
imp 2424 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2421 2481
imp 2482 89
imp 2416 2483
imp 2484 89
imp 2485 2246
imp 2486 89
imp 2487 89
imp 2410 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
= 135 127
imp 1566 2497
imp 2359 1561
imp 2499 89
imp 2498 2500
imp 2501 89
imp 2244 2193
imp 2503 89
imp 2504 89
imp 1194 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 2192
imp 2502 2514
imp 2496 2515
all 2516
all 2517
all 2518
all 2519
all 2520
= 634 0
imp 2522 89
all 2523
imp 2524 89
imp 2525 191
= 2 127
imp 2527 89
all 2528
imp 2529 89
= 1333 591
imp 1382 1718
imp 2532 89
imp 2533 89
imp 1896 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2530 2551
imp 2552 89
imp 2526 2553
imp 2554 89
imp 2555 2193
imp 2556 89
imp 2557 89
imp 1382 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 1442
all 2567
all 2568
* 5 584
s 2570
+ 2571 1
= 2572 280
imp 2573 89
all 2574
imp 2575 89
+ 285 2570
= 127 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 273 2584
imp 258 2585
all 2586
all 2587
imp 2588 1430
imp 2589 89
imp 2590 89
imp 254 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 1442
all 2600
all 2601
imp 2214 354
all 2603
all 2604
all 2605
imp 868 1457
imp 2607 89
imp 2608 89
imp 254 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
* 5 762
s 2618
+ 2619 1
= 2620 280
imp 2621 89
all 2622
imp 2623 89
+ 285 2618
= 127 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
imp 2624 2630
imp 2631 89
imp 273 2632
imp 1472 2633
all 2634
all 2635
imp 2636 1491
imp 2637 89
imp 2638 89
imp 254 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
* 1 112
= 5 2648
imp 2649 89
imp 2647 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2617 2655
all 2656
all 2657
all 2658
imp 2636 1526
imp 2660 89
imp 2661 89
imp 254 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2647 104
imp 2670 2671
all 2672
all 2673
all 2674
all 2675
= 169 1038
imp 2677 89
all 2678
imp 2679 89
imp 2680 2633
all 2681
all 2682
* 1743 5
s 2684
= 737 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 112
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2698 89
imp 2683 2699
imp 2700 89
imp 2701 89
imp 254 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
* 5 112
= 1 2711
imp 2710 2712
imp 2670 2713
all 2714
all 2715
all 2716
all 2717
+ 861 1
= 2719 274
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
= 2355 584
imp 2725 89
all 2726
imp 2727 89
+ 762 112
= 2729 795
= 1002 1259
imp 2731 89
all 2732
imp 2733 89
+ 1264 274
= 17 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2742 89
imp 1255 2743
imp 2744 89
imp 2745 89
imp 254 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
= 634 1578
imp 2755 89
all 2756
imp 2757 89
+ 1583 127
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 1575 2767
imp 2768 89
imp 2769 89
imp 254 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1718
imp 2779 89
imp 2780 89
imp 2754 2781
imp 2782 89
imp 2783 89
imp 2730 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2728 2798
imp 2799 89
imp 2724 2800
imp 2801 89
= 112 59
imp 2803 89
imp 2802 2804
imp 2805 89
imp 2806 89
imp 1065 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2647 108
imp 2815 2816
all 2817
all 2818
all 2819
all 2820
s 146
+ 2822 1
= 2823 148
imp 2824 89
all 2825
imp 2826 89
imp 108 2827
imp 319 2828
imp 1865 2829
all 2830
all 2831
all 2832
all 2833
s 133
+ 2835 1
= 2836 135
imp 2837 89
all 2838
imp 2839 89
imp 108 2840
imp 1865 2841
all 2842
all 2843
all 2844
all 2845
imp 860 235
all 2847
all 2848
imp 235 2849
all 2850
= 169 1143
imp 2852 89
all 2853
imp 2854 89
imp 2855 924
all 2856
all 2857
s 1038
* 2859 5
s 2860
= 634 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 127
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
imp 2874 89
imp 2858 2875
imp 2876 89
imp 2877 89
imp 254 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 2719 635
imp 2887 89
all 2888
imp 2889 89
imp 2890 191
= 1002 584
imp 2892 89
all 2893
imp 2894 89
+ 1003 112
= 2896 795
= 634 1760
imp 2898 89
all 2899
imp 2900 89
+ 1765 127
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2909 89
imp 1757 2910
imp 2911 89
imp 2912 89
imp 254 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 1718
imp 2922 89
imp 2923 89
imp 2754 2924
imp 2925 89
imp 2926 89
imp 2897 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2895 2941
imp 2942 89
imp 2891 2943
imp 2944 89
imp 2945 2804
imp 2946 89
imp 2947 89
imp 2886 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2710 186
imp 2956 2957
imp 565 2958
imp 432 2959
all 2960
all 2961
all 2962
all 2963
= 239 112
imp 2965 89
all 2966
imp 2967 89
imp 2647 186
imp 2815 2969
imp 2968 2970
imp 432 2971
all 2972
all 2973
all 2974
all 2975
= 231 274
imp 2977 89
all 2978
imp 2979 89
= 239 127
imp 2981 89
all 2982
imp 2983 89
* 5 795
s 2985
+ 2986 1
= 2987 280
imp 2988 89
all 2989
imp 2990 89
+ 285 2985
= 127 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 273 2999
imp 1069 3000
all 3001
all 3002
imp 3003 1088
imp 3004 89
imp 3005 89
imp 254 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
= 737 5
imp 3015 89
all 3016
imp 3017 89
imp 3014 3018
imp 2257 3019
imp 2984 3020
imp 2980 3021
= 231 584
imp 3023 89
all 3024
imp 3025 89
= 239 274
imp 3027 89
all 3028
imp 3029 89
+ 1003 1
= 3031 591
imp 3032 89
all 3033
imp 3034 89
imp 3035 191
+ 591 1
= 3037 762
imp 3038 89
all 3039
imp 3040 89
+ 994 112
= 3042 1135
v n16
= 169 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 924
all 3049
all 3050
s 1248
* 3052 5
s 3053
= 1002 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 274
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
imp 3067 89
imp 3051 3068
imp 3069 89
imp 3070 89
imp 254 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 634 1222
imp 3080 89
all 3081
imp 3082 89
+ 1227 127
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 1218 3092
imp 3093 89
imp 3094 89
imp 254 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 1718
imp 3104 89
imp 3105 89
imp 3079 3106
imp 3107 89
imp 3108 89
imp 3043 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3041 3123
imp 3124 89
imp 3036 3125
imp 3126 89
imp 3127 2804
imp 3128 89
imp 3129 89
imp 1920 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
* 5 994
s 3139
+ 3140 1
= 3141 280
imp 3142 89
all 3143
imp 3144 89
+ 285 3139
= 127 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 273 3153
imp 1034 3154
all 3155
all 3156
= 737 1040
imp 3158 89
all 3159
imp 3160 89
+ 1045 112
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3161 3167
imp 3168 89
imp 3169 89
imp 3157 3170
imp 3171 89
imp 3172 89
imp 254 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 186
imp 3138 3182
imp 3030 3183
imp 3026 3184
all 3185
= 231 591
imp 3187 89
all 3188
imp 3189 89
+ 1143 1
= 3191 274
imp 3192 89
all 3193
imp 3194 89
imp 3195 191
= 2355 795
imp 3197 89
all 3198
imp 3199 89
= 2729 1256
v n17
= 169 3202
imp 3203 89
all 3204
imp 3205 89
imp 3206 924
all 3207
all 3208
s 1211
* 3210 5
s 3211
= 1002 3212
imp 3213 89
all 3214
imp 3215 89
* 1 3212
+ 3217 274
= 17 3218
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3216 3223
imp 3224 89
imp 3225 89
imp 3209 3226
imp 3227 89
imp 3228 89
imp 254 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 2781
imp 3238 89
imp 3239 89
imp 3201 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3200 3254
imp 3255 89
imp 3196 3256
imp 3257 89
imp 3258 2804
imp 3259 89
imp 3260 89
imp 1065 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
* 5 1135
s 3270
+ 3271 1
= 3272 280
imp 3273 89
all 3274
imp 3275 89
+ 285 3270
= 127 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 273 3284
imp 1472 3285
all 3286
all 3287
imp 3288 1491
imp 3289 89
imp 3290 89
imp 254 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 186
imp 3269 3300
imp 2968 3301
imp 3190 3302
all 3303
all 3304
hyp
spec 2975 112 3306
spec 3305 17 3307
spec 3186 5 3308
spec 3022 1 3309
= 0 112
imp 3311 89
= 0 1
imp 3313 89
imp 3314 235
imp 97 3315
spec 210 0 3306
spec 3316 112 3317
spec 97 112 3306
mp 2530 3318 3319
= 112 0
refl 0
law 3322
subst 191 0 112 3306 3323
mp 3321 3306 3324
intro 3325
mp 3312 3320 3326
mp 432 3310 3327
mp 2968 3328 3306
mp 2815 3329 3306
mp 2647 3330 3306
intro 3331
intro 3332
gen 3333
gen 3334
intro 3335
gen 3336
intro 3337
gen 3338
intro 3339
= 112 193
imp 3341 89
all 3342
spec 236 17 3306
= 231 238
imp 3345 89
all 3346
imp 3347 89
= 239 5
imp 3349 89
all 3350
imp 3351 89
imp 3352 235
imp 3348 3353
imp 108 235
imp 319 3355
all 3356
spec 125 51 3306
spec 3357 238 3358
spec 3354 17 3359
spec 102 51 3306
mp 3348 3360 3361
mp 2968 3362 3306
mp 565 3344 3363
= 169 635
imp 3365 89
all 3366
imp 3367 89
imp 3368 3000
all 3369
all 3370
s 373
* 3372 5
s 3373
= 634 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 127
= 17 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
imp 3387 89
imp 3371 3388
imp 3389 89
imp 3390 89
imp 254 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 2680 924
all 3400
all 3401
= 634 2685
imp 3403 89
all 3404
imp 3405 89
+ 2690 127
= 17 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
imp 3414 89
imp 3402 3415
imp 3416 89
imp 3417 89
imp 254 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
= 1197 373
imp 3427 89
all 3428
imp 3429 89
imp 3430 191
= 737 591
imp 3432 89
all 3433
imp 3434 89
= 2012 994
imp 1247 2051
imp 3437 89
imp 3438 89
imp 3436 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3435 3453
imp 3454 89
imp 3431 3455
imp 3456 89
imp 3457 2246
imp 3458 89
imp 3459 89
imp 3426 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
= 169 1003
imp 3469 89
all 3470
imp 3471 89
imp 3472 924
all 3473
all 3474
s 861
* 3476 5
s 3477
= 634 3478
imp 3479 89
all 3480
imp 3481 89
* 1 3478
+ 3483 127
= 17 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3482 3489
imp 3490 89
imp 3491 89
imp 3475 3492
imp 3493 89
imp 3494 89
imp 254 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
= 3031 633
imp 3504 89
all 3505
imp 3506 89
imp 3507 191
= 634 762
imp 3509 89
all 3510
imp 3511 89
= 1678 1135
imp 3079 1721
imp 3514 89
imp 3515 89
imp 3513 3516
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
imp 3527 89
all 3528
imp 3529 89
imp 3512 3530
imp 3531 89
imp 3508 3532
imp 3533 89
= 274 59
imp 3535 89
imp 3534 3536
imp 3537 89
imp 3538 89
imp 3503 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 865 3154
all 3548
all 3549
imp 3550 1457
imp 3551 89
imp 3552 89
imp 254 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
= 634 5
imp 3562 89
all 3563
imp 3564 89
imp 3561 3565
imp 3547 3566
imp 319 3567
imp 3026 3568
= 3191 635
imp 3570 89
all 3571
imp 3572 89
imp 3573 191
= 1002 795
imp 3575 89
all 3576
imp 3577 89
= 2896 1256
imp 3237 2924
imp 3580 89
imp 3581 89
imp 3579 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3578 3596
imp 3597 89
imp 3574 3598
imp 3599 89
imp 3600 2804
imp 3601 89
imp 3602 89
imp 2886 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 2680 3285
all 3612
all 3613
imp 3614 2699
imp 3615 89
imp 3616 89
imp 254 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 186
imp 3611 3626
imp 565 3627
imp 3190 3628
all 3629
= 231 762
imp 3631 89
all 3632
imp 3633 89
+ 1611 1
= 3635 635
imp 3636 89
all 3637
imp 3638 89
imp 3639 191
= 1002 994
imp 3641 89
all 3642
imp 3643 89
= 2896 1219
v n18
= 169 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 924
all 3651
all 3652
s 3044
* 3654 5
s 3655
= 1002 3656
imp 3657 89
all 3658
imp 3659 89
* 1 3656
+ 3661 274
= 17 3662
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
imp 3660 3667
imp 3668 89
imp 3669 89
imp 3653 3670
imp 3671 89
imp 3672 89
imp 254 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 2924
imp 3682 89
imp 3683 89
imp 3645 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3644 3698
imp 3699 89
imp 3640 3700
imp 3701 89
imp 3702 2804
imp 3703 89
imp 3704 89
imp 2886 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
* 5 1256
s 3714
+ 3715 1
= 3716 280
imp 3717 89
all 3718
imp 3719 89
+ 285 3714
= 127 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3720 3726
imp 3727 89
imp 273 3728
imp 2680 3729
all 3730
all 3731
imp 3732 2699
imp 3733 89
imp 3734 89
imp 254 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 186
imp 3713 3744
imp 565 3745
imp 3634 3746
all 3747
all 3748
spec 2963 127 3306
spec 3749 1 3750
spec 3630 17 3751
spec 3569 5 3752
mp 2980 3753 3306
= 239 6
imp 3755 89
all 3756
imp 3757 89
imp 3758 235
spec 342 51 3306
spec 3759 1 3760
subst 3352 112 193 3306 3306
mp 3758 3761 3762
mp 235 3754 3763
= 3031 112
imp 3765 89
all 3766
imp 3767 89
imp 3768 191
= 113 762
imp 3770 89
all 3771
imp 3772 89
= 1871 1135
imp 3079 1948
imp 3775 89
imp 3776 89
imp 3774 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3773 3791
imp 3792 89
imp 3769 3793
imp 3794 89
imp 3795 3536
imp 3796 89
imp 3797 89
imp 1537 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
subst 3806 112 193 3306 3306
mp 3468 3764 3807
imp 583 3154
all 3809
all 3810
s 2288
= 1002 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 274
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 89
imp 3811 3826
imp 3827 89
imp 3828 89
imp 254 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
subst 3837 112 193 3306 3306
mp 3399 3808 3838
mp 1831 3306 3839
intro 3840
gen 3841
mp 3343 3364 3842
intro 3843
dne 3844
intro 3845
intro 3846
intro 3847
intro 3848
gen 3849
gen 3850
gen 3851
gen 3852
mp 2976 3340 3853
intro 3854
imp 3014 89
all 3856
imp 755 3154
all 3858
all 3859
imp 3860 849
imp 3861 89
imp 3862 89
imp 254 3863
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
spec 907 112 3306
spec 3874 17 3875
imp 3127 2193
imp 3877 89
imp 3878 89
imp 1920 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
= 3191 127
imp 3890 89
all 3891
imp 3892 89
imp 3893 191
= 128 795
imp 3895 89
all 3896
imp 3897 89
= 1567 1256
imp 3237 2170
imp 3900 89
imp 3901 89
imp 3899 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3898 3916
imp 3917 89
imp 3894 3918
imp 3919 89
imp 3920 2193
imp 3921 89
imp 3922 89
imp 2166 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
spec 2208 127 3306
spec 3934 112 3935
imp 1208 2725
= 3037 584
imp 3938 89
all 3939
imp 3940 89
imp 3941 191
imp 3942 89
imp 3937 3943
imp 3944 89
imp 3945 89
all 3946
= 25 762
imp 3948 89
all 3949
imp 3950 89
= 8 591
imp 3951 3952
+ 762 1
= 3954 17
imp 3955 89
all 3956
imp 3957 89
imp 3958 191
imp 3959 89
imp 3953 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
spec 2218 274 3306
spec 3965 127 3966
* 5 17
s 3968
+ 3969 1
= 3970 127
imp 3971 89
all 3972
imp 3973 89
= 1002 3969
imp 3975 89
all 3976
imp 3977 89
* 17 112
s 3979
= 2719 3980
imp 3981 89
all 3982
imp 3983 89
+ 3980 1
= 3985 5
imp 3986 89
all 3987
imp 3988 89
= 2719 5
imp 3990 89
all 3991
imp 3992 89
imp 3989 3993
imp 3984 3994
= 1197 17
imp 3996 89
all 3997
imp 3998 89
= 1197 5
imp 4000 89
all 4001
imp 4002 89
imp 108 4003
imp 3999 4004
all 4005
s 64
spec 125 633 3306
spec 4006 4007 4008
spec 3995 112 4009
= 633 4007
= 635 1
imp 4012 3993
spec 110 633 3306
spec 4013 4007 4014
= 635 193
= 3191 762
imp 4017 89
all 4018
imp 4019 89
imp 4020 191
= 3954 795
imp 4022 89
all 4023
imp 4024 89
+ 1135 112
= 4026 1256
= 634 3054
imp 4028 89
all 4029
imp 4030 89
+ 3059 127
= 17 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
imp 4031 4037
imp 4038 89
imp 4039 89
imp 3051 4040
imp 4041 89
imp 4042 89
imp 254 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 1718
imp 4052 89
imp 4053 89
imp 3237 4054
imp 4055 89
imp 4056 89
imp 4027 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4025 4071
imp 4072 89
imp 4021 4073
imp 4074 89
imp 4075 2804
imp 4076 89
imp 4077 89
imp 1638 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
= 169 2433
imp 4087 89
all 4088
imp 4089 89
imp 4090 924
all 4091
all 4092
s 2374
* 4094 5
s 4095
= 634 4096
imp 4097 89
all 4098
imp 4099 89
* 1 4096
+ 4101 127
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4100 4107
imp 4108 89
imp 4109 89
imp 4093 4110
imp 4111 89
imp 4112 89
imp 254 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
= 3191 2382
imp 4122 89
all 4123
imp 4124 89
imp 4125 191
+ 2382 1
= 4127 795
imp 4128 89
all 4129
imp 4130 89
+ 1135 51
+ 4132 112
= 4133 1256
+ 3044 51
= 169 4135
imp 4136 89
all 4137
imp 4138 89
imp 4139 924
all 4140
all 4141
s 2425
* 4143 5
s 4144
= 634 4145
imp 4146 89
all 4147
imp 4148 89
* 1 4145
+ 4150 127
= 17 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4149 4156
imp 4157 89
imp 4158 89
imp 4142 4159
imp 4160 89
imp 4161 89
imp 254 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 1718
imp 4171 89
imp 4172 89
imp 3237 4173
imp 4174 89
imp 4175 89
imp 4134 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4131 4190
imp 4191 89
imp 4126 4192
imp 4193 89
= 584 59
imp 4195 89
imp 4194 4196
imp 4197 89
imp 4198 89
imp 4121 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
+ 1219 51
= 169 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 924
all 4213
all 4214
s 4132
* 4216 5
s 4217
= 634 4218
imp 4219 89
all 4220
imp 4221 89
* 1 4218
+ 4223 127
= 17 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4222 4229
imp 4230 89
imp 4231 89
imp 4215 4232
imp 4233 89
imp 4234 89
imp 254 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
= 3635 2422
imp 4244 89
all 4245
imp 4246 89
imp 4247 191
+ 2422 1
= 4249 994
imp 4250 89
all 4251
imp 4252 89
+ 2433 112
= 4254 1219
+ 3202 51
= 169 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 924
all 4261
all 4262
+ 1211 51
s 4264
* 4265 5
s 4266
= 634 4267
imp 4268 89
all 4269
imp 4270 89
* 1 4267
+ 4272 127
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
imp 254 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 1718
imp 4293 89
imp 4294 89
imp 3681 4295
imp 4296 89
imp 4297 89
imp 4255 4298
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
imp 4309 89
all 4310
imp 4311 89
imp 4253 4312
imp 4313 89
imp 4248 4314
imp 4315 89
= 591 59
imp 4317 89
imp 4316 4318
imp 4319 89
imp 4320 89
imp 4243 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
+ 584 5
= 4330 591
imp 3041 4331
= 3954 591
imp 4333 89
all 4334
imp 4335 89
imp 4336 1561
imp 4337 89
imp 4332 4338
imp 4339 89
= 3635 795
imp 4341 89
all 4342
imp 4343 89
imp 4344 191
+ 795 1
= 4346 994
imp 4347 89
all 4348
imp 4349 89
+ 1256 112
= 4351 1219
= 634 3212
imp 4353 89
all 4354
imp 4355 89
+ 3217 127
= 17 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4356 4362
imp 4363 89
imp 4364 89
imp 3209 4365
imp 4366 89
imp 4367 89
imp 254 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 1718
imp 4377 89
imp 4378 89
imp 3681 4379
imp 4380 89
imp 4381 89
imp 4352 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4350 4396
imp 4397 89
imp 4345 4398
imp 4399 89
imp 4400 2193
imp 4401 89
imp 4402 89
imp 2778 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 3535
imp 4340 4412
imp 4329 4413
+ 1576 1
= 4415 2374
imp 4416 89
all 4417
imp 4418 89
imp 4419 191
+ 2374 1
= 4421 1135
imp 4422 89
all 4423
imp 4424 89
+ 4208 112
= 4426 1248
v n19
= 169 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 924
all 4433
all 4434
s 3202
* 4436 5
s 4437
= 1002 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 274
= 17 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
imp 4451 89
imp 4435 4452
imp 4453 89
imp 4454 89
imp 254 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
+ 3646 51
= 169 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 924
all 4469
all 4470
s 4135
* 4472 5
s 4473
= 634 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 127
= 17 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
imp 4487 89
imp 4471 4488
imp 4489 89
imp 4490 89
imp 254 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 1718
imp 4500 89
imp 4501 89
imp 4463 4502
imp 4503 89
imp 4504 89
imp 4427 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4425 4519
imp 4520 89
imp 4420 4521
imp 4522 89
= 762 59
imp 4524 89
imp 4523 4525
imp 4526 89
imp 4527 89
imp 2461 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
+ 591 5
= 4537 762
imp 4025 4538
= 4346 762
imp 4540 89
all 4541
imp 4542 89
imp 4543 1561
imp 4544 89
imp 4539 4545
imp 4546 89
= 4415 994
imp 4548 89
all 4549
imp 4550 89
imp 4551 191
+ 994 1
= 4553 1135
imp 4554 89
all 4555
imp 4556 89
+ 1219 112
= 4558 1248
= 634 3656
imp 4560 89
all 4561
imp 4562 89
+ 3661 127
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4571 89
imp 3653 4572
imp 4573 89
imp 4574 89
imp 254 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 1718
imp 4584 89
imp 4585 89
imp 4463 4586
imp 4587 89
imp 4588 89
imp 4559 4589
imp 4590 89
imp 4591 89
all 4592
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
imp 4557 4603
imp 4604 89
imp 4552 4605
imp 4606 89
imp 4607 2193
imp 4608 89
imp 4609 89
imp 1284 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 4195
imp 4547 4619
imp 4536 4620
all 4621
= 169 4264
imp 4623 89
all 4624
imp 4625 89
imp 4626 924
all 4627
all 4628
s 4208
* 4630 5
s 4631
= 634 4632
imp 4633 89
all 4634
imp 4635 89
* 1 4632
+ 4637 127
= 17 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4636 4643
imp 4644 89
imp 4645 89
imp 4629 4646
imp 4647 89
imp 4648 89
imp 254 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
+ 1257 1
= 4658 4132
imp 4659 89
all 4660
imp 4661 89
imp 4662 191
+ 4132 1
= 4664 1256
imp 4665 89
all 4666
imp 4667 89
+ 2425 112
= 4669 1211
v n20
= 169 4671
imp 4672 89
all 4673
imp 4674 89
imp 4675 924
all 4676
all 4677
s 3646
* 4679 5
s 4680
= 1002 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 274
= 17 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
imp 4694 89
imp 4678 4695
imp 4696 89
imp 4697 89
imp 254 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
+ 4428 51
= 169 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 924
all 4712
all 4713
s 4256
* 4715 5
s 4716
= 634 4717
imp 4718 89
all 4719
imp 4720 89
* 1 4717
+ 4722 127
= 17 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4721 4728
imp 4729 89
imp 4730 89
imp 4714 4731
imp 4732 89
imp 4733 89
imp 254 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 1718
imp 4743 89
imp 4744 89
imp 4706 4745
imp 4746 89
imp 4747 89
imp 4670 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4668 4762
imp 4763 89
imp 4663 4764
imp 4765 89
imp 4766 2246
imp 4767 89
imp 4768 89
imp 4657 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
+ 762 5
= 4778 795
imp 4350 4779
= 4553 795
imp 4781 89
all 4782
imp 4783 89
imp 4784 1561
imp 4785 89
imp 4780 4786
imp 4787 89
= 4658 1135
imp 4789 89
all 4790
imp 4791 89
imp 4792 191
+ 1135 1
= 4794 1256
imp 4795 89
all 4796
imp 4797 89
+ 1248 112
= 4799 1211
= 634 4438
imp 4801 89
all 4802
imp 4803 89
+ 4443 127
= 17 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
imp 4812 89
imp 4435 4813
imp 4814 89
imp 4815 89
imp 254 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 1718
imp 4825 89
imp 4826 89
imp 4706 4827
imp 4828 89
imp 4829 89
imp 4800 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4798 4844
imp 4845 89
imp 4793 4846
imp 4847 89
imp 4848 2193
imp 4849 89
imp 4850 89
imp 3103 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 2192
imp 4788 4860
imp 4777 4861
all 4862
all 4863
+ 1220 1
= 4865 2411
imp 4866 89
all 4867
imp 4868 89
imp 4869 191
= 2417 1219
imp 4871 89
all 4872
imp 4873 89
= 2423 3044
v n21
= 169 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 924
all 4881
all 4882
s 4428
* 4884 5
s 4885
= 1002 4886
imp 4887 89
all 4888
imp 4889 89
* 1 4886
+ 4891 274
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4890 4897
imp 4898 89
imp 4899 89
imp 4883 4900
imp 4901 89
imp 4902 89
imp 254 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 2464
imp 4912 89
imp 4913 89
imp 4875 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4874 4928
imp 4929 89
imp 4870 4930
imp 4931 89
imp 4932 2246
imp 4933 89
imp 4934 89
imp 2410 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 128 1135
imp 4944 89
all 4945
imp 4946 89
= 135 994
imp 4947 4948
= 4794 127
imp 4950 89
all 4951
imp 4952 89
imp 4953 1561
imp 4954 89
imp 4949 4955
imp 4956 89
= 4865 584
imp 4958 89
all 4959
imp 4960 89
imp 4961 191
= 1204 1219
imp 4963 89
all 4964
imp 4965 89
= 1209 3044
imp 4911 2223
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
imp 4988 2193
imp 4989 89
imp 4990 89
imp 1194 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 2192
imp 4957 5000
imp 4943 5001
all 5002
all 5003
all 5004
spec 2520 584 3306
spec 5005 274 5006
spec 4864 127 5007
spec 4622 1 5008
spec 4414 5 5009
= 3635 112
imp 5011 89
all 5012
imp 5013 89
imp 5014 191
= 113 994
imp 5016 89
all 5017
imp 5018 89
= 1871 1219
imp 3681 1948
imp 5021 89
imp 5022 89
imp 5020 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5019 5037
imp 5038 89
imp 5015 5039
imp 5040 89
imp 5041 4318
imp 5042 89
imp 5043 89
imp 1537 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
+ 274 51
= 861 1
+ 51 274
= 1 2411
+ 1 584
= 1204 5057
spec 15 274 3306
spec 5058 51 5059
refl 5053
law 5061
subst 5056 5053 5055 5060 5062
= 2411 1
+ 274 0
s 5065
+ 584 0
s 5067
= 5068 193
add0 274
law 5070
refl 5066
law 5072
subst 5069 5065 274 5071 5073
addS 274 0
law 5075
subst 5064 5066 635 5074 5076
subst 5056 5053 635 5077 5062
subst 5054 5053 5055 5060 5078
subst 5054 5055 5053 5063 5079
subst 5052 635 5053 5080 3306
mp 4207 5010 5081
mp 3945 5082 3306
mp 4086 5083 3306
refl 633
law 5085
subst 4016 127 64 5084 5086
mp 4011 4015 5087
mp 3978 4010 5088
* 591 112
+ 5090 1
= 5091 127
imp 5092 89
all 5093
imp 5094 89
= 3970 5090
imp 5096 89
all 5097
imp 5098 89
* 762 127
= 3985 5100
imp 5101 89
all 5102
imp 5103 89
+ 5100 1
= 5105 5
imp 5106 89
all 5107
imp 5108 89
imp 5109 3989
imp 5104 5110
* 112 127
s 5112
+ 5113 1
= 5114 17
imp 5115 89
all 5116
imp 5117 89
= 5114 5
imp 5119 89
all 5120
imp 5121 89
imp 108 5122
imp 5118 5123
all 5124
* 584 17
spec 125 4007 3306
spec 5125 5126 5127
spec 5111 112 5128
s 2711
+ 5130 1
= 5131 5090
imp 5132 89
all 5133
imp 5134 89
= 3970 5130
imp 5136 89
all 5137
imp 5138 89
* 17 127
s 5140
= 3985 5141
imp 5142 89
all 5143
imp 5144 89
+ 5141 1
= 5146 5
imp 5147 89
all 5148
imp 5149 89
imp 5150 3989
imp 5145 5151
* 1 17
s 5153
spec 5125 5154 5127
spec 5152 5126 5155
+ 3968 1
= 5157 2711
imp 5158 89
all 5159
imp 5160 89
+ 3979 1
= 5162 5
imp 5163 89
all 5164
imp 5165 89
= 3985 6
imp 5167 89
all 5168
imp 5169 89
imp 5166 5170
spec 175 64 3306
spec 5171 5153 5172
= 25 17
imp 5174 89
all 5175
imp 5176 89
= 5162 69
imp 5178 89
all 5179
imp 5180 89
imp 121 5181
imp 5177 5182
= 113 112
imp 5184 89
all 5185
imp 5186 89
+ 421 1
= 5188 148
imp 5189 89
all 5190
imp 5191 89
imp 108 5192
imp 5187 5193
all 5194
spec 157 1 3306
spec 156 1 5196
spec 5195 5 5197
spec 5183 17 5198
spec 92 1 3306
mp 92 5199 5200
imp 998 3285
all 5202
all 5203
imp 5204 1019
imp 5205 89
imp 5206 89
imp 254 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 4400 2246
imp 5216 89
imp 5217 89
imp 2778 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 1139 3729
all 5227
all 5228
= 737 1145
imp 5230 89
all 5231
imp 5232 89
+ 1150 112
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5233 5239
imp 5240 89
imp 5241 89
imp 5229 5242
imp 5243 89
imp 5244 89
imp 254 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 121
imp 5226 5254
imp 4607 2804
imp 5256 89
imp 5257 89
imp 1284 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
* 5 1219
s 5267
+ 5268 1
= 5269 280
imp 5270 89
all 5271
imp 5272 89
+ 285 5267
= 127 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 273 5281
imp 1607 5282
all 5283
all 5284
= 737 1613
imp 5286 89
all 5287
imp 5288 89
+ 1618 112
= 17 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5289 5295
imp 5296 89
imp 5297 89
imp 5285 5298
imp 5299 89
imp 5300 89
imp 254 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 108
imp 5266 5310
all 5311
= 4658 274
imp 5313 89
all 5314
imp 5315 89
imp 5316 191
= 2355 1256
imp 5318 89
all 5319
imp 5320 89
= 2729 1211
imp 4706 2781
imp 5323 89
imp 5324 89
imp 5322 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5321 5339
imp 5340 89
imp 5317 5341
imp 5342 89
imp 5343 2804
imp 5344 89
imp 5345 89
imp 1065 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
* 5 1248
s 5355
+ 5356 1
= 5357 280
imp 5358 89
all 5359
imp 5360 89
+ 285 5355
= 127 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 273 5369
imp 1472 5370
all 5371
all 5372
imp 5373 1491
imp 5374 89
imp 5375 89
imp 254 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 108
imp 5354 5385
all 5386
all 5387
spec 2820 584 3306
spec 5388 274 5389
spec 5312 5 5390
spec 5255 17 5391
mp 4086 5392 3306
mp 5215 5393 3306
mp 447 5201 5394
mp 5161 5173 5395
mp 5139 5156 5396
= 7 591
imp 5398 89
all 5399
imp 5400 89
* 762 5
= 5146 5402
imp 5403 89
all 5404
imp 5405 89
imp 707 5406
imp 432 5407
imp 1069 5408
= 737 795
imp 5410 89
all 5411
imp 5412 89
s 421
+ 5414 1
* 795 5
= 5415 5416
imp 5417 89
all 5418
imp 5419 89
imp 108 5420
imp 319 5421
imp 5413 5422
all 5423
spec 2833 1 3306
spec 2832 584 5425
spec 5424 17 5426
spec 5409 17 5427
imp 1208 89
= 7 762
imp 5430 89
all 5431
imp 5432 89
= 1 5
mp 3942 3306 3306
intro 5435
intro 5436
mp 3944 3306 5437
intro 5438
dne 5439
= 3037 5
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 3952 89
all 5446
imp 5447 89
imp 5445 5448
spec 206 274 3306
spec 5449 584 5450
mp 5429 5451 3306
mp 3941 5440 5452
refl 1
law 5454
subst 5434 1 0 5453 5455
subst 5433 0 1 5456 3306
mp 5401 3306 5457
intro 5458
+ 0 5
s 5460
+ 5461 1
= 5462 591
imp 5463 89
all 5464
imp 5465 89
= 7 5461
imp 5467 89
all 5468
imp 5469 89
+ 0 17
s 5471
= 169 5472
imp 5473 89
all 5474
imp 5475 89
+ 5472 1
= 5477 5
imp 5478 89
all 5479
imp 5480 89
imp 5481 186
imp 5476 5482
imp 108 3018
imp 1831 5484
all 5485
s 2
spec 125 193 3306
spec 5486 5487 5488
spec 5483 584 5489
= 193 5487
= 6 1
imp 5492 186
spec 110 193 3306
spec 5493 5487 5494
= 1 5461
= 5461 1
+ 1 51
spec 15 1 3306
spec 14 51 5499
+ 5 51
= 1 5501
= 5501 1
+ 1 0
s 5504
+ 5 0
s 5506
= 5507 193
add0 1
law 5509
refl 5505
law 5511
subst 5508 5504 1 5510 5512
addS 1 0
law 5514
subst 5503 5505 193 5513 5515
refl 5498
law 5517
subst 5502 5498 193 5516 5518
= 5461 193
spec 3 1 3306
refl 5487
law 5522
subst 5520 2 1 5521 5523
subst 5497 193 5498 5519 5524
subst 5497 5498 231 5500 5525
subst 5496 5487 231 5526 5523
subst 5492 5498 231 5500 5519
subst 5492 231 5487 5527 5528
mp 5491 5495 5529
mp 5470 5490 5530
+ 4330 1
= 5532 591
imp 5533 89
all 5534
imp 5535 89
= 5462 4330
imp 5537 89
all 5538
imp 5539 89
+ 591 17
= 5477 5541
imp 5542 89
all 5543
imp 5544 89
+ 5541 1
= 5546 5
imp 5547 89
all 5548
imp 5549 89
imp 5550 5481
imp 5545 5551
s 1333
+ 5553 1
= 5554 17
imp 5555 89
all 5556
imp 5557 89
= 5554 5
imp 5559 89
all 5560
imp 5561 89
imp 108 5562
imp 5558 5563
all 5564
spec 125 5487 3306
spec 5565 2355 5566
spec 5552 584 5567
= 5477 4537
imp 5569 89
all 5570
imp 5571 89
imp 108 5572
imp 3190 5573
= 5477 4778
imp 5575 89
all 5576
imp 5577 89
imp 108 5578
imp 3634 5579
all 5580
= 5477 135
imp 5582 89
all 5583
imp 5584 89
imp 108 5585
imp 565 5586
all 5587
all 5588
spec 2845 0 3306
spec 5589 274 5590
spec 5581 1 5591
spec 5574 1 5592
mp 3026 5593 3306
mp 92 5594 5200
mp 5540 5568 5595
= 4330 1
imp 5597 5550
spec 110 2355 3306
spec 5598 584 5599
mp 3937 3306 3306
intro 5601
intro 5602
mp 3944 3306 5603
intro 5604
dne 5605
mp 1208 5606 3306
mp 2725 5600 5607
mp 5536 5596 5608
mp 5466 5531 5609
mp 5401 3306 5610
intro 5611
mp 5429 5459 5612
intro 5613
dne 5614
mp 5401 5428 5615
imp 5253 235
imp 755 5282
all 5618
all 5619
imp 5620 849
imp 5621 89
imp 5622 89
imp 254 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 235
all 5632
spec 2850 584 3306
mp 3190 5634 3306
spec 5633 274 5635
spec 5617 17 5636
mp 5215 5637 3306
mp 565 5616 5638
spec 92 17 3306
mp 5187 5639 5640
mp 5135 5397 5641
mp 5099 5129 5642
= 5126 112
= 5090 1
imp 5645 5109
spec 110 5126 3306
spec 5646 112 5647
= 1 127
= 127 1
* 17 584
= 1 5090
* 591 1
* 1 591
= 5653 5654
spec 66 584 3306
spec 5655 17 5656
refl 5126
law 5658
subst 5652 5126 5651 5657 5659
= 169 1611
imp 5661 89
all 5662
imp 5663 89
imp 5664 3285
all 5665
all 5666
s 1003
* 5668 5
s 5669
= 2719 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 584
= 17 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
imp 5683 89
imp 5667 5684
imp 5685 89
imp 5686 89
imp 254 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
= 2719 1145
imp 5696 89
all 5697
imp 5698 89
+ 1150 584
= 17 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5699 5705
imp 5706 89
imp 5707 89
imp 5229 5708
imp 5709 89
imp 5710 89
imp 254 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 2017 3729
all 5720
all 5721
= 737 2023
imp 5723 89
all 5724
imp 5725 89
+ 2028 112
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
imp 5734 89
imp 5722 5735
imp 5736 89
imp 5737 89
imp 254 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
* 112 591
= 1 5747
imp 5746 5748
imp 5719 5749
imp 5285 1627
imp 5751 89
imp 5752 89
imp 254 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 1683 5282
all 5762
all 5763
= 737 1689
imp 5765 89
all 5766
imp 5767 89
+ 1694 112
= 17 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5768 5774
imp 5775 89
imp 5776 89
imp 5764 5777
imp 5778 89
imp 5779 89
imp 254 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
= 1 2618
imp 5788 5789
imp 5761 5790
all 5791
imp 5373 1526
imp 5793 89
imp 5794 89
imp 254 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 2680 5370
all 5804
all 5805
imp 5806 2699
imp 5807 89
imp 5808 89
imp 254 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
= 1 2985
imp 5817 5818
imp 5803 5819
all 5820
all 5821
spec 2717 584 3306
spec 5822 274 5823
spec 5792 17 5824
spec 5750 112 5825
mp 5215 5826 3306
mp 5695 5827 3306
subst 5650 5651 5126 5660 5828
refl 112
law 5830
subst 5649 112 5126 5829 5831
mp 5644 5648 5832
mp 5095 5643 5833
mp 3974 5089 5834
mp 1560 3306 5835
intro 5836
gen 5837
mp 3947 3967 5838
intro 5839
dne 5840
mp 1865 3306 5841
intro 5842
gen 5843
mp 3889 3936 5844
intro 5845
dne 5846
mp 1831 3306 5847
intro 5848
gen 5849
mp 3857 3876 5850
intro 5851
dne 5852
intro 5853
intro 5854
intro 5855
intro 5856
gen 5857
gen 5858
gen 5859
gen 5860
mp 2964 3855 5861
intro 5862
imp 2617 235
all 5864
imp 2848 5865
all 5866
imp 2599 235
all 5868
ind 2848
imp 258 845
all 5871
all 5872
imp 5873 1430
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
imp 5884 1442
spec 2601 5 3306
spec 5885 1 5886
mp 2599 5887 3306
subst 5434 1 51 5888 5455
spec 92 51 3306
subst 235 51 1 5889 5890
intro 5891
gen 5892
mp 5869 5870 5893
* 1 127
= 5 5895
imp 5896 89
imp 3014 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 2710 5902
imp 865 3000
all 5904
all 5905
imp 5906 1457
imp 5907 89
imp 5908 89
imp 254 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 1472 3154
all 5918
all 5919
imp 5920 1491
imp 5921 89
imp 5922 89
imp 254 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
* 1 274
= 5 5932
imp 5933 89
imp 5931 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5917 5939
all 5940
spec 2658 17 3306
spec 5941 5 5942
spec 5903 1 5943
mp 2617 5944 3306
= 1 17
mp 2649 3306 3306
intro 5947
intro 5948
mp 2651 3306 5949
intro 5950
dne 5951
refl 5
law 5953
subst 5946 5 2648 5952 5954
spec 326 1 3306
spec 325 112 5956
imp 3014 235
spec 5958 1 3306
mp 2647 3306 3306
intro 5960
intro 5961
mp 2651 3306 5962
intro 5963
dne 5964
mp 2647 5959 5965
mp 235 5957 5966
mp 432 5967 3306
subst 235 2648 5 5955 5968
mp 319 3306 5969
intro 5970
gen 5971
mp 2654 5945 5972
intro 5973
dne 5974
intro 5975
gen 5976
intro 5977
gen 5978
mp 5867 5894 5979
intro 5980
gen 5981
mp 2851 5863 5982
intro 5983
+ 633 17
+ 5985 1
= 5986 135
imp 5987 89
all 5988
imp 5989 89
= 2836 5985
imp 5991 89
all 5992
imp 5993 89
s 1133
+ 5995 1
+ 635 112
= 5996 5997
imp 5998 89
all 5999
imp 6000 89
+ 5997 1
= 6002 5
imp 6003 89
all 6004
imp 6005 89
= 5996 5
imp 6007 89
all 6008
imp 6009 89
imp 6006 6010
imp 6001 6011
+ 584 127
s 6013
+ 6014 1
= 6015 17
imp 6016 89
all 6017
imp 6018 89
= 6015 5
imp 6020 89
all 6021
imp 6022 89
imp 108 6023
imp 6019 6024
all 6025
+ 373 5
s 135
spec 125 6028 3306
spec 6026 6027 6029
spec 6012 25 6030
= 6028 6027
= 2835 1
imp 6033 6010
spec 110 6028 3306
spec 6034 6027 6035
= 1 5985
s 128
= 634 6038
spec 11 112 3306
spec 6039 5 6040
refl 6027
law 6042
subst 6037 6027 6028 6041 6043
mp 6032 6036 6044
mp 5994 6031 6045
+ 127 5
= 6002 6047
imp 6048 89
all 6049
imp 6050 89
imp 121 6051
imp 1560 6052
+ 861 17
+ 6054 1
= 6055 547
imp 6056 89
all 6057
imp 6058 89
imp 108 6059
imp 2723 6060
all 6061
= 1197 112
imp 6063 89
all 6064
imp 6065 89
+ 1038 17
+ 6067 1
= 6068 135
imp 6069 89
all 6070
imp 6071 89
imp 108 6072
imp 6066 6073
all 6074
all 6075
spec 144 373 3306
spec 6076 17 6077
spec 6062 5 6078
spec 6053 1 6079
mp 1865 6080 3306
mp 108 6081 3306
mp 5990 6046 6082
intro 6083
intro 6084
gen 6085
gen 6086
gen 6087
gen 6088
mp 2846 5984 6089
intro 6090
* 633 17
+ 6092 1
= 6093 148
imp 6094 89
all 6095
imp 6096 89
= 2823 6092
imp 6098 89
all 6099
imp 6100 89
* 274 112
s 6102
+ 6103 1
* 635 112
= 6104 6105
imp 6106 89
all 6107
imp 6108 89
+ 6105 1
= 6110 5
imp 6111 89
all 6112
imp 6113 89
= 6104 5
imp 6115 89
all 6116
imp 6117 89
imp 6114 6118
imp 6109 6119
* 584 127
s 6121
+ 6122 1
= 6123 17
imp 6124 89
all 6125
imp 6126 89
= 6123 5
imp 6128 89
all 6129
imp 6130 89
imp 108 6131
imp 6127 6132
all 6133
s 148
spec 125 6135 3306
spec 6134 2288 6136
spec 6120 70 6137
+ 146 51
+ 6139 1
= 6140 6092
imp 6141 89
all 6142
imp 6143 89
= 2823 6139
imp 6145 89
all 6146
imp 6147 89
+ 6102 51
= 6104 6149
imp 6150 89
all 6151
imp 6152 89
+ 6149 1
= 6154 5
imp 6155 89
all 6156
imp 6157 89
imp 6158 6118
imp 6153 6159
+ 148 51
spec 6134 6161 6136
spec 6160 2288 6162
= 6135 6161
= 2822 1
imp 6165 6118
spec 110 6135 3306
spec 6166 6161 6167
+ 51 2711
= 1 6139
= 6139 1
+ 2711 51
+ 5140 1
+ 1 5140
= 6173 6174
spec 15 2711 3306
spec 6175 51 6176
= 6139 5498
* 127 1
= 6179 5895
spec 66 112 3306
spec 6180 5 6181
refl 6161
law 6183
subst 6178 148 2711 6182 6184
subst 6171 6172 6169 6177 6185
subst 6170 6161 6169 6186 6184
+ 5140 51
= 1 6188
= 6188 1
+ 2711 0
s 6191
+ 5140 0
s 6193
= 6194 193
add0 2711
law 6196
refl 6192
law 6198
subst 6195 6191 2711 6197 6199
addS 2711 0
law 6201
subst 6190 6192 5130 6200 6202
refl 6172
law 6204
subst 6189 6172 5130 6203 6205
= 2822 193
refl 6135
law 6208
subst 6207 148 2711 6182 6209
subst 6165 5130 6172 6206 6210
subst 6165 6172 6169 6177 6211
subst 6165 6169 6161 6187 6212
mp 6164 6168 6213
mp 6148 6163 6214
+ 146 17
+ 6216 1
= 6217 6092
imp 6218 89
all 6219
imp 6220 89
= 6140 6216
imp 6222 89
all 6223
imp 6224 89
+ 6102 112
= 6154 6226
imp 6227 89
all 6228
imp 6229 89
+ 6226 1
= 6231 5
imp 6232 89
all 6233
imp 6234 89
imp 6235 6158
imp 6230 6236
+ 6121 51
+ 6238 1
= 6239 17
imp 6240 89
all 6241
imp 6242 89
= 6239 5
imp 6244 89
all 6245
imp 6246 89
imp 108 6247
imp 6243 6248
all 6249
+ 148 5
spec 125 6161 3306
spec 6250 6251 6252
spec 6237 2288 6253
= 147 146
imp 6255 89
all 6256
imp 6257 89
+ 6102 1
= 6259 6102
imp 6260 89
all 6261
imp 6262 89
+ 6102 5
= 6154 6264
imp 6265 89
all 6266
imp 6267 89
imp 235 6268
imp 6263 6269
+ 6121 1
= 6271 6121
imp 6272 89
all 6273
imp 6274 89
+ 6121 17
+ 6276 1
+ 6121 5
= 6277 6278
imp 6279 89
all 6280
imp 6281 89
imp 108 6282
imp 6275 6283
all 6284
* 591 274
+ 6286 1
= 6287 112
imp 6288 89
all 6289
imp 6290 89
+ 6286 17
+ 6292 1
= 6293 135
imp 6294 89
all 6295
imp 6296 89
imp 108 6297
imp 6291 6298
all 6299
all 6300
spec 144 148 3306
spec 6301 148 6302
spec 6285 51 6303
spec 6270 5 6304
spec 92 148 3306
mp 6258 6305 6306
mp 319 6307 3306
mp 6225 6254 6308
= 6251 2288
= 6216 1
imp 6311 6235
spec 110 6251 3306
spec 6312 2288 6313
+ 5 2711
= 1 6092
= 6092 1
+ 51 112
* 6318 5
+ 51 127
* 6320 17
= 6321 1
+ 240 148
* 51 17
+ 6324 146
= 6325 1
+ 5 148
+ 17 146
= 6328 25
refl 6327
law 6330
subst 6329 148 2711 6182 6331
+ 1 146
= 6325 6333
spec 56 5 3306
refl 6323
law 6336
subst 6334 240 5 6335 6337
subst 6326 6327 6315 6332 6338
* 6320 1
+ 55 6179
= 6340 6341
+ 51 5
* 6343 1
+ 55 59
= 6344 6345
all 6346
spec 80 51 3306
spec 6347 112 6348
spec 6342 5 6349
subst 6322 6323 6315 6339 6350
= 6092 5153
= 633 1
+ 112 51
+ 1 127
= 128 6355
spec 15 112 3306
spec 6356 51 6357
+ 127 51
= 1 6359
= 6359 1
+ 112 0
s 6362
+ 127 0
s 6364
= 6365 193
add0 112
law 6367
refl 6363
law 6369
subst 6366 6362 112 6368 6370
addS 112 0
law 6372
subst 6361 6363 373 6371 6373
refl 6354
law 6375
subst 6360 6354 373 6374 6376
subst 6353 6354 6318 6358 6377
refl 2288
law 6379
subst 6352 373 6318 6378 6380
subst 6317 6319 6315 6351 6381
subst 6316 2288 6315 6382 6380
+ 2711 5
spec 6175 5 6176
= 6216 42
refl 6251
law 6387
subst 6386 148 2711 6182 6388
subst 6311 6384 6315 6385 6389
subst 6311 6315 2288 6383 6390
mp 6310 6314 6391
mp 6221 6309 6392
mp 6144 6215 6393
mp 6101 6138 6394
* 127 5
= 6110 6396
imp 6397 89
all 6398
imp 6399 89
imp 121 6400
imp 1560 6401
* 861 17
+ 6403 1
* 274 5
= 6404 6405
imp 6406 89
all 6407
imp 6408 89
imp 108 6409
imp 2723 6410
all 6411
* 1038 17
+ 6413 1
= 6414 148
imp 6415 89
all 6416
imp 6417 89
imp 108 6418
imp 6066 6419
all 6420
all 6421
spec 157 373 3306
spec 6422 17 6423
spec 6412 5 6424
spec 6402 1 6425
mp 1865 6426 3306
mp 108 6427 3306
mp 6097 6395 6428
intro 6429
intro 6430
intro 6431
gen 6432
gen 6433
gen 6434
gen 6435
mp 2834 6091 6436
intro 6437
imp 2710 108
imp 2956 6439
all 6440
all 6441
imp 2819 6442
all 6443
= 1002 0
imp 6445 89
all 6446
imp 6447 89
imp 6448 191
= 2 274
imp 6450 89
all 6451
imp 6452 89
= 1333 762
imp 1603 2534
imp 6455 89
imp 6456 89
imp 6454 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6453 6471
imp 6472 89
imp 6449 6473
imp 6474 89
imp 6475 2804
imp 6476 89
imp 6477 89
imp 1382 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 5884 108
imp 6486 6487
all 6488
all 6489
ind 2819
= 17 1
imp 6492 121
spec 110 5 3306
spec 6493 1 6494
imp 258 2633
all 6496
all 6497
imp 6498 1430
imp 6499 89
imp 6500 89
imp 254 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 1442
spec 2601 17 3306
spec 6510 1 6511
mp 5884 6512 3306
subst 5434 1 51 6513 5455
= 2719 0
imp 6515 89
all 6516
imp 6517 89
imp 6518 191
= 2 584
imp 6520 89
all 6521
imp 6522 89
= 1333 795
imp 2754 2534
imp 6525 89
imp 6526 89
imp 6524 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6523 6541
imp 6542 89
imp 6519 6543
imp 6544 89
imp 6545 2193
imp 6546 89
imp 6547 89
imp 1382 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 1442
spec 2568 17 3306
spec 6557 5 6558
mp 6486 6559 3306
subst 6492 51 1 6514 6560
mp 104 6495 6561
intro 6562
intro 6563
gen 6564
gen 6565
mp 6490 6491 6566
= 5157 127
imp 6568 89
all 6569
imp 6570 89
= 2355 3968
imp 6572 89
all 6573
imp 6574 89
= 1204 3979
imp 6576 89
all 6577
imp 6578 89
= 1204 5
imp 6580 89
all 6581
imp 6582 89
imp 5166 6583
imp 6579 6584
= 3037 17
imp 6586 89
all 6587
imp 6588 89
imp 108 5444
imp 6589 6590
all 6591
spec 125 127 3306
spec 6592 64 6593
spec 6585 112 6594
= 127 64
= 274 1
imp 6597 6583
spec 110 127 3306
spec 6598 64 6599
mp 6596 6600 5084
mp 6575 6595 6601
= 5157 5090
imp 6603 89
all 6604
imp 6605 89
= 5162 5100
imp 6607 89
all 6608
imp 6609 89
imp 5109 5166
imp 6610 6611
+ 5112 1
= 6613 17
imp 6614 89
all 6615
imp 6616 89
= 6613 5
imp 6618 89
all 6619
imp 6620 89
imp 108 6621
imp 6617 6622
all 6623
spec 125 64 3306
spec 6624 5126 6625
spec 6612 112 6626
= 5162 5402
imp 6628 89
all 6629
imp 6630 89
imp 121 6631
imp 3951 6632
= 113 795
imp 6634 89
all 6635
imp 6636 89
= 5188 5416
imp 6638 89
all 6639
imp 6640 89
imp 108 6641
imp 6637 6642
all 6643
spec 156 584 5196
spec 6644 5 6645
spec 6633 17 6646
imp 3041 1205
imp 4336 191
imp 6649 89
imp 6648 6650
imp 6651 89
= 8 762
imp 6653 89
all 6654
imp 6655 89
imp 6652 6656
= 25 795
imp 6658 89
all 6659
imp 6660 89
imp 6661 6653
= 4346 17
imp 6663 89
all 6664
imp 6665 89
imp 6666 191
imp 6667 89
imp 6662 6668
imp 6669 89
= 8 795
imp 6671 89
all 6672
imp 6673 89
imp 6670 6674
all 6675
spec 2605 584 3306
spec 6676 274 6677
spec 6657 1 6678
mp 3945 6679 3306
mp 5448 6647 6680
spec 5312 5 3306
spec 5255 17 6682
mp 4086 6683 3306
mp 5215 6684 3306
mp 447 6681 6685
mp 6606 6627 6686
mp 5095 6687 5833
mp 6571 6602 6688
mp 2359 3306 6689
intro 6690
gen 6691
mp 3947 3967 6692
intro 6693
dne 6694
mp 132 3306 6695
intro 6696
gen 6697
mp 3889 3936 6698
intro 6699
dne 6700
mp 117 3306 6701
intro 6702
gen 6703
mp 3857 3876 6704
intro 6705
dne 6706
intro 6707
intro 6708
gen 6709
gen 6710
intro 6711
gen 6712
mp 6444 6567 6713
gen 6714
mp 2821 6438 6715
intro 6716
* 127 584
s 6718
+ 6719 1
= 6720 2685
imp 6721 89
all 6722
imp 6723 89
+ 2690 6718
= 17 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
imp 6732 89
imp 2683 6733
imp 6734 89
imp 6735 89
imp 254 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 3472 3000
all 6745
all 6746
imp 6747 3492
imp 6748 89
imp 6749 89
imp 254 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
= 737 3478
imp 6759 89
all 6760
imp 6761 89
+ 3483 112
= 17 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 89
imp 6747 6771
imp 6772 89
imp 6773 89
imp 254 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 104
imp 6758 6783
imp 2855 3154
all 6785
all 6786
imp 6787 2875
imp 6788 89
imp 6789 89
imp 254 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
= 737 2861
imp 6799 89
all 6800
imp 6801 89
+ 2866 112
= 17 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6802 6808
imp 6809 89
imp 6810 89
imp 6787 6811
imp 6812 89
imp 6813 89
imp 254 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 104
imp 6798 6823
all 6824
imp 3288 1526
imp 6826 89
imp 6827 89
imp 254 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 3299 104
imp 6836 6837
all 6838
all 6839
spec 2675 112 3306
spec 6840 168 6841
spec 6825 1 6842
spec 6784 2711 6843
mp 2710 6844 3306
s 5747
+ 6846 1
= 6847 3478
imp 6848 89
all 6849
imp 6850 89
+ 3483 5747
= 17 6852
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
imp 6851 6857
imp 6858 89
imp 6859 89
imp 6747 6860
imp 6861 89
imp 6862 89
imp 254 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 3014 6871
* 112 762
s 6873
+ 6874 1
= 6875 874
imp 6876 89
all 6877
imp 6878 89
+ 879 6873
= 17 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
imp 6887 89
imp 3550 6888
imp 6889 89
imp 6890 89
imp 254 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 3871 6899
all 6900
spec 902 112 3306
spec 6901 17 6902
spec 6872 5 6903
mp 2670 6904 3306
mp 6744 6845 6905
intro 6906
intro 6907
gen 6908
gen 6909
gen 6910
gen 6911
mp 2718 6717 6912
intro 6913
imp 2683 3415
imp 6915 89
imp 6916 89
imp 254 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 2710 104
imp 6925 6926
all 6927
all 6928
imp 2674 6929
all 6930
imp 5873 1371
imp 6932 89
imp 6933 89
imp 254 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 5884 104
imp 6942 6943
all 6944
all 6945
ind 2674
spec 6510 5 6511
mp 6942 6948 3306
subst 6492 51 1 6514 6949
intro 6950
intro 6951
gen 6952
gen 6953
mp 6946 6947 6954
= 17 5895
imp 6956 89
imp 3014 6957
imp 6958 89
imp 6959 89
all 6960
imp 3181 5934
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6782 6966
* 1 584
= 5 6968
imp 6969 89
imp 3299 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 3561 6975
all 6976
spec 2658 112 3306
spec 6977 17 6978
spec 6967 5 6979
mp 6925 6980 3306
= 17 5932
imp 6982 89
imp 3181 6983
imp 6984 89
imp 6985 89
all 6986
= 737 1005
imp 6988 89
all 6989
imp 6990 89
+ 1010 112
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
imp 5204 7000
imp 7001 89
imp 7002 89
imp 254 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 6970
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 6822 7016
imp 865 3285
all 7018
all 7019
imp 7020 1457
imp 7021 89
imp 7022 89
imp 254 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 1472 3729
all 7032
all 7033
imp 7034 1491
imp 7035 89
imp 7036 89
imp 254 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
= 5 5654
imp 7046 89
imp 7045 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7031 7052
all 7053
spec 2658 127 3306
spec 7054 112 7055
spec 7017 5 7056
mp 6758 7057 3306
= 112 17
= 5651 1
= 1 112
mp 6982 3306 3306
intro 7062
intro 7063
mp 6984 3306 7064
intro 7065
dne 7066
refl 17
law 7068
subst 7061 17 5932 7067 7069
= 5651 6968
imp 3157 1054
imp 7072 89
imp 7073 89
imp 254 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7011 6492
imp 5215 7083
imp 5229 1909
imp 7085 89
imp 7086 89
imp 254 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 5253 104
imp 7095 7096
all 7097
spec 7098 5 3306
spec 7084 1 7099
= 112 275
imp 7101 89
imp 7082 7102
mp 7082 3306 3306
intro 7104
intro 7105
mp 7103 3306 7106
intro 7107
dne 7108
mp 7082 7100 7109
mp 3181 3306 3306
intro 7111
intro 7112
mp 6984 3306 7113
intro 7114
dne 7115
mp 3181 7110 7116
refl 275
law 7118
subst 7071 5 1 7117 7119
subst 7060 5932 17 7070 7120
mp 7101 3306 3306
intro 7122
intro 7123
mp 7103 3306 7124
intro 7125
dne 7126
subst 5650 275 17 7121 7127
mp 7059 3306 7128
intro 7129
gen 7130
mp 6987 7058 7131
intro 7132
dne 7133
mp 37 3306 7134
intro 7135
gen 7136
mp 6961 6981 7137
intro 7138
dne 7139
intro 7140
intro 7141
gen 7142
gen 7143
intro 7144
gen 7145
mp 6931 6955 7146
gen 7147
mp 2676 6914 7148
intro 7149
imp 6961 89
= 112 5932
imp 7152 89
imp 3181 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
* 635 17
s 7159
= 7 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 5
= 112 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
imp 7173 89
all 7174
= 274 266
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 264 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
all 7185
spec 410 5 3306
spec 7186 1 7187
spec 408 112 7188
= 127 6968
imp 7190 89
imp 7011 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
spec 7194 1 3306
= 127 247
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 245 7202
imp 7203 89
= 584 266
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 264 7209
imp 7210 89
= 584 2992
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 2991 7216
imp 7217 89
imp 7211 7218
imp 1069 7219
all 7220
all 7221
= 169 1074
imp 7223 89
all 7224
imp 7225 89
+ 1079 17
= 127 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7226 7232
imp 7233 89
imp 7234 89
imp 7222 7235
imp 7236 89
imp 7237 89
imp 7204 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
spec 3179 17 3306
s 6324
= 239 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 51
= 112 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
* 278 127
s 7259
= 2620 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 2618
= 274 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
imp 819 7273
imp 1472 7274
all 7275
all 7276
imp 7277 7174
imp 7278 89
imp 7279 89
imp 7258 7280
imp 7281 89
spec 7241 5 3306
mp 7258 3306 3306
= 737 1003
imp 7285 89
all 7286
imp 7287 89
= 7 456
imp 7289 89
all 7290
imp 7291 89
* 1 456
+ 7293 5
= 584 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7292 7299
imp 7300 89
* 3372 274
s 7302
= 2987 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 2985
= 584 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
imp 7301 7316
imp 7288 7317
* 278 584
s 7319
= 3141 7320
imp 7321 89
all 7322
imp 7323 89
* 1 7320
+ 7325 3139
= 591 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
imp 600 7333
imp 2855 7334
all 7335
spec 7336 5 3306
spec 7318 1 7337
= 3037 1038
imp 7339 89
all 7340
imp 7341 89
= 737 762
imp 7343 89
all 7344
imp 7345 89
= 3954 5
imp 7347 89
all 7348
imp 7349 89
imp 7350 3018
imp 7346 7351
= 634 17
imp 7353 89
all 7354
imp 7355 89
imp 108 3565
imp 7356 7357
all 7358
spec 125 6 3306
spec 7359 584 7360
spec 7352 861 7361
mp 1472 7362 3306
spec 102 584 3306
mp 7342 7363 7364
mp 2680 7338 7365
mp 819 7366 3306
intro 7367
intro 7368
gen 7369
gen 7370
mp 7277 3306 7371
mp 7173 7372 3306
intro 7373
mp 7279 7284 7374
intro 7375
mp 7282 7283 7376
intro 7377
mp 7243 7244 7378
intro 7379
mp 3181 3306 7380
* 1743 17
s 7382
= 2572 7383
imp 7384 89
all 7385
imp 7386 89
* 1 7383
+ 7388 2570
= 112 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7387 7394
imp 7395 89
= 634 7383
imp 7397 89
all 7398
imp 7399 89
+ 7388 127
= 112 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
* 3476 112
s 7409
= 1002 7410
imp 7411 89
all 7412
imp 7413 89
* 1 7410
+ 7415 274
= 127 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7414 7421
imp 7422 89
= 7 7410
imp 7424 89
all 7425
imp 7426 89
+ 7415 5
= 127 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7427 7433
imp 7434 89
imp 7435 5650
imp 7423 7436
* 2859 127
s 7438
= 169 7439
imp 7440 89
all 7441
imp 7442 89
* 1 7439
+ 7444 17
= 274 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7443 7450
imp 7451 89
= 7 7439
imp 7453 89
all 7454
imp 7455 89
+ 7444 5
= 274 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7456 7462
imp 7463 89
imp 7464 104
imp 7452 7465
all 7466
= 169 456
imp 7468 89
all 7469
imp 7470 89
+ 7293 17
= 584 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
imp 7301 104
imp 7479 7480
all 7481
all 7482
= 591 534
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 532 7488
imp 7489 89
= 591 689
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 688 7495
imp 7496 89
imp 7497 104
imp 7490 7498
all 7499
all 7500
all 7501
spec 702 17 3306
spec 7502 5 7503
spec 7483 633 7504
spec 7467 112 7505
spec 7437 5932 7506
mp 7408 7507 3306
= 1002 635
imp 7509 89
all 7510
imp 7511 89
= 2719 861
imp 7513 89
all 7514
imp 7515 89
* 861 112
s 7517
= 7 7518
imp 7519 89
all 7520
imp 7521 89
* 1 7518
+ 7523 5
= 127 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
= 832 7410
imp 7532 89
all 7533
imp 7534 89
+ 7415 830
= 127 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7535 7541
imp 7542 89
imp 7531 7543
imp 7516 7544
imp 2680 7274
all 7546
spec 7547 127 3306
spec 7545 1 7548
spec 92 633 3306
mp 7512 7549 7550
mp 7173 7551 3306
mp 7396 7508 7552
mp 7152 7381 7553
intro 7554
mp 7155 7197 7555
intro 7556
mp 7196 3306 7557
intro 7558
gen 7559
mp 7175 7189 7560
intro 7561
dne 7562
intro 7563
mp 1456 3306 3306
intro 7565
intro 7566
mp 2607 3306 7567
intro 7568
dne 7569
mp 1456 7564 7570
intro 7571
mp 868 3306 3306
intro 7573
intro 7574
mp 2607 3306 7575
intro 7576
dne 7577
mp 868 7572 7578
intro 7579
mp 2608 3306 3306
intro 7581
intro 7582
mp 2610 3306 7583
intro 7584
dne 7585
mp 2608 7580 7586
intro 7587
mp 254 3306 3306
intro 7589
intro 7590
mp 2610 3306 7591
intro 7592
dne 7593
mp 254 7588 7594
intro 7595
mp 2611 7596 3306
mp 7158 3306 7597
intro 7598
gen 7599
mp 2613 3306 7600
intro 7601
dne 7602
mp 7151 3306 7603
intro 7604
gen 7605
mp 2616 3306 7606
intro 7607
dne 7608
intro 7609
gen 7610
gen 7611
gen 7612
mp 2659 7150 7613
intro 7614
imp 117 89
= 13 17
spec 352 5 3306
+ 5 17
= 7619 1
mp 2210 3306 3306
intro 7621
intro 7622
mp 2213 3306 7623
intro 7624
dne 7625
imp 707 89
imp 7627 436
spec 206 17 3306
spec 7628 5 7629
mp 7616 7630 3306
mp 447 7626 7631
spec 14 5 5499
subst 7620 8 17 7632 7633
mp 7617 7618 7634
intro 7635
mp 354 3306 7636
intro 7637
mp 2211 3306 3306
intro 7639
intro 7640
mp 2213 3306 7641
intro 7642
dne 7643
mp 117 7644 3306
subst 5434 1 0 7645 5455
spec 97 17 3306
subst 436 0 1 7646 7647
mp 354 3306 7648
intro 7649
mp 7616 7638 7650
intro 7651
dne 7652
intro 7653
gen 7654
gen 7655
gen 7656
mp 2606 7615 7657
intro 7658
= 5 51
= 17 51
= 634 7245
imp 7662 89
all 7663
imp 7664 89
+ 7250 127
= 112 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7665 7671
imp 7672 89
= 7 7245
imp 7674 89
all 7675
imp 7676 89
+ 7250 5
= 112 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
= 112 1
imp 7685 7686
imp 7673 7687
* 51 112
s 7689
= 169 7690
imp 7691 89
all 7692
imp 7693 89
* 1 7690
+ 7695 17
= 127 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
imp 7694 7701
imp 7702 89
= 7 7690
imp 7704 89
all 7705
imp 7706 89
+ 7695 5
= 127 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7707 7713
imp 7714 89
imp 7715 104
imp 7703 7716
all 7717
= 584 534
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 532 7723
imp 7724 89
= 584 689
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 688 7730
imp 7731 89
imp 7732 104
imp 7725 7733
all 7734
all 7735
all 7736
spec 702 5 3306
spec 7737 1 7738
spec 700 0 7739
spec 7718 17 7740
spec 7688 51 7741
mp 1429 7742 3306
mp 254 7743 3306
intro 7744
mp 1429 3306 3306
intro 7746
intro 7747
mp 2589 3306 7748
intro 7749
dne 7750
mp 1429 7745 7751
intro 7752
mp 2588 3306 3306
intro 7754
intro 7755
mp 2589 3306 7756
intro 7757
dne 7758
mp 2588 7753 7759
intro 7760
mp 2590 3306 3306
intro 7762
intro 7763
mp 2592 3306 7764
intro 7765
dne 7766
mp 2590 7761 7767
intro 7768
mp 2592 3306 7591
intro 7770
dne 7771
mp 254 7769 7772
intro 7773
mp 2593 7774 3306
mp 7661 3306 7775
intro 7776
gen 7777
mp 2595 3306 7778
intro 7779
dne 7780
mp 7660 3306 7781
intro 7782
gen 7783
mp 2598 3306 7784
intro 7785
dne 7786
intro 7787
gen 7788
gen 7789
mp 2602 7659 7790
intro 7791
* 51 51
spec 56 51 3306
imp 258 1331
= 2 17
imp 7796 89
all 7797
imp 7798 89
= 1333 274
imp 1030 1391
imp 7801 89
imp 7802 89
imp 7800 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7799 7817
imp 7818 89
imp 7795 7819
imp 7820 89
= 737 0
imp 7822 89
all 7823
imp 7824 89
imp 7825 191
= 2 112
imp 7827 89
all 7828
imp 7829 89
= 1333 584
imp 1170 2534
imp 7832 89
imp 7833 89
imp 7831 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7830 7848
imp 7849 89
imp 7826 7850
imp 7851 89
= 5 55
imp 7852 7853
imp 938 7854
imp 6486 7855
imp 6545 2246
imp 7857 89
imp 7858 89
imp 1382 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
all 7865
imp 7866 89
imp 2555 2192
imp 1382 7868
imp 7867 7869
all 7870
= 1197 0
imp 7872 89
all 7873
imp 7874 89
imp 7875 191
= 2 591
imp 7877 89
all 7878
imp 7879 89
= 1333 994
imp 1247 2534
imp 7882 89
imp 7883 89
imp 7881 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7880 7898
imp 7899 89
imp 7876 7900
imp 7901 89
imp 7902 2246
imp 7903 89
imp 7904 89
imp 1382 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 6475 2192
imp 1382 7914
imp 7913 7915
all 7916
all 7917
= 3031 584
imp 7919 89
all 7920
imp 7921 89
imp 7922 191
= 1204 762
imp 7924 89
all 7925
imp 7926 89
= 1209 1135
imp 3079 2223
imp 7929 89
imp 7930 89
imp 7928 7931
imp 7932 89
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
all 7940
imp 7941 89
imp 7942 89
all 7943
imp 7944 89
imp 7927 7945
imp 7946 89
imp 7923 7947
imp 7948 89
imp 7949 2246
imp 7950 89
imp 7951 89
imp 1194 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
= 2719 127
imp 7961 89
all 7962
imp 7963 89
imp 7964 191
= 128 584
imp 7966 89
all 7967
imp 7968 89
= 1567 795
imp 2754 2170
imp 7971 89
imp 7972 89
imp 7970 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7969 7987
imp 7988 89
imp 7965 7989
imp 7990 89
imp 7991 2192
imp 2166 7992
imp 7960 7993
all 7994
all 7995
all 7996
spec 2264 5 3306
spec 7997 0 7998
spec 7918 1 7999
spec 7871 51 8000
spec 7856 51 8001
mp 2566 8002 3306
mp 938 8003 3306
spec 1412 5 3306
mp 7821 8004 8005
subst 104 7793 51 7794 8006
intro 8007
gen 8008
gen 8009
mp 2569 7792 8010
intro 8011
imp 1037 3170
imp 8013 89
imp 8014 89
imp 254 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
all 8024
spec 988 112 3306
= 112 69
imp 2244 89
all 8028
= 3031 17
imp 8030 89
all 8031
imp 8032 89
imp 8033 191
= 1133 1135
imp 3079 1835
imp 8036 89
imp 8037 89
imp 8035 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 3951 8052
imp 8053 89
imp 8034 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
spec 2141 274 3306
spec 8059 127 8060
= 127 421
+ 591 51
= 3031 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 191
+ 8063 1
= 8069 762
imp 8070 89
all 8071
imp 8072 89
+ 2374 112
= 8074 1135
imp 4657 1718
imp 8076 89
imp 8077 89
imp 3079 8078
imp 8079 89
imp 8080 89
imp 8075 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8073 8095
imp 8096 89
imp 8068 8097
imp 8098 89
imp 8099 89
all 8100
= 3191 17
imp 8102 89
all 8103
imp 8104 89
imp 8105 191
= 1133 1256
imp 3237 1835
imp 8108 89
imp 8109 89
imp 8107 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 6661 8124
imp 8125 89
imp 8106 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
spec 2141 584 3306
spec 8131 5053 8132
* 127 112
= 274 8134
= 584 1
* 6403 1
* 1038 112
* 8138 5
= 8139 1
* 1 861
* 17 8141
* 5 1038
* 112 8143
= 8144 1
* 5 127
* 17 8146
* 274 127
= 1 8148
* 274 1
* 17 274
* 112 8151
= 8150 8152
imp 3035 1561
imp 3103 1644
imp 8155 89
imp 8156 89
imp 3079 8157
imp 8158 89
imp 8159 89
imp 3043 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
all 8172
imp 8173 89
imp 3041 8174
imp 8175 89
imp 8154 8176
imp 8177 89
imp 4400 3536
imp 8179 89
imp 8180 89
imp 2778 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 4607 4196
imp 8190 89
imp 8191 89
imp 1284 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
= 2719 1613
imp 8201 89
all 8202
imp 8203 89
+ 1618 584
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
imp 8212 89
imp 1610 8213
imp 8214 89
imp 8215 89
imp 254 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 127 328
imp 4075 8225
imp 8224 8226
imp 8200 8227
imp 4848 4318
imp 8229 89
imp 8230 89
imp 3103 8231
imp 8232 89
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 4400 3535
imp 2778 8240
imp 8239 8241
all 8242
= 4865 1256
imp 8244 89
all 8245
imp 8246 89
imp 8247 191
+ 1256 1
= 8249 1219
imp 8250 89
all 8251
imp 8252 89
+ 1211 112
= 8254 3044
= 634 4681
imp 8256 89
all 8257
imp 8258 89
+ 4686 127
= 17 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8259 8265
imp 8266 89
imp 8267 89
imp 4678 8268
imp 8269 89
imp 8270 89
imp 254 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 1718
imp 8280 89
imp 8281 89
imp 4911 8282
imp 8283 89
imp 8284 89
imp 8255 8285
imp 8286 89
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
imp 8253 8299
imp 8300 89
imp 8248 8301
imp 8302 89
imp 8303 2246
imp 8304 89
imp 8305 89
imp 4051 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 4607 2192
imp 1284 8315
imp 8314 8316
all 8317
all 8318
+ 3052 1
= 8320 584
imp 8321 89
all 8322
imp 8323 89
imp 8324 191
= 1204 1248
imp 8326 89
all 8327
imp 8328 89
= 1209 3202
v n22
= 169 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 924
all 8336
all 8337
s 4671
* 8339 5
s 8340
= 1002 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 274
= 17 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
imp 8354 89
imp 8338 8355
imp 8356 89
imp 8357 89
imp 254 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 2223
imp 8367 89
imp 8368 89
imp 8330 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
imp 8329 8383
imp 8384 89
imp 8325 8385
imp 8386 89
imp 8387 2246
imp 8388 89
imp 8389 89
imp 1194 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
= 4658 127
imp 8399 89
all 8400
imp 8401 89
imp 8402 191
= 128 1256
imp 8404 89
all 8405
imp 8406 89
= 1567 1211
imp 4706 2170
imp 8409 89
imp 8410 89
imp 8408 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8407 8425
imp 8426 89
imp 8403 8427
imp 8428 89
imp 8429 2192
imp 2166 8430
imp 8398 8431
all 8432
all 8433
all 8434
spec 2264 591 3306
spec 8435 584 8436
spec 8319 112 8437
spec 8243 17 8438
spec 8228 5 8439
mp 8189 8440 3306
mp 1170 8441 3306
mp 8178 8442 3306
subst 5649 112 69 8443 5831
* 274 421
= 8445 1
* 5 5140
= 1 8152
= 8152 1
* 3968 127
* 3979 1
* 17 328
= 8451 8452
* 148 1
* 112 59
= 8454 8455
all 8456
spec 86 5 3306
spec 8457 17 8458
spec 8453 127 8459
* 69 127
* 421 274
= 8462 5932
= 328 2648
spec 66 17 3306
spec 8464 5 8465
refl 8461
law 8467
subst 8463 69 3968 8466 8468
= 1 8462
* 421 1
* 112 70
= 8471 8472
* 6396 1
* 127 59
= 8474 8475
all 8476
spec 86 17 3306
spec 8477 5 8478
spec 8473 127 8479
subst 8470 8461 8147 8480 8468
subst 8449 8461 8450 8469 8481
subst 8449 8450 8447 8460 8482
refl 8147
law 8484
subst 8448 8147 8447 8483 8485
* 127 3968
* 274 3979
= 8488 1
* 5 146
* 17 6102
= 8491 70
= 8150 5932
spec 66 127 3306
spec 8493 17 8494
refl 8490
law 8496
subst 8492 146 5140 8495 8497
* 8146 17
* 8151 1
* 17 8150
= 8500 8501
spec 8457 127 8458
spec 8502 17 8503
* 6396 17
* 274 17
* 8506 112
= 8507 2648
spec 8493 5 8494
refl 8505
law 8510
subst 8508 6396 8146 8509 8511
= 1 8507
* 8506 1
* 274 70
= 8514 8515
* 584 5
* 8517 1
* 584 59
= 8518 8519
all 8520
spec 86 127 3306
spec 8521 5 8522
spec 8516 17 8523
subst 8513 8505 8487 8524 8511
subst 8489 8505 8499 8512 8525
subst 8489 8499 8490 8504 8526
subst 8489 8490 8447 8498 8527
= 8445 8150
* 127 69
refl 8530
law 8531
subst 8529 69 3968 8466 8532
subst 8446 8487 8447 8528 8533
subst 8446 8447 8147 8486 8534
subst 8153 69 112 8444 8535
refl 8134
law 8537
subst 8149 8134 8147 8536 8538
= 8144 328
= 6013 591
imp 3041 8541
imp 4336 1202
imp 8543 89
imp 8542 8544
imp 8545 89
= 3031 1038
imp 8547 89
all 8548
imp 8549 89
imp 8550 191
= 1197 762
imp 8552 89
all 8553
imp 8554 89
+ 1611 112
= 8556 1135
= 169 3210
imp 8558 89
all 8559
imp 8560 89
imp 8561 924
all 8562
all 8563
s 1220
* 8565 5
s 8566
= 634 8567
imp 8568 89
all 8569
imp 8570 89
* 1 8567
+ 8572 127
= 17 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8571 8578
imp 8579 89
imp 8580 89
imp 8564 8581
imp 8582 89
imp 8583 89
imp 254 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8592 1718
imp 8593 89
imp 8594 89
imp 3079 8595
imp 8596 89
imp 8597 89
imp 8557 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8555 8612
imp 8613 89
imp 8551 8614
imp 8615 89
imp 4020 2297
imp 4051 2304
imp 8618 89
imp 8619 89
imp 3237 8620
imp 8621 89
imp 8622 89
imp 4027 8623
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
imp 4025 8637
imp 8638 89
imp 8617 8639
imp 8640 89
= 3191 1003
imp 8642 89
all 8643
imp 8644 89
imp 8645 1561
= 3031 795
imp 8647 89
all 8648
imp 8649 89
+ 1576 112
= 8651 1256
= 169 3654
imp 8653 89
all 8654
imp 8655 89
imp 8656 924
all 8657
all 8658
s 3052
* 8660 5
s 8661
= 634 8662
imp 8663 89
all 8664
imp 8665 89
* 1 8662
+ 8667 127
= 17 8668
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 8666 8673
imp 8674 89
imp 8675 89
imp 8659 8676
imp 8677 89
imp 8678 89
imp 254 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 1644
imp 8688 89
imp 8689 89
imp 3237 8690
imp 8691 89
imp 8692 89
imp 8652 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 8650 8707
imp 8708 89
imp 8646 8709
imp 8710 89
imp 4025 3038
imp 4543 191
imp 8713 89
imp 8712 8714
imp 8715 89
= 8143 70
imp 8716 8717
imp 8711 8718
imp 8641 8719
imp 4344 3321
* 59 591
= 8722 17
imp 8723 89
imp 1099 8724
imp 8725 89
imp 8726 89
imp 4376 8727
imp 8728 89
imp 8729 89
imp 3681 8730
imp 8731 89
imp 8732 89
imp 4352 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 4350 8747
imp 8748 89
imp 8721 8749
imp 8750 89
= 3635 1143
imp 8752 89
all 8753
imp 8754 89
imp 8755 1561
= 3191 994
imp 8757 89
all 8758
imp 8759 89
+ 1257 112
= 8761 1219
= 169 4436
imp 8763 89
all 8764
imp 8765 89
imp 8766 924
all 8767
all 8768
s 3210
* 8770 5
s 8771
= 634 8772
imp 8773 89
all 8774
imp 8775 89
* 1 8772
+ 8777 127
= 17 8778
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 8776 8783
imp 8784 89
imp 8785 89
imp 8769 8786
imp 8787 89
imp 8788 89
imp 254 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 1644
imp 8798 89
imp 8799 89
imp 3681 8800
imp 8801 89
imp 8802 89
imp 8762 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 8760 8817
imp 8818 89
imp 8756 8819
imp 8820 89
imp 4350 4022
imp 4784 191
imp 8823 89
imp 8822 8824
imp 8825 89
* 5 1003
= 8827 328
imp 8826 8828
imp 8821 8829
imp 8751 8830
all 8831
imp 4551 2297
imp 4583 2304
imp 8834 89
imp 8835 89
imp 4463 8836
imp 8837 89
imp 8838 89
imp 4559 8839
imp 8840 89
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 4557 8853
imp 8854 89
imp 8833 8855
imp 8856 89
= 4415 1611
imp 8858 89
all 8859
imp 8860 89
imp 8861 1561
= 3635 1135
imp 8863 89
all 8864
imp 8865 89
+ 1220 112
= 8867 1248
= 169 4679
imp 8869 89
all 8870
imp 8871 89
imp 8872 924
all 8873
all 8874
s 3654
* 8876 5
s 8877
= 634 8878
imp 8879 89
all 8880
imp 8881 89
* 1 8878
+ 8883 127
= 17 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 8882 8889
imp 8890 89
imp 8891 89
imp 8875 8892
imp 8893 89
imp 8894 89
imp 254 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 1644
imp 8904 89
imp 8905 89
imp 4463 8906
imp 8907 89
imp 8908 89
imp 8868 8909
imp 8910 89
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8866 8923
imp 8924 89
imp 8862 8925
imp 8926 89
imp 4557 4347
= 4794 994
imp 8929 89
all 8930
imp 8931 89
imp 8932 191
imp 8933 89
imp 8928 8934
imp 8935 89
* 5 1143
= 8937 70
imp 8936 8938
imp 8927 8939
imp 8857 8940
all 8941
all 8942
imp 8402 2297
imp 4706 2307
imp 8945 89
imp 8946 89
imp 8408 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8407 8961
imp 8962 89
imp 8944 8963
imp 8964 89
= 4658 633
imp 8966 89
all 8967
imp 8968 89
imp 8969 1561
= 634 1256
imp 8971 89
all 8972
imp 8973 89
= 1678 1211
imp 4706 2332
imp 8976 89
imp 8977 89
imp 8975 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 8974 8992
imp 8993 89
imp 8970 8994
imp 8995 89
= 113 1135
imp 8407 8997
= 8249 127
imp 8999 89
all 9000
imp 9001 89
imp 9002 191
imp 9003 89
imp 8998 9004
imp 9005 89
imp 9006 2365
imp 8996 9007
imp 8965 9008
all 9009
all 9010
all 9011
spec 2372 591 3306
spec 9012 584 9013
spec 8943 5 9014
spec 8832 1 9015
spec 8720 127 9016
mp 8178 9017 3306
= 3191 5
imp 9019 89
all 9020
imp 9021 89
imp 9022 1561
= 992 1256
imp 1065 1644
imp 9025 89
imp 9026 89
imp 3237 9027
imp 9028 89
imp 9029 89
imp 9024 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 6674 9044
imp 9045 89
imp 9023 9046
imp 9047 89
= 8063 1
+ 51 584
= 1 1038
= 1038 1
+ 1 591
= 3037 9053
spec 15 584 3306
spec 9054 51 9055
= 1 8063
+ 591 0
s 9058
= 9059 193
add0 584
law 9061
refl 5068
law 9063
subst 9060 5067 584 9062 9064
addS 584 0
law 9066
subst 9049 5068 861 9065 9067
refl 2411
law 9069
subst 9057 2411 861 9068 9070
subst 9052 2411 9050 9056 9071
refl 861
law 9073
subst 9051 861 9050 9072 9074
subst 9049 9050 861 9075 9056
subst 9048 2411 861 9076 3306
mp 8616 9018 9077
mp 8546 9078 3306
refl 8142
law 9080
subst 8540 8141 8146 9079 9081
subst 8145 8147 8134 8539 9082
* 1 5651
+ 5153 9084
= 1 8144
+ 1 6968
* 17 9087
+ 5 830
* 112 9089
= 9090 1
* 17 6968
+ 70 9092
* 112 830
+ 148 9094
= 9095 1
+ 5153 9092
+ 2711 9094
+ 2711 1
= 9098 9099
= 9094 1
* 5153 584
* 2711 1
* 5 328
= 9103 9104
spec 86 1 3306
spec 85 17 9106
spec 9105 584 9107
* 70 584
* 148 591
= 9110 5654
spec 8464 1 8465
refl 9109
law 9113
subst 9111 70 5153 9112 9114
= 1 9110
spec 8477 1 8478
spec 8456 584 9117
subst 9116 9109 9092 9118 9114
subst 9101 9109 9102 9115 9119
subst 9101 9102 9084 9108 9120
refl 9097
law 9122
subst 9100 9092 9084 9121 9123
+ 1 9094
= 9095 9125
refl 9093
law 9127
subst 9126 70 5153 9112 9128
subst 9096 9097 9085 9124 9129
* 112 8
+ 148 328
= 9131 9132
* 127 8
+ 6396 6179
= 9134 9135
all 9136
spec 74 17 3306
spec 9137 1 9138
spec 9133 6968 9139
subst 9091 9093 9085 9130 9140
= 8143 1
* 1 9050
+ 51 591
* 5 9144
= 9145 1
+ 52 6968
* 5 51
+ 9148 830
+ 1 830
= 9149 9150
spec 53 1 3306
refl 9147
law 9153
subst 9151 52 1 9152 9154
* 5 231
+ 9148 59
= 9156 9157
spec 74 1 3306
spec 73 51 9159
spec 9158 584 9160
subst 9146 9147 9087 9155 9161
= 8143 59
refl 8141
law 9164
subst 9163 861 9050 9072 9165
subst 9142 9143 9087 9162 9166
subst 8540 8141 9087 9167 9081
subst 8145 9088 9085 9141 9168
subst 9086 8142 9085 9169 9081
+ 17 5651
* 9171 1
+ 112 5747
* 9173 5
= 9174 1
* 5651 1
+ 70 9176
* 5747 5
+ 148 9178
= 9179 1
+ 5153 9176
+ 2711 9178
= 9182 9099
= 9178 1
* 584 1
* 17 9185
* 591 5
* 112 9187
= 9188 328
spec 5655 1 5656
refl 9186
law 9191
subst 9189 9185 6968 9190 9192
* 5747 1
* 112 5653
= 9194 9195
spec 8477 584 8478
spec 9196 1 9197
subst 9184 9186 9092 9193 9198
subst 9184 9092 9084 9121 9199
refl 9181
law 9201
subst 9183 9176 9084 9200 9202
+ 1 9178
= 9179 9204
refl 9177
law 9206
subst 9205 70 5153 9112 9207
subst 9180 9181 9085 9203 9208
* 9173 1
+ 328 9194
= 9210 9211
* 6047 1
+ 6179 59
= 9213 9214
all 9215
spec 80 17 3306
spec 9216 5651 9217
spec 9212 1 9218
subst 9175 9177 9085 9209 9219
= 8139 64
= 8138 1
* 9050 17
* 9144 112
= 9224 1
+ 6324 5126
+ 7689 5090
= 9227 1
+ 17 5126
+ 112 5090
= 9230 113
refl 9229
law 9232
subst 9231 5126 5651 5657 9233
+ 1 5090
= 9227 9235
spec 56 17 3306
refl 9226
law 9238
subst 9236 6324 17 9237 9239
subst 9228 9229 9171 9234 9240
* 9144 1
+ 55 5653
= 9242 9243
spec 6347 584 6348
spec 9244 17 9245
subst 9225 9226 9171 9241 9246
= 8138 2648
refl 6403
law 9249
subst 9248 861 9050 9072 9250
subst 9222 9223 9171 9247 9251
refl 8137
law 9253
subst 9221 6403 9171 9252 9254
subst 8140 9172 9085 9220 9255
subst 8140 9085 8142 9170 9256
subst 8140 8142 8134 9083 9257
= 169 4132
imp 9259 89
all 9260
imp 9261 89
imp 9262 924
all 9263
all 9264
* 1143 274
s 9266
+ 9267 1
s 2422
* 9269 5
s 9270
= 9268 9271
imp 9272 89
all 9273
imp 9274 89
* 1 9271
+ 9276 9266
= 17 9277
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
imp 9275 9282
imp 9283 89
imp 9284 89
imp 9265 9285
imp 9286 89
imp 9287 89
imp 254 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
* 1611 584
s 9297
+ 9298 1
= 9299 4096
imp 9300 89
all 9301
imp 9302 89
+ 4101 9297
= 17 9304
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
imp 9303 9309
imp 9310 89
imp 9311 89
imp 4093 9312
imp 9313 89
imp 9314 89
imp 254 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
* 8138 1
= 584 9324
imp 4194 9325
imp 9323 9326
imp 4536 9327
= 795 59
imp 9329 89
imp 4766 9330
imp 9331 89
imp 9332 89
imp 4657 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
imp 4316 4317
imp 4243 9342
imp 9341 9343
all 9344
= 4865 2433
imp 9346 89
all 9347
imp 9348 89
imp 9349 191
+ 2433 1
= 9351 1219
imp 9352 89
all 9353
imp 9354 89
+ 4264 112
= 9356 3044
+ 4671 51
= 169 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 924
all 9363
all 9364
s 4464
* 9366 5
s 9367
= 634 9368
imp 9369 89
all 9370
imp 9371 89
* 1 9368
+ 9373 127
= 17 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9372 9379
imp 9380 89
imp 9381 89
imp 9365 9382
imp 9383 89
imp 9384 89
imp 254 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 1718
imp 9394 89
imp 9395 89
imp 4911 9396
imp 9397 89
imp 9398 89
imp 9357 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9355 9413
imp 9414 89
imp 9350 9415
imp 9416 89
imp 9417 2246
imp 9418 89
imp 9419 89
imp 4170 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 4523 2192
imp 2461 9429
imp 9428 9430
all 9431
all 9432
spec 8435 2411 8436
spec 9433 274 9434
spec 9345 6403 9435
spec 9328 1 9436
mp 4329 9437 3306
imp 583 924
all 9439
all 9440
= 9299 3812
imp 9442 89
all 9443
imp 9444 89
+ 3817 9297
= 17 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9445 9451
imp 9452 89
imp 9453 89
imp 9441 9454
imp 9455 89
imp 9456 89
imp 254 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
subst 9057 2411 9050 9056 9070
subst 9052 9050 2411 9466 9072
imp 1610 5298
imp 9468 89
imp 9469 89
imp 254 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
* 1611 112
s 9479
+ 9480 1
= 9481 1689
imp 9482 89
all 9483
imp 9484 89
+ 1694 9479
= 17 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9485 9491
imp 9492 89
imp 9493 89
imp 1686 9494
imp 9495 89
imp 9496 89
imp 254 9497
imp 9498 89
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9478 9505
spec 984 584 3306
spec 9506 17 9507
mp 1170 9508 3306
subst 9465 861 2411 9467 9509
mp 9296 9438 9510
mp 8099 9511 3306
subst 8136 8137 8134 9258 9512
mp 8135 3306 9513
intro 9514
gen 9515
mp 8101 8133 9516
intro 9517
dne 9518
mp 8062 3306 9519
intro 9520
gen 9521
mp 8029 8061 9522
intro 9523
dne 9524
mp 8027 3306 9525
intro 9526
gen 9527
mp 8025 8026 9528
intro 9529
dne 9530
intro 9531
intro 9532
intro 9533
gen 9534
gen 9535
gen 9536
gen 9537
gen 9538
mp 2521 8012 9539
intro 9540
imp 1560 89
* 17 373
+ 2364 9543
+ 70 9543
= 9544 9545
* 17 633
+ 9547 1
+ 148 1
= 9548 9549
= 9547 148
imp 9550 9551
* 112 635
+ 9553 1
= 9554 8
= 9553 5
imp 9555 9556
all 9557
spec 40 2364 3306
spec 9558 70 9559
spec 9552 9543 9560
* 112 633
+ 9547 9562
= 9563 1
* 18 373
+ 112 17
* 9566 633
= 9567 1
* 193 112
+ 148 9562
= 9569 9570
= 1 274
= 1 6047
mp 2354 3306 3306
intro 9574
intro 9575
mp 2362 3306 9576
intro 9577
dne 9578
imp 3993 89
= 8 584
imp 9581 89
all 9582
imp 9583 89
imp 9580 9584
spec 1416 127 3306
spec 9585 112 9586
mp 9542 9587 3306
mp 1566 9579 9588
refl 113
law 9590
subst 9573 113 127 9589 9591
refl 127
law 9593
subst 9572 127 113 9592 9594
s 6047
* 9596 112
= 9597 1
+ 17 3979
+ 5153 9599
= 1 9570
= 9570 1
+ 5153 9543
+ 2711 9562
= 9604 9099
= 9562 1
* 17 6318
* 112 6320
= 9608 1
* 17 51
+ 9610 3979
* 112 51
+ 9612 5112
+ 1 5112
= 9613 9614
spec 53 17 3306
refl 9611
law 9617
subst 9615 9610 17 9616 9618
* 112 231
+ 9612 328
= 9620 9621
spec 9137 51 9138
spec 9622 112 9623
subst 9609 9611 9599 9619 9624
= 9562 328
refl 9543
law 9627
subst 9626 373 6318 6378 9628
subst 9606 9607 9599 9625 9629
refl 9603
law 9631
subst 9605 9543 9599 9630 9632
+ 1 9562
= 9570 9634
refl 9545
law 9636
subst 9635 70 5153 9112 9637
subst 9602 9603 9600 9633 9638
subst 9601 9545 9600 9639 9637
+ 1 112
+ 51 9641
* 9642 17
+ 5 127
+ 51 9644
* 9645 112
= 9646 1
+ 5153 3979
+ 17 9648
+ 112 9099
+ 2711 113
= 9650 9651
+ 127 8
+ 5 128
= 9653 9654
all 9655
spec 34 17 3306
spec 9656 5153 9657
spec 9652 3979 9658
* 9641 17
+ 6324 9660
* 9644 112
+ 7689 9662
= 9663 1
+ 17 9660
+ 112 9662
= 9666 113
= 9662 1
+ 5153 421
+ 2711 8134
= 9670 9099
spec 6180 17 6181
refl 9669
law 9673
subst 9671 421 3979 9672 9674
* 9644 1
+ 59 6179
= 9676 9677
spec 80 1 3306
spec 79 112 9679
spec 9678 17 9680
subst 9668 9669 9648 9675 9681
refl 9665
law 9683
subst 9667 9660 9648 9682 9684
+ 1 9662
= 9663 9686
refl 9661
law 9688
subst 9687 6324 17 9237 9689
subst 9664 9665 9649 9685 9690
* 9645 1
+ 55 9676
= 9692 9693
spec 6347 9641 6348
spec 9694 17 9695
subst 9647 9661 9649 9691 9696
subst 9647 9649 9600 9659 9697
= 9597 2648
s 113
= 9596 1
+ 9641 51
+ 9644 51
= 9703 1
+ 1 6318
+ 5 231
+ 51 8
= 9706 9707
spec 34 1 3306
spec 33 51 9709
spec 9708 112 9710
+ 1 6354
+ 5 6359
= 9713 8
refl 9712
law 9715
subst 9714 6354 6318 6358 9716
+ 9644 1
= 9718 9654
spec 23 1 3306
spec 22 112 9720
spec 9719 51 9721
subst 9704 9712 9705 9717 9722
subst 9704 9705 9642 9711 9723
s 9641
= 1 9703
+ 9641 0
s 9727
+ 9644 0
s 9729
= 9730 193
add0 9641
law 9732
refl 9728
law 9734
subst 9731 9727 9641 9733 9735
addS 9641 0
law 9737
subst 9704 9728 9725 9736 9738
refl 9702
law 9740
subst 9726 9702 9725 9739 9741
= 9596 193
spec 6356 1 6357
refl 9700
law 9745
subst 9743 113 9641 9744 9746
subst 9701 9725 9702 9742 9747
subst 9701 9702 9642 9724 9748
* 9700 17
refl 9750
law 9751
subst 9699 9700 9642 9749 9752
subst 9598 9643 9600 9698 9753
subst 9598 9600 9545 9640 9754
subst 9571 113 127 9595 9755
= 1 6105
= 18 0
imp 1748 9758
+ 584 274
* 59 9760
= 9761 17
imp 9762 89
imp 1099 9763
imp 9764 89
imp 9765 89
imp 1714 9766
imp 9767 89
imp 9768 89
imp 1785 9769
imp 9770 89
imp 9771 89
imp 1750 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 639 9786
imp 9787 89
imp 9759 9788
imp 9789 89
imp 2723 3321
imp 2778 8727
imp 9792 89
imp 9793 89
imp 2754 9794
imp 9795 89
imp 9796 89
imp 2730 9797
imp 9798 89
imp 9799 89
all 9800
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
imp 2728 9811
imp 9812 89
imp 9791 9813
imp 9814 89
+ 3476 1
= 9816 635
imp 9817 89
all 9818
imp 9819 89
imp 9820 191
= 1002 861
imp 9822 89
all 9823
imp 9824 89
= 2896 1143
= 169 3052
imp 9827 89
all 9828
imp 9829 89
imp 9830 924
all 9831
all 9832
s 1257
* 9834 5
s 9835
= 1002 9836
imp 9837 89
all 9838
imp 9839 89
* 1 9836
+ 9841 274
= 17 9842
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
imp 9840 9847
imp 9848 89
imp 9849 89
imp 9833 9850
imp 9851 89
imp 9852 89
imp 254 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 2924
imp 9862 89
imp 9863 89
imp 9826 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
imp 9825 9878
imp 9879 89
imp 9821 9880
imp 9881 89
* 1 633
= 6105 9883
imp 9882 9884
imp 9815 9885
imp 1201 1561
imp 1284 1644
imp 9888 89
imp 9889 89
imp 1247 9890
imp 9891 89
imp 9892 89
imp 1210 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9904 89
all 9905
imp 9906 89
imp 1208 9907
imp 9908 89
imp 9887 9909
imp 9910 89
+ 2859 1
= 9912 861
imp 9913 89
all 9914
imp 9915 89
imp 9916 191
= 2719 1038
imp 9918 89
all 9919
imp 9920 89
+ 1143 112
= 9922 1611
= 1002 8567
imp 9924 89
all 9925
imp 9926 89
+ 8572 274
= 17 9928
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 89
imp 8564 9936
imp 9937 89
imp 9938 89
imp 254 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
= 634 9836
imp 9948 89
all 9949
imp 9950 89
+ 9841 127
= 17 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9951 9957
imp 9958 89
imp 9959 89
imp 9833 9960
imp 9961 89
imp 9962 89
imp 254 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 1718
imp 9972 89
imp 9973 89
imp 9947 9974
imp 9975 89
imp 9976 89
imp 9923 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9921 9991
imp 9992 89
imp 9917 9993
imp 9994 89
* 1 635
= 1073 9996
imp 9995 9997
imp 9911 9998
all 9999
imp 3768 1561
imp 3079 1923
imp 10002 89
imp 10003 89
imp 3774 10004
imp 10005 89
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 3773 10018
imp 10019 89
imp 10001 10020
imp 10021 89
+ 5668 1
= 10023 373
imp 10024 89
all 10025
imp 10026 89
imp 10027 191
= 2012 1576
= 1002 8662
imp 10030 89
all 10031
imp 10032 89
+ 8667 274
= 17 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10033 10039
imp 10040 89
imp 10041 89
imp 8659 10042
imp 10043 89
imp 10044 89
imp 254 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 2051
imp 10054 89
imp 10055 89
imp 10029 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 7288 10070
imp 10071 89
imp 10028 10072
imp 10073 89
= 1039 2289
imp 10074 10075
imp 10022 10076
all 10077
all 10078
spec 2295 127 3306
spec 10079 112 10080
spec 10000 17 10081
spec 9886 18 10082
mp 2328 10083 3306
= 113 0
imp 9820 10085
+ 591 127
* 59 10087
= 10088 17
imp 10089 89
imp 1099 10090
imp 10091 89
imp 10092 89
imp 2921 10093
imp 10094 89
imp 10095 89
imp 9861 10096
imp 10097 89
imp 10098 89
imp 9826 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 9825 10113
imp 10114 89
imp 10086 10115
imp 10116 89
imp 2945 10117
imp 9815 10118
= 1197 861
imp 10120 89
all 10121
imp 10122 89
imp 10123 191
= 2719 591
imp 10125 89
all 10126
imp 10127 89
= 9922 994
imp 1247 9974
imp 10130 89
imp 10131 89
imp 10129 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10128 10146
imp 10147 89
imp 10124 10148
imp 10149 89
imp 9916 216
imp 9971 1792
imp 10152 89
imp 10153 89
imp 9947 10154
imp 10155 89
imp 10156 89
imp 9923 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 9921 10171
imp 10172 89
imp 10151 10173
imp 10174 89
imp 10150 10175
imp 9911 10176
all 10177
= 3031 373
imp 10179 89
all 10180
imp 10181 89
imp 10182 191
= 2012 1135
imp 3079 2051
imp 10185 89
imp 10186 89
imp 10184 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 7346 10201
imp 10202 89
imp 10183 10203
imp 10204 89
imp 10027 216
imp 10053 2110
imp 10207 89
imp 10208 89
imp 10029 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 7288 10223
imp 10224 89
imp 10206 10225
imp 10226 89
imp 10205 10227
imp 10022 10228
all 10229
all 10230
spec 2136 127 3306
spec 10231 112 10232
spec 10178 17 10233
spec 10119 5 10234
mp 2328 10235 3306
mp 2353 10236 3306
mp 9790 10084 10237
refl 6092
law 10239
subst 9757 6092 9565 10238 10240
subst 9568 6092 9545 9756 10241
+ 2711 9599
+ 5 10243
= 1 9567
* 7619 6318
+ 17 112
* 10247 6320
= 10248 1
+ 6315 9599
+ 17 5140
+ 10251 1
+ 17 6173
= 10252 10253
+ 112 8
= 159 10255
all 10256
spec 23 5 3306
spec 10257 2711 10258
spec 10254 9599 10259
* 5 6318
+ 10261 9607
* 17 6320
+ 10263 9608
= 10264 1
+ 6315 9607
+ 10251 9608
= 10267 10252
refl 10266
law 10269
subst 10268 9607 9599 9625 10270
+ 1 9608
= 10264 10272
= 10263 1
+ 9148 2711
+ 9610 5140
= 10276 6174
spec 53 5 3306
refl 10275
law 10279
subst 10277 9148 5 10278 10280
* 17 231
+ 9610 70
= 10282 10283
all 9133
spec 74 5 3306
spec 10285 51 10286
spec 10284 112 10287
subst 10274 10275 6315 10281 10288
refl 10262
law 10290
subst 10273 10261 6315 10289 10291
subst 10265 10266 10250 10271 10292
* 10247 1
+ 70 328
= 10294 10295
* 135 1
+ 328 59
= 10297 10298
all 10299
spec 80 5 3306
spec 10300 17 10301
spec 10296 6318 10302
subst 10249 10262 10250 10293 10303
subst 10249 10250 10244 10260 10304
* 7619 373
* 10247 633
= 10307 10294
refl 10306
law 10309
subst 10308 373 6318 6378 10310
= 9567 9883
= 113 9641
spec 15 17 3306
spec 10313 5 10314
refl 9565
law 10316
subst 10312 18 7619 10315 10317
subst 9568 10306 10246 10311 10318
subst 9568 10246 10244 10305 10319
subst 10245 9565 10244 10320 10317
+ 6315 9543
+ 10251 9562
= 10323 10252
refl 10322
law 10325
subst 10324 9543 9599 9630 10326
= 9563 9634
= 9547 1
= 9547 70
refl 2364
law 10331
subst 10330 373 6318 6378 10332
subst 10329 10261 6315 10289 10333
refl 9544
law 10335
subst 10328 2364 6315 10334 10336
subst 9564 10322 10250 10327 10337
subst 9564 10250 10244 10260 10338
subst 9564 10244 9565 10321 10339
subst 9564 9565 9545 10242 10340
mp 9546 9561 10341
mp 2365 3306 10342
intro 10343
= 9547 64
imp 2802 191
imp 2723 10346
imp 3999 191
= 25 591
imp 10349 89
all 10350
imp 10351 89
= 1133 994
imp 1247 1835
imp 10354 89
imp 10355 89
imp 10353 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10352 10370
imp 10371 89
imp 10348 10372
imp 10373 89
imp 10374 191
imp 3999 10375
all 10376
spec 1860 127 3306
spec 10377 112 10378
spec 10347 17 10379
mp 1560 10380 3306
mp 2328 10381 3306
subst 7061 17 0 10382 7069
* 0 5
= 9883 10384
imp 2945 191
imp 2890 10386
spec 10377 373 10378
spec 10387 5 10388
= 128 633
imp 10390 89
all 10391
imp 10392 89
= 2355 5
imp 10394 89
all 10395
imp 10396 89
imp 10397 3993
imp 2723 10398
spec 4006 112 4008
spec 10399 373 10400
mp 1560 10401 3306
spec 102 112 3306
mp 10393 10402 10403
mp 1672 10389 10404
mp 2353 10405 3306
subst 5946 5 0 10406 5954
* 0 633
= 10408 1
= 1 10384
spec 49 1 3306
refl 48
law 10412
subst 10410 48 0 10411 10413
* 0 6318
spec 49 6318 3306
= 10408 48
* 0 373
refl 10418
law 10419
subst 10417 373 6318 6378 10420
subst 10409 10415 0 10416 10421
subst 10409 0 48 10414 10422
subst 10385 0 5 10407 10423
subst 10345 0 17 10383 10424
mp 2365 3306 10425
intro 10426
mp 9542 10344 10427
intro 10428
dne 10429
intro 10430
intro 10431
intro 10432
gen 10433
gen 10434
gen 10435
gen 10436
gen 10437
mp 2373 9541 10438
intro 10439
imp 1865 89
= 1002 5
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
= 8 274
imp 10447 89
all 10448
imp 10449 89
imp 10446 10450
spec 1416 112 3306
spec 10451 17 10452
mp 10441 10453 3306
= 6092 2364
imp 1001 7000
imp 10456 89
imp 10457 89
imp 254 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
imp 10466 89
all 10467
spec 988 127 3306
= 6105 9547
* 861 127
= 10471 9553
imp 1099 89
all 10473
spec 988 17 3306
* 1038 274
* 127 861
= 10476 10477
= 69 193
imp 10479 89
all 10480
= 59 0
imp 10482 89
spec 198 59 3306
= 0 59
imp 235 3314
spec 189 0 3306
spec 10486 59 10487
= 231 148
imp 10489 89
all 10490
imp 10491 89
imp 235 10492
imp 565 10493
spec 326 5 3306
spec 10494 1 10495
imp 9478 235
spec 1826 584 3306
spec 10497 5 10498
mp 1920 10499 3306
mp 319 10496 10500
imp 8023 235
spec 1826 112 3306
spec 10502 1 10503
mp 1099 10504 3306
mp 235 10501 10505
mp 323 10488 10506
= 1 69
refl 59
law 10509
subst 10508 59 0 3306 10510
mp 10485 10507 10511
intro 10512
mp 10483 10484 10513
* 1003 584
* 274 1038
= 10515 10516
* 10515 193
* 10516 193
= 10518 10519
* 1143 591
* 10521 193
* 584 1003
* 10523 193
= 10522 10524
= 10521 10523
imp 10525 10526
* 1611 762
* 10528 193
= 10529 221
= 10528 5
imp 10530 10531
all 10532
spec 229 10515 3306
spec 10533 10516 10534
spec 10527 1 10535
* 10521 1
* 10523 1
= 10537 10538
* 10521 421
= 10540 1
* 69 584
* 1003 10542
* 10516 69
* 421 591
* 1143 10545
= 10546 1
* 1003 112
* 1143 127
= 10549 1
* 6413 5
* 10551 274
* 10548 17
* 10553 584
= 10554 1
* 5 8151
* 274 591
* 17 10557
* 5 10558
+ 10556 10559
* 10523 421
= 1 10561
= 10561 1
+ 274 10557
* 10564 3968
* 584 762
+ 584 10566
* 10567 3979
= 10568 1
* 274 3968
* 10557 3968
+ 10570 10571
* 584 3979
* 10566 3979
+ 10573 10574
= 10575 1
+ 10556 10571
* 112 584
* 17 10578
+ 10579 10574
+ 10579 1
= 10580 10581
= 10574 1
* 17 591
* 5 10584
* 274 10585
* 17 6873
* 584 10587
= 10588 1
* 274 10584
* 5 10590
* 584 6873
* 17 10592
= 10593 70
= 10592 1
* 8151 591
* 10578 1
* 112 9185
= 10597 10598
spec 8477 274 8478
spec 10599 591 10600
* 8506 591
* 584 112
* 10603 762
* 1 762
= 10604 10605
= 9185 6968
spec 66 274 3306
spec 10607 17 10608
refl 10602
law 10610
subst 10606 8506 8151 10609 10611
= 1 10604
* 10603 1
* 584 328
= 10614 10615
* 9187 1
* 591 59
= 10617 10618
all 10619
spec 86 274 3306
spec 10620 17 10621
spec 10616 591 10622
subst 10613 10602 10590 10623 10611
subst 10595 10602 10596 10612 10624
subst 10595 10596 10558 10601 10625
refl 10591
law 10627
subst 10594 10590 10558 10626 10628
* 275 10584
= 9176 9186
spec 8457 274 8458
spec 10631 10584 10632
* 6405 10584
* 5126 6873
* 1 6873
= 10635 10636
spec 10607 5 10608
refl 10634
law 10639
subst 10637 6405 275 10638 10640
= 1 10635
* 5126 1
* 584 70
= 10643 10644
spec 10620 5 10621
spec 10645 10584 10646
subst 10642 10634 10586 10647 10640
subst 10589 10634 10630 10641 10648
subst 10589 10630 10591 10633 10649
subst 10589 10591 10559 10629 10650
* 591 3968
* 274 10652
* 762 3979
* 584 10654
= 10655 9185
= 10654 1
* 591 17
* 5 10658
* 762 112
* 17 10660
= 10661 70
* 762 1
= 10663 10605
spec 66 591 3306
spec 10664 17 10665
refl 10659
law 10667
subst 10662 10658 10584 10666 10668
* 830 17
* 17 762
* 10671 1
* 17 10663
= 10672 10673
spec 8457 591 8458
spec 10674 17 10675
* 9187 17
* 762 17
* 10678 112
= 10679 2648
spec 10664 5 10665
refl 10677
law 10682
subst 10680 9187 830 10681 10683
= 1 10679
* 10678 1
* 762 70
= 10686 10687
* 5416 1
* 795 59
= 10689 10690
all 10691
spec 86 591 3306
spec 10692 5 10693
spec 10688 17 10694
subst 10685 10677 10652 10695 10683
subst 10657 10677 10670 10684 10696
subst 10657 10670 10659 10676 10697
subst 10657 10659 10585 10669 10698
refl 10653
law 10700
subst 10656 10652 10585 10699 10701
* 10566 1
* 584 10663
= 10703 10704
spec 10620 591 10621
spec 10705 3968 10706
subst 10583 10653 10586 10702 10707
subst 10583 10586 10559 10651 10708
refl 10577
law 10710
subst 10582 10571 10559 10709 10711
+ 1 10574
= 10575 10713
= 10573 1
* 5 8506
* 17 10603
= 10717 70
refl 10716
law 10719
subst 10718 8506 8151 10609 10720
* 275 17
spec 10631 17 10632
* 6405 17
* 5126 112
= 10725 2648
refl 10724
law 10727
subst 10726 6405 275 10638 10728
= 1 10725
spec 10645 17 10646
subst 10730 10724 10570 10731 10728
subst 10715 10724 10722 10729 10732
subst 10715 10722 10716 10723 10733
subst 10715 10716 10556 10721 10734
refl 10572
law 10736
subst 10714 10570 10556 10735 10737
subst 10576 10577 10560 10712 10738
* 10567 1
+ 9185 10703
= 10740 10741
* 4537 1
+ 5653 59
= 10743 10744
all 10745
spec 80 274 3306
spec 10746 10557 10747
spec 10742 3968 10748
subst 10569 10572 10560 10739 10749
* 10564 69
* 10567 421
= 10752 10740
refl 10751
law 10754
subst 10753 69 3968 8466 10755
* 1 421
= 10561 10757
= 10523 1
* 274 9144
+ 51 762
* 584 10761
= 10762 1
* 274 51
+ 10764 10557
* 584 51
+ 10766 10566
+ 1 10566
= 10767 10768
spec 53 274 3306
refl 10765
law 10771
subst 10769 10764 274 10770 10772
* 584 231
+ 10766 9185
= 10774 10775
* 591 8
+ 9187 5653
= 10777 10778
all 10779
spec 74 274 3306
spec 10780 51 10781
spec 10776 591 10782
subst 10763 10765 10564 10773 10783
= 10523 9185
= 1003 1
+ 1 762
= 3954 10787
spec 15 591 3306
spec 10788 51 10789
= 1 2382
= 2382 1
+ 762 0
s 10793
= 10794 193
add0 591
law 10796
refl 9059
law 10798
subst 10795 9058 591 10797 10799
addS 591 0
law 10801
subst 10792 9059 1038 10800 10802
refl 8063
law 10804
subst 10791 8063 1038 10803 10805
subst 10786 8063 9144 10790 10806
refl 10516
law 10808
subst 10785 1038 9144 10807 10809
subst 10759 10760 10564 10784 10810
refl 10544
law 10812
subst 10758 10516 10564 10811 10813
subst 10563 10751 10565 10756 10814
subst 10563 10565 10560 10750 10815
subst 10562 10544 10560 10816 10813
+ 3968 10585
* 10818 274
+ 3979 10587
* 10820 584
= 10821 1
* 3968 274
* 10585 274
+ 10823 10824
* 3979 584
* 10587 584
+ 10826 10827
= 10828 1
+ 10556 10824
+ 10579 10827
= 10831 10581
= 10827 1
* 10584 274
* 5 10834
* 6873 584
* 17 10836
= 10837 70
= 10836 1
* 17 6286
* 762 584
* 112 10841
= 10842 328
spec 10664 274 10665
refl 10840
law 10845
subst 10843 6286 10557 10844 10846
* 6873 1
* 112 10663
= 10848 10849
spec 8477 591 8478
spec 10850 274 10851
subst 10839 10840 10558 10847 10852
refl 10835
law 10854
subst 10838 10834 10558 10853 10855
* 10587 1
* 17 10848
= 10857 10858
spec 8457 10584 8458
spec 10859 274 10860
subst 10833 10835 10559 10856 10861
refl 10830
law 10863
subst 10832 10824 10559 10862 10864
+ 1 10827
= 10828 10866
spec 8453 274 8459
refl 10825
law 10869
subst 10867 10823 10556 10868 10870
subst 10829 10830 10560 10865 10871
* 10820 1
+ 8451 10857
= 10873 10874
+ 5112 5
* 10876 1
* 5112 1
+ 10878 59
= 10877 10879
all 10880
spec 80 3968 3306
spec 10881 10585 10882
spec 10875 274 10883
subst 10822 10825 10560 10872 10884
= 10554 6968
= 10553 1
+ 17 10584
* 10888 5
+ 112 6873
* 10890 17
= 10891 1
* 10584 5
+ 69 10893
* 6873 17
+ 421 10895
= 10896 1
+ 3968 10893
+ 3979 10895
= 10899 5162
= 10895 1
* 17 830
* 112 10671
= 10903 1
* 3968 591
spec 8453 591 8459
* 69 591
* 421 762
= 10908 10605
refl 10907
law 10910
subst 10909 69 3968 8466 10911
= 1 10908
spec 8473 591 8479
subst 10913 10907 10902 10914 10911
subst 10904 10907 10905 10912 10915
subst 10904 10905 10585 10906 10916
* 17 9187
* 112 10678
= 10919 328
refl 10918
law 10921
subst 10920 9187 830 10681 10922
spec 10850 5 10851
subst 10901 10918 10902 10923 10924
subst 10901 10902 10585 10917 10925
refl 10898
law 10927
subst 10900 10893 10585 10926 10928
+ 1 10895
= 10896 10930
refl 10894
law 10932
subst 10931 69 3968 8466 10933
subst 10897 10898 10818 10929 10934
* 10890 1
+ 328 10848
= 10936 10937
spec 9216 10584 9217
spec 10938 5 10939
subst 10892 10894 10818 10935 10940
= 10553 5153
= 10548 1
* 9144 17
* 10761 112
= 10945 1
+ 6324 10658
+ 7689 10660
= 10948 1
+ 17 10658
+ 112 10660
= 10951 113
refl 10950
law 10953
subst 10952 10658 10584 10666 10954
+ 1 10660
= 10948 10956
refl 10947
law 10958
subst 10957 6324 17 9237 10959
subst 10949 10950 10888 10955 10960
* 10761 1
+ 55 10663
= 10962 10963
spec 6347 591 6348
spec 10964 17 10965
subst 10946 10947 10888 10961 10966
= 10548 2648
refl 6413
law 10969
subst 10968 1038 9144 10807 10970
subst 10943 10944 10888 10967 10971
refl 10551
law 10973
subst 10942 6413 10888 10972 10974
subst 10887 10889 10818 10941 10975
refl 10552
law 10977
subst 10886 10551 10818 10976 10978
subst 10555 10819 10560 10885 10979
subst 10555 10560 10544 10817 10980
= 1 10554
* 1611 274
s 10983
+ 10984 1
= 10985 1689
imp 10986 89
all 10987
imp 10988 89
+ 1694 10983
= 17 10990
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
imp 10989 10995
imp 10996 89
imp 10997 89
imp 1686 10998
imp 10999 89
imp 11000 89
imp 254 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
all 11007
imp 11008 89
* 1576 584
s 11010
+ 11011 1
= 11012 1760
imp 11013 89
all 11014
imp 11015 89
+ 1765 11010
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
imp 1757 11025
imp 11026 89
imp 11027 89
imp 254 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
+ 1038 127
= 11037 1003
+ 2021 1
= 11039 1003
imp 11040 89
all 11041
imp 11042 89
= 274 0
imp 11043 11044
= 3031 1143
imp 11046 89
all 11047
imp 11048 89
= 8651 1257
= 1002 8772
imp 11051 89
all 11052
imp 11053 89
+ 8777 274
= 17 11055
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 11054 11060
imp 11061 89
imp 11062 89
imp 8769 11063
imp 11064 89
imp 11065 89
imp 254 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
all 11072
imp 11073 89
* 59 795
= 11075 17
imp 11076 89
imp 1099 11077
imp 11078 89
imp 11079 89
imp 8687 11080
imp 11081 89
imp 11082 89
imp 11074 11083
imp 11084 89
imp 11085 89
imp 11050 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11049 11100
imp 11101 89
imp 11045 11102
imp 11103 89
+ 1687 1
= 11105 1143
imp 11106 89
all 11107
imp 11108 89
= 584 0
imp 11109 11110
= 3191 1611
imp 11112 89
all 11113
imp 11114 89
= 8761 1220
= 1002 8878
imp 11117 89
all 11118
imp 11119 89
+ 8883 274
= 17 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 11120 11126
imp 11127 89
imp 11128 89
imp 8875 11129
imp 11130 89
imp 11131 89
imp 254 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
* 59 994
= 11141 17
imp 11142 89
imp 1099 11143
imp 11144 89
imp 11145 89
imp 8797 11146
imp 11147 89
imp 11148 89
imp 11140 11149
imp 11150 89
imp 11151 89
imp 11116 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 11115 11166
imp 11167 89
imp 11111 11168
imp 11169 89
+ 1003 274
= 11171 1143
* 1257 591
s 11173
+ 11174 1
= 11175 9836
imp 11176 89
all 11177
imp 11178 89
+ 9841 11173
= 17 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11179 11185
imp 11186 89
imp 11187 89
imp 9833 11188
imp 11189 89
imp 11190 89
imp 254 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
* 10548 1
* 11200 584
= 11201 10549
imp 10466 11202
imp 11036 11203
imp 11199 11204
imp 11172 11205
imp 11170 11206
+ 1758 1
= 11208 1611
imp 11209 89
all 11210
imp 11211 89
= 591 0
imp 11212 11213
= 3635 1576
imp 11215 89
all 11216
imp 11217 89
= 8867 3052
= 169 4884
imp 11220 89
all 11221
imp 11222 89
imp 11223 924
all 11224
all 11225
s 4436
* 11227 5
s 11228
= 1002 11229
imp 11230 89
all 11231
imp 11232 89
* 1 11229
+ 11234 274
= 17 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11233 11240
imp 11241 89
imp 11242 89
imp 11226 11243
imp 11244 89
imp 11245 89
imp 254 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
* 59 1135
= 11255 17
imp 11256 89
imp 1099 11257
imp 11258 89
imp 11259 89
imp 8903 11260
imp 11261 89
imp 11262 89
imp 11254 11263
imp 11264 89
imp 11265 89
imp 11219 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11218 11280
imp 11281 89
imp 11214 11282
imp 11283 89
+ 1143 584
= 11285 1611
* 1220 762
s 11287
+ 11288 1
= 11289 8567
imp 11290 89
all 11291
imp 11292 89
+ 8572 11287
= 17 11294
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 11293 11299
imp 11300 89
imp 11301 89
imp 8564 11302
imp 11303 89
imp 11304 89
imp 254 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
all 11311
imp 11312 89
imp 1142 5242
imp 11314 89
imp 11315 89
imp 254 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
= 8722 10983
imp 11324 11325
imp 9971 11326
imp 11313 11327
imp 11286 11328
imp 11284 11329
all 11330
+ 9834 1
= 11332 1576
imp 11333 89
all 11334
imp 11335 89
= 762 0
imp 11336 11337
= 4415 1257
imp 11339 89
all 11340
imp 11341 89
+ 3052 112
= 11343 3210
= 169 8339
imp 11345 89
all 11346
imp 11347 89
imp 11348 924
all 11349
all 11350
s 4679
* 11352 5
s 11353
= 1002 11354
imp 11355 89
all 11356
imp 11357 89
* 1 11354
+ 11359 274
= 17 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11358 11365
imp 11366 89
imp 11367 89
imp 11351 11368
imp 11369 89
imp 11370 89
imp 254 11371
imp 11372 89
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
= 634 11229
imp 11380 89
all 11381
imp 11382 89
+ 11234 127
= 17 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11383 11389
imp 11390 89
imp 11391 89
imp 11226 11392
imp 11393 89
imp 11394 89
imp 254 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
* 59 1256
= 11404 17
imp 11405 89
imp 1099 11406
imp 11407 89
imp 11408 89
imp 11403 11409
imp 11410 89
imp 11411 89
imp 11379 11412
imp 11413 89
imp 11414 89
imp 11344 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
imp 11342 11429
imp 11430 89
imp 11338 11431
imp 11432 89
+ 1611 591
= 11434 1576
imp 9478 1286
imp 8592 11436
imp 10053 11437
imp 11435 11438
imp 11433 11439
all 11440
all 11441
+ 8565 1
= 11443 1257
imp 11444 89
all 11445
imp 11446 89
= 795 0
imp 11447 11448
= 4658 1220
imp 11450 89
all 11451
imp 11452 89
+ 3210 112
= 11454 3654
s 4876
= 169 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 924
all 11461
all 11462
s 4884
* 11464 5
s 11465
= 1002 11466
imp 11467 89
all 11468
imp 11469 89
* 1 11466
+ 11471 274
= 17 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11470 11477
imp 11478 89
imp 11479 89
imp 11463 11480
imp 11481 89
imp 11482 89
imp 254 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
= 634 11354
imp 11492 89
all 11493
imp 11494 89
+ 11359 127
= 17 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
imp 11503 89
imp 11351 11504
imp 11505 89
imp 11506 89
imp 254 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
* 59 1219
= 11516 17
imp 11517 89
imp 1099 11518
imp 11519 89
imp 11520 89
imp 11515 11521
imp 11522 89
imp 11523 89
imp 11491 11524
imp 11525 89
imp 11526 89
imp 11455 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11453 11541
imp 11542 89
imp 11449 11543
imp 11544 89
imp 1099 11076
imp 8687 11546
imp 11074 11547
imp 11050 11548
imp 11545 11549
all 11550
all 11551
all 11552
+ 8660 1
= 11554 1220
imp 11555 89
all 11556
imp 11557 89
imp 11558 1202
= 4865 3052
imp 11560 89
all 11561
imp 11562 89
+ 3654 112
= 11564 4436
s 8331
= 169 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 924
all 11571
all 11572
s 8339
* 11574 5
s 11575
= 1002 11576
imp 11577 89
all 11578
imp 11579 89
* 1 11576
+ 11581 274
= 17 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11580 11587
imp 11588 89
imp 11589 89
imp 11573 11590
imp 11591 89
imp 11592 89
imp 254 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
= 634 11466
imp 11602 89
all 11603
imp 11604 89
+ 11471 127
= 17 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11605 11611
imp 11612 89
imp 11613 89
imp 11463 11614
imp 11615 89
imp 11616 89
imp 254 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 1290
imp 11626 89
imp 11627 89
imp 11601 11628
imp 11629 89
imp 11630 89
imp 11565 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11563 11645
imp 11646 89
imp 11559 11647
imp 11648 89
imp 8797 1543
imp 11140 11650
imp 11116 11651
imp 11649 11652
all 11653
all 11654
all 11655
all 11656
+ 8770 1
= 11658 584
imp 11659 89
all 11660
imp 11661 89
imp 11662 1202
= 1204 3210
imp 11664 89
all 11665
imp 11666 89
= 1209 4679
v n23
s 11669
= 169 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 924
all 11675
all 11676
s 11456
* 11678 5
s 11679
= 1002 11680
imp 11681 89
all 11682
imp 11683 89
* 1 11680
+ 11685 274
= 17 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11684 11691
imp 11692 89
imp 11693 89
imp 11677 11694
imp 11695 89
imp 11696 89
imp 254 11697
imp 11698 89
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
all 11703
imp 11704 89
imp 11705 1293
imp 11706 89
imp 11707 89
imp 11668 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11667 11722
imp 11723 89
imp 11663 11724
imp 11725 89
= 1133 3052
imp 11254 1544
imp 11727 11728
imp 11726 11729
all 11730
all 11731
all 11732
all 11733
all 11734
spec 1553 1003 3306
spec 11735 1038 11736
spec 11657 274 11737
spec 11553 127 11738
spec 11442 10548 11739
spec 11331 6413 11740
spec 11207 5 11741
mp 11104 11742 3306
= 11171 1
s 10087
+ 762 274
s 11746
= 11747 193
refl 11745
law 11749
subst 11748 10087 762 3306 11750
+ 127 591
+ 51 11752
= 1 11747
= 11747 1
+ 11752 51
+ 274 762
+ 11757 51
= 11758 1
+ 127 9144
+ 274 231
+ 51 2355
= 11761 11762
+ 584 8
+ 5 1204
= 11764 11765
all 11766
spec 34 127 3306
spec 11767 51 11768
spec 11763 591 11769
+ 127 8063
+ 274 2382
= 11772 2355
refl 11771
law 11774
subst 11773 8063 9144 10790 11775
+ 11757 1
+ 274 3954
= 11777 11778
= 5532 11764
all 11780
spec 23 127 3306
spec 11781 591 11782
spec 11779 51 11783
subst 11759 11771 11760 11776 11784
subst 11759 11760 11753 11770 11785
s 11752
= 1 11758
+ 11752 0
s 11789
+ 11757 0
s 11791
= 11792 193
add0 11752
law 11794
refl 11790
law 11796
subst 11793 11789 11752 11795 11797
addS 11752 0
law 11799
subst 11759 11790 11787 11798 11800
refl 11756
law 11802
subst 11788 11756 11787 11801 11803
spec 10788 127 10789
subst 11748 10087 11752 11805 11750
subst 11755 11787 11756 11804 11806
subst 11755 11756 11753 11786 11807
subst 11754 11745 11753 11808 11750
+ 9144 127
+ 10761 274
= 11811 1
+ 51 10087
+ 51 11746
= 11814 231
refl 11813
law 11816
subst 11815 10087 11752 11805 11817
+ 10761 1
+ 51 3954
= 11819 11820
+ 6343 1
= 11822 9707
all 11823
spec 23 51 3306
spec 11824 591 11825
spec 11821 127 11826
subst 11812 11813 11753 11818 11827
+ 1 274
= 11171 11829
refl 11037
law 11831
subst 11830 1038 9144 10807 11832
subst 11744 11810 11753 11828 11833
subst 11744 11753 11745 11809 11834
subst 11744 11745 1003 11751 11835
mp 11038 11743 11836
= 2719 1578
imp 11838 89
all 11839
imp 11840 89
+ 1583 584
= 17 11842
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 11841 11847
imp 11848 89
imp 11849 89
imp 1575 11850
imp 11851 89
imp 11852 89
imp 254 11853
imp 11854 89
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
= 737 1259
imp 11862 89
all 11863
imp 11864 89
+ 1264 112
= 17 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11865 11871
imp 11872 89
imp 11873 89
imp 1255 11874
imp 11875 89
imp 11876 89
imp 254 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
* 1257 112
s 11886
+ 11887 1
= 11888 9836
imp 11889 89
all 11890
imp 11891 89
+ 9841 11886
= 17 11893
imp 11894 89
all 11895
imp 11896 89
imp 11897 89
imp 11892 11898
imp 11899 89
imp 11900 89
imp 9833 11901
imp 11902 89
imp 11903 89
imp 254 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11885 11912
spec 984 762 3306
spec 11913 112 11914
mp 11861 11915 3306
mp 11036 11837 11916
= 737 1578
imp 11918 89
all 11919
imp 11920 89
+ 1583 112
= 17 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11921 11927
imp 11928 89
imp 11929 89
imp 1575 11930
imp 11931 89
imp 11932 89
imp 254 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
* 1576 112
s 11942
+ 11943 1
= 11944 1760
imp 11945 89
all 11946
imp 11947 89
+ 1765 11942
= 17 11949
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11948 11954
imp 11955 89
imp 11956 89
imp 1757 11957
imp 11958 89
imp 11959 89
imp 254 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 11941 11968
spec 984 591 3306
spec 11969 17 11970
mp 1896 11971 3306
mp 11009 11917 11972
mp 1065 11973 3306
subst 10982 10552 10548 11974 10978
subst 10550 10552 10544 10981 11975
* 1143 1
= 10546 11977
= 10087 762
imp 4020 11110
imp 4051 11146
imp 11981 89
imp 11982 89
imp 3237 11983
imp 11984 89
imp 11985 89
imp 4027 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 4025 12000
imp 12001 89
imp 11980 12002
imp 12003 89
imp 4344 11213
imp 4376 11260
imp 12006 89
imp 12007 89
imp 3681 12008
imp 12009 89
imp 12010 89
imp 4352 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 4350 12025
imp 12026 89
imp 12005 12027
imp 12028 89
= 11746 795
= 1197 1259
imp 12031 89
all 12032
imp 12033 89
+ 1264 591
= 17 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12034 12040
imp 12041 89
imp 12042 89
imp 1255 12043
imp 12044 89
imp 12045 89
imp 254 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
* 328 591
= 12055 127
imp 10466 12056
imp 11861 12057
imp 12054 12058
imp 12030 12059
imp 12029 12060
imp 4551 11337
imp 4583 11409
imp 12063 89
imp 12064 89
imp 4463 12065
imp 12066 89
imp 12067 89
imp 4559 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
imp 12079 89
all 12080
imp 12081 89
imp 4557 12082
imp 12083 89
imp 12062 12084
imp 12085 89
+ 795 584
= 12087 994
= 3031 1222
imp 12089 89
all 12090
imp 12091 89
+ 1227 762
= 17 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12092 12098
imp 12099 89
imp 12100 89
imp 1218 12101
imp 12102 89
imp 12103 89
imp 254 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
= 1285 274
imp 11324 12113
imp 1284 12114
imp 12112 12115
imp 12088 12116
imp 12086 12117
all 12118
imp 4792 11448
imp 4824 11521
imp 12121 89
imp 12122 89
imp 4706 12123
imp 12124 89
imp 12125 89
imp 4800 12126
imp 12127 89
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 4798 12140
imp 12141 89
imp 12120 12142
imp 12143 89
+ 994 591
= 12145 1135
imp 9478 11076
imp 3103 12147
imp 3079 12148
imp 12146 12149
imp 12144 12150
all 12151
all 12152
= 994 0
imp 8247 12154
* 59 1248
= 12156 17
imp 12157 89
imp 1099 12158
imp 12159 89
imp 12160 89
imp 8279 12161
imp 12162 89
imp 12163 89
imp 4911 12164
imp 12165 89
imp 12166 89
imp 8255 12167
imp 12168 89
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 8253 12181
imp 12182 89
imp 12155 12183
imp 12184 89
imp 1099 11142
imp 4051 12186
imp 3237 12187
imp 4027 12188
imp 12185 12189
all 12190
all 12191
all 12192
= 8320 1219
imp 12194 89
all 12195
imp 12196 89
imp 12197 1202
+ 1219 1
= 12199 1248
imp 12200 89
all 12201
imp 12202 89
+ 3044 112
= 12204 3202
= 634 4886
imp 12206 89
all 12207
imp 12208 89
+ 4891 127
= 17 12210
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
imp 12209 12215
imp 12216 89
imp 12217 89
imp 4883 12218
imp 12219 89
imp 12220 89
imp 254 12221
imp 12222 89
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 12229 1290
imp 12230 89
imp 12231 89
imp 8366 12232
imp 12233 89
imp 12234 89
imp 12205 12235
imp 12236 89
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12203 12249
imp 12250 89
imp 12198 12251
imp 12252 89
imp 4376 1543
imp 3681 12254
imp 4352 12255
imp 12253 12256
all 12257
all 12258
all 12259
all 12260
+ 3210 1
= 12262 584
imp 12263 89
all 12264
imp 12265 89
imp 12266 1202
= 1204 1211
imp 12268 89
all 12269
imp 12270 89
= 1209 3646
= 169 11669
imp 12273 89
all 12274
imp 12275 89
imp 12276 924
all 12277
all 12278
* 11456 5
s 12280
= 1002 12281
imp 12282 89
all 12283
imp 12284 89
* 1 12281
+ 12286 274
= 17 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
imp 12294 89
imp 12279 12295
imp 12296 89
imp 12297 89
imp 254 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 1293
imp 12307 89
imp 12308 89
imp 12272 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
imp 12320 89
all 12321
imp 12322 89
imp 12271 12323
imp 12324 89
imp 12267 12325
imp 12326 89
= 1133 1248
imp 4463 1544
imp 12328 12329
imp 12327 12330
all 12331
all 12332
all 12333
all 12334
all 12335
spec 1553 762 3306
spec 12336 591 12337
spec 12261 584 12338
spec 12193 127 12339
spec 12153 112 12340
spec 12119 17 12341
spec 12061 5 12342
mp 12004 12343 3306
mp 11979 12344 3306
mp 11861 12345 3306
mp 1896 12346 3306
mp 1065 12347 3306
refl 10543
law 12349
subst 11978 10542 112 12348 12350
subst 10547 10548 10544 11976 12351
* 5 5651
* 17 10566
* 5 12354
+ 12353 12355
= 1 10546
* 10761 12353
+ 51 795
* 17 5747
* 12359 12360
= 12361 1
* 51 12353
* 762 12353
+ 12363 12364
* 51 12360
* 795 12360
+ 12366 12367
= 12368 1
+ 12353 12364
+ 12360 12367
+ 12360 1
= 12371 12372
= 12367 1
* 762 5651
* 5 12375
* 795 5747
* 17 12377
= 12378 70
= 12377 1
* 17 10841
* 795 591
* 112 12382
= 12383 328
* 795 1
* 1 795
= 12385 12386
spec 66 762 3306
spec 12387 584 12388
refl 12381
law 12390
subst 12384 10841 10566 12389 12391
* 10671 584
* 112 795
* 12394 1
* 112 12385
= 12395 12396
spec 8477 762 8478
spec 12397 584 12398
* 10678 584
* 795 112
* 12401 591
= 12402 5654
spec 12387 17 12388
refl 12400
law 12405
subst 12403 10678 10671 12404 12406
= 1 12402
* 12401 1
* 795 328
= 12409 12410
* 994 5
* 12412 1
* 994 59
= 12413 12414
all 12415
spec 86 762 3306
spec 12416 17 12417
spec 12411 584 12418
subst 12408 12400 12375 12419 12406
subst 12380 12400 12393 12407 12420
subst 12380 12393 12381 12399 12421
subst 12380 12381 12354 12392 12422
refl 12376
law 12424
subst 12379 12375 12354 12423 12425
* 2618 5651
* 17 795
* 12428 1
* 17 12385
= 12429 12430
spec 8457 762 8458
spec 12431 5651 12432
* 5402 5651
* 795 17
* 12435 5747
* 1 5747
= 12436 12437
spec 12387 5 12388
refl 12434
law 12440
subst 12438 5402 2618 12439 12441
= 1 12436
* 12435 1
* 795 70
= 12444 12445
spec 12416 5 12417
spec 12446 5651 12447
subst 12443 12434 12364 12448 12441
subst 12374 12434 12427 12442 12449
subst 12374 12427 12376 12433 12450
subst 12374 12376 12355 12426 12451
refl 12370
law 12453
subst 12373 12364 12355 12452 12454
+ 1 12367
= 12368 12456
spec 56 12353 3306
refl 12365
law 12459
subst 12457 12363 12353 12458 12460
subst 12369 12370 12356 12455 12461
* 12359 1
+ 55 12385
= 12463 12464
spec 6347 762 6348
spec 12465 12353 12466
subst 12362 12365 12356 12462 12467
* 10761 10542
* 12359 10545
= 12470 12463
= 10545 1
* 3968 584
spec 8453 584 8459
= 10545 5654
refl 10542
law 12476
subst 12475 69 3968 8466 12477
subst 12472 12473 12353 12474 12478
refl 12469
law 12480
subst 12471 10542 12353 12479 12481
* 1 10545
= 10546 12483
= 1143 1
+ 1 795
= 4346 12486
spec 15 762 3306
spec 12487 51 12488
= 1 2422
= 2422 1
+ 795 0
s 12492
= 12493 193
add0 762
law 12495
refl 10794
law 12497
subst 12494 10793 762 12496 12498
addS 762 0
law 12500
subst 12491 10794 1003 12499 12501
refl 2382
law 12503
subst 12490 2382 1003 12502 12504
subst 12485 2382 10761 12489 12505
subst 12484 1003 10761 12506 12350
subst 10547 12469 12358 12482 12507
subst 10547 12358 12356 12468 12508
subst 12357 10543 12356 12509 12350
* 10567 3968
* 591 795
+ 591 12512
* 12513 3979
= 12514 1
* 584 3968
* 10566 3968
+ 12516 12517
* 591 3979
* 12512 3979
+ 12519 12520
= 12521 1
+ 12353 12517
+ 12360 12520
= 12524 12372
= 12520 1
* 5 10671
* 584 12527
* 17 12394
* 591 12529
= 12530 1
* 584 10671
* 5 12532
* 591 12394
* 17 12534
= 12535 70
= 12534 1
* 5651 762
spec 9196 762 9197
* 5126 762
* 5090 795
= 12541 12386
refl 12540
law 12543
subst 12542 5126 5651 5657 12544
= 1 12541
* 5090 1
* 591 328
= 12547 12548
* 5402 1
* 762 59
= 12550 12551
all 12552
spec 86 584 3306
spec 12553 17 12554
spec 12549 762 12555
subst 12546 12540 12532 12556 12544
subst 12537 12540 12538 12545 12557
subst 12537 12538 12354 12539 12558
refl 12533
law 12560
subst 12536 12532 12354 12559 12561
* 2570 10671
* 10584 1
* 17 5653
= 12564 12565
spec 8457 584 8458
spec 12566 10671 12567
* 8517 10671
* 10658 12394
* 1 12394
= 12570 12571
spec 5655 5 5656
refl 12569
law 12574
subst 12572 8517 2570 12573 12575
= 1 12570
* 10658 1
* 591 70
= 12578 12579
spec 12553 5 12554
spec 12580 10671 12581
subst 12577 12569 12528 12582 12575
subst 12531 12569 12563 12576 12583
subst 12531 12563 12533 12568 12584
subst 12531 12533 12355 12562 12585
* 762 3968
* 584 12587
* 795 3979
* 591 12589
= 12590 5653
= 12589 1
* 5 10678
* 17 12401
= 12594 70
refl 12593
law 12596
subst 12595 10678 10671 12404 12597
* 2618 17
spec 12431 17 12432
* 5402 17
* 12435 112
= 12602 2648
refl 12601
law 12604
subst 12603 5402 2618 12439 12605
= 1 12602
spec 12446 17 12447
subst 12607 12601 12587 12608 12605
subst 12592 12601 12599 12606 12609
subst 12592 12599 12593 12600 12610
subst 12592 12593 12527 12598 12611
refl 12588
law 12613
subst 12591 12587 12527 12612 12614
* 12512 1
* 591 12385
= 12616 12617
spec 12553 762 12554
spec 12618 3968 12619
subst 12526 12588 12528 12615 12620
subst 12526 12528 12355 12586 12621
refl 12523
law 12623
subst 12525 12517 12355 12622 12624
+ 1 12520
= 12521 12626
= 12519 1
* 5 5126
* 17 5090
= 12630 70
refl 12629
law 12632
subst 12631 5126 5651 5657 12633
* 2570 17
spec 12566 17 12567
* 8517 17
* 10658 112
= 12638 2648
refl 12637
law 12640
subst 12639 8517 2570 12573 12641
= 1 12638
spec 12580 17 12581
subst 12643 12637 12516 12644 12641
subst 12628 12637 12635 12642 12645
subst 12628 12635 12629 12636 12646
subst 12628 12629 12353 12634 12647
refl 12518
law 12649
subst 12627 12516 12353 12648 12650
subst 12522 12523 12356 12625 12651
* 12513 1
+ 5653 12616
= 12653 12654
* 4778 1
+ 10663 59
= 12656 12657
all 12658
spec 80 584 3306
spec 12659 10566 12660
spec 12655 3968 12661
subst 12515 12518 12356 12652 12662
* 10567 69
* 12513 421
= 12665 12653
refl 12664
law 12667
subst 12666 69 3968 8466 12668
= 10540 10757
= 10521 1
* 10761 584
* 12359 591
= 12673 1
* 51 584
+ 12675 10841
* 51 591
+ 12677 12382
= 12678 1
+ 584 10841
+ 591 12382
= 12681 3037
refl 12680
law 12683
subst 12682 10841 10566 12389 12684
+ 1 12382
= 12678 12686
spec 56 584 3306
refl 12676
law 12689
subst 12687 12675 584 12688 12690
subst 12679 12680 10567 12685 12691
spec 12465 584 12466
subst 12674 12676 10567 12692 12693
= 10521 5654
refl 10515
law 12696
subst 12695 1003 10761 12506 12697
subst 12671 12672 10567 12694 12698
* 10515 69
refl 12700
law 12701
subst 12670 10515 10567 12699 12702
subst 10541 12664 12511 12669 12703
subst 10541 12511 12356 12663 12704
subst 10541 12356 10543 12510 12705
subst 10541 10543 10544 12352 12706
subst 10539 69 193 3306 12707
mp 10520 10536 12708
mp 10517 3306 12709
intro 12710
gen 12711
mp 10481 10514 12712
intro 12713
dne 12714
mp 10478 3306 12715
intro 12716
gen 12717
mp 10474 10475 12718
intro 12719
dne 12720
mp 10472 3306 12721
intro 12722
gen 12723
mp 10468 10469 12724
intro 12725
dne 12726
mp 10470 3306 12727
intro 12728
gen 12729
mp 10468 10469 12730
intro 12731
dne 12732
mp 10455 3306 12733
intro 12734
gen 12735
mp 1869 10454 12736
intro 12737
dne 12738
mp 2290 3306 12739
intro 12740
= 643 2364
imp 2191 191
imp 1560 12743
= 2719 17
imp 12745 89
all 12746
imp 12747 89
imp 12748 191
= 25 584
imp 12750 89
all 12751
imp 12752 89
= 1133 795
imp 2754 1835
imp 12755 89
imp 12756 89
imp 12754 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12753 12771
imp 12772 89
imp 12749 12773
imp 12774 89
imp 12775 191
imp 12748 12776
all 12777
spec 1860 112 3306
spec 12778 17 12779
spec 12744 5 12780
mp 1865 12781 3306
mp 1944 12782 3306
subst 5946 5 0 12783 5954
* 633 0
* 1 373
= 12785 12786
imp 1748 191
imp 1785 1721
imp 12789 89
imp 12790 89
imp 1750 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 639 12805
imp 12806 89
imp 12788 12807
imp 12808 89
imp 12809 191
imp 1748 12810
= 9816 17
imp 12812 89
all 12813
imp 12814 89
imp 12815 191
= 25 861
imp 12817 89
all 12818
imp 12819 89
= 1133 1143
imp 9861 1835
imp 12822 89
imp 12823 89
imp 12821 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12820 12838
imp 12839 89
imp 12816 12840
imp 12841 89
imp 12842 191
imp 12815 12843
all 12844
spec 1860 373 3306
spec 12845 168 12846
spec 12811 1 12847
= 1744 6
imp 12849 89
all 12850
imp 12851 89
imp 10445 12852
spec 175 373 3306
spec 12853 17 12854
mp 1865 12855 3306
mp 2077 12848 12856
mp 2287 12857 3306
subst 5434 1 0 12858 5455
= 12785 1
* 0 168
= 1 10418
= 10418 1
+ 51 17
* 0 12864
spec 49 12864 3306
= 10418 48
= 373 1
+ 17 51
spec 10313 51 10314
= 1 6354
= 6354 1
+ 17 0
s 12873
= 6363 193
add0 17
law 12876
refl 12874
law 12878
subst 12875 12873 17 12877 12879
addS 17 0
law 12881
subst 12872 12874 168 12880 12882
refl 12869
law 12884
subst 12871 12869 168 12883 12885
subst 12868 12869 12864 12870 12886
refl 12861
law 12888
subst 12867 168 12864 12887 12889
subst 12863 12865 0 12866 12890
subst 12862 12861 0 12891 12889
* 6318 0
mul0 6318
law 12894
* 1 0
= 12785 12896
* 373 0
refl 12898
law 12899
subst 12897 373 6318 6378 12900
subst 12860 12893 0 12895 12901
subst 12860 0 12861 12892 12902
subst 12787 0 1 12859 12903
subst 12742 0 5 12784 12904
mp 2290 3306 12905
intro 12906
mp 10441 12741 12907
intro 12908
dne 12909
intro 12910
intro 12911
gen 12912
gen 12913
gen 12914
gen 12915
mp 2296 10440 12916
intro 12917
= 64 8134
= 2719 1005
imp 12920 89
all 12921
imp 12922 89
+ 1010 584
= 17 12924
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 12923 12929
imp 12930 89
imp 12931 89
imp 1001 12932
imp 12933 89
imp 12934 89
imp 254 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 11324 6492
imp 1170 12944
imp 9478 104
imp 1638 12946
all 12947
spec 1541 274 3306
spec 12948 5 12949
spec 12945 112 12950
mp 1194 12951 3306
mp 12943 12952 3306
subst 5946 5 112 12953 5954
= 6179 8134
imp 1201 2297
imp 1284 2304
imp 12957 89
imp 12958 89
imp 1247 12959
imp 12960 89
imp 12961 89
imp 1210 12962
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
imp 1208 12976
imp 12977 89
imp 12956 12978
imp 12979 89
imp 3127 104
imp 8178 12981
imp 4020 1561
imp 4051 1644
imp 12984 89
imp 12985 89
imp 3237 12986
imp 12987 89
imp 12988 89
imp 4027 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
imp 4025 13003
imp 13004 89
imp 12983 13005
imp 13006 89
imp 4075 104
imp 13007 13008
all 13009
imp 5014 1561
imp 3681 1923
imp 13012 89
imp 13013 89
imp 5020 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
all 13026
imp 13027 89
imp 5019 13028
imp 13029 89
imp 13011 13030
imp 13031 89
imp 5041 104
imp 13032 13033
all 13034
all 13035
spec 1974 584 3306
spec 13036 274 13037
spec 13010 1 13038
spec 12982 17 13039
mp 2244 13040 3306
mp 12980 13041 3306
subst 5434 1 17 13042 5455
refl 421
law 13044
subst 12955 17 1 13043 13045
subst 12919 112 5 12954 13046
subst 6597 59 421 13047 3306
intro 13048
mp 2245 3306 3306
intro 13050
intro 13051
mp 2247 3306 13052
intro 13053
dne 13054
mp 2245 13049 13055
intro 13056
mp 2244 3306 3306
intro 13058
intro 13059
mp 2247 3306 13060
intro 13061
dne 13062
mp 2244 13057 13063
intro 13064
mp 2248 3306 3306
intro 13066
intro 13067
mp 2250 3306 13068
intro 13069
dne 13070
mp 2248 13065 13071
intro 13072
mp 1194 3306 3306
intro 13074
intro 13075
mp 2250 3306 13076
intro 13077
dne 13078
mp 1194 13073 13079
intro 13080
mp 2251 13081 3306
mp 8062 3306 13082
intro 13083
gen 13084
mp 2253 3306 13085
intro 13086
dne 13087
mp 8027 3306 13088
intro 13089
gen 13090
mp 2256 3306 13091
intro 13092
dne 13093
intro 13094
intro 13095
intro 13096
gen 13097
gen 13098
gen 13099
gen 13100
gen 13101
mp 2265 12918 13102
intro 13103
imp 362 354
spec 206 5 3306
spec 13105 1 13106
mp 200 13107 3306
imp 1870 444
imp 132 191
imp 13110 89
imp 13109 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
spec 13114 1 3306
intro 3306
mp 2210 3306 13118
mp 117 3306 3306
intro 13120
dne 13121
intro 13122
mp 2211 13119 13123
intro 13124
mp 2214 13117 13125
intro 13126
mp 13116 3306 13127
intro 13128
gen 13129
mp 203 13108 13130
intro 13131
dne 13132
mp 2217 3306 13133
intro 13134
= 5504 5
imp 204 13136
imp 108 990
imp 13138 89
imp 13137 13139
imp 13140 89
spec 2215 0 3306
= 5506 1
spec 214 1 3306
spec 213 5 13144
mp 204 13145 3306
mp 108 13146 3306
subst 13143 1 5 13147 5510
intro 13148
mp 13137 3306 13149
intro 3323
mp 13138 13150 13151
intro 13152
mp 13141 13142 13153
intro 13154
mp 2217 3306 13155
intro 13156
mp 200 13135 13157
intro 13158
dne 13159
gen 13160
gen 13161
mp 2219 13104 13162
intro 13163
spec 988 1 3306
imp 2802 2193
imp 13166 89
imp 13167 89
imp 1065 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 1969 89
all 13180
= 1002 17
imp 13182 89
all 13183
imp 13184 89
imp 13185 191
= 25 274
imp 13187 89
all 13188
imp 13189 89
= 1133 762
imp 1603 1835
imp 13192 89
imp 13193 89
imp 13191 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 13190 13208
imp 13209 89
imp 13186 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
spec 2141 17 3306
spec 13215 5 13216
imp 2513 89
all 13218
imp 13219 89
= 421 59
imp 13221 89
imp 2802 13222
imp 13223 89
imp 13224 89
imp 1065 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
all 13231
imp 13232 89
spec 13218 59 3306
= 1002 1074
imp 13235 89
all 13236
imp 13237 89
+ 1079 274
= 17 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13238 13244
imp 13245 89
imp 13246 89
imp 1072 13247
imp 13248 89
imp 13249 89
imp 254 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
= 69 70
imp 13259 89
imp 2191 13260
imp 13261 89
imp 13262 89
imp 13258 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
spec 13231 5 3306
= 59 59
imp 13270 89
imp 1969 13271
imp 13272 89
imp 13273 89
imp 1537 13274
imp 13275 89
spec 13266 1 3306
mp 1537 3306 3306
mp 1969 3306 3306
mp 13270 13279 10510
intro 13280
mp 13273 13278 13281
intro 13282
mp 13276 13277 13283
intro 13284
mp 13268 13269 13285
intro 13286
mp 13233 13234 13287
intro 13288
mp 13220 3306 13289
intro 13290
gen 13291
mp 13181 13217 13292
intro 13293
dne 13294
mp 13179 3306 13295
intro 13296
gen 13297
mp 987 13165 13298
intro 13299
dne 13300
gen 13301
gen 13302
mp 2209 13164 13303
intro 13304
+ 3372 1
= 13306 17
imp 13307 89
all 13308
imp 13309 89
imp 13310 191
= 25 373
imp 13312 89
all 13313
imp 13314 89
= 1133 861
= 1002 2023
imp 13317 89
all 13318
imp 13319 89
+ 2028 274
= 17 13321
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 13320 13326
imp 13327 89
imp 13328 89
imp 2020 13329
imp 13330 89
imp 13331 89
imp 254 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
imp 13337 89
all 13338
imp 13339 89
imp 13340 1835
imp 13341 89
imp 13342 89
imp 13316 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13315 13357
imp 13358 89
imp 13311 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
all 13364
imp 2141 13365
all 13366
imp 319 191
= 25 0
imp 13369 89
all 13370
imp 13371 89
= 1133 0
= 1002 241
imp 13374 89
all 13375
imp 13376 89
+ 246 274
= 17 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
imp 13385 89
imp 927 13386
imp 13387 89
imp 13388 89
imp 254 13389
imp 13390 89
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
all 13395
imp 13396 89
imp 13397 1835
imp 13398 89
imp 13399 89
imp 13373 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13372 13414
imp 13415 89
imp 13368 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
all 13421
ind 2141
imp 235 990
imp 216 89
all 13425
imp 13426 89
= 992 0
imp 13397 1108
imp 13429 89
imp 13430 89
imp 13428 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13427 13445
imp 13446 89
imp 13424 13447
imp 13448 89
spec 13419 0 3306
imp 235 13449
spec 1131 0 3306
spec 13451 1 13452
spec 3316 1 3317
spec 97 1 3306
mp 97 13454 13455
subst 191 0 1 3306 3323
mp 191 3306 13457
intro 13458
mp 3314 13456 13459
mp 235 13453 13460
mp 13449 13450 13461
intro 13462
mp 13421 3306 13463
intro 13464
imp 235 1331
imp 13397 1980
imp 13467 89
imp 13468 89
imp 13428 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 13427 13483
imp 13484 89
imp 13466 13485
imp 13486 89
spec 13419 51 3306
subst 5434 1 0 3306 5455
spec 1412 0 3306
subst 13487 0 1 13489 13490
mp 13487 13488 13491
intro 13492
mp 13421 3306 13493
intro 13494
mp 192 13465 13495
intro 13496
dne 13497
gen 13498
mp 13422 13423 13499
spec 198 1 3306
mp 192 13501 3306
= 2073 112
imp 13503 89
all 13504
imp 13505 89
imp 13506 191
= 113 633
imp 13508 89
all 13509
imp 13510 89
= 1871 1038
imp 2107 1948
imp 13513 89
imp 13514 89
imp 13512 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13511 13529
imp 13530 89
imp 13507 13531
imp 13532 89
imp 13533 89
all 13534
imp 13535 89
imp 7356 191
= 25 127
imp 13538 89
all 13539
imp 13540 89
= 1133 591
imp 1896 1835
imp 13543 89
imp 13544 89
imp 13542 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
all 13557
imp 13558 89
imp 13541 13559
imp 13560 89
imp 13537 13561
imp 13562 89
imp 13563 89
all 13564
spec 13215 1 3306
= 1744 127
imp 13567 89
all 13568
imp 13569 89
imp 13570 191
= 128 635
imp 13572 89
all 13573
imp 13574 89
= 1567 1003
imp 1785 2170
imp 13577 89
imp 13578 89
imp 13576 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
imp 13575 13593
imp 13594 89
imp 13571 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
= 1002 373
imp 13601 89
all 13602
imp 13603 89
imp 13604 191
= 737 274
imp 13606 89
all 13607
imp 13608 89
= 2012 762
imp 1603 2051
imp 13611 89
imp 13612 89
imp 13610 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13609 13627
imp 13628 89
imp 13605 13629
imp 13630 89
imp 13631 89
all 13632
imp 12775 89
all 13634
imp 13635 89
spec 13636 6 3306
= 9816 274
imp 13638 89
all 13639
imp 13640 89
imp 13641 191
= 2355 861
imp 13643 89
all 13644
imp 13645 89
= 2729 1143
imp 9861 2781
imp 13648 89
imp 13649 89
imp 13647 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
imp 13646 13664
imp 13665 89
imp 13642 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13570 216
imp 1638 1792
imp 13673 89
imp 13674 89
imp 1785 13675
imp 13676 89
imp 13677 89
imp 13576 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 13575 13692
imp 13693 89
imp 13672 13694
imp 13695 89
spec 13669 8 3306
= 9816 5
imp 13698 89
all 13699
imp 13700 89
imp 13701 9758
= 8 861
imp 13703 89
all 13704
imp 13705 89
= 992 1143
imp 1065 9766
imp 13708 89
imp 13709 89
imp 9861 13710
imp 13711 89
imp 13712 89
imp 13707 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13706 13727
imp 13728 89
imp 13702 13729
imp 13730 89
subst 5649 112 168 3306 5831
= 1002 112
imp 13733 89
all 13734
imp 13735 89
imp 13736 1561
= 113 274
imp 13738 89
all 13739
imp 13740 89
= 1871 762
imp 1603 1923
imp 13743 89
imp 13744 89
imp 13742 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 13741 13759
imp 13760 89
imp 13737 13761
imp 13762 89
imp 7964 2297
imp 2754 2307
imp 13765 89
imp 13766 89
imp 7970 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 7969 13781
imp 13782 89
imp 13764 13783
imp 13784 89
= 2719 633
imp 13786 89
all 13787
imp 13788 89
imp 13789 191
= 634 584
imp 13791 89
all 13792
imp 13793 89
= 1678 795
imp 2754 1721
imp 13796 89
imp 13797 89
imp 13795 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 13794 13812
imp 13813 89
imp 13790 13814
imp 13815 89
= 9816 633
imp 13817 89
all 13818
imp 13819 89
imp 13820 13369
= 634 861
imp 13822 89
all 13823
imp 13824 89
= 1678 1143
* 59 6013
= 13827 17
imp 13828 89
imp 1099 13829
imp 13830 89
imp 13831 89
imp 1714 13832
imp 13833 89
imp 13834 89
imp 9861 13835
imp 13836 89
imp 13837 89
imp 13826 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13825 13852
imp 13853 89
imp 13821 13854
imp 13855 89
imp 13816 13856
imp 13785 13857
= 1197 274
imp 13859 89
all 13860
imp 13861 89
imp 13862 1561
= 2355 591
imp 13864 89
all 13865
imp 13866 89
= 2729 994
imp 2778 1644
imp 13869 89
imp 13870 89
imp 1247 13871
imp 13872 89
imp 13873 89
imp 13868 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13867 13888
imp 13889 89
imp 13863 13890
imp 13891 89
= 1197 635
imp 13893 89
all 13894
imp 13895 89
imp 13896 191
= 1002 591
imp 13898 89
all 13899
imp 13900 89
= 2896 994
imp 1247 2924
imp 13903 89
imp 13904 89
imp 13902 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
imp 13918 89
imp 13901 13919
imp 13920 89
imp 13897 13921
imp 13922 89
= 9912 635
imp 13924 89
all 13925
imp 13926 89
imp 13927 216
= 1002 1038
imp 13929 89
all 13930
imp 13931 89
= 2896 1611
imp 2921 1792
imp 13934 89
imp 13935 89
imp 9947 13936
imp 13937 89
imp 13938 89
imp 13933 13939
imp 13940 89
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
all 13951
imp 13952 89
imp 13932 13953
imp 13954 89
imp 13928 13955
imp 13956 89
imp 13923 13957
imp 13892 13958
all 13959
spec 10231 17 10232
spec 13960 5 13961
spec 13858 1 13962
mp 13763 13963 3306
mp 13631 13964 3306
subst 13731 168 112 13732 13965
mp 13696 13697 13966
intro 13967
mp 13671 3306 13968
intro 13969
gen 13970
mp 13633 13637 13971
intro 13972
dne 13973
mp 13600 3306 13974
intro 13975
gen 13976
mp 13565 13566 13977
intro 13978
dne 13979
mp 13536 3306 13980
intro 13981
gen 13982
mp 196 13502 13983
intro 13984
dne 13985
mp 13364 3306 13986
intro 13987
+ 278 1
= 13989 5
imp 13990 89
all 13991
imp 13992 89
imp 13993 1331
= 8 168
imp 13995 89
all 13996
imp 13997 89
= 992 635
imp 5664 924
all 14000
all 14001
= 1002 5670
imp 14003 89
all 14004
imp 14005 89
+ 5675 274
= 17 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
imp 14006 14012
imp 14013 89
imp 14014 89
imp 14002 14015
imp 14016 89
imp 14017 89
imp 254 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
all 14024
imp 14025 89
imp 14026 1980
imp 14027 89
imp 14028 89
imp 13999 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
all 14041
imp 14042 89
imp 13998 14043
imp 14044 89
imp 13994 14045
imp 14046 89
spec 13362 51 3306
= 13306 5
imp 14049 89
all 14050
imp 14051 89
imp 14052 1331
= 8 373
imp 14054 89
all 14055
imp 14056 89
= 992 861
imp 13340 1980
imp 14059 89
imp 14060 89
imp 14058 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
imp 14057 14075
imp 14076 89
imp 14053 14077
imp 14078 89
spec 1412 6 3306
subst 14079 0 1 13489 14080
mp 14047 14048 14081
intro 14082
mp 13364 3306 14083
intro 14084
mp 192 13988 14085
intro 14086
dne 14087
gen 14088
intro 14089
gen 14090
mp 13367 13500 14091
mp 2142 13305 14092
intro 14093
imp 7059 89
= 17 112
imp 14096 89
imp 7686 89
imp 14098 3565
imp 707 14099
spec 210 17 3306
spec 14100 112 14101
mp 1870 14102 10454
subst 7061 17 112 3306 7069
mp 7059 3306 14104
intro 14105
mp 14097 14103 14106
+ 633 5
= 14108 274
imp 14109 10119
+ 635 17
= 14111 584
imp 14112 10177
all 14113
= 6054 591
= 10023 1038
imp 14116 89
all 14117
imp 14118 89
imp 14119 216
= 1197 1003
imp 14121 89
all 14122
imp 14123 89
= 8556 1576
imp 8592 1792
imp 14126 89
imp 14127 89
imp 10053 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14124 14145
imp 14146 89
imp 14120 14147
imp 14148 89
imp 8616 14149
imp 8178 14150
imp 14115 14151
all 14152
all 14153
= 1555 762
imp 3893 1561
imp 3237 1647
imp 14157 89
imp 14158 89
imp 3899 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
all 14171
imp 14172 89
imp 3898 14173
imp 14174 89
imp 14156 14175
imp 14176 89
= 3191 633
imp 14178 89
all 14179
imp 14180 89
imp 14181 191
= 634 795
imp 14183 89
all 14184
imp 14185 89
= 1678 1256
imp 3237 1721
imp 14188 89
imp 14189 89
imp 14187 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
all 14202
imp 14203 89
imp 14186 14204
imp 14205 89
imp 14182 14206
imp 14207 89
= 11039 633
imp 14209 89
all 14210
imp 14211 89
imp 14212 216
= 634 1143
imp 14214 89
all 14215
imp 14216 89
= 1678 1257
imp 11074 1795
imp 14219 89
imp 14220 89
imp 14218 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14217 14235
imp 14236 89
imp 14213 14237
imp 14238 89
imp 14208 14239
imp 14177 14240
imp 14155 14241
all 14242
all 14243
all 14244
spec 1823 127 3306
spec 14245 112 14246
spec 14154 1 14247
spec 14114 17 14248
spec 14110 5 14249
mp 2008 14250 3306
mp 2328 14251 3306
mp 2353 14252 3306
mp 9790 3306 14253
intro 14254
gen 14255
mp 2010 14107 14256
intro 14257
dne 14258
mp 2131 3306 14259
intro 14260
= 1 18
= 13 51
= 737 112
imp 14264 89
all 14265
imp 14266 89
imp 14267 1331
= 1871 584
imp 1920 1388
imp 14270 89
imp 14271 89
imp 1170 14272
imp 14273 89
imp 14274 89
imp 14269 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 5187 14289
imp 14290 89
imp 14268 14291
imp 14292 89
imp 14267 1561
imp 1170 1923
imp 14295 89
imp 14296 89
imp 14269 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
all 14309
imp 14310 89
imp 5187 14311
imp 14312 89
imp 14294 14313
imp 14314 89
= 634 127
imp 14316 89
all 14317
imp 14318 89
imp 14319 2297
= 128 127
imp 14321 89
all 14322
imp 14323 89
= 1567 591
imp 1896 2307
imp 14326 89
imp 14327 89
imp 14325 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14324 14342
imp 14343 89
imp 14320 14344
imp 14345 89
imp 14319 191
imp 1896 2170
imp 14348 89
imp 14349 89
imp 14325 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14324 14364
imp 14365 89
imp 14347 14366
imp 14367 89
imp 14368 6492
imp 14346 14369
= 1002 274
imp 14371 89
all 14372
imp 14373 89
imp 14374 1561
= 2355 274
imp 14376 89
all 14377
imp 14378 89
= 2729 762
imp 1603 13871
imp 14381 89
imp 14382 89
imp 14380 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14379 14397
imp 14398 89
imp 14375 14399
imp 14400 89
imp 14374 191
imp 1603 2781
imp 14403 89
imp 14404 89
imp 14380 14405
imp 14406 89
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 14379 14419
imp 14420 89
imp 14402 14421
imp 14422 89
imp 14423 104
imp 14401 14424
all 14425
= 2719 112
imp 14427 89
all 14428
imp 14429 89
imp 14430 1561
= 113 584
imp 14432 89
all 14433
imp 14434 89
= 1871 795
imp 2754 1923
imp 14437 89
imp 14438 89
imp 14436 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
all 14451
imp 14452 89
imp 14435 14453
imp 14454 89
imp 14431 14455
imp 14456 89
imp 14430 191
imp 2754 1948
imp 14459 89
imp 14460 89
imp 14436 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
all 14473
imp 14474 89
imp 14435 14475
imp 14476 89
imp 14458 14477
imp 14478 89
imp 14479 104
imp 14457 14480
all 14481
all 14482
spec 1974 17 3306
spec 14483 17 14484
spec 14426 5 14485
spec 14370 51 14486
= 7 127
imp 14488 89
all 14489
imp 14490 89
imp 14491 2297
= 1567 127
imp 1358 2307
imp 14494 89
imp 14495 89
imp 14493 14496
imp 14497 89
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
all 14508
imp 14509 89
imp 707 14510
imp 14511 89
imp 14492 14512
imp 14513 89
subst 14514 112 17 3306 3306
mp 14315 14487 14515
spec 2001 17 3306
mp 14293 14516 14517
subst 5946 5 51 14518 5954
= 231 51
imp 1742 191
imp 1672 14521
spec 12778 168 12779
spec 14522 1 14523
= 7 633
imp 14525 89
all 14526
imp 14527 89
subst 5649 112 17 3306 5831
spec 92 168 3306
subst 14528 17 112 14529 14530
mp 2006 14524 14531
mp 2072 14532 3306
subst 5434 1 0 14533 5455
add0 51
law 14535
subst 14520 0 1 14534 14536
subst 14263 51 5 14519 14537
refl 8
law 14539
subst 14262 8 51 14538 14540
imp 14528 1331
= 1678 127
imp 1714 1388
imp 14544 89
imp 14545 89
imp 1358 14546
imp 14547 89
imp 14548 89
imp 14543 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
imp 3565 14563
imp 14564 89
imp 14542 14565
imp 14566 89
= 373 193
refl 168
law 14569
subst 14568 17 112 14529 14570
spec 2001 168 3306
subst 14567 168 373 14571 14572
subst 12809 51 8 14541 14573
mp 2131 3306 14574
intro 14575
mp 14095 14261 14576
intro 14577
dne 14578
mp 2131 3306 14579
intro 14580
= 13 0
= 2 0
= 113 373
imp 14584 89
all 14585
imp 14586 89
imp 707 10445
imp 1560 14588
imp 108 3993
imp 12748 14590
all 14591
spec 125 373 3306
spec 14592 17 14593
spec 14589 168 14594
mp 1865 14595 3306
spec 102 17 3306
mp 14587 14596 14597
mp 2006 14524 14598
mp 2072 14599 3306
subst 5434 1 0 14600 5455
add0 0
law 14602
subst 14583 0 1 14601 14603
subst 14582 0 5 12784 14604
subst 14262 8 0 14605 14540
= 1744 5
imp 14607 89
all 14608
imp 14609 89
imp 14610 990
= 8 635
imp 14612 89
all 14613
imp 14614 89
= 992 1003
imp 1785 1108
imp 14617 89
imp 14618 89
imp 14616 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14615 14633
imp 14634 89
imp 14611 14635
imp 14636 89
imp 14610 14637
spec 1131 373 3306
spec 14638 168 14639
mp 2077 14640 12856
subst 12809 0 8 14606 14641
mp 2131 3306 14642
intro 14643
mp 10441 14581 14644
intro 14645
dne 14646
intro 14647
intro 14648
gen 14649
gen 14650
gen 14651
gen 14652
mp 2137 14094 14653
intro 14654
= 169 17
imp 14656 89
all 14657
imp 14658 89
imp 14659 1331
= 1133 274
imp 1194 1388
imp 14662 89
imp 14663 89
imp 1030 14664
imp 14665 89
imp 14666 89
imp 14661 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 5177 14681
imp 14682 89
imp 14660 14683
imp 14684 89
* 52 51
= 14686 1
= 5506 5
= 12873 17
= 1383 5
imp 14690 14293
imp 1441 14691
imp 1537 14692
imp 1537 14693
imp 14689 14694
= 6362 112
imp 14319 1331
imp 1638 1388
imp 14698 89
imp 14699 89
imp 1896 14700
imp 14701 89
imp 14702 89
imp 14325 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
all 14715
imp 14716 89
imp 14324 14717
imp 14718 89
imp 14697 14719
imp 14720 89
imp 1384 14721
imp 1441 14722
imp 2166 14723
imp 13258 14724
imp 14696 14725
all 14726
= 6364 127
imp 14374 1331
imp 2778 1388
imp 14730 89
imp 14731 89
imp 1603 14732
imp 14733 89
imp 14734 89
imp 14380 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14379 14749
imp 14750 89
imp 14729 14751
imp 14752 89
imp 1384 14753
imp 1441 14754
imp 1065 14755
imp 1358 14756
imp 14728 14757
all 14758
all 14759
= 2719 584
imp 14761 89
all 14762
imp 14763 89
imp 14764 1331
= 1204 584
imp 14766 89
all 14767
imp 14768 89
= 1209 795
imp 1284 1388
imp 14771 89
imp 14772 89
imp 2754 14773
imp 14774 89
imp 14775 89
imp 14770 14776
imp 14777 89
imp 14778 89
all 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
all 14788
imp 14789 89
imp 14769 14790
imp 14791 89
imp 14765 14792
imp 14793 89
imp 1384 14794
imp 1099 14795
imp 1194 14796
imp 1030 14797
imp 14661 14798
all 14799
all 14800
all 14801
= 1197 591
imp 14803 89
all 14804
imp 14805 89
imp 14806 1202
= 3037 591
imp 14808 89
all 14809
imp 14810 89
= 3042 994
imp 3103 1290
imp 14813 89
imp 14814 89
imp 1247 14815
imp 14816 89
imp 14817 89
imp 14812 14818
imp 14819 89
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 14811 14832
imp 14833 89
imp 14807 14834
imp 14835 89
imp 1196 14836
imp 1099 14837
imp 1920 14838
imp 1170 14839
imp 14269 14840
all 14841
all 14842
all 14843
all 14844
imp 7922 1202
imp 3079 1293
imp 14847 89
imp 14848 89
imp 7928 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 7927 14863
imp 14864 89
imp 14846 14865
imp 14866 89
imp 1196 14867
imp 1099 14868
imp 1194 14869
imp 1896 14870
imp 13542 14871
all 14872
all 14873
all 14874
all 14875
all 14876
spec 1325 5 3306
spec 14877 5 14878
spec 14845 51 14879
spec 14802 0 14880
spec 14760 1 14881
spec 14727 1 14882
spec 14695 51 14883
add0 5
law 14885
mp 14688 14884 14886
mp 952 14887 3306
mp 952 14888 3306
mp 938 14889 3306
* 9148 51
= 14891 1
= 14891 52
refl 14686
law 14894
subst 14893 52 1 9152 14895
subst 14892 52 1 9152 14896
mp 14687 14890 14897
mp 14685 3306 14898
intro 14899
gen 14900
mp 987 13165 14901
intro 14902
dne 14903
gen 14904
mp 2002 14655 14905
intro 14906
= 127 112
= 274 127
= 584 274
* 584 193
* 274 193
= 14911 14912
* 591 193
= 14914 14911
= 591 584
imp 14915 14916
* 762 193
= 14918 221
= 762 5
imp 14919 14920
all 14921
spec 229 584 3306
spec 14922 274 14923
spec 14917 1 14924
= 5653 9185
* 591 421
= 14927 1
* 274 69
* 69 274
* 421 584
= 14931 1
* 584 421
= 1 14933
= 14933 1
= 14933 9185
refl 14929
law 14937
subst 14936 69 3968 8466 14938
subst 14935 10570 10556 10735 14939
subst 14934 14929 10556 14940 14938
= 14931 6968
refl 14930
law 14943
subst 14942 69 3968 8466 14944
subst 14932 10823 10556 10868 14945
subst 14932 10556 14929 14941 14946
= 1 14931
imp 4020 11044
imp 4051 11080
imp 14950 89
imp 14951 89
imp 3237 14952
imp 14953 89
imp 14954 89
imp 4027 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 4025 14969
imp 14970 89
imp 14949 14971
imp 14972 89
imp 4344 11110
imp 4376 11146
imp 14975 89
imp 14976 89
imp 3681 14977
imp 14978 89
imp 14979 89
imp 4352 14980
imp 14981 89
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
all 14992
imp 14993 89
imp 4350 14994
imp 14995 89
imp 14974 14996
imp 14997 89
* 328 584
= 14999 127
imp 10466 15000
imp 11861 15001
imp 12054 15002
imp 12030 15003
imp 14998 15004
imp 4551 11213
imp 4583 11260
imp 15007 89
imp 15008 89
imp 4463 15009
imp 15010 89
imp 15011 89
imp 4559 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 4557 15026
imp 15027 89
imp 15006 15028
imp 15029 89
= 8722 274
imp 11324 15031
imp 1284 15032
imp 12112 15033
imp 12088 15034
imp 15030 15035
all 15036
imp 4792 11337
imp 4824 11409
imp 15039 89
imp 15040 89
imp 4706 15041
imp 15042 89
imp 15043 89
imp 4800 15044
imp 15045 89
imp 15046 89
all 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 15055 89
all 15056
imp 15057 89
imp 4798 15058
imp 15059 89
imp 15038 15060
imp 15061 89
imp 3103 11436
imp 3079 15063
imp 12146 15064
imp 15062 15065
all 15066
all 15067
imp 8247 11448
imp 8279 11521
imp 15070 89
imp 15071 89
imp 4911 15072
imp 15073 89
imp 15074 89
imp 8255 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
all 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 8253 15089
imp 15090 89
imp 15069 15091
imp 15092 89
imp 4051 11546
imp 3237 15094
imp 4027 15095
imp 15093 15096
all 15097
all 15098
all 15099
spec 12261 274 12338
spec 15100 127 15101
spec 15068 112 15102
spec 15037 17 15103
spec 15005 5 15104
mp 14973 15105 3306
mp 11979 15106 3306
mp 11861 15107 3306
mp 1896 15108 3306
mp 1065 15109 3306
subst 14948 14930 112 15110 14944
subst 5650 14930 14929 14947 15111
subst 12472 112 14929 15112 12348
= 1 10545
subst 15114 10542 12353 12479 12477
= 14927 5653
* 584 69
refl 15117
law 15118
subst 15116 69 3968 8466 15119
subst 14928 12516 12353 12648 15120
subst 14928 12353 10542 15115 15121
subst 14928 10542 14929 15113 15122
subst 14926 69 193 3306 15123
mp 14913 14925 15124
mp 14910 3306 15125
intro 15126
gen 15127
mp 10481 10514 15128
intro 15129
dne 15130
mp 14909 3306 15131
intro 15132
gen 15133
mp 10474 10475 15134
intro 15135
dne 15136
mp 14908 3306 15137
intro 15138
gen 15139
mp 10468 10469 15140
intro 15141
dne 15142
mp 7059 3306 15143
intro 15144
gen 15145
mp 10468 10469 15146
intro 15147
dne 15148
mp 37 3306 15149
intro 15150
gen 15151
mp 1869 10454 15152
intro 15153
dne 15154
mp 104 3306 15155
intro 15156
spec 12744 1 12780
mp 1865 15158 3306
mp 1969 15159 3306
subst 5434 1 0 15160 5455
subst 6492 0 1 15161 12783
mp 104 3306 15162
intro 15163
mp 10441 15157 15164
intro 15165
dne 15166
intro 15167
intro 15168
gen 15169
gen 15170
gen 15171
gen 15172
mp 1975 14907 15173
intro 15174
mp 1832 3306 3306
intro 15176
intro 15177
mp 1855 3306 15178
intro 15179
dne 15180
mp 1831 15181 3306
intro 15182
intro 15183
gen 15184
gen 15185
gen 15186
mp 1861 15175 15187
intro 15188
imp 1468 235
all 15190
imp 1826 15191
all 15192
imp 1441 235
all 15194
ind 1826
spec 1443 1 3306
mp 1441 15197 3306
subst 5434 1 51 15198 5455
spec 314 0 3306
subst 235 51 1 15199 15200
intro 15201
gen 15202
mp 15195 15196 15203
imp 3402 2699
imp 15205 89
imp 15206 89
imp 254 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
= 5 378
imp 15216 89
imp 1099 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15215 15222
spec 1512 5 3306
spec 15223 1 15224
mp 1468 15225 3306
subst 5946 5 1503 3306 5954
= 231 373
imp 15228 89
all 15229
imp 15230 89
= 231 633
imp 15232 89
all 15233
imp 15234 89
= 231 640
imp 15236 89
all 15237
imp 15238 89
imp 235 15239
imp 15235 15240
spec 326 168 3306
spec 15241 1 15242
spec 314 17 3306
mp 15231 15243 15244
imp 1099 235
spec 15246 1 3306
mp 1502 15247 3306
mp 235 15245 15248
subst 235 1503 5 15227 15249
intro 15250
mp 1504 3306 3306
intro 15252
intro 15253
mp 1506 3306 15254
intro 15255
dne 15256
mp 1504 15251 15257
intro 15258
mp 1502 3306 3306
intro 15260
intro 15261
mp 1506 3306 15262
intro 15263
dne 15264
mp 1502 15259 15265
intro 15266
mp 1507 15267 3306
mp 319 3306 15268
intro 15269
gen 15270
mp 1509 15226 15271
intro 15272
dne 15273
intro 15274
gen 15275
intro 15276
gen 15277
mp 15193 15204 15278
mp 1827 15189 15279
intro 15280
imp 9820 9758
imp 2921 9766
imp 15283 89
imp 15284 89
imp 9861 15285
imp 15286 89
imp 15287 89
imp 9826 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
all 15294
imp 15295 89
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 9825 15302
imp 15303 89
imp 15282 15304
imp 15305 89
= 9566 0
imp 9916 15307
+ 591 584
* 59 15309
= 15310 17
imp 15311 89
imp 1099 15312
imp 15313 89
imp 15314 89
imp 9971 15315
imp 15316 89
imp 15317 89
imp 9947 15318
imp 15319 89
imp 15320 89
imp 9923 15321
imp 15322 89
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
all 15330
imp 15331 89
imp 15332 89
all 15333
imp 15334 89
imp 9921 15335
imp 15336 89
imp 15308 15337
imp 15338 89
imp 14119 13428
+ 762 591
* 59 15341
= 15342 17
imp 15343 89
imp 1099 15344
imp 15345 89
imp 15346 89
imp 8592 15347
imp 15348 89
imp 15349 89
imp 10053 15350
imp 15351 89
imp 15352 89
imp 14125 15353
imp 15354 89
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
all 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
imp 14124 15367
imp 15368 89
imp 15340 15369
imp 15370 89
* 635 1
* 1073 15372
* 15373 992
= 15374 6413
s 10548
+ 15376 1
= 15377 5670
imp 15378 89
all 15379
imp 15380 89
+ 5675 10548
= 17 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 15381 15387
imp 15388 89
imp 15389 89
imp 14002 15390
imp 15391 89
imp 15392 89
imp 254 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
s 10549
+ 15402 1
= 15403 2023
imp 15404 89
all 15405
imp 15406 89
+ 2028 10549
= 17 15408
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 15407 15413
imp 15414 89
imp 15415 89
imp 2020 15416
imp 15417 89
imp 15418 89
imp 254 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
+ 861 635
= 15428 1038
+ 1038 861
= 15430 1003
imp 2020 5735
imp 15432 89
imp 15433 89
imp 254 15434
imp 15435 89
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
* 6413 1
* 15443 1786
= 15444 10548
= 1786 0
imp 11043 15446
+ 795 762
* 59 15448
= 15449 17
imp 15450 89
imp 1099 15451
imp 15452 89
imp 15453 89
imp 8687 15454
imp 15455 89
imp 15456 89
imp 11074 15457
imp 15458 89
imp 15459 89
imp 11050 15460
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
all 15469
imp 15470 89
imp 15471 89
all 15472
imp 15473 89
imp 11049 15474
imp 15475 89
imp 15447 15476
imp 15477 89
imp 15445 15478
imp 15442 15479
imp 11009 15480
imp 11036 15481
imp 15431 15482
+ 1003 1038
= 15484 1143
imp 1686 5777
imp 15486 89
imp 15487 89
imp 254 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
= 9761 10549
= 9760 0
imp 11109 15498
+ 994 795
* 59 15500
= 15501 17
imp 15502 89
imp 1099 15503
imp 15504 89
imp 15505 89
imp 8797 15506
imp 15507 89
imp 15508 89
imp 11140 15509
imp 15510 89
imp 15511 89
imp 11116 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
imp 11115 15526
imp 15527 89
imp 15499 15528
imp 15529 89
imp 15497 15530
imp 15496 15531
imp 2921 15532
imp 11199 15533
imp 15485 15534
all 15535
+ 1143 1003
= 15537 1611
= 737 1760
imp 15539 89
all 15540
imp 15541 89
+ 1765 112
= 17 15543
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 15542 15548
imp 15549 89
imp 15550 89
imp 1757 15551
imp 15552 89
imp 15553 89
imp 254 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
= 15309 0
imp 11212 15563
+ 1135 994
* 59 15565
= 15566 17
imp 15567 89
imp 1099 15568
imp 15569 89
imp 15570 89
imp 8903 15571
imp 15572 89
imp 15573 89
imp 11254 15574
imp 15575 89
imp 15576 89
imp 11219 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 11218 15591
imp 15592 89
imp 15564 15593
imp 15594 89
imp 15311 15595
imp 15562 15596
imp 9971 15597
imp 9947 15598
imp 15538 15599
all 15600
all 15601
= 15341 0
imp 11336 15603
+ 1256 1135
* 59 15605
= 15606 17
imp 15607 89
imp 1099 15608
imp 15609 89
imp 15610 89
imp 11403 15611
imp 15612 89
imp 15613 89
imp 11379 15614
imp 15615 89
imp 15616 89
imp 11344 15617
imp 15618 89
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
imp 11342 15631
imp 15632 89
imp 15604 15633
imp 15634 89
imp 15343 15635
imp 1099 15636
imp 8592 15637
imp 10053 15638
imp 14125 15639
all 15640
all 15641
all 15642
imp 11447 1202
imp 11515 1290
imp 15645 89
imp 15646 89
imp 11491 15647
imp 15648 89
imp 15649 89
imp 11455 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 11453 15664
imp 15665 89
imp 15644 15666
imp 15667 89
imp 1196 15668
imp 1099 15669
imp 8687 15670
imp 11074 15671
imp 11050 15672
all 15673
all 15674
all 15675
all 15676
= 1133 1220
= 11554 584
imp 15679 89
all 15680
imp 15681 89
imp 15682 1202
= 1204 3052
imp 15684 89
all 15685
imp 15686 89
= 1209 4436
imp 11601 1293
imp 15689 89
imp 15690 89
imp 15688 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 15699 89
all 15700
imp 15701 89
imp 15702 89
all 15703
imp 15704 89
imp 15687 15705
imp 15706 89
imp 15683 15707
imp 15708 89
imp 1196 15709
imp 1099 15710
imp 1194 15711
imp 11140 15712
imp 15678 15713
all 15714
all 15715
all 15716
all 15717
all 15718
spec 1325 1038 3306
spec 15719 861 15720
spec 15677 992 15721
spec 15643 635 15722
spec 15602 6413 15723
spec 15536 1073 15724
spec 15483 15372 15725
= 15430 1
+ 861 274
s 15728
+ 1038 584
s 15730
= 15731 193
refl 15729
law 15733
subst 15732 15728 591 3306 15734
+ 274 584
+ 51 15736
+ 51 15737
= 1 15731
= 15731 1
+ 15737 51
+ 584 591
+ 51 15742
+ 15743 51
= 15744 1
+ 15736 51
+ 51 15746
+ 15742 51
+ 51 15748
= 15749 231
= 15748 1
+ 274 9050
+ 584 231
+ 51 1204
= 15753 15754
+ 591 8
+ 5 3037
= 15756 15757
all 15758
spec 34 274 3306
spec 15759 51 15760
spec 15755 584 15761
+ 274 2411
+ 584 8063
= 15764 1204
refl 15763
law 15766
subst 15765 2411 9050 9056 15767
+ 15742 1
+ 584 3037
= 15769 15770
+ 4537 1
= 15772 15756
all 15773
spec 23 274 3306
spec 15774 584 15775
spec 15771 51 15776
subst 15751 15763 15752 15768 15777
subst 15751 15752 15737 15762 15778
refl 15747
law 15780
subst 15750 15746 15737 15779 15781
+ 15743 1
+ 51 15769
= 15783 15784
spec 11824 15736 11825
spec 15785 51 15786
subst 15745 15747 15738 15782 15787
s 15737
= 1 15744
+ 15737 0
s 15791
+ 15743 0
s 15793
= 15794 193
add0 15737
law 15796
refl 15792
law 15798
subst 15795 15791 15737 15797 15799
addS 15737 0
law 15801
subst 15745 15792 15789 15800 15802
refl 15741
law 15804
subst 15790 15741 15789 15803 15805
= 15730 1
+ 9050 274
+ 9144 584
= 15809 1
+ 51 9760
+ 51 15309
= 15812 231
spec 9054 274 9055
refl 15811
law 15815
subst 15813 9760 15736 15814 15816
+ 9144 1
+ 51 3037
= 15818 15819
spec 11824 584 11825
spec 15820 274 15821
subst 15810 15811 15737 15817 15822
= 15730 5057
refl 15728
law 15825
subst 15824 861 9050 9072 15826
subst 15807 15808 15737 15823 15827
subst 15732 15728 15737 15828 15734
subst 15740 15789 15741 15806 15829
subst 15740 15741 15738 15788 15830
subst 15739 15729 15738 15831 15734
+ 9050 5055
+ 9144 9050
= 15834 1
+ 584 5055
+ 51 15836
+ 591 9050
+ 51 15838
= 15839 231
= 15838 1
+ 591 231
= 15842 15819
+ 762 8
+ 5 3954
= 15844 15845
all 15846
spec 34 584 3306
spec 15847 51 15848
spec 15843 274 15849
subst 15841 15811 15737 15817 15850
refl 15837
law 15852
subst 15840 15836 15737 15851 15853
spec 15820 5055 15821
subst 15835 15837 15738 15854 15855
+ 9050 635
+ 9144 861
= 15858 15818
refl 15857
law 15860
subst 15859 635 5055 5079 15861
+ 1 861
= 15430 15863
refl 15428
law 15865
subst 15864 861 9050 9072 15866
subst 15727 15857 15833 15862 15867
subst 15727 15833 15738 15856 15868
subst 15727 15738 15729 15832 15869
subst 15727 15729 1038 15735 15870
mp 15429 15726 15871
mp 11009 15872 11972
spec 9506 5 9507
mp 1920 15874 3306
mp 15427 15873 15875
* 1143 112
s 15877
+ 15878 1
= 15879 2023
imp 15880 89
all 15881
imp 15882 89
+ 2028 15877
= 17 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15883 15889
imp 15890 89
imp 15891 89
imp 2020 15892
imp 15893 89
imp 15894 89
imp 254 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 11324 15903
spec 984 274 3306
spec 15904 1 15905
mp 10466 15906 3306
mp 15401 15876 15907
* 6413 1073
* 15909 1786
= 15910 1
* 5 15372
* 15912 127
* 861 15913
* 1073 1
* 15915 112
* 635 15916
+ 15914 15917
* 17 1073
* 15919 274
* 1038 15920
* 10551 127
* 861 15922
+ 15921 15923
= 15924 1
+ 6403 7159
+ 8138 7517
= 15927 9569
= 1 762
= 1 15730
subst 15930 15728 591 3306 15826
refl 591
law 15932
subst 15929 591 15728 15931 15933
= 15927 1
+ 8151 5651
+ 17 15936
+ 17 15937
* 15729 17
* 15731 112
= 1 15940
= 15940 1
* 15738 17
+ 51 15743
* 15944 112
= 15945 1
* 15737 17
+ 6324 15947
* 15743 112
+ 7689 15949
= 15950 1
+ 17 15947
+ 112 15949
= 15953 113
= 15949 1
* 15736 17
+ 6324 15956
* 15742 112
+ 7689 15958
= 15959 1
+ 17 15956
+ 112 15958
= 15962 113
= 15958 1
+ 8506 5126
+ 10603 5090
= 15966 1
+ 8151 5126
+ 10578 5090
+ 10578 1
= 15969 15970
refl 15968
law 15972
subst 15971 5126 5651 5657 15973
= 15966 9235
refl 15965
law 15976
subst 15975 8506 8151 10609 15977
subst 15967 15968 15936 15974 15978
* 15742 1
+ 9185 5653
= 15980 15981
spec 10746 584 10747
spec 15982 17 15983
subst 15964 15965 15936 15979 15984
refl 15961
law 15986
subst 15963 15956 15936 15985 15987
+ 1 15958
= 15959 15989
refl 15957
law 15991
subst 15990 6324 17 9237 15992
subst 15960 15961 15937 15988 15993
* 15743 1
+ 55 15980
= 15995 15996
spec 6347 15736 6348
spec 15997 17 15998
subst 15955 15957 15937 15994 15999
refl 15952
law 16001
subst 15954 15947 15937 16000 16002
+ 1 15949
= 15950 16004
refl 15948
law 16006
subst 16005 6324 17 9237 16007
subst 15951 15952 15938 16003 16008
* 15944 1
+ 55 15995
= 16010 16011
spec 6347 15737 6348
spec 16012 17 16013
subst 15946 15948 15938 16009 16014
= 15940 2648
refl 15939
law 16017
subst 16016 15729 15738 15831 16018
subst 15942 15943 15938 16015 16019
subst 15941 15939 15938 16020 16018
+ 17 8151
+ 9171 16022
+ 112 10578
+ 9173 16024
= 16025 1
+ 5651 16022
+ 17 16027
+ 5747 16024
+ 112 16029
= 16030 113
= 16029 1
+ 5651 8151
+ 17 16033
+ 5747 10578
+ 112 16035
= 16036 113
+ 5747 1
+ 1 5747
= 16038 16039
spec 15 5651 3306
spec 16040 8151 16041
refl 16034
law 16043
subst 16037 16033 15936 16042 16044
+ 5747 113
+ 112 16038
= 16046 16047
* 127 762
+ 16049 8
+ 16049 1
+ 5 16051
= 16050 16052
all 16053
spec 34 5651 3306
spec 16054 17 16055
spec 16048 8151 16056
subst 16032 16034 15937 16045 16057
refl 16028
law 16059
subst 16031 16027 15937 16058 16060
+ 9173 1
= 16062 16047
+ 6047 1
= 16064 9653
all 16065
spec 23 17 3306
spec 16066 5651 16067
spec 16063 16022 16068
subst 16026 16028 15938 16061 16069
+ 9171 7159
+ 9173 7517
= 16072 16062
= 7517 1
* 5055 17
* 9050 112
= 16076 1
+ 6324 8506
+ 7689 10603
= 16079 1
+ 17 8506
+ 112 10603
= 16082 113
refl 16081
law 16084
subst 16083 8506 8151 10609 16085
+ 1 10603
= 16079 16087
refl 16078
law 16089
subst 16088 6324 17 9237 16090
subst 16080 16081 16022 16086 16091
* 9050 1
+ 55 9185
= 16093 16094
spec 6347 274 6348
spec 16095 17 16096
subst 16077 16078 16022 16092 16097
= 7517 2648
refl 7159
law 16100
subst 16099 635 5055 5079 16101
subst 16074 16075 16022 16098 16102
refl 16071
law 16104
subst 16073 7159 16022 16103 16105
+ 1 7517
= 15927 16107
refl 15926
law 16109
subst 16108 6403 9171 9252 16110
subst 15935 16071 16023 16106 16111
subst 15935 16023 15938 16070 16112
subst 15935 15938 15939 16021 16113
subst 15928 15728 591 15934 16114
* 1038 1
+ 16116 15923
= 16117 15927
= 1 15920
+ 584 635
= 16120 591
imp 3035 1202
imp 3079 14815
imp 16123 89
imp 16124 89
imp 3043 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 3041 16139
imp 16140 89
imp 16122 16141
imp 16142 89
+ 591 861
= 16144 762
* 70 274
= 16146 112
imp 15442 16147
imp 1896 16148
imp 11861 16149
imp 16145 16150
imp 14973 16151
+ 762 1038
= 16153 795
= 2299 127
imp 15496 16155
imp 2778 16156
imp 12054 16157
imp 16154 16158
imp 14998 16159
all 16160
+ 795 1003
= 16162 994
imp 15562 8723
imp 1284 16164
imp 1247 16165
imp 16163 16166
imp 15030 16167
all 16168
all 16169
imp 1099 1286
imp 3103 16171
imp 3079 16172
imp 3043 16173
imp 15062 16174
all 16175
all 16176
all 16177
imp 8247 1202
imp 8279 1290
imp 16180 89
imp 16181 89
imp 4911 16182
imp 16183 89
imp 16184 89
imp 8255 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 8253 16199
imp 16200 89
imp 16179 16201
imp 16202 89
imp 4051 1543
imp 3237 16204
imp 4027 16205
imp 16203 16206
all 16207
all 16208
all 16209
all 16210
imp 8324 1202
imp 8366 1293
imp 16213 89
imp 16214 89
imp 8330 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
imp 16226 89
all 16227
imp 16228 89
imp 8329 16229
imp 16230 89
imp 16212 16231
imp 16232 89
= 1133 1219
imp 3681 1544
imp 16234 16235
imp 16233 16236
all 16237
all 16238
all 16239
all 16240
all 16241
spec 1553 591 3306
spec 16242 584 16243
spec 16211 127 16244
spec 16178 635 16245
spec 16170 17 16246
spec 16161 5 16247
spec 16152 15372 16248
mp 16143 16249 3306
= 16144 1
subst 15930 15728 15737 15828 15826
= 16144 3037
refl 16120
law 16254
subst 16253 635 5055 5079 16255
subst 16251 15836 15737 15851 16256
subst 16251 15737 15728 16252 16257
subst 16251 15728 591 3306 16258
mp 16121 16250 16259
mp 1896 16260 3306
mp 1920 16261 3306
mp 15401 16262 15907
refl 15913
law 16264
subst 16119 15913 17 16263 16265
* 861 1
+ 8138 16267
= 16268 15927
= 1 15922
= 15728 591
imp 8550 3321
imp 8592 8727
imp 16273 89
imp 16274 89
imp 3079 16275
imp 16276 89
imp 16277 89
imp 8557 16278
imp 16279 89
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
all 16290
imp 16291 89
imp 8555 16292
imp 16293 89
imp 16272 16294
imp 16295 89
imp 8645 1202
imp 8687 1290
imp 16298 89
imp 16299 89
imp 3237 16300
imp 16301 89
imp 16302 89
imp 8652 16303
imp 16304 89
imp 16305 89
all 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 8650 16317
imp 16318 89
imp 16297 16319
imp 16320 89
= 15730 762
* 15443 127
= 16323 112
imp 11324 16324
imp 11009 16325
imp 11861 16326
imp 16322 16327
imp 16321 16328
imp 8755 11044
imp 8797 11080
imp 16331 89
imp 16332 89
imp 3681 16333
imp 16334 89
imp 16335 89
imp 8762 16336
imp 16337 89
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 8760 16350
imp 16351 89
imp 16330 16352
imp 16353 89
+ 1003 591
= 16355 795
= 1639 127
imp 9478 16357
imp 2921 16358
imp 12054 16359
imp 16356 16360
imp 16354 16361
all 16362
imp 8861 11110
imp 8903 11146
imp 16365 89
imp 16366 89
imp 4463 16367
imp 16368 89
imp 16369 89
imp 8868 16370
imp 16371 89
imp 16372 89
all 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 8866 16384
imp 16385 89
imp 16364 16386
imp 16387 89
+ 1143 762
= 16389 994
imp 11941 2300
imp 9971 16391
imp 1247 16392
imp 16390 16393
imp 16388 16394
all 16395
all 16396
= 4658 1576
imp 16398 89
all 16399
imp 16400 89
imp 16401 11213
= 4415 1256
imp 16403 89
all 16404
imp 16405 89
= 11343 1211
imp 11403 11260
imp 16408 89
imp 16409 89
imp 4706 16410
imp 16411 89
imp 16412 89
imp 16407 16413
imp 16414 89
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
all 16425
imp 16426 89
imp 16406 16427
imp 16428 89
imp 16402 16429
imp 16430 89
imp 1099 8723
imp 8592 16432
imp 3079 16433
imp 8557 16434
imp 16431 16435
all 16436
all 16437
all 16438
= 4865 1257
imp 16440 89
all 16441
imp 16442 89
imp 16443 1202
= 4658 1219
imp 16445 89
all 16446
imp 16447 89
= 11454 3044
imp 4911 15647
imp 16450 89
imp 16451 89
imp 16449 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
all 16464
imp 16465 89
imp 16448 16466
imp 16467 89
imp 16444 16468
imp 16469 89
imp 8687 1543
imp 3237 16471
imp 8652 16472
imp 16470 16473
all 16474
all 16475
all 16476
all 16477
spec 16242 861 16243
spec 16478 112 16479
spec 16439 274 16480
spec 16397 17 16481
spec 16363 1073 16482
spec 16329 1 16483
mp 16296 16484 3306
mp 16271 16485 3306
mp 1896 16486 3306
mp 15427 16487 15875
mp 10466 16488 3306
refl 15916
law 16490
subst 16270 15916 17 16489 16491
subst 16269 17 15916 16492 16110
subst 16118 17 15913 16266 16493
subst 15925 15926 6413 16115 16494
* 1 2711
* 5 869
* 1 16497
* 274 584
* 112 16499
* 5 16500
* 1 16501
* 5 10578
* 1 16503
* 1 8146
* 127 274
* 5 16506
* 1 16507
* 127 16499
* 5 16509
* 1 16510
* 5 6718
* 1 16512
+ 16511 16513
+ 16508 16514
+ 16505 16515
+ 16504 16516
+ 16502 16517
+ 16498 16518
+ 16496 16519
= 1 15924
+ 16502 16504
+ 16498 16522
+ 16496 16523
+ 16516 16524
* 17 16499
* 5 16526
* 584 591
* 274 16528
* 17 16529
* 5 16530
+ 16531 10559
+ 16527 16532
+ 10556 16533
* 17 6718
* 5 16535
* 127 16528
* 17 16537
* 5 16538
* 127 591
* 17 16540
* 5 16541
+ 16539 16542
+ 16536 16543
+ 8447 16544
+ 16534 16545
= 16546 1
+ 16504 16515
+ 16502 16548
+ 16498 16549
+ 16496 16550
+ 16505 16551
+ 16542 16533
+ 16539 16553
+ 16536 16554
+ 8447 16555
+ 10556 16556
= 16557 1
+ 16505 16550
+ 16496 16559
+ 10556 16555
+ 8447 16561
+ 8447 1
= 16562 16563
= 16561 1
+ 16505 16549
+ 16498 16566
+ 10556 16554
+ 16536 16568
+ 16536 1
= 16569 16570
= 16568 1
+ 16505 16548
+ 16502 16573
+ 10556 16553
+ 16539 16575
+ 16539 1
= 16576 16577
+ 16542 1
+ 10556 16579
+ 10556 1
+ 16542 16581
= 16580 16582
+ 10579 8
+ 5 10581
= 16584 16585
all 16586
spec 34 16505 3306
spec 16587 16504 16588
spec 16583 16515 16589
refl 16574
law 16591
subst 16578 16573 16517 16590 16592
+ 10556 16577
+ 16539 16581
= 16594 16595
spec 16587 16502 16588
spec 16596 16548 16597
subst 16572 16574 16518 16593 16598
refl 16567
law 16600
subst 16571 16566 16518 16599 16601
+ 10556 16570
+ 16536 16581
= 16603 16604
spec 16587 16498 16588
spec 16605 16549 16606
subst 16565 16567 16519 16602 16607
refl 16560
law 16609
subst 16564 16559 16519 16608 16610
+ 10556 16563
+ 8447 16581
= 16612 16613
spec 16587 16496 16588
spec 16614 16550 16615
subst 16558 16560 16520 16611 16616
+ 16515 16524
+ 16505 16618
+ 16533 16545
+ 10556 16620
= 16621 16581
= 16620 1
+ 16504 16514
+ 16502 16624
+ 16498 16625
+ 16496 16626
+ 16508 16627
+ 16542 16532
+ 16539 16629
+ 16536 16630
+ 8447 16631
+ 16527 16632
= 16633 1
+ 16508 16626
+ 16496 16635
+ 16527 16631
+ 8447 16637
= 16638 16563
= 16637 1
+ 16508 16625
+ 16498 16641
+ 16527 16630
+ 16536 16643
= 16644 16570
= 16643 1
+ 16508 16624
+ 16502 16647
+ 16527 16629
+ 16539 16649
= 16650 16577
+ 16527 16579
+ 16527 1
+ 16542 16653
= 16652 16654
* 112 16528
* 17 16656
+ 16657 8
+ 16657 1
+ 5 16659
= 16658 16660
all 16661
spec 34 16508 3306
spec 16662 16504 16663
spec 16655 16514 16664
refl 16648
law 16666
subst 16651 16647 16548 16665 16667
+ 16527 16577
+ 16539 16653
= 16669 16670
spec 16662 16502 16663
spec 16671 16624 16672
subst 16646 16648 16549 16668 16673
refl 16642
law 16675
subst 16645 16641 16549 16674 16676
+ 16527 16570
+ 16536 16653
= 16678 16679
spec 16662 16498 16663
spec 16680 16625 16681
subst 16640 16642 16550 16677 16682
refl 16636
law 16684
subst 16639 16635 16550 16683 16685
+ 16527 16563
+ 8447 16653
= 16687 16688
spec 16662 16496 16663
spec 16689 16626 16690
subst 16634 16636 16551 16686 16691
+ 16514 16524
+ 16508 16693
+ 16532 16545
+ 16527 16695
= 16696 16653
= 16695 1
+ 16504 16513
+ 16502 16699
+ 16498 16700
+ 16496 16701
+ 16511 16702
+ 16542 10559
+ 16539 16704
+ 16536 16705
+ 8447 16706
+ 16531 16707
= 16708 1
+ 16511 16701
+ 16496 16710
+ 16531 16706
+ 8447 16712
= 16713 16563
= 16712 1
+ 16511 16700
+ 16498 16716
+ 16531 16705
+ 16536 16718
= 16719 16570
= 16718 1
+ 16511 16699
+ 16502 16722
+ 16531 16704
+ 16539 16724
= 16725 16577
+ 16531 16579
+ 16531 1
+ 16542 16728
= 16727 16729
* 591 762
* 584 16731
* 112 16732
* 17 16733
+ 16734 8
+ 16734 1
+ 5 16736
= 16735 16737
all 16738
spec 34 16511 3306
spec 16739 16504 16740
spec 16730 16513 16741
refl 16723
law 16743
subst 16726 16722 16624 16742 16744
+ 16531 16577
+ 16539 16728
= 16746 16747
spec 16739 16502 16740
spec 16748 16699 16749
subst 16721 16723 16625 16745 16750
refl 16717
law 16752
subst 16720 16716 16625 16751 16753
+ 16531 16570
+ 16536 16728
= 16755 16756
spec 16739 16498 16740
spec 16757 16700 16758
subst 16715 16717 16626 16754 16759
refl 16711
law 16761
subst 16714 16710 16626 16760 16762
+ 16531 16563
+ 8447 16728
= 16764 16765
spec 16739 16496 16740
spec 16766 16701 16767
subst 16709 16711 16627 16763 16768
+ 16513 16524
+ 16511 16770
+ 10559 16545
+ 16531 16772
= 16773 16728
= 16772 1
+ 16513 16523
+ 16496 16776
+ 10559 16544
+ 8447 16778
= 16779 16563
= 16778 1
+ 16513 16522
+ 16498 16782
+ 10559 16543
+ 16536 16784
= 16785 16570
= 16784 1
+ 16513 16504
+ 16502 16788
+ 10559 16542
+ 16539 16790
= 16791 16577
+ 10559 1
+ 1 10559
= 16793 16794
spec 15 16513 3306
spec 16795 16504 16796
refl 16789
law 16798
subst 16792 16788 16699 16797 16799
+ 10559 16577
+ 16539 16793
= 16801 16802
* 112 10566
* 17 16804
+ 16805 8
+ 16805 1
+ 5 16807
= 16806 16808
all 16809
spec 34 16513 3306
spec 16810 16502 16811
spec 16803 16504 16812
subst 16787 16789 16700 16800 16813
refl 16783
law 16815
subst 16786 16782 16700 16814 16816
+ 10559 16570
+ 16536 16793
= 16818 16819
spec 16810 16498 16811
spec 16820 16522 16821
subst 16781 16783 16701 16817 16822
refl 16777
law 16824
subst 16780 16776 16701 16823 16825
+ 10559 16563
+ 8447 16793
= 16827 16828
spec 16810 16496 16811
spec 16829 16523 16830
subst 16775 16777 16702 16826 16831
refl 16771
law 16833
subst 16774 16770 16702 16832 16834
+ 16532 1
+ 16531 16793
= 16836 16837
+ 16734 5
+ 16839 1
= 16840 16735
all 16841
spec 23 16511 3306
spec 16842 16513 16843
spec 16838 16524 16844
subst 16698 16771 16703 16835 16845
subst 16698 16703 16627 16769 16846
refl 16694
law 16848
subst 16697 16693 16627 16847 16849
+ 16533 1
+ 16527 16836
= 16851 16852
+ 16657 5
+ 16854 1
= 16855 16658
all 16856
spec 23 16508 3306
spec 16857 16514 16858
spec 16853 16524 16859
subst 16623 16694 16628 16850 16860
subst 16623 16628 16551 16692 16861
refl 16619
law 16863
subst 16622 16618 16551 16862 16864
+ 16534 1
+ 10556 16851
= 16866 16867
+ 10579 5
+ 16869 1
= 16870 16584
all 16871
spec 23 16505 3306
spec 16872 16515 16873
spec 16868 16524 16874
subst 16547 16619 16552 16865 16875
subst 16547 16552 16520 16617 16876
+ 16516 15917
+ 16534 15923
= 16879 16866
= 15923 1
+ 16496 16504
* 5055 16882
+ 8447 16542
* 9050 16884
= 16885 1
+ 16498 16502
+ 16882 16887
+ 16536 16539
+ 16884 16889
= 16890 1
+ 16504 16887
+ 16496 16892
+ 16542 16889
+ 8447 16894
= 16895 16563
= 16894 1
+ 16504 16502
+ 16498 16898
+ 16542 16539
+ 16536 16900
= 16901 16570
+ 1 16542
= 16579 16903
spec 15 16504 3306
spec 16904 16502 16905
refl 16899
law 16907
subst 16902 16898 16522 16906 16908
+ 16542 16570
+ 16536 16579
= 16910 16911
* 274 762
* 112 16913
* 17 16914
+ 16915 8
+ 16915 1
+ 5 16917
= 16916 16918
all 16919
spec 34 16504 3306
spec 16920 16498 16921
spec 16912 16502 16922
subst 16897 16899 16523 16909 16923
refl 16893
law 16925
subst 16896 16892 16523 16924 16926
+ 16884 1
+ 8447 16579
= 16928 16929
* 17 869
+ 16931 5
+ 16932 1
+ 16931 8
= 16933 16934
all 16935
spec 23 16496 3306
spec 16936 16504 16937
spec 16930 16887 16938
subst 16891 16893 16524 16927 16939
* 51 16882
* 274 16882
+ 16941 16942
* 51 16884
* 584 16884
+ 16944 16945
= 16946 1
+ 16882 16942
+ 16884 16945
= 16949 16928
= 16945 1
* 274 16496
* 274 16504
+ 16952 16953
* 584 8447
* 584 16542
+ 16955 16956
= 16957 1
+ 16498 16953
+ 16536 16956
= 16960 16570
= 16956 1
* 274 16503
* 1 16963
* 584 16541
* 5 16965
= 16966 59
= 16965 1
* 274 10578
* 5 16969
* 584 16540
* 17 16971
= 16972 70
= 16971 1
* 869 584
* 6718 1
* 127 9185
= 16976 16977
* 6405 1
* 274 59
= 16979 16980
all 16981
spec 86 112 3306
spec 16982 274 16983
spec 16978 584 16984
* 6102 584
* 6121 591
= 16987 5654
spec 10607 112 10608
refl 16986
law 16990
subst 16988 6102 869 16989 16991
= 1 16987
* 6121 1
* 584 6179
= 16994 16995
spec 10620 112 10621
spec 16996 584 16997
subst 16993 16986 16969 16998 16991
subst 16974 16986 16975 16992 16999
subst 16974 16975 16500 16985 17000
refl 16970
law 17002
subst 16973 16969 16500 17001 17003
* 275 10578
spec 10631 10578 10632
* 6405 10578
* 5126 16540
* 1 16540
= 17008 17009
refl 17007
law 17011
subst 17010 6405 275 10638 17012
= 1 17008
spec 10645 10578 10646
subst 17014 17007 16963 17015 17012
subst 16968 17007 17005 17013 17016
subst 16968 17005 16970 17006 17017
subst 16968 16970 16501 17004 17018
refl 16964
law 17020
subst 16967 16963 16501 17019 17021
* 5932 16503
* 2570 1
* 5 9185
= 17024 17025
spec 85 274 9106
spec 17026 16503 17027
* 8150 16503
* 8517 16541
* 1 16541
= 17030 17031
spec 10607 1 10608
refl 17029
law 17034
subst 17032 8150 5932 17033 17035
= 1 17030
spec 10620 1 10621
spec 8520 16503 17038
subst 17037 17029 16953 17039 17035
subst 16962 17029 17023 17036 17040
subst 16962 17023 16964 17028 17041
subst 16962 16964 16502 17022 17042
refl 16959
law 17044
subst 16961 16953 16502 17043 17045
+ 1 16956
= 16957 17047
= 16955 1
* 274 2711
* 1 17050
* 584 5140
* 5 17052
= 17053 59
= 17052 1
* 5 6102
* 17 6121
= 17057 70
refl 17056
law 17059
subst 17058 6102 869 16989 17060
* 275 112
spec 10631 112 10632
* 6405 112
* 5126 127
= 17065 5895
refl 17064
law 17067
subst 17066 6405 275 10638 17068
= 1 17065
spec 10645 112 10646
subst 17070 17064 17050 17071 17068
subst 17055 17064 17062 17069 17072
subst 17055 17062 17056 17063 17073
subst 17055 17056 16497 17061 17074
refl 17051
law 17076
subst 17054 17050 16497 17075 17077
* 5932 2711
spec 17026 2711 17027
* 8150 2711
* 8517 5140
* 1 5140
= 17082 17083
refl 17081
law 17085
subst 17084 8150 5932 17033 17086
= 1 17082
spec 8520 2711 17038
subst 17088 17081 16952 17089 17086
subst 17049 17081 17079 17087 17090
subst 17049 17079 17051 17080 17091
subst 17049 17051 16498 17078 17092
refl 16954
law 17094
subst 17048 16952 16498 17093 17095
subst 16958 16959 16887 17046 17096
* 584 16563
+ 16955 9185
= 17098 17099
spec 10780 16496 10781
spec 17100 16504 17101
subst 16951 16954 16887 17097 17102
refl 16948
law 17104
subst 16950 16942 16887 17103 17105
+ 1 16945
= 16946 17107
= 16944 1
* 51 16496
* 51 16504
+ 17110 17111
* 51 8447
* 51 16542
+ 17113 17114
= 17115 1
+ 16496 17111
+ 8447 17114
= 17118 16563
spec 56 16504 3306
refl 17117
law 17121
subst 17119 17111 16504 17120 17122
+ 1 17114
= 17115 17124
spec 56 16496 3306
refl 17112
law 17127
subst 17125 17110 16496 17126 17128
subst 17116 17117 16882 17123 17129
* 51 16563
+ 17113 55
= 17131 17132
* 51 8
+ 240 55
= 17134 17135
all 17136
spec 74 51 3306
spec 17137 16496 17138
spec 17133 16504 17139
subst 17109 17112 16882 17130 17140
refl 16943
law 17142
subst 17108 16941 16882 17141 17143
subst 16947 16948 16888 17106 17144
spec 16095 16882 16096
subst 16886 16943 16888 17145 17146
subst 16886 16888 16524 16940 17147
* 5055 15916
* 9050 15922
= 17150 16093
= 15922 1
* 1 2570
+ 64 17153
* 17154 112
* 10818 127
= 17156 1
* 64 112
* 17153 112
+ 17158 17159
* 10585 127
+ 8450 17161
= 17162 1
+ 16496 17159
+ 8447 17161
= 17165 16563
= 17161 1
* 2570 112
* 1 17168
* 10584 127
* 5 17170
= 17171 59
= 17170 1
* 5 10603
* 591 127
* 17 17175
= 17176 70
spec 5655 112 5656
refl 17174
law 17179
subst 17177 10603 10578 17178 17180
spec 12566 112 12567
subst 17173 17174 16503 17181 17182
refl 17169
law 17184
subst 17172 17168 16503 17183 17185
* 10585 1
* 5 12564
= 17187 17188
spec 85 2570 9106
spec 17189 112 17190
subst 17167 17169 16504 17186 17191
refl 17164
law 17193
subst 17166 17159 16504 17192 17194
+ 1 17161
= 17162 17196
* 3968 1
* 5 70
= 17198 17199
spec 85 5 9106
spec 17200 112 17201
refl 17160
law 17203
subst 17197 17158 16496 17202 17204
subst 17163 17164 16882 17195 17205
* 10818 1
+ 17198 17187
= 17207 17208
+ 3979 5
* 17210 1
+ 8451 59
= 17211 17212
all 17213
spec 80 64 3306
spec 17214 17153 17215
spec 17209 112 17216
subst 17157 17160 16882 17206 17217
= 15922 5895
= 10551 1
+ 5 2570
* 17221 1
= 10889 1
+ 59 17024
= 10894 1
+ 64 17024
= 10898 5157
= 10893 1
* 5 6968
= 10902 1
* 64 584
spec 17200 584 17201
= 10907 5654
= 70 5153
spec 66 5 3306
spec 17234 1 17235
refl 2299
law 17237
subst 17233 59 64 17236 17238
= 1 10907
spec 8457 1 8458
spec 84 584 17241
subst 17240 2299 17229 17242 17238
subst 17230 2299 17231 17239 17243
subst 17230 17231 17153 17232 17244
= 10918 70
refl 17025
law 17247
subst 17246 9185 6968 9190 17248
spec 12566 1 12567
subst 17228 17025 17229 17249 17250
subst 17228 17229 17153 17245 17251
refl 17226
law 17253
subst 17227 17024 17153 17252 17254
+ 1 10893
= 10894 17256
refl 17224
law 17258
subst 17257 59 64 17236 17259
subst 17225 17226 17154 17255 17260
* 10888 1
+ 70 12564
= 17262 17263
spec 10300 2570 10301
spec 17264 1 17265
subst 17223 17224 17154 17261 17266
= 10551 64
= 6413 1
* 9050 5
= 10944 1
+ 240 8517
= 10947 1
+ 5 8517
= 10950 25
refl 17274
law 17276
subst 17275 8517 2570 12573 17277
+ 1 10658
= 10947 17279
refl 17272
law 17281
subst 17280 240 5 6335 17282
subst 17273 17274 17221 17278 17283
spec 9244 5 9245
subst 17271 17272 17221 17284 17285
= 6413 5153
refl 1073
law 17288
subst 17287 861 9050 9072 17289
subst 17269 17270 17221 17286 17290
refl 15915
law 17292
subst 17268 1073 17221 17291 17293
subst 17220 17222 17154 17267 17294
subst 17219 15915 17154 17295 16491
subst 17152 17155 16882 17218 17296
refl 17149
law 17298
subst 17151 15916 16882 17297 17299
* 1 15922
= 15923 17301
refl 15917
law 17303
subst 17302 635 5055 5079 17304
subst 16881 17149 16883 17300 17305
subst 16881 16883 16524 17148 17306
refl 16878
law 17308
subst 16880 15917 16524 17307 17309
+ 1 15923
= 15924 17311
= 15921 1
+ 16505 16508
* 9050 17314
+ 10556 16527
* 9144 17316
= 17317 1
+ 17314 16514
+ 17316 1
+ 10556 16653
= 17320 17321
spec 16872 16508 16873
spec 17322 16514 17323
* 51 17314
* 584 17314
+ 17325 17326
* 51 17316
* 591 17316
+ 17328 17329
= 17330 1
+ 17314 17326
+ 17316 17329
= 17333 17320
= 17329 1
+ 16513 16511
spec 16795 16511 16796
* 584 16505
* 584 16508
+ 17338 17339
* 591 10556
* 591 16527
+ 17341 17342
= 17343 1
+ 16513 17339
+ 10559 17342
= 17346 16793
= 17342 1
* 584 16507
* 1 17349
* 591 16526
* 5 17351
= 17352 59
= 17351 1
* 584 16506
* 5 17355
* 591 16499
* 17 17357
= 17358 70
= 17357 1
* 584 274
* 127 17361
* 591 584
* 274 17363
= 17364 8150
spec 5655 274 5656
refl 17362
law 17367
subst 17365 17361 16499 17366 17368
* 6718 274
* 10557 1
* 274 5653
= 17371 17372
spec 8521 584 8522
spec 17373 274 17374
* 6121 274
* 6286 584
= 17377 6968
spec 5655 127 5656
refl 17376
law 17380
subst 17378 6121 6718 17379 17381
= 1 17377
* 6286 1
* 591 8150
= 17384 17385
spec 12553 127 12554
spec 17386 274 17387
subst 17383 17376 17355 17388 17381
subst 17360 17376 17370 17382 17389
subst 17360 17370 17362 17375 17390
subst 17360 17362 16509 17369 17391
refl 17356
law 17393
subst 17359 17355 16509 17392 17394
* 2570 16506
spec 12566 16506 12567
* 8517 16506
* 10658 16499
* 1 16499
= 17399 17400
refl 17398
law 17402
subst 17401 8517 2570 12573 17403
= 1 17399
spec 12580 16506 12581
subst 17405 17398 17349 17406 17403
subst 17354 17398 17396 17404 17407
subst 17354 17396 17356 17397 17408
subst 17354 17356 16510 17395 17409
refl 17350
law 17411
subst 17353 17349 16510 17410 17412
* 6968 16507
* 830 1
* 5 5653
= 17415 17416
spec 85 584 9106
spec 17417 16507 17418
* 9185 16507
* 9187 16526
* 1 16526
= 17421 17422
refl 17420
law 17424
subst 17423 9185 6968 9190 17425
= 1 17421
spec 12553 1 12554
spec 10619 16507 17428
subst 17427 17420 17339 17429 17425
subst 17348 17420 17414 17426 17430
subst 17348 17414 17350 17419 17431
subst 17348 17350 16511 17413 17432
refl 17345
law 17434
subst 17347 17339 16511 17433 17435
+ 1 17342
= 17343 17437
= 17341 1
* 584 8146
* 1 17440
* 591 8151
* 5 17442
= 17443 59
= 17442 1
* 5 6121
= 10840 70
refl 17446
law 17448
subst 17447 6121 6718 17379 17449
* 2570 127
spec 12566 127 12567
* 8517 127
* 10658 274
= 17454 5932
refl 17453
law 17456
subst 17455 8517 2570 12573 17457
= 1 17454
spec 12580 127 12581
subst 17459 17453 17440 17460 17457
subst 17445 17453 17451 17458 17461
subst 17445 17451 17446 17452 17462
subst 17445 17446 16512 17450 17463
refl 17441
law 17465
subst 17444 17440 16512 17464 17466
* 6968 8146
spec 17417 8146 17418
* 9185 8146
* 9187 8151
* 1 8151
= 17471 17472
refl 17470
law 17474
subst 17473 9185 6968 9190 17475
= 1 17471
spec 10619 8146 17428
subst 17477 17470 17338 17478 17475
subst 17439 17470 17468 17476 17479
subst 17439 17468 17441 17469 17480
subst 17439 17441 16513 17467 17481
refl 17340
law 17483
subst 17438 17338 16513 17482 17484
subst 17344 17345 17336 17436 17485
* 591 16581
+ 17341 5653
= 17487 17488
* 762 8
+ 5402 10663
= 17490 17491
all 17492
spec 74 584 3306
spec 17493 16505 17494
spec 17489 16508 17495
subst 17335 17340 17336 17486 17496
subst 17335 17336 16514 17337 17497
refl 17332
law 17499
subst 17334 17326 16514 17498 17500
+ 1 17329
= 17330 17502
= 17328 1
* 51 16505
* 51 16508
+ 17505 17506
* 51 10556
* 51 16527
+ 17508 17509
= 17510 1
+ 16505 17506
+ 10556 17509
= 17513 16581
spec 56 16508 3306
refl 17512
law 17516
subst 17514 17506 16508 17515 17517
+ 1 17509
= 17510 17519
spec 56 16505 3306
refl 17507
law 17522
subst 17520 17505 16505 17521 17523
subst 17511 17512 17314 17518 17524
* 51 16581
+ 17508 55
= 17526 17527
spec 17137 16505 17138
spec 17528 16508 17529
subst 17504 17507 17314 17525 17530
refl 17327
law 17532
subst 17503 17325 17314 17531 17533
subst 17331 17332 17319 17501 17534
spec 9244 17314 9245
subst 17318 17327 17319 17535 17536
subst 17318 17319 16516 17324 17537
* 9050 15913
* 9144 15920
= 17540 9242
= 15920 1
* 1 275
+ 64 17543
* 17544 127
+ 3968 12353
* 17546 274
= 17547 1
* 64 127
* 17543 127
+ 17549 17550
* 12353 274
+ 10823 17552
= 17553 1
+ 16505 17550
+ 10556 17552
= 17556 16581
= 17552 1
* 275 127
* 1 17559
* 5651 274
* 5 17561
= 17562 59
= 17561 1
* 5 8148
* 17 17361
= 17566 70
spec 10607 127 10608
refl 17565
law 17569
subst 17567 8148 16506 17568 17570
spec 10631 127 10632
subst 17564 17565 16507 17571 17572
refl 17560
law 17574
subst 17563 17559 16507 17573 17575
* 12353 1
* 5 9176
= 17577 17578
spec 85 275 9106
spec 17579 127 17580
subst 17558 17560 16508 17576 17581
refl 17555
law 17583
subst 17557 17550 16508 17582 17584
+ 1 17552
= 17553 17586
spec 17200 127 17201
refl 17551
law 17589
subst 17587 17549 16505 17588 17590
subst 17554 17555 17314 17585 17591
* 17546 1
+ 17198 17577
= 17593 17594
spec 17214 17543 17215
spec 17595 127 17596
subst 17548 17551 17314 17592 17597
= 15920 5932
= 15919 1
+ 1 5932
* 5 17601
* 17 17221
= 17603 1
* 5 5932
+ 59 17605
* 17 2570
+ 69 17607
= 17608 1
+ 64 17605
+ 3968 17607
= 17611 5157
= 17607 1
* 64 274
spec 17200 274 17201
= 10542 6968
refl 1639
law 17617
subst 17616 59 64 17236 17618
= 1 10542
spec 84 274 17241
subst 17620 1639 17605 17621 17618
subst 17613 1639 17614 17619 17622
subst 17613 17614 17543 17615 17623
refl 17610
law 17625
subst 17612 17605 17543 17624 17626
+ 1 17607
= 17608 17628
refl 17606
law 17630
subst 17629 59 64 17236 17631
subst 17609 17610 17544 17627 17632
spec 10285 1 10286
spec 72 5932 17634
subst 17604 17606 17544 17633 17635
= 15919 70
= 1073 1
* 5055 1
= 17270 1
+ 55 8150
= 17272 1
+ 1 8150
= 17274 8
refl 17643
law 17645
subst 17644 8150 5932 17033 17646
+ 1 8517
= 17272 17648
spec 56 1 3306
refl 17641
law 17651
subst 17649 55 1 17650 17652
subst 17642 17643 17601 17647 17653
spec 16095 1 16096
subst 17640 17641 17601 17654 17655
= 1073 64
refl 15372
law 17658
subst 17657 635 5055 5079 17659
subst 17638 17639 17601 17656 17660
refl 15912
law 17662
subst 17637 15372 17601 17661 17663
subst 17600 17602 17544 17636 17664
subst 17599 15912 17544 17665 16265
subst 17542 17545 17314 17598 17666
refl 17539
law 17668
subst 17541 15913 17314 17667 17669
* 1 15920
= 15921 17671
refl 15914
law 17673
subst 17672 861 9050 9072 17674
subst 17313 17539 17315 17670 17675
subst 17313 17315 16516 17538 17676
refl 15918
law 17678
subst 17312 15914 16516 17677 17679
subst 15925 16878 16525 17310 17680
subst 15925 16525 16520 16877 17681
subst 16521 15918 16520 17682 17679
* 5 16499
* 1 17684
+ 17685 17153
+ 17543 17686
+ 64 17687
+ 112 127
* 17688 17689
* 17 16528
* 5 17691
+ 17692 10585
+ 12353 17693
+ 3968 17694
+ 127 274
* 17695 17696
= 17697 1
+ 16496 16505
+ 17699 16550
+ 8447 10556
+ 17701 16555
= 17702 1
+ 17701 1
= 17704 16613
spec 16936 16505 16937
spec 17705 16550 17706
subst 17703 16560 16520 16611 17707
* 64 17689
* 17687 17689
+ 17709 17710
* 3968 17696
* 17694 17696
+ 17712 17713
= 17714 1
+ 17699 17710
+ 17701 17713
= 17717 17704
= 17713 1
+ 16498 16508
+ 17720 16625
+ 16536 16527
+ 17722 16630
= 17723 1
+ 17722 1
= 17725 16679
* 112 10557
* 17 17727
+ 17728 5
+ 17729 1
+ 17728 8
= 17730 17731
all 17732
spec 23 16498 3306
spec 17733 16508 17734
spec 17726 16625 17735
subst 17724 16642 16550 16677 17736
* 17543 17689
* 17686 17689
+ 17738 17739
* 12353 17696
* 17693 17696
+ 17741 17742
= 17743 1
+ 17720 17739
+ 17722 17742
= 17746 17725
= 17742 1
+ 16502 16511
+ 17749 16699
+ 16539 16531
+ 17751 16704
= 17752 1
+ 17751 1
= 17754 16747
* 274 16731
* 112 17756
* 17 17757
+ 17758 5
+ 17759 1
+ 17758 8
= 17760 17761
all 17762
spec 23 16502 3306
spec 17763 16511 17764
spec 17755 16699 17765
subst 17753 16723 16625 16745 17766
* 17685 17689
* 17153 17689
+ 17768 17769
* 17692 17696
* 10585 17696
+ 17771 17772
= 17773 1
+ 17749 17769
+ 17751 17772
= 17776 17754
= 17772 1
* 17153 127
+ 17159 17779
+ 17161 10824
= 17781 1
+ 16504 17779
+ 16542 10824
= 17784 16579
= 10824 1
* 1 17451
= 10835 59
= 10834 1
subst 17789 17446 16512 17450 17452
refl 17787
law 17791
subst 17788 17451 16512 17790 17792
spec 17189 127 17190
subst 17786 17787 16513 17793 17794
refl 17783
law 17796
subst 17785 17779 16513 17795 17797
+ 1 10824
= 17781 17799
refl 17780
law 17801
subst 17800 17159 16504 17192 17802
subst 17782 17783 16699 17798 17803
* 10585 128
+ 17161 17187
= 17805 17806
* 10587 8
* 10587 5
+ 17809 10857
= 17808 17810
all 17811
spec 74 17153 3306
spec 17812 112 17813
spec 17807 127 17814
subst 17778 17780 16699 17804 17815
refl 17775
law 17817
subst 17777 17769 16699 17816 17818
+ 1 17772
= 17773 17820
= 17771 1
* 17685 112
* 17685 127
+ 17823 17824
* 17692 127
* 17692 274
+ 17826 17827
= 17828 1
+ 16502 17824
+ 16539 17827
= 17831 16577
= 17827 1
* 17684 127
* 1 17834
* 17691 274
* 5 17836
= 17837 59
= 17836 1
* 16499 127
* 5 17840
* 16528 274
* 17 17842
= 17843 70
= 17842 1
* 274 6718
* 584 10557
= 17847 1
* 16506 584
* 16499 1
* 274 9185
= 17850 17851
spec 8521 274 8522
spec 17852 584 17853
* 8148 584
* 17361 591
= 17856 5654
refl 17855
law 17858
subst 17857 8148 16506 17568 17859
= 1 17856
* 17361 1
* 584 8150
= 17862 17863
spec 10620 127 10621
spec 17864 584 17865
subst 17861 17855 17846 17866 17859
subst 17848 17855 17849 17860 17867
subst 17848 17849 16509 17854 17868
* 274 6121
* 584 6286
= 17871 9185
refl 17870
law 17873
subst 17872 6121 6718 17379 17874
* 16528 1
* 584 5653
= 17876 17877
spec 10620 584 10621
spec 17878 127 17879
subst 17845 17870 17846 17875 17880
subst 17845 17846 16509 17869 17881
refl 17841
law 17883
subst 17844 17840 16509 17882 17884
* 17691 1
* 17 17876
= 17886 17887
spec 8457 16499 8458
spec 17888 127 17889
subst 17839 17841 16510 17885 17890
refl 17835
law 17892
subst 17838 17834 16510 17891 17893
* 17692 1
* 5 17886
= 17895 17896
spec 85 17684 9106
spec 17897 127 17898
subst 17833 17835 16511 17894 17899
refl 17830
law 17901
subst 17832 17824 16511 17900 17902
+ 1 17827
= 17828 17904
= 17826 1
* 17684 112
* 1 17907
* 17691 127
* 5 17909
= 17910 59
= 17909 1
* 16499 112
* 5 17913
* 16528 127
* 17 17915
= 17916 70
= 17915 1
* 274 10603
* 584 17175
= 17920 9185
refl 17919
law 17922
subst 17921 10603 10578 17178 17923
spec 17878 112 17879
subst 17918 17919 16969 17924 17925
subst 17918 16969 16500 17001 17926
refl 17914
law 17928
subst 17917 17913 16500 17927 17929
spec 17888 112 17889
subst 17912 17914 16501 17930 17931
refl 17908
law 17933
subst 17911 17907 16501 17932 17934
spec 17897 112 17898
subst 17906 17908 16502 17935 17936
refl 17825
law 17938
subst 17905 17823 16502 17937 17939
subst 17829 17830 17749 17903 17940
* 17692 128
+ 17826 17895
= 17942 17943
* 112 16731
* 17 17945
* 17946 8
* 17946 5
* 17946 1
+ 17948 17949
= 17947 17950
all 17951
spec 74 17685 3306
spec 17952 112 17953
spec 17944 127 17954
subst 17822 17825 17749 17941 17955
refl 17770
law 17957
subst 17821 17768 17749 17956 17958
subst 17774 17775 17750 17819 17959
* 17693 1
+ 17895 17187
= 17961 17962
+ 17946 5
* 17964 1
+ 17949 59
= 17965 17966
all 17967
spec 80 17685 3306
spec 17968 17153 17969
spec 17963 17689 17970
subst 17748 17770 17750 17960 17971
subst 17748 17750 16625 17767 17972
refl 17745
law 17974
subst 17747 17739 16625 17973 17975
+ 1 17742
= 17743 17977
= 17741 1
* 17543 112
+ 17980 17550
* 12353 127
+ 17982 17552
= 17983 1
+ 16498 17550
+ 16536 17552
= 17986 16570
refl 17985
law 17988
subst 17987 17550 16508 17582 17989
= 17983 17586
= 17982 1
* 1 17062
* 5651 127
* 5 17994
= 17995 59
= 17994 1
subst 17997 17056 16497 17061 17063
refl 17993
law 17999
subst 17996 17062 16497 17998 18000
spec 17579 112 17580
subst 17992 17993 16498 18001 18002
refl 17981
law 18004
subst 17991 17980 16498 18003 18005
subst 17984 17985 17720 17990 18006
* 12353 128
+ 17982 17577
= 18008 18009
* 12360 8
* 12360 5
* 12360 1
+ 18012 18013
= 18011 18014
all 18015
spec 74 17543 3306
spec 18016 112 18017
spec 18010 127 18018
subst 17979 17981 17720 18007 18019
refl 17740
law 18021
subst 17978 17738 17720 18020 18022
subst 17744 17745 17721 17976 18023
* 17694 1
+ 17577 17961
= 18025 18026
+ 12360 5
* 18028 1
+ 18013 59
= 18029 18030
all 18031
spec 80 17543 3306
spec 18032 17686 18033
spec 18027 17689 18034
subst 17719 17740 17721 18024 18035
subst 17719 17721 16550 17737 18036
refl 17716
law 18038
subst 17718 17710 16550 18037 18039
+ 1 17713
= 17714 18041
= 17712 1
+ 17158 17549
+ 8450 10823
= 18045 1
+ 16496 17549
+ 8447 10823
= 18048 16563
refl 18047
law 18050
subst 18049 17549 16505 17588 18051
+ 1 10823
= 18045 18053
refl 18044
law 18055
subst 18054 17158 16496 17202 18056
subst 18046 18047 17699 18052 18057
* 3968 128
+ 8450 17198
= 18059 18060
* 3979 8
* 3979 5
+ 18063 8451
= 18062 18064
all 18065
spec 74 64 3306
spec 18066 112 18067
spec 18061 127 18068
subst 18043 18044 17699 18058 18069
refl 17711
law 18071
subst 18042 17709 17699 18070 18072
subst 17715 17716 17700 18040 18073
* 17695 1
+ 17198 18025
= 18075 18076
spec 17214 17687 17215
spec 18077 17689 18078
subst 17698 17711 17700 18074 18079
subst 17698 17700 16520 17708 18080
* 17688 992
* 17695 1786
= 18083 18075
= 2355 11829
spec 15 127 3306
spec 18085 112 18086
refl 18082
law 18088
subst 18084 992 17689 18087 18089
* 1 1786
= 15910 18091
= 15909 1
* 17221 17601
* 10888 17221
= 18095 1
+ 17544 17686
+ 17546 1
+ 12353 1
+ 3968 18099
= 18098 18100
+ 17210 1
+ 3979 8
= 18102 18103
all 18104
spec 23 64 3306
spec 18105 17543 18106
spec 18101 17686 18107
* 2570 17601
+ 17602 18109
* 10584 17221
+ 17603 18111
= 18112 1
+ 17544 18109
+ 17546 18111
= 18115 18098
= 18111 1
+ 17153 17685
+ 10585 1
+ 1 10585
= 18119 18120
spec 15 17153 3306
spec 18121 17685 18122
* 2570 5932
+ 17024 18124
* 10584 2570
+ 10893 18126
= 18127 1
+ 17153 18124
+ 10585 18126
= 18130 18119
= 18126 1
* 5 17400
* 5 16528
* 17 18134
= 18135 1
* 64 16499
spec 17200 16499 17201
* 59 16499
* 69 16528
* 1 16528
= 18140 18141
refl 18139
law 18143
subst 18142 59 64 17236 18144
= 1 18140
spec 84 16499 17241
subst 18146 18139 18133 18147 18144
subst 18136 18139 18137 18145 18148
subst 18136 18137 17685 18138 18149
* 584 5932
* 5 18151
* 591 2570
* 17 18153
= 18154 70
= 18153 1
* 1 17361
* 5 17363
= 18158 59
refl 18157
law 18160
subst 18159 17361 16499 17366 18161
* 6968 274
spec 17417 274 17418
* 9185 274
* 9187 584
= 18166 6968
refl 18165
law 18168
subst 18167 9185 6968 9190 18169
= 1 18166
spec 10619 274 17428
subst 18171 18165 18151 18172 18169
subst 18156 18165 18163 18170 18173
subst 18156 18163 18157 18164 18174
subst 18156 18157 17400 18162 18175
refl 18152
law 18177
subst 18155 18151 17400 18176 18178
spec 12566 5932 12567
subst 18132 18152 18133 18179 18180
subst 18132 18133 17685 18150 18181
refl 18129
law 18183
subst 18131 18124 17685 18182 18184
+ 1 18126
= 18127 18186
refl 18125
law 18188
subst 18187 17024 17153 17252 18189
subst 18128 18129 18118 18185 18190
* 10584 8
+ 10893 12564
= 18192 18193
* 6873 8
* 6873 5
+ 18196 10848
= 18195 18197
all 18198
spec 74 2570 3306
spec 18199 1 18200
spec 18194 5932 18201
subst 18117 18125 18118 18191 18202
subst 18117 18118 17686 18123 18203
refl 18114
law 18205
subst 18116 18109 17686 18204 18206
+ 1 18111
= 18112 18208
refl 18110
law 18210
subst 18209 17602 17544 17636 18211
subst 18113 18114 18097 18207 18212
spec 17264 17601 17265
subst 18096 18110 18097 18213 18214
subst 18096 18097 17688 18108 18215
* 17221 15372
* 10888 1073
= 18218 17262
refl 18217
law 18220
subst 18219 15372 17601 17661 18221
* 1 1073
= 15909 18223
refl 15373
law 18225
subst 18224 1073 17221 17291 18226
subst 18093 18217 18094 18222 18227
subst 18093 18094 17688 18216 18228
refl 15374
law 18230
subst 18092 15373 17688 18229 18231
subst 15911 18082 17690 18090 18232
subst 15911 17690 16520 18081 18233
subst 15911 16520 15918 17683 18234
subst 15911 15918 6413 16495 18235
mp 15375 15908 18236
mp 15371 3306 18237
intro 18238
gen 18239
mp 10468 10469 18240
intro 18241
dne 18242
mp 15339 3306 18243
intro 18244
gen 18245
mp 10468 10469 18246
intro 18247
dne 18248
mp 15306 3306 18249
intro 18250
gen 18251
mp 10468 10469 18252
intro 18253
dne 18254
intro 18255
intro 18256
intro 18257
gen 18258
gen 18259
gen 18260
gen 18261
gen 18262
mp 1824 15281 18263
intro 18264
mp 1311 3306 3306
intro 18266
intro 18267
mp 1313 3306 18268
intro 18269
dne 18270
spec 1206 112 3306
mp 1134 18272 3306
intro 18273
mp 1208 18271 18274
= 14930 112
= 14931 127
* 8134 591
= 18278 274
* 8148 762
= 18280 584
* 17361 795
= 18282 1
= 1 591
= 3191 1222
imp 18285 89
all 18286
imp 18287 89
+ 1227 795
= 17 18289
imp 18290 89
all 18291
imp 18292 89
imp 18293 89
imp 18288 18294
imp 18295 89
imp 18296 89
imp 1218 18297
imp 18298 89
imp 18299 89
imp 254 18300
imp 18301 89
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
all 18306
imp 18307 89
= 3635 3054
imp 18309 89
all 18310
imp 18311 89
+ 3059 994
= 17 18313
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
imp 18312 18318
imp 18319 89
imp 18320 89
imp 3051 18321
imp 18322 89
imp 18323 89
imp 254 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
= 737 3054
imp 18333 89
all 18334
imp 18335 89
+ 3059 112
= 17 18337
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 18336 18342
imp 18343 89
imp 18344 89
imp 3051 18345
imp 18346 89
imp 18347 89
imp 254 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
imp 18353 89
all 18354
imp 18355 89
= 591 1
imp 18356 18357
imp 18332 18358
= 737 3212
imp 18360 89
all 18361
imp 18362 89
+ 3217 112
= 17 18364
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
imp 18363 18369
imp 18370 89
imp 18371 89
imp 3209 18372
imp 18373 89
imp 18374 89
imp 254 18375
imp 18376 89
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
all 18381
imp 18382 89
imp 18383 104
imp 4376 18384
all 18385
spec 1541 994 3306
spec 18386 584 18387
spec 18359 17 18388
mp 18308 18389 3306
mp 1247 18390 3306
refl 584
law 18392
subst 18284 584 17 18391 18393
* 5932 795
= 18395 112
= 1 584
= 3031 1259
imp 18398 89
all 18399
imp 18400 89
+ 1264 762
= 17 18402
imp 18403 89
all 18404
imp 18405 89
imp 18406 89
imp 18401 18407
imp 18408 89
imp 18409 89
imp 1255 18410
imp 18411 89
imp 18412 89
imp 254 18413
imp 18414 89
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
= 737 1222
imp 18422 89
all 18423
imp 18424 89
+ 1227 112
= 17 18426
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
imp 18425 18431
imp 18432 89
imp 18433 89
imp 1218 18434
imp 18435 89
imp 18436 89
imp 254 18437
imp 18438 89
imp 18439 89
all 18440
imp 18441 89
imp 18442 89
all 18443
imp 18444 89
imp 18445 8136
imp 18308 18446
imp 18356 104
imp 4051 18448
all 18449
spec 1541 795 3306
spec 18450 274 18451
spec 18447 5 18452
mp 18421 18453 3306
mp 1284 18454 3306
refl 274
law 18456
subst 18397 274 5 18455 18457
* 70 795
= 18459 112
= 1197 1613
imp 18461 89
all 18462
imp 18463 89
+ 1618 591
= 17 18465
imp 18466 89
all 18467
imp 18468 89
imp 18469 89
imp 18464 18470
imp 18471 89
imp 18472 89
imp 1610 18473
imp 18474 89
imp 18475 89
imp 254 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
= 3031 1578
imp 18485 89
all 18486
imp 18487 89
+ 1583 762
= 17 18489
imp 18490 89
all 18491
imp 18492 89
imp 18493 89
imp 18488 18494
imp 18495 89
imp 18496 89
imp 1575 18497
imp 18498 89
imp 18499 89
imp 254 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 18505 89
all 18506
imp 18507 89
imp 11941 6597
imp 18508 18509
imp 11885 104
imp 1284 18511
all 18512
spec 1541 591 3306
spec 18513 127 18514
spec 18510 1 18515
mp 18484 18516 3306
= 634 3812
imp 18518 89
all 18519
imp 18520 89
+ 3817 127
= 17 18522
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 18521 18527
imp 18528 89
imp 18529 89
imp 9441 18530
imp 18531 89
imp 18532 89
imp 254 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
+ 795 591
= 1209 18542
= 6355 10787
= 127 762
imp 18544 18545
= 11829 13
= 274 5
imp 18547 18548
all 18549
spec 46 112 3306
spec 18550 591 18551
spec 18546 795 18552
+ 994 127
= 18554 1
+ 994 762
= 1 18556
refl 18542
law 18558
subst 18557 18542 994 3306 18559
subst 18555 994 18542 18560 3306
mp 18543 18553 18561
subst 18541 112 591 18562 3306
mp 9478 18517 18563
subst 9572 127 1 18564 9594
subst 18460 1 127 18565 3306
subst 18396 5 274 18458 18566
subst 18283 17 584 18394 18567
intro 18568
mp 1286 3306 3306
intro 18570
intro 18571
mp 1288 3306 18572
intro 18573
dne 18574
mp 1286 18569 18575
intro 18576
mp 1099 3306 3306
intro 18578
intro 18579
mp 1288 3306 18580
intro 18581
dne 18582
mp 1099 18577 18583
intro 18584
mp 1289 3306 3306
intro 18586
intro 18587
mp 1291 3306 18588
intro 18589
dne 18590
mp 1289 18585 18591
intro 18592
mp 1284 3306 3306
intro 18594
intro 18595
mp 1291 3306 18596
intro 18597
dne 18598
mp 1284 18593 18599
intro 18600
mp 1292 3306 3306
intro 18602
intro 18603
mp 1294 3306 18604
intro 18605
dne 18606
mp 1292 18601 18607
intro 18608
mp 1247 3306 3306
intro 18610
intro 18611
mp 1294 3306 18612
intro 18613
dne 18614
mp 1247 18609 18615
intro 18616
mp 1295 3306 3306
intro 18618
intro 18619
mp 1297 3306 18620
intro 18621
dne 18622
mp 1295 18617 18623
intro 18624
mp 1210 3306 3306
intro 18626
intro 18627
mp 1297 3306 18628
intro 18629
dne 18630
mp 1210 18625 18631
intro 18632
mp 1298 18633 3306
mp 18281 3306 18634
intro 18635
gen 18636
mp 1300 3306 18637
intro 18638
dne 18639
mp 18279 3306 18640
intro 18641
gen 18642
mp 1303 3306 18643
intro 18644
dne 18645
mp 18277 3306 18646
intro 18647
gen 18648
mp 1306 3306 18649
intro 18650
dne 18651
mp 18276 3306 18652
intro 18653
gen 18654
mp 1309 18275 18655
intro 18656
dne 18657
intro 18658
intro 18659
intro 18660
intro 18661
intro 18662
gen 18663
gen 18664
gen 18665
gen 18666
gen 18667
gen 18668
gen 18669
mp 1554 18265 18670
intro 18671
imp 15215 104
imp 3426 18673
all 18674
all 18675
imp 1541 18676
all 18677
imp 1441 104
imp 1382 18679
all 18680
all 18681
ind 1541
spec 1443 5 3306
mp 1382 18684 3306
subst 6492 51 1 15199 18685
intro 18686
intro 18687
gen 18688
gen 18689
mp 18682 18683 18690
= 17 378
imp 18692 89
imp 1099 18693
imp 18694 89
imp 18695 89
all 18696
imp 3475 6771
imp 18698 89
imp 18699 89
imp 254 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
all 18706
imp 18707 89
= 5 643
imp 18709 89
imp 8023 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18708 18715
spec 1512 17 3306
spec 18716 5 18717
mp 3426 18718 3306
= 17 643
imp 18720 89
imp 8023 18721
imp 18722 89
imp 18723 89
all 18724
imp 2858 6811
imp 18726 89
imp 18727 89
imp 254 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
imp 18733 89
all 18734
imp 18735 89
= 5 15372
imp 18737 89
imp 10466 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 18736 18743
spec 1512 112 3306
spec 18744 5 18745
mp 3503 18746 3306
= 7159 1
mp 18720 3306 3306
intro 18749
intro 18750
mp 18722 3306 18751
intro 18752
dne 18753
subst 7061 17 643 18754 7069
= 7159 15372
imp 10466 6492
imp 1030 18757
imp 11324 104
imp 1920 18759
all 18760
spec 18761 5 3306
spec 18758 1 18762
= 112 640
imp 18764 89
imp 1065 18765
mp 1065 3306 3306
intro 18767
intro 18768
mp 18766 3306 18769
intro 18770
dne 18771
mp 1065 18763 18772
mp 8023 3306 3306
intro 18774
intro 18775
mp 18722 3306 18776
intro 18777
dne 18778
mp 8023 18773 18779
refl 640
law 18781
subst 18756 5 1 18780 18782
subst 18748 643 17 18755 18783
mp 18764 3306 3306
intro 18785
intro 18786
mp 18766 3306 18787
intro 18788
dne 18789
subst 5650 640 17 18784 18790
mp 7059 3306 18791
intro 18792
gen 18793
mp 18725 18747 18794
intro 18795
dne 18796
mp 37 3306 18797
intro 18798
gen 18799
mp 18697 18719 18800
intro 18801
dne 18802
intro 18803
intro 18804
gen 18805
gen 18806
intro 18807
gen 18808
mp 18678 18691 18809
mp 1542 18672 18810
intro 18811
imp 18697 89
= 112 643
imp 18814 89
imp 8023 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
= 127 15372
imp 18821 89
imp 10466 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
spec 18825 1 3306
= 584 916
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
imp 915 18833
imp 18834 89
imp 7211 18835
imp 1069 18836
all 18837
all 18838
imp 18839 7235
imp 18840 89
imp 18841 89
imp 7204 18842
imp 18843 89
imp 18844 89
all 18845
imp 18846 89
spec 8021 17 3306
= 911 7260
imp 18849 89
all 18850
imp 18851 89
+ 7265 909
= 274 18853
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
imp 18852 18858
imp 18859 89
imp 819 18860
imp 1472 18861
all 18862
all 18863
imp 18864 7174
imp 18865 89
imp 18866 89
imp 7258 18867
imp 18868 89
spec 18845 5 3306
+ 3812 1
= 18871 7303
imp 18872 89
all 18873
imp 18874 89
+ 7308 2288
= 584 18876
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
imp 18875 18881
imp 18882 89
imp 7301 18883
imp 7288 18884
= 911 7320
imp 18886 89
all 18887
imp 18888 89
+ 7325 909
= 591 18890
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 18889 18895
imp 18896 89
imp 600 18897
imp 2855 18898
all 18899
spec 18900 5 3306
spec 18885 1 18901
mp 2680 18902 7365
mp 819 18903 3306
intro 18904
intro 18905
gen 18906
gen 18907
mp 18864 3306 18908
mp 7173 18909 3306
intro 18910
mp 18866 7284 18911
intro 18912
mp 18869 18870 18913
intro 18914
mp 18847 18848 18915
intro 18916
mp 8023 3306 18917
+ 1477 1
= 18919 7383
imp 18920 89
all 18921
imp 18922 89
+ 7388 1476
= 112 18924
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
imp 18923 18929
imp 18930 89
spec 7437 643 7506
mp 7408 18932 3306
+ 1074 1
= 18934 7410
imp 18935 89
all 18936
imp 18937 89
+ 7415 1073
= 127 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18938 18944
imp 18945 89
imp 7531 18946
imp 7516 18947
imp 2680 18861
all 18949
spec 18950 127 3306
spec 18948 1 18951
mp 7512 18952 7550
mp 7173 18953 3306
mp 18931 18933 18954
mp 18814 18918 18955
intro 18956
mp 18817 18828 18957
intro 18958
mp 18827 3306 18959
intro 18960
gen 18961
mp 7175 7189 18962
intro 18963
dne 18964
intro 18965
mp 1458 3306 7567
intro 18967
dne 18968
mp 1456 18966 18969
intro 18970
mp 955 3306 3306
intro 18972
intro 18973
mp 1458 3306 18974
intro 18975
dne 18976
mp 955 18971 18977
intro 18978
mp 1459 3306 3306
intro 18980
intro 18981
mp 1461 3306 18982
intro 18983
dne 18984
mp 1459 18979 18985
intro 18986
mp 1461 3306 7591
intro 18988
dne 18989
mp 254 18987 18990
intro 18991
mp 1462 18992 3306
mp 18820 3306 18993
intro 18994
gen 18995
mp 1464 3306 18996
intro 18997
dne 18998
mp 18813 3306 18999
intro 19000
gen 19001
mp 1467 3306 19002
intro 19003
dne 19004
intro 19005
gen 19006
gen 19007
mp 1513 18812 19008
intro 19009
mp 1431 3306 7748
intro 19011
dne 19012
mp 1429 7745 19013
intro 19014
mp 927 3306 3306
intro 19016
intro 19017
mp 1431 3306 19018
intro 19019
dne 19020
mp 927 19015 19021
intro 19022
mp 1432 3306 3306
intro 19024
intro 19025
mp 1434 3306 19026
intro 19027
dne 19028
mp 1432 19023 19029
intro 19030
mp 1434 3306 7591
intro 19032
dne 19033
mp 254 19031 19034
intro 19035
mp 1435 19036 3306
mp 7661 3306 19037
intro 19038
gen 19039
mp 1437 3306 19040
intro 19041
dne 19042
mp 7660 3306 19043
intro 19044
gen 19045
mp 1440 3306 19046
intro 19047
dne 19048
intro 19049
gen 19050
mp 1444 19010 19051
intro 19052
imp 204 89
spec 631 1 3306
spec 630 5 19055
mp 19054 19056 3306
mp 186 3306 19057
intro 19058
dne 19059
intro 19060
gen 19061
gen 19062
mp 1417 19053 19063
intro 19064
* 55 51
= 19066 1
= 5460 5
= 5471 17
= 19066 5
imp 7825 1331
imp 1170 1391
imp 19072 89
imp 19073 89
imp 7831 19074
imp 19075 89
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
all 19086
imp 19087 89
imp 7830 19088
imp 19089 89
imp 19071 19090
imp 19091 89
imp 19070 19092
imp 1502 19093
imp 938 19094
imp 1537 19095
imp 19069 19096
= 1333 112
imp 2525 1331
imp 1896 1391
imp 19100 89
imp 19101 89
imp 2531 19102
imp 19103 89
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 2530 19116
imp 19117 89
imp 19099 19118
imp 19119 89
imp 1384 19120
imp 1099 19121
imp 1382 19122
imp 13258 19123
imp 19098 19124
all 19125
+ 0 127
= 19127 127
imp 6448 1331
imp 1603 1391
imp 19130 89
imp 19131 89
imp 6454 19132
imp 19133 89
imp 19134 89
all 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 6453 19146
imp 19147 89
imp 19129 19148
imp 19149 89
imp 1384 19150
imp 8023 19151
imp 1382 19152
imp 1358 19153
imp 19128 19154
all 19155
all 19156
imp 6518 1331
imp 2754 1391
imp 19159 89
imp 19160 89
imp 6524 19161
imp 19162 89
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 6523 19175
imp 19176 89
imp 19158 19177
imp 19178 89
imp 1384 19179
imp 1099 19180
imp 1382 19181
imp 1030 19182
imp 7800 19183
all 19184
all 19185
all 19186
imp 7875 1202
imp 1382 1290
imp 19189 89
imp 19190 89
imp 1247 19191
imp 19192 89
imp 19193 89
imp 7881 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 7880 19208
imp 19209 89
imp 19188 19210
imp 19211 89
imp 1196 19212
imp 1099 19213
imp 1382 19214
imp 1170 19215
imp 7831 19216
all 19217
all 19218
all 19219
all 19220
spec 14877 0 14878
spec 19221 51 19222
spec 19187 5 19223
spec 19157 1 19224
spec 19126 51 19225
spec 19097 1 19226
spec 3 5 3306
mp 19068 19227 19228
mp 952 19229 3306
mp 938 19230 3306
mp 952 19231 3306
* 240 51
= 19233 1
= 19233 52
refl 19066
law 19236
subst 19235 55 1 17650 19237
subst 19234 52 1 9152 19238
mp 19067 19232 19239
mp 7821 3306 19240
intro 19241
gen 19242
mp 987 13165 19243
intro 19244
dne 19245
gen 19246
mp 1413 19065 19247
intro 19248
spec 181 584 3306
= 3031 5
imp 19251 89
all 19252
imp 19253 89
imp 5444 19254
imp 3035 19255
imp 108 9022
imp 8105 19257
all 19258
spec 125 861 3306
spec 19259 274 19260
spec 19256 584 19261
mp 1201 19262 3306
mp 1208 19263 18274
mp 14806 19250 19264
intro 19265
dne 19266
intro 19267
mp 1203 3306 19268
+ 762 584
= 19270 795
imp 11324 8724
imp 19272 89
imp 19273 89
imp 2778 19274
imp 19275 89
imp 19276 89
imp 2754 19277
imp 19278 89
imp 19279 89
imp 19271 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
spec 1308 112 3306
+ 591 274
= 19293 762
= 1197 1578
imp 19295 89
all 19296
imp 19297 89
+ 1583 591
= 17 19299
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
imp 19298 19304
imp 19305 89
imp 19306 89
imp 1575 19307
imp 19308 89
imp 19309 89
imp 254 19310
imp 19311 89
imp 19312 89
all 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 16155 89
imp 10466 19319
imp 19320 89
imp 19321 89
imp 1638 19322
imp 19323 89
imp 19324 89
imp 19318 19325
imp 19326 89
imp 19327 89
imp 19294 19328
imp 19329 89
imp 19330 89
all 19331
imp 19332 89
imp 19333 89
all 19334
imp 19335 89
spec 19289 17 3306
imp 16147 89
imp 8023 19338
imp 19339 89
imp 19340 89
imp 1170 19341
imp 19342 89
imp 19343 89
imp 8224 19344
imp 19345 89
imp 19346 89
imp 8541 19347
imp 19348 89
imp 19349 89
all 19350
imp 19351 89
spec 19334 5 3306
spec 19350 1 3306
mp 1134 3306 3306
mp 1170 3306 3306
mp 1196 18578 3306
intro 19357
mp 1717 13074 19358
intro 19359
mp 1834 19356 19360
intro 19361
mp 1837 19355 19362
intro 19363
mp 1840 19354 19364
intro 19365
mp 19352 19353 19366
intro 19367
mp 19336 19337 19368
intro 19369
mp 19291 19292 19370
intro 19371
intro 19372
mp 1311 19269 19373
intro 19374
intro 19375
intro 19376
intro 19377
intro 19378
intro 19379
gen 19380
gen 19381
gen 19382
gen 19383
gen 19384
gen 19385
gen 19386
mp 1326 19249 19387
intro 19388
mp 991 3306 13151
spec 181 5 3306
spec 7359 1 7360
spec 5485 5 19392
mp 186 19393 3306
mp 204 19394 3306
mp 14659 19391 19395
intro 19396
dne 19397
intro 19398
mp 1126 19390 19399
intro 19400
intro 19401
gen 19402
gen 19403
mp 1132 19389 19404
intro 19405
imp 1468 89
all 19407
imp 19408 89
imp 988 19409
all 19410
imp 1441 89
all 19412
imp 19413 89
ind 988
spec 19412 51 3306
mp 938 19416 3306
intro 19417
mp 19414 19415 19418
imp 15215 89
all 19420
imp 19421 89
spec 19420 58 3306
s 6105
+ 19424 1
= 19425 2685
imp 19426 89
all 19427
imp 19428 89
+ 2690 6105
= 17 19430
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
imp 19429 19435
imp 19436 89
imp 19437 89
imp 3402 19438
imp 19439 89
imp 19440 89
imp 254 19441
imp 19442 89
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
all 19447
imp 19448 89
imp 1502 19449
spec 984 5 3306
spec 19450 1 19451
mp 952 19452 3306
mp 982 19423 19453
intro 19454
mp 19422 3306 19455
intro 19456
gen 19457
mp 987 3306 19458
intro 19459
dne 19460
intro 19461
gen 19462
mp 19411 19419 19463
mp 989 19406 19464
intro 19465
* 635 127
s 19467
+ 19468 1
= 19469 2685
imp 19470 89
all 19471
imp 19472 89
+ 2690 19467
= 17 19474
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
imp 19473 19479
imp 19480 89
imp 19481 89
imp 3402 19482
imp 19483 89
imp 19484 89
imp 254 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
imp 19490 89
all 19491
imp 19492 89
* 861 274
s 19494
+ 19495 1
= 19496 3478
imp 19497 89
all 19498
imp 19499 89
+ 3483 19494
= 17 19501
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
imp 19500 19506
imp 19507 89
imp 19508 89
imp 3475 19509
imp 19510 89
imp 19511 89
imp 254 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
= 7 453
imp 19521 89
all 19522
imp 19523 89
* 1 453
+ 19525 5
= 584 19526
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
imp 19524 19531
imp 19532 89
imp 19533 273
imp 3472 19534
all 19535
all 19536
imp 19537 89
imp 19508 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
all 19544
imp 600 273
imp 2855 19546
all 19547
all 19548
imp 19549 89
imp 6810 19550
imp 19551 89
imp 19552 89
all 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
* 373 17
= 795 764
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
imp 761 19564
imp 19565 89
imp 19566 273
imp 755 19567
all 19568
all 19569
imp 19570 89
imp 751 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
all 19577
imp 19578 89
all 19579
all 19580
spec 787 5 3306
spec 19581 1 19582
spec 785 373 19583
spec 19558 19559 19584
* 1038 584
s 19586
+ 19587 1
= 19588 2861
imp 19589 89
all 19590
imp 19591 89
+ 2866 19586
= 17 19593
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
imp 19592 19598
imp 19599 89
imp 19600 89
imp 2858 19601
imp 19602 89
imp 19603 89
imp 254 19604
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
all 19610
imp 19611 89
* 1003 591
s 19613
+ 19614 1
= 19615 5670
imp 19616 89
all 19617
imp 19618 89
+ 5675 19613
= 17 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 19619 19625
imp 19626 89
imp 19627 89
imp 14002 19628
imp 19629 89
imp 19630 89
imp 254 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
all 19637
imp 19638 89
= 112 247
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 245 19644
imp 19645 89
= 274 916
imp 19647 89
all 19648
imp 19649 89
imp 19650 89
imp 915 19651
imp 19652 89
imp 7182 19653
imp 2855 19654
all 19655
all 19656
= 112 19593
imp 19658 89
all 19659
imp 19660 89
imp 19661 89
imp 19592 19662
imp 19663 89
imp 19664 89
imp 19657 19665
imp 19666 89
imp 19667 89
imp 19646 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
spec 19637 5 3306
spec 19671 1 3306
= 239 7690
imp 19676 89
all 19677
imp 19678 89
+ 7695 51
= 127 19680
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
imp 19679 19685
imp 19686 89
= 231 861
imp 19688 89
all 19689
imp 19690 89
= 231 1038
imp 19692 89
all 19693
imp 19694 89
* 51 127
s 19696
= 7 19697
imp 19698 89
all 19699
imp 19700 89
* 1 19697
+ 19702 5
= 274 19703
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 19701 19708
imp 19709 89
imp 19710 7685
imp 19695 19711
spec 19536 0 3306
spec 19712 51 19713
spec 314 274 3306
mp 19691 19714 19715
mp 19687 19716 3306
mp 254 3306 19717
= 5 591
imp 19719 89
* 278 274
s 19721
= 911 19722
imp 19723 89
all 19724
imp 19725 89
* 1 19722
+ 19727 909
= 584 19728
imp 19729 89
all 19730
imp 19731 89
imp 19732 89
imp 19726 19733
imp 19734 89
= 13989 1003
imp 19736 89
all 19737
imp 19738 89
= 13306 1143
imp 19740 89
all 19741
imp 19742 89
* 3372 584
s 19744
= 7 19745
imp 19746 89
all 19747
imp 19748 89
* 1 19745
+ 19750 5
= 591 19751
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
imp 19749 19756
imp 19757 89
* 3372 127
s 19759
= 7 19760
imp 19761 89
all 19762
imp 19763 89
* 1 19760
+ 19765 5
= 274 19766
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
imp 19764 19771
imp 19772 89
imp 19758 19773
imp 19743 19774
imp 771 19533
imp 5664 19776
all 19777
spec 19778 6 3306
spec 19775 58 19779
= 13306 6
imp 19781 89
all 19782
imp 19783 89
imp 3018 19784
spec 175 6 3306
spec 19785 591 19786
mp 1069 19787 3306
mp 19739 19780 19788
* 373 584
s 19790
= 7 19791
imp 19792 89
all 19793
imp 19794 89
* 1 19791
+ 19796 5
= 591 19797
imp 19798 89
all 19799
imp 19800 89
imp 19801 89
imp 19795 19802
imp 19803 89
= 18871 19745
imp 19805 89
all 19806
imp 19807 89
+ 19750 2288
= 591 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 19808 19814
imp 19815 89
imp 19804 19816
imp 5413 19817
* 278 591
s 19819
= 911 19820
imp 19821 89
all 19822
imp 19823 89
* 1 19820
+ 19825 909
= 762 19826
imp 19827 89
all 19828
imp 19829 89
imp 19830 89
imp 19824 19831
imp 19832 89
imp 771 19833
imp 998 19834
all 19835
spec 19836 5 3306
spec 19818 1 19837
mp 1069 19838 3306
all 19778
imp 2017 805
all 19841
all 19842
= 737 1143
imp 19844 89
all 19845
imp 19846 89
imp 696 19804
imp 19847 19848
imp 19843 19849
* 168 795
s 19851
= 7 19852
imp 19853 89
all 19854
imp 19855 89
* 1 19852
+ 19857 5
= 994 19858
imp 19859 89
all 19860
imp 19861 89
imp 19862 89
imp 19856 19863
imp 19864 89
imp 19865 771
imp 1683 19866
all 19867
all 19868
imp 19533 771
imp 5664 19870
imp 19869 19871
all 19872
* 168 994
s 19874
= 7 19875
imp 19876 89
all 19877
imp 19878 89
* 1 19875
+ 19880 5
= 1135 19881
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
imp 19879 19886
imp 19887 89
imp 19888 804
imp 583 19889
all 19890
all 19891
imp 600 804
imp 812 19893
imp 19892 19894
all 19895
all 19896
* 168 1135
s 19898
= 7 19899
imp 19900 89
all 19901
imp 19902 89
* 1 19899
+ 19904 5
= 1256 19905
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 19903 19910
imp 19911 89
= 994 593
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
imp 590 19917
imp 19918 89
imp 19912 19919
imp 583 19920
all 19921
all 19922
= 762 715
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
imp 713 19928
imp 19929 89
imp 19930 19865
imp 812 19931
imp 19923 19932
all 19933
all 19934
all 19935
* 168 1256
s 19937
= 7 19938
imp 19939 89
all 19940
imp 19941 89
* 1 19938
+ 19943 5
= 1219 19944
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
imp 19942 19949
imp 19950 89
imp 19951 600
imp 583 19952
all 19953
all 19954
imp 819 19888
imp 812 19956
imp 19955 19957
all 19958
all 19959
all 19960
all 19961
= 1248 797
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
imp 794 19967
imp 19968 89
imp 19969 600
imp 583 19970
all 19971
all 19972
= 1256 593
imp 19974 89
all 19975
imp 19976 89
imp 19977 89
imp 590 19978
imp 19979 89
imp 819 19980
imp 812 19981
imp 19973 19982
all 19983
all 19984
all 19985
all 19986
all 19987
spec 828 274 3306
spec 19988 127 19989
spec 19962 112 19990
spec 19936 17 19991
spec 19897 1038 19992
spec 19873 5 19993
spec 19850 1 19994
mp 19840 19995 3306
mp 3472 19996 3306
mp 273 19997 3306
mp 19533 19839 19998
mp 19735 19789 19999
intro 20000
imp 6492 89
imp 20002 3018
imp 121 20003
spec 210 5 3306
spec 20004 591 20005
= 737 6
imp 20007 89
all 20008
imp 20009 89
imp 20010 121
spec 342 5 3306
spec 20011 591 20012
mp 3472 20013 3306
mp 3951 20006 20014
mp 19720 20015 3306
mp 1069 20001 20016
mp 923 3306 20017
intro 20018
* 6 17
s 20020
+ 20021 1
s 6
* 20023 127
s 20024
= 20022 20025
imp 20026 89
all 20027
imp 20028 89
* 1 20025
+ 20030 20020
= 274 20031
imp 20032 89
all 20033
imp 20034 89
imp 20035 89
imp 20029 20036
imp 20037 89
subst 5946 5 591 3306 5954
+ 1145 1
* 2021 127
s 20041
= 20040 20042
imp 20043 89
all 20044
imp 20045 89
* 1 20042
+ 20047 1144
= 274 20048
imp 20049 89
all 20050
imp 20051 89
imp 20052 89
imp 20046 20053
imp 20054 89
= 7 15376
imp 20056 89
all 20057
imp 20058 89
* 1 15376
+ 20060 5
= 127 20061
imp 20062 89
all 20063
imp 20064 89
imp 20065 89
imp 20059 20066
imp 20067 89
= 1197 15376
imp 20069 89
all 20070
imp 20071 89
+ 20060 591
= 127 20073
imp 20074 89
all 20075
imp 20076 89
imp 20077 89
imp 20072 20078
imp 20079 89
= 3031 15402
imp 20081 89
all 20082
imp 20083 89
* 1 15402
+ 20085 762
= 274 20086
imp 20087 89
all 20088
imp 20089 89
imp 20090 89
imp 20084 20091
imp 20092 89
= 7 15402
imp 20094 89
all 20095
imp 20096 89
+ 20085 5
= 274 20098
imp 20099 89
all 20100
imp 20101 89
imp 20102 89
imp 20097 20103
imp 20104 89
imp 20105 18357
imp 20093 20106
= 169 10984
imp 20108 89
all 20109
imp 20110 89
* 1 10984
+ 20112 17
= 584 20113
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
imp 20111 20118
imp 20119 89
= 7 10984
imp 20121 89
all 20122
imp 20123 89
+ 20112 5
= 584 20125
imp 20126 89
all 20127
imp 20128 89
imp 20129 89
imp 20124 20130
imp 20131 89
imp 20132 104
imp 20120 20133
all 20134
= 169 19791
imp 20136 89
all 20137
imp 20138 89
+ 19796 17
= 591 20140
imp 20141 89
all 20142
imp 20143 89
imp 20144 89
imp 20139 20145
imp 20146 89
imp 19804 104
imp 20147 20148
all 20149
all 20150
= 762 534
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 532 20156
imp 20157 89
= 762 689
imp 20159 89
all 20160
imp 20161 89
imp 20162 89
imp 688 20163
imp 20164 89
imp 20165 104
imp 20158 20166
all 20167
all 20168
all 20169
spec 702 112 3306
spec 20170 17 20171
spec 20151 591 20172
spec 20135 584 20173
spec 20107 1 20174
* 1003 274
s 20176
= 1197 20177
imp 20178 89
all 20179
imp 20180 89
* 1 20177
+ 20182 591
= 584 20183
imp 20184 89
all 20185
imp 20186 89
imp 20187 89
imp 20181 20188
imp 20189 89
= 3031 1003
imp 20191 89
all 20192
imp 20193 89
= 3191 1143
imp 20195 89
all 20196
imp 20197 89
* 1143 584
s 20199
= 7 20200
imp 20201 89
all 20202
imp 20203 89
* 1 20200
+ 20205 5
= 591 20206
imp 20207 89
all 20208
imp 20209 89
imp 20210 89
imp 20204 20211
imp 20212 89
imp 20213 20105
imp 20198 20214
spec 19778 591 3306
spec 20215 584 20216
spec 92 1038 3306
mp 20194 20217 20218
mp 20190 20219 3306
mp 20080 20175 20220
= 169 497
imp 20222 89
all 20223
imp 20224 89
* 1 497
+ 20226 17
= 274 20227
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 20225 20232
imp 20233 89
subst 20234 5 591 3306 3306
mp 20068 20221 20235
subst 20055 584 1 20236 3306
subst 20038 591 5 20039 20237
mp 923 3306 20238
intro 20239
mp 19720 20019 20240
intro 20241
dne 20242
intro 20243
intro 20244
gen 20245
gen 20246
mp 3475 3306 20247
mp 19508 20248 3306
intro 20249
mp 19511 19718 20250
intro 20251
mp 19514 19675 20252
intro 20253
mp 19673 19674 20254
intro 20255
intro 20256
mp 19537 3306 3306
intro 20258
intro 20259
mp 19539 3306 20260
intro 20261
dne 20262
mp 19537 20257 20263
intro 20264
mp 19508 3306 3306
intro 20266
intro 20267
mp 19539 3306 20268
intro 20269
dne 20270
mp 19508 20265 20271
intro 20272
mp 19540 20273 3306
mp 19639 3306 20274
intro 20275
gen 20276
mp 19542 3306 20277
intro 20278
dne 20279
mp 19612 3306 20280
intro 20281
gen 20282
mp 19545 19585 20283
intro 20284
dne 20285
intro 20286
mp 751 3306 3306
intro 20288
intro 20289
mp 942 3306 20290
intro 20291
dne 20292
mp 751 20287 20293
intro 20294
mp 941 3306 3306
intro 20296
intro 20297
mp 942 3306 20298
intro 20299
dne 20300
mp 941 20295 20301
intro 20302
mp 943 3306 3306
intro 20304
intro 20305
mp 945 3306 20306
intro 20307
dne 20308
mp 943 20303 20309
intro 20310
mp 945 3306 7591
intro 20312
dne 20313
mp 254 20311 20314
intro 20315
mp 946 20316 3306
mp 19520 3306 20317
intro 20318
gen 20319
mp 948 3306 20320
intro 20321
dne 20322
mp 19493 3306 20323
intro 20324
gen 20325
mp 951 3306 20326
intro 20327
dne 20328
intro 20329
gen 20330
gen 20331
mp 985 19466 20332
intro 20333
= 51 247
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
imp 245 20339
imp 20340 89
= 51 266
imp 20342 89
all 20343
imp 20344 89
imp 20345 89
imp 264 20346
imp 20347 89
= 51 916
imp 20349 89
all 20350
imp 20351 89
imp 20352 89
imp 915 20353
imp 20354 89
imp 20348 20355
imp 258 20356
all 20357
all 20358
imp 20341 89
imp 20359 20360
imp 20361 89
imp 20362 89
imp 20341 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
spec 936 51 3306
s 7793
= 239 20370
imp 20371 89
all 20372
imp 20373 89
* 1 20370
+ 20375 51
= 51 20376
imp 20377 89
all 20378
imp 20379 89
imp 20380 89
imp 20374 20381
imp 20382 89
* 168 51
s 20384
= 7 20385
imp 20386 89
all 20387
imp 20388 89
* 1 20385
+ 20390 5
= 51 20391
imp 20392 89
all 20393
imp 20394 89
imp 20395 89
imp 20389 20396
imp 20397 89
* 278 51
s 20399
= 911 20400
imp 20401 89
all 20402
imp 20403 89
* 1 20400
+ 20405 909
= 51 20406
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
imp 20404 20411
imp 20412 89
imp 20398 20413
imp 258 20414
all 20415
all 20416
imp 20383 89
imp 20417 20418
imp 20419 89
imp 20420 89
imp 20383 20421
imp 20422 89
spec 20366 51 3306
+ 238 0
= 20425 20370
spec 20372 0 3306
= 20425 1
+ 51 51
= 1 20370
= 20370 1
= 1 20429
= 20429 1
+ 51 0
s 20434
= 20435 193
refl 20435
law 20437
subst 20436 20434 51 14536 20438
addS 51 0
law 20440
subst 20433 20435 238 20439 20441
refl 20429
law 20443
subst 20432 20429 238 20442 20444
= 20370 193
refl 20370
law 20447
subst 20446 7793 51 7794 20448
subst 20431 238 20429 20445 20449
subst 20430 20370 20429 20450 20448
+ 20429 0
add0 20429
law 20453
= 20425 5504
refl 20425
law 20456
subst 20455 238 20429 20445 20457
subst 20428 20452 20429 20454 20458
subst 20428 20429 20370 20451 20459
mp 20426 20427 20460
intro 20461
mp 20374 3306 20462
* 0 20370
+ 20464 51
= 51 20465
spec 20378 0 3306
= 1 20465
= 20465 1
+ 0 51
spec 3 51 3306
= 20465 5498
= 20464 1
* 0 20429
spec 49 20429 3306
= 20464 48
refl 20464
law 20477
subst 20476 20370 20429 20450 20478
subst 20473 20474 0 20475 20479
refl 20465
law 20481
subst 20472 20464 0 20480 20482
subst 20469 20470 51 20471 20483
subst 20468 20465 51 20484 20482
mp 20466 20467 20485
intro 20486
mp 20380 20463 20487
intro 20488
mp 20383 3306 20489
imp 97 3018
imp 7825 20491
spec 7359 0 7360
spec 20492 5 20493
mp 258 20494 3306
spec 97 5 3306
mp 7799 20495 20496
mp 14659 19391 20497
intro 20498
dne 20499
intro 20500
intro 20501
gen 20502
gen 20503
mp 20417 3306 20504
mp 20383 20505 20489
intro 20506
mp 20420 20490 20507
intro 20508
mp 20423 20424 20509
intro 20510
mp 20368 20369 20511
intro 20512
mp 938 20334 20513
intro 20514
imp 2617 89
all 20516
imp 20517 89
imp 906 20518
all 20519
imp 2599 89
all 20521
imp 20522 89
ind 906
spec 20521 51 3306
spec 309 1 3306
mp 309 20525 20526
intro 20527
mp 20523 20524 20528
imp 2710 89
all 20530
imp 20531 89
spec 20530 5153 3306
s 10578
+ 20534 1
= 20535 2685
imp 20536 89
all 20537
imp 20538 89
+ 2690 10578
= 17 20540
imp 20541 89
all 20542
imp 20543 89
imp 20544 89
imp 20539 20545
imp 20546 89
imp 20547 89
imp 2683 20548
imp 20549 89
imp 20550 89
imp 254 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 2647 20559
imp 755 3000
all 20561
all 20562
imp 20563 849
imp 20564 89
imp 20565 89
imp 254 20566
imp 20567 89
imp 20568 89
all 20569
imp 20570 89
imp 20571 89
all 20572
imp 20573 89
= 6847 874
imp 20575 89
all 20576
imp 20577 89
+ 879 5747
= 17 20579
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
imp 20578 20584
imp 20585 89
imp 20586 89
imp 5906 20587
imp 20588 89
imp 20589 89
imp 254 20590
imp 20591 89
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 20574 20598
all 20599
spec 902 17 3306
spec 20600 5 20601
spec 20560 1 20602
mp 860 20603 3306
mp 899 20533 20604
intro 20605
mp 20532 3306 20606
intro 20607
gen 20608
mp 905 3306 20609
intro 20610
dne 20611
intro 20612
gen 20613
mp 20520 20529 20614
gen 20615
mp 908 20515 20616
intro 20617
s 10557
+ 20619 1
= 20620 3478
imp 20621 89
all 20622
imp 20623 89
+ 3483 10557
= 17 20625
imp 20626 89
all 20627
imp 20628 89
imp 20629 89
imp 20624 20630
imp 20631 89
imp 20632 89
imp 6747 20633
imp 20634 89
imp 20635 89
imp 254 20636
imp 20637 89
imp 20638 89
all 20639
imp 20640 89
imp 20641 89
all 20642
imp 20643 89
imp 20632 19538
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
all 20650
spec 19558 5140 19584
s 10566
+ 20653 1
= 20654 2861
imp 20655 89
all 20656
imp 20657 89
+ 2866 10566
= 17 20659
imp 20660 89
all 20661
imp 20662 89
imp 20663 89
imp 20658 20664
imp 20665 89
imp 20666 89
imp 6787 20667
imp 20668 89
imp 20669 89
imp 254 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 20675 89
all 20676
imp 20677 89
s 12512
+ 20679 1
= 20680 5670
imp 20681 89
all 20682
imp 20683 89
+ 5675 12512
= 17 20685
imp 20686 89
all 20687
imp 20688 89
imp 20689 89
imp 20684 20690
imp 20691 89
imp 20692 89
imp 5667 20693
imp 20694 89
imp 20695 89
imp 254 20696
imp 20697 89
imp 20698 89
all 20699
imp 20700 89
imp 20701 89
all 20702
imp 20703 89
= 274 3146
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
imp 3145 20709
imp 20710 89
imp 7182 20711
imp 2855 20712
all 20713
all 20714
= 112 20659
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20658 20720
imp 20721 89
imp 20722 89
imp 20715 20723
imp 20724 89
imp 20725 89
imp 19646 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
spec 20702 5 3306
spec 20729 1 3306
= 2987 19722
imp 20734 89
all 20735
imp 20736 89
+ 19727 2985
= 584 20738
imp 20739 89
all 20740
imp 20741 89
imp 20742 89
imp 20737 20743
imp 20744 89
spec 19775 10605 19779
mp 19739 20746 19788
= 3141 19745
imp 20748 89
all 20749
imp 20750 89
+ 19750 3139
= 591 20752
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
imp 20751 20757
imp 20758 89
imp 19804 20759
imp 5413 20760
= 3272 19820
imp 20762 89
all 20763
imp 20764 89
+ 19825 3270
= 762 20766
imp 20767 89
all 20768
imp 20769 89
imp 20770 89
imp 20765 20771
imp 20772 89
imp 771 20773
imp 998 20774
all 20775
spec 20776 5 3306
spec 20761 1 20777
mp 1069 20778 3306
mp 19533 20779 19998
mp 20745 20747 20780
intro 20781
mp 1069 20782 20016
mp 2999 3306 20783
intro 20784
* 17 994
s 20786
+ 20787 1
= 20788 20025
imp 20789 89
all 20790
imp 20791 89
+ 20030 20786
= 274 20793
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 20792 20798
imp 20799 89
= 3141 20042
imp 20801 89
all 20802
imp 20803 89
+ 20047 3139
= 274 20805
imp 20806 89
all 20807
imp 20808 89
imp 20809 89
imp 20804 20810
imp 20811 89
subst 20812 584 1 20236 3306
subst 20800 591 5 20039 20813
mp 2999 3306 20814
intro 20815
mp 19720 20785 20816
intro 20817
dne 20818
intro 20819
intro 20820
gen 20821
gen 20822
mp 6747 3306 20823
mp 20632 20824 3306
intro 20825
mp 20635 19718 20826
intro 20827
mp 20638 20733 20828
intro 20829
mp 20731 20732 20830
intro 20831
intro 20832
mp 20645 3306 20260
intro 20834
dne 20835
mp 19537 20833 20836
intro 20837
mp 20632 3306 3306
intro 20839
intro 20840
mp 20645 3306 20841
intro 20842
dne 20843
mp 20632 20838 20844
intro 20845
mp 20646 20846 3306
mp 20704 3306 20847
intro 20848
gen 20849
mp 20648 3306 20850
intro 20851
dne 20852
mp 20678 3306 20853
intro 20854
gen 20855
mp 20651 20652 20856
intro 20857
dne 20858
intro 20859
mp 850 3306 20290
intro 20861
dne 20862
mp 751 20860 20863
intro 20864
mp 848 3306 3306
intro 20866
intro 20867
mp 850 3306 20868
intro 20869
dne 20870
mp 848 20865 20871
intro 20872
mp 851 3306 3306
intro 20874
intro 20875
mp 853 3306 20876
intro 20877
dne 20878
mp 851 20873 20879
intro 20880
mp 853 3306 7591
intro 20882
dne 20883
mp 254 20881 20884
intro 20885
mp 854 20886 3306
mp 20644 3306 20887
intro 20888
gen 20889
mp 856 3306 20890
intro 20891
dne 20892
mp 6744 3306 20893
intro 20894
gen 20895
mp 859 3306 20896
intro 20897
dne 20898
intro 20899
gen 20900
gen 20901
gen 20902
mp 903 20618 20903
intro 20904
* 373 591
s 20906
= 7 20907
imp 20908 89
all 20909
imp 20910 89
* 1 20907
+ 20912 5
= 762 20913
imp 20914 89
all 20915
imp 20916 89
imp 20917 89
imp 20911 20918
imp 20919 89
imp 20920 89
all 20921
imp 804 89
all 20923
imp 20924 89
= 994 266
imp 20926 89
all 20927
imp 20928 89
imp 20929 89
imp 264 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
all 20935
spec 410 584 3306
spec 20936 274 20937
spec 20925 5 20938
= 169 20907
imp 20940 89
all 20941
imp 20942 89
+ 20912 17
= 762 20944
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
imp 20943 20949
imp 20950 89
* 633 762
s 20952
= 7 20953
imp 20954 89
all 20955
imp 20956 89
* 1 20953
+ 20958 5
= 795 20959
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
imp 20957 20964
imp 20965 89
* 633 584
s 20967
= 169 20968
imp 20969 89
all 20970
imp 20971 89
* 1 20968
+ 20973 17
= 591 20974
imp 20975 89
all 20976
imp 20977 89
imp 20978 89
imp 20972 20979
imp 20980 89
= 7 20968
imp 20982 89
all 20983
imp 20984 89
+ 20973 5
= 591 20986
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
imp 20985 20991
imp 20992 89
imp 20993 104
imp 20981 20994
* 635 591
s 20996
= 169 20997
imp 20998 89
all 20999
imp 21000 89
* 1 20997
+ 21002 17
= 762 21003
imp 21004 89
all 21005
imp 21006 89
imp 21007 89
imp 21001 21008
imp 21009 89
= 7 20997
imp 21011 89
all 21012
imp 21013 89
+ 21002 5
= 762 21015
imp 21016 89
all 21017
imp 21018 89
imp 21019 89
imp 21014 21020
imp 21021 89
imp 21022 104
imp 21010 21023
all 21024
* 373 762
s 21026
= 169 21027
imp 21028 89
all 21029
imp 21030 89
* 1 21027
+ 21032 17
= 795 21033
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
imp 21031 21038
imp 21039 89
= 7 21027
imp 21041 89
all 21042
imp 21043 89
+ 21032 5
= 795 21045
imp 21046 89
all 21047
imp 21048 89
imp 21049 89
imp 21044 21050
imp 21051 89
imp 21052 104
imp 21040 21053
all 21054
all 21055
= 994 534
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 532 21061
imp 21062 89
= 994 689
imp 21064 89
all 21065
imp 21066 89
imp 21067 89
imp 688 21068
imp 21069 89
imp 21070 104
imp 21063 21071
all 21072
all 21073
all 21074
spec 702 274 3306
spec 21075 127 21076
spec 21056 17 21077
spec 21025 1 21078
spec 20995 5 21079
imp 20966 20993
imp 1677 21081
imp 755 19866
all 21083
spec 21084 17 3306
spec 21082 1 21085
mp 2011 21086 3306
mp 20920 21087 3306
mp 7301 21080 21088
mp 7479 21089 3306
subst 20966 1 5 21090 3306
mp 20951 3306 21091
intro 21092
gen 21093
mp 20922 20939 21094
intro 21095
dne 21096
intro 21097
intro 21098
intro 21099
gen 21100
gen 21101
gen 21102
gen 21103
gen 21104
gen 21105
gen 21106
mp 829 20905 21107
intro 21108
imp 436 358
imp 235 21110
all 21111
+ 274 17
+ 21113 1
= 21114 5
imp 21115 89
all 21116
imp 21117 89
imp 21118 89
imp 21112 21119
imp 21120 89
imp 21121 89
imp 235 21122
imp 21123 89
imp 21124 89
all 21125
+ 1871 1
= 21127 5
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
imp 361 21132
imp 21133 89
imp 21134 89
imp 235 21135
imp 21136 89
imp 21137 89
all 21138
imp 21139 89
spec 371 113 3306
spec 21140 5 21141
imp 804 273
imp 1472 21143
all 21144
all 21145
imp 21146 89
imp 1525 21147
imp 21148 89
imp 21149 89
all 21150
imp 21151 89
imp 21152 89
all 21153
imp 21154 89
imp 771 722
imp 755 21156
all 21157
all 21158
imp 21159 89
all 21160
imp 10450 358
imp 235 21162
all 21163
imp 804 722
imp 1472 21165
all 21166
all 21167
imp 21168 89
all 21169
imp 21170 89
imp 6583 21171
imp 21164 21172
imp 235 21173
imp 19865 722
imp 583 21175
all 21176
all 21177
imp 21178 89
all 21179
imp 21180 89
imp 5444 21181
imp 361 21182
imp 235 21183
all 21184
= 1135 593
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 590 21190
imp 21191 89
imp 21192 722
imp 583 21193
all 21194
all 21195
imp 21196 89
all 21197
imp 21198 89
imp 7350 21199
imp 361 21200
imp 235 21201
all 21202
all 21203
spec 735 127 3306
spec 21204 112 21205
spec 21185 17 21206
spec 21174 1 21207
mp 235 21208 3306
mp 21112 21209 3306
= 2355 21113
imp 21211 89
all 21212
imp 21213 89
= 1204 1871
imp 21215 89
all 21216
imp 21217 89
imp 21131 6583
imp 21218 21219
spec 6592 6047 6593
spec 21220 1 21221
= 6047 6047
spec 21212 5 3306
refl 6047
law 21225
mp 21223 21224 21226
intro 21227
mp 21214 21222 21228
mp 21118 21229 3306
mp 10397 21210 21230
imp 19865 273
imp 1069 21232
all 21233
all 21234
imp 21235 89
imp 13246 21236
imp 21237 89
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
= 634 19424
imp 21245 89
all 21246
imp 21247 89
* 1 19424
+ 21249 127
= 5 21250
imp 21251 89
all 21252
imp 21253 89
imp 21254 89
imp 21248 21255
imp 21256 89
= 127 19526
imp 21258 89
all 21259
imp 21260 89
imp 21261 89
imp 19524 21262
imp 21263 89
= 112 19526
imp 21265 89
all 21266
imp 21267 89
imp 21268 89
imp 19524 21269
imp 21270 89
imp 21264 21271
imp 1472 21272
all 21273
all 21274
imp 21275 89
imp 21257 21276
imp 21277 89
imp 21278 89
all 21279
imp 10450 488
imp 235 21281
all 21282
imp 9584 569
imp 235 21284
all 21285
s 10471
= 169 21287
imp 21288 89
all 21289
imp 21290 89
* 1 21287
+ 21292 17
= 5 21293
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 21291 21298
imp 21299 89
= 274 593
imp 21301 89
all 21302
imp 21303 89
imp 21304 89
imp 590 21305
imp 21306 89
imp 21307 607
imp 1069 21308
all 21309
all 21310
imp 21311 89
imp 21300 21312
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
imp 354 21317
imp 21286 21318
imp 565 21319
imp 354 440
imp 235 21321
all 21322
= 5 7472
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 7471 21328
imp 21329 89
= 584 764
imp 21331 89
all 21332
imp 21333 89
imp 21334 89
imp 761 21335
imp 21336 89
= 112 764
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
imp 761 21342
imp 21343 89
imp 21337 21344
imp 583 21345
all 21346
all 21347
imp 21348 89
imp 21330 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 436 21354
imp 21323 21355
imp 432 21356
all 21357
spec 623 1 3306
spec 622 5 21359
spec 21358 112 21360
spec 21320 17 21361
mp 319 21362 3306
mp 21283 21363 3306
= 21127 17
imp 21365 89
all 21366
imp 21367 89
= 113 1871
imp 21369 89
all 21370
imp 21371 89
= 128 10087
imp 21373 89
all 21374
imp 21375 89
+ 10087 1
= 21377 5
imp 21378 89
all 21379
imp 21380 89
imp 21381 707
imp 21376 21382
= 2355 17
imp 21384 89
all 21385
imp 21386 89
imp 108 10397
imp 21387 21388
all 21389
spec 125 17 3306
spec 21390 21113 21391
spec 21383 5 21392
+ 17 274
= 21394 21113
spec 21370 274 3306
spec 10313 274 10314
mp 21395 21396 21397
intro 21398
mp 21372 21393 21399
mp 21368 21400 3306
mp 117 21364 21401
= 2719 1040
imp 21403 89
all 21404
imp 21405 89
+ 1045 584
= 17 21407
imp 21408 89
all 21409
imp 21410 89
imp 21411 89
imp 21406 21412
imp 21413 89
imp 19888 273
imp 1034 21415
all 21416
all 21417
imp 21418 89
imp 21414 21419
imp 21420 89
imp 21421 89
all 21422
imp 21423 89
imp 21424 89
all 21425
imp 21426 89
spec 21425 1 3306
imp 804 21271
imp 1472 21429
all 21430
all 21431
imp 21432 89
imp 21257 21433
imp 21434 89
spec 21239 17 3306
mp 21257 3306 3306
= 274 19797
imp 21438 89
all 21439
imp 21440 89
imp 21441 89
imp 19795 21442
imp 21443 89
= 127 19797
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
imp 19795 21449
imp 21450 89
imp 21444 21451
imp 7346 21452
= 274 764
imp 21454 89
all 21455
imp 21456 89
imp 21457 89
imp 761 21458
imp 21459 89
imp 21337 21460
imp 1034 21461
all 21462
spec 21463 5 3306
spec 21453 1 21464
mp 1472 21465 3306
* 373 795
s 21467
= 7 21468
imp 21469 89
all 21470
imp 21471 89
* 1 21468
+ 21473 5
= 994 21474
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 21472 21479
imp 21480 89
imp 21481 21444
imp 7346 21482
imp 19888 21337
imp 1034 21484
all 21485
spec 21486 5 3306
spec 21483 1 21487
mp 1472 21488 3306
mp 804 21489 3306
mp 21264 21466 21490
intro 21491
intro 21492
gen 21493
gen 21494
mp 21432 21437 21495
intro 21496
mp 21435 21436 21497
intro 21498
mp 21241 21428 21499
intro 21500
intro 21501
mp 21275 3306 3306
intro 21503
intro 21504
mp 21277 3306 21505
intro 21506
dne 21507
mp 21275 21502 21508
intro 21509
intro 21437
intro 21511
mp 21277 3306 21512
intro 21513
dne 21514
mp 21257 21510 21515
intro 21516
mp 21278 21517 3306
mp 21427 3306 21518
intro 21519
gen 21520
mp 21280 21402 21521
intro 21522
dne 21523
mp 21244 3306 21524
intro 21525
gen 21526
mp 21161 21231 21527
intro 21528
dne 21529
intro 21530
mp 21118 3306 3306
intro 21532
intro 21533
mp 21120 3306 21534
intro 21535
dne 21536
mp 21118 21531 21537
intro 21538
mp 21112 3306 3306
intro 21540
intro 21541
mp 21120 3306 21542
intro 21543
dne 21544
mp 21112 21539 21545
intro 21546
mp 21121 3306 3306
intro 21548
intro 21549
mp 21123 3306 21550
intro 21551
dne 21552
mp 21121 21547 21553
intro 21554
mp 235 3306 3306
intro 21556
intro 21557
mp 21123 3306 21558
intro 21559
dne 21560
mp 235 21555 21561
intro 21562
mp 21124 21563 3306
mp 21155 3306 21564
intro 21565
gen 21566
mp 21126 21142 21567
intro 21568
dne 21569
gen 21570
gen 21571
gen 21572
gen 21573
mp 788 21109 21574
intro 21575
= 169 127
imp 21577 89
all 21578
imp 21579 89
imp 771 21271
imp 21580 21581
all 21582
all 21583
imp 21584 89
all 21585
imp 21586 89
imp 354 21587
all 21588
spec 21588 5 3306
spec 92 5 3306
mp 5177 21590 21591
intro 21592
= 169 633
imp 21594 89
all 21595
imp 21596 89
imp 21597 21581
all 21598
all 21599
imp 21600 89
all 21601
imp 21602 89
imp 495 21603
imp 21588 21604
all 21605
imp 258 723
all 21607
all 21608
imp 21609 89
all 21610
imp 21611 89
imp 7799 21612
ind 21588
= 0 266
imp 21615 89
all 21616
imp 21617 89
imp 21618 89
imp 264 21619
imp 21620 89
imp 19533 21621
imp 258 21622
all 21623
all 21624
spec 21610 0 3306
mp 21625 21626 20504
intro 21627
intro 21628
mp 21613 21614 21629
mp 354 3306 3306
imp 804 607
imp 3368 21632
all 21633
all 21634
imp 21635 89
all 21636
imp 21637 89
imp 19804 89
all 21639
imp 771 89
all 21641
imp 21642 89
= 795 266
imp 21644 89
all 21645
imp 21646 89
imp 21647 89
imp 264 21648
imp 21649 89
imp 21650 89
all 21651
imp 21652 89
all 21653
spec 410 274 3306
spec 21654 127 21655
spec 21643 5 21656
imp 19865 21344
imp 865 21658
all 21659
all 21660
imp 21661 89
all 21662
imp 21663 89
* 633 274
s 21665
= 169 21666
imp 21667 89
all 21668
imp 21669 89
* 1 21666
+ 21671 17
= 5 21672
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
imp 21670 21677
imp 21678 89
imp 21460 21344
imp 755 21680
all 21681
all 21682
imp 21683 89
imp 21679 21684
imp 21685 89
imp 21686 89
all 21687
= 59 584
imp 21689 89
all 21690
imp 21691 89
imp 10450 21692
imp 235 21693
all 21694
* 635 584
s 21696
= 169 21697
imp 21698 89
all 21699
imp 21700 89
* 1 21697
+ 21702 17
= 5 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21701 21708
imp 21709 89
= 584 797
imp 21711 89
all 21712
imp 21713 89
imp 21714 89
imp 794 21715
imp 21716 89
= 112 797
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
imp 794 21722
imp 21723 89
imp 21717 21724
imp 1472 21725
all 21726
all 21727
imp 21728 89
imp 21710 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 10450 21734
imp 21695 21735
imp 2980 21736
= 59 591
imp 21738 89
all 21739
imp 21740 89
imp 354 21741
imp 235 21742
all 21743
= 5 20944
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
imp 20943 21749
imp 21750 89
= 591 19858
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
imp 19856 21756
imp 21757 89
= 112 19858
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
imp 19856 21763
imp 21764 89
imp 21758 21765
imp 583 21766
all 21767
all 21768
imp 21769 89
imp 21751 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 9584 21775
imp 21744 21776
imp 3026 21777
all 21778
= 762 593
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
imp 590 21784
imp 21785 89
imp 21786 607
imp 583 21787
all 21788
all 21789
imp 21790 89
imp 579 21791
imp 21792 89
imp 21793 89
all 21794
imp 21795 89
imp 354 21796
imp 572 21797
imp 565 21798
all 21799
all 21800
spec 623 5 3306
spec 21801 112 21802
spec 21779 17 21803
spec 21737 1 21804
mp 432 21805 3306
imp 5448 21692
imp 235 21807
spec 21808 1 3306
mp 235 21809 3306
imp 10397 108
imp 13190 21811
spec 125 1 3306
spec 124 112 21813
spec 21812 274 21814
mp 436 21815 3306
mp 7969 21816 3306
mp 9584 21810 21817
intro 21818
intro 21819
gen 21820
mp 443 21806 21821
= 3037 127
imp 21823 89
all 21824
imp 21825 89
imp 7350 108
imp 3951 21827
spec 124 584 21813
spec 21828 112 21829
* 633 591
s 21831
= 7 21832
imp 21833 89
all 21834
imp 21835 89
* 1 21832
+ 21837 5
= 762 21838
imp 21839 89
all 21840
imp 21841 89
imp 21842 89
imp 21836 21843
imp 21844 89
imp 21845 6656
imp 804 6674
all 21847
= 8 994
imp 21849 89
all 21850
imp 21851 89
imp 20932 21852
all 21853
all 21854
spec 628 584 3306
spec 21855 274 21856
spec 21848 17 21857
spec 21846 1 21858
mp 19804 21859 3306
mp 5448 21830 21860
mp 21826 21861 3306
mp 436 21822 21862
imp 19888 21724
imp 2680 21864
all 21865
all 21866
imp 21867 89
all 21868
imp 21869 89
spec 21868 1 3306
= 5 274
imp 21872 89
= 584 21045
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
imp 21044 21878
imp 21879 89
= 127 21045
imp 21881 89
all 21882
imp 21883 89
imp 21884 89
imp 21044 21885
imp 21886 89
imp 21880 21887
imp 3435 21888
= 274 19858
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
imp 19856 21894
imp 21895 89
imp 21758 21896
imp 1069 21897
all 21898
spec 21899 5 3306
spec 21889 1 21900
mp 755 21901 3306
* 373 994
s 21903
= 7 21904
imp 21905 89
all 21906
imp 21907 89
* 1 21904
+ 21909 5
= 1135 21910
imp 21911 89
all 21912
imp 21913 89
imp 21914 89
imp 21908 21915
imp 21916 89
imp 21917 21880
imp 3435 21918
imp 19912 21758
imp 1069 21920
all 21921
spec 21922 5 3306
spec 21919 1 21923
mp 755 21924 3306
mp 19865 21925 3306
mp 21460 21902 21926
intro 21927
spec 20004 274 20005
spec 20011 274 20012
mp 865 21930 3306
mp 12753 21929 21931
mp 21873 21932 3306
mp 755 21928 21933
mp 21344 3306 21934
intro 21935
* 6 762
s 21937
= 169 21938
imp 21939 89
all 21940
imp 21941 89
* 1 21938
+ 21943 17
= 127 21944
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 21942 21949
imp 21950 89
subst 5946 5 274 3306 5954
* 861 795
s 21953
= 7 21954
imp 21955 89
all 21956
imp 21957 89
* 1 21954
+ 21959 5
= 994 21960
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
imp 21958 21965
imp 21966 89
* 1038 762
s 21968
= 7 21969
imp 21970 89
all 21971
imp 21972 89
* 1 21969
+ 21974 5
= 127 21975
imp 21976 89
all 21977
imp 21978 89
imp 21979 89
imp 21973 21980
imp 21981 89
= 634 21954
imp 21983 89
all 21984
imp 21985 89
+ 21959 127
= 994 21987
imp 21988 89
all 21989
imp 21990 89
imp 21991 89
imp 21986 21992
imp 21993 89
* 1038 994
s 21995
= 1002 21996
imp 21997 89
all 21998
imp 21999 89
* 1 21996
+ 22001 274
= 1135 22002
imp 22003 89
all 22004
imp 22005 89
imp 22006 89
imp 22000 22007
imp 22008 89
= 7 21996
imp 22010 89
all 22011
imp 22012 89
+ 22001 5
= 1135 22014
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
imp 22013 22019
imp 22020 89
imp 22021 5650
imp 22009 22022
* 1003 1135
s 22024
= 169 22025
imp 22026 89
all 22027
imp 22028 89
* 1 22025
+ 22030 17
= 1256 22031
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
imp 22029 22036
imp 22037 89
= 7 22025
imp 22039 89
all 22040
imp 22041 89
+ 22030 5
= 1256 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
imp 22042 22048
imp 22049 89
imp 22050 104
imp 22038 22051
all 22052
* 373 1256
s 22054
= 169 22055
imp 22056 89
all 22057
imp 22058 89
* 1 22055
+ 22060 17
= 1219 22061
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
imp 22059 22066
imp 22067 89
= 7 22055
imp 22069 89
all 22070
imp 22071 89
+ 22060 5
= 1219 22073
imp 22074 89
all 22075
imp 22076 89
imp 22077 89
imp 22072 22078
imp 22079 89
imp 22080 104
imp 22068 22081
all 22082
all 22083
= 1248 534
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 532 22089
imp 22090 89
= 1248 689
imp 22092 89
all 22093
imp 22094 89
imp 22095 89
imp 688 22096
imp 22097 89
imp 22098 104
imp 22091 22099
all 22100
all 22101
all 22102
spec 702 795 3306
spec 22103 762 22104
spec 22084 274 22105
spec 22053 112 22106
spec 22023 1 22107
mp 21994 22108 3306
mp 21967 22109 3306
subst 21982 112 1 22110 3306
intro 22111
* 6 994
s 22113
= 169 22114
imp 22115 89
all 22116
imp 22117 89
* 1 22114
+ 22119 17
= 1135 22120
imp 22121 89
all 22122
imp 22123 89
imp 22124 89
imp 22118 22125
imp 22126 89
subst 18397 274 5 21952 18457
subst 22127 5 274 22128 3306
mp 21967 22112 22129
subst 21951 274 5 21952 22130
mp 21344 3306 22131
intro 22132
mp 21873 21936 22133
intro 22134
dne 22135
intro 22136
intro 22137
gen 22138
gen 22139
mp 21661 21871 22140
intro 22141
intro 22142
mp 21683 3306 3306
intro 22144
intro 22145
mp 21685 3306 22146
intro 22147
dne 22148
mp 21683 22143 22149
intro 22150
mp 21679 3306 3306
intro 22152
intro 22153
mp 21685 3306 22154
intro 22155
dne 22156
mp 21679 22151 22157
intro 22158
mp 21686 22159 3306
mp 21870 3306 22160
intro 22161
gen 22162
mp 21688 21863 22163
intro 22164
dne 22165
mp 21664 3306 22166
intro 22167
gen 22168
mp 21640 21657 22169
intro 22170
dne 22171
mp 21638 3306 22172
intro 22173
gen 22174
mp 21586 21631 22175
intro 22176
dne 22177
intro 22178
= 25 168
imp 22180 89
all 22181
imp 22182 89
imp 186 108
imp 22183 22184
spec 124 193 21813
spec 22185 17 22186
spec 102 1 3306
mp 102 22187 22188
mp 495 22189 3306
mp 354 22179 22190
intro 22191
intro 22192
gen 22193
mp 21606 21630 22194
mp 21589 21593 22195
intro 22196
intro 22197
intro 22198
gen 22199
gen 22200
gen 22201
gen 22202
mp 736 21576 22203
intro 22204
+ 542 5
= 22206 274
imp 22207 89
all 22208
imp 22209 89
imp 22210 89
imp 688 22211
imp 22212 89
+ 542 17
= 22214 274
imp 22215 89
all 22216
imp 22217 89
imp 22218 89
imp 532 22219
imp 22220 89
= 737 21666
imp 22222 89
all 22223
imp 22224 89
* 21666 1
+ 22226 112
= 22227 584
imp 22228 89
all 22229
imp 22230 89
imp 22231 89
imp 22225 22232
imp 22233 89
= 7 21666
imp 22235 89
all 22236
imp 22237 89
+ 22226 5
= 22239 584
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
imp 22238 22244
imp 22245 89
imp 22246 6492
imp 22234 22247
* 21697 1
+ 22249 17
= 22250 591
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
imp 21701 22255
imp 22256 89
= 7 21697
imp 22258 89
all 22259
imp 22260 89
+ 22249 5
= 22262 591
imp 22263 89
all 22264
imp 22265 89
imp 22266 89
imp 22261 22267
imp 22268 89
imp 22269 104
imp 22257 22270
all 22271
= 659 762
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
imp 658 22277
imp 22278 89
= 379 762
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
imp 377 22284
imp 22285 89
imp 22286 104
imp 22279 22287
all 22288
all 22289
spec 678 127 3306
spec 22290 259 22291
spec 22272 5 22292
spec 22248 1 22293
+ 21671 5
= 584 22295
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
imp 22238 22300
imp 22301 89
imp 22302 22246
* 586 1
+ 22304 5
= 22305 591
imp 22306 89
all 22307
imp 22308 89
imp 22309 89
imp 590 22310
imp 22311 89
imp 600 22312
all 22313
= 762 266
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
imp 264 22319
imp 22320 89
= 393 762
imp 22322 89
all 22323
imp 22324 89
imp 22325 89
imp 264 22326
imp 22327 89
imp 22321 22328
all 22329
all 22330
spec 683 127 3306
spec 22331 112 22332
spec 22314 17 22333
spec 22303 5 22334
mp 541 22335 3306
mp 22221 22294 22336
spec 22303 1 22334
mp 696 22338 3306
mp 22213 22337 22339
intro 22340
intro 22341
gen 22342
gen 22343
gen 22344
gen 22345
gen 22346
mp 703 22205 22347
intro 22348
mp 264 3306 3306
intro 22350
intro 22351
mp 272 3306 22352
intro 22353
dne 22354
mp 264 3306 22355
mp 270 3306 3306
intro 22357
intro 22358
mp 272 3306 22359
intro 22360
dne 22361
spec 22216 1 3306
* 500 5
+ 22364 17
= 22365 1
subst 9572 127 266 3306 9594
= 22365 42
= 542 533
spec 66 260 3306
spec 22369 1 22370
refl 393
law 22372
subst 22368 392 265 22371 22373
subst 22366 266 127 22367 22374
mp 394 22363 22375
intro 22376
mp 22218 3306 22377
intro 22378
gen 22379
mp 269 22362 22380
intro 22381
dne 22382
mp 397 22356 22383
intro 22384
intro 22385
gen 22386
gen 22387
gen 22388
gen 22389
mp 684 22349 22390
intro 22391
imp 645 89
all 22393
+ 640 17
= 641 22395
= 6355 9641
imp 22397 14908
spec 18550 17 18551
spec 22398 640 22399
+ 7159 127
= 22401 1
+ 15372 112
+ 7159 112
= 22403 22404
imp 354 6492
imp 121 22406
spec 214 5 3306
spec 22407 1 22408
= 737 635
imp 22410 89
all 22411
imp 22412 89
+ 1476 112
= 22414 584
+ 15372 127
= 22416 584
imp 22417 204
imp 22415 22418
imp 13825 22419
+ 1073 127
= 22421 591
+ 16267 274
= 22423 591
imp 22424 204
imp 22422 22425
imp 13932 22426
all 22427
= 2719 1003
imp 22429 89
all 22430
imp 22431 89
+ 1039 274
= 22433 762
+ 16116 17
= 22435 762
imp 22436 204
imp 22434 22437
imp 22432 22438
all 22439
all 22440
+ 1004 112
= 22442 795
* 1003 1
+ 22444 17
= 22445 795
imp 22446 204
imp 22443 22447
imp 14217 22448
all 22449
all 22450
all 22451
= 641 994
= 644 994
imp 22454 204
imp 22453 22455
imp 639 22456
all 22457
all 22458
all 22459
all 22460
spec 653 274 3306
spec 22461 127 22462
spec 22452 17 22463
spec 22441 112 22464
spec 22428 1 22465
spec 22420 5 22466
mp 22413 22467 3306
mp 645 22468 3306
mp 642 22469 3306
mp 108 22409 22470
= 22401 584
= 22403 584
imp 22473 354
imp 22472 22474
imp 9825 22475
+ 1073 274
= 22477 591
+ 16267 127
= 22479 591
imp 22480 204
imp 22478 22481
imp 9921 22482
all 22483
+ 1039 584
= 22485 762
imp 22486 22437
imp 14124 22487
all 22488
all 22489
spec 22452 112 22463
spec 22490 17 22491
spec 22484 5 22492
spec 22476 1 22493
mp 639 22494 3306
mp 642 22495 3306
mp 645 22496 3306
mp 204 22471 22497
subst 5946 5 1 22498 5954
subst 5434 1 5 22499 5455
refl 22395
law 22501
subst 22405 5 1 22500 22502
= 1 22414
refl 644
law 22505
subst 22504 644 274 3306 22506
subst 8136 644 22395 22503 22507
subst 22402 274 22395 22508 3306
mp 22396 22400 22509
mp 7059 3306 22510
intro 22511
gen 22512
mp 22394 3306 22513
intro 22514
dne 22515
mp 37 3306 22516
intro 22517
gen 22518
mp 662 3306 22519
intro 22520
dne 22521
intro 22522
mp 670 3306 3306
intro 22524
intro 22525
mp 672 3306 22526
intro 22527
dne 22528
mp 670 22523 22529
intro 22530
mp 377 3306 3306
intro 22532
intro 22533
mp 672 3306 22534
intro 22535
dne 22536
mp 377 22531 22537
intro 22538
mp 673 22539 3306
intro 22540
mp 663 3306 3306
intro 22542
intro 22543
mp 665 3306 22544
intro 22545
dne 22546
mp 663 22541 22547
intro 22548
mp 658 3306 3306
intro 22550
intro 22551
mp 665 3306 22552
intro 22553
dne 22554
mp 658 22549 22555
intro 22556
mp 666 22557 3306
intro 22558
intro 22559
gen 22560
gen 22561
gen 22562
gen 22563
mp 679 22392 22564
intro 22565
s 22401
+ 22567 1
= 22568 22401
imp 22569 89
all 22570
imp 22571 89
spec 181 641 3306
+ 22414 1
= 22574 22401
imp 22575 89
all 22576
imp 22577 89
= 22568 22414
imp 22579 89
all 22580
imp 22581 89
+ 7517 274
s 22583
+ 22584 1
+ 6403 127
= 22585 22586
imp 22587 89
all 22588
imp 22589 89
+ 22586 1
= 22591 5
imp 22592 89
all 22593
imp 22594 89
= 22585 5
imp 22596 89
all 22597
imp 22598 89
imp 22595 22599
imp 22590 22600
* 1038 127
+ 22602 584
s 22603
+ 22604 1
= 22605 17
imp 22606 89
all 22607
imp 22608 89
= 22605 5
imp 22610 89
all 22611
imp 22612 89
imp 108 22613
imp 22609 22614
all 22615
s 641
spec 125 22617 3306
spec 22616 644 22618
spec 22601 641 22619
+ 7159 635
+ 22621 1
= 22622 22414
imp 22623 89
all 22624
imp 22625 89
= 22568 22621
imp 22627 89
all 22628
imp 22629 89
+ 7517 861
= 22585 22631
imp 22632 89
all 22633
imp 22634 89
+ 22631 1
= 22636 5
imp 22637 89
all 22638
imp 22639 89
imp 22640 22599
imp 22635 22641
+ 640 633
spec 22616 22643 22618
spec 22642 644 22644
+ 7159 633
+ 22646 1
= 22647 22621
imp 22648 89
all 22649
imp 22650 89
= 22568 22646
imp 22652 89
all 22653
imp 22654 89
+ 7517 635
= 22585 22656
imp 22657 89
all 22658
imp 22659 89
+ 22656 1
= 22661 5
imp 22662 89
all 22663
imp 22664 89
imp 22665 22599
imp 22660 22666
+ 640 373
spec 22616 22668 22618
spec 22667 22643 22669
= 22617 22668
= 22567 1
imp 22672 22599
spec 110 22617 3306
spec 22673 22668 22674
= 1 22646
addS 640 112
law 22677
refl 22668
law 22679
subst 22676 22668 22617 22678 22680
mp 22671 22675 22681
mp 22655 22670 22682
+ 7159 1
= 22684 7159
imp 22685 89
all 22686
imp 22687 89
+ 7517 1
= 22689 7517
imp 22690 89
all 22691
imp 22692 89
+ 7517 5
= 22661 22694
imp 22695 89
all 22696
imp 22697 89
imp 10445 22698
imp 22693 22699
+ 22602 1
= 22701 22602
imp 22702 89
all 22703
imp 22704 89
+ 22602 17
+ 22706 1
+ 22602 5
= 22707 22708
imp 22709 89
all 22710
imp 22711 89
imp 108 22712
imp 22705 22713
all 22714
+ 20176 1
= 22716 112
imp 22717 89
all 22718
imp 22719 89
+ 20176 17
+ 22721 1
= 22722 135
imp 22723 89
all 22724
imp 22725 89
imp 108 22726
imp 22720 22727
all 22728
all 22729
spec 144 640 3306
spec 22730 640 22731
spec 22715 373 22732
spec 22700 633 22733
spec 92 640 3306
mp 22688 22734 22735
mp 639 22736 3306
mp 22651 22683 22737
mp 22630 22645 22738
+ 1476 1
= 22740 22414
imp 22741 89
all 22742
imp 22743 89
= 22622 1476
imp 22745 89
all 22746
imp 22747 89
= 22636 6403
imp 22749 89
all 22750
imp 22751 89
= 6404 5
imp 22753 89
all 22754
imp 22755 89
imp 22756 22640
imp 22752 22757
+ 22602 1038
+ 22759 1
= 22760 17
imp 22761 89
all 22762
imp 22763 89
= 22760 5
imp 22765 89
all 22766
imp 22767 89
imp 108 22768
imp 22764 22769
all 22770
spec 125 22643 3306
spec 22771 643 22772
spec 22758 644 22773
* 635 168
+ 22775 1
= 22776 1476
imp 22777 89
all 22778
imp 22779 89
= 22622 22775
imp 22781 89
all 22782
imp 22783 89
* 861 373
= 22636 22785
imp 22786 89
all 22787
imp 22788 89
+ 22785 1
= 22790 5
imp 22791 89
all 22792
imp 22793 89
imp 22794 22640
imp 22789 22795
* 633 6
spec 22771 22797 22772
spec 22796 643 22798
= 22643 22797
= 22621 1
imp 22801 22640
spec 110 22643 3306
spec 22802 22797 22803
= 1 22775
mulS 633 5
law 22806
refl 22797
law 22808
subst 22805 22797 22643 22807 22809
mp 22800 22804 22810
mp 22784 22799 22811
= 22790 1073
imp 22813 89
all 22814
imp 22815 89
imp 3018 22816
imp 7516 22817
= 1197 1038
imp 22819 89
all 22820
imp 22821 89
= 6414 1039
imp 22823 89
all 22824
imp 22825 89
imp 108 22826
imp 22822 22827
all 22828
* 1003 17
+ 22830 1
= 22831 148
imp 22832 89
all 22833
imp 22834 89
imp 108 22835
imp 3768 22836
all 22837
all 22838
spec 157 633 3306
spec 22839 633 22840
spec 22829 6 22841
spec 22818 1 22842
mp 7512 22843 7550
mp 186 22844 3306
mp 22780 22812 22845
mp 22748 22774 22846
= 644 644
spec 22742 17 3306
mp 22848 22849 22506
intro 22850
mp 22744 22847 22851
mp 22626 22739 22852
mp 22582 22620 22853
= 644 641
= 22414 1
imp 22856 22595
spec 110 644 3306
spec 22857 641 22858
= 1 22401
refl 641
law 22861
subst 22860 641 274 3306 22862
subst 22856 274 641 22863 3306
mp 22855 22859 22864
mp 22578 22854 22865
mp 22572 22573 22866
intro 22867
mp 186 22868 19057
intro 22869
dne 22870
intro 22871
intro 22872
intro 22873
gen 22874
gen 22875
gen 22876
gen 22877
gen 22878
gen 22879
mp 654 22566 22880
intro 22881
imp 5434 89
spec 210 1 3306
spec 209 5 22884
mp 204 22885 13108
subst 5434 1 5 3306 5455
mp 104 6495 22887
mp 108 3306 22888
intro 22889
mp 22883 22886 22890
intro 22891
gen 22892
gen 22893
mp 632 22882 22894
intro 22895
+ 5 265
= 22897 127
spec 13188 265 3306
* 5 500
+ 17 22900
= 22901 1
= 25 42
spec 15 5 3306
spec 22903 265 22904
subst 22902 266 127 22367 22905
mp 22898 22899 22906
intro 22907
mp 13190 3306 22908
intro 22909
gen 22910
mp 269 22362 22911
intro 22912
dne 22913
intro 22914
gen 22915
gen 22916
gen 22917
gen 22918
mp 629 22896 22919
intro 22920
* 6 274
s 22922
* 22923 1
* 21666 17
s 22925
= 22924 22926
imp 22927 89
all 22928
imp 22929 89
imp 14491 22930
all 22931
imp 22932 89
all 22933
imp 204 440
imp 235 22935
all 22936
* 6 584
s 22938
* 22939 1
* 19791 17
s 22941
= 22940 22942
imp 22943 89
all 22944
imp 22945 89
imp 495 22946
all 22947
imp 22948 89
all 22949
imp 22950 89
imp 22937 22951
imp 432 22952
spec 514 17 3306
spec 22953 5 22954
mp 565 22955 3306
mp 572 22956 3306
+ 21671 112
= 5 22958
imp 22959 89
all 22960
imp 22961 89
imp 22962 89
imp 22225 22963
imp 22964 89
imp 771 21344
imp 755 22966
all 22967
all 22968
imp 22969 89
imp 22965 22970
imp 22971 89
imp 22972 89
all 22973
imp 22974 89
s 22364
* 499 274
+ 22977 17
* 22976 22978
+ 274 22979
= 22980 534
imp 22981 89
all 22982
imp 22983 89
imp 22984 89
imp 532 22985
imp 22986 89
* 21697 112
s 22988
* 21696 591
+ 22990 127
* 22989 22991
+ 591 22992
= 22993 593
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
imp 590 22998
imp 22999 89
imp 600 23000
imp 583 23001
all 23002
all 23003
imp 23004 89
imp 22987 23005
imp 23006 89
s 392
* 259 127
+ 23009 5
* 23008 23010
+ 127 23011
spec 22973 23012 3306
= 25 499
imp 23014 89
all 23015
imp 23016 89
imp 121 20010
spec 175 5 3306
spec 23018 259 23019
= 128 499
imp 23021 89
all 23022
imp 23023 89
imp 10397 121
imp 13741 23025
= 128 17
imp 23027 89
all 23028
imp 23029 89
imp 108 707
imp 23030 23031
all 23032
spec 125 5 3306
spec 23033 112 23034
spec 23026 259 23035
mp 13541 23036 3306
+ 19696 1
= 23038 499
imp 23039 89
all 23040
imp 23041 89
= 128 19696
imp 23043 89
all 23044
imp 23045 89
* 51 274
= 2355 23047
imp 23048 89
all 23049
imp 23050 89
+ 23047 1
= 23052 5
imp 23053 89
all 23054
imp 23055 89
imp 23056 10397
imp 23051 23057
= 1204 17
imp 23059 89
all 23060
imp 23061 89
imp 108 6583
imp 23062 23063
all 23064
spec 125 112 3306
spec 23065 7689 23066
spec 23058 259 23067
= 112 7689
imp 5650 10397
spec 110 112 3306
spec 23070 7689 23071
= 1 19696
spec 56 112 3306
refl 7689
law 23075
subst 23073 7689 112 23074 23076
mp 23069 23072 23077
mp 23046 23068 23078
= 23052 640
imp 23080 89
all 23081
imp 23082 89
imp 10397 23083
imp 15235 23084
= 231 635
imp 23086 89
all 23087
imp 23088 89
+ 6324 1
= 23090 1476
imp 23091 89
all 23092
imp 23093 89
imp 108 23094
imp 23089 23095
all 23096
= 23090 148
imp 23098 89
all 23099
imp 23100 89
imp 108 23101
imp 565 23102
all 23103
all 23104
spec 157 51 3306
spec 23105 168 23106
spec 23097 112 23107
spec 23085 112 23108
mp 15231 23109 15244
spec 92 112 3306
mp 14324 23110 23111
mp 23042 23079 23112
mp 23024 23037 23113
mp 23017 23020 23114
mp 532 3306 23115
* 1 23010
+ 23117 127
* 23118 260
+ 23119 5
= 23012 23120
spec 22982 23118 3306
s 542
* 23123 22978
+ 274 23124
* 1 22978
+ 23126 274
* 23127 500
+ 23128 17
= 23125 23129
s 22226
* 21665 584
+ 23132 5
* 23131 23133
+ 584 23134
* 1 23133
+ 23136 584
* 23137 21666
+ 23138 5
= 23135 23139
all 23140
s 22249
* 21696 17
+ 23143 5
* 23142 23144
+ 17 23145
* 1 23144
+ 23147 17
* 23148 21697
+ 23149 5
= 23146 23150
all 23151
all 23152
spec 527 259 3306
spec 23153 127 23154
spec 23141 5 23155
spec 23130 1 23156
mp 23121 23122 23157
intro 23158
mp 22984 23116 23159
intro 23160
mp 22987 3306 23161
= 22304 22992
imp 23163 89
all 23164
imp 23165 89
* 20907 1
= 23167 5
imp 23168 89
all 23169
imp 23170 89
= 4778 20944
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
imp 20943 23176
imp 23177 89
imp 23171 23178
imp 20951 23179
+ 23132 112
* 22926 23181
= 169 20953
imp 23183 89
all 23184
imp 23185 89
+ 20958 17
= 795 23187
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
imp 23186 23192
imp 23193 89
* 20953 1
= 23195 5
imp 23196 89
all 23197
imp 23198 89
+ 795 5
= 23200 23187
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
imp 23186 23205
imp 23206 89
imp 23199 23207
imp 23194 23208
all 23209
= 169 21468
imp 23211 89
all 23212
imp 23213 89
+ 21473 17
= 994 23215
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
imp 23214 23220
imp 23221 89
* 21468 1
= 23223 5
imp 23224 89
all 23225
imp 23226 89
+ 994 5
= 23228 23215
imp 23229 89
all 23230
imp 23231 89
imp 23232 89
imp 23214 23233
imp 23234 89
imp 23227 23235
imp 23222 23236
all 23237
all 23238
= 1135 534
imp 23240 89
all 23241
imp 23242 89
imp 23243 89
imp 532 23244
imp 23245 89
+ 1135 5
= 23247 534
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
imp 532 23252
imp 23253 89
imp 546 23254
imp 23246 23255
all 23256
all 23257
all 23258
spec 560 584 3306
spec 23259 274 23260
spec 23239 5 23261
spec 23210 1 23262
spec 23180 23182 23263
mp 600 23264 3306
= 22304 22989
imp 23266 89
all 23267
imp 23268 89
* 861 591
s 23270
* 23271 127
s 23272
= 23167 23273
imp 23274 89
all 23275
imp 23276 89
* 23273 5
= 23167 23278
imp 23279 89
all 23280
imp 23281 89
imp 23277 23282
= 23195 17
imp 23284 89
all 23285
imp 23286 89
= 23195 69
imp 23288 89
all 23289
imp 23290 89
imp 23287 23291
all 23292
spec 339 22923 3306
spec 23293 22926 23294
spec 23283 23181 23295
= 7 584
imp 23297 89
all 23298
imp 23299 89
* 6 591
s 23301
* 23302 1
= 23303 23273
imp 23304 89
all 23305
imp 23306 89
imp 23300 23307
spec 23308 5 3306
mp 583 23309 3306
mp 23269 23296 23310
mp 23166 23265 23311
intro 23312
intro 23313
gen 23314
gen 23315
mp 23004 23162 23316
intro 23317
mp 23007 23013 23318
intro 23319
mp 22975 3306 23320
intro 23321
gen 23322
mp 22934 22957 23323
intro 23324
dne 23325
intro 23326
intro 23327
intro 23328
gen 23329
gen 23330
gen 23331
gen 23332
mp 624 22921 23333
intro 23334
mp 532 3306 3306
intro 23336
intro 23337
mp 540 3306 23338
intro 23339
dne 23340
mp 532 3306 23341
mp 538 3306 3306
intro 23343
intro 23344
mp 540 3306 23345
intro 23346
dne 23347
+ 584 17
= 23349 22958
imp 23350 89
all 23351
imp 23352 89
= 22226 17
imp 23354 89
all 23355
+ 21702 127
= 1567 23357
imp 23358 89
all 23359
imp 23360 89
* 8 21666
+ 23362 112
= 23349 23363
spec 23359 8 3306
* 18 21697
+ 23366 127
= 9641 23367
* 5 21666
+ 23369 112
subst 18284 584 23370 3306 18393
* 17 21697
+ 23372 127
+ 23373 1
= 23374 23367
* 21697 5
= 1 23376
refl 22226
law 23378
subst 23377 22226 17 3306 23379
subst 7061 17 22226 23380 7069
+ 23373 23376
= 23382 1
* 1 16506
+ 275 112
+ 16507 23385
+ 5 23386
+ 5932 23387
+ 23384 23388
+ 1 23389
= 1 23367
= 23367 1
+ 16507 275
+ 5 23393
+ 5932 23394
+ 23384 23395
+ 1 23396
+ 23397 112
+ 16526 5651
+ 17 23399
+ 2570 23400
+ 17684 23401
+ 5 23402
+ 23403 127
= 23404 1
+ 23396 112
+ 1 23406
+ 23402 127
+ 5 23408
= 23409 8
= 23408 1
+ 23395 112
+ 23384 23412
+ 23401 127
+ 17684 23414
+ 17684 1
= 23415 23416
= 23414 1
+ 23394 112
+ 5932 23419
+ 23400 127
+ 2570 23421
+ 2570 1
= 23422 23423
= 23421 1
+ 23393 112
+ 5 23426
+ 23399 127
+ 17 23428
= 23429 25
+ 23399 1
+ 5651 1
+ 16526 23432
= 23431 23433
+ 16656 5
+ 23435 1
+ 16656 8
= 23436 23437
all 23438
spec 23 16507 3306
spec 23439 275 23440
spec 23434 112 23441
refl 23427
law 23443
subst 23430 23426 23386 23442 23444
+ 23400 1
+ 17 23431
= 23446 23447
spec 10257 23393 10258
spec 23448 112 23449
subst 23425 23427 23387 23445 23450
refl 23420
law 23452
subst 23424 23419 23387 23451 23453
+ 23401 1
+ 2570 23446
= 23455 23456
+ 10584 5
+ 23458 1
+ 10584 8
= 23459 23460
all 23461
spec 23 5932 3306
spec 23462 23394 23463
spec 23457 112 23464
subst 23418 23420 23388 23454 23465
refl 23413
law 23467
subst 23417 23412 23388 23466 23468
+ 23402 1
+ 17684 23455
= 23470 23471
+ 17691 5
+ 23473 1
+ 17691 8
= 23474 23475
all 23476
spec 23 23384 3306
spec 23477 23395 23478
spec 23472 112 23479
subst 23411 23413 23389 23469 23480
refl 23407
law 23482
subst 23410 23406 23389 23481 23483
+ 23403 1
+ 5 23470
= 23485 23486
spec 22 23396 9720
spec 23487 112 23488
subst 23405 23407 23390 23484 23489
= 23367 6355
= 23366 1
+ 16506 274
+ 51 23493
* 13 23494
+ 16499 584
+ 51 23496
* 7619 23497
= 23498 1
+ 23384 5932
+ 1 23500
+ 23501 23394
+ 17684 2570
+ 5 23503
+ 23504 23400
= 23505 1
+ 23500 23394
+ 1 23507
+ 23503 23400
+ 5 23509
= 23510 8
+ 23503 1
+ 17684 23423
= 23512 23513
spec 23477 5932 23478
spec 23514 23394 23515
refl 23508
law 23517
subst 23511 23507 23396 23516 23518
+ 23504 1
+ 5 23512
= 23520 23521
spec 22 23500 9720
spec 23522 23394 23523
subst 23506 23508 23397 23519 23524
* 1 23494
* 5 23494
+ 23526 23527
* 5 23497
* 17 23497
+ 23529 23530
= 23531 1
+ 23501 23527
+ 23504 23530
= 23534 23520
= 23530 1
* 5 23493
+ 9148 23537
* 17 23496
+ 9610 23539
= 23540 1
+ 5 23537
+ 17 23539
= 23543 25
+ 16499 1
* 17 23545
+ 16526 70
= 23546 23547
spec 10285 16506 10286
spec 23548 274 23549
refl 23542
law 23551
subst 23544 23537 23393 23550 23552
+ 1 23539
= 23540 23554
refl 23538
law 23556
subst 23555 9148 5 10278 23557
subst 23541 23542 23394 23553 23558
spec 10284 23493 10287
subst 23536 23538 23394 23559 23560
refl 23533
law 23562
subst 23535 23527 23394 23561 23563
+ 1 23530
= 23531 23565
= 23529 1
* 1 23493
+ 52 23568
* 5 23496
+ 9148 23570
= 23571 1
+ 1 23568
+ 5 23570
= 23574 8
* 5 23545
+ 17684 59
= 23576 23577
spec 73 16506 9159
spec 23578 274 23579
refl 23573
law 23581
subst 23575 23568 23500 23580 23582
+ 1 23570
= 23571 23584
refl 23569
law 23586
subst 23585 52 1 9152 23587
subst 23572 23573 23501 23583 23588
spec 9158 23493 9160
subst 23567 23569 23501 23589 23590
refl 23528
law 23592
subst 23566 23526 23501 23591 23593
subst 23532 23533 23502 23564 23594
* 7619 1
+ 59 70
= 23596 23597
spec 79 5 9679
spec 23598 23494 23599
subst 23499 23528 23502 23595 23600
subst 23499 23502 23397 23525 23601
* 13 21666
* 7619 21697
= 23604 23596
= 21697 1
+ 23493 51
+ 23496 51
= 23608 1
+ 16506 5055
+ 16499 231
+ 51 23545
= 23611 23612
+ 16528 8
+ 16528 1
+ 5 23615
= 23614 23616
all 23617
spec 34 16506 3306
spec 23618 51 23619
spec 23613 274 23620
+ 16506 5053
+ 16499 2411
= 23623 23545
refl 23622
law 23625
subst 23624 5053 5055 5060 23626
+ 23496 1
+ 16499 1204
= 23628 23629
+ 16528 5
+ 23631 1
= 23632 23614
all 23633
spec 23 16506 3306
spec 23634 274 23635
spec 23630 51 23636
subst 23609 23622 23610 23627 23637
subst 23609 23610 23494 23621 23638
s 23493
= 1 23608
+ 23493 0
s 23642
+ 23496 0
s 23644
= 23645 193
add0 23493
law 23647
refl 23643
law 23649
subst 23646 23642 23493 23648 23650
addS 23493 0
law 23652
subst 23609 23643 23640 23651 23653
refl 23607
law 23655
subst 23641 23607 23640 23654 23656
= 21697 193
= 21696 1
* 6320 274
* 5055 584
= 23661 1
+ 274 16506
spec 5058 16506 5059
+ 23047 16506
+ 12675 16499
+ 1 16499
= 23666 23667
spec 56 274 3306
refl 23665
law 23670
subst 23668 23047 274 23669 23671
= 17639 17641
spec 6347 127 6348
spec 23673 274 23674
subst 23662 23665 23663 23672 23675
subst 23662 23663 23493 23664 23676
= 21696 6968
spec 18085 51 18086
= 1 5053
= 5053 1
= 5066 193
add0 127
law 23683
refl 6365
law 23685
subst 23682 6364 127 23684 23686
addS 127 0
law 23688
subst 23681 6365 633 23687 23689
refl 6359
law 23691
subst 23680 6359 633 23690 23692
subst 4012 6359 6320 23679 23693
refl 21665
law 23695
subst 23678 633 6320 23694 23696
subst 23659 23660 23493 23677 23697
refl 21666
law 23699
subst 23658 21665 23493 23698 23700
subst 23606 23640 23607 23657 23701
subst 23606 23607 23494 23639 23702
refl 23603
law 23704
subst 23605 21666 23494 23703 23705
= 23366 21702
spec 22903 1 22904
refl 23362
law 23709
subst 23707 8 13 23708 23710
subst 23492 23603 23495 23706 23711
subst 23492 23495 23397 23602 23712
refl 23363
law 23714
subst 23491 23362 23397 23713 23715
subst 23392 23398 23390 23490 23716
subst 23391 23363 23390 23717 23715
+ 23387 23501
+ 5651 127
+ 16526 23720
+ 17 23721
+ 23722 23504
= 23723 1
+ 5932 23386
+ 23384 23725
+ 1 23726
+ 5 23727
+ 2570 23721
+ 17684 23729
+ 5 23730
+ 17 23731
= 23732 1
+ 5 23726
+ 1 23734
+ 17 23730
+ 5 23736
= 23737 8
= 23736 1
+ 5 23725
+ 23384 23740
+ 17 23729
+ 17684 23742
= 23743 23416
+ 17 23423
+ 2570 25
= 23745 23746
+ 5 113
= 10255 23748
all 23749
spec 34 5 3306
spec 23750 5932 23751
spec 23747 23386 23752
refl 23741
law 23754
subst 23744 23740 23388 23753 23755
+ 17 23416
+ 17684 25
= 23757 23758
spec 23750 23384 23751
spec 23759 23725 23760
subst 23739 23741 23389 23756 23761
refl 23735
law 23763
subst 23738 23734 23389 23762 23764
spec 23750 1 23751
spec 32 23726 23766
subst 23733 23735 23390 23765 23767
+ 23386 23501
+ 5 23769
+ 23721 23504
+ 17 23771
= 23772 25
= 23771 1
+ 5932 23385
+ 23384 23775
+ 1 23776
+ 16507 23777
+ 2570 23720
+ 17684 23779
+ 5 23780
+ 16526 23781
= 23782 1
+ 16507 23776
+ 1 23784
+ 16526 23780
+ 5 23786
= 23787 8
= 23786 1
+ 16507 23775
+ 23384 23790
+ 16526 23779
+ 17684 23792
= 23793 23416
+ 16526 23423
+ 16526 1
+ 2570 23796
= 23795 23797
+ 16656 1
+ 5 23799
= 23437 23800
all 23801
spec 34 16507 3306
spec 23802 5932 23803
spec 23798 23385 23804
refl 23791
law 23806
subst 23794 23790 23725 23805 23807
+ 16526 23416
+ 17684 23796
= 23809 23810
spec 23802 23384 23803
spec 23811 23775 23812
subst 23789 23791 23726 23808 23813
refl 23785
law 23815
subst 23788 23784 23726 23814 23816
+ 16526 8
+ 5 23796
= 23818 23819
spec 23802 1 23803
spec 23820 23776 23821
subst 23783 23785 23727 23817 23822
+ 23385 23501
+ 16507 23824
+ 23720 23504
+ 16526 23826
= 23827 23796
= 23826 1
+ 5932 112
+ 23384 23830
+ 1 23831
+ 275 23832
+ 2570 127
+ 17684 23834
+ 5 23835
+ 5651 23836
= 23837 1
+ 275 23831
+ 1 23839
+ 5651 23835
+ 5 23841
= 23842 8
= 23841 1
+ 275 23830
+ 23384 23845
+ 5651 23834
+ 17684 23847
= 23848 23416
+ 5651 23423
+ 2570 23432
= 23850 23851
+ 5747 8
+ 5 16038
= 23853 23854
all 23855
spec 34 275 3306
spec 23856 5932 23857
spec 23852 112 23858
refl 23846
law 23860
subst 23849 23845 23775 23859 23861
+ 5651 23416
+ 17684 23432
= 23863 23864
spec 23856 23384 23857
spec 23865 23830 23866
subst 23844 23846 23776 23862 23867
refl 23840
law 23869
subst 23843 23839 23776 23868 23870
+ 5651 8
+ 5 23432
= 23872 23873
spec 23856 1 23857
spec 23874 23831 23875
subst 23838 23840 23777 23871 23876
+ 112 23501
+ 275 23878
+ 127 23504
+ 5651 23880
= 23881 23432
= 23880 1
+ 112 23500
+ 1 23884
+ 127 23503
+ 5 23886
= 23887 8
= 23886 1
+ 112 5932
+ 23384 23890
+ 127 2570
+ 17684 23892
= 23893 23416
spec 6356 5932 6357
refl 23891
law 23896
subst 23894 23890 23830 23895 23897
+ 127 23416
+ 17684 128
= 23899 23900
+ 274 8
+ 5 2355
= 23902 23903
all 23904
spec 34 112 3306
spec 23905 23384 23906
spec 23901 5932 23907
subst 23889 23891 23831 23898 23908
refl 23885
law 23910
subst 23888 23884 23831 23909 23911
spec 23905 1 23906
spec 9655 23500 23913
subst 23883 23885 23832 23912 23914
refl 23879
law 23916
subst 23882 23878 23832 23915 23917
+ 23720 1
+ 5651 128
= 23919 23920
+ 5747 5
+ 23922 1
= 23923 23853
all 23924
spec 23 275 3306
spec 23925 112 23926
spec 23921 23501 23927
subst 23829 23879 23833 23918 23928
subst 23829 23833 23777 23877 23929
refl 23825
law 23931
subst 23828 23824 23777 23930 23932
+ 23721 1
+ 16526 23919
= 23934 23935
spec 23439 23385 23440
spec 23936 23501 23937
subst 23774 23825 23778 23933 23938
subst 23774 23778 23727 23823 23939
refl 23770
law 23941
subst 23773 23769 23727 23940 23942
+ 23722 1
+ 17 23934
= 23944 23945
spec 10257 23386 10258
spec 23946 23501 23947
subst 23724 23770 23728 23943 23948
subst 23724 23728 23390 23768 23949
+ 23387 22226
+ 23722 23376
= 23952 23944
= 23376 1
* 23494 1
* 23497 5
= 23956 1
* 23493 1
+ 55 23958
* 23496 5
+ 240 23960
= 23961 1
+ 1 23958
+ 5 23960
= 23964 8
= 23960 1
* 16506 1
+ 23967 8150
* 16499 5
+ 23969 8517
= 23970 1
+ 23384 8150
+ 17684 8517
= 23973 23416
refl 23972
law 23975
subst 23974 8150 5932 17033 23976
= 23970 17648
= 23969 1
* 127 5932
* 274 2570
= 23981 1
* 5895 274
* 275 1
* 5 8150
= 23984 23985
spec 85 127 9106
spec 23986 274 23987
* 6179 274
* 6405 584
= 23990 6968
spec 8493 1 8494
refl 23989
law 23993
subst 23991 6179 5895 23992 23994
= 1 23990
spec 8521 1 8522
spec 16981 274 23997
subst 23996 23989 23980 23998 23994
subst 23982 23989 23983 23995 23999
subst 23982 23983 23384 23988 24000
* 127 8150
* 274 8517
= 24003 8150
refl 24002
law 24005
subst 24004 8150 5932 17033 24006
spec 17852 1 17853
subst 23979 24002 23980 24007 24008
subst 23979 23980 23384 24001 24009
refl 23968
law 24011
subst 23978 23967 23384 24010 24012
subst 23971 23972 23500 23977 24013
* 23496 1
+ 17850 9185
= 24015 24016
* 23631 1
+ 17876 59
= 24018 24019
all 24020
spec 80 16506 3306
spec 24021 274 24022
spec 24017 1 24023
subst 23966 23968 23500 24014 24024
refl 23963
law 24026
subst 23965 23958 23500 24025 24027
+ 1 23960
= 23961 24029
refl 23959
law 24031
subst 24030 55 1 17650 24032
subst 23962 23963 23501 24028 24033
* 23497 1
+ 55 24015
= 24035 24036
spec 6347 23493 6348
spec 24037 1 24038
subst 23957 23959 23501 24034 24039
= 23376 64
subst 24041 21666 23494 23703 23379
subst 23954 23955 23501 24040 24042
refl 23951
law 24044
subst 23953 22226 23501 24043 24045
+ 1 23376
= 23382 24047
= 23373 1
= 23373 6355
= 23372 1
= 23372 70
refl 23369
law 24053
subst 24052 21666 23494 23703 24054
subst 24051 23527 23394 23561 24055
refl 23370
law 24057
subst 24050 23369 23394 24056 24058
subst 24049 23419 23387 23451 24059
+ 23370 22226
refl 24061
law 24062
subst 24048 23370 23387 24060 24063
subst 23383 23951 23719 24046 24064
subst 23383 23719 23390 23950 24065
subst 23383 23390 23363 23718 24066
subst 23375 22226 17 23381 24067
subst 23368 23370 584 23371 24068
mp 23364 23365 24069
intro 24070
mp 23361 3306 24071
intro 24072
gen 24073
mp 23356 3306 24074
intro 24075
dne 24076
mp 23353 3306 24077
intro 24078
gen 24079
mp 537 23348 24080
intro 24081
dne 24082
mp 551 23342 24083
intro 24084
intro 24085
intro 24086
gen 24087
gen 24088
gen 24089
gen 24090
gen 24091
mp 561 23335 24092
intro 24093
+ 8134 17
* 738 24095
+ 112 24096
= 24097 1
* 1 3979
* 112 112
* 17 24100
* 1 24101
+ 5 9599
+ 24102 24103
+ 24099 24104
+ 16496 24105
+ 64 24106
* 5 24095
+ 24108 112
* 24109 633
+ 24110 17
= 1 24111
= 24111 1
+ 24102 9599
+ 24099 24114
+ 16496 24115
+ 64 24116
+ 24117 5
* 5 5112
* 127 127
* 112 24120
* 5 24121
+ 112 5112
+ 24122 24123
+ 24119 24124
+ 8447 24125
+ 3968 24126
+ 24127 17
= 24128 1
+ 24116 5
+ 64 24130
+ 24126 17
+ 3968 24132
= 24133 5157
= 24132 1
+ 24115 5
+ 16496 24136
+ 24125 17
+ 8447 24138
= 24139 16563
= 24138 1
+ 24114 5
+ 24099 24142
+ 24124 17
+ 24119 24144
+ 24119 1
= 24145 24146
= 24144 1
+ 9599 5
+ 24102 24149
+ 24123 17
+ 24122 24151
+ 24122 1
= 24152 24153
= 24151 1
+ 5 3979
+ 17 24156
+ 112 25
+ 17 113
= 24158 24159
spec 9656 5 9657
spec 24160 3979 24161
+ 17 17210
+ 5112 17
+ 112 24164
= 24165 113
= 6613 9614
spec 15 3979 3306
spec 24167 5 24168
refl 24163
law 24170
subst 24166 17210 24156 24169 24171
+ 24123 1
+ 112 6613
= 24173 24174
spec 16066 3979 16067
spec 24175 5 24176
subst 24155 24163 24157 24172 24177
subst 24155 24157 24103 24162 24178
refl 24150
law 24180
subst 24154 24149 24103 24179 24181
+ 24124 1
+ 24122 24173
= 24183 24184
* 274 274
* 127 24186
* 17 24187
+ 24188 5
+ 24189 1
+ 24188 8
= 24190 24191
all 24192
spec 23 24102 3306
spec 24193 9599 24194
spec 24185 5 24195
subst 24148 24150 24104 24182 24196
refl 24143
law 24198
subst 24147 24142 24104 24197 24199
+ 24125 1
+ 24119 24183
= 24201 24202
* 17 16506
+ 24204 5
+ 24205 1
+ 24204 8
= 24206 24207
all 24208
spec 23 24099 3306
spec 24209 24114 24210
spec 24203 5 24211
subst 24141 24143 24105 24200 24212
refl 24137
law 24214
subst 24140 24136 24105 24213 24215
+ 24126 1
+ 8447 24201
= 24217 24218
spec 16936 24115 16937
spec 24219 5 24220
subst 24135 24137 24106 24216 24221
refl 24131
law 24223
subst 24134 24130 24106 24222 24224
+ 24127 1
+ 3968 24217
= 24226 24227
spec 18105 24116 18106
spec 24228 5 24229
subst 24129 24131 24107 24225 24230
= 24111 42
= 24110 1
+ 24099 17
+ 64 24234
* 24235 6318
+ 24119 112
+ 3968 24237
* 24238 6320
= 24239 1
+ 64 16496
+ 24241 24115
+ 3968 8447
+ 24243 1
+ 3968 16563
= 24244 24245
spec 18105 16496 18106
spec 24246 24115 24247
* 64 6318
* 24234 6318
+ 24249 24250
* 3968 6320
* 24237 6320
+ 24252 24253
= 24254 1
+ 24241 24250
+ 24243 24253
= 24257 24244
= 24253 1
+ 24099 24102
+ 24260 9599
+ 24119 24122
+ 24262 1
+ 24119 24153
= 24263 24264
spec 24209 24102 24210
spec 24265 9599 24266
* 24099 6318
+ 24268 9607
* 24119 6320
+ 24270 9608
= 24271 1
+ 24260 9607
+ 24262 9608
= 24274 24263
refl 24273
law 24276
subst 24275 9607 9599 9625 24277
= 24271 10272
= 24270 1
* 24099 51
* 24099 112
+ 24281 24282
* 24119 51
* 24119 127
+ 24284 24285
= 24286 1
+ 24099 24282
+ 24119 24285
= 24289 24146
= 24285 1
* 3979 112
* 1 24292
* 5112 127
* 5 24294
= 24295 59
* 112 6179
= 10878 24297
spec 8477 112 8478
spec 24298 112 24299
refl 24293
law 24301
subst 24296 24292 24101 24300 24302
* 24119 1
* 5 10878
= 24304 24305
spec 85 3979 9106
spec 24306 112 24307
subst 24291 24293 24102 24303 24308
refl 24288
law 24310
subst 24290 24282 24102 24309 24311
+ 1 24285
= 24286 24313
spec 53 24099 3306
refl 24283
law 24316
subst 24314 24281 24099 24315 24317
subst 24287 24288 24260 24312 24318
* 24119 231
+ 24284 24304
= 24320 24321
* 24204 8
* 24204 5
* 24204 1
+ 24324 24325
= 24323 24326
all 24327
spec 74 24099 3306
spec 24328 51 24329
spec 24322 112 24330
subst 24280 24283 24260 24319 24331
refl 24269
law 24333
subst 24279 24268 24260 24332 24334
subst 24272 24273 24261 24278 24335
* 24237 1
+ 24304 328
= 24337 24338
* 24205 1
+ 24325 59
= 24340 24341
all 24342
spec 80 24099 3306
spec 24343 17 24344
spec 24339 6318 24345
subst 24259 24269 24261 24336 24346
subst 24259 24261 24115 24267 24347
refl 24256
law 24349
subst 24258 24250 24115 24348 24350
+ 1 24253
= 24254 24352
= 24252 1
* 64 51
+ 24355 17158
* 3968 51
+ 24357 8450
= 24358 1
+ 64 17158
+ 3968 8450
= 24361 5157
refl 24360
law 24363
subst 24362 17158 16496 17202 24364
+ 1 8450
= 24358 24366
spec 53 64 3306
refl 24356
law 24369
subst 24367 24355 64 24368 24370
subst 24359 24360 24241 24365 24371
* 3968 231
+ 24357 17198
= 24373 24374
spec 18066 51 18067
spec 24375 112 24376
subst 24354 24356 24241 24372 24377
refl 24251
law 24379
subst 24353 24249 24241 24378 24380
subst 24255 24256 24242 24351 24381
* 24238 1
+ 17198 24337
= 24383 24384
spec 17214 24234 17215
spec 24385 6318 24386
subst 24240 24251 24242 24382 24387
subst 24240 24242 24117 24248 24388
* 24235 373
* 24238 633
= 24391 24383
refl 24390
law 24393
subst 24392 373 6318 6378 24394
= 24110 9883
= 24109 1
+ 64 24099
+ 24398 17
+ 3968 24119
+ 24400 1
+ 3968 24146
= 24401 24402
spec 18105 24099 18106
spec 24403 17 24404
= 24109 9641
= 24108 1
* 1 24156
* 5 25
+ 3968 59
= 24409 24410
spec 73 5 9159
spec 24411 3979 24412
= 24108 59
= 24095 1
= 24095 42
refl 517
law 24417
subst 24416 421 3979 9672 24418
subst 24415 17210 24156 24169 24419
refl 520
law 24421
subst 24414 517 24156 24420 24422
subst 24407 24408 24398 24413 24423
refl 521
law 24425
subst 24406 520 24398 24424 24426
subst 24397 24399 24235 24405 24427
refl 522
law 24429
subst 24396 521 24235 24428 24430
subst 24233 24390 24236 24395 24431
subst 24233 24236 24117 24389 24432
refl 523
law 24434
subst 24232 522 24117 24433 24435
subst 24113 24118 24107 24231 24436
subst 24112 523 24107 24437 24435
+ 24102 24156
+ 24099 24439
+ 16496 24440
+ 64 24441
+ 17 24442
+ 17 5112
+ 24122 24444
+ 24119 24445
+ 8447 24446
+ 3968 24447
+ 112 24448
= 24449 1
+ 17 24441
+ 64 24451
+ 112 24447
+ 3968 24453
= 24454 5157
= 24453 1
+ 17 24440
+ 16496 24457
+ 112 24446
+ 8447 24459
= 24460 16563
= 24459 1
+ 17 24439
+ 24099 24463
+ 112 24445
+ 24119 24465
= 24466 24146
= 24465 1
+ 24102 24157
+ 112 24444
+ 24122 24470
= 24471 24153
refl 24469
law 24473
subst 24472 24157 24103 24162 24474
+ 112 24153
+ 24122 113
= 24476 24477
spec 9656 24102 9657
spec 24478 24156 24479
subst 24468 24469 24104 24475 24480
refl 24464
law 24482
subst 24467 24463 24104 24481 24483
+ 112 24146
+ 24119 113
= 24485 24486
spec 9656 24099 9657
spec 24487 24439 24488
subst 24462 24464 24105 24484 24489
refl 24458
law 24491
subst 24461 24457 24105 24490 24492
+ 112 16563
+ 8447 113
= 24494 24495
spec 9656 16496 9657
spec 24496 24440 24497
subst 24456 24458 24106 24493 24498
refl 24452
law 24500
subst 24455 24451 24106 24499 24501
+ 112 5157
+ 3968 113
= 24503 24504
spec 9656 64 9657
spec 24505 24441 24506
subst 24450 24452 24107 24502 24507
= 24097 113
= 24096 1
+ 1 2648
+ 51 24511
* 24512 24156
+ 5 8146
+ 51 24514
* 24515 24444
= 24516 1
+ 16496 24260
+ 64 24518
+ 24156 24519
+ 8447 24262
+ 3968 24521
+ 24444 24522
= 24523 1
+ 24102 3979
+ 24099 24525
+ 16496 24526
+ 64 24527
+ 5 24528
+ 24122 5112
+ 24119 24530
+ 8447 24531
+ 3968 24532
+ 17 24533
= 24534 1
+ 5 24527
+ 64 24536
+ 17 24532
+ 3968 24538
= 24539 5157
= 24538 1
+ 5 24526
+ 16496 24542
+ 17 24531
+ 8447 24544
= 24545 16563
= 24544 1
+ 5 24525
+ 24099 24548
+ 17 24530
+ 24119 24550
= 24551 24146
+ 17 24153
+ 24122 25
= 24553 24554
spec 23750 24102 23751
spec 24555 3979 24556
refl 24549
law 24558
subst 24552 24548 24439 24557 24559
+ 17 24146
+ 24119 25
= 24561 24562
spec 23750 24099 23751
spec 24563 24525 24564
subst 24547 24549 24440 24560 24565
refl 24543
law 24567
subst 24546 24542 24440 24566 24568
+ 17 16563
+ 8447 25
= 24570 24571
spec 23750 16496 23751
spec 24572 24526 24573
subst 24541 24543 24441 24569 24574
refl 24537
law 24576
subst 24540 24536 24441 24575 24577
+ 17 5157
+ 3968 25
= 24579 24580
spec 23750 64 23751
spec 24581 24527 24582
subst 24535 24537 24442 24578 24583
+ 3979 24519
+ 5 24585
+ 5112 24522
+ 17 24587
= 24588 25
= 24587 1
+ 3979 24518
+ 64 24591
+ 5112 24521
+ 3968 24593
= 24594 5157
= 24593 1
+ 3979 24260
+ 16496 24597
+ 5112 24262
+ 8447 24599
= 24600 16563
= 24599 1
+ 3979 24102
+ 24099 24603
+ 5112 24122
+ 24119 24605
= 24606 24146
spec 24167 24102 24168
refl 24604
law 24609
subst 24607 24603 24525 24608 24610
+ 5112 24146
+ 24119 6613
= 24612 24613
+ 16506 8
+ 16506 1
+ 5 24616
= 24615 24617
all 24618
spec 34 3979 3306
spec 24619 24099 24620
spec 24614 24102 24621
subst 24602 24604 24526 24611 24622
refl 24598
law 24624
subst 24601 24597 24526 24623 24625
+ 5112 16563
+ 8447 6613
= 24627 24628
spec 24619 16496 24620
spec 24629 24260 24630
subst 24596 24598 24527 24626 24631
refl 24592
law 24633
subst 24595 24591 24527 24632 24634
+ 5112 5157
+ 3968 6613
= 24636 24637
spec 24619 64 24620
spec 24638 24518 24639
subst 24590 24592 24528 24635 24640
refl 24586
law 24642
subst 24589 24585 24528 24641 24643
+ 24444 1
+ 17 6613
= 24645 24646
spec 10257 3979 10258
spec 24647 24519 24648
subst 24524 24586 24529 24644 24649
subst 24524 24529 24442 24584 24650
* 51 24156
* 24511 24156
+ 24652 24653
* 51 24444
* 24514 24444
+ 24655 24656
= 24657 1
+ 24156 24653
+ 24444 24656
= 24660 24645
= 24656 1
+ 16496 24102
+ 24398 24663
+ 8447 24122
+ 24400 24665
= 24666 1
+ 24099 24663
+ 64 24668
+ 24119 24665
+ 3968 24670
= 24671 5157
+ 24119 16563
+ 8447 24146
= 24673 24674
+ 24204 1
+ 5 24676
= 24207 24677
all 24678
spec 34 24099 3306
spec 24679 16496 24680
spec 24675 24102 24681
refl 24669
law 24683
subst 24672 24668 24518 24682 24684
spec 24403 24663 24404
subst 24667 24669 24519 24685 24686
* 2648 24156
+ 24408 24688
* 5 24444
* 8146 24444
+ 24690 24691
= 24692 1
+ 24398 24688
+ 24400 24691
= 24695 24401
= 24691 1
* 2648 5
* 2648 3979
+ 24698 24699
* 8146 5112
+ 8499 24701
= 24702 1
+ 16496 24699
+ 8447 24701
= 24705 16563
= 24701 1
* 112 3979
* 1 24708
* 127 5112
* 5 24710
= 24711 59
= 24710 1
* 421 112
* 8134 127
= 24715 5895
refl 24714
law 24717
subst 24716 421 3979 9672 24718
= 1 24715
* 8134 1
* 127 328
= 24721 24722
spec 16982 17 16983
spec 24723 112 24724
subst 24720 24714 24708 24725 24718
subst 24713 24714 24292 24719 24726
subst 24713 24292 24101 24300 24727
refl 24709
law 24729
subst 24712 24708 24101 24728 24730
* 8146 1
* 5 6179
= 24732 24733
spec 85 112 9106
spec 24734 3979 24735
subst 24707 24709 24102 24731 24736
refl 24704
law 24738
subst 24706 24699 24102 24737 24739
+ 1 24701
= 24702 24741
= 8499 1
* 1 148
= 8490 59
refl 24744
law 24746
subst 24745 148 2711 6182 24747
spec 24734 5 24735
subst 24743 24744 16496 24748 24749
refl 24700
law 24751
subst 24742 24698 16496 24750 24752
subst 24703 24704 24663 24740 24753
* 8146 25
+ 8499 24732
= 24755 24756
* 8151 8
* 8151 5
+ 24759 8500
= 24758 24760
all 24761
spec 74 2648 3306
spec 24762 5 24763
spec 24757 3979 24764
subst 24697 24700 24663 24754 24765
refl 24694
law 24767
subst 24696 24688 24663 24766 24768
+ 1 24691
= 24692 24770
refl 24689
law 24772
subst 24771 24408 24398 24413 24773
subst 24693 24694 24664 24769 24774
* 24514 1
+ 59 24732
= 24776 24777
spec 79 2648 9679
spec 24778 24156 24779
subst 24662 24689 24664 24775 24780
subst 24662 24664 24519 24687 24781
refl 24659
law 24783
subst 24661 24653 24519 24782 24784
+ 1 24656
= 24657 24786
= 24655 1
* 51 3979
+ 240 24789
* 51 5112
+ 6324 24791
= 24792 1
+ 5 24789
+ 17 24791
= 24795 25
spec 56 3979 3306
refl 24794
law 24798
subst 24796 24789 3979 24797 24799
+ 1 24791
= 24792 24801
refl 24790
law 24803
subst 24802 240 5 6335 24804
subst 24793 24794 24156 24800 24805
* 51 25
+ 6324 55
= 24807 24808
spec 17137 5 17138
spec 24809 3979 24810
subst 24788 24790 24156 24806 24811
refl 24654
law 24813
subst 24787 24652 24156 24812 24814
subst 24658 24659 24520 24785 24815
* 24515 1
+ 55 24776
= 24817 24818
spec 6347 24511 6348
spec 24819 24156 24820
subst 24517 24654 24520 24816 24821
subst 24517 24520 24442 24651 24822
* 24512 517
* 24515 24095
= 24825 24817
refl 24824
law 24827
subst 24826 517 24156 24420 24828
* 1 24095
= 24096 24830
= 738 1
+ 24511 51
+ 24514 51
= 24834 1
+ 51 2648
+ 1 24836
spec 9708 2648 9710
+ 2648 51
+ 1 24839
+ 8146 51
+ 5 24841
= 24842 8
+ 8146 1
+ 1 8146
= 24844 24845
spec 15 2648 3306
spec 24846 51 24847
refl 24840
law 24849
subst 24843 24839 24836 24848 24850
+ 24514 1
+ 5 24844
= 24852 24853
spec 22 2648 9720
spec 24854 51 24855
subst 24835 24840 24837 24851 24856
subst 24835 24837 24512 24838 24857
s 24511
= 1 24834
+ 24511 0
s 24861
+ 24514 0
s 24863
= 24864 193
add0 24511
law 24866
refl 24862
law 24868
subst 24865 24861 24511 24867 24869
addS 24511 0
law 24871
subst 24835 24862 24859 24870 24872
refl 24833
law 24874
subst 24860 24833 24859 24873 24875
= 738 193
= 640 1
* 6318 1
* 6320 5
= 24880 1
+ 55 328
+ 240 6396
= 24883 1
+ 1 328
+ 5 6396
= 24886 8
spec 6180 1 6181
refl 24885
law 24889
subst 24887 328 2648 24888 24890
+ 1 6396
= 24883 24892
refl 24882
law 24894
subst 24893 55 1 17650 24895
subst 24884 24885 24511 24891 24896
spec 6342 1 6349
subst 24881 24882 24511 24897 24898
= 640 64
refl 378
law 24901
subst 24900 373 6318 6378 24902
subst 24878 24879 24511 24899 24903
refl 516
law 24905
subst 24877 378 24511 24904 24906
subst 24832 24859 24833 24876 24907
subst 24832 24833 24512 24858 24908
refl 518
law 24910
subst 24831 516 24512 24909 24911
subst 24510 24824 24513 24829 24912
subst 24510 24513 24442 24823 24913
refl 519
law 24915
subst 24509 518 24442 24914 24916
subst 24098 24443 24107 24508 24917
subst 24098 24107 523 24438 24918
gen 24919
gen 24920
gen 24921
gen 24922
mp 528 24094 24923
intro 24924
imp 495 22930
all 24926
imp 24927 89
all 24928
imp 24929 89
imp 204 24930
all 24931
spec 24931 1 3306
mp 92 24933 5200
intro 24934
imp 377 22930
all 24936
imp 24937 89
all 24938
imp 24939 89
imp 451 24940
imp 24931 24941
all 24942
imp 1330 506
all 24944
imp 24945 89
all 24946
imp 24947 89
imp 97 24948
ind 24931
* 6 112
s 24951
* 24952 1
* 260 0
s 24954
= 24953 24955
imp 24956 89
all 24957
imp 24958 89
imp 1330 24959
all 24960
spec 24946 0 3306
spec 181 1 3306
imp 97 186
imp 258 24964
spec 5486 0 5488
spec 24965 1 24966
mp 1330 24967 3306
mp 97 24968 13455
mp 180 24963 24969
intro 24970
dne 24971
intro 24972
gen 24973
mp 24961 24962 24974
intro 24975
intro 24976
mp 24949 24950 24977
spec 22185 5 22186
mp 102 24979 22188
mp 451 24980 3306
mp 204 3306 24981
* 21697 17
s 24983
= 22940 24984
imp 24985 89
all 24986
imp 24987 89
imp 14528 24988
all 24989
imp 24990 89
all 24991
imp 24992 89
* 456 5
= 24994 23131
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
all 24999
* 586 5
= 25001 23142
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
all 25006
imp 25007 89
imp 14491 25008
imp 14324 25009
imp 21695 25010
imp 2980 25011
imp 9584 21741
imp 235 25013
all 25014
* 757 5
s 23167
= 25016 25017
imp 25018 89
all 25019
imp 25020 89
imp 25021 89
all 25022
imp 25023 89
imp 451 25024
imp 13190 25025
imp 25015 25026
imp 3026 25027
all 25028
= 59 762
imp 25030 89
all 25031
imp 25032 89
imp 436 25033
imp 235 25034
all 25035
* 790 5
* 21027 1
s 25038
= 25037 25039
imp 25040 89
all 25041
imp 25042 89
imp 25043 89
all 25044
imp 25045 89
imp 451 25046
imp 447 25047
imp 25036 25048
imp 3190 25049
all 25050
all 25051
spec 472 112 3306
spec 25052 17 25053
spec 25029 17 25054
spec 25012 5 25055
mp 432 25056 3306
mp 443 25057 3306
mp 5187 25058 5640
mp 812 25059 3306
= 7 635
imp 25061 89
all 25062
imp 25063 89
* 23271 17
s 25065
= 23303 25066
imp 25067 89
all 25068
imp 25069 89
imp 25064 25070
all 25071
imp 25072 89
all 25073
imp 25074 89
= 7 861
imp 25076 89
all 25077
imp 25078 89
* 21938 1
* 21969 17
s 25081
= 25080 25082
imp 25083 89
all 25084
imp 25085 89
imp 25079 25086
all 25087
imp 25088 89
all 25089
imp 25090 89
* 127 25066
+ 25092 17
* 23271 25093
s 25094
= 23303 25095
imp 25096 89
all 25097
imp 25098 89
imp 25064 25099
all 25100
* 17 23131
+ 25102 1
spec 25089 25103 3306
* 790 1
= 25105 5
imp 25106 89
all 25107
imp 25108 89
s 23376
* 22989 25110
* 112 25110
+ 25112 5
* 21697 25113
s 25114
= 1 25095
* 23271 1
s 25117
* 127 25118
+ 25119 1
* 23271 25120
s 25121
* 23273 25118
= 25122 25123
* 21969 1
s 25125
* 5 25126
+ 25127 1
* 21969 25128
s 25129
* 21969 5
s 25131
* 25132 25126
= 25130 25133
all 25134
spec 483 21697 3306
spec 25135 112 25136
spec 25124 5 25137
refl 25115
law 25139
subst 25116 25115 25111 25138 25140
imp 5649 89
* 23273 25066
= 23303 25143
imp 25144 89
all 25145
imp 25146 89
* 21969 274
s 25148
= 25105 25149
imp 25150 89
all 25151
imp 25152 89
* 25149 5
= 25105 25154
imp 25155 89
all 25156
imp 25157 89
imp 25153 25158
= 23223 17
imp 25160 89
all 25161
imp 25162 89
= 23223 69
imp 25164 89
all 25165
imp 25166 89
imp 25163 25167
all 25168
* 193 584
s 25170
spec 339 25171 3306
spec 25169 22989 25172
spec 25159 25110 25173
= 7 274
imp 25175 89
all 25176
imp 25177 89
= 25080 25149
imp 25179 89
all 25180
imp 25181 89
imp 23300 25182
spec 25183 1 3306
spec 209 127 22884
spec 342 1 3306
spec 341 127 25186
mp 25064 25187 3306
mp 10450 25185 25188
mp 25142 25189 3306
mp 25178 25184 25190
mp 23307 25174 25191
mp 25147 3306 25192
intro 25193
* 21969 112
s 25195
* 25149 25196
= 25080 25197
imp 25198 89
all 25199
imp 25200 89
subst 5434 1 127 3306 5455
* 861 762
s 25203
* 25204 1
= 25205 5
imp 25206 89
all 25207
imp 25208 89
* 25110 22989
= 1 25143
* 23273 1
* 1 23273
= 25212 25213
spec 66 22989 3306
spec 25214 25110 25215
refl 25111
law 25217
subst 25211 25111 25210 25216 25218
* 20997 1
= 25220 25066
imp 25221 89
all 25222
imp 25223 89
= 25205 25196
imp 25225 89
all 25226
imp 25227 89
* 25196 5
= 25205 25229
imp 25230 89
all 25231
imp 25232 89
imp 25228 25233
* 1038 795
s 25235
* 25236 1
= 25237 17
imp 25238 89
all 25239
imp 25240 89
= 25237 69
imp 25242 89
all 25243
imp 25244 89
imp 25241 25245
all 25246
spec 339 20968 3306
spec 25247 25110 25248
spec 25234 22989 25249
* 20968 17
= 25251 25110
spec 25222 17 3306
mp 25252 25253 3306
intro 25254
mp 25224 25250 25255
subst 25209 25210 25111 25219 25256
subst 25201 127 1 25202 25257
mp 25147 3306 25258
intro 25259
mp 25142 25194 25260
intro 25261
dne 25262
subst 25109 25111 25115 25141 25263
intro 25264
gen 25265
mp 25101 25104 25266
intro 25267
mp 25091 3306 25268
intro 25269
gen 25270
mp 24997 3306 25271
intro 25272
dne 25273
mp 25075 3306 25274
intro 25275
gen 25276
mp 25000 25060 25277
intro 25278
dne 25279
mp 24993 3306 25280
intro 25281
gen 25282
mp 24929 24982 25283
intro 25284
dne 25285
intro 25286
intro 25287
gen 25288
mp 24943 24978 25289
mp 24932 24935 25290
intro 25291
intro 25292
gen 25293
gen 25294
mp 515 24925 25295
intro 25296
* 17 6135
+ 25298 5
* 112 25299
s 25300
= 25301 1
* 17 17
* 5 25303
* 1 25304
+ 5153 3968
+ 25305 25306
+ 51 25307
* 5414 6135
= 1 25309
= 25309 1
+ 51 3968
+ 51 5153
* 25312 25313
+ 51 3979
* 25315 6169
= 25316 1
+ 25305 3968
+ 25313 25318
* 5 24101
+ 25320 3979
+ 6169 25321
= 25322 1
+ 5153 25318
+ 51 25324
+ 2711 25321
+ 51 25326
= 25327 231
+ 25320 1
+ 2711 25329
+ 25320 9099
= 25330 25331
+ 5140 8
+ 5 6173
= 25333 25334
all 25335
spec 34 5153 3306
spec 25336 25305 25337
spec 25332 3968 25338
refl 25325
law 25340
subst 25328 25324 25307 25339 25341
+ 6169 1
+ 51 9099
= 25343 25344
spec 11824 5153 11825
spec 25345 25318 25346
subst 25323 25325 25308 25342 25347
* 51 25313
* 3968 25313
+ 25349 25350
* 51 6169
* 3979 6169
+ 25352 25353
= 25354 1
+ 25313 25350
+ 6169 25353
= 25357 25343
= 25353 1
+ 3968 25305
+ 1 3979
= 5162 25361
spec 15 3968 3306
spec 25362 25305 25363
* 3968 5153
+ 24357 25365
* 3979 51
* 3979 2711
+ 25367 25368
= 25369 1
+ 3968 25365
+ 3979 25368
= 25372 5162
= 25368 1
* 1 25303
* 5 25375
* 5 24100
* 17 25377
= 25378 1
* 64 25303
spec 17200 25303 17201
* 59 25303
* 69 24100
* 1 24100
= 25383 25384
refl 25382
law 25386
subst 25385 59 64 17236 25387
= 1 25383
spec 84 25303 17241
subst 25389 25382 25376 25390 25387
subst 25379 25382 25380 25388 25391
subst 25379 25380 25305 25381 25392
* 17 5153
* 5 25394
* 112 2711
* 17 25396
= 25397 70
= 25396 1
* 5153 17
spec 9105 17 9107
* 70 17
* 148 112
= 25403 2648
refl 25402
law 25405
subst 25404 70 5153 9112 25406
= 1 25403
spec 8456 17 9117
subst 25408 25402 25394 25409 25406
subst 25399 25402 25400 25407 25410
subst 25399 25400 25375 25401 25411
refl 25395
law 25413
subst 25398 25394 25375 25412 25414
spec 8453 5153 8459
subst 25374 25395 25376 25415 25416
subst 25374 25376 25305 25393 25417
refl 25371
law 25419
subst 25373 25365 25305 25418 25420
+ 1 25368
= 25369 25422
spec 53 3968 3306
refl 25366
law 25425
subst 25423 24357 3968 25424 25426
subst 25370 25371 25360 25421 25427
* 3979 231
+ 25367 8451
= 25429 25430
* 5112 8
* 5112 5
+ 25433 10878
= 25432 25434
all 25435
spec 74 3968 3306
spec 25436 51 25437
spec 25431 5153 25438
subst 25359 25366 25360 25428 25439
subst 25359 25360 25318 25364 25440
refl 25356
law 25442
subst 25358 25350 25318 25441 25443
+ 1 25353
= 25354 25445
= 25352 1
* 51 5153
+ 7793 25448
* 51 2711
+ 7793 25450
= 25451 1
+ 51 25448
+ 51 25450
= 25454 231
spec 56 5153 3306
refl 25453
law 25457
subst 25455 25448 5153 25456 25458
+ 1 25450
= 25451 25460
refl 25449
law 25462
subst 25461 7793 51 7794 25463
subst 25452 25453 25313 25459 25464
* 51 231
+ 7793 55
= 25466 25467
spec 17137 51 17138
spec 25468 5153 25469
subst 25447 25449 25313 25465 25470
refl 25351
law 25472
subst 25446 25349 25313 25471 25473
subst 25355 25356 25319 25444 25474
* 25315 1
+ 55 8451
= 25476 25477
spec 6347 3968 6348
spec 25478 25313 25479
subst 25317 25351 25319 25475 25480
subst 25317 25319 25308 25348 25481
* 25312 474
* 25315 6135
= 25484 25476
= 6135 1
+ 5153 51
+ 1 2711
= 9099 25488
spec 15 5153 3306
spec 25489 51 25490
= 1 6172
= 6172 1
+ 5153 0
s 25494
= 6192 193
add0 5153
law 25497
refl 25495
law 25499
subst 25496 25494 5153 25498 25500
addS 5153 0
law 25502
subst 25493 25495 5154 25501 25503
refl 25487
law 25505
subst 25492 25487 5154 25504 25506
= 6135 193
refl 474
law 25509
subst 25508 70 5153 9112 25510
subst 25486 5154 25487 25507 25511
subst 25486 25487 25313 25491 25512
refl 25483
law 25514
subst 25485 474 25313 25513 25515
* 1 6135
= 25309 25517
= 5414 1
+ 3968 51
spec 25362 51 25363
+ 3979 51
= 1 25522
= 25522 1
+ 3968 0
s 25525
+ 3979 0
s 25527
= 25528 193
add0 3968
law 25530
refl 25526
law 25532
subst 25529 25525 3968 25531 25533
addS 3968 0
law 25535
subst 25524 25526 3969 25534 25536
refl 25520
law 25538
subst 25523 25520 3969 25537 25539
= 5414 193
refl 479
law 25542
subst 25541 69 3968 8466 25543
subst 25519 3969 25520 25540 25544
subst 25519 25520 25312 25521 25545
refl 480
law 25547
subst 25518 479 25312 25546 25548
subst 25311 25483 25314 25516 25549
subst 25311 25314 25308 25482 25550
subst 25310 480 25308 25551 25548
+ 25307 51
+ 2711 3979
+ 25320 25554
+ 25555 51
= 25556 1
+ 51 25306
+ 25305 25558
+ 25320 231
+ 51 25329
= 25560 25561
* 17 24121
+ 25563 8
+ 25563 1
+ 5 25565
= 25564 25566
all 25567
spec 34 25305 3306
spec 25568 51 25569
spec 25562 25306 25570
+ 25306 51
+ 25305 25572
+ 25554 51
+ 25320 25574
= 25575 25329
= 25574 1
+ 5153 25312
+ 2711 231
= 25579 25344
spec 25336 51 25337
spec 25580 3968 25581
+ 5153 25520
+ 2711 25522
= 25584 9099
refl 25583
law 25586
subst 25585 25520 25312 25521 25587
+ 25554 1
+ 2711 5162
= 25589 25590
+ 5140 5
+ 25592 1
= 25593 25333
all 25594
spec 23 5153 3306
spec 25595 3968 25596
spec 25591 51 25597
subst 25577 25583 25578 25588 25598
subst 25577 25578 25558 25582 25599
refl 25573
law 25601
subst 25576 25572 25558 25600 25602
+ 25555 1
+ 25320 25589
= 25604 25605
+ 25563 5
+ 25607 1
= 25608 25564
all 25609
spec 23 25305 3306
spec 25610 25306 25611
spec 25606 51 25612
subst 25557 25573 25559 25603 25613
subst 25557 25559 25308 25571 25614
s 25307
= 1 25556
+ 25307 0
s 25618
+ 25555 0
s 25620
= 25621 193
add0 25307
law 25623
refl 25619
law 25625
subst 25622 25618 25307 25624 25626
addS 25307 0
law 25628
subst 25557 25619 25616 25627 25629
refl 25553
law 25631
subst 25617 25553 25616 25630 25632
= 25301 193
= 25300 1
* 1 3968
+ 25636 5
+ 1 25637
* 17 25638
* 5 3979
+ 25640 17
+ 5 25641
* 112 25642
= 25643 1
* 17 25637
+ 70 25645
* 112 25641
+ 148 25647
= 25648 1
+ 5153 25645
+ 2711 25647
= 25651 9099
= 25647 1
* 17 25636
+ 25654 69
* 112 25640
+ 25656 421
= 25657 1
+ 25305 69
+ 25320 421
= 25660 25329
refl 25659
law 25662
subst 25661 69 3968 8466 25663
+ 1 421
= 25657 25665
= 25656 1
* 17 3968
* 1 25668
* 5 24708
= 25670 59
= 24708 1
* 3968 17
spec 8453 17 8459
* 69 17
= 24714 2648
refl 25675
law 25677
subst 25676 69 3968 8466 25678
= 1 24714
spec 8473 17 8479
subst 25680 25675 25668 25681 25678
subst 25672 25675 25673 25679 25682
subst 25672 25673 25304 25674 25683
refl 25669
law 25685
subst 25671 25668 25304 25684 25686
* 5153 3968
spec 9105 3968 9107
* 70 3968
* 148 3979
= 25691 24099
refl 25690
law 25693
subst 25692 70 5153 9112 25694
= 1 25691
spec 8456 3968 9117
subst 25696 25690 25654 25697 25694
subst 25667 25690 25688 25695 25698
subst 25667 25688 25669 25689 25699
subst 25667 25669 25305 25687 25700
refl 25655
law 25702
subst 25666 25654 25305 25701 25703
subst 25658 25659 25318 25664 25704
+ 25640 1
* 112 25706
+ 25656 328
= 25707 25708
spec 9137 25636 9138
spec 25709 5 25710
subst 25653 25655 25318 25705 25711
refl 25650
law 25713
subst 25652 25645 25318 25712 25714
+ 1 25647
= 25648 25716
refl 25646
law 25718
subst 25717 70 5153 9112 25719
subst 25649 25650 25324 25715 25720
spec 9133 25637 9139
subst 25644 25646 25324 25721 25722
subst 25644 25324 25307 25339 25723
= 25300 328
= 25299 1
+ 25637 1
+ 25641 5
= 25728 1
+ 25636 13
+ 25640 8
+ 5 25706
= 25731 25732
* 17 5112
+ 25734 8
+ 25734 1
+ 5 25736
= 25735 25737
all 25738
spec 34 25636 3306
spec 25739 1 25740
spec 25733 5 25741
+ 25636 8
+ 25640 18
= 25744 25706
refl 25743
law 25746
subst 25745 8 13 23708 25747
+ 25641 1
+ 25640 25
= 25749 25750
+ 25734 5
+ 25752 1
= 25753 25735
all 25754
spec 23 25636 3306
spec 25755 5 25756
spec 25751 1 25757
subst 25729 25743 25730 25748 25758
subst 25729 25730 25638 25742 25759
= 25299 13
= 25298 1
* 5 25313
* 17 6169
= 25764 1
+ 5 25636
spec 22903 25636 22904
* 5 5153
+ 9148 25768
* 17 2711
+ 9610 25770
= 25771 1
+ 5 25768
+ 17 25770
= 25774 25
= 25770 1
* 64 17
spec 17200 17 17201
* 59 17
* 69 112
= 25780 2648
refl 25779
law 25782
subst 25781 59 64 17236 25783
= 1 25780
spec 84 17 17241
subst 25785 25779 25768 25786 25783
subst 25776 25779 25777 25784 25787
subst 25776 25777 25636 25778 25788
refl 25773
law 25790
subst 25775 25768 25636 25789 25791
+ 1 25770
= 25771 25793
refl 25769
law 25795
subst 25794 9148 5 10278 25796
subst 25772 25773 25766 25792 25797
spec 10284 5153 10287
subst 25765 25769 25766 25798 25799
subst 25765 25766 25637 25767 25800
= 25298 70
refl 475
law 25803
subst 25802 474 25313 25513 25804
subst 25762 25763 25637 25801 25805
refl 476
law 25807
subst 25761 475 25637 25806 25808
subst 25726 25727 25638 25760 25809
refl 477
law 25811
subst 25725 476 25638 25810 25812
subst 25635 25639 25307 25724 25813
refl 478
law 25815
subst 25634 477 25307 25814 25816
subst 25302 25616 25553 25633 25817
subst 25302 25553 25308 25615 25818
subst 25302 25308 480 25552 25819
gen 25820
gen 25821
gen 25822
mp 484 25297 25823
intro 25824
* 19791 5
* 20968 1
s 25827
= 25826 25828
imp 25829 89
all 25830
imp 25831 89
imp 25832 89
all 25833
imp 25834 89
= 58 274
imp 25836 89
all 25837
spec 21694 193 3306
spec 314 1 3306
mp 314 25839 25840
imp 707 186
imp 21580 25842
spec 5486 17 5488
spec 25843 112 25844
+ 193 5
= 25846 17
spec 493 5 3306
+ 6 17
= 25849 1
+ 51 13
+ 168 5
= 1 25852
= 25852 1
+ 12864 5
= 25855 1
+ 51 18
= 25857 231
refl 9707
law 25859
subst 25858 8 13 23708 25860
+ 12864 1
+ 51 25
= 25862 25863
spec 11824 5 11825
spec 25864 1 25865
subst 25856 9707 25851 25861 25866
= 25852 13
= 168 1
spec 22903 51 22904
= 1 12869
= 12869 1
= 12874 193
refl 5507
law 25874
subst 25873 5506 5 14886 25875
addS 5 0
law 25877
subst 25872 5507 6 25876 25878
refl 5501
law 25880
subst 25871 5501 6 25879 25881
subst 25869 5501 6343 25870 25882
refl 7
law 25884
subst 25868 6 6343 25883 25885
subst 25854 11822 25851 25867 25886
subst 25853 7 25851 25887 25885
+ 231 5
spec 11824 1 11825
spec 11823 5 25890
= 25849 42
refl 25846
law 25893
subst 25892 193 231 5528 25894
subst 25850 25889 25851 25891 25895
subst 25850 25851 7 25888 25896
subst 25850 7 17 3306 25897
mp 25847 25848 25898
intro 25899
mp 495 25845 25900
mp 1870 25901 3306
mp 14491 25841 25902
* 21832 5
s 25220
= 25904 25905
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
all 25910
imp 25911 89
* 19791 1
* 19790 19790
* 19790 25914
s 25915
= 25913 25916
imp 25917 89
all 25918
= 231 19790
imp 25920 89
all 25921
imp 25922 89
spec 419 452 3306
spec 15241 274 15242
mp 15231 25925 15244
mp 3026 25926 3306
mp 25923 25924 25927
* 635 762
s 25929
* 25930 5
s 25205
= 25931 25932
imp 25933 89
all 25934
imp 25935 89
imp 25936 89
all 25937
imp 25938 89
* 633 21831
* 6092 25940
+ 25941 5
* 21832 25942
= 25943 25905
imp 25944 89
all 25945
imp 25946 89
* 373 19790
* 2288 25948
+ 25949 1
spec 25937 25950 3306
* 19791 25950
* 20968 25949
s 25953
= 25952 25954
spec 25945 25949 3306
= 25943 1
* 19791 25949
+ 25958 25913
* 21832 25941
+ 25960 25904
= 25961 1
+ 25958 25916
* 21831 21831
* 21831 25964
s 25965
+ 25960 25966
= 25967 1
* 585 25949
s 25969
+ 25958 25970
* 20906 25941
s 25972
+ 25960 25973
= 25974 1
+ 19791 585
* 25976 25949
s 25977
+ 21832 20906
* 25979 25941
s 25980
* 1 25941
s 25982
= 25981 25983
= 1 20997
= 20997 1
+ 373 168
* 25987 584
s 25988
+ 633 373
* 25990 591
s 25991
= 25992 1
+ 19790 585
s 25994
= 1 25979
+ 21832 1
+ 21831 1
s 25998
= 25997 25999
spec 11 19790 3306
spec 26000 585 26001
refl 25976
law 26003
subst 25996 25976 25995 26002 26004
= 25992 193
* 25990 1
+ 643 378
= 26007 26008
+ 635 5
* 26010 1
+ 15372 59
= 26011 26012
all 26013
spec 80 373 3306
spec 26014 168 26015
spec 26009 584 26016
refl 25989
law 26018
subst 26006 25988 25994 26017 26019
subst 25993 25995 25976 26005 26020
s 5654
= 20997 26022
s 1555
= 1 25990
addS 373 17
law 26026
refl 25987
law 26028
subst 26025 25987 26024 26027 26029
+ 633 112
= 1 26031
refl 1555
law 26033
subst 26032 1555 127 3306 26034
subst 4016 127 1555 26035 5086
subst 4012 26024 25987 26030 26036
refl 20968
law 26038
subst 26023 633 25987 26037 26039
subst 25986 25989 25976 26021 26040
subst 25985 20968 25976 26041 26039
refl 25978
law 26043
subst 25984 25976 20968 26042 26044
+ 25958 25969
s 26046
+ 25960 25972
s 26048
= 26049 193
= 1 25980
* 25979 1
* 21832 1
* 20906 1
+ 26053 26054
= 26052 26055
+ 25930 5
* 26057 1
* 25930 1
+ 26059 59
= 26058 26060
all 26061
spec 80 19791 3306
spec 26062 585 26063
spec 26056 25949 26064
refl 25977
law 26066
subst 26051 25977 26046 26065 26067
refl 26047
law 26069
subst 26050 26046 25977 26068 26070
addS 25958 25969
law 26072
subst 25975 26047 25978 26071 26073
subst 25975 25978 25954 26045 26074
+ 25960 193
= 25967 26076
= 1 25972
= 25972 1
* 168 2288
* 584 25948
* 26080 26081
* 591 25940
* 1 26083
= 26084 25965
* 373 6092
= 1 26086
= 26086 1
* 373 909
* 633 19559
= 26090 643
refl 26089
law 26092
subst 26091 909 584 3306 26093
+ 25640 2711
+ 3968 26095
+ 5 26096
= 1 26090
= 26090 1
+ 5 3968
* 6318 26100
* 6320 9599
= 26102 1
+ 26100 26095
+ 9599 1
+ 17 5162
= 26105 26106
spec 10257 3968 10258
spec 26107 26095 26108
* 51 26100
* 112 26100
+ 26110 26111
* 51 9599
* 127 9599
+ 26113 26114
= 26115 1
+ 26100 26111
+ 9599 26114
= 26118 26105
= 26114 1
+ 2711 25640
spec 6175 25640 6176
* 112 3968
+ 148 26123
* 127 3979
+ 146 26125
= 26126 1
+ 2711 26123
+ 5140 26125
= 26129 6173
= 26125 1
* 5 421
* 17 8134
= 26133 70
refl 26132
law 26135
subst 26134 421 3979 9672 26136
* 2711 17
* 5140 1
* 17 6179
= 26139 26140
spec 8457 112 8458
spec 26141 17 26142
* 148 17
* 146 112
= 26145 2648
refl 26144
law 26147
subst 26146 148 2711 6182 26148
= 1 26145
* 146 1
* 127 70
= 26151 26152
spec 16982 5 16983
spec 26153 17 26154
subst 26150 26144 26123 26155 26148
subst 26131 26144 26138 26149 26156
subst 26131 26138 26132 26143 26157
subst 26131 26132 25640 26137 26158
refl 26128
law 26160
subst 26130 26123 25640 26159 26161
+ 1 26125
= 26126 26163
refl 26124
law 26165
subst 26164 148 2711 6182 26166
subst 26127 26128 26121 26162 26167
* 127 25
+ 146 6179
= 26169 26170
* 274 8
+ 6405 8150
= 26172 26173
all 26174
spec 74 112 3306
spec 26175 5 26176
spec 26171 3968 26177
subst 26120 26124 26121 26168 26178
subst 26120 26121 26095 26122 26179
refl 26117
law 26181
subst 26119 26111 26095 26180 26182
+ 1 26114
= 26115 26184
= 26113 1
* 51 3968
+ 240 26187
+ 6324 24789
= 26189 1
+ 5 26187
+ 17 24789
= 26192 25
spec 56 3968 3306
refl 26191
law 26195
subst 26193 26187 3968 26194 26196
+ 1 24789
= 26189 26198
refl 26188
law 26200
subst 26199 240 5 6335 26201
subst 26190 26191 26100 26197 26202
spec 24809 3968 24810
subst 26186 26188 26100 26203 26204
refl 26112
law 26206
subst 26185 26110 26100 26205 26207
subst 26116 26117 26104 26183 26208
spec 6342 26100 6349
subst 26103 26112 26104 26209 26210
subst 26103 26104 26097 26109 26211
* 6318 909
* 6320 19559
= 26214 6340
= 19559 1
* 12864 5
* 6318 17
= 26218 1
+ 240 69
+ 6324 421
= 26221 1
+ 5 69
+ 17 421
= 26224 25
refl 26223
law 26226
subst 26225 69 3968 8466 26227
= 26221 25665
refl 26220
law 26230
subst 26229 240 5 6335 26231
subst 26222 26223 26100 26228 26232
= 24879 24882
spec 6347 17 6348
spec 26234 5 26235
subst 26219 26220 26100 26233 26236
= 19559 5153
refl 909
law 26239
subst 26238 168 12864 12887 26240
subst 26216 26217 26100 26237 26241
refl 26213
law 26243
subst 26215 909 26100 26242 26244
* 1 19559
= 26090 26246
subst 26247 373 6318 6378 26093
subst 26099 26213 26101 26245 26248
subst 26099 26101 26097 26212 26249
subst 26098 26089 26097 26250 26093
* 12864 6315
* 6318 10251
= 26253 1
+ 3968 25640
+ 6315 26255
+ 3979 25734
+ 10251 26257
= 26258 1
+ 2711 26255
+ 5 26260
+ 5140 26257
+ 17 26262
= 26263 25
= 26262 1
+ 3968 26121
+ 5140 25734
+ 3979 26267
= 26268 5162
refl 26266
law 26270
subst 26269 26121 26095 26122 26271
+ 5140 5162
+ 3979 6173
= 26273 26274
+ 869 8
+ 869 1
+ 5 26277
= 26276 26278
all 26279
spec 34 2711 3306
spec 26280 3968 26281
spec 26275 25640 26282
subst 26265 26266 26096 26272 26283
refl 26261
law 26285
subst 26264 26260 26096 26284 26286
spec 10254 26255 10259
subst 26259 26261 26097 26287 26288
* 51 6315
* 17 6315
+ 26290 26291
* 51 10251
* 112 10251
+ 26293 26294
= 26295 1
+ 6315 26291
+ 10251 26294
= 26298 10252
= 26294 1
+ 69 25770
* 112 5140
+ 421 26302
= 26303 1
+ 3968 25770
+ 3979 26302
= 26306 5162
= 26302 1
* 3968 112
spec 8453 112 8459
* 421 127
= 26311 5895
refl 25780
law 26313
subst 26312 69 3968 8466 26314
= 1 26311
spec 8473 112 8479
subst 26316 25780 25770 26317 26314
subst 26308 25780 26309 26315 26318
subst 26308 26309 25640 26310 26319
refl 26305
law 26321
subst 26307 25770 25640 26320 26322
+ 1 26302
= 26303 26324
refl 26301
law 26326
subst 26325 69 3968 8466 26327
subst 26304 26305 26255 26323 26328
* 112 25
+ 421 328
= 26330 26331
spec 9137 5 9138
spec 26332 2711 26333
subst 26300 26301 26255 26329 26334
refl 26297
law 26336
subst 26299 26291 26255 26335 26337
+ 1 26294
= 26295 26339
= 26293 1
+ 240 25450
* 51 5140
+ 6324 26343
= 26344 1
+ 5 25450
+ 17 26343
= 26347 25
spec 56 2711 3306
refl 26346
law 26350
subst 26348 25450 2711 26349 26351
+ 1 26343
= 26344 26353
refl 26342
law 26355
subst 26354 240 5 6335 26356
subst 26345 26346 6315 26352 26357
spec 24809 2711 24810
subst 26341 26342 6315 26358 26359
refl 26292
law 26361
subst 26340 26290 6315 26360 26362
subst 26296 26297 26256 26338 26363
spec 26234 6315 26235
subst 26254 26292 26256 26364 26365
subst 26254 26256 26097 26289 26366
* 12864 2288
* 6318 6092
= 26369 24879
refl 26368
law 26371
subst 26370 2288 6315 6382 26372
* 1 6092
= 26086 26374
refl 26080
law 26376
subst 26375 168 12864 12887 26377
subst 26088 26368 26252 26373 26378
subst 26088 26252 26097 26367 26379
subst 26088 26097 26089 26251 26380
subst 26088 26089 19790 26094 26381
subst 26087 26080 19790 26382 26377
* 21831 1
= 26384 25965
= 1 26083
= 26083 1
* 584 373
* 26388 19790
* 591 633
* 26390 21831
* 1 21831
= 26391 26392
spec 5655 373 5656
refl 26389
law 26395
subst 26393 26388 19790 26394 26396
= 1 26391
* 26390 1
* 591 643
= 26399 26400
spec 12553 373 12554
spec 26401 19790 26402
subst 26398 26389 26081 26403 26396
subst 26387 26389 25914 26397 26404
refl 26081
law 26406
subst 26386 26081 25914 26405 26407
refl 25915
law 26409
subst 26385 25914 26081 26408 26410
subst 26085 19790 26080 26383 26411
* 6092 1
* 20906 26413
* 26086 5653
= 26414 26415
* 20952 59
* 640 10663
= 26417 26418
all 26419
* 7159 59
* 1476 70
= 26421 26422
all 26423
all 26424
spec 427 168 3306
spec 26425 584 26426
spec 26420 2288 26427
spec 26416 25948 26428
subst 26079 26082 25915 26412 26429
refl 25969
law 26431
subst 26078 25969 25915 26430 26432
refl 25963
law 26434
subst 26077 25915 25969 26433 26435
subst 25968 25971 25954 26075 26436
+ 25960 1
= 25961 26438
refl 25959
law 26440
subst 26439 25913 25916 3306 26441
subst 25962 25963 25954 26437 26442
+ 25941 1
* 21832 26444
+ 25960 26053
= 26445 26446
* 25930 8
+ 25931 26059
= 26448 26449
all 26450
spec 74 19791 3306
spec 26451 25949 26452
spec 26447 1 26453
subst 25957 25959 25954 26443 26454
mp 25955 25956 26455
intro 26456
mp 25947 25951 26457
intro 26458
mp 25939 3306 26459
intro 26460
gen 26461
mp 25919 25928 26462
intro 26463
dne 26464
mp 25912 3306 26465
intro 26466
gen 26467
mp 25838 25903 26468
intro 26469
dne 26470
mp 25835 3306 26471
intro 26472
gen 26473
mp 450 3306 26474
intro 26475
dne 26476
intro 26477
intro 26478
intro 26479
intro 26480
gen 26481
gen 26482
gen 26483
gen 26484
mp 473 25825 26485
intro 26486
* 8134 69
= 26488 1
* 112 83
* 112 69
* 127 26491
= 26492 1
* 112 17199
* 146 148
= 1 26495
spec 26153 70 26154
refl 423
law 26498
subst 26496 423 26494 26497 26499
= 26492 6179
= 26491 1
* 17 148
= 1 26503
= 26503 1
= 26503 70
refl 17199
law 26507
subst 26506 70 5153 9112 26508
subst 26505 25768 25636 25789 26509
subst 26504 17199 25636 26510 26508
* 17 64
= 26123 1
* 1 69
= 26132 59
refl 26514
law 26516
subst 26515 69 3968 8466 26517
* 5153 5
spec 9105 5 9107
* 70 5
= 26144 5153
refl 26521
law 26523
subst 26522 70 5153 9112 26524
= 1 26144
spec 8456 5 9117
subst 26526 26521 26512 26527 26524
subst 26513 26521 26519 26525 26528
subst 26513 26519 26514 26520 26529
subst 26513 26514 25636 26518 26530
= 26491 328
refl 83
law 26533
subst 26532 59 64 17236 26534
subst 26502 26512 25636 26531 26535
subst 26502 25636 17199 26511 26536
refl 26490
law 26538
subst 26501 83 17199 26537 26539
subst 26493 26494 423 26500 26540
spec 24723 59 24724
subst 26489 26490 423 26541 26542
gen 26543
gen 26544
gen 26545
gen 26546
mp 428 26487 26547
intro 26548
spec 236 1 3306
mp 235 26550 3306
* 17 25303
s 26552
= 1503 26553
imp 26554 89
all 26555
imp 26556 89
s 59
* 6 26558
= 26559 414
spec 26555 26558 3306
* 193 4007
* 1 1
* 1 26563
s 26564
= 26562 26565
subst 5946 5 193 3306 5954
* 6 5
s 26568
* 20023 26569
= 26570 1
+ 26563 26564
+ 26563 26572
+ 26563 26573
+ 1 26574
+ 1 26575
+ 1 26576
+ 51 26577
+ 51 26578
* 193 193
* 193 26580
s 26581
* 6 6
* 6 26583
s 26584
= 1 26585
= 26585 1
+ 26578 51
+ 412 413
+ 412 26589
+ 412 26590
+ 5 26591
+ 5 26592
+ 5 26593
+ 51 26594
+ 26595 51
= 26596 1
+ 26577 51
+ 51 26598
+ 26594 51
+ 51 26600
= 26601 231
= 26600 1
+ 51 26576
+ 1 26604
spec 9708 26576 9710
+ 26576 51
+ 1 26607
+ 26593 51
+ 5 26609
= 26610 8
= 26609 1
+ 51 26575
+ 1 26613
spec 9708 26575 9710
+ 26575 51
+ 1 26616
+ 26592 51
+ 5 26618
= 26619 8
= 26618 1
+ 51 26574
+ 1 26622
spec 9708 26574 9710
+ 26574 51
+ 1 26625
+ 26591 51
+ 5 26627
= 26628 8
= 26627 1
+ 51 26573
+ 26563 26631
+ 412 231
+ 412 1
+ 51 26634
= 26633 26635
+ 25303 8
+ 25303 1
+ 5 26638
= 26637 26639
all 26640
spec 34 26563 3306
spec 26641 51 26642
spec 26636 26573 26643
+ 26573 51
+ 26563 26645
+ 26590 51
+ 412 26647
= 26648 26634
= 26647 1
+ 51 26572
+ 26563 26651
spec 26636 26572 26643
+ 26572 51
+ 26563 26654
+ 26589 51
+ 412 26656
= 26657 26634
= 26656 1
+ 51 26564
+ 26563 26660
spec 26636 26564 26643
+ 26564 51
+ 26563 26663
+ 413 51
+ 412 26665
= 26666 26634
+ 413 1
+ 1 413
= 26668 26669
spec 15 26564 3306
spec 26670 51 26671
refl 26664
law 26673
subst 26667 26663 26660 26672 26674
+ 26589 1
+ 412 26668
= 26676 26677
+ 25303 5
+ 26679 1
= 26680 26637
all 26681
spec 23 26563 3306
spec 26682 26564 26683
spec 26678 51 26684
subst 26659 26664 26661 26675 26685
subst 26659 26661 26651 26662 26686
refl 26655
law 26688
subst 26658 26654 26651 26687 26689
+ 26590 1
+ 412 26676
= 26691 26692
spec 26682 26572 26683
spec 26693 51 26694
subst 26650 26655 26652 26690 26695
subst 26650 26652 26631 26653 26696
refl 26646
law 26698
subst 26649 26645 26631 26697 26699
+ 26591 1
+ 412 26691
= 26701 26702
spec 26682 26573 26683
spec 26703 51 26704
subst 26630 26646 26632 26700 26705
subst 26630 26632 26622 26644 26706
refl 26626
law 26708
subst 26629 26625 26622 26707 26709
+ 26592 1
+ 5 26701
= 26711 26712
spec 22 26574 9720
spec 26713 51 26714
subst 26621 26626 26623 26710 26715
subst 26621 26623 26613 26624 26716
refl 26617
law 26718
subst 26620 26616 26613 26717 26719
+ 26593 1
+ 5 26711
= 26721 26722
spec 22 26575 9720
spec 26723 51 26724
subst 26612 26617 26614 26720 26725
subst 26612 26614 26604 26615 26726
refl 26608
law 26728
subst 26611 26607 26604 26727 26729
+ 26594 1
+ 5 26721
= 26731 26732
spec 22 26576 9720
spec 26733 51 26734
subst 26603 26608 26605 26730 26735
subst 26603 26605 26578 26606 26736
refl 26599
law 26738
subst 26602 26598 26578 26737 26739
+ 26595 1
+ 51 26731
= 26741 26742
spec 11824 26577 11825
spec 26743 51 26744
subst 26597 26599 26579 26740 26745
s 26578
= 1 26596
+ 26578 0
s 26749
+ 26595 0
s 26751
= 26752 193
add0 26578
law 26754
refl 26750
law 26756
subst 26753 26749 26578 26755 26757
addS 26578 0
law 26759
subst 26597 26750 26747 26758 26760
refl 26588
law 26762
subst 26748 26588 26747 26761 26763
= 26585 193
= 26584 1
+ 1 26563
+ 1 26767
+ 51 26768
* 231 26769
+ 5 412
+ 5 26771
+ 51 26772
* 6343 26773
= 26774 1
+ 1 26573
+ 26769 26776
+ 5 26590
+ 26773 26778
= 26779 1
+ 26768 26776
+ 51 26781
+ 26772 26778
+ 51 26783
= 26784 231
= 26783 1
+ 26767 26776
+ 1 26787
+ 26771 26778
+ 5 26789
= 26790 8
= 26789 1
+ 26563 26776
+ 1 26793
+ 412 26778
+ 5 26795
= 26796 8
+ 412 8
+ 5 26634
= 26798 26799
spec 26641 1 26642
spec 26800 26573 26801
refl 26794
law 26803
subst 26797 26793 26575 26802 26804
+ 26771 1
= 26806 26799
spec 22 26563 9720
spec 26807 26776 26808
subst 26792 26794 26576 26805 26809
refl 26788
law 26811
subst 26791 26787 26576 26810 26812
+ 26772 1
+ 5 26806
= 26814 26815
spec 22 26767 9720
spec 26816 26776 26817
subst 26786 26788 26577 26813 26818
refl 26782
law 26820
subst 26785 26781 26577 26819 26821
+ 26773 1
+ 51 26814
= 26823 26824
spec 11824 26768 11825
spec 26825 26776 26826
subst 26780 26782 26578 26822 26827
* 51 26769
* 1 26769
+ 26829 26830
* 51 26773
* 5 26773
+ 26832 26833
= 26834 1
+ 26769 26830
+ 26773 26833
= 26837 26823
= 26833 1
* 1 26768
+ 52 26840
* 5 26772
+ 9148 26842
= 26843 1
+ 1 26840
+ 5 26842
= 26846 8
= 26842 1
* 1 26767
+ 26563 26849
* 5 26771
+ 412 26851
= 26852 26634
* 5 8
+ 412 59
= 26854 26855
spec 73 1 9159
spec 26856 26563 26857
refl 26850
law 26859
subst 26853 26849 26572 26858 26860
spec 26856 26767 26857
subst 26848 26850 26573 26861 26862
refl 26845
law 26864
subst 26847 26840 26573 26863 26865
+ 1 26842
= 26843 26867
refl 26841
law 26869
subst 26868 52 1 9152 26870
subst 26844 26845 26776 26866 26871
spec 9158 26768 9160
subst 26839 26841 26776 26872 26873
refl 26836
law 26875
subst 26838 26830 26776 26874 26876
+ 1 26833
= 26834 26878
= 26832 1
* 51 26768
+ 7793 26881
* 51 26772
+ 7793 26883
= 26884 1
+ 51 26881
+ 51 26883
= 26887 231
= 26883 1
* 51 26767
+ 55 26890
* 51 26771
+ 240 26892
= 26893 1
+ 1 26890
+ 5 26892
= 26896 8
= 26892 1
* 51 26563
+ 55 26899
* 51 412
+ 240 26901
= 26902 1
+ 1 26899
+ 5 26901
= 26905 8
spec 56 26563 3306
refl 26904
law 26908
subst 26906 26899 26563 26907 26909
+ 1 26901
= 26902 26911
refl 26900
law 26913
subst 26912 55 1 17650 26914
subst 26903 26904 26767 26910 26915
spec 17137 1 17138
spec 17136 26563 26917
subst 26898 26900 26767 26916 26918
refl 26895
law 26920
subst 26897 26890 26767 26919 26921
+ 1 26892
= 26893 26923
refl 26891
law 26925
subst 26924 55 1 17650 26926
subst 26894 26895 26768 26922 26927
spec 17136 26767 26917
subst 26889 26891 26768 26928 26929
refl 26886
law 26931
subst 26888 26881 26768 26930 26932
+ 1 26883
= 26884 26934
refl 26882
law 26936
subst 26935 7793 51 7794 26937
subst 26885 26886 26769 26933 26938
spec 25468 26768 25469
subst 26880 26882 26769 26939 26940
refl 26831
law 26942
subst 26879 26829 26769 26941 26943
subst 26835 26836 26777 26877 26944
spec 6347 1 6348
spec 6346 26769 26946
subst 26775 26831 26777 26945 26947
subst 26775 26777 26578 26828 26948
* 231 26580
* 6343 26583
= 26951 6344
= 26583 1
* 231 231
* 6343 6343
= 26955 1
+ 231 26767
spec 11823 26767 25890
* 1 231
+ 25466 26959
* 51 6343
* 5 6343
+ 26961 26962
= 26963 1
+ 231 26959
+ 6343 26962
= 26966 11822
= 26962 1
+ 52 26563
+ 9148 412
+ 1 412
= 26970 26971
refl 26969
law 26973
subst 26972 52 1 9152 26974
spec 9158 1 9160
subst 26968 26969 26767 26975 26976
refl 26965
law 26978
subst 26967 26959 26767 26977 26979
+ 1 26962
= 26963 26981
= 26961 1
+ 7793 240
= 26984 1
+ 51 55
+ 51 240
= 26987 231
refl 26986
law 26989
subst 26988 55 1 17650 26990
+ 1 240
= 26984 26992
refl 25467
law 26994
subst 26993 7793 51 7794 26995
subst 26985 26986 231 26991 26996
spec 25468 1 25469
subst 26983 25467 231 26997 26998
refl 26960
law 27000
subst 26982 25466 231 26999 27001
subst 26964 26965 26957 26980 27002
spec 6346 231 26946
subst 26956 26960 26957 27003 27004
subst 26956 26957 26769 26958 27005
* 231 193
* 6343 6
= 27008 6344
refl 27007
law 27010
subst 27009 193 231 5528 27011
* 1 6
= 26583 27013
refl 26580
law 27015
subst 27014 193 231 5528 27016
subst 26953 27007 26954 27012 27017
subst 26953 26954 26769 27006 27018
refl 26950
law 27020
subst 26952 26580 26769 27019 27021
* 1 26583
= 26584 27023
refl 26581
law 27025
subst 27024 193 231 5528 27026
subst 26766 26950 26770 27022 27027
subst 26766 26770 26578 26949 27028
refl 26582
law 27030
subst 26765 26581 26578 27029 27031
subst 26587 26747 26588 26764 27032
subst 26587 26588 26579 26746 27033
subst 26586 26582 26579 27034 27031
+ 51 231
+ 51 26767
* 27036 27037
+ 51 6343
+ 51 26771
* 27039 27040
= 27041 1
+ 1 26776
+ 51 27043
+ 27037 27044
+ 5 26778
+ 51 27046
+ 27040 27047
= 27048 1
+ 26767 27044
+ 51 27050
+ 26771 27047
+ 51 27052
= 27053 231
= 27052 1
+ 26563 27044
+ 1 27056
+ 412 27047
+ 5 27058
= 27059 8
= 27058 1
+ 26563 27043
+ 51 27062
+ 412 27046
+ 51 27064
= 27065 231
= 27064 1
spec 26800 26776 26801
subst 27067 26794 26576 26805 27068
refl 27063
law 27070
subst 27066 27062 26576 27069 27071
spec 26636 27043 26643
subst 27061 27063 26604 27072 27073
refl 27057
law 27075
subst 27060 27056 26604 27074 27076
spec 26807 27044 26808
subst 27055 27057 26605 27077 27078
subst 27055 26605 26578 26606 27079
refl 27051
law 27081
subst 27054 27050 26578 27080 27082
+ 27040 1
+ 51 26806
= 27084 27085
spec 11824 26767 11825
spec 27086 27044 27087
subst 27049 27051 26579 27083 27088
* 51 27037
* 231 27037
+ 27090 27091
* 51 27040
* 6343 27040
+ 27093 27094
= 27095 1
+ 27037 27091
+ 27040 27094
= 27098 27084
= 27094 1
+ 1 26572
+ 27037 27101
+ 5 26589
+ 27040 27103
= 27104 1
+ 26767 27101
+ 51 27106
+ 26771 27103
+ 51 27108
= 27109 231
= 27108 1
+ 26563 27101
+ 1 27112
+ 412 27103
+ 5 27114
= 27115 8
spec 26800 26572 26801
refl 27113
law 27118
subst 27116 27112 26776 27117 27119
spec 26807 27101 26808
subst 27111 27113 27043 27120 27121
refl 27107
law 27123
subst 27110 27106 27043 27122 27124
spec 27086 27101 27087
subst 27105 27107 27044 27125 27126
* 1 27037
+ 27090 27128
* 5 27040
+ 27093 27130
= 27131 1
+ 27037 27128
+ 27040 27130
= 27134 27084
= 27130 1
+ 52 26849
+ 9148 26851
= 27138 1
+ 1 26849
+ 5 26851
= 27141 8
refl 27140
law 27143
subst 27142 26849 26572 26858 27144
+ 1 26851
= 27138 27146
refl 27137
law 27148
subst 27147 52 1 9152 27149
subst 27139 27140 27101 27145 27150
spec 9158 26767 9160
subst 27136 27137 27101 27151 27152
refl 27133
law 27154
subst 27135 27128 27101 27153 27155
+ 1 27130
= 27131 27157
= 27093 1
+ 7793 26890
+ 7793 26892
= 27161 1
+ 51 26890
+ 51 26892
= 27164 231
refl 27163
law 27166
subst 27165 26890 26767 26919 27167
= 27161 26923
refl 27160
law 27170
subst 27169 7793 51 7794 27171
subst 27162 27163 27037 27168 27172
spec 25468 26767 25469
subst 27159 27160 27037 27173 27174
refl 27129
law 27176
subst 27158 27090 27037 27175 27177
subst 27132 27133 27102 27156 27178
spec 6346 27037 26946
subst 27100 27129 27102 27179 27180
subst 27100 27102 27044 27127 27181
refl 27097
law 27183
subst 27099 27091 27044 27182 27184
+ 1 27094
= 27095 27186
refl 27092
law 27188
subst 27187 27090 27037 27175 27189
subst 27096 27097 27045 27185 27190
* 27039 1
+ 55 6344
= 27192 27193
spec 6347 231 6348
spec 27194 27037 27195
subst 27042 27092 27045 27191 27196
subst 27042 27045 26579 27089 27197
* 193 1
s 27199
* 27036 27200
* 27039 26569
= 27202 27192
= 26569 1
+ 26767 51
+ 26771 51
= 27206 1
+ 51 26563
+ 1 27208
spec 9708 26563 9710
+ 26563 51
+ 1 27211
+ 412 51
+ 5 27213
= 27214 8
= 26634 26971
spec 15 26563 3306
spec 27216 51 27217
refl 27212
law 27219
subst 27215 27211 27208 27218 27220
spec 26807 51 26808
subst 27207 27212 27209 27221 27222
subst 27207 27209 27037 27210 27223
s 26767
= 1 27206
+ 26767 0
s 27227
+ 26771 0
s 27229
= 27230 193
add0 26767
law 27232
refl 27228
law 27234
subst 27231 27227 26767 27233 27235
addS 26767 0
law 27237
subst 27207 27228 27225 27236 27238
refl 27205
law 27240
subst 27226 27205 27225 27239 27241
= 26569 193
= 26568 1
* 231 1
* 6343 5
= 27246 1
+ 55 26563
+ 240 412
= 27249 26971
refl 27248
law 27251
subst 27250 55 1 17650 27252
spec 6346 1 26946
subst 27247 27248 26767 27253 27254
= 26568 64
refl 27199
law 27257
subst 27256 193 231 5528 27258
subst 27244 27245 26767 27255 27259
refl 27200
law 27261
subst 27243 27199 26767 27260 27262
subst 27204 27225 27205 27242 27263
subst 27204 27205 27037 27224 27264
refl 27201
law 27266
subst 27203 27200 27037 27265 27267
* 1 26569
= 26570 27269
s 193
= 20023 1
+ 231 51
+ 6343 51
= 27274 1
+ 51 5498
+ 51 5501
= 27277 231
refl 27276
law 27279
subst 27278 5498 231 5500 27280
spec 11823 51 25890
subst 27275 27276 27036 27281 27282
s 231
= 1 27274
+ 231 0
s 27286
+ 6343 0
s 27288
= 27289 193
add0 231
law 27291
refl 27287
law 27293
subst 27290 27286 231 27292 27294
addS 231 0
law 27296
subst 27275 27287 27284 27295 27297
refl 27273
law 27299
subst 27285 27273 27284 27298 27300
= 20023 193
refl 27271
law 27303
subst 27302 193 231 5528 27304
subst 27272 27284 27273 27301 27305
subst 27272 27273 27036 27283 27306
* 27271 27200
refl 27308
law 27309
subst 27270 27271 27036 27307 27310
subst 26571 27201 27038 27268 27311
subst 26571 27038 26579 27198 27312
subst 26571 26579 26582 27035 27313
subst 26566 193 5 26567 27314
mp 26560 26561 27315
intro 27316
mp 26557 3306 27317
intro 27318
gen 27319
mp 196 26551 27320
intro 27321
dne 27322
intro 27323
gen 27324
mp 420 26549 27325
intro 27326
imp 400 89
all 27328
= 22206 17
imp 27330 89
all 27331
imp 27332 89
imp 27333 89
imp 688 27334
imp 27335 89
imp 27336 89
all 27337
imp 27338 89
* 193 5
spec 390 27340 3306
spec 27339 17 27341
imp 696 89
all 27343
imp 27344 89
spec 27343 1 3306
imp 22213 696
* 453 1
+ 27348 5
= 27349 584
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 19524 27354
imp 27355 89
imp 27356 19533
all 27357
= 393 591
imp 27359 89
all 27360
imp 27361 89
imp 27362 89
imp 264 27363
imp 27364 89
= 591 266
imp 27366 89
all 27367
imp 27368 89
imp 27369 89
imp 264 27370
imp 27371 89
imp 27365 27372
all 27373
all 27374
spec 404 112 3306
spec 27375 17 27376
spec 27358 5 27377
spec 27347 1 27378
mp 400 27379 3306
mp 273 27346 27380
intro 27381
mp 27345 3306 27382
intro 27383
gen 27384
mp 27329 27342 27385
intro 27386
dne 27387
gen 27388
gen 27389
gen 27390
mp 411 27327 27391
intro 27392
mp 399 3306 22352
intro 27394
dne 27395
mp 264 3306 27396
mp 397 3306 3306
intro 27398
intro 27399
mp 399 3306 27400
intro 27401
dne 27402
spec 536 1 3306
= 1 22365
subst 27405 393 127 3306 22373
subst 6597 393 266 22374 27406
mp 267 27404 27407
intro 27408
mp 538 3306 27409
intro 27410
gen 27411
mp 396 27403 27412
intro 27413
dne 27414
mp 270 27397 27415
intro 27416
intro 27417
gen 27418
gen 27419
gen 27420
gen 27421
mp 405 27393 27422
intro 27423
= 379 168
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
imp 377 27429
imp 27430 89
imp 27431 89
all 27432
imp 27433 89
imp 389 27434
all 27435
= 7 168
imp 27437 89
all 27438
imp 27439 89
+ 1503 5
= 27441 0
imp 27442 89
all 27443
imp 27444 89
imp 27445 89
imp 27440 27446
imp 27447 89
imp 27448 89
all 27449
imp 27450 89
ind 389
+ 58 0
= 27453 0
imp 27454 89
all 27455
imp 27456 89
imp 27457 89
imp 314 27458
imp 27459 89
spec 27449 0 3306
mp 314 3306 25840
* 193 0
+ 27463 0
= 27464 0
spec 27455 0 3306
* 6 0
+ 27467 0
= 27468 1
mul0 193
law 27470
add0 27463
law 27472
subst 27469 27463 0 27471 27473
mp 27465 27466 27474
intro 27475
mp 27457 27462 27476
intro 27477
mp 27460 27461 27478
intro 27479
mp 27451 27452 27480
+ 643 5
= 27482 373
imp 27483 89
all 27484
imp 27485 89
imp 27486 89
imp 14528 27487
imp 27488 89
imp 27489 89
all 27490
imp 27491 89
mp 383 3306 3306
intro 27493
intro 27494
mp 385 3306 27495
intro 27496
dne 27497
+ 15372 5
= 27499 633
imp 27500 89
all 27501
imp 27502 89
imp 27503 89
imp 25064 27504
imp 27505 89
imp 27506 89
all 27507
imp 27508 89
= 6 373
imp 27510 89
= 13989 633
imp 27512 89
all 27513
imp 27514 89
+ 643 168
= 27516 373
imp 27517 89
all 27518
imp 27519 89
imp 27520 89
imp 27515 27521
imp 27522 89
spec 27507 6 3306
imp 25869 89
imp 27525 14052
imp 3018 27526
spec 210 6 3306
spec 27527 373 27528
mp 21597 27529 3306
mp 27511 27530 3306
mp 27515 3306 27531
+ 378 6
= 27533 168
spec 27518 1 3306
+ 640 168
= 27536 1
s 379
s 22395
= 27539 193
refl 27538
law 27541
subst 27540 379 17 3306 27542
addS 378 5
law 27544
subst 27537 27538 168 27543 27545
mp 27534 27535 27546
intro 27547
mp 27520 27532 27548
intro 27549
mp 27523 27524 27550
intro 27551
mp 27509 3306 27552
intro 27553
+ 643 0
= 27555 373
imp 27556 89
all 27557
imp 27558 89
imp 27559 89
imp 15235 27560
imp 27561 89
spec 27507 0 3306
spec 314 112 3306
mp 15235 3306 27564
* 373 193
+ 27566 0
= 27567 168
spec 27557 193 3306
+ 22797 0
= 27570 1
+ 378 373
= 22643 1
+ 64 1
+ 64 168
= 27574 27575
= 1 633
= 1 168
refl 6
law 27579
subst 27578 6 373 3306 27580
refl 373
law 27582
subst 27577 373 6 27581 27583
+ 58 6
refl 27585
law 27586
subst 27576 6 373 27584 27587
subst 27573 27533 168 27546 27588
mulS 373 1
law 27590
add0 27566
law 27592
subst 27571 27566 27572 27591 27593
subst 27571 27572 168 27589 27594
mp 27568 27569 27595
intro 27596
mp 27559 27565 27597
intro 27598
mp 27562 27563 27599
intro 27600
mp 27509 3306 27601
intro 27602
mp 27511 27554 27603
intro 27604
dne 27605
mp 27509 3306 27606
intro 27607
gen 27608
mp 382 27498 27609
intro 27610
dne 27611
intro 27612
mp 385 3306 22534
intro 27614
dne 27615
mp 377 27613 27616
mp 27492 3306 27617
intro 27618
gen 27619
mp 388 3306 27620
intro 27621
dne 27622
intro 27623
gen 27624
mp 27436 27481 27625
gen 27626
mp 391 27424 27627
intro 27628
imp 14057 358
imp 235 27630
all 27631
imp 27632 362
imp 27633 89
imp 27634 89
imp 235 27635
imp 27636 89
imp 27637 89
all 27638
imp 27639 89
imp 370 27640
all 27641
imp 13427 358
imp 235 27643
all 27644
imp 27645 200
imp 27646 89
imp 27647 89
imp 235 27648
imp 27649 89
imp 27650 89
all 27651
imp 27652 89
ind 370
= 59 168
imp 27655 89
all 27656
imp 27657 89
imp 13427 27658
imp 235 27659
all 27660
imp 102 89
imp 27661 27662
imp 27663 89
imp 27664 89
imp 314 27665
imp 27666 89
spec 27651 193 3306
= 231 0
imp 27669 89
all 27670
imp 27671 89
spec 181 0 3306
spec 3357 1 3358
spec 3356 0 27674
mp 235 27675 3306
mp 13427 27676 3306
mp 27672 27673 27677
intro 27678
dne 27679
intro 27680
intro 27681
gen 27682
mp 27661 3306 27683
mp 102 27684 22188
intro 27685
mp 27664 27462 27686
intro 27687
mp 27667 27668 27688
intro 27689
mp 27653 27654 27690
= 8 633
imp 27692 89
all 27693
imp 27694 89
imp 27695 358
imp 235 27696
all 27697
imp 27698 7627
imp 27699 89
imp 27700 89
imp 235 27701
imp 27702 89
imp 27703 89
all 27704
imp 27705 89
* 5 168
= 231 27707
imp 27708 89
all 27709
imp 27710 89
= 59 9543
imp 27712 89
all 27713
imp 27714 89
imp 14057 27715
imp 235 27716
all 27717
= 113 27707
imp 27719 89
all 27720
imp 27721 89
imp 27722 89
imp 27718 27723
imp 27724 89
imp 27725 89
imp 27711 27726
imp 27727 89
spec 27704 27013 3306
= 231 168
imp 27730 89
all 27731
imp 27732 89
spec 325 6 5956
mp 235 27734 3306
spec 314 5 3306
mp 27733 27735 27736
mp 27711 3306 27737
imp 27578 89
= 70 112
imp 27740 89
all 27741
imp 27742 89
= 70 148
imp 27744 89
all 27745
imp 27746 89
imp 27743 27747
spec 339 1 3306
spec 338 5 27749
spec 27748 168 27750
imp 436 488
imp 235 27752
spec 27753 1 3306
mp 235 27754 3306
spec 341 17 25186
spec 209 168 22884
mp 14057 27757 3306
mp 27739 27758 3306
mp 377 27756 27759
mp 354 27755 27760
mp 358 27751 27761
mp 27715 3306 27762
intro 27763
= 64 27707
spec 27713 5 3306
= 5153 9543
subst 5434 1 168 3306 5455
= 378 12786
spec 66 168 3306
spec 27769 5 27770
subst 27767 168 1 27768 27771
mp 27765 27766 27772
intro 27773
mp 27715 3306 27774
intro 27775
mp 27739 27764 27776
intro 27777
dne 27778
intro 27779
intro 27780
gen 27781
mp 27718 3306 27782
= 8 27707
imp 27784 89
all 27785
imp 27786 89
spec 21390 1 21391
spec 23032 27013 27788
mp 121 27789 3306
spec 349 1 3306
spec 348 6 27791
mp 27733 27792 27736
mp 27787 27790 27793
mp 27722 27783 27794
intro 27795
mp 27725 27738 27796
intro 27797
mp 27728 27729 27798
intro 27799
intro 27800
mp 121 3306 3306
intro 27802
intro 27803
mp 363 3306 27804
intro 27805
dne 27806
mp 121 27801 27807
intro 27808
mp 361 3306 3306
intro 27810
intro 27811
mp 363 3306 27812
intro 27813
dne 27814
mp 361 27809 27815
intro 27816
mp 364 3306 3306
intro 27818
intro 27819
mp 366 3306 27820
intro 27821
dne 27822
mp 364 27817 27823
intro 27824
mp 366 3306 21558
intro 27826
dne 27827
mp 235 27825 27828
intro 27829
mp 367 27830 3306
mp 27706 3306 27831
intro 27832
gen 27833
mp 369 3306 27834
intro 27835
dne 27836
intro 27837
gen 27838
mp 27642 27691 27839
gen 27840
mp 372 27629 27841
intro 27842
+ 9610 1
= 27844 69
imp 27845 89
all 27846
imp 27847 89
= 25 9610
imp 27849 89
all 27850
imp 27851 89
= 113 9612
imp 27853 89
all 27854
imp 27855 89
+ 9612 1
= 27857 5
imp 27858 89
all 27859
imp 27860 89
imp 27861 121
imp 27856 27862
spec 23033 9148 23034
spec 27863 59 27864
= 5 9148
spec 6493 9148 6494
= 1 9610
refl 9148
law 27869
subst 27868 9148 5 10278 27870
mp 27866 27867 27871
mp 27852 27865 27872
= 27857 148
imp 27874 89
all 27875
imp 27876 89
imp 235 27877
imp 5187 27878
= 147 6396
imp 27880 89
all 27881
imp 27882 89
imp 108 27883
imp 14324 27884
all 27885
= 2355 112
imp 27887 89
all 27888
imp 27889 89
+ 8506 1
= 27891 148
imp 27892 89
all 27893
imp 27894 89
imp 108 27895
imp 27890 27896
all 27897
all 27898
spec 157 5 3306
spec 27899 5 27900
spec 27886 51 27901
spec 27879 1 27902
mp 5177 27903 21591
mp 235 27904 3306
mp 27848 27873 27905
intro 27906
gen 27907
gen 27908
mp 350 27843 27909
intro 27910
+ 12869 1
= 27912 5501
imp 27913 89
all 27914
imp 27915 89
= 16064 18
imp 27917 89
all 27918
imp 27919 89
imp 27920 23030
all 27921
spec 166 5 3306
spec 27922 1 27923
spec 164 51 27924
= 169 5501
imp 27926 89
all 27927
imp 27928 89
= 27912 168
imp 27930 89
all 27931
imp 27932 89
+ 6354 1
= 27934 373
imp 27935 89
all 27936
imp 27937 89
= 27934 5
imp 27939 89
all 27940
imp 27941 89
imp 3018 27942
imp 27938 27943
+ 6359 1
= 27945 17
imp 27946 89
all 27947
imp 27948 89
= 27945 5
imp 27950 89
all 27951
imp 27952 89
imp 108 27953
imp 27949 27954
all 27955
spec 125 5501 3306
spec 27956 6 27957
spec 27944 5498 27958
= 5501 6
imp 25872 27942
spec 110 5501 3306
spec 27961 6 27962
subst 27578 6 6343 25883 27580
subst 25872 6343 6 27964 25870
mp 27960 27963 27965
mp 27933 27959 27966
= 7 5501
imp 27968 89
all 27969
imp 27970 89
= 737 168
imp 27972 89
all 27973
imp 27974 89
imp 186 3018
imp 27975 27976
spec 7359 193 7360
spec 27977 5498 27978
mp 173 27979 3306
= 193 5498
spec 5493 5498 5494
subst 5502 5498 231 5500 5518
subst 5492 231 5498 27983 5528
mp 27981 27982 27984
mp 27971 27980 27985
mp 27929 27967 27986
mp 27916 27925 27987
intro 27988
gen 27989
gen 27990
mp 343 27911 27991
intro 27992
= 6179 421
imp 27994 89
all 27995
imp 27996 89
* 112 64
= 27998 69
spec 27995 64 3306
= 8487 1
* 328 5
= 8505 5153
refl 28002
law 28004
subst 28003 328 17 3306 28005
= 1 8505
spec 16982 1 16983
spec 8476 5 28008
subst 28007 28002 27998 28009 28005
subst 28001 28002 69 28006 28010
mp 27999 28000 28011
intro 28012
mp 27997 3306 28013
intro 28014
gen 28015
mp 331 3306 28016
intro 28017
dne 28018
intro 28019
gen 28020
gen 28021
gen 28022
mp 340 27993 28023
intro 28024
+ 7793 1
= 28026 69
imp 28027 89
all 28028
imp 28029 89
= 231 7793
imp 28031 89
all 28032
imp 28033 89
= 28026 5
imp 28035 89
all 28036
imp 28037 89
imp 28038 235
imp 28034 28039
spec 3357 7793 3358
spec 28040 59 28041
= 51 7793
= 51 1
imp 28044 235
spec 110 51 3306
spec 28045 7793 28046
= 1 7793
refl 7793
law 28049
subst 28048 7793 51 7794 28050
mp 28043 28047 28051
mp 28034 28042 28052
= 28026 148
imp 28054 89
all 28055
imp 28056 89
imp 235 28057
imp 565 28058
= 23090 6396
imp 28060 89
all 28061
imp 28062 89
imp 108 28063
imp 432 28064
all 28065
spec 23105 5 23106
spec 28066 51 28067
spec 28059 1 28068
mp 319 28069 3306
mp 235 28070 3306
mp 28030 28053 28071
intro 28072
intro 28073
gen 28074
gen 28075
mp 327 28025 28076
intro 28077
imp 97 314
spec 175 0 3306
spec 28079 1 28080
mp 97 28081 13455
gen 28082
mp 315 28078 28083
intro 28084
s 8146
+ 28086 1
= 28087 280
imp 28088 89
all 28089
imp 28090 89
+ 285 8146
= 51 28092
imp 28093 89
all 28094
imp 28095 89
imp 28096 89
imp 28091 28097
imp 28098 89
imp 20348 28099
imp 258 28100
all 28101
all 28102
imp 28103 20360
imp 28104 89
imp 28105 89
imp 20341 28106
imp 28107 89
imp 28108 89
all 28109
imp 28110 89
spec 307 51 3306
= 5131 20400
imp 28113 89
all 28114
imp 28115 89
+ 20405 2711
= 51 28117
imp 28118 89
all 28119
imp 28120 89
imp 28121 89
imp 28116 28122
imp 28123 89
imp 20398 28124
imp 258 28125
all 28126
all 28127
imp 28128 20418
imp 28129 89
imp 28130 89
imp 20383 28131
imp 28132 89
spec 28109 51 3306
mp 28128 3306 20504
mp 20383 28135 20489
intro 28136
mp 28130 20490 28137
intro 28138
mp 28133 28134 28139
intro 28140
mp 28111 28112 28141
intro 28142
gen 28143
mp 310 28085 28144
intro 28145
spec 10486 1 10487
mp 235 28147 3306
mp 3313 28148 13489
intro 28149
mp 192 13501 28150
intro 28151
gen 28152
mp 237 28146 28153
intro 28154
= 221 220
* 112 193
= 220 28157
imp 28158 14096
imp 1870 28159
= 28157 221
= 112 5
imp 28161 28162
imp 23030 28163
all 28164
spec 226 5 3306
spec 28165 17 28166
spec 28160 1 28167
mp 447 28168 7631
* 112 6
= 1 28170
refl 220
law 28172
subst 28171 220 221 3306 28173
mp 28156 28169 28174
subst 5946 5 17 28175 5954
mp 37 3306 28176
intro 28177
= 28157 220
imp 28179 7059
imp 132 28180
* 127 193
= 28182 221
= 127 5
imp 28183 28184
imp 21387 28185
all 28186
spec 226 17 3306
spec 28187 5 28188
spec 28181 1 28189
mp 117 28190 3306
mp 222 28191 3306
mp 37 3306 28192
intro 28193
mp 7616 28178 28194
intro 28195
dne 28196
intro 28197
gen 28198
gen 28199
gen 28200
mp 230 28155 28201
intro 28202
= 27013 0
= 127 128
= 1 6364
refl 6362
law 28207
subst 28206 6362 112 6368 28208
subst 28205 0 1 13489 28209
subst 5650 113 17 3306 28210
intro 28211
= 27574 0
= 5157 0
imp 28214 191
spec 218 64 3306
spec 28215 1 28216
+ 3968 5
= 28218 1
= 1 27707
mulS 1 5
law 28221
refl 27013
law 28223
subst 28220 27013 27574 28222 28224
subst 28219 27013 0 3306 28225
mp 28213 28217 28226
mp 191 28212 28227
intro 28228
+ 28170 27013
+ 28170 0
= 28230 28231
+ 1 27707
= 28233 5504
= 27707 0
imp 28234 28235
+ 1 9543
= 28237 13
= 9543 5
imp 28238 28239
all 28240
spec 46 27013 3306
spec 28241 0 28242
spec 28236 28170 28243
* 127 168
+ 28245 27707
= 28246 1
* 113 6
* 6047 168
= 28249 1
* 17 6
* 112 168
= 28252 1
+ 28245 0
= 1 28254
add0 28170
law 28256
refl 28231
law 28258
subst 28255 28231 28170 28257 28259
= 1 28245
refl 28170
law 28262
subst 28261 28170 28251 3306 28263
subst 28253 28170 28231 28260 28264
= 28249 2289
refl 28248
law 28267
subst 28266 113 17 3306 28268
subst 28250 28251 28231 28265 28269
+ 2711 112
+ 64 28271
+ 1 28272
= 1 28249
* 9641 6343
* 9644 12864
= 28276 1
+ 1 64
+ 28278 28271
+ 26100 1
+ 5 5157
= 28280 28281
spec 22 64 9720
spec 28282 28271 28283
* 1 6343
* 112 6343
+ 28285 28286
* 5 12864
* 127 12864
+ 28288 28289
= 28290 1
+ 28278 28286
+ 26100 28289
= 28293 28280
= 28289 1
+ 112 2711
spec 6356 2711 6357
+ 9612 148
* 127 51
+ 28299 146
= 28300 1
+ 112 148
+ 127 146
= 28303 128
refl 28302
law 28305
subst 28304 148 2711 6182 28306
= 28300 6333
spec 53 112 3306
refl 28298
law 28310
subst 28308 9612 112 28309 28311
subst 28301 28302 28296 28307 28312
* 127 231
+ 28299 6179
= 28314 28315
spec 26175 51 26176
spec 28316 5 28317
subst 28295 28298 28296 28313 28318
subst 28295 28296 28271 28297 28319
refl 28292
law 28321
subst 28294 28286 28271 28320 28322
+ 1 28289
= 28290 28324
= 28288 1
+ 52 64
+ 9148 3968
+ 1 3968
= 28328 28329
refl 28327
law 28331
subst 28330 52 1 9152 28332
spec 9158 5 9160
subst 28326 28327 28278 28333 28334
refl 28287
law 28336
subst 28325 28285 28278 28335 28337
subst 28291 28292 28279 28323 28338
spec 9678 6343 9680
subst 28277 28287 28279 28339 28340
subst 28277 28279 28273 28284 28341
* 9641 6
* 9644 168
= 28344 9676
refl 28343
law 28346
subst 28345 6 6343 25883 28347
subst 28266 113 9641 9744 28268
subst 28250 28343 28275 28348 28349
subst 28250 28275 28273 28342 28350
subst 28274 28248 28273 28351 28268
+ 28271 28278
+ 5140 127
+ 28354 26100
= 28355 1
+ 64 112
+ 1 28357
+ 2711 28358
+ 3968 127
+ 5 28360
+ 5140 28361
= 28362 1
+ 2711 28357
+ 1 28364
+ 5140 28360
+ 5 28366
= 28367 8
+ 5140 5157
+ 3968 6173
= 28369 28370
spec 26280 64 26281
spec 28371 112 28372
refl 28365
law 28374
subst 28368 28364 28272 28373 28375
spec 26280 1 26281
spec 25335 28357 28377
subst 28363 28365 28273 28376 28378
+ 112 28278
+ 2711 28380
+ 127 26100
+ 5140 28382
= 28383 6173
= 28382 1
+ 112 64
+ 1 28386
+ 127 3968
+ 5 28388
= 28389 8
spec 6356 64 6357
refl 28387
law 28392
subst 28390 28386 28357 28391 28393
spec 9655 64 23913
subst 28385 28387 28358 28394 28395
refl 28381
law 28397
subst 28384 28380 28358 28396 28398
+ 28354 1
+ 5140 128
= 28400 28401
+ 869 5
+ 28403 1
= 28404 26276
all 28405
spec 23 2711 3306
spec 28406 112 28407
spec 28402 28278 28408
subst 28356 28381 28359 28399 28409
subst 28356 28359 28273 28379 28410
+ 28271 27013
+ 28354 27707
= 28413 28400
= 27707 1
= 27707 59
subst 28416 6 6343 25883 28224
subst 28415 28285 28278 28335 28417
refl 28412
law 28419
subst 28414 27013 28278 28418 28420
= 28246 28233
= 28245 1
= 28245 6179
subst 28424 6 6343 25883 28263
subst 28423 28286 28271 28320 28425
refl 28230
law 28427
subst 28422 28170 28271 28426 28428
subst 28247 28412 28353 28421 28429
subst 28247 28353 28273 28411 28430
subst 28247 28273 28248 28352 28431
subst 28247 28248 28231 28270 28432
mp 28232 28244 28433
mp 28204 28229 28434
mp 7059 3306 28435
intro 28436
gen 28437
mp 116 3306 28438
intro 28439
dne 28440
intro 28441
intro 28442
gen 28443
gen 28444
gen 28445
mp 227 28203 28446
intro 28447
+ 5 193
= 28449 0
= 193 0
imp 28450 28451
imp 217 28452
all 28453
= 5504 0
imp 28455 990
ind 217
mp 28456 28457 13151
= 9 0
nz 8
law 28460
s 18
= 28462 1
+ 17 6
= 1 28464
addS 5 1
law 28466
refl 28449
law 28468
subst 28465 28449 9 28467 28469
subst 28463 28449 0 3306 28470
mp 28459 28461 28471
intro 28472
dne 28473
intro 28474
intro 28475
gen 28476
mp 28454 28458 28477
gen 28478
mp 219 28448 28479
intro 28480
spec 20004 1 20005
mp 108 28482 3306
mp 187 28483 3306
mp 186 19393 28484
mp 204 28485 3306
mp 14659 19391 28486
intro 28487
dne 28488
intro 28489
intro 28490
gen 28491
gen 28492
mp 215 28481 28493
intro 28494
spec 1863 1 3306
= 14108 1
= 1 133
refl 135
law 28499
subst 28498 135 17 3306 28500
subst 7061 17 135 28501 7069
= 14108 128
+ 112 193
+ 127 6
= 1 28505
= 28505 1
+ 112 231
+ 127 6343
= 28509 1
+ 51 113
+ 51 6047
= 28512 231
refl 28511
law 28514
subst 28513 113 9641 9744 28515
+ 127 231
+ 51 128
= 28517 28518
spec 23905 51 23906
spec 28519 1 28520
subst 28510 28511 9642 28516 28521
= 28505 128
refl 28504
law 28524
subst 28523 193 231 5528 28525
subst 28507 28508 9642 28522 28526
subst 28506 28504 9642 28527 28525
+ 6318 1
+ 6320 5
= 28530 1
+ 6320 1
= 28532 28518
spec 11824 112 11825
spec 28533 1 28534
subst 28531 28511 9642 28516 28535
= 14108 13
refl 737
law 28538
subst 28537 373 6318 6378 28539
subst 28497 28529 9642 28536 28540
subst 28497 9642 28504 28528 28541
subst 28503 193 5 26567 28542
subst 28497 135 17 28502 28543
mp 1828 28496 28544
intro 28545
mp 1865 3306 28546
intro 28547
gen 28548
mp 196 13502 28549
intro 28550
dne 28551
mp 1831 3306 28552
intro 28553
= 112 113
= 1 6362
refl 12873
law 28557
subst 28556 12873 17 12877 28558
subst 28555 0 1 13489 28559
subst 7686 25 5 3306 28560
mp 37 3306 28561
intro 28562
dne 28563
mp 1831 3306 28564
intro 28565
mp 192 28554 28566
intro 28567
dne 28568
mp 1831 3306 28569
intro 28570
gen 28571
mp 107 3306 28572
intro 28573
dne 28574
intro 28575
intro 28576
gen 28577
gen 28578
mp 211 28495 28579
intro 28580
imp 1414 13998
all 28582
imp 206 28583
all 28584
imp 97 89
imp 28586 13427
all 28587
ind 206
mp 97 3306 13455
intro 28590
dne 28591
intro 28592
gen 28593
mp 28588 28589 28594
spec 175 1 3306
spec 174 17 28596
spec 7628 1 3306
= 634 6
imp 28599 89
all 28600
imp 28601 89
imp 707 28602
spec 175 17 3306
spec 28603 1 28604
mp 121 28605 3306
subst 3565 193 5 26567 28606
mp 1831 3306 28607
intro 28608
mp 362 28598 28609
mp 354 28597 28610
subst 27695 193 5 26567 28611
mp 13315 3306 28612
intro 28613
gen 28614
mp 196 13502 28615
intro 28616
dne 28617
mp 13998 3306 28618
intro 28619
spec 97 6 3306
subst 14057 0 1 13489 28621
mp 13998 3306 28622
intro 28623
mp 192 28620 28624
intro 28625
dne 28626
intro 28627
gen 28628
intro 28629
gen 28630
mp 28585 28595 28631
mp 207 28581 28632
intro 28633
imp 28451 89
= 6 193
imp 28636 89
all 28637
imp 28638 89
imp 28635 28639
imp 198 28640
all 28641
imp 990 89
= 0 193
imp 28644 89
all 28645
imp 28646 89
imp 28643 28647
ind 198
mp 990 3306 3323
intro 28650
dne 28651
intro 28652
mp 28648 28649 28653
= 193 193
spec 28637 1 3306
refl 193
law 28657
mp 28655 28656 28658
intro 28659
intro 28660
intro 28661
gen 28662
mp 28642 28654 28663
mp 199 28634 28664
intro 28665
spec 110 1 3306
spec 109 5 28667
subst 5946 5 1 3306 5954
mp 5434 28668 28669
mp 204 19394 28670
mp 14659 19391 28671
intro 28672
intro 28673
gen 28674
gen 28675
mp 190 28666 28676
intro 28677
nz 1
law 28679
= 28449 5506
+ 1 6
= 28682 5504
= 6 0
imp 28683 28684
+ 1 168
= 28686 13
= 168 5
imp 28687 28688
all 28689
spec 46 193 3306
spec 28690 0 28691
spec 28685 5 28692
= 28464 1
= 1 12873
refl 5506
law 28696
subst 28695 5506 5 14886 28697
subst 25854 5 5506 28698 3306
+ 17 6343
= 28700 1
+ 17 231
= 28702 25863
spec 23750 51 23751
spec 28703 1 28704
subst 28701 9707 25851 25861 28705
= 28464 25
subst 28707 193 231 5528 28469
subst 28694 9706 25851 28706 28708
subst 28694 25851 7 25888 28709
subst 28694 7 5506 28699 28710
mp 28681 28693 28711
mp 28451 28680 28712
mp 89 3306 28713
intro 28714
gen 28715
mp 179 3306 28716
intro 28717
dne 28718
intro 28719
gen 28720
mp 182 28678 28721
intro 28722
spec 27973 1 3306
= 6027 193
= 1 135
refl 25
law 28727
subst 28726 25 5 3306 28728
subst 5946 5 25 28729 5954
= 6027 1
+ 51 42
s 25
= 1 6028
= 6028 1
+ 42 51
+ 5 112
+ 28737 51
= 28738 1
+ 1 12864
spec 9708 17 9710
+ 1 12869
+ 5 6354
= 28743 8
refl 28742
law 28745
subst 28744 12869 12864 12870 28746
+ 28737 1
= 28748 23748
spec 22 17 9720
spec 28749 51 28750
subst 28739 28742 28740 28747 28751
subst 28739 28740 28732 28741 28752
s 42
= 1 28738
+ 42 0
s 28756
+ 28737 0
s 28758
= 28759 193
add0 42
law 28761
refl 28757
law 28763
subst 28760 28756 42 28762 28764
addS 42 0
law 28766
subst 28739 28757 28754 28765 28767
refl 28736
law 28769
subst 28755 28736 28754 28768 28770
= 6028 193
spec 10313 1 10314
refl 28733
law 28774
subst 28772 25 42 28773 28775
subst 28735 28754 28736 28771 28776
subst 28735 28736 28732 28753 28777
subst 28734 28733 28732 28778 28775
+ 6318 5
= 28780 1
+ 51 135
= 28782 231
refl 25863
law 28784
subst 28783 25 42 28773 28785
= 28529 28511
spec 11824 17 11825
spec 28787 1 28788
subst 28781 25863 28732 28786 28789
= 6027 13
refl 169
law 28792
subst 28791 168 12864 12887 28793
subst 28731 25862 28732 28790 28794
subst 28731 28732 28733 28779 28795
subst 28725 25 5 28730 28796
mp 170 28724 28797
intro 28798
mp 27975 3306 28799
intro 28800
gen 28801
mp 107 3306 28802
intro 28803
dne 28804
intro 28805
gen 28806
gen 28807
mp 176 28723 28808
intro 28809
spec 130 1 3306
+ 113 5
= 28812 18
= 16064 113
= 6047 112
imp 28814 28815
= 21114 8
= 21113 5
imp 28817 28818
all 28819
spec 40 113 3306
spec 28820 17 28821
spec 28816 5 28822
+ 6047 17
= 28824 1
+ 1 28737
+ 133 5
= 1 28827
= 28827 1
+ 17 127
+ 28830 5
= 28831 1
+ 5 9641
spec 32 112 23766
+ 17 6047
= 28835 25
refl 23748
law 28837
subst 28836 113 9641 9744 28838
+ 28830 1
+ 17 128
= 28840 28841
spec 10257 112 10258
spec 28842 1 28843
subst 28832 23748 28833 28839 28844
subst 28832 28833 28826 28834 28845
= 28827 13
spec 6356 5 6357
refl 159
law 28849
subst 28847 135 28737 28848 28850
subst 28829 28748 28826 28846 28851
subst 28828 159 28826 28852 28850
+ 9641 5
+ 9644 17
= 28855 1
+ 1 135
+ 5 133
= 28858 8
refl 28857
law 28860
subst 28859 135 28737 28848 28861
spec 9719 5 9721
subst 28856 28857 28826 28862 28863
= 28824 42
refl 28812
law 28866
subst 28865 113 9641 9744 28867
subst 28825 28854 28826 28864 28868
subst 28825 28826 159 28853 28869
subst 28825 159 18 3306 28870
mp 28813 28823 28871
mp 114 28811 28872
intro 28873
mp 132 3306 28874
intro 28875
gen 28876
mp 162 3306 28877
intro 28878
dne 28879
intro 28880
gen 28881
gen 28882
gen 28883
mp 167 28810 28884
intro 28885
= 6259 146
imp 28887 89
all 28888
imp 28889 89
= 6271 6102
imp 28891 89
all 28892
imp 28893 89
+ 2711 6179
+ 6102 28895
= 28896 146
spec 28892 28895 3306
+ 5140 64
+ 6121 28899
= 28900 2648
= 1 23349
refl 547
law 28903
subst 28902 547 127 3306 28904
subst 9572 127 547 28905 9594
* 23349 5
+ 5140 28907
+ 6121 28908
* 23349 1
= 28909 28910
subst 9573 113 17 3306 9591
subst 7061 17 113 28912 7069
= 28909 1
+ 2711 869
+ 5932 28915
+ 64 28916
* 547 113
* 23349 6047
= 1 28919
= 28919 1
+ 5 274
* 28922 9641
+ 17 584
* 28924 9644
= 28925 1
+ 64 2711
+ 5932 869
+ 28927 28928
+ 3968 5140
+ 2570 6718
+ 28930 28931
= 28932 1
+ 2711 28928
+ 64 28934
+ 5140 28931
+ 3968 28936
= 28937 5157
+ 5140 23423
+ 2570 6173
= 28939 28940
spec 26280 5932 26281
spec 28941 869 28942
refl 28935
law 28944
subst 28938 28934 28916 28943 28945
+ 28930 1
= 28947 28370
spec 18105 2711 18106
spec 28948 28928 28949
subst 28933 28935 28917 28946 28950
* 5 9641
* 274 9641
+ 28952 28953
* 17 9644
* 584 9644
+ 28955 28956
= 28957 1
+ 28927 28953
+ 28930 28956
= 28960 28947
= 28956 1
+ 8150 6102
+ 8517 6121
= 28964 1
+ 5932 6102
+ 2570 6121
= 28967 23423
refl 28966
law 28969
subst 28968 6102 869 16989 28970
+ 1 6121
= 28964 28972
refl 28963
law 28974
subst 28973 8150 5932 17033 28975
subst 28965 28966 28928 28971 28976
* 584 8
+ 8517 9185
= 28978 28979
spec 10780 1 10781
spec 28980 112 28981
subst 28962 28963 28928 28977 28982
refl 28959
law 28984
subst 28961 28953 28928 28983 28985
+ 1 28956
= 28957 28987
= 28955 1
+ 59 2711
+ 69 5140
= 28991 6174
refl 28990
law 28993
subst 28992 59 64 17236 28994
spec 72 112 17634
subst 28989 28990 28927 28995 28996
refl 28954
law 28998
subst 28988 28952 28927 28997 28999
subst 28958 28959 28929 28986 29000
* 28924 1
+ 70 9185
= 29002 29003
spec 10300 274 10301
spec 29004 9641 29005
subst 28926 28954 28929 29001 29006
subst 28926 28929 28917 28951 29007
* 28922 113
* 28924 6047
= 29010 29002
refl 29009
law 29012
subst 29011 113 9641 9744 29013
* 1 6047
= 28919 29015
spec 5058 5 5059
refl 28918
law 29018
subst 29016 547 28922 29017 29019
subst 28921 29009 28923 29014 29020
subst 28921 28923 28917 29008 29021
subst 28920 28918 28917 29022 29019
+ 5932 2711
+ 64 29024
+ 869 29025
+ 2570 5140
+ 3968 29027
+ 6718 29028
= 29029 1
+ 869 29024
+ 64 29031
+ 6718 29027
+ 3968 29033
= 29034 5157
= 29033 1
+ 869 2711
+ 5932 29037
+ 6718 5140
+ 2570 29039
= 29040 23423
+ 6718 1
+ 1 6718
= 29042 29043
spec 15 869 3306
spec 29044 2711 29045
refl 29038
law 29047
subst 29041 29037 28915 29046 29048
+ 6718 23423
+ 2570 29042
= 29050 29051
+ 10557 8
+ 10557 1
+ 5 29054
= 29053 29055
all 29056
spec 34 869 3306
spec 29057 5932 29058
spec 29052 2711 29059
subst 29036 29038 28916 29049 29060
refl 29032
law 29062
subst 29035 29031 28916 29061 29063
+ 6718 5157
+ 3968 29042
= 29065 29066
spec 29057 64 29058
spec 29067 29024 29068
subst 29030 29032 28917 29064 29069
* 547 1
+ 2711 29071
+ 869 29072
+ 6718 28908
= 29074 29042
= 28908 1
+ 64 5932
+ 2711 29077
+ 3968 2570
+ 5140 29079
= 29080 1
+ 2711 5932
+ 64 29082
+ 5140 2570
+ 3968 29084
= 29085 5157
spec 6175 5932 6176
refl 29083
law 29088
subst 29086 29082 29024 29087 29089
spec 28371 5932 28372
subst 29081 29083 29025 29090 29091
= 28908 6173
= 28907 1
* 28922 1
* 28924 5
= 29096 1
+ 59 8150
+ 69 8517
= 29099 1
+ 64 8150
+ 3968 8517
= 29102 5157
refl 29101
law 29104
subst 29103 8150 5932 17033 29105
= 29099 17648
refl 29098
law 29108
subst 29107 59 64 17236 29109
subst 29100 29101 29077 29106 29110
spec 29004 1 29005
subst 29097 29098 29077 29111 29112
= 28907 64
refl 29071
law 29115
subst 29114 547 28922 29017 29116
subst 29094 29095 29077 29113 29117
refl 29072
law 29119
subst 29093 29071 29077 29118 29120
subst 29076 29078 29025 29092 29121
refl 29073
law 29123
subst 29075 29072 29025 29122 29124
+ 1 28908
= 28909 29126
+ 6102 29072
refl 29128
law 29129
subst 29127 6102 869 16989 29130
subst 28914 29073 29026 29125 29131
subst 28914 29026 28917 29070 29132
subst 28914 28917 28918 29023 29133
subst 28911 113 17 28913 29134
subst 28901 547 127 28906 29135
mp 28897 28898 29136
intro 29137
mp 28894 3306 29138
intro 29139
gen 29140
mp 116 3306 29141
intro 29142
dne 29143
mp 28890 3306 29144
intro 29145
gen 29146
mp 131 3306 29147
intro 29148
dne 29149
intro 29150
intro 29151
gen 29152
gen 29153
gen 29154
gen 29155
mp 158 28886 29156
intro 29157
+ 1133 1
= 29159 133
imp 29160 89
all 29161
imp 29162 89
+ 6013 1
= 29164 1133
imp 29165 89
all 29166
imp 29167 89
+ 1133 8
= 29169 133
spec 29166 8 3306
+ 6013 18
= 29172 9641
+ 23349 1
= 29172 29174
= 29172 1
+ 112 274
+ 5 29177
+ 1 29178
+ 547 113
+ 23349 6047
= 1 29181
= 29181 1
+ 28922 9641
+ 28924 9644
= 29185 1
+ 1 29177
+ 5 29187
spec 32 29177 23766
+ 274 9641
+ 5 29190
+ 584 9644
+ 17 29192
= 29193 25
= 29192 1
+ 1 1133
+ 5 6013
= 29197 8
spec 5058 112 5059
refl 29196
law 29200
subst 29198 1133 29177 29199 29201
spec 15759 1 15760
spec 11766 112 29203
subst 29195 29196 29187 29202 29204
refl 29191
law 29206
subst 29194 29190 29187 29205 29207
+ 28924 1
+ 17 1204
= 29209 29210
spec 10257 274 10258
spec 29211 9641 29212
subst 29186 29191 29188 29208 29213
subst 29186 29188 29179 29189 29214
+ 28922 113
+ 28924 6047
= 29217 29209
refl 29216
law 29219
subst 29218 113 9641 9744 29220
+ 1 6047
= 29181 29222
refl 29180
law 29224
subst 29223 547 28922 29017 29225
subst 29183 29216 29184 29221 29226
subst 29183 29184 29179 29215 29227
subst 29182 29180 29179 29228 29225
+ 29177 13
+ 127 584
+ 29231 7619
= 29232 1
+ 1 28922
+ 112 29234
+ 5 28924
+ 127 29236
= 29237 1
+ 112 28922
+ 1 29239
+ 127 28924
+ 5 29241
= 29242 8
+ 127 25
= 29244 28841
spec 23905 5 23906
spec 29245 274 29246
refl 29240
law 29248
subst 29243 29239 29178 29247 29249
spec 9655 28922 23913
subst 29238 29240 29179 29250 29251
+ 274 13
+ 112 29253
+ 584 7619
+ 127 29255
= 29256 128
= 29255 1
+ 1 547
+ 5 23349
= 29260 8
refl 29259
law 29262
subst 29261 547 28922 29017 29263
spec 11766 5 29203
subst 29258 29259 29234 29264 29265
refl 29254
law 29267
subst 29257 29253 29234 29266 29268
+ 29231 1
+ 127 1204
= 29270 29271
+ 547 1
= 29273 23902
all 29274
spec 23 112 3306
spec 29275 274 29276
spec 29272 13 29277
subst 29233 29254 29235 29269 29278
subst 29233 29235 29179 29252 29279
+ 29177 8
+ 29231 18
= 29282 29270
refl 29281
law 29284
subst 29283 8 13 23708 29285
+ 1 18
= 29172 29287
refl 29169
law 29289
subst 29288 1133 29177 29199 29290
subst 29176 29281 29230 29286 29291
subst 29176 29230 29179 29280 29292
subst 29176 29179 29180 29229 29293
subst 29175 113 17 28913 29294
subst 29173 547 127 28906 29295
mp 29170 29171 29296
intro 29297
mp 29168 3306 29298
intro 29299
gen 29300
mp 116 3306 29301
intro 29302
dne 29303
mp 29163 3306 29304
intro 29305
gen 29306
mp 131 3306 29307
intro 29308
dne 29309
intro 29310
intro 29311
gen 29312
gen 29313
gen 29314
gen 29315
mp 145 29158 29316
intro 29317
= 9653 17
spec 27888 8 3306
+ 274 18
= 29321 1
= 29321 13
= 1 21113
subst 29324 6047 112 3306 21226
subst 5649 112 6047 29325 5831
+ 1 9644
+ 21113 5
= 1 29328
= 29328 1
+ 21394 5
= 29331 1
+ 5 6355
spec 32 127 23766
+ 17 547
= 29335 25
spec 18085 1 18086
refl 9654
law 29338
subst 29336 128 6355 29337 29339
+ 21394 1
+ 17 2355
= 29341 29342
spec 10257 127 10258
spec 29343 1 29344
subst 29332 9654 29333 29340 29345
subst 29332 29333 29327 29334 29346
= 29328 13
spec 18085 5 18086
refl 16064
law 29350
subst 29348 6047 9644 29349 29351
subst 29330 9718 29327 29347 29352
subst 29329 16064 29327 29353 29351
+ 127 13
+ 274 7619
= 29356 1
+ 5 21113
= 29358 8
refl 29222
law 29360
subst 29359 6047 9644 29349 29361
spec 11767 1 11768
spec 23904 5 29363
subst 29357 29222 29327 29362 29364
= 29321 2355
refl 9653
law 29367
subst 29366 8 13 23708 29368
subst 29322 29355 29327 29365 29369
subst 29322 29327 16064 29354 29370
subst 29323 6047 112 29326 29371
subst 29322 113 17 28913 29372
mp 29319 29320 29373
intro 29374
mp 27890 3306 29375
intro 29376
gen 29377
mp 116 3306 29378
intro 29379
dne 29380
mp 23030 3306 29381
intro 29382
gen 29383
mp 116 3306 29384
intro 29385
dne 29386
intro 29387
intro 29388
gen 29389
gen 29390
gen 29391
mp 126 29318 29392
intro 29393
spec 106 0 3306
= 12873 1
subst 29396 5 1 3306 14886
mp 13143 29395 29397
intro 29398
intro 29399
gen 29400
gen 29401
mp 111 29394 29402
intro 29403
= 5498 193
spec 100 51 3306
= 1 6
subst 29407 193 231 5528 28658
subst 5503 231 193 29408 5500
mp 29405 29406 29409
intro 29410
gen 29411
mp 103 29404 29412
intro 29413
spec 95 1 3306
mp 3 29415 5521
intro 29416
gen 29417
mp 98 29414 29418
intro 29419
= 5504 1
spec 90 0 3306
mp 29421 29422 5510
intro 29423
gen 29424
mp 93 29420 29425
intro 29426
* 69 193
* 17 221
= 29428 29429
imp 84 29430
all 29431
* 5 12896
= 1100 29433
ind 84
* 69 0
= 29436 1
* 5 0
* 17 0
= 29439 70
= 1 29438
mul0 1
law 29442
refl 12896
law 29444
subst 29441 12896 0 29443 29445
refl 29438
law 29447
subst 29440 0 12896 29446 29448
= 1 29439
mul0 5
law 29451
subst 29450 29438 0 29452 29448
subst 3313 29438 29433 29449 29453
mul0 59
law 29455
subst 29437 0 29433 29454 29456
mp 29434 29435 29457
* 421 6
= 29459 1
+ 82 69
* 421 5
+ 29462 421
= 29463 1
+ 83 69
+ 26491 421
= 29466 1
+ 59 5
* 17 29468
+ 69 17
* 112 29470
= 29471 328
= 1 28251
mulS 5 1
law 29474
refl 221
law 29476
subst 29473 221 29468 29475 29477
refl 29469
law 29479
subst 29472 29468 221 29478 29480
= 1 29471
+ 69 1
* 112 29483
+ 26491 328
= 29484 29485
spec 9137 59 9138
spec 29486 5 29487
subst 29482 29469 29465 29488 29480
subst 29467 29469 29429 29481 29489
= 29463 25665
refl 29461
law 29492
subst 29491 82 83 3306 29493
subst 29464 29465 29429 29490 29494
mulS 69 1
law 29496
subst 29460 29461 29429 29495 29497
intro 29498
gen 29499
mp 29432 29458 29500
gen 29501
gen 29502
mp 87 29427 29503
intro 29504
* 9566 5
= 29506 1
* 1 18
* 5 9566
= 29509 1
+ 5153 64
+ 2711 3968
= 29512 1
+ 70 64
+ 148 3968
= 29515 9549
spec 66 1 3306
spec 65 5 29517
refl 29514
law 29519
subst 29516 64 59 29518 29520
= 29512 28329
spec 65 17 29517
refl 29511
law 29524
subst 29522 5153 70 29523 29525
subst 29513 29514 77 29521 29526
* 5 113
+ 2711 59
= 29528 29529
spec 73 17 9159
spec 29530 5 29531
subst 29510 29511 77 29527 29532
* 9566 1
* 1 9566
= 29534 29535
spec 66 18 3306
spec 29536 1 29537
subst 29507 29508 77 29533 29538
gen 29539
gen 29540
gen 29541
mp 81 29505 29542
intro 29543
* 17 28449
+ 69 220
= 29545 29546
imp 72 29547
all 29548
* 5 5504
+ 59 29438
= 29550 29551
ind 72
* 17 5506
= 29554 1
= 69 1
+ 59 0
+ 69 0
= 29558 29483
refl 29557
law 29560
subst 29559 0 29438 29453 29561
= 1 29558
add0 59
law 29564
subst 29563 29557 59 29565 29561
subst 29556 29557 29551 29562 29566
= 29554 70
refl 29550
law 29569
subst 29568 5504 1 5510 29570
subst 29555 59 29551 29567 29571
mp 29552 29553 29572
* 112 28464
= 29574 1
* 17 9
* 112 28462
= 29577 1
+ 68 17
* 112 18
+ 29580 112
= 29581 1
+ 71 17
+ 421 148
+ 29584 112
= 29585 1
+ 70 17
+ 69 29587
+ 148 112
+ 421 29589
= 29590 5188
mulS 17 1
law 29592
subst 28171 220 29587 29593 28173
refl 29588
law 29595
subst 29591 29587 220 29594 29596
+ 29584 1
+ 421 9549
= 29598 29599
+ 8134 5
+ 29601 1
+ 8134 8
= 29602 29603
all 29604
spec 23 69 3306
spec 29605 70 29606
spec 29600 17 29607
subst 29586 29588 29546 29597 29608
= 29581 9641
refl 29579
law 29611
subst 29610 68 71 3306 29612
subst 29582 29583 29546 29609 29613
mulS 17 8
law 29615
subst 29578 29579 29546 29614 29616
= 29574 328
refl 29545
law 29619
subst 29618 28449 9 28467 29620
subst 29575 29576 29546 29617 29621
intro 29622
gen 29623
mp 29549 29573 29624
gen 29625
gen 29626
mp 75 29544 29627
intro 29628
= 221 27340
imp 65 29630
all 29631
= 12896 48
ind 65
= 29438 1
subst 29635 0 48 10414 29443
mp 29633 29634 29636
= 28251 1
= 29470 1
+ 64 5
= 1 20020
spec 62 1 3306
spec 61 5 29642
refl 27340
law 29644
subst 29641 27340 29640 29643 29645
= 29470 42
refl 29468
law 29648
subst 29647 59 64 3306 29649
subst 29639 29640 27340 29646 29650
subst 29638 29468 27340 29651 29475
intro 29652
gen 29653
mp 29632 29637 29654
gen 29655
mp 67 29629 29656
intro 29657
* 6 193
+ 221 193
= 29659 29660
imp 61 29661
all 29662
+ 12896 0
= 27463 29664
ind 61
= 27467 1
+ 29438 0
= 1 29668
add0 12896
law 29670
refl 29664
law 29672
subst 29669 29664 12896 29671 29673
subst 3313 12896 29664 29674 29446
subst 29667 0 29664 29675 27471
mp 29665 29666 29676
* 168 6
= 29678 1
+ 909 168
= 29680 1
+ 60 6
+ 69 5
+ 29683 168
= 29684 1
+ 60 5
s 29686
+ 29683 17
s 29688
= 29689 1
+ 29468 1
s 29691
+ 29470 5
s 29693
= 29694 1
+ 29468 193
+ 29470 6
= 29697 28682
refl 29696
law 29699
subst 29698 29468 221 29478 29700
= 1 29697
addS 29468 1
law 29703
subst 29702 29696 29692 29704 29700
subst 29695 29696 29660 29701 29705
= 29689 193
+ 29683 1
+ 29483 5
= 29708 29709
+ 517 1
+ 5188 5
= 29711 29712
all 29713
spec 29 59 3306
spec 29714 1 29715
spec 29710 5 29716
refl 29687
law 29718
subst 29707 29686 29691 29717 29719
subst 29690 29692 29660 29706 29720
addS 60 5
law 29722
subst 29685 29687 29660 29721 29723
= 29680 28686
subst 29725 58 60 3306 27587
subst 29681 29682 29660 29724 29726
mulS 6 1
law 29728
subst 29679 27585 29660 29727 29729
intro 29730
gen 29731
mp 29663 29677 29732
gen 29733
mp 63 29658 29734
intro 29735
* 51 193
= 29737 193
imp 56 29738
all 29739
* 51 0
= 29741 0
ind 56
mul0 51
law 29744
mp 29742 29743 29745
* 51 6
= 29747 1
+ 55 51
+ 240 51
= 29750 1
+ 55 0
s 29752
+ 240 0
s 29754
= 29755 1
s 55
= 241 193
refl 29757
law 29759
subst 29758 55 1 3306 29760
= 29755 193
add0 55
law 29763
refl 29753
law 29765
subst 29762 29752 55 29764 29766
subst 29756 29757 193 29761 29767
addS 55 0
law 29769
subst 29751 29753 193 29768 29770
mulS 51 1
law 29772
subst 29748 29749 193 29771 29773
intro 29774
gen 29775
mp 29740 29746 29776
mp 57 29736 29777
intro 29778
= 9148 1
+ 12896 1
+ 29438 5
= 29782 1
= 29782 13
refl 29781
law 29785
subst 29784 12896 0 29443 29786
subst 29783 2 1 5521 29787
mulS 1 0
law 29789
subst 29780 29781 1 29788 29790
gen 29791
mp 54 29779 29792
intro 29793
* 0 193
= 29795 0
imp 49 29796
all 29797
* 0 0
= 29799 0
ind 49
mul0 0
law 29802
mp 29800 29801 29803
* 0 6
= 29805 1
+ 48 0
+ 10384 0
= 29808 1
add0 48
law 29810
subst 29809 48 0 3306 29811
mulS 0 1
law 29813
subst 29806 29807 0 29812 29814
intro 29815
gen 29816
mp 29798 29804 29817
mp 50 29794 29818
intro 29819
= 113 25
imp 29821 7059
= 128 8
imp 29823 28184
all 29824
spec 40 17 3306
spec 29825 5 29826
spec 29822 1 29827
= 135 1
= 28737 1
subst 29830 13 8 7633 3306
subst 29829 42 8 29831 28773
mp 36 29828 29832
intro 29833
gen 29834
gen 29835
gen 29836
mp 47 29820 29837
intro 29838
+ 17 193
= 29840 28449
imp 29841 37
imp 38 29842
all 29843
= 5506 5504
imp 29845 104
ind 38
subst 29396 5504 1 5510 3306
subst 6492 5506 1 29848 28698
intro 29849
mp 29846 29847 29850
= 28733 9
inj 25 8
law 29853
+ 112 6
= 29855 1
subst 29856 28449 9 28467 3306
= 1 29855
addS 17 1
law 29859
refl 29840
law 29861
subst 29858 29840 28733 29860 29862
subst 28735 29840 9 29857 29863
mp 29852 29854 29864
mp 36 3306 29865
intro 29866
intro 29867
gen 29868
mp 29844 29851 29869
gen 29870
gen 29871
mp 41 29839 29872
intro 29873
+ 112 18
= 29875 1
+ 9566 5
= 29877 1
+ 7619 1
+ 10247 1
= 29880 24159
spec 10257 17 10258
spec 29881 1 29882
= 29877 13
refl 19
law 29885
subst 29884 18 7619 10315 29886
subst 29878 29879 31 29883 29887
= 1 29877
+ 9566 1
= 29890 24158
spec 16066 5 16067
spec 29891 1 29892
subst 29889 19 20 29893 29886
subst 29876 19 31 29888 29894
gen 29895
gen 29896
gen 29897
mp 35 29874 29898
intro 29899
+ 17 13
+ 135 17
= 1 29902
spec 16066 1 16067
spec 10256 5 29904
refl 26
law 29906
subst 29903 26 29901 29905 29907
= 29875 113
refl 20
law 29910
subst 29909 8 13 23708 29911
subst 29876 29901 26 29908 29912
subst 29878 20 26 29913 29893
gen 29914
gen 29915
gen 29916
mp 30 29900 29917
intro 29918
+ 18 193
+ 17 28449
= 29920 29921
imp 21 29922
all 29923
+ 8 0
+ 5 5504
= 29925 29926
ind 21
+ 18 0
= 29929 1
= 18 25
= 1 5506
refl 5504
law 29933
subst 29932 5504 1 5510 29934
subst 29931 1 5504 29935 14540
add0 8
law 29937
subst 29930 8 29926 29936 29938
mp 29927 29928 29939
+ 9566 6
= 29941 1
s 19
s 29877
= 29944 1
s 20
s 29875
= 29947 1
+ 17 9
+ 112 28462
= 29950 113
refl 29949
law 29952
subst 29951 9 28449 28470 29953
= 1 29950
addS 17 8
law 29956
subst 29955 29949 29946 29957 29953
subst 29948 29949 29921 29954 29958
= 29944 193
refl 29943
law 29961
subst 29960 19 20 3306 29962
subst 29945 29946 29921 29959 29963
addS 18 1
law 29965
subst 29942 29943 29921 29964 29966
intro 29967
gen 29968
mp 29924 29940 29969
gen 29970
gen 29971
mp 24 29919 29972
intro 29973
= 28449 25846
imp 14 29975
all 29976
= 5504 2
ind 14
= 1 5460
refl 2
law 29981
subst 29980 2 1 5521 29982
subst 13143 1 2 29983 5510
mp 29978 29979 29984
s 13
= 1 25849
spec 11 1 3306
spec 10 5 29988
subst 29987 25846 29986 29989 25894
= 28462 193
refl 9
law 29992
subst 29991 8 13 3306 29993
subst 28463 29986 25846 29990 29994
subst 28694 9 25846 29995 28467
intro 29996
gen 29997
mp 29977 29985 29998
gen 29999
mp 16 29974 30000
intro 30001
+ 6 193
s 28449
= 30003 30004
imp 10 30005
all 30006
+ 193 0
= 30008 5505
ind 10
+ 6 0
= 30011 1
subst 28636 1 5504 29935 28658
add0 193
law 30014
subst 30012 193 5505 30013 30015
mp 30009 30010 30016
+ 168 6
= 30018 1
s 7
s 25852
= 30021 1
s 9
s 28462
= 30024 193
refl 30023
law 30026
subst 30025 9 28449 28470 30027
= 30021 193
refl 30020
law 30030
subst 30029 7 9 3306 30031
subst 30022 30023 30004 30028 30032
addS 6 1
law 30034
subst 30019 30020 30004 30033 30035
intro 30036
gen 30037
mp 30007 30017 30038
gen 30039
mp 12 30002 30040
intro 30041
+ 0 193
= 30043 193
imp 3 30044
all 30045
+ 0 0
= 30047 0
ind 3
mp 30048 30049 14603
+ 0 6
= 30051 1
subst 5520 2 1 3306 5523
addS 0 1
law 30054
subst 30052 5487 193 30053 30055
intro 30056
gen 30057
mp 30046 30050 30058
mp 4 30042 30059"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 7
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 9 result8
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 7 result15
    (link Peanis.Theory.pa target part15.rest 2 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
