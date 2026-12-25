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
  peanis_table% "v n3
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n8
+ 9 1
v n6
= 10 11
imp 12 5
all 13
imp 14 5
v n7
v n4
+ 16 17
v n5
= 18 19
imp 15 20
+ 11 1
= 22 9
imp 23 5
all 24
imp 25 5
z
= 17 27
imp 26 28
imp 29 5
imp 21 30
imp 31 5
= 10 16
imp 33 5
all 34
imp 35 5
+ 16 0
= 37 11
imp 36 38
+ 16 1
= 40 9
imp 41 5
all 42
imp 43 5
= 0 27
imp 44 45
imp 46 5
imp 39 47
imp 48 5
s 27
s 50
+ 51 1
v n1
* 50 53
s 54
= 52 55
imp 56 5
all 57
imp 58 5
* 1 55
+ 60 50
= 3 61
imp 62 5
all 63
imp 64 5
imp 65 5
imp 59 66
imp 67 5
s 3
+ 69 1
v n10
= 70 71
imp 72 5
all 73
imp 74 5
s 53
+ 76 1
* 69 0
s 78
= 77 79
imp 80 5
all 81
imp 82 5
* 1 79
+ 84 53
= 17 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 83 90
imp 91 5
* 69 53
s 93
+ 94 1
s 69
* 96 0
s 97
= 95 98
imp 99 5
all 100
imp 101 5
* 1 98
+ 103 93
= 17 104
imp 105 5
all 106
imp 107 5
imp 108 5
imp 102 109
imp 110 5
imp 92 111
imp 75 112
all 113
all 114
s 17
+ 116 1
s 9
* 118 53
s 119
= 117 120
imp 121 5
all 122
imp 123 5
* 1 120
+ 125 17
= 3 126
imp 127 5
all 128
imp 129 5
imp 130 5
imp 124 131
imp 132 5
imp 133 5
imp 115 134
imp 135 5
imp 136 5
imp 68 137
imp 138 5
imp 139 5
all 140
imp 141 5
imp 142 5
all 143
imp 144 5
s 16
+ 146 1
= 147 11
imp 148 5
all 149
imp 150 5
= 1 27
imp 151 152
= 22 16
imp 154 5
all 155
imp 156 5
v n9
+ 158 0
= 159 71
v n15
= 70 161
imp 162 5
all 163
imp 164 5
imp 165 112
all 166
all 167
s 19
+ 169 1
v n13
s 171
* 172 53
s 173
= 170 174
imp 175 5
all 176
imp 177 5
* 1 174
+ 179 19
= 3 180
imp 181 5
all 182
imp 183 5
imp 184 5
imp 178 185
imp 186 5
imp 187 5
imp 168 188
imp 189 5
imp 190 5
imp 68 191
imp 192 5
imp 193 5
all 194
imp 195 5
imp 196 5
all 197
imp 198 5
v n14
= 70 200
imp 201 5
all 202
imp 203 5
imp 204 112
all 205
all 206
v n12
s 208
* 209 53
s 210
= 117 211
imp 212 5
all 213
imp 214 5
* 1 211
+ 216 17
= 3 217
imp 218 5
all 219
imp 220 5
imp 221 5
imp 215 222
imp 223 5
imp 224 5
imp 207 225
imp 226 5
imp 227 5
imp 68 228
imp 229 5
imp 230 5
all 231
imp 232 5
imp 233 5
all 234
imp 235 5
= 70 9
imp 237 5
all 238
imp 239 5
imp 240 112
all 241
all 242
s 0
+ 244 1
s 11
* 246 53
s 247
= 245 248
imp 249 5
all 250
imp 251 5
* 1 248
+ 253 0
= 3 254
imp 255 5
all 256
imp 257 5
imp 258 5
imp 252 259
imp 260 5
imp 261 5
imp 243 262
imp 263 5
imp 264 5
imp 68 265
imp 266 5
imp 267 5
all 268
imp 269 5
imp 270 5
all 271
imp 272 5
* 53 1
* 274 17
= 275 3
imp 276 5
imp 273 277
imp 278 5
imp 279 5
imp 236 280
imp 281 5
imp 282 5
imp 199 283
imp 284 5
imp 285 5
imp 160 286
imp 287 5
imp 288 5
all 289
imp 290 5
imp 291 5
all 292
imp 293 5
imp 294 5
all 295
imp 296 5
imp 297 5
all 298
imp 299 5
imp 157 300
imp 301 5
imp 153 302
imp 303 5
= 17 274
imp 305 5
imp 304 306
imp 307 5
imp 308 5
imp 145 309
imp 310 5
imp 311 5
all 312
imp 313 5
imp 314 5
all 315
imp 316 5
+ 118 1
= 318 71
imp 319 5
all 320
imp 321 5
imp 322 152
+ 71 1
= 324 9
imp 325 5
all 326
imp 327 5
+ 171 0
v n11
= 329 330
v n16
= 70 332
imp 333 5
all 334
imp 335 5
imp 336 112
all 337
all 338
s 200
* 340 53
s 341
= 170 342
imp 343 5
all 344
imp 345 5
* 1 342
+ 347 19
= 3 348
imp 349 5
all 350
imp 351 5
imp 352 5
imp 346 353
imp 354 5
imp 355 5
imp 339 356
imp 357 5
imp 358 5
imp 68 359
imp 360 5
imp 361 5
all 362
imp 363 5
imp 364 5
all 365
imp 366 5
v n18
= 70 368
imp 369 5
all 370
imp 371 5
imp 372 112
all 373
all 374
s 332
* 376 53
s 377
= 117 378
imp 379 5
all 380
imp 381 5
* 1 378
+ 383 17
= 3 384
imp 385 5
all 386
imp 387 5
imp 388 5
imp 382 389
imp 390 5
imp 391 5
imp 375 392
imp 393 5
imp 394 5
imp 68 395
imp 396 5
imp 397 5
all 398
imp 399 5
imp 400 5
all 401
imp 402 5
imp 403 280
imp 404 5
imp 405 5
imp 367 406
imp 407 5
imp 408 5
imp 331 409
imp 410 5
imp 411 5
all 412
imp 413 5
imp 414 5
all 415
imp 416 5
imp 417 5
all 418
imp 419 5
imp 420 5
all 421
imp 422 5
imp 328 423
imp 424 5
imp 323 425
imp 426 5
= 0 274
imp 428 5
imp 427 429
imp 430 5
imp 431 5
imp 236 432
imp 433 5
imp 434 5
all 435
imp 436 5
imp 437 5
all 438
imp 439 5
= 70 171
imp 441 5
all 442
imp 443 5
imp 444 112
all 445
all 446
s 330
* 448 53
s 449
= 117 450
imp 451 5
all 452
imp 453 5
* 1 450
+ 455 17
= 3 456
imp 457 5
all 458
imp 459 5
imp 460 5
imp 454 461
imp 462 5
imp 463 5
imp 447 464
imp 465 5
imp 466 5
imp 68 467
imp 468 5
imp 469 5
all 470
imp 471 5
imp 472 5
all 473
imp 474 5
= 318 158
imp 476 5
all 477
imp 478 5
imp 479 152
+ 158 1
= 481 9
imp 482 5
all 483
imp 484 5
+ 208 0
= 486 330
v n17
= 70 488
imp 489 5
all 490
imp 491 5
imp 492 112
all 493
all 494
s 161
* 496 53
s 497
= 117 498
imp 499 5
all 500
imp 501 5
* 1 498
+ 503 17
= 3 504
imp 505 5
all 506
imp 507 5
imp 508 5
imp 502 509
imp 510 5
imp 511 5
imp 495 512
imp 513 5
imp 514 5
imp 68 515
imp 516 5
imp 517 5
all 518
imp 519 5
imp 520 5
all 521
imp 522 5
imp 523 280
imp 524 5
imp 525 5
imp 367 526
imp 527 5
imp 528 5
imp 487 529
imp 530 5
imp 531 5
all 532
imp 533 5
imp 534 5
all 535
imp 536 5
imp 537 5
all 538
imp 539 5
imp 540 5
all 541
imp 542 5
imp 485 543
imp 544 5
imp 480 545
imp 546 5
= 3 274
imp 548 5
imp 547 549
imp 550 5
imp 551 5
imp 475 552
imp 553 5
imp 554 5
all 555
imp 556 5
imp 557 5
all 558
imp 559 5
* 3 53
= 561 1
imp 560 562
imp 440 563
imp 317 564
imp 49 565
imp 32 566
all 567
all 568
all 569
all 570
all 571
imp 8 572
all 573
all 574
all 575"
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
= 736 241
imp 890 89
all 891
imp 892 89
+ 246 112
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 893 899
imp 900 89
imp 901 89
imp 296 902
imp 903 89
imp 904 89
imp 254 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
= 1 51
imp 913 914
all 915
= 736 857
imp 917 89
all 918
imp 919 89
+ 862 112
= 17 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 851 929
imp 930 89
imp 931 89
imp 254 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
= 169 593
imp 941 89
all 942
imp 943 89
imp 944 293
all 945
all 946
* 634 5
s 948
= 736 949
imp 950 89
all 951
imp 952 89
* 1 949
+ 954 112
= 17 955
imp 956 89
all 957
imp 958 89
imp 959 89
imp 953 960
imp 961 89
imp 962 89
imp 947 963
imp 964 89
imp 965 89
imp 254 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 971 89
all 972
imp 973 89
* 168 1
= 5 975
imp 976 89
imp 974 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 940 982
all 983
all 984
= 633 949
imp 986 89
all 987
imp 988 89
+ 954 127
= 17 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 989 995
imp 996 89
imp 997 89
imp 947 998
imp 999 89
imp 1000 89
imp 254 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 974 104
imp 1009 1010
all 1011
all 1012
all 1013
imp 186 89
imp 1015 204
all 1016
all 1017
imp 843 322
all 1019
all 1020
s 593
+ 1022 1
= 1023 586
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 586 1
= 1030 593
imp 1031 89
all 1032
imp 1033 89
+ 794 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 293
all 1043
all 1044
+ 634 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 442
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
imp 254 1067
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
imp 1080 293
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 633 1087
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
imp 254 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 761
imp 1113 89
all 1114
imp 1115 89
imp 1116 293
all 1117
all 1118
* 844 5
s 1120
= 736 1121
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
imp 254 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 761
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
+ 442 112
= 1177 586
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 293
all 1184
all 1185
s 794
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 442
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
imp 254 1206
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
imp 1218 293
all 1219
all 1220
s 761
* 1222 5
s 1223
= 633 1224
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
imp 254 1241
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
= 736 17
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
imp 453 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 633 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 586 112
= 1312 593
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 293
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
+ 1328 442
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
imp 254 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 633 1189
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
imp 254 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 442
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
imp 1470 89
= 633 1121
imp 1472 89
all 1473
imp 1474 89
+ 1126 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1119 1484
imp 1485 89
imp 1486 89
imp 254 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1046 127
imp 1496 89
all 1497
imp 1498 89
imp 1499 191
= 128 442
imp 1501 89
all 1502
imp 1503 89
+ 593 112
= 1505 761
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 293
all 1511
all 1512
s 1179
* 1514 5
s 1515
= 1046 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 442
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1513 1530
imp 1531 89
imp 1532 89
imp 254 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 633 1323
imp 1542 89
all 1543
imp 1544 89
+ 1328 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1320 1554
imp 1555 89
imp 1556 89
imp 254 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1272
imp 1566 89
imp 1567 89
imp 1541 1568
imp 1569 89
imp 1570 89
imp 1506 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1504 1585
imp 1586 89
imp 1500 1587
imp 1588 89
= 17 59
imp 1589 1590
imp 1495 1591
imp 1471 1592
all 1593
all 1594
all 1595
all 1596
all 1597
= 0 0
imp 186 1599
+ 127 112
= 1601 442
= 1046 1224
imp 1603 89
all 1604
imp 1605 89
+ 1229 442
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1221 1615
imp 1616 89
imp 1617 89
imp 254 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 169 794
imp 1627 89
all 1628
imp 1629 89
imp 1630 293
all 1631
all 1632
* 1022 5
s 1634
= 633 1635
imp 1636 89
all 1637
imp 1638 89
* 1 1635
+ 1640 127
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1639 1646
imp 1647 89
imp 1648 89
imp 1633 1649
imp 1650 89
imp 1651 89
imp 254 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
* 59 0
= 1661 17
imp 1662 89
imp 1146 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1626 1669
imp 1670 89
imp 1671 89
imp 1602 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 204 1686
imp 1687 89
imp 1600 1688
imp 1689 89
imp 186 1690
all 1691
all 1692
imp 1590 89
imp 1589 1694
imp 1695 89
imp 1696 89
imp 1495 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 191
imp 1267 1706
all 1707
all 1708
all 1709
s 135
+ 1711 1
= 1712 18
imp 1713 89
all 1714
imp 1715 89
imp 1716 1267
all 1717
all 1718
all 1719
imp 453 201
imp 117 191
imp 1722 89
imp 1721 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
all 1728
all 1729
imp 1251 1176
imp 1146 1731
imp 1249 1732
imp 1214 1733
imp 1178 1734
all 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
= 7 0
imp 1743 89
all 1744
imp 1745 89
= 51 0
imp 1746 1747
+ 0 112
= 1749 127
= 1046 1635
imp 1751 89
all 1752
imp 1753 89
+ 1640 442
= 17 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1754 1760
imp 1761 89
imp 1762 89
imp 1633 1763
imp 1764 89
imp 1765 89
imp 254 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
= 633 241
imp 1775 89
all 1776
imp 1777 89
+ 246 127
= 17 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1778 1784
imp 1785 89
imp 1786 89
imp 296 1787
imp 1788 89
imp 1789 89
imp 254 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
* 59 51
= 1799 17
imp 1800 89
imp 1146 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
imp 1806 89
imp 1774 1807
imp 1808 89
imp 1809 89
imp 1750 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 97 1824
imp 1825 89
imp 1748 1826
imp 1827 89
all 1828
+ 376 17
= 1830 127
imp 1499 1306
imp 1565 1378
imp 1833 89
imp 1834 89
imp 1541 1835
imp 1836 89
imp 1837 89
imp 1506 1838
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
imp 1504 1852
imp 1853 89
imp 1832 1854
imp 1855 89
= 1046 632
imp 1857 89
all 1858
imp 1859 89
imp 1860 191
= 633 442
imp 1862 89
all 1863
imp 1864 89
+ 1022 112
= 1866 761
= 169 1085
imp 1868 89
all 1869
imp 1870 89
imp 1871 293
all 1872
all 1873
s 1321
* 1875 5
s 1876
= 633 1877
imp 1878 89
all 1879
imp 1880 89
* 1 1877
+ 1882 127
= 17 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1881 1888
imp 1889 89
imp 1890 89
imp 1874 1891
imp 1892 89
imp 1893 89
imp 254 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 1272
imp 1903 89
imp 1904 89
imp 1541 1905
imp 1906 89
imp 1907 89
imp 1867 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1865 1922
imp 1923 89
imp 1861 1924
imp 1925 89
s 634
+ 1927 1
= 1928 632
imp 1929 89
all 1930
imp 1931 89
imp 1932 216
= 1866 1222
= 169 1048
imp 1935 89
all 1936
imp 1937 89
imp 1938 293
all 1939
all 1940
s 1514
* 1942 5
s 1943
= 1046 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 442
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 254 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
+ 442 127
* 59 1970
= 1971 17
imp 1972 89
imp 1146 1973
imp 1974 89
imp 1975 89
imp 1902 1976
imp 1977 89
imp 1978 89
imp 1969 1979
imp 1980 89
imp 1981 89
imp 1934 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 638 1996
imp 1997 89
imp 1933 1998
imp 1999 89
imp 1926 2000
imp 1856 2001
imp 1831 2002
all 2003
all 2004
all 2005
all 2006
all 2007
imp 180 1747
= 1601 127
imp 1660 1804
imp 2011 89
imp 2012 89
imp 1774 2013
imp 2014 89
imp 2015 89
imp 2010 2016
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
imp 2027 89
all 2028
imp 2029 89
imp 92 2030
imp 2031 89
imp 2009 2032
imp 2033 89
all 2034
= 633 376
imp 2036 89
all 2037
imp 2038 89
imp 2039 191
= 736 127
imp 2041 89
all 2042
imp 2043 89
+ 844 112
= 2045 593
= 169 1514
imp 2047 89
all 2048
imp 2049 89
imp 2050 293
all 2051
all 2052
s 1187
* 2054 5
s 2055
= 633 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 127
= 17 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
imp 2069 89
imp 2053 2070
imp 2071 89
imp 2072 89
imp 254 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 1272
imp 2082 89
imp 2083 89
imp 1348 2084
imp 2085 89
imp 2086 89
imp 2046 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2044 2101
imp 2102 89
imp 2040 2103
imp 2104 89
+ 855 1
= 2106 376
imp 2107 89
all 2108
imp 2109 89
imp 2110 216
= 736 632
imp 2112 89
all 2113
imp 2114 89
= 2045 1022
= 1046 1877
imp 2117 89
all 2118
imp 2119 89
+ 1882 442
= 17 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
imp 2120 2126
imp 2127 89
imp 2128 89
imp 1874 2129
imp 2130 89
imp 2131 89
imp 254 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2081 1976
imp 2141 89
imp 2142 89
imp 2140 2143
imp 2144 89
imp 2145 89
imp 2116 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2115 2160
imp 2161 89
imp 2111 2162
imp 2163 89
imp 2105 2164
imp 1402 2165
all 2166
all 2167
all 2168
all 2169
imp 1296 89
all 2171
imp 2172 89
all 2173
all 2174
+ 442 1
= 2176 586
imp 2177 89
all 2178
imp 2179 89
imp 2180 1602
= 1030 442
imp 2182 89
all 2183
imp 2184 89
= 112 0
imp 2185 2186
imp 2187 89
imp 2181 2188
imp 2189 89
= 1046 1121
imp 2191 89
all 2192
imp 2193 89
+ 1126 442
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 1119 2203
imp 2204 89
imp 2205 89
imp 254 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
+ 1222 1
= 2215 593
imp 2216 89
all 2217
imp 2218 89
imp 2219 191
+ 593 1
= 2221 761
imp 2222 89
all 2223
imp 2224 89
+ 1036 112
= 2226 1179
v n16
= 169 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 293
all 2233
all 2234
s 1076
* 2236 5
s 2237
= 1046 2238
imp 2239 89
all 2240
imp 2241 89
* 1 2238
+ 2243 442
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2242 2249
imp 2250 89
imp 2251 89
imp 2235 2252
imp 2253 89
imp 2254 89
imp 254 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
= 633 1050
imp 2264 89
all 2265
imp 2266 89
+ 1055 127
= 17 2268
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
imp 2267 2273
imp 2274 89
imp 2275 89
imp 1045 2276
imp 2277 89
imp 2278 89
imp 254 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 1272
imp 2288 89
imp 2289 89
imp 2263 2290
imp 2291 89
imp 2292 89
imp 2227 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2225 2307
imp 2308 89
imp 2220 2309
imp 2310 89
= 112 59
imp 2312 89
imp 2311 2313
imp 2314 89
imp 2315 89
imp 1372 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
= 736 1224
imp 2325 89
all 2326
imp 2327 89
+ 1229 112
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 2336 89
imp 1221 2337
imp 2338 89
imp 2339 89
imp 254 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
= 69 1
imp 2348 2349
imp 2324 2350
imp 2214 2351
imp 2190 2352
imp 2180 2353
all 2354
all 2355
all 2356
all 2357
all 2358
all 2359
imp 201 1725
all 2361
all 2362
all 2363
= 2221 586
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
hyp
+ 844 1
= 2371 593
imp 2372 89
all 2373
imp 2374 89
= 426 1
= 1 5
= 633 1516
imp 2378 89
all 2379
imp 2380 89
+ 1521 127
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
imp 2389 89
imp 1513 2390
imp 2391 89
imp 2392 89
imp 254 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 2215 794
imp 2402 89
all 2403
imp 2404 89
imp 2405 191
+ 794 1
= 2407 761
imp 2408 89
all 2409
imp 2410 89
+ 1084 112
= 2412 1179
v n17
= 169 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 293
all 2419
all 2420
s 1038
* 2422 5
s 2423
= 633 2424
imp 2425 89
all 2426
imp 2427 89
* 1 2424
+ 2429 127
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2428 2435
imp 2436 89
imp 2437 89
imp 2421 2438
imp 2439 89
imp 2440 89
imp 254 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 1272
imp 2450 89
imp 2451 89
imp 2263 2452
imp 2453 89
imp 2454 89
imp 2413 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2411 2469
imp 2470 89
imp 2406 2471
imp 2472 89
imp 2473 1694
imp 2474 89
imp 2475 89
imp 2401 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
= 1023 761
imp 2485 89
all 2486
imp 2487 89
+ 1187 1
= 2489 1036
imp 2490 89
all 2491
imp 2492 89
imp 2493 191
+ 1036 1
= 2495 794
imp 2496 89
all 2497
imp 2498 89
+ 1047 112
= 2500 1084
= 1046 2424
imp 2502 89
all 2503
imp 2504 89
+ 2429 442
= 17 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
imp 2505 2511
imp 2512 89
imp 2513 89
imp 2421 2514
imp 2515 89
imp 2516 89
imp 254 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
v n18
= 169 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 293
all 2531
all 2532
s 2228
* 2534 5
s 2535
= 633 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 127
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
imp 2533 2550
imp 2551 89
imp 2552 89
imp 254 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 1272
imp 2562 89
imp 2563 89
imp 2525 2564
imp 2565 89
imp 2566 89
imp 2501 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2499 2581
imp 2582 89
imp 2494 2583
imp 2584 89
imp 2585 1694
imp 2586 89
imp 2587 89
imp 1112 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 191
imp 2488 2597
= 2215 17
imp 2599 89
all 2600
imp 2601 89
+ 1321 1
= 2603 127
imp 2604 89
all 2605
imp 2606 89
imp 2607 191
= 128 1036
imp 2609 89
all 2610
imp 2611 89
= 1505 1047
= 1046 2536
imp 2614 89
all 2615
imp 2616 89
+ 2541 442
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 2533 2626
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
imp 2637 1568
imp 2638 89
imp 2639 89
imp 2613 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2612 2654
imp 2655 89
imp 2608 2656
imp 2657 89
imp 2658 1694
imp 2659 89
imp 2660 89
imp 1495 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 191
imp 2602 2670
all 2671
spec 1709 442 2370
spec 2672 586 2673
spec 2598 1 2674
mp 2375 2675 2370
mp 2484 2676 2370
refl 1
law 2678
subst 2377 1 0 2677 2679
= 2371 761
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
= 69 0
* 1 17
= 2687 0
= 1 112
= 2371 442
imp 2690 89
all 2691
imp 2692 89
imp 2311 1694
imp 2694 89
imp 2695 89
imp 1372 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 191
imp 2693 2705
= 1023 17
imp 2707 89
all 2708
imp 2709 89
= 2489 127
imp 2711 89
all 2712
imp 2713 89
imp 2714 191
= 128 794
imp 2716 89
all 2717
imp 2718 89
= 1505 1084
imp 2525 1568
imp 2721 89
imp 2722 89
imp 2720 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2719 2737
imp 2738 89
imp 2715 2739
imp 2740 89
imp 2741 1694
imp 2742 89
imp 2743 89
imp 1495 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 191
imp 2710 2753
all 2754
spec 1709 127 2370
spec 2755 112 2756
spec 2706 17 2757
+ 442 761
s 2759
+ 2760 1
+ 127 761
= 2761 2762
imp 2763 89
all 2764
imp 2765 89
+ 586 5
s 2767
+ 2768 1
= 2769 549
imp 2770 89
all 2771
imp 2772 89
imp 2773 2693
+ 593 5
s 2775
+ 2776 1
= 2777 18
imp 2778 89
all 2779
imp 2780 89
imp 2781 2710
all 2782
spec 1719 127 2370
spec 2783 112 2784
spec 2774 593 2785
= 2371 2762
imp 2787 89
all 2788
imp 2789 89
= 2761 844
imp 2791 89
all 2792
imp 2793 89
+ 586 794
s 2795
+ 2796 1
= 2797 1022
imp 2798 89
all 2799
imp 2800 89
= 1023 5
imp 2802 89
all 2803
imp 2804 89
= 2797 5
imp 2806 89
all 2807
imp 2808 89
imp 2805 2809
imp 2801 2810
+ 112 593
+ 593 1036
s 2813
+ 2814 1
= 2815 17
imp 2816 89
all 2817
imp 2818 89
= 2815 5
imp 2820 89
all 2821
imp 2822 89
imp 108 2823
imp 2819 2824
all 2825
+ 127 593
s 2827
spec 125 2828 2370
spec 2826 634 2829
spec 2811 2812 2830
= 2828 634
= 2760 1
imp 2833 2809
spec 110 2828 2370
spec 2834 634 2835
= 2760 193
= 2759 1
+ 593 127
+ 761 1
= 2840 586
imp 2841 89
all 2842
imp 2843 89
= 2839 442
imp 2844 2845
= 1030 761
imp 2847 89
all 2848
imp 2849 89
imp 2850 1028
imp 2851 89
imp 2846 2852
mp 2846 2370 2370
intro 2854
intro 2855
mp 2853 2370 2856
intro 2857
dne 2858
imp 2805 89
= 8 593
imp 2861 89
all 2862
imp 2863 89
imp 2860 2864
spec 1017 442 2370
spec 2865 593 2866
mp 2685 2867 2370
mp 2844 2859 2868
+ 761 442
= 1 2870
+ 1 761
= 2840 2872
spec 15 593 2370
spec 2873 127 2874
refl 2839
law 2876
subst 2871 2839 2827 2875 2877
subst 2838 2839 442 2869 2878
refl 2828
law 2880
subst 2837 2827 442 2879 2881
mp 2832 2836 2882
mp 2794 2831 2883
= 2221 2762
imp 2885 89
all 2886
imp 2887 89
= 2840 5
imp 2889 89
all 2890
imp 2891 89
imp 2892 2805
imp 2488 2893
= 2215 5
imp 2895 89
all 2896
imp 2897 89
imp 108 2898
imp 2602 2899
all 2900
spec 125 634 2370
spec 2901 586 2902
spec 2894 2812 2903
mp 2375 2904 2370
= 586 2812
= 593 1
imp 2907 2892
spec 110 586 2370
spec 2908 2812 2909
spec 2873 112 2874
+ 761 127
= 1 2912
= 2840 593
imp 2914 89
all 2915
imp 2916 89
= 1505 586
imp 2917 2918
imp 2225 2186
imp 2920 89
imp 2919 2921
mp 2919 2370 2370
intro 2923
intro 2924
mp 2922 2370 2925
intro 2926
dne 2927
mp 2917 2928 2370
refl 1505
law 2930
subst 2913 1505 586 2929 2931
subst 2907 1505 2812 2911 2932
mp 2906 2910 2933
mp 2888 2905 2934
mp 2790 2884 2935
mp 2766 2786 2936
mp 1499 2758 2937
mp 1471 2938 2370
refl 17
law 2940
subst 2689 17 0 2939 2941
spec 49 5 2370
subst 2688 0 17 2942 2943
mp 2686 2370 2944
intro 2945
= 331 0
= 1 17
= 2215 1036
imp 2949 89
all 2950
imp 2951 89
imp 2952 191
= 2495 761
imp 2954 89
all 2955
imp 2956 89
= 2500 1179
imp 2263 2564
imp 2959 89
imp 2960 89
imp 2958 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2957 2975
imp 2976 89
imp 2953 2977
imp 2978 89
imp 2979 2313
imp 2980 89
imp 2981 89
imp 1112 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
= 1023 794
imp 2991 89
all 2992
imp 2993 89
= 2489 1179
imp 2995 89
all 2996
imp 2997 89
imp 2998 191
+ 1179 1
= 3000 794
imp 3001 89
all 3002
imp 3003 89
+ 1076 112
= 3005 1084
v n19
= 169 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 293
all 3012
all 3013
s 2414
* 3015 5
s 3016
= 633 3017
imp 3018 89
all 3019
imp 3020 89
* 1 3017
+ 3022 127
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3021 3028
imp 3029 89
imp 3030 89
imp 3014 3031
imp 3032 89
imp 3033 89
imp 254 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 1272
imp 3043 89
imp 3044 89
imp 2525 3045
imp 3046 89
imp 3047 89
imp 3006 3048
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
imp 3004 3062
imp 3063 89
imp 2999 3064
imp 3065 89
imp 3066 1694
imp 3067 89
imp 3068 89
imp 2287 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 191
imp 2994 3078
spec 2672 593 2673
spec 3079 5 3080
mp 2684 3081 2370
mp 2990 3082 2370
refl 5
law 3084
subst 2948 5 0 3083 3085
mul0 17
law 3087
subst 2947 0 5 3086 3088
mp 2686 2370 3089
intro 3090
mp 2685 2946 3091
intro 3092
dne 3093
subst 2376 0 1 2680 3094
intro 3095
imp 2892 89
= 7 761
imp 3098 89
all 3099
imp 3100 89
imp 3097 3101
spec 236 586 2370
spec 3102 442 3103
mp 2369 3104 2370
mp 2375 3096 3105
mp 2349 2370 3106
intro 3107
imp 2917 2365
imp 2225 191
imp 3110 89
imp 3109 3111
imp 3112 89
imp 3113 89
all 3114
= 25 761
imp 3116 89
all 3117
imp 3118 89
imp 3119 2861
= 2840 17
imp 3121 89
all 3122
imp 3123 89
imp 3124 191
imp 3125 89
imp 3120 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
spec 1729 442 2370
spec 3131 586 3132
= 426 5
spec 888 1 2370
* 127 112
= 3136 17
= 736 1323
imp 3138 89
all 3139
imp 3140 89
+ 1328 112
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3141 3147
imp 3148 89
imp 3149 89
imp 1320 3150
imp 3151 89
imp 3152 89
imp 254 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
spec 888 586 2370
* 442 127
= 3165 112
= 736 1087
imp 3167 89
all 3168
imp 3169 89
+ 1092 112
= 17 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
imp 3178 89
imp 1083 3179
imp 3180 89
imp 3181 89
imp 254 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
spec 888 761 2370
* 586 442
= 3194 127
= 112 193
imp 3196 89
all 3197
= 17 0
imp 3199 89
spec 198 17 2370
= 0 17
= 0 1
imp 3203 89
imp 322 3204
spec 189 0 2370
spec 3205 17 3206
= 736 1635
imp 3208 89
all 3209
imp 3210 89
+ 1640 112
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3211 3217
imp 3218 89
imp 3219 89
imp 1633 3220
imp 3221 89
imp 3222 89
imp 254 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 322
spec 1020 112 2370
spec 3232 17 3233
mp 2214 3234 2370
mp 567 3207 3235
subst 2689 17 0 2370 2941
mp 3202 3236 3237
intro 3238
mp 3200 3201 3239
* 593 586
= 3241 442
* 3241 193
* 442 193
= 3243 3244
* 761 593
* 3246 193
* 586 193
= 3247 3248
= 3246 586
imp 3249 3250
* 794 761
* 3252 193
= 3253 221
= 3252 5
imp 3254 3255
all 3256
spec 229 3241 2370
spec 3257 442 3258
spec 3251 1 3259
* 3246 1
* 586 1
= 3261 3262
* 3246 127
= 3264 1
* 112 593
* 3266 586
* 442 112
* 127 761
* 3269 593
= 3270 1
* 17 586
= 3266 1
= 17 1
* 112 442
* 586 127
= 1 3276
* 1 586
= 3262 3278
spec 66 442 2370
spec 3279 112 3280
refl 3268
law 3282
subst 3277 3268 3275 3281 3283
* 127 586
= 1 3285
+ 1048 1
= 3287 1076
imp 3288 89
all 3289
imp 3290 89
imp 3291 191
+ 1076 1
= 3293 1047
imp 3294 89
all 3295
imp 3296 89
+ 2414 112
= 3298 2228
v n21
= 169 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 293
all 3305
all 3306
s 3007
* 3308 5
s 3309
= 1046 3310
imp 3311 89
all 3312
imp 3313 89
* 1 3310
+ 3315 442
= 17 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
imp 3323 89
imp 3307 3324
imp 3325 89
imp 3326 89
imp 254 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
v n22
= 169 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 293
all 3341
all 3342
v n20
s 3344
* 3345 5
s 3346
= 633 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 127
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3360 89
imp 3343 3361
imp 3362 89
imp 3363 89
imp 254 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 1272
imp 3373 89
imp 3374 89
imp 3335 3375
imp 3376 89
imp 3377 89
imp 3299 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3297 3392
imp 3393 89
imp 3292 3394
imp 3395 89
= 593 59
imp 3397 89
imp 3396 3398
imp 3399 89
imp 3400 89
imp 2561 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
= 2371 1635
imp 3410 89
all 3411
imp 3412 89
+ 1640 586
= 17 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3413 3419
imp 3420 89
imp 3421 89
imp 1633 3422
imp 3423 89
imp 3424 89
imp 254 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
+ 1084 1
= 3434 1179
imp 3435 89
all 3436
imp 3437 89
+ 1179 127
= 3439 1036
imp 3438 3440
= 3000 1084
imp 3442 89
all 3443
imp 3444 89
imp 3445 1028
imp 3446 89
imp 3441 3447
imp 3448 89
+ 1047 1
= 3450 1084
imp 3451 89
all 3452
imp 3453 89
+ 1084 442
= 3455 1179
imp 3454 3456
= 3434 1047
imp 3458 89
all 3459
imp 3460 89
= 442 0
imp 3461 3462
imp 3463 89
imp 3457 3464
imp 3465 89
= 1023 1224
imp 3467 89
all 3468
imp 3469 89
+ 1229 593
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3478 89
imp 1221 3479
imp 3480 89
imp 3481 89
imp 254 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
+ 2236 1
= 3491 1038
imp 3492 89
all 3493
imp 3494 89
imp 3495 191
+ 1038 1
= 3497 1076
imp 3498 89
all 3499
imp 3500 89
+ 2526 112
= 3502 2414
= 1046 3347
imp 3504 89
all 3505
imp 3506 89
+ 3352 442
= 17 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
imp 3515 89
imp 3343 3516
imp 3517 89
imp 3518 89
imp 254 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
v n23
= 169 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 293
all 3533
all 3534
s 3300
* 3536 5
s 3537
= 633 3538
imp 3539 89
all 3540
imp 3541 89
* 1 3538
+ 3543 127
= 17 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
imp 3542 3549
imp 3550 89
imp 3551 89
imp 3535 3552
imp 3553 89
imp 3554 89
imp 254 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 1272
imp 3564 89
imp 3565 89
imp 3527 3566
imp 3567 89
imp 3568 89
imp 3503 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3501 3583
imp 3584 89
imp 3496 3585
imp 3586 89
= 761 59
imp 3588 89
imp 3587 3589
imp 3590 89
imp 3591 89
imp 3042 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
= 736 2238
imp 3601 89
all 3602
imp 3603 89
+ 2243 112
= 17 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3612 89
imp 2235 3613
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
= 3285 1
imp 3624 3625
imp 3600 3626
imp 3490 3627
imp 3466 3628
imp 3454 3629
+ 1047 586
= 3631 1084
imp 3297 3632
= 3450 1076
imp 3634 89
all 3635
imp 3636 89
= 586 0
imp 3637 3638
imp 3639 89
imp 3633 3640
imp 3641 89
= 2215 1189
imp 3643 89
all 3644
imp 3645 89
+ 1194 761
= 17 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3646 3652
imp 3653 89
imp 3654 89
imp 1186 3655
imp 3656 89
imp 3657 89
imp 254 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
= 169 3344
imp 3667 89
all 3668
imp 3669 89
imp 3670 293
all 3671
all 3672
s 2526
* 3674 5
s 3675
= 633 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 127
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 89
imp 3673 3690
imp 3691 89
imp 3692 89
imp 254 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
+ 2422 1
= 3702 2228
imp 3703 89
all 3704
imp 3705 89
imp 3706 191
+ 2228 1
= 3708 1038
imp 3709 89
all 3710
imp 3711 89
+ 3007 112
= 3713 2526
= 1046 3538
imp 3715 89
all 3716
imp 3717 89
+ 3543 442
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3535 3727
imp 3728 89
imp 3729 89
imp 254 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
v n24
= 169 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 293
all 3744
all 3745
s 3336
* 3747 5
s 3748
= 633 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 127
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3753 3760
imp 3761 89
imp 3762 89
imp 3746 3763
imp 3764 89
imp 3765 89
imp 254 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 1272
imp 3775 89
imp 3776 89
imp 3738 3777
imp 3778 89
imp 3779 89
imp 3714 3780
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
imp 3791 89
all 3792
imp 3793 89
imp 3712 3794
imp 3795 89
imp 3707 3796
imp 3797 89
imp 3798 2313
imp 3799 89
imp 3800 89
imp 3701 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
= 736 2424
imp 3810 89
all 3811
imp 3812 89
+ 2429 112
= 17 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3813 3819
imp 3820 89
imp 3821 89
imp 2421 3822
imp 3823 89
imp 3824 89
imp 254 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
* 442 5
= 3834 1
imp 3833 3835
imp 3809 3836
imp 3666 3837
imp 3642 3838
imp 3297 3839
all 3840
+ 1076 593
= 3842 1047
imp 3501 3843
= 3293 1038
imp 3845 89
all 3846
imp 3847 89
= 593 0
imp 3848 3849
imp 3850 89
imp 3844 3851
imp 3852 89
= 633 3310
imp 3854 89
all 3855
imp 3856 89
+ 3315 127
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 3865 89
imp 3307 3866
imp 3867 89
imp 3868 89
imp 254 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
+ 2534 1
= 3878 2414
imp 3879 89
all 3880
imp 3881 89
imp 3882 191
+ 2414 1
= 3884 2228
imp 3885 89
all 3886
imp 3887 89
+ 3344 112
= 3889 3007
= 1046 3749
imp 3891 89
all 3892
imp 3893 89
+ 3754 442
= 17 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3894 3900
imp 3901 89
imp 3902 89
imp 3746 3903
imp 3904 89
imp 3905 89
imp 254 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
v n25
= 169 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 293
all 3920
all 3921
s 3528
* 3923 5
s 3924
= 633 3925
imp 3926 89
all 3927
imp 3928 89
* 1 3925
+ 3930 127
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3929 3936
imp 3937 89
imp 3938 89
imp 3922 3939
imp 3940 89
imp 3941 89
imp 254 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 1272
imp 3951 89
imp 3952 89
imp 3914 3953
imp 3954 89
imp 3955 89
imp 3890 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3888 3970
imp 3971 89
imp 3883 3972
imp 3973 89
imp 3974 2313
imp 3975 89
imp 3976 89
imp 3877 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
= 736 2536
imp 3986 89
all 3987
imp 3988 89
+ 2541 112
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 89
imp 2533 3998
imp 3999 89
imp 4000 89
imp 254 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 2349
imp 3985 4010
imp 1348 4011
imp 3853 4012
imp 3501 4013
all 4014
all 4015
+ 1038 112
= 4017 1076
imp 3712 4018
= 3497 2228
imp 4020 89
all 4021
imp 4022 89
imp 4023 2186
imp 4024 89
imp 4019 4025
imp 4026 89
+ 3015 1
= 4028 2526
imp 4029 89
all 4030
imp 4031 89
imp 4032 191
+ 2526 1
= 4034 2414
imp 4035 89
all 4036
imp 4037 89
+ 3300 112
= 4039 3344
= 1046 3925
imp 4041 89
all 4042
imp 4043 89
+ 3930 442
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 3922 4053
imp 4054 89
imp 4055 89
imp 254 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
v n26
= 169 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 293
all 4070
all 4071
s 3739
* 4073 5
s 4074
= 633 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 127
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 89
imp 4072 4089
imp 4090 89
imp 4091 89
imp 254 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 1272
imp 4101 89
imp 4102 89
imp 4064 4103
imp 4104 89
imp 4105 89
imp 4040 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4038 4120
imp 4121 89
imp 4033 4122
imp 4123 89
imp 4124 2313
imp 4125 89
imp 4126 89
imp 3372 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
= 736 3017
imp 4136 89
all 4137
imp 4138 89
+ 3022 112
= 17 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4139 4145
imp 4146 89
imp 4147 89
imp 3014 4148
imp 4149 89
imp 4150 89
imp 254 4151
imp 4152 89
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 2349
imp 4135 4160
imp 2214 4161
imp 4027 4162
imp 3712 4163
all 4164
all 4165
all 4166
= 2176 2228
imp 4168 89
all 4169
imp 4170 89
= 1601 1038
imp 4171 4172
= 3708 442
imp 4174 89
all 4175
imp 4176 89
imp 4177 2186
imp 4178 89
imp 4173 4179
imp 4180 89
+ 3674 1
= 4182 593
imp 4183 89
all 4184
imp 4185 89
imp 4186 191
= 2221 2526
imp 4188 89
all 4189
imp 4190 89
= 2226 3300
= 1046 4075
imp 4193 89
all 4194
imp 4195 89
+ 4080 442
= 17 4197
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4196 4202
imp 4203 89
imp 4204 89
imp 4072 4205
imp 4206 89
imp 4207 89
imp 254 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 2290
imp 4217 89
imp 4218 89
imp 4192 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4191 4233
imp 4234 89
imp 4187 4235
imp 4236 89
imp 4237 2313
imp 4238 89
imp 4239 89
imp 1372 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
= 736 3676
imp 4249 89
all 4250
imp 4251 89
+ 3681 112
= 17 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 4252 4258
imp 4259 89
imp 4260 89
imp 3673 4261
imp 4262 89
imp 4263 89
imp 254 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 2349
imp 4248 4273
imp 2214 4274
imp 4181 4275
imp 4171 4276
all 4277
all 4278
all 4279
all 4280
spec 2359 1036 2370
spec 4281 1179 4282
spec 4167 127 4283
spec 4016 112 4284
spec 3841 442 4285
spec 3630 5 4286
mp 3438 4287 2370
mp 3449 4288 2370
mp 3433 4289 2370
mp 3409 4290 2370
mp 2287 4291 2370
refl 3275
law 4293
subst 3286 3275 5 4292 4294
subst 3274 3275 3268 3284 4295
= 3287 1038
imp 4297 89
all 4298
imp 4299 89
imp 4300 191
= 3497 1047
imp 4302 89
all 4303
imp 4304 89
= 3502 2228
imp 3335 3566
imp 4307 89
imp 4308 89
imp 4306 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4305 4323
imp 4324 89
imp 4301 4325
imp 4326 89
imp 4327 3589
imp 4328 89
imp 4329 89
imp 3042 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
= 1046 1087
imp 4339 89
all 4340
imp 4341 89
+ 1092 442
= 17 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
imp 4350 89
imp 1083 4351
imp 4352 89
imp 4353 89
imp 254 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
= 3450 1179
imp 4363 89
all 4364
imp 4365 89
+ 1084 794
= 4367 1036
imp 4366 4368
= 3000 1047
imp 4370 89
all 4371
imp 4372 89
= 794 0
imp 4373 4374
imp 4375 89
imp 4369 4376
imp 4377 89
= 3293 1084
imp 4379 89
all 4380
imp 4381 89
+ 1047 1036
= 4383 1179
imp 4382 4384
= 3434 1076
imp 4386 89
all 4387
imp 4388 89
= 1036 0
imp 4389 4390
imp 4391 89
imp 4385 4392
imp 4393 89
= 2371 1050
imp 4395 89
all 4396
imp 4397 89
+ 1055 586
= 17 4399
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
imp 4398 4404
imp 4405 89
imp 4406 89
imp 1045 4407
imp 4408 89
imp 4409 89
imp 254 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
= 3491 2228
imp 4419 89
all 4420
imp 4421 89
imp 4422 191
= 3708 1076
imp 4424 89
all 4425
imp 4426 89
= 3713 2414
imp 3527 3777
imp 4429 89
imp 4430 89
imp 4428 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4427 4445
imp 4446 89
imp 4423 4447
imp 4448 89
= 794 59
imp 4450 89
imp 4449 4451
imp 4452 89
imp 4453 89
imp 3701 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 3624 3273
imp 4462 4463
imp 4418 4464
imp 4394 4465
imp 4382 4466
+ 1076 1179
= 4468 1084
imp 4305 4469
= 3450 1038
imp 4471 89
all 4472
imp 4473 89
= 1179 0
imp 4474 4475
imp 4476 89
imp 4470 4477
imp 4478 89
= 1023 2238
imp 4480 89
all 4481
imp 4482 89
+ 2243 593
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4490 89
imp 4491 89
imp 2235 4492
imp 4493 89
imp 4494 89
imp 254 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
= 3702 2414
imp 4504 89
all 4505
imp 4506 89
imp 4507 191
= 3884 1038
imp 4509 89
all 4510
imp 4511 89
= 3889 2526
imp 3738 3953
imp 4514 89
imp 4515 89
imp 4513 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4512 4530
imp 4531 89
imp 4508 4532
imp 4533 89
imp 4534 2313
imp 4535 89
imp 4536 89
imp 3877 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
* 127 5
= 4546 1
imp 3833 4547
imp 4545 4548
imp 4503 4549
imp 4479 4550
imp 4305 4551
all 4552
+ 1038 1084
= 4554 1047
imp 4427 4555
= 3293 2228
imp 4557 89
all 4558
imp 4559 89
= 1084 0
imp 4560 4561
imp 4562 89
imp 4556 4563
imp 4564 89
= 3878 2526
imp 4566 89
all 4567
imp 4568 89
imp 4569 191
= 4034 2228
imp 4571 89
all 4572
imp 4573 89
= 4039 3007
imp 3914 4103
imp 4576 89
imp 4577 89
imp 4575 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4574 4592
imp 4593 89
imp 4570 4594
imp 4595 89
imp 4596 2313
imp 4597 89
imp 4598 89
imp 3372 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 4010
imp 2525 4608
imp 4565 4609
imp 4427 4610
all 4611
all 4612
+ 2228 112
= 4614 1076
imp 4512 4615
= 3497 2414
imp 4617 89
all 4618
imp 4619 89
imp 4620 2186
imp 4621 89
imp 4616 4622
imp 4623 89
= 4028 3007
imp 4625 89
all 4626
imp 4627 89
imp 4628 191
+ 3007 1
= 4630 2414
imp 4631 89
all 4632
imp 4633 89
+ 3336 112
= 4635 3344
v n27
= 169 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 293
all 4642
all 4643
s 3915
* 4645 5
s 4646
= 633 4647
imp 4648 89
all 4649
imp 4650 89
* 1 4647
+ 4652 127
= 17 4653
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
imp 4651 4658
imp 4659 89
imp 4660 89
imp 4644 4661
imp 4662 89
imp 4663 89
imp 254 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 1272
imp 4673 89
imp 4674 89
imp 4064 4675
imp 4676 89
imp 4677 89
imp 4636 4678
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
imp 4634 4692
imp 4693 89
imp 4629 4694
imp 4695 89
imp 4696 2313
imp 4697 89
imp 4698 89
imp 3563 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4707 4160
imp 2214 4708
imp 4624 4709
imp 4512 4710
all 4711
all 4712
all 4713
spec 4281 1084 4282
spec 4714 794 4715
spec 4613 17 4716
spec 4553 586 4717
spec 4467 5 4718
= 3450 5
imp 4720 89
all 4721
imp 4722 89
= 3293 5
imp 4724 89
all 4725
imp 4726 89
imp 4723 4727
imp 3297 4728
= 3497 17
imp 4730 89
all 4731
imp 4732 89
= 3497 5
imp 4734 89
all 4735
imp 4736 89
imp 108 4737
imp 4733 4738
all 4739
spec 125 1084 2370
spec 4740 1179 4741
spec 4729 1036 4742
mp 3454 4743 2370
mp 3438 4744 2370
mp 4366 4719 4745
mp 4378 4746 2370
mp 4362 4747 2370
mp 4338 4748 2370
mp 2287 4749 2370
subst 3273 5 3268 4296 4750
* 1 593
= 4752 3266
= 1 3269
+ 1085 1
= 4755 1179
imp 4756 89
all 4757
imp 4758 89
imp 4759 191
= 3005 1038
= 1046 3676
imp 4762 89
all 4763
imp 4764 89
+ 3681 442
= 17 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
imp 4773 89
imp 3673 4774
imp 4775 89
imp 4776 89
imp 254 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 3045
imp 4786 89
imp 4787 89
imp 4761 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 3445 4802
imp 4803 89
imp 4760 4804
imp 4805 89
imp 4806 4451
imp 4807 89
imp 4808 89
imp 2287 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
= 2407 1036
imp 4818 89
all 4819
imp 4820 89
= 2912 794
imp 4821 4822
imp 2499 1028
imp 4824 89
imp 4823 4825
imp 4826 89
= 2495 1179
imp 4828 89
all 4829
imp 4830 89
+ 794 442
= 4832 1036
imp 4831 4833
= 3000 1036
imp 4835 89
all 4836
imp 4837 89
imp 4838 3462
imp 4839 89
imp 4834 4840
imp 4841 89
= 633 2238
imp 4843 89
all 4844
imp 4845 89
+ 2243 127
= 17 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
imp 4846 4852
imp 4853 89
imp 4854 89
imp 2235 4855
imp 4856 89
imp 4857 89
imp 254 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
= 3287 1084
imp 4867 89
all 4868
imp 4869 89
imp 4870 191
= 4017 2228
imp 3701 1272
imp 4873 89
imp 4874 89
imp 3335 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 3461 4892
imp 4893 89
imp 4871 4894
imp 4895 89
= 1036 59
imp 4897 89
imp 4896 4898
imp 4899 89
imp 4900 89
imp 4866 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
= 736 1050
imp 4910 89
all 4911
imp 4912 89
+ 1055 112
= 17 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
imp 4913 4919
imp 4920 89
imp 4921 89
imp 1045 4922
imp 4923 89
imp 4924 89
imp 254 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
= 3269 1
imp 4933 4934
imp 4909 4935
imp 3490 4936
imp 4842 4937
imp 4831 4938
+ 1036 586
= 4940 1179
imp 3445 4941
imp 3438 3638
imp 4943 89
imp 4942 4944
imp 4945 89
= 3491 1047
imp 4947 89
all 4948
imp 4949 89
imp 4950 191
= 4614 2414
imp 3877 1272
imp 4953 89
imp 4954 89
imp 3527 4955
imp 4956 89
imp 4957 89
imp 4952 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 3637 4972
imp 4973 89
imp 4951 4974
imp 4975 89
imp 4976 2313
imp 4977 89
imp 4978 89
imp 2449 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 3624 3835
imp 4987 4988
imp 3666 4989
imp 4946 4990
imp 3445 4991
all 4992
+ 1179 593
= 4994 1084
imp 3461 4995
imp 3454 3849
imp 4997 89
imp 4996 4998
imp 4999 89
= 3702 1076
imp 5001 89
all 5002
imp 5003 89
imp 5004 191
= 3298 2526
imp 3738 3375
imp 5007 89
imp 5008 89
imp 5006 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 3848 5023
imp 5024 89
imp 5005 5025
imp 5026 89
imp 5027 2313
imp 5028 89
imp 5029 89
imp 2561 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 3833 2349
imp 5038 5039
imp 1348 5040
imp 5000 5041
imp 3461 5042
all 5043
all 5044
= 2412 1047
imp 3637 5046
imp 3297 2186
imp 5048 89
imp 5047 5049
imp 5050 89
= 3878 1038
imp 5052 89
all 5053
imp 5054 89
imp 5055 191
= 3502 3007
imp 3914 3566
imp 5058 89
imp 5059 89
imp 5057 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 4023 5074
imp 5075 89
imp 5056 5076
imp 5077 89
imp 5078 2313
imp 5079 89
imp 5080 89
imp 3042 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 4010
imp 2214 5090
imp 5051 5091
imp 3637 5092
all 5093
all 5094
all 5095
= 2176 1038
imp 5097 89
all 5098
imp 5099 89
= 1601 1076
imp 5100 5101
= 3497 442
imp 5103 89
all 5104
imp 5105 89
imp 5106 2186
imp 5107 89
imp 5102 5108
imp 5109 89
= 4028 593
imp 5111 89
all 5112
imp 5113 89
imp 5114 191
= 2221 2414
imp 5116 89
all 5117
imp 5118 89
= 2226 3344
imp 4064 2290
imp 5121 89
imp 5122 89
imp 5120 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5119 5137
imp 5138 89
imp 5115 5139
imp 5140 89
imp 5141 2313
imp 5142 89
imp 5143 89
imp 1372 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 4160
imp 2214 5153
imp 5110 5154
imp 5100 5155
all 5156
all 5157
all 5158
all 5159
spec 2359 794 2370
spec 5160 761 5161
spec 5096 127 5162
spec 5045 112 5163
spec 4993 593 5164
spec 4939 17 5165
spec 4819 127 2370
+ 1084 2912
= 5168 4367
+ 1 4832
+ 1 1036
= 5170 5171
imp 5172 4833
+ 1 4940
= 5174 13
= 4940 5
imp 5175 5176
all 5177
spec 46 2912 2370
spec 5178 794 5179
spec 5173 1084 5180
+ 1047 4832
= 5182 1
+ 1084 761
+ 5184 127
+ 1047 794
+ 5186 442
= 5187 1
= 3455 1
= 1 4383
mp 4369 2370 2370
intro 5191
intro 5192
mp 4377 2370 5193
intro 5194
dne 5195
mp 4366 5196 4745
refl 4367
law 5198
subst 5190 4367 1036 5197 5199
mp 3441 2370 2370
intro 5201
intro 5202
mp 3448 2370 5203
intro 5204
dne 5205
mp 3438 5206 2370
subst 5189 1036 4367 5200 5207
+ 1 442
= 5187 5209
= 5184 1179
imp 3454 5211
= 761 0
imp 3461 5213
imp 5214 89
imp 5212 5215
mp 5212 2370 2370
intro 5217
intro 5218
mp 5216 2370 5219
intro 5220
dne 5221
mp 3454 5222 2370
refl 5185
law 5224
subst 5210 5184 1179 5223 5225
subst 5188 3439 4367 5208 5226
+ 761 1084
+ 127 5228
= 1 5187
+ 5228 127
+ 794 1047
+ 5232 442
= 5233 1
+ 127 1084
+ 761 5235
+ 794 2176
+ 442 2407
= 5237 5238
+ 1036 8
+ 5 2495
= 5240 5241
all 5242
spec 34 761 2370
spec 5243 127 5244
spec 5239 1084 5245
+ 1084 127
+ 761 5247
+ 1047 442
+ 794 5249
= 5250 2407
+ 1 1047
= 3450 5252
spec 15 1084 2370
spec 5253 127 5254
refl 5248
law 5256
subst 5251 5247 5235 5255 5257
+ 5232 1
+ 794 3450
= 5259 5260
+ 1036 5
+ 5262 1
= 5263 5240
all 5264
spec 23 761 2370
spec 5265 1084 5266
spec 5261 127 5267
subst 5234 5248 5236 5258 5268
subst 5234 5236 5229 5246 5269
spec 5253 761 5254
subst 5210 5184 5228 5271 5225
subst 5188 5231 5229 5270 5272
subst 5230 5185 5229 5273 5225
+ 1084 2762
+ 442 794
+ 1047 5276
= 5277 1
+ 127 5184
+ 442 5186
= 5280 2176
refl 5279
law 5282
subst 5281 5184 5228 5271 5283
+ 1047 2176
+ 442 3450
= 5285 5286
+ 1076 8
+ 5 3293
= 5288 5289
all 5290
spec 34 1084 2370
spec 5291 127 5292
spec 5287 761 5293
subst 5278 5279 5229 5284 5294
= 5182 3450
+ 1 794
= 2407 5297
spec 15 761 2370
spec 5298 127 5299
refl 5168
law 5301
subst 5296 2912 2762 5300 5302
subst 5183 5275 5229 5295 5303
subst 5183 5229 5185 5274 5304
subst 5183 5185 4367 5227 5305
mp 5169 5181 5306
mp 4822 5167 5307
intro 5308
mp 4821 5166 5309
imp 4831 4818
imp 4838 191
imp 5312 89
imp 5311 5313
imp 5314 89
imp 4818 5315
= 8 1179
= 25 1084
imp 5318 89
all 5319
imp 5320 89
imp 5321 5317
= 3434 17
imp 5323 89
all 5324
imp 5325 89
imp 5326 191
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5317 5330
all 5331
spec 2363 794 2370
spec 5332 761 5333
spec 5316 127 5334
mp 4822 5335 5307
mp 4827 5310 5336
mp 3433 5337 2370
mp 4817 5338 2370
mp 4362 5339 2370
refl 3266
law 5341
subst 4754 3266 17 5340 5342
refl 3272
law 5344
subst 4753 17 3266 5343 5345
subst 3271 3272 3268 4751 5346
* 586 593
* 112 5348
= 1 3270
* 112 3241
* 127 3246
* 127 1
= 5352 5353
* 761 1
* 1 761
= 5355 5356
spec 66 593 2370
spec 5357 586 5358
refl 5351
law 5360
subst 5354 3241 5348 5359 5361
* 3269 1
* 127 5355
= 5363 5364
* 3834 1
* 442 59
= 5366 5367
all 5368
spec 86 112 2370
spec 5369 593 5370
spec 5365 586 5371
subst 3271 5351 5349 5362 5372
refl 3267
law 5374
subst 5350 3267 5349 5373 5375
* 5348 112
* 593 761
* 5378 127
= 5379 1
* 586 3266
* 593 3269
= 5382 1
* 112 586
* 5384 593
* 127 593
* 5386 1
* 593 1
* 127 5388
= 5387 5389
spec 5369 586 5370
spec 5390 593 5391
* 586 112
* 5393 593
* 593 127
* 5395 761
= 5396 5356
= 5388 4752
spec 66 586 2370
spec 5398 112 5399
refl 5394
law 5401
subst 5397 5393 5384 5400 5402
= 1 5396
* 5395 1
* 593 5353
= 5405 5406
* 761 5
* 5408 1
* 761 59
= 5409 5410
all 5411
spec 86 586 2370
spec 5412 112 5413
spec 5407 593 5414
subst 5404 5394 5381 5415 5402
subst 5383 5394 5385 5403 5416
subst 5383 5385 5349 5392 5417
* 593 112
* 586 5419
* 761 127
* 593 5421
= 5422 5388
spec 5357 112 5358
refl 5420
law 5425
subst 5423 5419 3266 5424 5426
* 5378 1
* 593 5355
= 5428 5429
spec 5412 593 5413
spec 5430 112 5431
subst 5380 5420 5381 5427 5432
subst 5380 5381 5349 5418 5433
* 1 127
= 3264 5435
* 3241 112
refl 5437
law 5438
subst 5436 3241 5348 5359 5439
subst 3265 5377 5349 5434 5440
subst 3265 5349 3267 5376 5441
subst 3265 3267 3268 5347 5442
subst 3263 112 193 2370 5443
mp 3245 3260 5444
mp 3242 2370 5445
intro 5446
gen 5447
mp 3198 3240 5448
intro 5449
dne 5450
mp 3195 2370 5451
intro 5452
gen 5453
mp 3192 3193 5454
intro 5455
dne 5456
mp 3166 2370 5457
intro 5458
gen 5459
mp 3163 3164 5460
intro 5461
dne 5462
mp 3137 2370 5463
intro 5464
gen 5465
mp 887 3135 5466
intro 5467
dne 5468
mp 3134 2370 5469
intro 5470
gen 5471
mp 3115 3133 5472
intro 5473
dne 5474
mp 2349 2370 5475
intro 5476
mp 2369 3108 5477
intro 5478
dne 5479
intro 5480
intro 5481
intro 5482
intro 5483
intro 5484
gen 5485
gen 5486
gen 5487
gen 5488
gen 5489
intro 5490
gen 5491
gen 5492
gen 5493
intro 5494
imp 1311 450
imp 132 191
imp 5497 89
imp 5496 5498
imp 5499 89
imp 5500 89
all 5501
= 25 442
imp 5503 89
all 5504
imp 5505 89
imp 5506 438
= 2176 17
imp 5508 89
all 5509
imp 5510 89
imp 5511 191
imp 5512 89
imp 5507 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
spec 1729 17 2370
spec 5518 5 5519
= 18 112
imp 1311 5521
imp 132 1306
imp 5523 89
imp 5522 5524
imp 5525 89
imp 1504 1308
= 2176 127
imp 5528 89
all 5529
imp 5530 89
imp 5531 191
imp 5532 89
imp 5527 5533
imp 5534 89
= 25 18
= 13 42
= 5 17
imp 5537 5538
spec 46 1 2370
spec 45 5 5540
spec 5539 17 5541
= 135 1
+ 112 17
= 1 5544
refl 18
law 5546
subst 5545 18 112 2370 5547
mp 5496 2370 2370
intro 5549
intro 5550
mp 5499 2370 5551
intro 5552
dne 5553
spec 1309 5 2370
mp 5521 5555 2370
intro 5556
mp 1311 5554 5557
subst 5543 112 18 5548 5558
mp 5536 5542 5559
subst 5535 1 5 5560 2370
mp 5526 2370 5561
intro 5562
gen 5563
mp 5502 5520 5564
intro 5565
dne 5566
intro 5567
gen 5568
gen 5569
gen 5570
mp 2364 5495 5571
intro 5572
imp 2348 89
all 5574
spec 888 127 2370
imp 2311 89
all 5577
= 2489 17
imp 5579 89
all 5580
imp 5581 89
imp 5582 191
= 25 794
imp 5584 89
all 5585
imp 5586 89
= 1177 1084
imp 2525 1275
imp 5589 89
imp 5590 89
imp 5588 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5587 5605
imp 5606 89
imp 5583 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
spec 2174 586 2370
spec 5612 442 5613
= 3165 1
* 5 127
* 5616 1
+ 586 442
= 5618 593
= 2489 761
imp 5620 89
all 5621
imp 5622 89
imp 5623 1306
= 2840 794
imp 5625 89
all 5626
imp 5627 89
+ 1179 112
= 5629 1084
imp 4866 1378
imp 5631 89
imp 5632 89
imp 2525 5633
imp 5634 89
imp 5635 89
imp 5630 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5628 5650
imp 5651 89
imp 5624 5652
imp 5653 89
+ 593 586
= 5655 761
= 2371 1516
imp 5657 89
all 5658
imp 5659 89
+ 1521 586
= 17 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
imp 5668 89
imp 1513 5669
imp 5670 89
imp 5671 89
imp 254 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
= 736 1189
imp 5681 89
all 5682
imp 5683 89
+ 1194 112
= 17 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5684 5690
imp 5691 89
imp 5692 89
imp 1186 5693
imp 5694 89
imp 5695 89
imp 254 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
* 70 5
= 5705 112
imp 5704 5706
imp 1348 5707
imp 5680 5708
imp 5656 5709
imp 5654 5710
= 2603 794
imp 5712 89
all 5713
imp 5714 89
imp 5715 3199
* 59 586
= 5717 17
imp 5718 89
imp 1146 5719
imp 5720 89
imp 5721 89
imp 2449 5722
imp 5723 89
imp 5724 89
imp 2637 5725
imp 5726 89
imp 5727 89
imp 5046 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 4821 5742
imp 5743 89
imp 5716 5744
imp 5745 89
+ 761 593
= 5747 794
= 1023 1087
imp 5749 89
all 5750
imp 5751 89
+ 1092 593
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5752 5758
imp 5759 89
imp 5760 89
imp 1083 5761
imp 5762 89
imp 5763 89
imp 254 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
* 59 17
= 5773 127
imp 3161 5774
imp 2401 5775
imp 5772 5776
imp 5748 5777
imp 5746 5778
all 5779
+ 1514 1
= 5781 1036
imp 5782 89
all 5783
imp 5784 89
imp 5785 2186
= 2500 1076
= 1046 3017
imp 5788 89
all 5789
imp 5790 89
+ 3022 442
= 17 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5791 5797
imp 5798 89
imp 5799 89
imp 3014 5800
imp 5801 89
imp 5802 89
imp 254 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
* 59 593
= 5812 17
imp 5813 89
imp 1146 5814
imp 5815 89
imp 5816 89
imp 2561 5817
imp 5818 89
imp 5819 89
imp 5811 5820
imp 5821 89
imp 5822 89
imp 5787 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 4831 5837
imp 5838 89
imp 5786 5839
imp 5840 89
+ 794 761
= 5842 1036
= 736 1516
imp 5844 89
all 5845
imp 5846 89
+ 1521 112
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5847 5853
imp 5854 89
imp 5855 89
imp 1513 5856
imp 5857 89
imp 5858 89
imp 254 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
* 59 112
= 5868 17
imp 5867 5869
imp 1112 5870
imp 1075 5871
imp 5843 5872
imp 5841 5873
all 5874
all 5875
imp 4759 1028
imp 3042 1152
imp 5878 89
imp 5879 89
imp 4785 5880
imp 5881 89
imp 5882 89
imp 4761 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 3445 5897
imp 5898 89
imp 5877 5899
imp 5900 89
imp 2287 1252
imp 2263 5902
imp 2227 5903
imp 5901 5904
all 5905
all 5906
all 5907
imp 4870 1028
imp 3701 1152
imp 5910 89
imp 5911 89
imp 3335 5912
imp 5913 89
imp 5914 89
imp 4872 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 3461 5929
imp 5930 89
imp 5909 5931
imp 5932 89
imp 4866 1252
imp 2525 5934
imp 5630 5935
imp 5933 5936
all 5937
all 5938
all 5939
all 5940
= 3491 586
imp 5942 89
all 5943
imp 5944 89
imp 5945 1028
= 1030 1076
imp 5947 89
all 5948
imp 5949 89
= 1035 2414
imp 3527 1155
imp 5952 89
imp 5953 89
imp 5951 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5950 5968
imp 5969 89
imp 5946 5970
imp 5971 89
= 1177 1047
imp 2637 1253
imp 5973 5974
imp 5972 5975
all 5976
all 5977
all 5978
all 5979
all 5980
spec 1262 593 2370
spec 5981 586 5982
spec 5941 1 5983
spec 5908 442 5984
spec 5876 17 5985
spec 5780 5 5986
spec 5711 127 5987
mp 2311 5988 2370
imp 2225 5619
imp 2917 3462
imp 5991 89
imp 5990 5992
mp 5990 2370 2370
intro 5994
intro 5995
mp 5993 2370 5996
intro 5997
dne 5998
mp 2225 5999 2370
mp 5619 5989 6000
mp 1348 6001 2370
mp 1372 6002 2370
mp 3490 6003 2370
* 442 1
* 17 442
* 6006 5
= 6005 6007
= 1 127
imp 5715 191
imp 2637 2452
imp 6011 89
imp 6012 89
imp 5046 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
all 6025
imp 6026 89
imp 4821 6027
imp 6028 89
imp 6010 6029
imp 6030 89
= 442 59
imp 6032 89
imp 6031 6033
imp 6034 89
imp 6035 89
imp 2401 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 5785 191
imp 5811 2564
imp 6046 89
imp 6047 89
imp 5787 6048
imp 6049 89
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 4831 6062
imp 6063 89
imp 6045 6064
imp 6065 89
= 586 59
imp 6067 89
imp 6066 6068
imp 6069 89
imp 6070 89
imp 1112 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 5623 191
imp 4866 1272
imp 6081 89
imp 6082 89
imp 2525 6083
imp 6084 89
imp 6085 89
imp 5630 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 5628 6100
imp 6101 89
imp 6080 6102
imp 6103 89
= 127 70
imp 6104 6105
imp 1348 6106
imp 6079 6107
imp 4806 3398
imp 6109 89
imp 6110 89
imp 2287 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6031 6032
imp 2401 6120
imp 6119 6121
all 6122
imp 4896 1460
imp 6124 89
imp 6125 89
imp 4866 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
all 6132
imp 6133 89
imp 6066 1590
imp 1112 6135
imp 6134 6136
all 6137
all 6138
imp 5945 191
imp 3527 1437
imp 6141 89
imp 6142 89
imp 5951 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 5950 6157
imp 6158 89
imp 6140 6159
imp 6160 89
imp 6161 1460
imp 6162 89
imp 6163 89
imp 1249 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
= 4755 127
imp 6173 89
all 6174
imp 6175 89
imp 6176 191
= 128 1084
imp 6178 89
all 6179
imp 6180 89
= 1505 1038
imp 4785 1568
imp 6183 89
imp 6184 89
imp 6182 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6181 6199
imp 6200 89
imp 6177 6201
imp 6202 89
imp 6203 1590
imp 1495 6204
imp 6172 6205
all 6206
all 6207
all 6208
spec 1597 593 2370
spec 6209 586 6210
spec 6139 112 6211
spec 6123 5 6212
spec 6108 1 6213
mp 6044 6214 2370
mp 1372 6215 2370
mp 2311 6216 2370
refl 112
law 6218
subst 6009 112 59 6217 6219
* 442 69
= 6221 1
* 1 5616
= 1 6007
= 6007 1
* 5 5435
* 5 442
* 17 6227
= 6228 1
* 64 127
* 5 17
* 6231 1
* 5 70
= 6232 6233
spec 86 1 2370
spec 85 5 6235
spec 6234 127 6236
* 69 442
* 1 442
= 6238 6239
= 70 2687
spec 66 5 2370
spec 6241 1 6242
refl 1250
law 6244
subst 6240 59 64 6243 6245
= 1 6238
* 148 1
* 112 59
= 6248 6249
all 6250
spec 86 5 2370
spec 6251 1 6252
spec 84 127 6253
subst 6247 1250 6226 6254 6245
subst 6229 1250 6230 6246 6255
subst 6229 6230 6223 6237 6256
* 5 5353
* 17 3834
= 6259 70
= 6005 6239
spec 66 127 2370
spec 6261 1 6262
refl 6258
law 6264
subst 6260 5353 5435 6263 6265
* 6006 1
* 17 6005
= 6267 6268
spec 6251 127 6252
spec 6269 1 6270
subst 6225 6258 6226 6266 6271
subst 6225 6226 6223 6257 6272
refl 5617
law 6274
subst 6224 5617 6223 6273 6275
* 127 64
* 442 6231
= 6278 1
* 1 4546
* 442 17
* 5 6281
= 6282 59
spec 6261 5 6262
refl 6280
law 6285
subst 6283 4546 5616 6284 6286
* 5435 5
* 6227 1
* 5 6005
= 6289 6290
spec 85 127 6235
spec 6291 5 6292
* 5353 5
* 3834 17
= 6295 2687
refl 6294
law 6297
subst 6296 5353 5435 6263 6298
= 1 6295
* 586 5
* 6301 1
* 586 59
= 6302 6303
all 6304
spec 86 127 2370
spec 6305 1 6306
spec 5368 5 6307
subst 6300 6294 6277 6308 6298
subst 6279 6294 6288 6299 6309
subst 6279 6288 6280 6293 6310
subst 6279 6280 6223 6287 6311
= 6221 6005
* 127 59
refl 6314
law 6315
subst 6313 59 64 6243 6316
subst 6222 6277 6223 6312 6317
subst 6222 6223 5617 6276 6318
subst 6008 59 112 6220 6319
subst 5615 5617 17 6004 6320
mp 3137 2370 6321
intro 6322
gen 6323
mp 5578 5614 6324
intro 6325
dne 6326
mp 3134 2370 6327
intro 6328
gen 6329
mp 5575 5576 6330
intro 6331
dne 6332
intro 6333
intro 6334
intro 6335
intro 6336
intro 6337
gen 6338
gen 6339
gen 6340
gen 6341
gen 6342
gen 6343
mp 2360 5573 6344
intro 6345
s 376
+ 6347 1
= 6348 17
imp 6349 89
all 6350
imp 6351 89
imp 6352 191
= 25 376
imp 6354 89
all 6355
imp 6356 89
= 1177 844
= 1046 2056
imp 6359 89
all 6360
imp 6361 89
+ 2061 442
= 17 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6362 6368
imp 6369 89
imp 6370 89
imp 2053 6371
imp 6372 89
imp 6373 89
imp 254 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
all 6380
imp 6381 89
imp 6382 1275
imp 6383 89
imp 6384 89
imp 6358 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6357 6399
imp 6400 89
imp 6353 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
all 6406
imp 2174 6407
all 6408
imp 318 191
= 25 0
imp 6411 89
all 6412
imp 6413 89
= 1177 0
= 1046 241
imp 6416 89
all 6417
imp 6418 89
+ 246 442
= 17 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 6419 6425
imp 6426 89
imp 6427 89
imp 296 6428
imp 6429 89
imp 6430 89
imp 254 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 1275
imp 6440 89
imp 6441 89
imp 6415 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6414 6456
imp 6457 89
imp 6410 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
all 6463
ind 2174
imp 322 1599
imp 216 89
all 6467
imp 6468 89
= 1601 0
imp 6439 1669
imp 6471 89
imp 6472 89
imp 6470 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6469 6487
imp 6488 89
imp 6466 6489
imp 6490 89
spec 6461 0 2370
imp 322 6491
spec 1692 0 2370
spec 6493 1 6494
imp 3204 322
imp 97 6496
spec 210 0 2370
spec 6497 1 6498
spec 97 1 2370
mp 97 6499 6500
refl 0
law 6502
subst 191 0 1 2370 6503
mp 191 2370 6504
intro 6505
mp 3204 6501 6506
mp 322 6495 6507
mp 6491 6492 6508
intro 6509
mp 6463 2370 6510
intro 6511
imp 322 1747
imp 6439 2013
imp 6514 89
imp 6515 89
imp 6470 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6469 6530
imp 6531 89
imp 6513 6532
imp 6533 89
spec 6461 51 2370
subst 2377 1 0 2370 2679
spec 1828 0 2370
subst 6534 0 1 6536 6537
mp 6534 6535 6538
intro 6539
mp 6463 2370 6540
intro 6541
mp 192 6512 6542
intro 6543
dne 6544
gen 6545
mp 6464 6465 6546
spec 198 1 2370
mp 192 6548 2370
= 2106 112
imp 6550 89
all 6551
imp 6552 89
imp 6553 191
= 113 632
imp 6555 89
all 6556
imp 6557 89
= 1312 1022
imp 2140 1406
imp 6560 89
imp 6561 89
imp 6559 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6558 6576
imp 6577 89
imp 6554 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
= 633 17
imp 6584 89
all 6585
imp 6586 89
imp 6587 191
= 25 127
imp 6589 89
all 6590
imp 6591 89
= 1177 593
imp 1348 1275
imp 6594 89
imp 6595 89
imp 6593 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6592 6610
imp 6611 89
imp 6588 6612
imp 6613 89
imp 6614 89
all 6615
= 1046 17
imp 6617 89
all 6618
imp 6619 89
imp 6620 191
= 1177 761
imp 1541 1275
imp 6623 89
imp 6624 89
imp 6622 6625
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
imp 5506 6639
imp 6640 89
imp 6621 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
spec 6646 1 2370
= 1928 127
imp 6648 89
all 6649
imp 6650 89
imp 6651 191
= 128 634
imp 6653 89
all 6654
imp 6655 89
= 1505 1222
imp 1969 1568
imp 6658 89
imp 6659 89
imp 6657 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6656 6674
imp 6675 89
imp 6652 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
= 1046 376
imp 6682 89
all 6683
imp 6684 89
imp 6685 191
= 736 442
imp 6687 89
all 6688
imp 6689 89
= 2045 761
imp 1541 2084
imp 6692 89
imp 6693 89
imp 6691 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6690 6708
imp 6709 89
imp 6686 6710
imp 6711 89
imp 6712 89
all 6713
= 2371 17
imp 6715 89
all 6716
imp 6717 89
imp 6718 191
= 25 586
imp 6720 89
all 6721
imp 6722 89
= 1177 794
imp 4362 1275
imp 6725 89
imp 6726 89
imp 6724 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6723 6741
imp 6742 89
imp 6719 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
spec 6748 6 2370
s 844
+ 6750 1
= 6751 442
imp 6752 89
all 6753
imp 6754 89
imp 6755 191
= 2176 844
imp 6757 89
all 6758
imp 6759 89
+ 761 112
= 6761 1187
= 169 2236
imp 6763 89
all 6764
imp 6765 89
imp 6766 293
all 6767
all 6768
s 1085
* 6770 5
s 6771
= 1046 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 442
= 17 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
imp 6785 89
imp 6769 6786
imp 6787 89
imp 6788 89
imp 254 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 2401 1272
imp 6798 89
imp 6799 89
imp 6797 6800
imp 6801 89
imp 6802 89
imp 6762 6803
imp 6804 89
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6760 6817
imp 6818 89
imp 6756 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6651 216
imp 1565 1976
imp 6826 89
imp 6827 89
imp 1969 6828
imp 6829 89
imp 6830 89
imp 6657 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6656 6845
imp 6846 89
imp 6825 6847
imp 6848 89
spec 6822 8 2370
= 6751 5
imp 6851 89
all 6852
imp 6853 89
= 18 0
imp 6854 6855
= 8 844
imp 6857 89
all 6858
imp 6859 89
= 1601 1187
* 59 5618
= 6862 17
imp 6863 89
imp 1146 6864
imp 6865 89
imp 6866 89
imp 1660 6867
imp 6868 89
imp 6869 89
imp 6797 6870
imp 6871 89
imp 6872 89
imp 6861 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6860 6887
imp 6888 89
imp 6856 6889
imp 6890 89
subst 6009 112 168 2370 6219
= 1046 112
imp 6893 89
all 6894
imp 6895 89
imp 6896 1306
= 113 442
imp 6898 89
all 6899
imp 6900 89
= 1312 761
imp 1541 1381
imp 6903 89
imp 6904 89
imp 6902 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6901 6919
imp 6920 89
imp 6897 6921
imp 6922 89
= 2371 127
imp 6924 89
all 6925
imp 6926 89
imp 6927 3199
= 128 586
imp 6929 89
all 6930
imp 6931 89
= 1505 794
imp 1565 5722
imp 6934 89
imp 6935 89
imp 4362 6936
imp 6937 89
imp 6938 89
imp 6933 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6932 6953
imp 6954 89
imp 6928 6955
imp 6956 89
= 2371 632
imp 6958 89
all 6959
imp 6960 89
imp 6961 191
= 633 586
imp 6963 89
all 6964
imp 6965 89
= 1866 794
imp 4362 1905
imp 6968 89
imp 6969 89
imp 6967 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6966 6984
imp 6985 89
imp 6962 6986
imp 6987 89
= 6751 632
imp 6989 89
all 6990
imp 6991 89
imp 6992 6411
= 633 844
imp 6994 89
all 6995
imp 6996 89
= 1866 1187
+ 586 127
* 59 6999
= 7000 17
imp 7001 89
imp 1146 7002
imp 7003 89
imp 7004 89
imp 1902 7005
imp 7006 89
imp 7007 89
imp 6797 7008
imp 7009 89
imp 7010 89
imp 6998 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 6997 7025
imp 7026 89
imp 6993 7027
imp 7028 89
imp 6988 7029
imp 6957 7030
= 1023 442
imp 7032 89
all 7033
imp 7034 89
imp 7035 1306
= 2176 593
imp 7037 89
all 7038
imp 7039 89
= 6761 1036
imp 2401 1378
imp 7042 89
imp 7043 89
imp 1075 7044
imp 7045 89
imp 7046 89
imp 7041 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7040 7061
imp 7062 89
imp 7036 7063
imp 7064 89
= 1023 634
imp 7066 89
all 7067
imp 7068 89
imp 7069 191
= 1046 593
imp 7071 89
all 7072
imp 7073 89
+ 1222 112
= 7075 1036
= 633 1944
imp 7077 89
all 7078
imp 7079 89
+ 1949 127
= 17 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7080 7086
imp 7087 89
imp 7088 89
imp 1941 7089
imp 7090 89
imp 7091 89
imp 254 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 1272
imp 7101 89
imp 7102 89
imp 1075 7103
imp 7104 89
imp 7105 89
imp 7076 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7074 7120
imp 7121 89
imp 7070 7122
imp 7123 89
s 1022
+ 7125 1
= 7126 634
imp 7127 89
all 7128
imp 7129 89
imp 7130 216
= 1046 1022
imp 7132 89
all 7133
imp 7134 89
= 7075 1321
= 169 2422
imp 7137 89
all 7138
imp 7139 89
imp 7140 293
all 7141
all 7142
s 1048
* 7144 5
s 7145
= 1046 7146
imp 7147 89
all 7148
imp 7149 89
* 1 7146
+ 7151 442
= 17 7152
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 7150 7157
imp 7158 89
imp 7159 89
imp 7143 7160
imp 7161 89
imp 7162 89
imp 254 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7100 1976
imp 7172 89
imp 7173 89
imp 7171 7174
imp 7175 89
imp 7176 89
imp 7136 7177
imp 7178 89
imp 7179 89
all 7180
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
imp 7135 7191
imp 7192 89
imp 7131 7193
imp 7194 89
imp 7124 7195
imp 7065 7196
all 7197
= 2215 112
imp 7199 89
all 7200
imp 7201 89
imp 7202 1306
= 113 761
imp 7204 89
all 7205
imp 7206 89
= 1312 1179
imp 2263 1381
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
= 2215 376
imp 7230 89
all 7231
imp 7232 89
imp 7233 191
= 736 761
imp 7235 89
all 7236
imp 7237 89
= 2045 1179
imp 2263 2084
imp 7240 89
imp 7241 89
imp 7239 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7238 7256
imp 7257 89
imp 7234 7258
imp 7259 89
s 1222
+ 7261 1
= 7262 376
imp 7263 89
all 7264
imp 7265 89
imp 7266 216
= 736 1222
imp 7268 89
all 7269
imp 7270 89
= 2045 1514
= 169 2534
imp 7273 89
all 7274
imp 7275 89
imp 7276 293
all 7277
all 7278
s 2236
* 7280 5
s 7281
= 1046 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 442
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
imp 7295 89
imp 7279 7296
imp 7297 89
imp 7298 89
imp 254 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 2143
imp 7308 89
imp 7309 89
imp 7272 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7271 7324
imp 7325 89
imp 7267 7326
imp 7327 89
imp 7260 7328
imp 7229 7329
all 7330
all 7331
spec 2169 127 2370
spec 7332 17 7333
spec 7198 5 7334
spec 7031 1 7335
mp 6923 7336 2370
mp 6712 7337 2370
subst 6891 168 112 6892 7338
mp 6849 6850 7339
intro 7340
mp 6824 2370 7341
intro 7342
gen 7343
mp 6714 6749 7344
intro 7345
dne 7346
mp 6681 2370 7347
intro 7348
gen 7349
mp 6616 6647 7350
intro 7351
dne 7352
mp 6583 2370 7353
intro 7354
gen 7355
mp 196 6549 7356
intro 7357
dne 7358
mp 6406 2370 7359
intro 7360
+ 277 1
= 7362 5
imp 7363 89
all 7364
imp 7365 89
imp 7366 1747
= 8 168
imp 7368 89
all 7369
imp 7370 89
= 1601 634
= 169 1321
imp 7373 89
all 7374
imp 7375 89
imp 7376 293
all 7377
all 7378
* 7261 5
s 7380
= 1046 7381
imp 7382 89
all 7383
imp 7384 89
* 1 7381
+ 7386 442
= 17 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7385 7392
imp 7393 89
imp 7394 89
imp 7379 7395
imp 7396 89
imp 7397 89
imp 254 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 2013
imp 7407 89
imp 7408 89
imp 7372 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7371 7423
imp 7424 89
imp 7367 7425
imp 7426 89
spec 6404 51 2370
= 6348 5
imp 7429 89
all 7430
imp 7431 89
imp 7432 1747
= 8 376
imp 7434 89
all 7435
imp 7436 89
= 1601 844
imp 6382 2013
imp 7439 89
imp 7440 89
imp 7438 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7437 7455
imp 7456 89
imp 7433 7457
imp 7458 89
spec 1828 6 2370
subst 7459 0 1 6536 7460
mp 7427 7428 7461
intro 7462
mp 6406 2370 7463
intro 7464
mp 192 7361 7465
intro 7466
dne 7467
gen 7468
intro 7469
gen 7470
mp 6409 6547 7471
mp 2175 6346 7472
intro 7473
imp 1305 89
= 112 17
imp 7476 89
= 17 112
imp 7478 89
= 112 1
imp 7480 89
= 633 5
imp 7482 89
all 7483
imp 7484 89
imp 7481 7485
imp 706 7486
spec 210 17 2370
spec 7487 112 7488
= 1046 5
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
= 8 442
imp 7495 89
all 7496
imp 7497 89
imp 7494 7498
spec 1017 112 2370
spec 7499 17 7500
mp 7475 7501 2370
mp 1311 7489 7502
subst 2689 17 112 2370 2941
mp 7476 2370 7504
intro 7505
mp 7479 7503 7506
imp 1932 6855
imp 1902 6867
imp 7509 89
imp 7510 89
imp 1969 7511
imp 7512 89
imp 7513 89
imp 1934 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 638 7528
imp 7529 89
imp 7508 7530
imp 7531 89
imp 1860 1306
imp 1902 1378
imp 7534 89
imp 7535 89
imp 1541 7536
imp 7537 89
imp 7538 89
imp 1867 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 1865 7553
imp 7554 89
imp 7533 7555
imp 7556 89
imp 1499 3199
imp 1541 6936
imp 7559 89
imp 7560 89
imp 1506 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
imp 1504 7575
imp 7576 89
imp 7558 7577
imp 7578 89
+ 632 5
= 7580 442
imp 2693 2186
= 6761 794
imp 2401 5817
imp 7584 89
imp 7585 89
imp 4362 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
imp 2180 7603
imp 7604 89
imp 7582 7605
imp 7606 89
= 2371 634
imp 7608 89
all 7609
imp 7610 89
imp 7611 191
= 1046 586
imp 7613 89
all 7614
imp 7615 89
= 7075 794
imp 4362 7103
imp 7618 89
imp 7619 89
imp 7617 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7616 7634
imp 7635 89
imp 7612 7636
imp 7637 89
= 6751 634
imp 7639 89
all 7640
imp 7641 89
= 113 0
imp 7642 7643
= 1046 844
imp 7645 89
all 7646
imp 7647 89
= 7075 1187
* 59 2839
= 7650 17
imp 7651 89
imp 1146 7652
imp 7653 89
imp 7654 89
imp 7100 7655
imp 7656 89
imp 7657 89
imp 6797 7658
imp 7659 89
imp 7660 89
imp 7649 7661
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
imp 7672 89
all 7673
imp 7674 89
imp 7648 7675
imp 7676 89
imp 7644 7677
imp 7678 89
imp 7638 7679
imp 7607 7680
imp 7581 7681
+ 634 17
= 7683 586
imp 1027 1306
imp 1112 1378
imp 7686 89
imp 7687 89
imp 1075 7688
imp 7689 89
imp 7690 89
imp 1037 7691
imp 7692 89
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 1034 7705
imp 7706 89
imp 7685 7707
imp 7708 89
= 1023 844
imp 7710 89
all 7711
imp 7712 89
imp 7713 191
+ 1187 112
= 7715 1036
= 633 6772
imp 7717 89
all 7718
imp 7719 89
+ 6777 127
= 17 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
imp 7728 89
imp 6769 7729
imp 7730 89
imp 7731 89
imp 254 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 1272
imp 7741 89
imp 7742 89
imp 1075 7743
imp 7744 89
imp 7745 89
imp 7716 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 2375 7760
imp 7761 89
imp 7714 7762
imp 7763 89
= 7126 844
imp 7765 89
all 7766
imp 7767 89
imp 7768 216
= 2371 1022
imp 7770 89
all 7771
imp 7772 89
= 7715 1321
imp 7740 1976
imp 7775 89
imp 7776 89
imp 7171 7777
imp 7778 89
imp 7779 89
imp 7774 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7773 7794
imp 7795 89
imp 7769 7796
imp 7797 89
imp 7764 7798
imp 7709 7799
imp 7684 7800
all 7801
+ 844 17
= 7803 593
imp 2219 1306
imp 2287 1378
imp 7806 89
imp 7807 89
imp 2263 7808
imp 7809 89
imp 7810 89
imp 2227 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 2225 7825
imp 7826 89
imp 7805 7827
imp 7828 89
= 2215 1022
imp 7830 89
all 7831
imp 7832 89
imp 7833 191
+ 1321 112
= 7835 1179
= 633 7146
imp 7837 89
all 7838
imp 7839 89
+ 7151 127
= 17 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7840 7846
imp 7847 89
imp 7848 89
imp 7143 7849
imp 7850 89
imp 7851 89
imp 254 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 1272
imp 7861 89
imp 7862 89
imp 2263 7863
imp 7864 89
imp 7865 89
imp 7836 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 2488 7880
imp 7881 89
imp 7834 7882
imp 7883 89
= 7262 1022
imp 7885 89
all 7886
imp 7887 89
imp 7888 216
= 1023 1222
imp 7890 89
all 7891
imp 7892 89
= 7835 1514
imp 7860 1976
imp 7895 89
imp 7896 89
imp 7307 7897
imp 7898 89
imp 7899 89
imp 7894 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7893 7914
imp 7915 89
imp 7889 7916
imp 7917 89
imp 7884 7918
imp 7829 7919
imp 7804 7920
all 7921
all 7922
= 1830 761
imp 2714 1306
imp 2525 1835
imp 7926 89
imp 7927 89
imp 2720 7928
imp 7929 89
imp 7930 89
all 7931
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
imp 2719 7942
imp 7943 89
imp 7925 7944
imp 7945 89
= 2489 632
imp 7947 89
all 7948
imp 7949 89
imp 7950 191
= 633 794
imp 7952 89
all 7953
imp 7954 89
= 1866 1084
imp 2525 1905
imp 7957 89
imp 7958 89
imp 7956 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7955 7973
imp 7974 89
imp 7951 7975
imp 7976 89
+ 2054 1
= 7978 632
imp 7979 89
all 7980
imp 7981 89
imp 7982 216
= 633 1187
imp 7984 89
all 7985
imp 7986 89
= 1866 1085
= 169 3015
imp 7989 89
all 7990
imp 7991 89
imp 7992 293
all 7993
all 7994
s 2422
* 7996 5
s 7997
= 1046 7998
imp 7999 89
all 8000
imp 8001 89
* 1 7998
+ 8003 442
= 17 8004
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
imp 8002 8009
imp 8010 89
imp 8011 89
imp 7995 8012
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
imp 8023 1979
imp 8024 89
imp 8025 89
imp 7988 8026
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
imp 7987 8040
imp 8041 89
imp 7983 8042
imp 8043 89
imp 7977 8044
imp 7946 8045
imp 7924 8046
all 8047
all 8048
all 8049
spec 2007 127 2370
spec 8050 112 8051
spec 7923 1 8052
spec 7802 17 8053
spec 7682 5 8054
mp 2041 8055 2370
mp 7579 8056 2370
mp 7557 8057 2370
mp 7532 2370 8058
intro 8059
gen 8060
mp 2043 7507 8061
intro 8062
dne 8063
mp 2164 2370 8064
intro 8065
imp 1932 191
imp 1969 1905
imp 8068 89
imp 8069 89
imp 1934 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 638 8084
imp 8085 89
imp 8067 8086
imp 8087 89
= 1 18
= 13 51
= 736 112
imp 8091 89
all 8092
imp 8093 89
imp 8094 1747
= 113 112
imp 8096 89
all 8097
imp 8098 89
= 1312 586
imp 1372 1804
imp 8101 89
imp 8102 89
imp 1214 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
imp 8099 8120
imp 8121 89
imp 8095 8122
imp 8123 89
imp 8094 1306
imp 1214 1381
imp 8126 89
imp 8127 89
imp 8100 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8099 8142
imp 8143 89
imp 8125 8144
imp 8145 89
= 633 127
imp 8147 89
all 8148
imp 8149 89
imp 8150 3199
= 128 127
imp 8152 89
all 8153
imp 8154 89
= 1505 593
imp 1348 6936
imp 8157 89
imp 8158 89
imp 8156 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8155 8173
imp 8174 89
imp 8151 8175
imp 8176 89
imp 8150 191
imp 1348 1568
imp 8179 89
imp 8180 89
imp 8156 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
imp 8155 8195
imp 8196 89
imp 8178 8197
imp 8198 89
imp 8199 3274
imp 8177 8200
= 1046 442
imp 8202 89
all 8203
imp 8204 89
imp 8205 1306
= 2176 442
imp 8207 89
all 8208
imp 8209 89
= 6761 761
imp 1541 7044
imp 8212 89
imp 8213 89
imp 8211 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8210 8228
imp 8229 89
imp 8206 8230
imp 8231 89
imp 8205 191
imp 1541 6800
imp 8234 89
imp 8235 89
imp 8211 8236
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
imp 8247 89
all 8248
imp 8249 89
imp 8210 8250
imp 8251 89
imp 8233 8252
imp 8253 89
imp 8254 104
imp 8232 8255
all 8256
= 2371 112
imp 8258 89
all 8259
imp 8260 89
imp 8261 1306
= 113 586
imp 8263 89
all 8264
imp 8265 89
= 1312 794
imp 4362 1381
imp 8268 89
imp 8269 89
imp 8267 8270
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
imp 8281 89
all 8282
imp 8283 89
imp 8266 8284
imp 8285 89
imp 8262 8286
imp 8287 89
imp 8261 191
imp 4362 1406
imp 8290 89
imp 8291 89
imp 8267 8292
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 89
all 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8266 8306
imp 8307 89
imp 8289 8308
imp 8309 89
imp 8310 104
imp 8288 8311
all 8312
all 8313
spec 1432 17 2370
spec 8314 17 8315
spec 8257 5 8316
spec 8201 51 8317
= 7 127
imp 8319 89
all 8320
imp 8321 89
imp 8322 3199
= 1505 127
imp 1774 6936
imp 8325 89
imp 8326 89
imp 8324 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
imp 706 8341
imp 8342 89
imp 8323 8343
imp 8344 89
subst 8345 112 17 2370 2370
mp 8146 8318 8346
spec 2034 17 2370
mp 8124 8347 8348
subst 2948 5 51 8349 3085
= 309 51
imp 1926 191
imp 1860 8352
imp 6745 191
imp 6718 8354
all 8355
spec 1300 112 2370
spec 8356 168 8357
spec 8353 1 8358
= 7 632
imp 8360 89
all 8361
imp 8362 89
subst 6009 112 17 2370 6219
spec 92 168 2370
subst 8363 17 112 8364 8365
mp 2039 8359 8366
mp 2105 8367 2370
subst 2377 1 0 8368 2679
add0 51
law 8370
subst 8351 0 1 8369 8371
subst 8090 51 5 8350 8372
refl 8
law 8374
subst 8089 8 51 8373 8375
imp 8363 1747
= 1866 127
imp 1902 1804
imp 8379 89
imp 8380 89
imp 1774 8381
imp 8382 89
imp 8383 89
imp 8378 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
imp 7485 8398
imp 8399 89
imp 8377 8400
imp 8401 89
= 376 193
refl 168
law 8404
subst 8403 17 112 8364 8405
spec 2034 168 2370
subst 8402 168 376 8406 8407
subst 8088 51 8 8376 8408
mp 2164 2370 8409
intro 8410
mp 7477 8066 8411
intro 8412
dne 8413
mp 2164 2370 8414
intro 8415
= 13 0
imp 1589 191
imp 1499 8418
spec 8356 17 8357
spec 8419 5 8420
mp 1305 8421 2370
mp 1402 8422 2370
subst 2948 5 0 8423 3085
= 2 0
= 113 376
imp 8426 89
all 8427
imp 8428 89
imp 706 7493
imp 1499 8430
= 2371 5
imp 8432 89
all 8433
imp 8434 89
imp 108 8435
imp 6718 8436
all 8437
spec 125 376 2370
spec 8438 17 8439
spec 8431 168 8440
mp 1305 8441 2370
spec 102 17 2370
mp 8429 8442 8443
mp 2039 8359 8444
mp 2105 8445 2370
subst 2377 1 0 8446 2679
add0 0
law 8448
subst 8425 0 1 8447 8449
subst 8417 0 5 8424 8450
subst 8089 8 0 8451 8375
= 1928 5
imp 8453 89
all 8454
imp 8455 89
imp 8456 1599
= 8 634
imp 8458 89
all 8459
imp 8460 89
= 1601 1222
imp 1969 1669
imp 8463 89
imp 8464 89
imp 8462 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8461 8479
imp 8480 89
imp 8457 8481
imp 8482 89
imp 8456 8483
spec 1692 376 2370
spec 8484 168 8485
= 1928 6
imp 8487 89
all 8488
imp 8489 89
imp 7493 8490
spec 175 376 2370
spec 8491 17 8492
mp 1305 8493 2370
mp 2110 8486 8494
subst 8088 0 8 8452 8495
mp 2164 2370 8496
intro 8497
mp 7475 8416 8498
intro 8499
dne 8500
intro 8501
intro 8502
gen 8503
gen 8504
gen 8505
gen 8506
mp 2170 7474 8507
intro 8508
= 169 17
imp 8510 89
all 8511
imp 8512 89
imp 8513 1747
= 25 17
imp 8515 89
all 8516
imp 8517 89
= 1177 442
imp 1249 1804
imp 8520 89
imp 8521 89
imp 1626 8522
imp 8523 89
imp 8524 89
imp 8519 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8518 8539
imp 8540 89
imp 8514 8541
imp 8542 89
* 52 51
= 8544 1
+ 5 0
= 8546 5
+ 17 0
= 8548 17
= 1799 5
imp 8550 8124
imp 913 8551
imp 1009 8552
imp 1009 8553
imp 8549 8554
+ 112 0
= 8556 112
imp 8150 1747
imp 1565 1804
imp 8559 89
imp 8560 89
imp 1348 8561
imp 8562 89
imp 8563 89
imp 8156 8564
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
imp 8155 8578
imp 8579 89
imp 8558 8580
imp 8581 89
imp 1800 8582
imp 913 8583
imp 1495 8584
imp 2214 8585
imp 8557 8586
all 8587
+ 127 0
= 8589 127
imp 8205 1747
imp 2401 1804
imp 8592 89
imp 8593 89
imp 1541 8594
imp 8595 89
imp 8596 89
imp 8211 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8210 8611
imp 8612 89
imp 8591 8613
imp 8614 89
imp 1800 8615
imp 913 8616
imp 1660 8617
imp 1774 8618
imp 8590 8619
all 8620
all 8621
= 2371 586
imp 8623 89
all 8624
imp 8625 89
imp 8626 1747
= 1030 586
imp 8628 89
all 8629
imp 8630 89
= 1035 794
imp 1112 1804
imp 8633 89
imp 8634 89
imp 4362 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8631 8652
imp 8653 89
imp 8627 8654
imp 8655 89
imp 1800 8656
imp 1146 8657
imp 1249 8658
imp 1626 8659
imp 8519 8660
all 8661
all 8662
all 8663
= 1023 593
imp 8665 89
all 8666
imp 8667 89
imp 8668 1028
= 2221 593
imp 8670 89
all 8671
imp 8672 89
= 2226 1036
imp 2287 1152
imp 8675 89
imp 8676 89
imp 1075 8677
imp 8678 89
imp 8679 89
imp 8674 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8673 8694
imp 8695 89
imp 8669 8696
imp 8697 89
imp 1251 8698
imp 1146 8699
imp 1372 8700
imp 1214 8701
imp 8100 8702
all 8703
all 8704
all 8705
all 8706
= 2215 586
imp 8708 89
all 8709
imp 8710 89
imp 8711 1028
= 1035 1179
imp 2263 1155
imp 8714 89
imp 8715 89
imp 8713 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 2850 8730
imp 8731 89
imp 8712 8732
imp 8733 89
imp 1251 8734
imp 1146 8735
imp 1249 8736
imp 1348 8737
imp 6593 8738
all 8739
all 8740
all 8741
all 8742
all 8743
spec 1741 5 2370
spec 8744 5 8745
spec 8707 51 8746
spec 8664 0 8747
spec 8622 1 8748
spec 8588 1 8749
spec 8555 51 8750
add0 5
law 8752
mp 8547 8751 8753
mp 843 8754 2370
mp 843 8755 2370
mp 308 8756 2370
* 5 51
* 8758 51
= 8759 1
spec 53 1 2370
= 8759 52
refl 8544
law 8763
subst 8762 52 1 8761 8764
subst 8760 52 1 8761 8765
mp 8545 8757 8766
mp 8543 2370 8767
intro 8768
gen 8769
mp 887 3135 8770
intro 8771
dne 8772
gen 8773
mp 2035 8509 8774
intro 8775
imp 7642 6855
imp 7100 6867
imp 8778 89
imp 8779 89
imp 6797 8780
imp 8781 89
imp 8782 89
imp 7649 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 7648 8797
imp 8798 89
imp 8777 8799
imp 8800 89
= 5544 0
imp 7768 8802
* 59 5655
= 8804 17
imp 8805 89
imp 1146 8806
imp 8807 89
imp 8808 89
imp 7740 8809
imp 8810 89
imp 8811 89
imp 7171 8812
imp 8813 89
imp 8814 89
imp 7774 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 7773 8829
imp 8830 89
imp 8803 8831
imp 8832 89
imp 7888 6470
* 59 5747
= 8835 17
imp 8836 89
imp 1146 8837
imp 8838 89
imp 8839 89
imp 7860 8840
imp 8841 89
imp 8842 89
imp 7307 8843
imp 8844 89
imp 8845 89
imp 7894 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 7893 8860
imp 8861 89
imp 8834 8862
imp 8863 89
* 634 1
* 1120 8865
* 8866 1601
* 1022 17
= 8867 8868
* 1222 112
s 8870
+ 8871 1
= 8872 7381
imp 8873 89
all 8874
imp 8875 89
+ 7386 8870
= 17 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
imp 8884 89
imp 7379 8885
imp 8886 89
imp 8887 89
imp 254 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
all 8894
imp 8895 89
* 1187 127
s 8897
+ 8898 1
= 8899 2056
imp 8900 89
all 8901
imp 8902 89
+ 2061 8897
= 17 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8903 8909
imp 8910 89
imp 8911 89
imp 2053 8912
imp 8913 89
imp 8914 89
imp 254 8915
imp 8916 89
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
* 1321 442
s 8924
+ 8925 1
= 8926 1877
imp 8927 89
all 8928
imp 8929 89
+ 1882 8924
= 17 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8930 8936
imp 8937 89
imp 8938 89
imp 1874 8939
imp 8940 89
imp 8941 89
imp 254 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
+ 844 634
= 8951 1022
+ 1022 844
= 8953 1222
* 1514 586
s 8955
+ 8956 1
= 8957 1944
imp 8958 89
all 8959
imp 8960 89
+ 1949 8955
= 17 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
imp 8969 89
imp 1941 8970
imp 8971 89
imp 8972 89
imp 254 8973
imp 8974 89
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
= 736 2056
imp 8982 89
all 8983
imp 8984 89
+ 2061 112
= 17 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
imp 8993 89
imp 2053 8994
imp 8995 89
imp 8996 89
imp 254 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
* 8868 1
* 9006 1970
= 9007 8870
= 7978 1222
imp 9009 89
all 9010
imp 9011 89
= 1970 0
imp 9012 9013
= 2215 1187
imp 9015 89
all 9016
imp 9017 89
+ 1514 112
= 9019 1085
= 633 7282
imp 9021 89
all 9022
imp 9023 89
+ 7287 127
= 17 9025
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 9024 9030
imp 9031 89
imp 9032 89
imp 7279 9033
imp 9034 89
imp 9035 89
imp 254 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
* 59 5842
= 9045 17
imp 9046 89
imp 1146 9047
imp 9048 89
imp 9049 89
imp 9044 9050
imp 9051 89
imp 9052 89
imp 8023 9053
imp 9054 89
imp 9055 89
imp 9020 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 9018 9070
imp 9071 89
imp 9014 9072
imp 9073 89
imp 9008 9074
imp 9005 9075
imp 8950 9076
imp 8981 9077
imp 8954 9078
+ 1222 1022
= 9080 1187
* 1085 593
s 9082
+ 9083 1
= 9084 6772
imp 9085 89
all 9086
imp 9087 89
+ 6777 9082
= 17 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9088 9094
imp 9095 89
imp 9096 89
imp 6769 9097
imp 9098 89
imp 9099 89
imp 254 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
= 736 1877
imp 9109 89
all 9110
imp 9111 89
+ 1882 112
= 17 9113
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 9112 9118
imp 9119 89
imp 9120 89
imp 1874 9121
imp 9122 89
imp 9123 89
imp 254 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
= 6862 8897
+ 1875 1
= 9134 1187
imp 9135 89
all 9136
imp 9137 89
= 5618 0
imp 9138 9139
= 2489 1321
imp 9141 89
all 9142
imp 9143 89
+ 1085 112
= 9145 1048
= 169 3674
imp 9147 89
all 9148
imp 9149 89
imp 9150 293
all 9151
all 9152
s 2534
* 9154 5
s 9155
= 1046 9156
imp 9157 89
all 9158
imp 9159 89
* 1 9156
+ 9161 442
= 17 9162
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 9160 9167
imp 9168 89
imp 9169 89
imp 9153 9170
imp 9171 89
imp 9172 89
imp 254 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
= 633 7998
imp 9182 89
all 9183
imp 9184 89
+ 8003 127
= 17 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
imp 9193 89
imp 7995 9194
imp 9195 89
imp 9196 89
imp 254 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
+ 1036 794
* 59 9206
= 9207 17
imp 9208 89
imp 1146 9209
imp 9210 89
imp 9211 89
imp 9205 9212
imp 9213 89
imp 9214 89
imp 9181 9215
imp 9216 89
imp 9217 89
imp 9146 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9144 9232
imp 9233 89
imp 9140 9234
imp 9235 89
imp 9133 9236
imp 9132 9237
imp 7100 9238
imp 9108 9239
imp 9081 9240
all 9241
+ 1187 1222
= 9243 1321
= 736 1944
imp 9245 89
all 9246
imp 9247 89
+ 1949 112
= 17 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9248 9254
imp 9255 89
imp 9256 89
imp 1941 9257
imp 9258 89
imp 9259 89
imp 254 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
+ 1942 1
= 9269 1321
imp 9270 89
all 9271
imp 9272 89
= 5655 0
imp 9273 9274
= 2603 1514
imp 9276 89
all 9277
imp 9278 89
+ 1048 112
= 9280 2236
= 169 3308
imp 9282 89
all 9283
imp 9284 89
imp 9285 293
all 9286
all 9287
s 3015
* 9289 5
s 9290
= 1046 9291
imp 9292 89
all 9293
imp 9294 89
* 1 9291
+ 9296 442
= 17 9297
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
imp 9295 9302
imp 9303 89
imp 9304 89
imp 9288 9305
imp 9306 89
imp 9307 89
imp 254 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
= 633 9156
imp 9317 89
all 9318
imp 9319 89
+ 9161 127
= 17 9321
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 9320 9326
imp 9327 89
imp 9328 89
imp 9153 9329
imp 9330 89
imp 9331 89
imp 254 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
+ 1179 1036
* 59 9341
= 9342 17
imp 9343 89
imp 1146 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
imp 9349 89
imp 9316 9350
imp 9351 89
imp 9352 89
imp 9281 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9279 9367
imp 9368 89
imp 9275 9369
imp 9370 89
imp 8805 9371
imp 9268 9372
imp 7740 9373
imp 7171 9374
imp 9244 9375
all 9376
all 9377
+ 6770 1
= 9379 1514
imp 9380 89
all 9381
imp 9382 89
= 5747 0
imp 9383 9384
= 5781 1085
imp 9386 89
all 9387
imp 9388 89
+ 2236 112
= 9390 2422
= 169 3345
imp 9392 89
all 9393
imp 9394 89
imp 9395 293
all 9396
all 9397
s 3674
* 9399 5
s 9400
= 1046 9401
imp 9402 89
all 9403
imp 9404 89
* 1 9401
+ 9406 442
= 17 9407
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 9405 9412
imp 9413 89
imp 9414 89
imp 9398 9415
imp 9416 89
imp 9417 89
imp 254 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
= 633 9291
imp 9427 89
all 9428
imp 9429 89
+ 9296 127
= 17 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9430 9436
imp 9437 89
imp 9438 89
imp 9288 9439
imp 9440 89
imp 9441 89
imp 254 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
+ 1084 1179
* 59 9451
= 9452 17
imp 9453 89
imp 1146 9454
imp 9455 89
imp 9456 89
imp 9450 9457
imp 9458 89
imp 9459 89
imp 9426 9460
imp 9461 89
imp 9462 89
imp 9391 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9389 9477
imp 9478 89
imp 9385 9479
imp 9480 89
imp 8836 9481
imp 1146 9482
imp 7860 9483
imp 7307 9484
imp 7894 9485
all 9486
all 9487
all 9488
+ 7144 1
= 9490 1085
imp 9491 89
all 9492
imp 9493 89
imp 9494 1028
= 4755 1048
imp 9496 89
all 9497
imp 9498 89
+ 2422 112
= 9500 2534
= 169 3536
imp 9502 89
all 9503
imp 9504 89
imp 9505 293
all 9506
all 9507
s 3308
* 9509 5
s 9510
= 1046 9511
imp 9512 89
all 9513
imp 9514 89
* 1 9511
+ 9516 442
= 17 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9515 9522
imp 9523 89
imp 9524 89
imp 9508 9525
imp 9526 89
imp 9527 89
imp 254 9528
imp 9529 89
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
all 9534
imp 9535 89
= 633 9401
imp 9537 89
all 9538
imp 9539 89
+ 9406 127
= 17 9541
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9540 9546
imp 9547 89
imp 9548 89
imp 9398 9549
imp 9550 89
imp 9551 89
imp 254 9552
imp 9553 89
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 1152
imp 9561 89
imp 9562 89
imp 9536 9563
imp 9564 89
imp 9565 89
imp 9501 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9499 9580
imp 9581 89
imp 9495 9582
imp 9583 89
imp 1251 9584
imp 1146 9585
imp 9044 9586
imp 8023 9587
imp 9020 9588
all 9589
all 9590
all 9591
all 9592
= 1177 1048
+ 7280 1
= 9595 586
imp 9596 89
all 9597
imp 9598 89
imp 9599 1028
= 1030 2236
imp 9601 89
all 9602
imp 9603 89
= 1035 3015
= 169 3747
imp 9606 89
all 9607
imp 9608 89
imp 9609 293
all 9610
all 9611
s 3345
* 9613 5
s 9614
= 1046 9615
imp 9616 89
all 9617
imp 9618 89
* 1 9615
+ 9620 442
= 17 9621
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 9619 9626
imp 9627 89
imp 9628 89
imp 9612 9629
imp 9630 89
imp 9631 89
imp 254 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 1155
imp 9641 89
imp 9642 89
imp 9605 9643
imp 9644 89
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9604 9657
imp 9658 89
imp 9600 9659
imp 9660 89
imp 1251 9661
imp 1146 9662
imp 1249 9663
imp 9181 9664
imp 9594 9665
all 9666
all 9667
all 9668
all 9669
all 9670
spec 1741 1022 2370
spec 9671 844 9672
spec 9593 1601 9673
spec 9489 634 9674
spec 9378 8868 9675
spec 9242 1120 9676
spec 9079 8865 9677
= 8953 1
+ 844 442
s 9680
+ 1022 586
s 9682
= 9683 193
refl 9681
law 9685
subst 9684 9680 593 2370 9686
+ 442 586
+ 51 9688
+ 51 9689
= 1 9683
= 9683 1
+ 9689 51
+ 586 593
+ 51 9694
+ 9695 51
= 9696 1
+ 9688 51
+ 51 9698
+ 9694 51
+ 51 9700
= 9701 309
= 9700 1
+ 51 586
+ 442 9704
+ 586 309
+ 51 1030
= 9706 9707
+ 593 8
+ 5 2221
= 9709 9710
all 9711
spec 34 442 2370
spec 9712 51 9713
spec 9708 586 9714
+ 586 51
+ 442 9716
+ 593 51
+ 586 9718
= 9719 1030
+ 1 593
= 2221 9721
spec 15 586 2370
spec 9722 51 9723
refl 9717
law 9725
subst 9720 9716 9704 9724 9726
+ 9694 1
+ 586 2221
= 9728 9729
+ 2775 1
= 9731 9709
all 9732
spec 23 442 2370
spec 9733 586 9734
spec 9730 51 9735
subst 9703 9717 9705 9727 9736
subst 9703 9705 9689 9715 9737
refl 9699
law 9739
subst 9702 9698 9689 9738 9740
+ 9695 1
+ 51 9728
= 9742 9743
+ 51 5
+ 9745 1
+ 51 8
= 9746 9747
all 9748
spec 23 51 2370
spec 9749 9688 9750
spec 9744 51 9751
subst 9697 9699 9690 9741 9752
s 9689
= 1 9696
+ 9689 0
s 9756
+ 9695 0
s 9758
= 9759 193
add0 9689
law 9761
refl 9757
law 9763
subst 9760 9756 9689 9762 9764
addS 9689 0
law 9766
subst 9697 9757 9754 9765 9767
refl 9693
law 9769
subst 9755 9693 9754 9768 9770
= 9682 1
+ 9704 442
+ 51 593
+ 9774 586
= 9775 1
+ 51 5618
+ 51 5655
= 9778 309
spec 9722 442 9723
refl 9777
law 9781
subst 9779 5618 9688 9780 9782
+ 9774 1
+ 51 2221
= 9784 9785
spec 9749 586 9750
spec 9786 442 9787
subst 9776 9777 9689 9783 9788
+ 1 586
= 9682 9790
= 1022 1
= 1 9718
= 9718 1
+ 586 0
s 9795
+ 593 0
s 9797
= 9798 193
add0 586
law 9800
refl 9796
law 9802
subst 9799 9795 586 9801 9803
addS 586 0
law 9805
subst 9794 9796 844 9804 9806
refl 9716
law 9808
subst 9793 9716 844 9807 9809
subst 9792 9716 9704 9724 9810
refl 9680
law 9812
subst 9791 844 9704 9811 9813
subst 9772 9773 9689 9789 9814
subst 9684 9680 9689 9815 9686
subst 9692 9754 9693 9771 9816
subst 9692 9693 9690 9753 9817
subst 9691 9681 9690 9818 9686
+ 51 442
+ 9704 9820
+ 9774 9704
= 9822 1
+ 586 9820
+ 51 9824
+ 593 9704
+ 51 9826
= 9827 309
= 9826 1
+ 593 309
= 9830 9785
+ 761 8
+ 5 2840
= 9832 9833
all 9834
spec 34 586 2370
spec 9835 51 9836
spec 9831 442 9837
subst 9829 9777 9689 9783 9838
refl 9825
law 9840
subst 9828 9824 9689 9839 9841
spec 9786 9820 9787
subst 9823 9825 9690 9842 9843
+ 9704 634
+ 9774 844
= 9846 9784
= 844 1
+ 442 51
= 1030 9790
spec 15 442 2370
spec 9850 51 9851
= 1 9716
= 9716 1
+ 442 0
s 9855
= 9796 193
add0 442
law 9858
refl 9856
law 9860
subst 9857 9855 442 9859 9861
addS 442 0
law 9863
subst 9854 9856 634 9862 9864
refl 9849
law 9866
subst 9853 9849 634 9865 9867
subst 9848 9849 9820 9852 9868
refl 9845
law 9870
subst 9847 634 9820 9869 9871
+ 1 844
= 8953 9873
refl 8951
law 9875
subst 9874 844 9704 9811 9876
subst 9679 9845 9821 9872 9877
subst 9679 9821 9690 9844 9878
subst 9679 9690 9681 9819 9879
subst 9679 9681 1022 9687 9880
mp 8952 9678 9881
* 1514 112
s 9883
+ 9884 1
= 9885 1944
imp 9886 89
all 9887
imp 9888 89
+ 1949 9883
= 17 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
imp 9897 89
imp 1941 9898
imp 9899 89
imp 9900 89
imp 254 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 5867 9909
spec 884 593 2370
spec 9910 17 9911
mp 1348 9912 2370
mp 8950 9882 9913
* 1321 112
s 9915
+ 9916 1
= 9917 1877
imp 9918 89
all 9919
imp 9920 89
+ 1882 9915
= 17 9922
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
imp 9921 9927
imp 9928 89
imp 9929 89
imp 1874 9930
imp 9931 89
imp 9932 89
imp 254 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 3161 9941
spec 884 586 2370
spec 9942 5 9943
mp 1372 9944 2370
mp 8923 9914 9945
* 1187 112
s 9947
+ 9948 1
= 9949 2056
imp 9950 89
all 9951
imp 9952 89
+ 2061 9947
= 17 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
imp 9953 9959
imp 9960 89
imp 9961 89
imp 2053 9962
imp 9963 89
imp 9964 89
imp 254 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
imp 5704 9973
spec 884 442 2370
spec 9974 1 9975
mp 2348 9976 2370
mp 8896 9946 9977
* 8868 1120
* 9979 1970
= 9980 1
* 5 8865
* 9982 127
* 844 9983
* 1120 1
* 9985 112
* 634 9986
+ 9984 9987
* 17 1120
* 9989 442
* 1022 9990
* 8868 5
* 9992 127
* 844 9993
+ 9991 9994
= 9995 1
* 844 17
* 634 17
+ 9997 9998
* 1022 112
* 844 112
+ 10000 10001
* 193 112
= 10002 10003
= 1 761
= 1 9682
subst 10006 9680 593 2370 9813
refl 593
law 10008
subst 10005 593 9680 10007 10009
= 10002 1
+ 6006 3272
+ 17 10012
+ 17 10013
* 9681 17
* 9683 112
= 1 10016
= 10016 1
* 9690 17
+ 51 9695
* 10020 112
= 10021 1
* 51 17
* 9689 17
+ 10023 10024
* 51 112
* 9695 112
+ 10026 10027
= 10028 1
+ 17 10024
+ 112 10027
= 10031 113
= 10027 1
* 9688 17
+ 10023 10034
* 9694 112
+ 10026 10036
= 10037 1
+ 17 10034
+ 112 10036
= 10040 113
= 10036 1
* 586 17
+ 6281 10043
+ 5393 5419
= 10045 1
+ 6006 10043
+ 5384 5419
+ 5384 1
= 10048 10049
spec 5398 17 5399
refl 10047
law 10052
subst 10050 10043 3272 10051 10053
+ 1 5419
= 10045 10055
spec 3279 17 3280
refl 10044
law 10058
subst 10056 6281 6006 10057 10059
subst 10046 10047 10012 10054 10060
* 9694 1
+ 3262 5388
= 10062 10063
* 2775 1
+ 5388 59
= 10065 10066
all 10067
spec 80 442 2370
spec 10068 586 10069
spec 10064 17 10070
subst 10042 10044 10012 10061 10071
refl 10039
law 10073
subst 10041 10034 10012 10072 10074
+ 1 10036
= 10037 10076
spec 56 17 2370
refl 10035
law 10079
subst 10077 10023 17 10078 10080
subst 10038 10039 10013 10075 10081
* 9695 1
+ 55 10062
= 10083 10084
* 9745 1
+ 55 59
= 10086 10087
all 10088
spec 80 51 2370
spec 10089 9688 10090
spec 10085 17 10091
subst 10033 10035 10013 10082 10092
refl 10030
law 10094
subst 10032 10024 10013 10093 10095
+ 1 10027
= 10028 10097
refl 10025
law 10099
subst 10098 10023 17 10078 10100
subst 10029 10030 10014 10096 10101
* 10020 1
+ 55 10083
= 10103 10104
spec 10089 9689 10090
spec 10105 17 10106
subst 10022 10025 10014 10102 10107
* 1 112
= 10016 10109
refl 10015
law 10111
subst 10110 9681 9690 9818 10112
subst 10018 10019 10014 10108 10113
subst 10017 10015 10014 10114 10112
+ 17 3272
+ 17 6006
+ 10116 10117
+ 112 3266
+ 112 5384
+ 10119 10120
= 10121 1
+ 3272 10117
+ 17 10123
+ 3266 10120
+ 112 10125
= 10126 113
= 10125 1
+ 3272 6006
+ 17 10129
+ 3266 5384
+ 112 10131
= 10132 113
+ 3266 1
+ 1 3266
= 10134 10135
spec 15 3272 2370
spec 10136 6006 10137
refl 10130
law 10139
subst 10133 10129 10012 10138 10140
+ 3266 113
+ 112 10134
= 10142 10143
+ 3269 8
+ 3269 1
+ 5 10146
= 10145 10147
all 10148
spec 34 3272 2370
spec 10149 17 10150
spec 10144 6006 10151
subst 10128 10130 10013 10141 10152
refl 10124
law 10154
subst 10127 10123 10013 10153 10155
+ 10119 1
= 10157 10143
+ 127 5
+ 10159 1
+ 127 8
= 10160 10161
all 10162
spec 23 17 2370
spec 10163 3272 10164
spec 10158 10117 10165
subst 10122 10124 10014 10156 10166
+ 10116 9998
+ 10119 10001
= 10169 10157
= 10001 1
* 9820 17
* 9704 112
= 10173 1
+ 10023 6281
+ 10026 5393
= 10176 1
+ 17 6281
+ 112 5393
= 10179 113
refl 10178
law 10181
subst 10180 6281 6006 10057 10182
+ 1 5393
= 10176 10184
refl 10175
law 10186
subst 10185 10023 17 10078 10187
subst 10177 10178 10117 10183 10188
* 9704 1
+ 55 3262
= 10190 10191
spec 10089 442 10090
spec 10192 17 10193
subst 10174 10175 10117 10189 10194
= 10001 10109
refl 9998
law 10197
subst 10196 634 9820 9869 10198
subst 10171 10172 10117 10195 10199
refl 10168
law 10201
subst 10170 9998 10117 10200 10202
+ 1 10001
= 10002 10204
= 10000 1
* 9704 17
* 9774 112
= 10208 1
+ 10023 10043
+ 10026 5419
= 10211 1
+ 17 10043
+ 112 5419
= 10214 113
refl 10213
law 10216
subst 10215 10043 3272 10051 10217
= 10211 10055
refl 10210
law 10220
subst 10219 10023 17 10078 10221
subst 10212 10213 10116 10218 10222
* 9774 1
+ 55 5388
= 10224 10225
spec 10089 586 10090
spec 10226 17 10227
subst 10209 10210 10116 10223 10228
= 10000 10109
refl 9997
law 10231
subst 10230 844 9704 9811 10232
subst 10206 10207 10116 10229 10233
refl 9999
law 10235
subst 10205 9997 10116 10234 10236
subst 10011 10168 10118 10203 10237
subst 10011 10118 10014 10167 10238
subst 10011 10014 10015 10115 10239
subst 10004 9680 593 10010 10240
* 1022 1
+ 10242 9994
= 10243 10002
= 1 9990
+ 586 634
= 10246 593
imp 2219 1028
imp 2263 8677
imp 10249 89
imp 10250 89
imp 2227 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 2225 10265
imp 10266 89
imp 10248 10267
imp 10268 89
imp 5623 3462
* 59 794
= 10271 17
imp 10272 89
imp 1146 10273
imp 10274 89
imp 10275 89
imp 4866 10276
imp 10277 89
imp 10278 89
imp 2525 10279
imp 10280 89
imp 10281 89
imp 5630 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
imp 5628 10296
imp 10297 89
imp 10270 10298
imp 10299 89
+ 593 844
= 10301 761
* 70 442
= 10303 112
imp 9005 10304
imp 1348 10305
imp 5680 10306
imp 10302 10307
imp 10300 10308
imp 5715 3638
* 59 1036
= 10311 17
imp 10312 89
imp 1146 10313
imp 10314 89
imp 10315 89
imp 2449 10316
imp 10317 89
imp 10318 89
imp 2637 10319
imp 10320 89
imp 10321 89
imp 5046 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
imp 4821 10336
imp 10337 89
imp 10310 10338
imp 10339 89
+ 761 1022
= 10341 794
= 5717 127
imp 9132 10343
imp 2401 10344
imp 5772 10345
imp 10342 10346
imp 10340 10347
all 10348
imp 5785 3849
* 59 1179
= 10351 17
imp 10352 89
imp 1146 10353
imp 10354 89
imp 10355 89
imp 2561 10356
imp 10357 89
imp 10358 89
imp 5811 10359
imp 10360 89
imp 10361 89
imp 5787 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 4831 10376
imp 10377 89
imp 10350 10378
imp 10379 89
+ 794 1222
= 10381 1036
imp 9268 5813
imp 1112 10383
imp 1075 10384
imp 10382 10385
imp 10380 10386
all 10387
all 10388
imp 4759 5213
* 59 1084
= 10391 17
imp 10392 89
imp 1146 10393
imp 10394 89
imp 10395 89
imp 3042 10396
imp 10397 89
imp 10398 89
imp 4785 10399
imp 10400 89
imp 10401 89
imp 4761 10402
imp 10403 89
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 3445 10416
imp 10417 89
imp 10390 10418
imp 10419 89
imp 1146 1148
imp 2287 10421
imp 2263 10422
imp 2227 10423
imp 10420 10424
all 10425
all 10426
all 10427
spec 5941 127 5983
spec 10428 634 10429
spec 10389 17 10430
spec 10349 5 10431
spec 10309 8865 10432
mp 10269 10433 2370
= 10301 1
subst 10006 9680 9689 9815 9813
= 10301 2221
refl 10246
law 10438
subst 10437 634 9820 9869 10439
subst 10435 9824 9689 9839 10440
subst 10435 9689 9680 10436 10441
subst 10435 9680 593 2370 10442
mp 10247 10434 10443
mp 1348 10444 2370
mp 1372 10445 2370
mp 8896 10446 9977
refl 9983
law 10448
subst 10245 9983 17 10447 10449
* 844 1
+ 10000 10451
= 10452 10002
= 1 9993
= 9680 593
imp 7833 2186
imp 7860 5817
imp 10457 89
imp 10458 89
imp 2263 10459
imp 10460 89
imp 10461 89
imp 7836 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 2488 10476
imp 10477 89
imp 10456 10478
imp 10479 89
= 2489 1222
imp 10481 89
all 10482
imp 10483 89
imp 10484 1028
= 9019 1084
imp 9044 1152
imp 10487 89
imp 10488 89
imp 2525 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 2405 10506
imp 10507 89
imp 10485 10508
imp 10509 89
= 9682 761
* 9006 127
= 10512 112
imp 5704 10513
imp 8950 10514
imp 5680 10515
imp 10511 10516
imp 10510 10517
= 2603 1187
imp 10519 89
all 10520
imp 10521 89
imp 10522 3462
= 9145 1047
imp 9205 10276
imp 10525 89
imp 10526 89
imp 2637 10527
imp 10528 89
imp 10529 89
imp 10524 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 2493 10544
imp 10545 89
imp 10523 10546
imp 10547 89
+ 1222 593
= 10549 794
= 1373 127
imp 3161 10551
imp 7100 10552
imp 5772 10553
imp 10550 10554
imp 10548 10555
all 10556
= 5781 1321
imp 10558 89
all 10559
imp 10560 89
imp 10561 3638
= 2603 1179
imp 10563 89
all 10564
imp 10565 89
= 9280 1076
imp 9340 10316
imp 10568 89
imp 10569 89
imp 5811 10570
imp 10571 89
imp 10572 89
imp 10567 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10566 10587
imp 10588 89
imp 10562 10589
imp 10590 89
+ 1187 761
= 10592 1036
imp 5867 5718
imp 7740 10594
imp 1075 10595
imp 10593 10596
imp 10591 10597
all 10598
all 10599
= 4755 1514
imp 10601 89
all 10602
imp 10603 89
imp 10604 3849
= 5781 1084
imp 10606 89
all 10607
imp 10608 89
= 9390 1038
imp 9450 10356
imp 10611 89
imp 10612 89
imp 4785 10613
imp 10614 89
imp 10615 89
imp 10610 10616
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
imp 10609 10630
imp 10631 89
imp 10605 10632
imp 10633 89
imp 1146 5813
imp 7860 10635
imp 2263 10636
imp 7836 10637
imp 10634 10638
all 10639
all 10640
all 10641
= 3287 1085
imp 10643 89
all 10644
imp 10645 89
imp 10646 1028
= 4755 1047
imp 10648 89
all 10649
imp 10650 89
= 9500 2228
imp 3335 9563
imp 10653 89
imp 10654 89
imp 10652 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 10651 10669
imp 10670 89
imp 10647 10671
imp 10672 89
imp 9044 1252
imp 2525 10674
imp 10486 10675
imp 10673 10676
all 10677
all 10678
all 10679
all 10680
spec 5981 844 5982
spec 10681 112 10682
spec 10642 442 10683
spec 10600 17 10684
spec 10557 1120 10685
spec 10518 1 10686
mp 10480 10687 2370
mp 10455 10688 2370
mp 1348 10689 2370
mp 8923 10690 9945
mp 2348 10691 2370
refl 9986
law 10693
subst 10454 9986 17 10692 10694
subst 10453 17 9986 10695 10236
subst 10244 17 9983 10450 10696
subst 9996 9999 8868 10241 10697
* 5 112
* 1 10699
* 5 3275
* 1 10701
* 442 586
* 112 10703
* 5 10704
* 1 10705
* 5 5384
* 1 10707
* 127 442
* 5 10709
* 1 10710
* 127 10703
* 5 10712
* 1 10713
* 5 3285
* 1 10715
+ 10714 10716
+ 10711 10717
+ 6223 10718
+ 10708 10719
+ 10706 10720
+ 10702 10721
+ 10700 10722
= 1 9995
+ 10706 10708
+ 10702 10725
+ 10700 10726
+ 10719 10727
* 5 6006
* 17 10703
* 5 10730
* 442 5348
* 17 10732
* 5 10733
* 442 593
* 17 10735
* 5 10736
+ 10734 10737
+ 10731 10738
+ 10729 10739
* 17 127
* 5 10741
* 17 3285
* 5 10743
* 127 5348
* 17 10745
* 5 10746
* 17 5386
* 5 10748
+ 10747 10749
+ 10744 10750
+ 10742 10751
+ 10740 10752
= 10753 1
+ 10708 10718
+ 10706 10755
+ 10702 10756
+ 10700 10757
+ 6223 10758
+ 10749 10739
+ 10747 10760
+ 10744 10761
+ 10742 10762
+ 10729 10763
= 10764 1
+ 6223 10757
+ 10700 10766
+ 10729 10762
+ 10742 10768
+ 10742 1
= 10769 10770
= 10768 1
+ 6223 10756
+ 10702 10773
+ 10729 10761
+ 10744 10775
+ 10744 1
= 10776 10777
= 10775 1
+ 6223 10755
+ 10706 10780
+ 10729 10760
+ 10747 10782
+ 10747 1
= 10783 10784
+ 10749 1
+ 10729 10786
+ 10729 1
+ 10749 10788
= 10787 10789
* 17 5384
+ 10791 8
+ 10791 1
+ 5 10793
= 10792 10794
all 10795
spec 34 6223 2370
spec 10796 10708 10797
spec 10790 10718 10798
refl 10781
law 10800
subst 10785 10780 10720 10799 10801
+ 10729 10784
+ 10747 10788
= 10803 10804
spec 10796 10706 10797
spec 10805 10755 10806
subst 10779 10781 10721 10802 10807
refl 10774
law 10809
subst 10778 10773 10721 10808 10810
+ 10729 10777
+ 10744 10788
= 10812 10813
spec 10796 10702 10797
spec 10814 10756 10815
subst 10772 10774 10722 10811 10816
refl 10767
law 10818
subst 10771 10766 10722 10817 10819
+ 10729 10770
+ 10742 10788
= 10821 10822
spec 10796 10700 10797
spec 10823 10757 10824
subst 10765 10767 10723 10820 10825
+ 10718 10727
+ 6223 10827
+ 10739 10752
+ 10729 10829
= 10830 10788
= 10829 1
+ 10708 10717
+ 10706 10833
+ 10702 10834
+ 10700 10835
+ 10711 10836
+ 10749 10738
+ 10747 10838
+ 10744 10839
+ 10742 10840
+ 10731 10841
= 10842 1
+ 10711 10835
+ 10700 10844
+ 10731 10840
+ 10742 10846
= 10847 10770
= 10846 1
+ 10711 10834
+ 10702 10850
+ 10731 10839
+ 10744 10852
= 10853 10777
= 10852 1
+ 10711 10833
+ 10706 10856
+ 10731 10838
+ 10747 10858
= 10859 10784
+ 10731 10786
+ 10731 1
+ 10749 10862
= 10861 10863
* 17 5349
+ 10865 8
+ 10865 1
+ 5 10867
= 10866 10868
all 10869
spec 34 10711 2370
spec 10870 10708 10871
spec 10864 10717 10872
refl 10857
law 10874
subst 10860 10856 10755 10873 10875
+ 10731 10784
+ 10747 10862
= 10877 10878
spec 10870 10706 10871
spec 10879 10833 10880
subst 10855 10857 10756 10876 10881
refl 10851
law 10883
subst 10854 10850 10756 10882 10884
+ 10731 10777
+ 10744 10862
= 10886 10887
spec 10870 10702 10871
spec 10888 10834 10889
subst 10849 10851 10757 10885 10890
refl 10845
law 10892
subst 10848 10844 10757 10891 10893
+ 10731 10770
+ 10742 10862
= 10895 10896
spec 10870 10700 10871
spec 10897 10835 10898
subst 10843 10845 10758 10894 10899
+ 10717 10727
+ 10711 10901
+ 10738 10752
+ 10731 10903
= 10904 10862
= 10903 1
+ 10708 10716
+ 10706 10907
+ 10702 10908
+ 10700 10909
+ 10714 10910
+ 10749 10737
+ 10747 10912
+ 10744 10913
+ 10742 10914
+ 10734 10915
= 10916 1
+ 10714 10909
+ 10700 10918
+ 10734 10914
+ 10742 10920
= 10921 10770
= 10920 1
+ 10714 10908
+ 10702 10924
+ 10734 10913
+ 10744 10926
= 10927 10777
= 10926 1
+ 10714 10907
+ 10706 10930
+ 10734 10912
+ 10747 10932
= 10933 10784
+ 10734 10786
+ 10734 1
+ 10749 10936
= 10935 10937
* 586 5378
* 112 10939
* 17 10940
+ 10941 8
+ 10941 1
+ 5 10943
= 10942 10944
all 10945
spec 34 10714 2370
spec 10946 10708 10947
spec 10938 10716 10948
refl 10931
law 10950
subst 10934 10930 10833 10949 10951
+ 10734 10784
+ 10747 10936
= 10953 10954
spec 10946 10706 10947
spec 10955 10907 10956
subst 10929 10931 10834 10952 10957
refl 10925
law 10959
subst 10928 10924 10834 10958 10960
+ 10734 10777
+ 10744 10936
= 10962 10963
spec 10946 10702 10947
spec 10964 10908 10965
subst 10923 10925 10835 10961 10966
refl 10919
law 10968
subst 10922 10918 10835 10967 10969
+ 10734 10770
+ 10742 10936
= 10971 10972
spec 10946 10700 10947
spec 10973 10909 10974
subst 10917 10919 10836 10970 10975
+ 10716 10727
+ 10714 10977
+ 10737 10752
+ 10734 10979
= 10980 10936
= 10979 1
+ 10716 10726
+ 10700 10983
+ 10737 10751
+ 10742 10985
= 10986 10770
= 10985 1
+ 10716 10725
+ 10702 10989
+ 10737 10750
+ 10744 10991
= 10992 10777
= 10991 1
+ 10716 10708
+ 10706 10995
+ 10737 10749
+ 10747 10997
= 10998 10784
+ 10737 1
+ 1 10737
= 11000 11001
spec 15 10716 2370
spec 11002 10708 11003
refl 10996
law 11005
subst 10999 10995 10907 11004 11006
+ 10737 10784
+ 10747 11000
= 11008 11009
* 586 761
* 112 11011
* 17 11012
+ 11013 8
+ 11013 1
+ 5 11015
= 11014 11016
all 11017
spec 34 10716 2370
spec 11018 10706 11019
spec 11010 10708 11020
subst 10994 10996 10908 11007 11021
refl 10990
law 11023
subst 10993 10989 10908 11022 11024
+ 10737 10777
+ 10744 11000
= 11026 11027
spec 11018 10702 11019
spec 11028 10725 11029
subst 10988 10990 10909 11025 11030
refl 10984
law 11032
subst 10987 10983 10909 11031 11033
+ 10737 10770
+ 10742 11000
= 11035 11036
spec 11018 10700 11019
spec 11037 10726 11038
subst 10982 10984 10910 11034 11039
refl 10978
law 11041
subst 10981 10977 10910 11040 11042
+ 10738 1
+ 10734 11000
= 11044 11045
+ 10941 5
+ 11047 1
= 11048 10942
all 11049
spec 23 10714 2370
spec 11050 10716 11051
spec 11046 10727 11052
subst 10906 10978 10911 11043 11053
subst 10906 10911 10836 10976 11054
refl 10902
law 11056
subst 10905 10901 10836 11055 11057
+ 10739 1
+ 10731 11044
= 11059 11060
+ 10865 5
+ 11062 1
= 11063 10866
all 11064
spec 23 10711 2370
spec 11065 10717 11066
spec 11061 10727 11067
subst 10832 10902 10837 11058 11068
subst 10832 10837 10758 10900 11069
refl 10828
law 11071
subst 10831 10827 10758 11070 11072
+ 10740 1
+ 10729 11059
= 11074 11075
+ 10791 5
+ 11077 1
= 11078 10792
all 11079
spec 23 6223 2370
spec 11080 10718 11081
spec 11076 10727 11082
subst 10754 10828 10759 11073 11083
subst 10754 10759 10723 10826 11084
+ 10719 9987
+ 10740 9994
= 11087 11074
= 9994 1
+ 10700 10708
* 9820 11090
+ 10742 10749
* 9704 11092
= 11093 1
+ 10702 10706
+ 11090 11095
+ 10744 10747
+ 11092 11097
= 11098 1
+ 10708 11095
+ 10700 11100
+ 10749 11097
+ 10742 11102
= 11103 10770
= 11102 1
+ 10708 10706
+ 10702 11106
+ 10749 10747
+ 10744 11108
= 11109 10777
+ 1 10749
= 10786 11111
spec 15 10708 2370
spec 11112 10706 11113
refl 11107
law 11115
subst 11110 11106 10725 11114 11116
+ 10749 10777
+ 10744 10786
= 11118 11119
* 442 761
* 112 11121
* 17 11122
+ 11123 8
+ 11123 1
+ 5 11125
= 11124 11126
all 11127
spec 34 10708 2370
spec 11128 10702 11129
spec 11120 10706 11130
subst 11105 11107 10726 11117 11131
refl 11101
law 11133
subst 11104 11100 10726 11132 11134
+ 11092 1
+ 10742 10786
= 11136 11137
* 17 3275
+ 11139 5
+ 11140 1
+ 11139 8
= 11141 11142
all 11143
spec 23 10700 2370
spec 11144 10708 11145
spec 11138 11095 11146
subst 11099 11101 10727 11135 11147
* 51 11090
* 442 11090
+ 11149 11150
* 51 11092
* 586 11092
+ 11152 11153
= 11154 1
+ 11090 11150
+ 11092 11153
= 11157 11136
= 11153 1
* 442 10700
* 442 10708
+ 11160 11161
* 586 10742
* 586 10749
+ 11163 11164
= 11165 1
+ 10702 11161
+ 10744 11164
= 11168 10777
= 11164 1
* 442 10707
* 1 11171
* 586 10748
* 5 11173
= 11174 59
= 11173 1
* 442 5384
* 5 11177
* 586 5386
* 17 11179
= 11180 70
= 11179 1
* 3275 586
* 3285 1
* 127 3262
= 11184 11185
spec 5369 442 5370
spec 11186 586 11187
* 3268 586
* 3276 593
= 11190 4752
refl 11189
law 11192
subst 11191 3268 3275 3281 11193
= 1 11190
* 3276 1
* 586 5353
= 11196 11197
* 593 5
* 11199 1
* 593 59
= 11200 11201
all 11202
spec 86 442 2370
spec 11203 112 11204
spec 11198 586 11205
subst 11195 11189 11177 11206 11193
subst 11182 11189 11183 11194 11207
subst 11182 11183 10704 11188 11208
refl 11178
law 11210
subst 11181 11177 10704 11209 11211
* 6227 5384
* 3272 1
* 17 3262
= 11214 11215
spec 6251 442 6252
spec 11216 5384 11217
* 3834 5384
* 10043 5386
* 1 5386
= 11220 11221
spec 3279 5 3280
refl 11219
law 11224
subst 11222 3834 6227 11223 11225
= 1 11220
* 10043 1
* 586 70
= 11228 11229
spec 11203 5 11204
spec 11230 5384 11231
subst 11227 11219 11171 11232 11225
subst 11176 11219 11213 11226 11233
subst 11176 11213 11178 11218 11234
subst 11176 11178 10705 11212 11235
refl 11172
law 11237
subst 11175 11171 10705 11236 11238
* 6239 10707
* 5 586
* 11241 1
* 5 3262
= 11242 11243
spec 85 442 6235
spec 11244 10707 11245
* 6005 10707
* 6301 10748
* 1 10748
= 11248 11249
spec 3279 1 3280
refl 11247
law 11252
subst 11250 6005 6239 11251 11253
= 1 11248
spec 11203 1 11204
spec 6304 10707 11256
subst 11255 11247 11161 11257 11253
subst 11170 11247 11240 11254 11258
subst 11170 11240 11172 11246 11259
subst 11170 11172 10706 11239 11260
refl 11167
law 11262
subst 11169 11161 10706 11261 11263
+ 1 11164
= 11165 11265
= 11163 1
* 442 10699
* 1 11268
* 586 10741
* 5 11270
= 11271 59
= 11270 1
* 5 3268
* 17 3276
= 11275 70
refl 11274
law 11277
subst 11276 3268 3275 3281 11278
* 6227 112
spec 11216 112 11217
* 3834 112
* 10043 127
= 11283 5435
refl 11282
law 11285
subst 11284 3834 6227 11223 11286
= 1 11283
spec 11230 112 11231
subst 11288 11282 11268 11289 11286
subst 11273 11282 11280 11287 11290
subst 11273 11280 11274 11281 11291
subst 11273 11274 10701 11279 11292
refl 11269
law 11294
subst 11272 11268 10701 11293 11295
* 6239 10699
spec 11244 10699 11245
* 6005 10699
* 6301 10741
* 1 10741
= 11300 11301
refl 11299
law 11303
subst 11302 6005 6239 11251 11304
= 1 11300
spec 6304 10699 11256
subst 11306 11299 11160 11307 11304
subst 11267 11299 11297 11305 11308
subst 11267 11297 11269 11298 11309
subst 11267 11269 10702 11296 11310
refl 11162
law 11312
subst 11266 11160 10702 11311 11313
subst 11166 11167 11095 11264 11314
* 586 10770
+ 11163 3262
= 11316 11317
* 593 8
+ 11199 5388
= 11319 11320
all 11321
spec 74 442 2370
spec 11322 10700 11323
spec 11318 10708 11324
subst 11159 11162 11095 11315 11325
refl 11156
law 11327
subst 11158 11150 11095 11326 11328
+ 1 11153
= 11154 11330
= 11152 1
* 51 10700
* 51 10708
+ 11333 11334
* 51 10742
* 51 10749
+ 11336 11337
= 11338 1
+ 10700 11334
+ 10742 11337
= 11341 10770
spec 56 10708 2370
refl 11340
law 11344
subst 11342 11334 10708 11343 11345
+ 1 11337
= 11338 11347
spec 56 10700 2370
refl 11335
law 11350
subst 11348 11333 10700 11349 11351
subst 11339 11340 11090 11346 11352
* 51 10770
+ 11336 55
= 11354 11355
* 51 8
+ 240 55
= 11357 11358
all 11359
spec 74 51 2370
spec 11360 10700 11361
spec 11356 10708 11362
subst 11332 11335 11090 11353 11363
refl 11151
law 11365
subst 11331 11149 11090 11364 11366
subst 11155 11156 11096 11329 11367
spec 10192 11090 10193
subst 11094 11151 11096 11368 11369
subst 11094 11096 10727 11148 11370
* 9820 9986
* 9704 9993
= 11373 10190
= 9993 1
* 1 11241
+ 64 11376
* 11377 112
* 17 593
* 5 11379
+ 6231 11380
* 11381 127
= 11382 1
* 64 112
* 11376 112
+ 11384 11385
* 6231 127
* 11380 127
+ 11387 11388
= 11389 1
+ 10700 11385
+ 10742 11388
= 11392 10770
= 11388 1
* 11241 112
* 1 11395
* 11379 127
* 5 11397
= 11398 59
= 11397 1
* 5 5393
* 17 5395
= 11402 70
refl 11401
law 11404
subst 11403 5393 5384 5400 11405
* 11379 1
* 17 5388
= 11407 11408
spec 6251 586 6252
spec 11409 112 11410
subst 11400 11401 10707 11406 11411
refl 11396
law 11413
subst 11399 11395 10707 11412 11414
* 11380 1
* 5 11407
= 11416 11417
spec 85 11241 6235
spec 11418 112 11419
subst 11394 11396 10708 11415 11420
refl 11391
law 11422
subst 11393 11385 10708 11421 11423
+ 1 11388
= 11389 11425
spec 6234 112 6236
refl 11386
law 11428
subst 11426 11384 10700 11427 11429
subst 11390 11391 11090 11424 11430
* 11381 1
+ 6232 11416
= 11432 11433
* 17 112
+ 11435 5
* 11436 1
* 11435 1
+ 11438 59
= 11437 11439
all 11440
spec 80 64 2370
spec 11441 11376 11442
spec 11434 112 11443
subst 11383 11386 11090 11431 11444
= 9993 5435
= 9992 1
+ 5 11241
* 11448 1
+ 17 11379
* 11450 5
= 11451 1
+ 59 11242
* 11379 5
+ 69 11454
= 11455 1
+ 64 11242
+ 6231 11454
+ 6231 1
= 11458 11459
= 11454 1
* 5 3278
* 5 593
* 17 11463
= 11464 1
* 64 586
spec 6234 586 6236
* 69 593
= 11468 4752
refl 5717
law 11470
subst 11469 59 64 6243 11471
= 1 11468
spec 84 586 6253
subst 11473 5717 11462 11474 11471
subst 11465 5717 11466 11472 11475
subst 11465 11466 11376 11467 11476
* 17 11199
= 11478 70
spec 5398 1 5399
refl 11243
law 11481
subst 11479 3262 3278 11480 11482
spec 11409 1 11410
subst 11461 11243 11462 11483 11484
subst 11461 11462 11376 11477 11485
refl 11457
law 11487
subst 11460 11242 11376 11486 11488
+ 1 11454
= 11455 11490
refl 11453
law 11492
subst 11491 59 64 6243 11493
subst 11456 11457 11377 11489 11494
* 11450 1
+ 70 11407
= 11496 11497
* 135 1
+ 331 59
= 11499 11500
all 11501
spec 80 5 2370
spec 11502 11241 11503
spec 11498 1 11504
subst 11452 11453 11377 11495 11505
= 9992 64
= 8868 1
* 9704 5
* 9774 17
= 11510 1
+ 240 6301
* 593 17
+ 10023 11513
= 11514 1
+ 5 6301
+ 17 11513
= 11517 25
spec 5398 5 5399
refl 11516
law 11520
subst 11518 6301 11241 11519 11521
+ 1 11513
= 11514 11523
spec 56 5 2370
refl 11512
law 11526
subst 11524 240 5 11525 11527
subst 11515 11516 11448 11522 11528
spec 10226 5 10227
subst 11511 11512 11448 11529 11530
= 8868 2687
refl 1120
law 11533
subst 11532 844 9704 9811 11534
subst 11508 11509 11448 11531 11535
refl 9985
law 11537
subst 11507 1120 11448 11536 11538
subst 11447 11449 11377 11506 11539
subst 11446 9985 11377 11540 10694
subst 11375 11378 11090 11445 11541
refl 11372
law 11543
subst 11374 9986 11090 11542 11544
* 1 9993
= 9994 11546
refl 9987
law 11548
subst 11547 634 9820 9869 11549
subst 11089 11372 11091 11545 11550
subst 11089 11091 10727 11371 11551
refl 11086
law 11553
subst 11088 9987 10727 11552 11554
+ 1 9994
= 9995 11556
= 9991 1
+ 6223 10711
* 9704 11559
+ 10729 10731
* 9774 11561
= 11562 1
+ 11559 10717
+ 11561 1
+ 10729 10862
= 11565 11566
spec 11080 10711 11081
spec 11567 10717 11568
* 51 11559
* 586 11559
+ 11570 11571
* 51 11561
* 593 11561
+ 11573 11574
= 11575 1
+ 11559 11571
+ 11561 11574
= 11578 11565
= 11574 1
+ 10716 10714
spec 11002 10714 11003
* 586 6223
* 586 10711
+ 11583 11584
* 593 10729
* 593 10731
+ 11586 11587
= 11588 1
+ 10716 11584
+ 10737 11587
= 11591 11000
= 11587 1
* 586 10710
* 1 11594
* 593 10730
* 5 11596
= 11597 59
= 11596 1
* 586 10709
* 5 11600
* 593 10703
* 17 11602
= 11603 70
= 11602 1
* 127 3194
* 442 3241
= 11607 6005
spec 5398 442 5399
refl 11606
law 11610
subst 11608 3194 10703 11609 11611
* 3285 442
* 10735 1
* 442 5388
= 11614 11615
spec 6305 586 6306
spec 11616 442 11617
* 3276 442
* 593 442
* 11620 586
= 11621 3278
spec 5398 127 5399
refl 11619
law 11624
subst 11622 3276 3285 11623 11625
= 1 11621
* 11620 1
* 593 6005
= 11628 11629
spec 5412 127 5413
spec 11630 442 11631
subst 11627 11619 11600 11632 11625
subst 11605 11619 11613 11626 11633
subst 11605 11613 11606 11618 11634
subst 11605 11606 10712 11612 11635
refl 11601
law 11637
subst 11604 11600 10712 11636 11638
* 11241 10709
spec 11409 10709 11410
* 6301 10709
* 11513 10703
* 1 10703
= 11643 11644
refl 11642
law 11646
subst 11645 6301 11241 11519 11647
= 1 11643
* 11513 1
* 593 70
= 11650 11651
spec 5412 5 5413
spec 11652 10709 11653
subst 11649 11642 11594 11654 11647
subst 11599 11642 11640 11648 11655
subst 11599 11640 11601 11641 11656
subst 11599 11601 10713 11639 11657
refl 11595
law 11659
subst 11598 11594 10713 11658 11660
* 3278 10710
* 11463 1
* 5 5388
= 11663 11664
spec 85 586 6235
spec 11665 10710 11666
* 3262 10710
* 11199 10730
* 1 10730
= 11669 11670
refl 11668
law 11672
subst 11671 3262 3278 11480 11673
= 1 11669
spec 5412 1 5413
spec 11202 10710 11676
subst 11675 11668 11584 11677 11673
subst 11593 11668 11662 11674 11678
subst 11593 11662 11595 11667 11679
subst 11593 11595 10714 11661 11680
refl 11590
law 11682
subst 11592 11584 10714 11681 11683
+ 1 11587
= 11588 11685
= 11586 1
* 586 5616
* 1 11688
* 593 6006
* 5 11690
= 11691 59
= 11690 1
* 5 3276
* 17 11620
= 11695 70
refl 11694
law 11697
subst 11696 3276 3285 11623 11698
* 11241 127
spec 11409 127 11410
* 6301 127
* 11513 442
= 11703 6239
refl 11702
law 11705
subst 11704 6301 11241 11519 11706
= 1 11703
spec 11652 127 11653
subst 11708 11702 11688 11709 11706
subst 11693 11702 11700 11707 11710
subst 11693 11700 11694 11701 11711
subst 11693 11694 10715 11699 11712
refl 11689
law 11714
subst 11692 11688 10715 11713 11715
* 3278 5616
spec 11665 5616 11666
* 3262 5616
* 11199 6006
* 1 6006
= 11720 11721
refl 11719
law 11723
subst 11722 3262 3278 11480 11724
= 1 11720
spec 11202 5616 11676
subst 11726 11719 11583 11727 11724
subst 11687 11719 11717 11725 11728
subst 11687 11717 11689 11718 11729
subst 11687 11689 10716 11716 11730
refl 11585
law 11732
subst 11686 11583 10716 11731 11733
subst 11589 11590 11581 11684 11734
* 593 10788
+ 11586 5388
= 11736 11737
* 761 8
+ 5408 5355
= 11739 11740
all 11741
spec 74 586 2370
spec 11742 6223 11743
spec 11738 10711 11744
subst 11580 11585 11581 11735 11745
subst 11580 11581 10717 11582 11746
refl 11577
law 11748
subst 11579 11571 10717 11747 11749
+ 1 11574
= 11575 11751
= 11573 1
* 51 6223
* 51 10711
+ 11754 11755
* 51 10729
* 51 10731
+ 11757 11758
= 11759 1
+ 6223 11755
+ 10729 11758
= 11762 10788
spec 56 10711 2370
refl 11761
law 11765
subst 11763 11755 10711 11764 11766
+ 1 11758
= 11759 11768
spec 56 6223 2370
refl 11756
law 11771
subst 11769 11754 6223 11770 11772
subst 11760 11761 11559 11767 11773
* 51 10788
+ 11757 55
= 11775 11776
spec 11360 6223 11361
spec 11777 10711 11778
subst 11753 11756 11559 11774 11779
refl 11572
law 11781
subst 11752 11570 11559 11780 11782
subst 11576 11577 11564 11750 11783
spec 10226 11559 10227
subst 11563 11572 11564 11784 11785
subst 11563 11564 10719 11569 11786
* 9704 9983
* 9774 9990
= 11789 10224
= 9990 1
* 1 6227
+ 64 11792
* 11793 127
* 5 3272
+ 6231 11795
* 11796 442
= 11797 1
* 11792 127
+ 6230 11799
* 6231 442
* 11795 442
+ 11801 11802
= 11803 1
+ 6223 11799
+ 10729 11802
= 11806 10788
= 11802 1
* 6227 127
* 1 11809
* 3272 442
* 5 11811
= 11812 59
= 11811 1
* 5 3165
* 17 3194
= 11816 70
spec 3279 127 3280
refl 11815
law 11819
subst 11817 3165 10709 11818 11820
spec 11216 127 11217
subst 11814 11815 10710 11821 11822
refl 11810
law 11824
subst 11813 11809 10710 11823 11825
* 11795 1
* 5 11214
= 11827 11828
spec 85 6227 6235
spec 11829 127 11830
subst 11808 11810 10711 11826 11831
refl 11805
law 11833
subst 11807 11799 10711 11832 11834
+ 1 11802
= 11803 11836
refl 11800
law 11838
subst 11837 6230 6223 6237 11839
subst 11804 11805 11559 11835 11840
* 11796 1
+ 6232 11827
= 11842 11843
spec 11441 11792 11442
spec 11844 127 11845
subst 11798 11800 11559 11841 11846
= 9990 6239
= 9989 1
+ 1 6239
* 5 11850
* 17 11448
= 11852 1
* 5 6239
+ 59 11854
* 17 11241
+ 69 11856
= 11857 1
+ 64 11854
+ 6231 11856
= 11860 11459
= 11856 1
* 64 442
spec 6234 442 6236
* 69 586
= 11865 3278
refl 1373
law 11867
subst 11866 59 64 6243 11868
= 1 11865
spec 84 442 6253
subst 11870 1373 11854 11871 11868
subst 11862 1373 11863 11869 11872
subst 11862 11863 11792 11864 11873
refl 11859
law 11875
subst 11861 11854 11792 11874 11876
+ 1 11856
= 11857 11878
refl 11855
law 11880
subst 11879 59 64 6243 11881
subst 11858 11859 11793 11877 11882
* 112 8
+ 148 331
= 11884 11885
all 11886
spec 74 5 2370
spec 11887 1 11888
spec 72 6239 11889
subst 11853 11855 11793 11883 11890
= 9989 70
= 1120 1
* 9820 1
= 11509 1
+ 55 6005
= 11512 1
+ 1 6005
= 11516 8
refl 11898
law 11900
subst 11899 6005 6239 11251 11901
+ 1 6301
= 11512 11903
spec 56 1 2370
refl 11896
law 11906
subst 11904 55 1 11905 11907
subst 11897 11898 11850 11902 11908
spec 10192 1 10193
subst 11895 11896 11850 11909 11910
= 1120 64
refl 8865
law 11913
subst 11912 634 9820 9869 11914
subst 11893 11894 11850 11911 11915
refl 9982
law 11917
subst 11892 8865 11850 11916 11918
subst 11849 11851 11793 11891 11919
subst 11848 9982 11793 11920 10449
subst 11791 11794 11559 11847 11921
refl 11788
law 11923
subst 11790 9983 11559 11922 11924
* 1 9990
= 9991 11926
refl 9984
law 11928
subst 11927 844 9704 9811 11929
subst 11558 11788 11560 11925 11930
subst 11558 11560 10719 11787 11931
refl 9988
law 11933
subst 11557 9984 10719 11932 11934
subst 9996 11086 10728 11555 11935
subst 9996 10728 10723 11085 11936
subst 10724 9988 10723 11937 11934
* 5 10703
* 1 11939
+ 11940 11376
+ 11792 11941
+ 64 11942
+ 112 127
* 11943 11944
* 17 5348
* 5 11946
+ 11947 11380
+ 11795 11948
+ 6231 11949
+ 127 442
* 11950 11951
= 11952 1
+ 10700 6223
+ 11954 10757
+ 10742 10729
+ 11956 10762
= 11957 1
+ 11956 1
= 11959 10822
spec 11144 6223 11145
spec 11960 10757 11961
subst 11958 10767 10723 10820 11962
* 64 11944
* 11942 11944
+ 11964 11965
* 6231 11951
* 11949 11951
+ 11967 11968
= 11969 1
+ 11954 11965
+ 11956 11968
= 11972 11959
= 11968 1
+ 10702 10711
+ 11975 10834
+ 10744 10731
+ 11977 10839
= 11978 1
+ 11977 1
= 11980 10887
* 112 10735
* 17 11982
+ 11983 5
+ 11984 1
+ 11983 8
= 11985 11986
all 11987
spec 23 10702 2370
spec 11988 10711 11989
spec 11981 10834 11990
subst 11979 10851 10757 10885 11991
* 11792 11944
* 11941 11944
+ 11993 11994
* 11795 11951
* 11948 11951
+ 11996 11997
= 11998 1
+ 11975 11994
+ 11977 11997
= 12001 11980
= 11997 1
+ 10706 10714
+ 12004 10907
+ 10747 10734
+ 12006 10912
= 12007 1
+ 12006 1
= 12009 10954
* 442 5378
* 112 12011
* 17 12012
+ 12013 5
+ 12014 1
+ 12013 8
= 12015 12016
all 12017
spec 23 10706 2370
spec 12018 10714 12019
spec 12010 10907 12020
subst 12008 10931 10834 10952 12021
* 11940 11944
* 11376 11944
+ 12023 12024
* 11947 11951
* 11380 11951
+ 12026 12027
= 12028 1
+ 12004 12024
+ 12006 12027
= 12031 12009
= 12027 1
* 11376 127
+ 11385 12034
* 11380 442
+ 11388 12036
= 12037 1
+ 10708 12034
+ 10749 12036
= 12040 10786
= 12036 1
* 1 11700
* 11379 442
* 5 12044
= 12045 59
= 12044 1
subst 12047 11694 10715 11699 11701
refl 12043
law 12049
subst 12046 11700 10715 12048 12050
spec 11418 127 11419
subst 12042 12043 10716 12051 12052
refl 12039
law 12054
subst 12041 12034 10716 12053 12055
+ 1 12036
= 12037 12057
refl 12035
law 12059
subst 12058 11385 10708 11421 12060
subst 12038 12039 10907 12056 12061
* 11380 128
+ 11388 11416
= 12063 12064
* 112 761
* 17 12066
* 12067 8
* 12067 5
* 12067 1
+ 12069 12070
= 12068 12071
all 12072
spec 74 11376 2370
spec 12073 112 12074
spec 12065 127 12075
subst 12033 12035 10907 12062 12076
refl 12030
law 12078
subst 12032 12024 10907 12077 12079
+ 1 12027
= 12028 12081
= 12026 1
* 11940 112
* 11940 127
+ 12084 12085
* 11947 127
* 11947 442
+ 12087 12088
= 12089 1
+ 10706 12085
+ 10747 12088
= 12092 10784
= 12088 1
* 11939 127
* 1 12095
* 11946 442
* 5 12097
= 12098 59
= 12097 1
* 10703 127
* 5 12101
* 5348 442
* 17 12103
= 12104 70
= 12103 1
* 442 3285
* 586 10735
= 12108 1
* 10709 586
* 10703 1
* 442 3262
= 12111 12112
spec 6305 442 6306
spec 12113 586 12114
* 3165 586
* 3194 593
= 12117 4752
refl 12116
law 12119
subst 12118 3165 10709 11818 12120
= 1 12117
* 3194 1
* 586 6005
= 12123 12124
spec 11203 127 11204
spec 12125 586 12126
subst 12122 12116 12107 12127 12120
subst 12109 12116 12110 12121 12128
subst 12109 12110 10712 12115 12129
* 442 3276
* 586 11620
= 12132 3262
refl 12131
law 12134
subst 12133 3276 3285 11623 12135
* 5348 1
* 586 5388
= 12137 12138
spec 11203 586 11204
spec 12139 127 12140
subst 12106 12131 12107 12136 12141
subst 12106 12107 10712 12130 12142
refl 12102
law 12144
subst 12105 12101 10712 12143 12145
* 11946 1
* 17 12137
= 12147 12148
spec 6251 10703 6252
spec 12149 127 12150
subst 12100 12102 10713 12146 12151
refl 12096
law 12153
subst 12099 12095 10713 12152 12154
* 11947 1
* 5 12147
= 12156 12157
spec 85 11939 6235
spec 12158 127 12159
subst 12094 12096 10714 12155 12160
refl 12091
law 12162
subst 12093 12085 10714 12161 12163
+ 1 12088
= 12089 12165
= 12087 1
* 11939 112
* 1 12168
* 11946 127
* 5 12170
= 12171 59
= 12170 1
* 10703 112
* 5 12174
* 5348 127
* 17 12176
= 12177 70
= 12176 1
* 442 5393
* 586 5395
= 12181 3262
refl 12180
law 12183
subst 12182 5393 5384 5400 12184
spec 12139 112 12140
subst 12179 12180 11177 12185 12186
subst 12179 11177 10704 11209 12187
refl 12175
law 12189
subst 12178 12174 10704 12188 12190
spec 12149 112 12150
subst 12173 12175 10705 12191 12192
refl 12169
law 12194
subst 12172 12168 10705 12193 12195
spec 12158 112 12159
subst 12167 12169 10706 12196 12197
refl 12086
law 12199
subst 12166 12084 10706 12198 12200
subst 12090 12091 12004 12164 12201
* 11947 128
+ 12087 12156
= 12203 12204
* 112 5378
* 17 12206
* 12207 8
* 12207 5
* 12207 1
+ 12209 12210
= 12208 12211
all 12212
spec 74 11940 2370
spec 12213 112 12214
spec 12205 127 12215
subst 12083 12086 12004 12202 12216
refl 12025
law 12218
subst 12082 12023 12004 12217 12219
subst 12029 12030 12005 12080 12220
* 11948 1
+ 12156 11416
= 12222 12223
+ 12207 5
* 12225 1
+ 12210 59
= 12226 12227
all 12228
spec 80 11940 2370
spec 12229 11376 12230
spec 12224 11944 12231
subst 12003 12025 12005 12221 12232
subst 12003 12005 10834 12022 12233
refl 12000
law 12235
subst 12002 11994 10834 12234 12236
+ 1 11997
= 11998 12238
= 11996 1
* 11792 112
+ 12241 11799
* 11795 127
+ 12243 11802
= 12244 1
+ 10702 11799
+ 10744 11802
= 12247 10777
refl 12246
law 12249
subst 12248 11799 10711 11832 12250
= 12244 11836
= 12243 1
* 1 11280
* 3272 127
* 5 12255
= 12256 59
= 12255 1
subst 12258 11274 10701 11279 11281
refl 12254
law 12260
subst 12257 11280 10701 12259 12261
spec 11829 112 11830
subst 12253 12254 10702 12262 12263
refl 12242
law 12265
subst 12252 12241 10702 12264 12266
subst 12245 12246 11975 12251 12267
* 11795 128
+ 12243 11827
= 12269 12270
* 17 3266
* 12272 8
* 12272 5
* 12272 1
+ 12274 12275
= 12273 12276
all 12277
spec 74 11792 2370
spec 12278 112 12279
spec 12271 127 12280
subst 12240 12242 11975 12268 12281
refl 11995
law 12283
subst 12239 11993 11975 12282 12284
subst 11999 12000 11976 12237 12285
* 11949 1
+ 11827 12222
= 12287 12288
+ 12272 5
* 12290 1
+ 12275 59
= 12291 12292
all 12293
spec 80 11792 2370
spec 12294 11941 12295
spec 12289 11944 12296
subst 11974 11995 11976 12286 12297
subst 11974 11976 10757 11992 12298
refl 11971
law 12300
subst 11973 11965 10757 12299 12301
+ 1 11968
= 11969 12303
= 11967 1
+ 11384 6230
+ 11387 11801
= 12307 1
+ 10700 6230
+ 10742 11801
= 12310 10770
refl 12309
law 12312
subst 12311 6230 6223 6237 12313
+ 1 11801
= 12307 12315
refl 12306
law 12317
subst 12316 11384 10700 11427 12318
subst 12308 12309 11954 12314 12319
* 6231 128
+ 11387 6232
= 12321 12322
* 11435 8
* 11435 5
+ 12325 11438
= 12324 12326
all 12327
spec 74 64 2370
spec 12328 112 12329
spec 12323 127 12330
subst 12305 12306 11954 12320 12331
refl 11966
law 12333
subst 12304 11964 11954 12332 12334
subst 11970 11971 11955 12302 12335
* 11950 1
+ 6232 12287
= 12337 12338
spec 11441 11942 11442
spec 12339 11944 12340
subst 11953 11966 11955 12336 12341
subst 11953 11955 10723 11963 12342
* 11943 1601
* 11950 1970
= 12345 12337
= 2176 5209
spec 15 127 2370
spec 12347 112 12348
refl 12344
law 12350
subst 12346 1601 11944 12349 12351
* 1 1970
= 9980 12353
= 9979 1
* 11448 11850
* 11450 11448
= 12357 1
+ 11793 11941
+ 11796 1
+ 11795 1
+ 6231 12361
= 12360 12362
+ 11436 1
+ 11435 8
= 12364 12365
all 12366
spec 23 64 2370
spec 12367 11792 12368
spec 12363 11941 12369
* 11241 11850
+ 11851 12371
* 11379 11448
+ 11852 12373
= 12374 1
+ 11793 12371
+ 11796 12373
= 12377 12360
= 12373 1
+ 11376 11940
+ 11380 1
+ 1 11380
= 12381 12382
spec 15 11376 2370
spec 12383 11940 12384
* 11241 6239
+ 11242 12386
* 11379 11241
+ 11454 12388
= 12389 1
+ 11376 12386
+ 11380 12388
= 12392 12381
= 12388 1
* 5 11644
* 5 5348
* 17 12396
= 12397 1
* 64 10703
spec 6234 10703 6236
* 59 10703
* 69 5348
* 1 5348
= 12402 12403
refl 12401
law 12405
subst 12404 59 64 6243 12406
= 1 12402
spec 84 10703 6253
subst 12408 12401 12395 12409 12406
subst 12398 12401 12399 12407 12410
subst 12398 12399 11940 12400 12411
* 586 6239
* 5 12413
* 593 11241
* 17 12415
= 12416 70
= 12415 1
* 1 3194
* 5 3241
= 12420 59
refl 12419
law 12422
subst 12421 3194 10703 11609 12423
* 3278 442
spec 11665 442 11666
* 3262 442
* 11199 586
= 12428 3278
refl 12427
law 12430
subst 12429 3262 3278 11480 12431
= 1 12428
spec 11202 442 11676
subst 12433 12427 12413 12434 12431
subst 12418 12427 12425 12432 12435
subst 12418 12425 12419 12426 12436
subst 12418 12419 11644 12424 12437
refl 12414
law 12439
subst 12417 12413 11644 12438 12440
spec 11409 6239 11410
subst 12394 12414 12395 12441 12442
subst 12394 12395 11940 12412 12443
refl 12391
law 12445
subst 12393 12386 11940 12444 12446
+ 1 12388
= 12389 12448
refl 12387
law 12450
subst 12449 11242 11376 11486 12451
subst 12390 12391 12380 12447 12452
* 11379 8
+ 11454 11407
= 12454 12455
* 12066 8
* 12066 5
* 12066 1
+ 12458 12459
= 12457 12460
all 12461
spec 74 11241 2370
spec 12462 1 12463
spec 12456 6239 12464
subst 12379 12387 12380 12453 12465
subst 12379 12380 11941 12385 12466
refl 12376
law 12468
subst 12378 12371 11941 12467 12469
+ 1 12373
= 12374 12471
refl 12372
law 12473
subst 12472 11851 11793 11891 12474
subst 12375 12376 12359 12470 12475
spec 11498 11850 11504
subst 12358 12372 12359 12476 12477
subst 12358 12359 11943 12370 12478
* 11448 8865
* 11450 1120
= 12481 11496
refl 12480
law 12483
subst 12482 8865 11850 11916 12484
* 1 1120
= 9979 12486
refl 8866
law 12488
subst 12487 1120 11448 11536 12489
subst 12355 12480 12356 12485 12490
subst 12355 12356 11943 12479 12491
refl 8867
law 12493
subst 12354 8866 11943 12492 12494
subst 9981 12344 11945 12352 12495
subst 9981 11945 10723 12343 12496
subst 9981 10723 9988 11938 12497
subst 9981 9988 8868 10698 12498
mp 8869 9978 12499
mp 8864 2370 12500
intro 12501
gen 12502
mp 5575 5576 12503
intro 12504
dne 12505
mp 8833 2370 12506
intro 12507
gen 12508
mp 5575 5576 12509
intro 12510
dne 12511
mp 8801 2370 12512
intro 12513
gen 12514
mp 5575 5576 12515
intro 12516
dne 12517
intro 12518
intro 12519
intro 12520
gen 12521
gen 12522
gen 12523
gen 12524
gen 12525
mp 2008 8776 12526
intro 12527
imp 258 1747
= 2 17
imp 12530 89
all 12531
imp 12532 89
= 1749 442
imp 1626 1807
imp 12535 89
imp 12536 89
imp 12534 12537
imp 12538 89
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12533 12551
imp 12552 89
imp 12529 12553
imp 12554 89
* 55 51
= 12556 1
+ 0 5
= 12558 5
+ 0 17
= 12560 17
= 12556 5
= 736 0
imp 12563 89
all 12564
imp 12565 89
imp 12566 1747
= 2 112
imp 12568 89
all 12569
imp 12570 89
= 1749 586
imp 1214 1807
imp 12573 89
imp 12574 89
imp 12572 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
all 12587
imp 12588 89
imp 12571 12589
imp 12590 89
imp 12567 12591
imp 12592 89
imp 12562 12593
imp 974 12594
imp 308 12595
imp 1009 12596
imp 12561 12597
= 1749 112
= 633 0
imp 12600 89
all 12601
imp 12602 89
imp 12603 1747
= 2 127
imp 12605 89
all 12606
imp 12607 89
= 1749 593
imp 1348 1807
imp 12610 89
imp 12611 89
imp 12609 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12608 12626
imp 12627 89
imp 12604 12628
imp 12629 89
imp 1800 12630
imp 1146 12631
imp 1798 12632
imp 2214 12633
imp 12599 12634
all 12635
+ 0 127
= 12637 127
= 1046 0
imp 12639 89
all 12640
imp 12641 89
imp 12642 1747
= 2 442
imp 12644 89
all 12645
imp 12646 89
= 1749 761
imp 1541 1807
imp 12649 89
imp 12650 89
imp 12648 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
all 12663
imp 12664 89
imp 12647 12665
imp 12666 89
imp 12643 12667
imp 12668 89
imp 1800 12669
imp 3231 12670
imp 1798 12671
imp 1774 12672
imp 12638 12673
all 12674
all 12675
= 2371 0
imp 12677 89
all 12678
imp 12679 89
imp 12680 1747
= 2 586
imp 12682 89
all 12683
imp 12684 89
= 1749 794
imp 4362 1807
imp 12687 89
imp 12688 89
imp 12686 12689
imp 12690 89
imp 12691 89
all 12692
imp 12693 89
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12685 12703
imp 12704 89
imp 12681 12705
imp 12706 89
imp 1800 12707
imp 1146 12708
imp 1798 12709
imp 1626 12710
imp 12534 12711
all 12712
all 12713
all 12714
= 1023 0
imp 12716 89
all 12717
imp 12718 89
imp 12719 1028
= 2 593
imp 12721 89
all 12722
imp 12723 89
= 1749 1036
imp 1798 1152
imp 12726 89
imp 12727 89
imp 1075 12728
imp 12729 89
imp 12730 89
imp 12725 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12724 12745
imp 12746 89
imp 12720 12747
imp 12748 89
imp 1251 12749
imp 1146 12750
imp 1798 12751
imp 1214 12752
imp 12572 12753
all 12754
all 12755
all 12756
all 12757
spec 8744 0 8745
spec 12758 51 12759
spec 12715 5 12760
spec 12676 1 12761
spec 12636 51 12762
spec 12598 1 12763
spec 3 5 2370
mp 12559 12764 12765
mp 843 12766 2370
mp 308 12767 2370
mp 843 12768 2370
* 240 51
= 12770 1
= 12770 52
refl 12556
law 12773
subst 12772 55 1 11905 12774
subst 12771 52 1 8761 12775
mp 12557 12769 12776
mp 12555 2370 12777
intro 12778
gen 12779
mp 887 3135 12780
intro 12781
dne 12782
gen 12783
mp 1829 12528 12784
intro 12785
spec 181 586 2370
= 2221 5
imp 12788 89
all 12789
imp 12790 89
imp 12791 2898
imp 2219 12792
= 2489 5
imp 12794 89
all 12795
imp 12796 89
imp 108 12797
imp 5582 12798
all 12799
spec 125 844 2370
spec 12800 442 12801
spec 12793 586 12802
mp 1027 12803 2370
spec 1032 112 2370
mp 1178 12805 2370
intro 12806
mp 1034 12804 12807
mp 8668 12787 12808
intro 12809
dne 12810
intro 12811
mp 1029 2370 12812
+ 761 586
= 12814 794
imp 5704 5814
imp 12816 89
imp 12817 89
imp 2401 12818
imp 12819 89
imp 12820 89
imp 4362 12821
imp 12822 89
imp 12823 89
imp 12815 12824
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
spec 1170 112 2370
+ 593 442
= 12837 761
= 1023 1516
imp 12839 89
all 12840
imp 12841 89
+ 1521 593
= 17 12843
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 12842 12848
imp 12849 89
imp 12850 89
imp 1513 12851
imp 12852 89
imp 12853 89
imp 254 12854
imp 12855 89
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 10343 89
imp 2348 12863
imp 12864 89
imp 12865 89
imp 1565 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
imp 12871 89
imp 12838 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
all 12878
imp 12879 89
spec 12833 17 2370
= 6999 593
= 2371 1323
imp 12883 89
all 12884
imp 12885 89
+ 1328 586
= 17 12887
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 12886 12892
imp 12893 89
imp 12894 89
imp 1320 12895
imp 12896 89
imp 12897 89
imp 254 12898
imp 12899 89
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
imp 10304 89
imp 3231 12907
imp 12908 89
imp 12909 89
imp 1214 12910
imp 12911 89
imp 12912 89
imp 12906 12913
imp 12914 89
imp 12915 89
imp 12882 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
spec 12878 5 2370
spec 12919 1 2370
mp 1178 2370 2370
mp 1214 2370 2370
mp 1249 2370 2370
mp 1146 2370 2370
mp 1251 12927 2370
intro 12928
mp 1271 12926 12929
intro 12930
mp 1274 12925 12931
intro 12932
mp 1277 12924 12933
intro 12934
mp 1280 12923 12935
intro 12936
mp 12921 12922 12937
intro 12938
mp 12880 12881 12939
intro 12940
mp 12835 12836 12941
intro 12942
intro 12943
mp 1173 12813 12944
intro 12945
intro 12946
intro 12947
intro 12948
intro 12949
intro 12950
gen 12951
gen 12952
gen 12953
gen 12954
gen 12955
gen 12956
gen 12957
mp 1742 12786 12958
intro 12959
imp 365 357
spec 206 5 2370
spec 12961 1 12962
mp 200 12963 2370
imp 5502 89
spec 5501 1 2370
intro 2370
mp 1721 2370 12967
mp 117 2370 2370
intro 12969
dne 12970
intro 12971
mp 1722 12968 12972
intro 12973
mp 1725 12966 12974
intro 12975
mp 12965 2370 12976
intro 12977
gen 12978
mp 203 12964 12979
intro 12980
dne 12981
mp 1728 2370 12982
intro 12983
+ 1 0
= 12985 5
imp 204 12986
imp 108 1599
imp 12988 89
imp 12987 12989
imp 12990 89
spec 1726 0 2370
= 8546 1
spec 214 1 2370
spec 213 5 12994
mp 204 12995 2370
mp 108 12996 2370
add0 1
law 12998
subst 12993 1 5 12997 12999
intro 13000
mp 12987 2370 13001
intro 6503
mp 12988 13002 13003
intro 13004
mp 12991 12992 13005
intro 13006
mp 1728 2370 13007
intro 13008
mp 200 12984 13009
intro 13010
dne 13011
gen 13012
gen 13013
mp 1730 12960 13014
intro 13015
+ 376 5
+ 13017 1
= 13018 18
imp 13019 89
all 13020
imp 13021 89
+ 7580 1
= 13023 135
imp 13024 89
all 13025
imp 13026 89
imp 13027 1305
+ 634 5
+ 13029 1
= 13030 18
imp 13031 89
all 13032
imp 13033 89
imp 13034 6620
all 13035
spec 166 168 2370
spec 13036 5 13037
spec 13028 1 13038
= 13018 1711
imp 13040 89
all 13041
imp 13042 89
+ 632 17
+ 13044 1
s 133
= 13045 13046
imp 13047 89
all 13048
imp 13049 89
+ 13046 1
= 13051 5
imp 13052 89
all 13053
imp 13054 89
= 13045 5
imp 13056 89
all 13057
imp 13058 89
imp 13055 13059
imp 13050 13060
+ 634 112
+ 13062 1
= 13063 17
imp 13064 89
all 13065
imp 13066 89
= 13063 5
imp 13068 89
all 13069
imp 13070 89
imp 108 13071
imp 13067 13072
all 13073
s 25
spec 125 169 2370
spec 13074 13075 13076
spec 13061 8 13077
= 169 13075
= 13017 1
imp 13080 13059
spec 110 169 2370
spec 13081 13075 13082
s 113
= 736 13084
spec 11 17 2370
spec 13085 1 13086
mp 13079 13083 13087
mp 13043 13078 13088
mp 1716 13089 2370
mp 13022 13039 13090
intro 13091
gen 13092
gen 13093
gen 13094
mp 1720 13016 13095
intro 13096
imp 974 89
all 13098
spec 888 5 2370
* 1 0
mul0 1
law 13102
imp 1305 1599
imp 1372 1666
imp 13105 89
imp 13106 89
imp 1348 13107
imp 13108 89
imp 13109 89
imp 1313 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 1311 13124
imp 13125 89
imp 13104 13126
imp 13127 89
imp 2693 191
imp 4362 6800
imp 13130 89
imp 13131 89
imp 7583 13132
imp 13133 89
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
imp 13143 89
all 13144
imp 13145 89
imp 2180 13146
imp 13147 89
imp 13129 13148
imp 13149 89
imp 13150 2313
imp 13151 89
imp 13152 89
imp 1660 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 2311 6033
imp 13162 89
imp 13163 89
imp 1372 13164
imp 13165 89
imp 13166 89
all 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13150 2312
imp 1660 13173
imp 13172 13174
all 13175
imp 6104 1460
imp 13177 89
imp 13178 89
imp 1565 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 1458 1590
imp 1249 13188
imp 13187 13189
all 13190
all 13191
= 2603 586
imp 13193 89
all 13194
imp 13195 89
imp 13196 191
= 1030 1036
imp 13198 89
all 13199
imp 13200 89
= 1035 1047
imp 2637 1437
imp 13203 89
imp 13204 89
imp 13202 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13201 13219
imp 13220 89
imp 13197 13221
imp 13222 89
imp 13223 1460
imp 13224 89
imp 13225 89
imp 1249 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
= 2215 127
imp 13235 89
all 13236
imp 13237 89
imp 13238 191
= 128 761
imp 13240 89
all 13241
imp 13242 89
= 1505 1179
imp 2263 1568
imp 13245 89
imp 13246 89
imp 13244 13247
imp 13248 89
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13243 13261
imp 13262 89
imp 13239 13263
imp 13264 89
imp 13265 1590
imp 1495 13266
imp 13234 13267
all 13268
all 13269
all 13270
spec 1597 112 2370
spec 13271 17 13272
spec 13192 5 13273
spec 13176 1 13274
spec 1593 0 13275
mp 13161 13276 2370
mp 974 13277 2370
imp 7493 1599
= 1601 761
imp 1541 1669
imp 13281 89
imp 13282 89
imp 13280 13283
imp 13284 89
imp 13285 89
all 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 7498 13297
imp 13298 89
imp 13279 13299
imp 13300 89
imp 7493 13301
spec 1692 112 2370
spec 13302 17 13303
mp 1305 13304 2370
mp 13128 13278 13305
subst 3274 13101 0 13103 13306
mp 1306 2370 13307
intro 13308
gen 13309
mp 13099 13100 13310
intro 13311
dne 13312
intro 13313
intro 13314
gen 13315
gen 13316
gen 13317
mp 1710 13097 13318
intro 13319
mp 1600 2370 13003
spec 181 5 2370
= 736 5
imp 13323 89
all 13324
imp 13325 89
imp 108 13326
imp 1267 13327
imp 108 7485
imp 6587 13329
all 13330
spec 125 6 2370
spec 13331 1 13332
spec 13328 5 13333
mp 186 13334 2370
mp 204 13335 2370
mp 8513 13322 13336
intro 13337
dne 13338
intro 13339
mp 1687 13321 13340
intro 13341
intro 13342
gen 13343
gen 13344
mp 1693 13320 13345
intro 13346
= 112 69
= 127 426
= 442 1
= 64 3136
= 2371 1224
imp 13352 89
all 13353
imp 13354 89
+ 1229 586
= 17 13356
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 13355 13361
imp 13362 89
imp 13363 89
imp 1221 13364
imp 13365 89
imp 13366 89
imp 254 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
imp 5704 3274
imp 1214 13376
imp 3161 104
imp 1565 13378
all 13379
spec 1013 442 2370
spec 13380 5 13381
spec 13377 112 13382
mp 1249 13383 2370
mp 13375 13384 2370
subst 2948 5 112 13385 3085
= 5353 3136
imp 1027 3199
imp 1112 5722
imp 13389 89
imp 13390 89
imp 1075 13391
imp 13392 89
imp 13393 89
imp 1037 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 1034 13408
imp 13409 89
imp 13388 13410
imp 13411 89
imp 2311 104
imp 7829 13413
imp 6104 104
imp 5654 13415
all 13416
= 2603 112
imp 13418 89
all 13419
imp 13420 89
imp 13421 1306
= 113 1036
imp 13423 89
all 13424
imp 13425 89
= 1312 1047
imp 2637 1381
imp 13428 89
imp 13429 89
imp 13427 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13426 13444
imp 13445 89
imp 13422 13446
imp 13447 89
imp 13421 191
imp 2637 1406
imp 13450 89
imp 13451 89
imp 13427 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13426 13466
imp 13467 89
imp 13449 13468
imp 13469 89
imp 13470 104
imp 13448 13471
all 13472
all 13473
spec 1432 586 2370
spec 13474 442 13475
spec 13417 1 13476
spec 13414 17 13477
mp 1458 13478 2370
mp 13412 13479 2370
subst 2377 1 17 13480 2679
refl 426
law 13482
subst 13387 17 1 13481 13483
subst 13351 112 5 13386 13484
subst 13350 59 426 13485 2370
intro 13486
mp 1459 2370 2370
intro 13488
intro 13489
mp 1461 2370 13490
intro 13491
dne 13492
mp 1459 13487 13493
intro 13494
mp 1458 2370 2370
intro 13496
intro 13497
mp 1461 2370 13498
intro 13499
dne 13500
mp 1458 13495 13501
intro 13502
mp 1462 2370 2370
intro 13504
intro 13505
mp 1464 2370 13506
intro 13507
dne 13508
mp 1462 13503 13509
intro 13510
intro 12926
intro 13512
mp 1464 2370 13513
intro 13514
dne 13515
mp 1249 13511 13516
intro 13517
mp 1465 13518 2370
mp 13349 2370 13519
intro 13520
gen 13521
mp 1467 2370 13522
intro 13523
dne 13524
mp 13348 2370 13525
intro 13526
gen 13527
mp 1470 2370 13528
intro 13529
dne 13530
intro 13531
intro 13532
intro 13533
gen 13534
gen 13535
gen 13536
gen 13537
gen 13538
mp 1598 13347 13539
intro 13540
= 127 112
imp 1146 89
all 13543
spec 888 17 2370
= 442 127
= 69 193
imp 13547 89
all 13548
= 59 0
imp 13550 89
spec 198 59 2370
= 0 59
spec 3205 59 3206
= 309 148
imp 13555 89
all 13556
imp 13557 89
imp 322 13558
imp 567 13559
spec 329 5 2370
spec 13560 1 13561
imp 3161 322
spec 1020 586 2370
spec 13563 5 13564
mp 1372 13565 2370
mp 318 13562 13566
spec 3232 1 3233
mp 1146 13568 2370
mp 322 13567 13569
mp 326 13554 13570
= 1 69
refl 59
law 13573
subst 13572 59 0 2370 13574
mp 13553 13571 13575
intro 13576
mp 13551 13552 13577
= 586 442
= 3248 3244
* 593 193
= 13581 3248
= 593 586
imp 13582 13583
* 761 193
= 13585 221
= 761 5
imp 13586 13587
all 13588
spec 229 586 2370
spec 13589 442 13590
spec 13584 1 13591
= 5388 3262
* 593 426
= 13594 1
* 426 593
= 13596 1
= 127 1
* 426 586
= 13599 1
* 586 426
= 1 13601
= 13601 1
* 586 11435
= 13604 1
* 17 5393
= 13606 70
refl 6282
law 13608
subst 13607 6281 6006 10057 13609
* 6227 17
spec 11216 17 11217
* 10043 112
= 13613 10109
refl 6295
law 13615
subst 13614 3834 6227 11223 13616
= 1 13613
spec 11230 17 11231
subst 13618 6295 6278 13619 13616
subst 13605 6295 13611 13617 13620
subst 13605 13611 6282 13612 13621
subst 13605 6282 10729 13610 13622
= 13601 3262
= 331 10109
spec 66 17 2370
spec 13625 5 13626
refl 6221
law 13628
subst 13624 69 6231 13627 13629
subst 13603 6278 10729 13623 13630
subst 13602 6221 10729 13631 13629
* 17 331
= 11438 13633
spec 6251 17 6252
spec 13634 442 13635
= 13599 3278
refl 6238
law 13638
subst 13637 69 6231 13627 13639
subst 13600 11801 10729 13636 13640
subst 13600 10729 6221 13632 13641
= 1 13599
= 2839 761
= 2870 794
* 331 586
= 13646 127
imp 2348 13647
imp 5680 13648
imp 5772 13649
imp 13645 13650
imp 10340 13651
+ 794 586
= 13653 1036
= 2215 1050
imp 13655 89
all 13656
imp 13657 89
+ 1055 761
= 17 13659
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
imp 13658 13664
imp 13665 89
imp 13666 89
imp 1045 13667
imp 13668 89
imp 13669 89
imp 254 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
= 5812 442
imp 5704 13679
imp 1112 13680
imp 13678 13681
imp 13654 13682
imp 10380 13683
all 13684
+ 1036 593
= 13686 1179
imp 3161 1148
imp 2287 13688
imp 2263 13689
imp 13687 13690
imp 10420 13691
all 13692
all 13693
imp 4870 4374
* 59 1047
= 13696 17
imp 13697 89
imp 1146 13698
imp 13699 89
imp 13700 89
imp 3701 13701
imp 13702 89
imp 13703 89
imp 3335 13704
imp 13705 89
imp 13706 89
imp 4872 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
imp 3461 13721
imp 13722 89
imp 13695 13723
imp 13724 89
imp 1146 10272
imp 4866 13726
imp 2525 13727
imp 5630 13728
imp 13725 13729
all 13730
all 13731
all 13732
imp 4950 1028
imp 3877 1152
imp 13735 89
imp 13736 89
imp 3527 13737
imp 13738 89
imp 13739 89
imp 4952 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 3637 13754
imp 13755 89
imp 13734 13756
imp 13757 89
imp 2449 1252
imp 2637 13759
imp 5046 13760
imp 13758 13761
all 13762
all 13763
all 13764
all 13765
= 3702 586
imp 13767 89
all 13768
imp 13769 89
imp 13770 1028
= 1030 1038
imp 13772 89
all 13773
imp 13774 89
= 1035 2526
imp 3738 1155
imp 13777 89
imp 13778 89
imp 13776 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13775 13793
imp 13794 89
imp 13771 13795
imp 13796 89
= 1177 1076
imp 5811 1253
imp 13798 13799
imp 13797 13800
all 13801
all 13802
all 13803
all 13804
all 13805
spec 1262 761 2370
spec 13806 593 13807
spec 13766 442 13808
spec 13733 127 13809
spec 13694 112 13810
spec 13685 17 13811
spec 13652 5 13812
mp 10300 13813 2370
mp 13644 13814 2370
mp 5680 13815 2370
mp 1348 13816 2370
mp 1660 13817 2370
subst 13643 6238 112 13818 13639
subst 13598 6238 6221 13642 13819
imp 5623 3638
imp 4866 10316
imp 13822 89
imp 13823 89
imp 2525 13824
imp 13825 89
imp 13826 89
imp 5630 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
all 13839
imp 13840 89
imp 5628 13841
imp 13842 89
imp 13821 13843
imp 13844 89
imp 5715 3849
imp 2449 10356
imp 13847 89
imp 13848 89
imp 2637 13849
imp 13850 89
imp 13851 89
imp 5046 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 4821 13866
imp 13867 89
imp 13846 13868
imp 13869 89
* 331 593
= 13871 127
imp 2348 13872
imp 5680 13873
imp 5772 13874
imp 13645 13875
imp 13870 13876
imp 5785 5213
imp 2561 10396
imp 13879 89
imp 13880 89
imp 5811 13881
imp 13882 89
imp 13883 89
imp 5787 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
imp 4831 13898
imp 13899 89
imp 13878 13900
imp 13901 89
= 1147 442
imp 5704 13903
imp 1112 13904
imp 13678 13905
imp 13654 13906
imp 13902 13907
all 13908
imp 4759 4374
imp 3042 13701
imp 13911 89
imp 13912 89
imp 4785 13913
imp 13914 89
imp 13915 89
imp 4761 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 3445 13930
imp 13931 89
imp 13910 13932
imp 13933 89
imp 3161 10272
imp 2287 13935
imp 2263 13936
imp 13687 13937
imp 13934 13938
all 13939
all 13940
imp 4870 4390
* 59 1076
= 13943 17
imp 13944 89
imp 1146 13945
imp 13946 89
imp 13947 89
imp 3701 13948
imp 13949 89
imp 13950 89
imp 3335 13951
imp 13952 89
imp 13953 89
imp 4872 13954
imp 13955 89
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 3461 13968
imp 13969 89
imp 13942 13970
imp 13971 89
imp 1146 10312
imp 4866 13973
imp 2525 13974
imp 5630 13975
imp 13972 13976
all 13977
all 13978
all 13979
spec 13766 586 13808
spec 13980 127 13981
spec 13941 112 13982
spec 13909 17 13983
spec 13877 5 13984
mp 13845 13985 2370
mp 13644 13986 2370
mp 5680 13987 2370
mp 1348 13988 2370
mp 1660 13989 2370
subst 13597 112 6221 13820 13990
= 1 13596
* 6231 586
spec 13634 586 13635
= 13596 4752
refl 11865
law 13996
subst 13995 69 6231 13627 13997
subst 13597 13993 11795 13994 13998
subst 13992 11865 11795 13999 13997
* 586 6231
* 593 11435
= 14002 1
* 5 10043
* 17 5419
= 14005 70
refl 14004
law 14007
subst 14006 10043 3272 10051 14008
* 11241 17
spec 11409 17 11410
* 6301 17
* 11513 112
= 14013 10109
refl 14012
law 14015
subst 14014 6301 11241 11519 14016
= 1 14013
spec 11652 17 11653
subst 14018 14012 14001 14019 14016
subst 14003 14012 14010 14017 14020
subst 14003 14010 14004 14011 14021
subst 14003 14004 11795 14009 14022
= 13594 5388
* 586 69
refl 14025
law 14026
subst 14024 69 6231 13627 14027
subst 13595 14001 11795 14023 14028
subst 13595 11795 11865 14000 14029
subst 13595 11865 6221 13991 14030
subst 13593 69 193 2370 14031
mp 13580 13592 14032
mp 13579 2370 14033
intro 14034
gen 14035
mp 13549 13578 14036
intro 14037
dne 14038
mp 13546 2370 14039
intro 14040
gen 14041
mp 13544 13545 14042
intro 14043
dne 14044
mp 13542 2370 14045
intro 14046
gen 14047
mp 5575 5576 14048
intro 14049
dne 14050
mp 7476 2370 14051
intro 14052
gen 14053
mp 5575 5576 14054
intro 14055
dne 14056
mp 37 2370 14057
intro 14058
gen 14059
mp 1310 7502 14060
intro 14061
dne 14062
mp 104 2370 14063
intro 14064
spec 8419 1 8420
mp 1305 14066 2370
mp 1427 14067 2370
subst 2377 1 0 14068 2679
subst 3274 0 1 14069 8423
mp 104 2370 14070
intro 14071
mp 7475 14065 14072
intro 14073
dne 14074
intro 14075
intro 14076
gen 14077
gen 14078
gen 14079
gen 14080
mp 1433 13541 14081
intro 14082
mp 1268 2370 2370
intro 14084
intro 14085
mp 1295 2370 14086
intro 14087
dne 14088
mp 1267 14089 2370
intro 14090
intro 14091
gen 14092
gen 14093
gen 14094
mp 1301 14083 14095
intro 14096
mp 1173 2370 2370
intro 14098
intro 14099
mp 1175 2370 14100
intro 14101
dne 14102
mp 1034 14103 12807
= 6238 112
= 13599 127
* 3136 593
= 14107 442
* 3165 761
= 14109 586
* 3194 794
= 14111 1
= 1 593
= 2489 1050
imp 14114 89
all 14115
imp 14116 89
+ 1055 794
= 17 14118
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
imp 14117 14123
imp 14124 89
imp 14125 89
imp 1045 14126
imp 14127 89
imp 14128 89
imp 254 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
= 2603 2238
imp 14138 89
all 14139
imp 14140 89
+ 2243 1036
= 17 14142
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 14141 14147
imp 14148 89
imp 14149 89
imp 2235 14150
imp 14151 89
imp 14152 89
imp 254 14153
imp 14154 89
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
all 14159
imp 14160 89
imp 3624 2907
imp 14161 14162
imp 3833 104
imp 2449 14164
all 14165
spec 1013 1036 2370
spec 14166 586 14167
spec 14163 17 14168
mp 14137 14169 2370
mp 1075 14170 2370
refl 586
law 14172
subst 14113 586 17 14171 14173
* 6239 794
= 14175 112
= 1 586
= 2215 1087
imp 14178 89
all 14179
imp 14180 89
+ 1092 761
= 17 14182
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 14181 14187
imp 14188 89
imp 14189 89
imp 1083 14190
imp 14191 89
imp 14192 89
imp 254 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
imp 14198 89
all 14199
imp 14200 89
= 586 1
imp 4933 14202
imp 14137 14203
imp 3624 104
imp 4866 14205
all 14206
spec 1013 794 2370
spec 14207 442 14208
spec 14204 5 14209
mp 14201 14210 2370
mp 1112 14211 2370
refl 442
law 14213
subst 14177 442 5 14212 14214
* 70 794
= 14216 112
= 1 442
= 1023 1323
imp 14219 89
all 14220
imp 14221 89
+ 1328 593
= 17 14223
imp 14224 89
all 14225
imp 14226 89
imp 14227 89
imp 14222 14228
imp 14229 89
imp 14230 89
imp 1320 14231
imp 14232 89
imp 14233 89
imp 254 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
= 2215 1516
imp 14243 89
all 14244
imp 14245 89
+ 1521 761
= 17 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 14246 14252
imp 14253 89
imp 14254 89
imp 1513 14255
imp 14256 89
imp 14257 89
imp 254 14258
imp 14259 89
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 5867 13350
imp 14266 14267
imp 3190 104
imp 1112 14269
all 14270
spec 1013 593 2370
spec 14271 127 14272
spec 14268 1 14273
mp 14242 14274 2370
imp 585 293
all 14276
all 14277
* 376 5
s 14279
= 633 14280
imp 14281 89
all 14282
imp 14283 89
* 1 14280
+ 14285 127
= 17 14286
imp 14287 89
all 14288
imp 14289 89
imp 14290 89
imp 14284 14291
imp 14292 89
imp 14293 89
imp 14278 14294
imp 14295 89
imp 14296 89
imp 254 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
+ 794 593
= 1035 14306
+ 1 127
= 14308 2872
= 127 761
imp 14309 14310
= 5209 13
= 442 5
imp 14312 14313
all 14314
spec 46 112 2370
spec 14315 593 14316
spec 14311 794 14317
+ 1036 127
= 14319 1
+ 1036 761
= 1 14321
refl 14306
law 14323
subst 14322 14306 1036 2370 14324
subst 14320 1036 14306 14325 2370
mp 14307 14318 14326
subst 14305 112 593 14327 2370
mp 3161 14275 14328
refl 127
law 14330
subst 14218 127 1 14329 14331
subst 14217 1 127 14332 2370
subst 14176 5 442 14215 14333
subst 14112 17 586 14174 14334
intro 14335
mp 1148 2370 2370
intro 14337
intro 14338
mp 1150 2370 14339
intro 14340
dne 14341
mp 1148 14336 14342
intro 14343
intro 12927
intro 14345
mp 1150 2370 14346
intro 14347
dne 14348
mp 1146 14344 14349
intro 14350
mp 1151 2370 2370
intro 14352
intro 14353
mp 1153 2370 14354
intro 14355
dne 14356
mp 1151 14351 14357
intro 14358
mp 1112 2370 2370
intro 14360
intro 14361
mp 1153 2370 14362
intro 14363
dne 14364
mp 1112 14359 14365
intro 14366
mp 1154 2370 2370
intro 14368
intro 14369
mp 1156 2370 14370
intro 14371
dne 14372
mp 1154 14367 14373
intro 14374
mp 1075 2370 2370
intro 14376
intro 14377
mp 1156 2370 14378
intro 14379
dne 14380
mp 1075 14375 14381
intro 14382
mp 1157 2370 2370
intro 14384
intro 14385
mp 1159 2370 14386
intro 14387
dne 14388
mp 1157 14383 14389
intro 14390
mp 1037 2370 2370
intro 14392
intro 14393
mp 1159 2370 14394
intro 14395
dne 14396
mp 1037 14391 14397
intro 14398
mp 1160 14399 2370
mp 14110 2370 14400
intro 14401
gen 14402
mp 1162 2370 14403
intro 14404
dne 14405
mp 14108 2370 14406
intro 14407
gen 14408
mp 1165 2370 14409
intro 14410
dne 14411
mp 14106 2370 14412
intro 14413
gen 14414
mp 1168 2370 14415
intro 14416
dne 14417
mp 14105 2370 14418
intro 14419
gen 14420
mp 1171 14104 14421
intro 14422
dne 14423
intro 14424
intro 14425
intro 14426
intro 14427
intro 14428
gen 14429
gen 14430
gen 14431
gen 14432
gen 14433
gen 14434
gen 14435
mp 1263 14097 14436
intro 14437
imp 940 322
all 14439
imp 1020 14440
all 14441
imp 913 322
all 14443
ind 1020
spec 915 1 2370
mp 913 14446 2370
subst 2377 1 51 14447 2679
spec 313 0 2370
subst 322 51 1 14448 14449
intro 14450
gen 14451
mp 14444 14445 14452
= 169 1022
imp 14454 89
all 14455
imp 14456 89
imp 14457 293
all 14458
all 14459
* 1927 5
s 14461
= 736 14462
imp 14463 89
all 14464
imp 14465 89
* 1 14462
+ 14467 112
= 17 14468
imp 14469 89
all 14470
imp 14471 89
imp 14472 89
imp 14466 14473
imp 14474 89
imp 14475 89
imp 14460 14476
imp 14477 89
imp 14478 89
imp 254 14479
imp 14480 89
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
= 5 381
imp 14488 89
imp 1146 14489
imp 14490 89
imp 14491 89
all 14492
imp 14493 89
imp 14487 14494
spec 984 5 2370
spec 14495 1 14496
mp 940 14497 2370
subst 2948 5 975 2370 3085
= 309 376
imp 14500 89
all 14501
imp 14502 89
= 309 632
imp 14504 89
all 14505
imp 14506 89
= 309 639
imp 14508 89
all 14509
imp 14510 89
imp 322 14511
imp 14507 14512
spec 329 168 2370
spec 14513 1 14514
spec 313 17 2370
mp 14503 14515 14516
imp 1146 322
spec 14518 1 2370
mp 974 14519 2370
mp 322 14517 14520
subst 322 975 5 14499 14521
intro 14522
mp 976 2370 2370
intro 14524
intro 14525
mp 978 2370 14526
intro 14527
dne 14528
mp 976 14523 14529
intro 14530
mp 974 2370 2370
intro 14532
intro 14533
mp 978 2370 14534
intro 14535
dne 14536
mp 974 14531 14537
intro 14538
mp 979 14539 2370
mp 318 2370 14540
intro 14541
gen 14542
mp 981 14498 14543
intro 14544
dne 14545
intro 14546
gen 14547
intro 14548
gen 14549
mp 14442 14453 14550
mp 1021 14438 14551
intro 14552
imp 204 89
spec 236 1 2370
spec 235 5 14555
mp 14554 14556 2370
mp 186 2370 14557
intro 14558
dne 14559
intro 14560
gen 14561
gen 14562
mp 1018 14553 14563
intro 14564
= 633 14462
imp 14566 89
all 14567
imp 14568 89
+ 14467 127
= 17 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14569 14575
imp 14576 89
imp 14577 89
imp 14460 14578
imp 14579 89
imp 14580 89
imp 254 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
imp 14487 104
imp 14589 14590
all 14591
all 14592
imp 1013 14593
all 14594
imp 913 104
imp 1798 14596
all 14597
all 14598
ind 1013
spec 915 5 2370
mp 1798 14601 2370
subst 3274 51 1 14448 14602
intro 14603
intro 14604
gen 14605
gen 14606
mp 14599 14600 14607
= 17 381
imp 14609 89
imp 1146 14610
imp 14611 89
imp 14612 89
all 14613
= 169 1222
imp 14615 89
all 14616
imp 14617 89
imp 14618 293
all 14619
all 14620
* 6750 5
s 14622
= 736 14623
imp 14624 89
all 14625
imp 14626 89
* 1 14623
+ 14628 112
= 17 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14627 14634
imp 14635 89
imp 14636 89
imp 14621 14637
imp 14638 89
imp 14639 89
imp 254 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
= 5 642
imp 14649 89
imp 3231 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 14648 14655
spec 984 17 2370
spec 14656 5 14657
mp 14589 14658 2370
= 17 642
imp 14660 89
imp 3231 14661
imp 14662 89
imp 14663 89
all 14664
= 633 14623
imp 14666 89
all 14667
imp 14668 89
+ 14628 127
= 17 14670
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 14669 14675
imp 14676 89
imp 14677 89
imp 14621 14678
imp 14679 89
imp 14680 89
imp 254 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
imp 14686 89
all 14687
imp 14688 89
= 169 1187
imp 14690 89
all 14691
imp 14692 89
imp 14693 293
all 14694
all 14695
* 7125 5
s 14697
= 736 14698
imp 14699 89
all 14700
imp 14701 89
* 1 14698
+ 14703 112
= 17 14704
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 14702 14709
imp 14710 89
imp 14711 89
imp 14696 14712
imp 14713 89
imp 14714 89
imp 254 14715
imp 14716 89
imp 14717 89
all 14718
imp 14719 89
imp 14720 89
all 14721
imp 14722 89
= 5 8865
imp 14724 89
imp 2348 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14723 14730
spec 984 112 2370
spec 14731 5 14732
mp 14689 14733 2370
= 9998 1
mp 14660 2370 2370
intro 14736
intro 14737
mp 14662 2370 14738
intro 14739
dne 14740
subst 2689 17 642 14741 2941
= 9998 8865
imp 2348 3274
imp 1626 14744
imp 5704 104
imp 1372 14746
all 14747
spec 14748 5 2370
spec 14745 1 14749
= 112 639
imp 14751 89
imp 1660 14752
mp 1660 2370 2370
intro 14754
intro 14755
mp 14753 2370 14756
intro 14757
dne 14758
mp 1660 14750 14759
mp 3231 2370 2370
intro 14761
intro 14762
mp 14662 2370 14763
intro 14764
dne 14765
mp 3231 14760 14766
refl 639
law 14768
subst 14743 5 1 14767 14769
subst 14735 642 17 14742 14770
mp 14751 2370 2370
intro 14772
intro 14773
mp 14753 2370 14774
intro 14775
dne 14776
subst 13598 639 17 14771 14777
mp 7476 2370 14778
intro 14779
gen 14780
mp 14665 14734 14781
intro 14782
dne 14783
mp 37 2370 14784
intro 14785
gen 14786
mp 14614 14659 14787
intro 14788
dne 14789
intro 14790
intro 14791
gen 14792
gen 14793
intro 14794
gen 14795
mp 14595 14608 14796
mp 1014 14565 14797
intro 14798
imp 14614 89
= 112 642
imp 14801 89
imp 3231 14802
imp 14803 89
imp 14804 89
all 14805
imp 14806 89
s 9998
= 7 14808
imp 14809 89
all 14810
imp 14811 89
* 1 14808
+ 14813 5
= 112 14814
imp 14815 89
all 14816
imp 14817 89
imp 14818 89
imp 14812 14819
imp 14820 89
imp 14821 89
all 14822
= 442 266
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 264 14828
imp 14829 89
imp 14830 89
all 14831
imp 14832 89
all 14833
spec 413 5 2370
spec 14834 1 14835
spec 411 112 14836
= 127 8865
imp 14838 89
imp 2348 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
spec 14842 1 2370
= 127 247
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
imp 245 14850
imp 14851 89
= 586 266
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
imp 264 14857
imp 14858 89
= 586 285
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 283 14864
imp 14865 89
imp 14859 14866
imp 1116 14867
all 14868
all 14869
= 169 1121
imp 14871 89
all 14872
imp 14873 89
+ 1126 17
= 127 14875
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 14874 14880
imp 14881 89
imp 14882 89
imp 14870 14883
imp 14884 89
imp 14885 89
imp 14852 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
spec 3229 17 2370
s 10023
= 239 14893
imp 14894 89
all 14895
imp 14896 89
* 1 14893
+ 14898 51
= 112 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14897 14904
imp 14905 89
* 277 127
s 14907
= 276 14908
imp 14909 89
all 14910
imp 14911 89
* 1 14908
+ 14913 274
= 442 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14912 14919
imp 14920 89
imp 818 14921
imp 944 14922
all 14923
all 14924
imp 14925 14822
imp 14926 89
imp 14927 89
imp 14906 14928
imp 14929 89
spec 14889 5 2370
mp 14906 2370 2370
= 7 458
imp 14933 89
all 14934
imp 14935 89
* 1 458
+ 14937 5
= 586 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 14936 14943
imp 14944 89
+ 14280 1
* 6347 442
s 14947
= 14946 14948
imp 14949 89
all 14950
imp 14951 89
* 1 14948
+ 14953 14279
= 586 14954
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 14952 14959
imp 14960 89
imp 14945 14961
imp 7271 14962
* 277 586
s 14964
= 276 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 274
= 593 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
imp 602 14978
imp 14693 14979
all 14980
spec 14981 5 2370
spec 14963 1 14982
= 2221 1022
imp 14984 89
all 14985
imp 14986 89
imp 2892 13326
imp 7238 14988
spec 13331 586 13332
spec 14989 844 14990
mp 944 14991 2370
spec 102 586 2370
mp 14987 14992 14993
mp 14457 14983 14994
mp 818 14995 2370
intro 14996
intro 14997
gen 14998
gen 14999
mp 14925 2370 15000
mp 14821 15001 2370
intro 15002
mp 14927 14932 15003
intro 15004
mp 14930 14931 15005
intro 15006
mp 14891 14892 15007
intro 15008
mp 3231 2370 15009
+ 949 1
* 1927 17
s 15012
= 15011 15013
imp 15014 89
all 15015
imp 15016 89
* 1 15013
+ 15018 948
= 112 15019
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 15017 15024
imp 15025 89
= 633 15013
imp 15027 89
all 15028
imp 15029 89
+ 15018 127
= 112 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15030 15036
imp 15037 89
* 6750 112
s 15039
= 1046 15040
imp 15041 89
all 15042
imp 15043 89
* 1 15040
+ 15045 442
= 127 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15044 15051
imp 15052 89
= 7 15040
imp 15054 89
all 15055
imp 15056 89
+ 15045 5
= 127 15058
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 15057 15063
imp 15064 89
imp 15065 13598
imp 15053 15066
* 7125 127
s 15068
= 169 15069
imp 15070 89
all 15071
imp 15072 89
* 1 15069
+ 15074 17
= 442 15075
imp 15076 89
all 15077
imp 15078 89
imp 15079 89
imp 15073 15080
imp 15081 89
= 7 15069
imp 15083 89
all 15084
imp 15085 89
+ 15074 5
= 442 15087
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 15086 15092
imp 15093 89
imp 15094 104
imp 15082 15095
all 15096
= 169 458
imp 15098 89
all 15099
imp 15100 89
+ 14937 17
= 586 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15101 15107
imp 15108 89
imp 14945 104
imp 15109 15110
all 15111
all 15112
= 593 536
imp 15114 89
all 15115
imp 15116 89
imp 15117 89
imp 534 15118
imp 15119 89
= 593 688
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 687 15125
imp 15126 89
imp 15127 104
imp 15120 15128
all 15129
all 15130
all 15131
spec 701 17 2370
spec 15132 5 15133
spec 15113 632 15134
spec 15097 112 15135
spec 15067 642 15136
mp 15038 15137 2370
= 1046 634
imp 15139 89
all 15140
imp 15141 89
= 2371 844
imp 15143 89
all 15144
imp 15145 89
s 10001
= 7 15147
imp 15148 89
all 15149
imp 15150 89
* 1 15147
+ 15152 5
= 127 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15151 15158
imp 15159 89
+ 1121 1
= 15161 15040
imp 15162 89
all 15163
imp 15164 89
+ 15045 1120
= 127 15166
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 15165 15171
imp 15172 89
imp 15160 15173
imp 15146 15174
imp 14457 14922
all 15176
spec 15177 127 2370
spec 15175 1 15178
spec 92 632 2370
mp 15142 15179 15180
mp 14821 15181 2370
mp 15026 15138 15182
mp 14801 15010 15183
intro 15184
mp 14804 14845 15185
intro 15186
mp 14844 2370 15187
intro 15188
gen 15189
mp 14823 14837 15190
intro 15191
dne 15192
intro 15193
mp 928 2370 2370
intro 15195
intro 15196
mp 930 2370 15197
intro 15198
dne 15199
mp 928 15194 15200
intro 15201
mp 851 2370 2370
intro 15203
intro 15204
mp 930 2370 15205
intro 15206
dne 15207
mp 851 15202 15208
intro 15209
mp 931 2370 2370
intro 15211
intro 15212
mp 933 2370 15213
intro 15214
dne 15215
mp 931 15210 15216
intro 15217
mp 254 2370 2370
intro 15219
intro 15220
mp 933 2370 15221
intro 15222
dne 15223
mp 254 15218 15224
intro 15225
mp 934 15226 2370
mp 14807 2370 15227
intro 15228
gen 15229
mp 936 2370 15230
intro 15231
dne 15232
mp 14800 2370 15233
intro 15234
gen 15235
mp 939 2370 15236
intro 15237
dne 15238
intro 15239
gen 15240
gen 15241
mp 985 14799 15242
intro 15243
= 5 51
= 17 51
= 633 14893
imp 15247 89
all 15248
imp 15249 89
+ 14898 127
= 112 15251
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 15250 15256
imp 15257 89
= 7 14893
imp 15259 89
all 15260
imp 15261 89
+ 14898 5
= 112 15263
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
imp 15262 15268
imp 15269 89
imp 15270 7480
imp 15258 15271
s 10026
= 169 15273
imp 15274 89
all 15275
imp 15276 89
* 1 15273
+ 15278 17
= 127 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 15277 15284
imp 15285 89
= 7 15273
imp 15287 89
all 15288
imp 15289 89
+ 15278 5
= 127 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15290 15296
imp 15297 89
imp 15298 104
imp 15286 15299
all 15300
= 586 536
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
imp 534 15306
imp 15307 89
= 586 688
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 687 15313
imp 15314 89
imp 15315 104
imp 15308 15316
all 15317
all 15318
all 15319
spec 701 5 2370
spec 15320 1 15321
spec 699 0 15322
spec 15301 17 15323
spec 15272 51 15324
mp 901 15325 2370
mp 254 15326 2370
intro 15327
mp 901 2370 2370
intro 15329
intro 15330
mp 903 2370 15331
intro 15332
dne 15333
mp 901 15328 15334
intro 15335
mp 296 2370 2370
intro 15337
intro 15338
mp 903 2370 15339
intro 15340
dne 15341
mp 296 15336 15342
intro 15343
mp 904 2370 2370
intro 15345
intro 15346
mp 906 2370 15347
intro 15348
dne 15349
mp 904 15344 15350
intro 15351
mp 906 2370 15221
intro 15353
dne 15354
mp 254 15352 15355
intro 15356
mp 907 15357 2370
mp 15246 2370 15358
intro 15359
gen 15360
mp 909 2370 15361
intro 15362
dne 15363
mp 15245 2370 15364
intro 15365
gen 15366
mp 912 2370 15367
intro 15368
dne 15369
intro 15370
gen 15371
mp 916 15244 15372
intro 15373
imp 940 89
all 15375
imp 15376 89
imp 888 15377
all 15378
imp 913 89
all 15380
imp 15381 89
ind 888
spec 15380 51 2370
mp 308 15384 2370
intro 15385
mp 15382 15383 15386
imp 14487 89
all 15388
imp 15389 89
spec 15388 58 2370
* 634 112
s 15392
+ 15393 1
= 15394 14462
imp 15395 89
all 15396
imp 15397 89
+ 14467 15392
= 17 15399
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 15398 15404
imp 15405 89
imp 15406 89
imp 14460 15407
imp 15408 89
imp 15409 89
imp 254 15410
imp 15411 89
imp 15412 89
all 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 974 15418
spec 884 5 2370
spec 15419 1 15420
mp 843 15421 2370
mp 882 15391 15422
intro 15423
mp 15390 2370 15424
intro 15425
gen 15426
mp 887 2370 15427
intro 15428
dne 15429
intro 15430
gen 15431
mp 15379 15387 15432
mp 889 15374 15433
intro 15434
* 634 127
s 15436
+ 15437 1
= 15438 14462
imp 15439 89
all 15440
imp 15441 89
+ 14467 15436
= 17 15443
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 15442 15448
imp 15449 89
imp 15450 89
imp 14460 15451
imp 15452 89
imp 15453 89
imp 254 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
* 844 442
s 15463
+ 15464 1
= 15465 14623
imp 15466 89
all 15467
imp 15468 89
+ 14628 15463
= 17 15470
imp 15471 89
all 15472
imp 15473 89
imp 15474 89
imp 15469 15475
imp 15476 89
imp 15477 89
imp 14621 15478
imp 15479 89
imp 15480 89
imp 254 15481
imp 15482 89
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
all 15487
imp 15488 89
= 7 455
imp 15490 89
all 15491
imp 15492 89
* 1 455
+ 15494 5
= 586 15495
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
imp 15493 15500
imp 15501 89
imp 15502 273
imp 14618 15503
all 15504
all 15505
imp 15506 89
imp 15477 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 15512 89
all 15513
imp 602 273
imp 14693 15515
all 15516
all 15517
imp 15518 89
imp 14711 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
* 376 17
= 794 763
imp 15529 89
all 15530
imp 15531 89
imp 15532 89
imp 760 15533
imp 15534 89
imp 15535 273
imp 754 15536
all 15537
all 15538
imp 15539 89
imp 750 15540
imp 15541 89
imp 15542 89
all 15543
imp 15544 89
imp 15545 89
all 15546
imp 15547 89
all 15548
all 15549
spec 786 5 2370
spec 15550 1 15551
spec 784 376 15552
spec 15527 15528 15553
* 1022 586
s 15555
+ 15556 1
= 15557 14698
imp 15558 89
all 15559
imp 15560 89
+ 14703 15555
= 17 15562
imp 15563 89
all 15564
imp 15565 89
imp 15566 89
imp 15561 15567
imp 15568 89
imp 15569 89
imp 14696 15570
imp 15571 89
imp 15572 89
imp 254 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 89
all 15579
imp 15580 89
* 1222 593
s 15582
+ 15583 1
= 15584 7381
imp 15585 89
all 15586
imp 15587 89
+ 7386 15582
= 17 15589
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
imp 15588 15594
imp 15595 89
imp 15596 89
imp 7379 15597
imp 15598 89
imp 15599 89
imp 254 15600
imp 15601 89
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
= 112 247
imp 15609 89
all 15610
imp 15611 89
imp 15612 89
imp 245 15613
imp 15614 89
= 442 285
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 283 15620
imp 15621 89
imp 14830 15622
imp 14693 15623
all 15624
all 15625
= 112 15562
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 15561 15631
imp 15632 89
imp 15633 89
imp 15626 15634
imp 15635 89
imp 15636 89
imp 15615 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
spec 15606 5 2370
spec 15640 1 2370
= 239 15273
imp 15645 89
all 15646
imp 15647 89
+ 15278 51
= 127 15649
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 15648 15654
imp 15655 89
= 309 844
imp 15657 89
all 15658
imp 15659 89
= 309 1022
imp 15661 89
all 15662
imp 15663 89
* 51 127
s 15665
= 7 15666
imp 15667 89
all 15668
imp 15669 89
* 1 15666
+ 15671 5
= 442 15672
imp 15673 89
all 15674
imp 15675 89
imp 15676 89
imp 15670 15677
imp 15678 89
imp 15679 15270
imp 15664 15680
spec 15505 0 2370
spec 15681 51 15682
spec 313 442 2370
mp 15660 15683 15684
mp 15656 15685 2370
mp 254 2370 15686
= 5 593
imp 15688 89
* 277 442
s 15690
= 276 15691
imp 15692 89
all 15693
imp 15694 89
* 1 15691
+ 15696 274
= 586 15697
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
imp 15695 15702
imp 15703 89
= 7362 1222
imp 15705 89
all 15706
imp 15707 89
= 6348 1187
imp 15709 89
all 15710
imp 15711 89
* 6347 586
s 15713
= 7 15714
imp 15715 89
all 15716
imp 15717 89
* 1 15714
+ 15719 5
= 593 15720
imp 15721 89
all 15722
imp 15723 89
imp 15724 89
imp 15718 15725
imp 15726 89
* 6347 127
s 15728
= 7 15729
imp 15730 89
all 15731
imp 15732 89
* 1 15729
+ 15734 5
= 442 15735
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
imp 15733 15740
imp 15741 89
imp 15727 15742
imp 15712 15743
imp 770 15502
imp 7376 15745
all 15746
spec 15747 6 2370
spec 15744 58 15748
= 6348 6
imp 15750 89
all 15751
imp 15752 89
imp 13326 15753
spec 175 6 2370
spec 15754 593 15755
mp 1116 15756 2370
mp 15708 15749 15757
= 736 794
imp 15759 89
all 15760
imp 15761 89
* 376 586
s 15763
= 7 15764
imp 15765 89
all 15766
imp 15767 89
* 1 15764
+ 15769 5
= 593 15770
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
imp 15768 15775
imp 15776 89
= 14946 15714
imp 15778 89
all 15779
imp 15780 89
+ 15719 14279
= 593 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 15781 15787
imp 15788 89
imp 15777 15789
imp 15762 15790
* 277 593
s 15792
= 276 15793
imp 15794 89
all 15795
imp 15796 89
* 1 15793
+ 15798 274
= 761 15799
imp 15800 89
all 15801
imp 15802 89
imp 15803 89
imp 15797 15804
imp 15805 89
imp 770 15806
imp 1218 15807
all 15808
spec 15809 5 2370
spec 15791 1 15810
mp 1116 15811 2370
all 15747
imp 2050 804
all 15814
all 15815
= 736 1187
imp 15817 89
all 15818
imp 15819 89
imp 695 15777
imp 15820 15821
imp 15816 15822
* 168 794
s 15824
= 7 15825
imp 15826 89
all 15827
imp 15828 89
* 1 15825
+ 15830 5
= 1036 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15829 15836
imp 15837 89
imp 15838 770
imp 1871 15839
all 15840
all 15841
imp 15502 770
imp 7376 15843
imp 15842 15844
all 15845
* 168 1036
s 15847
= 7 15848
imp 15849 89
all 15850
imp 15851 89
* 1 15848
+ 15853 5
= 1179 15854
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 15852 15859
imp 15860 89
imp 15861 803
imp 585 15862
all 15863
all 15864
imp 602 803
imp 811 15866
imp 15865 15867
all 15868
all 15869
* 168 1179
s 15871
= 7 15872
imp 15873 89
all 15874
imp 15875 89
* 1 15872
+ 15877 5
= 1084 15878
imp 15879 89
all 15880
imp 15881 89
imp 15882 89
imp 15876 15883
imp 15884 89
= 1036 595
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 592 15890
imp 15891 89
imp 15885 15892
imp 585 15893
all 15894
all 15895
= 761 714
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 712 15901
imp 15902 89
imp 15903 15838
imp 811 15904
imp 15896 15905
all 15906
all 15907
all 15908
* 168 1084
s 15910
= 7 15911
imp 15912 89
all 15913
imp 15914 89
* 1 15911
+ 15916 5
= 1047 15917
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
imp 15915 15922
imp 15923 89
imp 15924 602
imp 585 15925
all 15926
all 15927
imp 818 15861
imp 811 15929
imp 15928 15930
all 15931
all 15932
all 15933
all 15934
= 1076 796
imp 15936 89
all 15937
imp 15938 89
imp 15939 89
imp 793 15940
imp 15941 89
imp 15942 602
imp 585 15943
all 15944
all 15945
= 1084 595
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 592 15951
imp 15952 89
imp 818 15953
imp 811 15954
imp 15946 15955
all 15956
all 15957
all 15958
all 15959
all 15960
spec 827 442 2370
spec 15961 127 15962
spec 15935 112 15963
spec 15909 17 15964
spec 15870 1022 15965
spec 15846 5 15966
spec 15823 1 15967
mp 15813 15968 2370
mp 14618 15969 2370
mp 273 15970 2370
mp 15502 15812 15971
mp 15704 15758 15972
intro 15973
imp 3274 89
imp 15975 13326
imp 121 15976
spec 210 5 2370
spec 15977 593 15978
= 736 6
imp 15980 89
all 15981
imp 15982 89
imp 15983 121
spec 345 5 2370
spec 15984 593 15985
mp 14618 15986 2370
mp 3119 15979 15987
mp 15689 15988 2370
mp 1116 15974 15989
mp 292 2370 15990
intro 15991
* 6 17
s 15993
+ 15994 1
s 6
* 15996 127
s 15997
= 15995 15998
imp 15999 89
all 16000
imp 16001 89
* 1 15998
+ 16003 15993
= 442 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16002 16009
imp 16010 89
subst 2948 5 593 2370 3085
+ 1189 1
* 2054 127
s 16014
= 16013 16015
imp 16016 89
all 16017
imp 16018 89
* 1 16015
+ 16020 1188
= 442 16021
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 16019 16026
imp 16027 89
= 7 8871
imp 16029 89
all 16030
imp 16031 89
* 1 8871
+ 16033 5
= 127 16034
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 16032 16039
imp 16040 89
= 1023 8871
imp 16042 89
all 16043
imp 16044 89
+ 16033 593
= 127 16046
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 16045 16051
imp 16052 89
= 2215 8898
imp 16054 89
all 16055
imp 16056 89
* 1 8898
+ 16058 761
= 442 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16057 16064
imp 16065 89
= 7 8898
imp 16067 89
all 16068
imp 16069 89
+ 16058 5
= 442 16071
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 16070 16076
imp 16077 89
imp 16078 2907
imp 16066 16079
= 169 8925
imp 16081 89
all 16082
imp 16083 89
* 1 8925
+ 16085 17
= 586 16086
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 16084 16091
imp 16092 89
= 7 8925
imp 16094 89
all 16095
imp 16096 89
+ 16085 5
= 586 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16097 16103
imp 16104 89
imp 16105 104
imp 16093 16106
all 16107
= 169 15764
imp 16109 89
all 16110
imp 16111 89
+ 15769 17
= 593 16113
imp 16114 89
all 16115
imp 16116 89
imp 16117 89
imp 16112 16118
imp 16119 89
imp 15777 104
imp 16120 16121
all 16122
all 16123
= 761 536
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
imp 534 16129
imp 16130 89
= 761 688
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
imp 687 16136
imp 16137 89
imp 16138 104
imp 16131 16139
all 16140
all 16141
all 16142
spec 701 112 2370
spec 16143 17 16144
spec 16124 593 16145
spec 16108 586 16146
spec 16080 1 16147
* 1222 442
s 16149
= 1023 16150
imp 16151 89
all 16152
imp 16153 89
* 1 16150
+ 16155 593
= 586 16156
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
imp 16154 16161
imp 16162 89
= 2215 1222
imp 16164 89
all 16165
imp 16166 89
= 2489 1187
imp 16168 89
all 16169
imp 16170 89
* 1187 586
s 16172
= 7 16173
imp 16174 89
all 16175
imp 16176 89
* 1 16173
+ 16178 5
= 593 16179
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
imp 16177 16184
imp 16185 89
imp 16186 16078
imp 16171 16187
spec 15747 593 2370
spec 16188 586 16189
spec 92 1022 2370
mp 16167 16190 16191
mp 16163 16192 2370
mp 16053 16148 16193
= 169 499
imp 16195 89
all 16196
imp 16197 89
* 1 499
+ 16199 17
= 442 16200
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
imp 16198 16205
imp 16206 89
subst 16207 5 593 2370 2370
mp 16041 16194 16208
subst 16028 586 1 16209 2370
subst 16011 593 5 16012 16210
mp 292 2370 16211
intro 16212
mp 15689 15992 16213
intro 16214
dne 16215
intro 16216
intro 16217
gen 16218
gen 16219
mp 14621 2370 16220
mp 15477 16221 2370
intro 16222
mp 15480 15687 16223
intro 16224
mp 15483 15644 16225
intro 16226
mp 15642 15643 16227
intro 16228
intro 16229
mp 15506 2370 2370
intro 16231
intro 16232
mp 15508 2370 16233
intro 16234
dne 16235
mp 15506 16230 16236
intro 16237
mp 15477 2370 2370
intro 16239
intro 16240
mp 15508 2370 16241
intro 16242
dne 16243
mp 15477 16238 16244
intro 16245
mp 15509 16246 2370
mp 15608 2370 16247
intro 16248
gen 16249
mp 15511 2370 16250
intro 16251
dne 16252
mp 15581 2370 16253
intro 16254
gen 16255
mp 15514 15554 16256
intro 16257
dne 16258
intro 16259
mp 750 2370 2370
intro 16261
intro 16262
mp 833 2370 16263
intro 16264
dne 16265
mp 750 16260 16266
intro 16267
mp 831 2370 2370
intro 16269
intro 16270
mp 833 2370 16271
intro 16272
dne 16273
mp 831 16268 16274
intro 16275
mp 834 2370 2370
intro 16277
intro 16278
mp 836 2370 16279
intro 16280
dne 16281
mp 834 16276 16282
intro 16283
mp 836 2370 15221
intro 16285
dne 16286
mp 254 16284 16287
intro 16288
mp 837 16289 2370
mp 15489 2370 16290
intro 16291
gen 16292
mp 839 2370 16293
intro 16294
dne 16295
mp 15462 2370 16296
intro 16297
gen 16298
mp 842 2370 16299
intro 16300
dne 16301
intro 16302
gen 16303
gen 16304
mp 885 15435 16305
intro 16306
* 376 593
s 16308
= 7 16309
imp 16310 89
all 16311
imp 16312 89
* 1 16309
+ 16314 5
= 761 16315
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
imp 16313 16320
imp 16321 89
imp 16322 89
all 16323
imp 803 89
all 16325
imp 16326 89
= 1036 266
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
imp 264 16332
imp 16333 89
imp 16334 89
all 16335
imp 16336 89
all 16337
spec 413 586 2370
spec 16338 442 16339
spec 16327 5 16340
= 169 16309
imp 16342 89
all 16343
imp 16344 89
+ 16314 17
= 761 16346
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
imp 16345 16351
imp 16352 89
* 632 761
s 16354
= 7 16355
imp 16356 89
all 16357
imp 16358 89
* 1 16355
+ 16360 5
= 794 16361
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
imp 16359 16366
imp 16367 89
* 632 586
s 16369
= 169 16370
imp 16371 89
all 16372
imp 16373 89
* 1 16370
+ 16375 17
= 593 16376
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
imp 16374 16381
imp 16382 89
= 7 16370
imp 16384 89
all 16385
imp 16386 89
+ 16375 5
= 593 16388
imp 16389 89
all 16390
imp 16391 89
imp 16392 89
imp 16387 16393
imp 16394 89
imp 16395 104
imp 16383 16396
* 634 593
s 16398
= 169 16399
imp 16400 89
all 16401
imp 16402 89
* 1 16399
+ 16404 17
= 761 16405
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
imp 16403 16410
imp 16411 89
= 7 16399
imp 16413 89
all 16414
imp 16415 89
+ 16404 5
= 761 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 89
imp 16416 16422
imp 16423 89
imp 16424 104
imp 16412 16425
all 16426
* 376 761
s 16428
= 169 16429
imp 16430 89
all 16431
imp 16432 89
* 1 16429
+ 16434 17
= 794 16435
imp 16436 89
all 16437
imp 16438 89
imp 16439 89
imp 16433 16440
imp 16441 89
= 7 16429
imp 16443 89
all 16444
imp 16445 89
+ 16434 5
= 794 16447
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 16446 16452
imp 16453 89
imp 16454 104
imp 16442 16455
all 16456
all 16457
= 1036 536
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
imp 534 16463
imp 16464 89
= 1036 688
imp 16466 89
all 16467
imp 16468 89
imp 16469 89
imp 687 16470
imp 16471 89
imp 16472 104
imp 16465 16473
all 16474
all 16475
all 16476
spec 701 442 2370
spec 16477 127 16478
spec 16458 17 16479
spec 16427 1 16480
spec 16397 5 16481
imp 16368 16395
imp 1865 16483
imp 754 15839
all 16485
spec 16486 17 2370
spec 16484 1 16487
mp 2044 16488 2370
mp 16322 16489 2370
mp 14945 16482 16490
mp 15109 16491 2370
subst 16368 1 5 16492 2370
mp 16353 2370 16493
intro 16494
gen 16495
mp 16324 16341 16496
intro 16497
dne 16498
intro 16499
intro 16500
intro 16501
gen 16502
gen 16503
gen 16504
gen 16505
gen 16506
gen 16507
gen 16508
mp 828 16307 16509
intro 16510
imp 441 361
imp 322 16512
all 16513
+ 442 17
+ 16515 1
= 16516 5
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 16514 16521
imp 16522 89
imp 16523 89
imp 322 16524
imp 16525 89
imp 16526 89
all 16527
+ 1312 1
= 16529 5
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 364 16534
imp 16535 89
imp 16536 89
imp 322 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
spec 374 113 2370
spec 16542 5 16543
imp 803 273
imp 944 16545
all 16546
all 16547
imp 16548 89
imp 997 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
all 16555
imp 16556 89
imp 770 721
imp 754 16558
all 16559
all 16560
imp 16561 89
all 16562
= 2176 5
imp 16564 89
all 16565
imp 16566 89
imp 7498 361
imp 322 16568
all 16569
= 1030 5
imp 16571 89
all 16572
imp 16573 89
imp 803 721
imp 944 16575
all 16576
all 16577
imp 16578 89
all 16579
imp 16580 89
imp 16574 16581
imp 16570 16582
imp 322 16583
imp 15838 721
imp 585 16585
all 16586
all 16587
imp 16588 89
all 16589
imp 16590 89
imp 12791 16591
imp 364 16592
imp 322 16593
all 16594
= 1179 595
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 592 16600
imp 16601 89
imp 16602 721
imp 585 16603
all 16604
all 16605
imp 16606 89
all 16607
imp 16608 89
imp 2892 16609
imp 364 16610
imp 322 16611
all 16612
all 16613
spec 734 127 2370
spec 16614 112 16615
spec 16595 17 16616
spec 16584 1 16617
mp 322 16618 2370
mp 16514 16619 2370
= 2176 16515
imp 16621 89
all 16622
imp 16623 89
= 1030 1312
imp 16625 89
all 16626
imp 16627 89
imp 16533 16574
imp 16628 16629
= 2221 17
imp 16631 89
all 16632
imp 16633 89
imp 108 12791
imp 16634 16635
all 16636
spec 125 127 2370
spec 16637 10159 16638
spec 16630 1 16639
= 10159 10159
spec 16622 5 2370
refl 10159
law 16643
mp 16641 16642 16644
intro 16645
mp 16624 16640 16646
mp 16520 16647 2370
mp 16567 16620 16648
imp 15838 273
imp 1116 16650
all 16651
all 16652
imp 16653 89
imp 2202 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
= 633 15393
imp 16663 89
all 16664
imp 16665 89
* 1 15393
+ 16667 127
= 5 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 16666 16673
imp 16674 89
= 127 15495
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 15493 16680
imp 16681 89
= 112 15495
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
imp 15493 16687
imp 16688 89
imp 16682 16689
imp 944 16690
all 16691
all 16692
imp 16693 89
imp 16675 16694
imp 16695 89
imp 16696 89
all 16697
imp 7498 490
imp 322 16699
all 16700
= 8 586
imp 16702 89
all 16703
imp 16704 89
imp 16705 571
imp 322 16706
all 16707
* 844 127
s 16709
= 169 16710
imp 16711 89
all 16712
imp 16713 89
* 1 16710
+ 16715 17
= 5 16716
imp 16717 89
all 16718
imp 16719 89
imp 16720 89
imp 16714 16721
imp 16722 89
= 442 595
imp 16724 89
all 16725
imp 16726 89
imp 16727 89
imp 592 16728
imp 16729 89
imp 16730 609
imp 1116 16731
all 16732
all 16733
imp 16734 89
imp 16723 16735
imp 16736 89
imp 16737 89
all 16738
imp 16739 89
imp 357 16740
imp 16708 16741
imp 567 16742
imp 357 446
imp 322 16744
all 16745
= 5 15102
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
imp 15101 16751
imp 16752 89
= 586 763
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 760 16758
imp 16759 89
= 112 763
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 760 16765
imp 16766 89
imp 16760 16767
imp 585 16768
all 16769
all 16770
imp 16771 89
imp 16753 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 441 16777
imp 16746 16778
imp 437 16779
all 16780
spec 625 1 2370
spec 624 5 16782
spec 16781 112 16783
spec 16743 17 16784
mp 318 16785 2370
mp 16701 16786 2370
= 16529 17
imp 16788 89
all 16789
imp 16790 89
= 113 1312
imp 16792 89
all 16793
imp 16794 89
= 128 2839
imp 16796 89
all 16797
imp 16798 89
+ 2839 1
= 16800 5
imp 16801 89
all 16802
imp 16803 89
imp 16804 706
imp 16799 16805
imp 108 16567
imp 5511 16807
all 16808
spec 125 17 2370
spec 16809 16515 16810
spec 16806 5 16811
+ 17 442
= 16813 16515
spec 16793 442 2370
+ 1 112
= 113 16816
spec 15 17 2370
spec 16817 442 16818
mp 16814 16815 16819
intro 16820
mp 16795 16812 16821
mp 16791 16822 2370
mp 117 16787 16823
imp 15861 273
imp 1630 16825
all 16826
all 16827
imp 16828 89
imp 3421 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
all 16835
imp 16836 89
spec 16835 1 2370
imp 803 16689
imp 944 16839
all 16840
all 16841
imp 16842 89
imp 16675 16843
imp 16844 89
spec 16657 17 2370
mp 16675 2370 2370
= 442 15770
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 15768 16852
imp 16853 89
= 127 15770
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 15768 16859
imp 16860 89
imp 16854 16861
imp 7238 16862
= 442 763
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 760 16868
imp 16869 89
imp 16760 16870
imp 1630 16871
all 16872
spec 16873 5 2370
spec 16863 1 16874
mp 944 16875 2370
* 376 794
s 16877
= 7 16878
imp 16879 89
all 16880
imp 16881 89
* 1 16878
+ 16883 5
= 1036 16884
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
imp 16882 16889
imp 16890 89
imp 16891 16854
imp 7238 16892
imp 15861 16760
imp 1630 16894
all 16895
spec 16896 5 2370
spec 16893 1 16897
mp 944 16898 2370
mp 803 16899 2370
mp 16682 16876 16900
intro 16901
intro 16902
gen 16903
gen 16904
mp 16842 16847 16905
intro 16906
mp 16845 16846 16907
intro 16908
mp 16659 16838 16909
intro 16910
intro 16911
mp 16693 2370 2370
intro 16913
intro 16914
mp 16695 2370 16915
intro 16916
dne 16917
mp 16693 16912 16918
intro 16919
intro 16847
intro 16921
mp 16695 2370 16922
intro 16923
dne 16924
mp 16675 16920 16925
intro 16926
mp 16696 16927 2370
mp 16837 2370 16928
intro 16929
gen 16930
mp 16698 16824 16931
intro 16932
dne 16933
mp 16662 2370 16934
intro 16935
gen 16936
mp 16563 16649 16937
intro 16938
dne 16939
intro 16940
mp 16520 2370 2370
intro 16942
intro 16943
mp 16522 2370 16944
intro 16945
dne 16946
mp 16520 16941 16947
intro 16948
mp 16514 2370 2370
intro 16950
intro 16951
mp 16522 2370 16952
intro 16953
dne 16954
mp 16514 16949 16955
intro 16956
mp 16523 2370 2370
intro 16958
intro 16959
mp 16525 2370 16960
intro 16961
dne 16962
mp 16523 16957 16963
intro 16964
mp 322 2370 2370
intro 16966
intro 16967
mp 16525 2370 16968
intro 16969
dne 16970
mp 322 16965 16971
intro 16972
mp 16526 16973 2370
mp 16557 2370 16974
intro 16975
gen 16976
mp 16528 16544 16977
intro 16978
dne 16979
gen 16980
gen 16981
gen 16982
gen 16983
mp 787 16511 16984
intro 16985
= 169 127
imp 16987 89
all 16988
imp 16989 89
imp 770 16689
imp 16990 16991
all 16992
all 16993
imp 16994 89
all 16995
imp 16996 89
imp 357 16997
all 16998
spec 16998 5 2370
spec 92 5 2370
mp 8518 17000 17001
intro 17002
= 169 632
imp 17004 89
all 17005
imp 17006 89
imp 17007 16991
all 17008
all 17009
imp 17010 89
all 17011
imp 17012 89
imp 497 17013
imp 16998 17014
all 17015
imp 258 722
all 17017
all 17018
imp 17019 89
all 17020
imp 17021 89
imp 12533 17022
ind 16998
= 0 266
imp 17025 89
all 17026
imp 17027 89
imp 17028 89
imp 264 17029
imp 17030 89
imp 15502 17031
imp 258 17032
all 17033
all 17034
spec 17020 0 2370
imp 97 13326
imp 12566 17037
spec 13331 0 13332
spec 17038 5 17039
mp 258 17040 2370
spec 97 5 2370
mp 12533 17041 17042
mp 8513 13322 17043
intro 17044
dne 17045
intro 17046
intro 17047
gen 17048
gen 17049
mp 17035 17036 17050
intro 17051
intro 17052
mp 17023 17024 17053
mp 357 2370 2370
= 169 634
imp 17056 89
all 17057
imp 17058 89
imp 803 609
imp 17059 17060
all 17061
all 17062
imp 17063 89
all 17064
imp 17065 89
imp 15777 89
all 17067
imp 770 89
all 17069
imp 17070 89
= 794 266
imp 17072 89
all 17073
imp 17074 89
imp 17075 89
imp 264 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
all 17081
spec 413 442 2370
spec 17082 127 17083
spec 17071 5 17084
imp 15838 16767
imp 848 17086
all 17087
all 17088
imp 17089 89
all 17090
imp 17091 89
* 632 442
s 17093
= 169 17094
imp 17095 89
all 17096
imp 17097 89
* 1 17094
+ 17099 17
= 5 17100
imp 17101 89
all 17102
imp 17103 89
imp 17104 89
imp 17098 17105
imp 17106 89
imp 16870 16767
imp 754 17108
all 17109
all 17110
imp 17111 89
imp 17107 17112
imp 17113 89
imp 17114 89
all 17115
= 309 442
imp 17117 89
all 17118
imp 17119 89
= 59 586
imp 17121 89
all 17122
imp 17123 89
imp 7498 17124
imp 322 17125
all 17126
* 634 586
s 17128
= 169 17129
imp 17130 89
all 17131
imp 17132 89
* 1 17129
+ 17134 17
= 5 17135
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17133 17140
imp 17141 89
= 586 796
imp 17143 89
all 17144
imp 17145 89
imp 17146 89
imp 793 17147
imp 17148 89
= 112 796
imp 17150 89
all 17151
imp 17152 89
imp 17153 89
imp 793 17154
imp 17155 89
imp 17149 17156
imp 944 17157
all 17158
all 17159
imp 17160 89
imp 17142 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 7498 17166
imp 17127 17167
imp 17120 17168
= 309 586
imp 17170 89
all 17171
imp 17172 89
= 59 593
imp 17174 89
all 17175
imp 17176 89
imp 357 17177
imp 322 17178
all 17179
= 5 16346
imp 17181 89
all 17182
imp 17183 89
imp 17184 89
imp 16345 17185
imp 17186 89
= 593 15831
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
imp 15829 17192
imp 17193 89
= 112 15831
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
imp 15829 17199
imp 17200 89
imp 17194 17201
imp 585 17202
all 17203
all 17204
imp 17205 89
imp 17187 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 16705 17211
imp 17180 17212
imp 17173 17213
all 17214
= 761 595
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 592 17220
imp 17221 89
imp 17222 609
imp 585 17223
all 17224
all 17225
imp 17226 89
imp 581 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 357 17232
imp 574 17233
imp 567 17234
all 17235
all 17236
spec 625 5 2370
spec 17237 112 17238
spec 17215 17 17239
spec 17169 1 17240
mp 437 17241 2370
imp 2864 17124
imp 322 17243
spec 17244 1 2370
mp 322 17245 2370
imp 16567 108
imp 5506 17247
spec 125 1 2370
spec 124 112 17249
spec 17248 442 17250
mp 441 17251 2370
mp 6932 17252 2370
mp 16705 17246 17253
intro 17254
intro 17255
gen 17256
mp 449 17242 17257
= 2221 127
imp 17259 89
all 17260
imp 17261 89
imp 2892 108
imp 3119 17263
spec 124 586 17249
spec 17264 112 17265
* 632 593
s 17267
= 7 17268
imp 17269 89
all 17270
imp 17271 89
* 1 17268
+ 17273 5
= 761 17274
imp 17275 89
all 17276
imp 17277 89
imp 17278 89
imp 17272 17279
imp 17280 89
= 8 761
imp 17282 89
all 17283
imp 17284 89
imp 17281 17285
= 8 794
imp 17287 89
all 17288
imp 17289 89
imp 803 17290
all 17291
= 8 1036
imp 17293 89
all 17294
imp 17295 89
imp 16334 17296
all 17297
all 17298
spec 630 586 2370
spec 17299 442 17300
spec 17292 17 17301
spec 17286 1 17302
mp 15777 17303 2370
mp 2864 17266 17304
mp 17262 17305 2370
mp 441 17258 17306
imp 15861 17156
imp 14457 17308
all 17309
all 17310
imp 17311 89
all 17312
imp 17313 89
spec 17312 1 2370
= 5 442
imp 17316 89
= 736 593
imp 17318 89
all 17319
imp 17320 89
= 586 16447
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
imp 16446 17326
imp 17327 89
= 127 16447
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 16446 17333
imp 17334 89
imp 17328 17335
imp 17321 17336
= 442 15831
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 15829 17342
imp 17343 89
imp 17194 17344
imp 1116 17345
all 17346
spec 17347 5 2370
spec 17337 1 17348
mp 754 17349 2370
* 376 1036
s 17351
= 7 17352
imp 17353 89
all 17354
imp 17355 89
* 1 17352
+ 17357 5
= 1179 17358
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 17356 17363
imp 17364 89
imp 17365 17328
imp 17321 17366
imp 15885 17194
imp 1116 17368
all 17369
spec 17370 5 2370
spec 17367 1 17371
mp 754 17372 2370
mp 15838 17373 2370
mp 16870 17350 17374
intro 17375
spec 15977 442 15978
spec 15984 442 15985
mp 848 17378 2370
mp 6723 17377 17379
mp 17317 17380 2370
mp 754 17376 17381
mp 16767 2370 17382
intro 17383
* 6 761
s 17385
= 169 17386
imp 17387 89
all 17388
imp 17389 89
* 1 17386
+ 17391 17
= 127 17392
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
imp 17390 17397
imp 17398 89
subst 2948 5 442 2370 3085
* 844 794
s 17401
= 7 17402
imp 17403 89
all 17404
imp 17405 89
* 1 17402
+ 17407 5
= 1036 17408
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 17406 17413
imp 17414 89
* 1022 761
s 17416
= 7 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 5
= 127 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
= 633 17402
imp 17431 89
all 17432
imp 17433 89
+ 17407 127
= 1036 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
imp 17434 17440
imp 17441 89
* 1022 1036
s 17443
= 1046 17444
imp 17445 89
all 17446
imp 17447 89
* 1 17444
+ 17449 442
= 1179 17450
imp 17451 89
all 17452
imp 17453 89
imp 17454 89
imp 17448 17455
imp 17456 89
= 7 17444
imp 17458 89
all 17459
imp 17460 89
+ 17449 5
= 1179 17462
imp 17463 89
all 17464
imp 17465 89
imp 17466 89
imp 17461 17467
imp 17468 89
imp 17469 13598
imp 17457 17470
* 1222 1179
s 17472
= 169 17473
imp 17474 89
all 17475
imp 17476 89
* 1 17473
+ 17478 17
= 1084 17479
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17477 17484
imp 17485 89
= 7 17473
imp 17487 89
all 17488
imp 17489 89
+ 17478 5
= 1084 17491
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
imp 17490 17496
imp 17497 89
imp 17498 104
imp 17486 17499
all 17500
* 376 1084
s 17502
= 169 17503
imp 17504 89
all 17505
imp 17506 89
* 1 17503
+ 17508 17
= 1047 17509
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
imp 17507 17514
imp 17515 89
= 7 17503
imp 17517 89
all 17518
imp 17519 89
+ 17508 5
= 1047 17521
imp 17522 89
all 17523
imp 17524 89
imp 17525 89
imp 17520 17526
imp 17527 89
imp 17528 104
imp 17516 17529
all 17530
all 17531
= 1076 536
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 534 17537
imp 17538 89
= 1076 688
imp 17540 89
all 17541
imp 17542 89
imp 17543 89
imp 687 17544
imp 17545 89
imp 17546 104
imp 17539 17547
all 17548
all 17549
all 17550
spec 701 794 2370
spec 17551 761 17552
spec 17532 442 17553
spec 17501 112 17554
spec 17471 1 17555
mp 17442 17556 2370
mp 17415 17557 2370
subst 17430 112 1 17558 2370
intro 17559
* 6 1036
s 17561
= 169 17562
imp 17563 89
all 17564
imp 17565 89
* 1 17562
+ 17567 17
= 1179 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17566 17573
imp 17574 89
subst 14177 442 5 17400 14214
subst 17575 5 442 17576 2370
mp 17415 17560 17577
subst 17399 442 5 17400 17578
mp 16767 2370 17579
intro 17580
mp 17317 17384 17581
intro 17582
dne 17583
intro 17584
intro 17585
gen 17586
gen 17587
mp 17089 17315 17588
intro 17589
intro 17590
mp 17111 2370 2370
intro 17592
intro 17593
mp 17113 2370 17594
intro 17595
dne 17596
mp 17111 17591 17597
intro 17598
mp 17107 2370 2370
intro 17600
intro 17601
mp 17113 2370 17602
intro 17603
dne 17604
mp 17107 17599 17605
intro 17606
mp 17114 17607 2370
mp 17314 2370 17608
intro 17609
gen 17610
mp 17116 17307 17611
intro 17612
dne 17613
mp 17092 2370 17614
intro 17615
gen 17616
mp 17068 17085 17617
intro 17618
dne 17619
mp 17066 2370 17620
intro 17621
gen 17622
mp 16996 17055 17623
intro 17624
dne 17625
intro 17626
= 25 168
imp 17628 89
all 17629
imp 17630 89
imp 186 108
imp 17631 17632
spec 124 193 17249
spec 17633 17 17634
spec 102 1 2370
mp 102 17635 17636
mp 497 17637 2370
mp 357 17627 17638
intro 17639
intro 17640
gen 17641
mp 17016 17054 17642
mp 16999 17003 17643
intro 17644
intro 17645
intro 17646
gen 17647
gen 17648
gen 17649
gen 17650
mp 735 16986 17651
intro 17652
+ 544 5
= 17654 442
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 687 17659
imp 17660 89
+ 544 17
= 17662 442
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 534 17667
imp 17668 89
= 736 17094
imp 17670 89
all 17671
imp 17672 89
* 17094 1
+ 17674 112
= 17675 586
imp 17676 89
all 17677
imp 17678 89
imp 17679 89
imp 17673 17680
imp 17681 89
= 7 17094
imp 17683 89
all 17684
imp 17685 89
+ 17674 5
= 17687 586
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
imp 17686 17692
imp 17693 89
imp 17694 3274
imp 17682 17695
* 17129 1
+ 17697 17
= 17698 593
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 17133 17703
imp 17704 89
= 7 17129
imp 17706 89
all 17707
imp 17708 89
+ 17697 5
= 17710 593
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 17709 17715
imp 17716 89
imp 17717 104
imp 17705 17718
all 17719
= 658 761
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 657 17725
imp 17726 89
= 382 761
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 380 17732
imp 17733 89
imp 17734 104
imp 17727 17735
all 17736
all 17737
spec 677 127 2370
spec 17738 259 17739
spec 17720 5 17740
spec 17696 1 17741
+ 17099 5
= 586 17743
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
imp 17686 17748
imp 17749 89
imp 17750 17694
* 588 1
+ 17752 5
= 17753 593
imp 17754 89
all 17755
imp 17756 89
imp 17757 89
imp 592 17758
imp 17759 89
imp 602 17760
all 17761
= 761 266
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
imp 264 17767
imp 17768 89
= 396 761
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
imp 264 17774
imp 17775 89
imp 17769 17776
all 17777
all 17778
spec 682 127 2370
spec 17779 112 17780
spec 17762 17 17781
spec 17751 5 17782
mp 543 17783 2370
mp 17669 17742 17784
spec 17751 1 17782
mp 695 17786 2370
mp 17661 17785 17787
intro 17788
intro 17789
gen 17790
gen 17791
gen 17792
gen 17793
gen 17794
mp 702 17653 17795
intro 17796
mp 264 2370 2370
intro 17798
intro 17799
mp 272 2370 17800
intro 17801
dne 17802
mp 264 2370 17803
mp 270 2370 2370
intro 17805
intro 17806
mp 272 2370 17807
intro 17808
dne 17809
spec 17664 1 2370
* 502 5
+ 17812 17
= 17813 1
subst 14218 127 266 2370 14331
= 17813 42
= 544 535
spec 66 260 2370
spec 17817 1 17818
refl 396
law 17820
subst 17816 395 265 17819 17821
subst 17814 266 127 17815 17822
mp 397 17811 17823
intro 17824
mp 17666 2370 17825
intro 17826
gen 17827
mp 269 17810 17828
intro 17829
dne 17830
mp 400 17804 17831
intro 17832
intro 17833
gen 17834
gen 17835
gen 17836
gen 17837
mp 683 17797 17838
intro 17839
imp 644 89
all 17841
+ 639 17
= 640 17843
= 14308 16816
imp 17845 13542
spec 14315 17 14316
spec 17846 639 17847
+ 9998 127
= 17849 1
+ 8865 112
+ 9998 112
= 17851 17852
imp 357 3274
imp 121 17854
spec 214 5 2370
spec 17855 1 17856
= 736 634
imp 17858 89
all 17859
imp 17860 89
+ 948 112
= 17862 586
+ 8865 127
= 17864 586
imp 17865 204
imp 17863 17866
imp 6997 17867
+ 1120 127
= 17869 593
+ 10451 442
= 17871 593
imp 17872 204
imp 17870 17873
imp 7135 17874
all 17875
= 2371 1222
imp 17877 89
all 17878
imp 17879 89
+ 1634 442
= 17881 761
+ 10242 17
= 17883 761
imp 17884 204
imp 17882 17885
imp 17880 17886
all 17887
all 17888
+ 1223 112
= 17890 794
* 1222 1
+ 17892 17
= 17893 794
imp 17894 204
imp 17891 17895
imp 7987 17896
all 17897
all 17898
all 17899
= 640 1036
= 643 1036
imp 17902 204
imp 17901 17903
imp 638 17904
all 17905
all 17906
all 17907
all 17908
spec 652 442 2370
spec 17909 127 17910
spec 17900 17 17911
spec 17889 112 17912
spec 17876 1 17913
spec 17868 5 17914
mp 17861 17915 2370
mp 644 17916 2370
mp 641 17917 2370
mp 108 17857 17918
= 17849 586
= 17851 586
imp 17921 357
imp 17920 17922
imp 7648 17923
+ 1120 442
= 17925 593
+ 10451 127
= 17927 593
imp 17928 204
imp 17926 17929
imp 7773 17930
all 17931
+ 1634 586
= 17933 761
imp 17934 17885
imp 7893 17935
all 17936
all 17937
spec 17900 112 17911
spec 17938 17 17939
spec 17932 5 17940
spec 17924 1 17941
mp 638 17942 2370
mp 641 17943 2370
mp 644 17944 2370
mp 204 17919 17945
subst 2948 5 1 17946 3085
subst 2377 1 5 17947 2679
refl 17843
law 17949
subst 17853 5 1 17948 17950
= 1 17862
refl 643
law 17953
subst 17952 643 442 2370 17954
subst 14202 643 17843 17951 17955
subst 17850 442 17843 17956 2370
mp 17844 17848 17957
mp 7476 2370 17958
intro 17959
gen 17960
mp 17842 2370 17961
intro 17962
dne 17963
mp 37 2370 17964
intro 17965
gen 17966
mp 661 2370 17967
intro 17968
dne 17969
intro 17970
mp 669 2370 2370
intro 17972
intro 17973
mp 671 2370 17974
intro 17975
dne 17976
mp 669 17971 17977
intro 17978
mp 380 2370 2370
intro 17980
intro 17981
mp 671 2370 17982
intro 17983
dne 17984
mp 380 17979 17985
intro 17986
mp 672 17987 2370
intro 17988
mp 662 2370 2370
intro 17990
intro 17991
mp 664 2370 17992
intro 17993
dne 17994
mp 662 17989 17995
intro 17996
mp 657 2370 2370
intro 17998
intro 17999
mp 664 2370 18000
intro 18001
dne 18002
mp 657 17997 18003
intro 18004
mp 665 18005 2370
intro 18006
intro 18007
gen 18008
gen 18009
gen 18010
gen 18011
mp 678 17840 18012
intro 18013
s 17849
+ 18015 1
= 18016 17849
imp 18017 89
all 18018
imp 18019 89
spec 181 640 2370
+ 17862 1
= 18022 17849
imp 18023 89
all 18024
imp 18025 89
= 18016 17862
imp 18027 89
all 18028
imp 18029 89
+ 10001 442
s 18031
+ 18032 1
+ 9997 127
= 18033 18034
imp 18035 89
all 18036
imp 18037 89
+ 18034 1
= 18039 5
imp 18040 89
all 18041
imp 18042 89
= 18033 5
imp 18044 89
all 18045
imp 18046 89
imp 18043 18047
imp 18038 18048
* 1022 127
+ 18050 586
s 18051
+ 18052 1
= 18053 17
imp 18054 89
all 18055
imp 18056 89
= 18053 5
imp 18058 89
all 18059
imp 18060 89
imp 108 18061
imp 18057 18062
all 18063
s 640
spec 125 18065 2370
spec 18064 643 18066
spec 18049 640 18067
+ 9998 634
+ 18069 1
= 18070 17862
imp 18071 89
all 18072
imp 18073 89
= 18016 18069
imp 18075 89
all 18076
imp 18077 89
+ 10001 844
= 18033 18079
imp 18080 89
all 18081
imp 18082 89
+ 18079 1
= 18084 5
imp 18085 89
all 18086
imp 18087 89
imp 18088 18047
imp 18083 18089
+ 639 632
spec 18064 18091 18066
spec 18090 643 18092
+ 9998 632
+ 18094 1
= 18095 18069
imp 18096 89
all 18097
imp 18098 89
= 18016 18094
imp 18100 89
all 18101
imp 18102 89
+ 10001 634
= 18033 18104
imp 18105 89
all 18106
imp 18107 89
+ 18104 1
= 18109 5
imp 18110 89
all 18111
imp 18112 89
imp 18113 18047
imp 18108 18114
+ 639 376
spec 18064 18116 18066
spec 18115 18091 18117
= 18065 18116
= 18015 1
imp 18120 18047
spec 110 18065 2370
spec 18121 18116 18122
= 1 18094
addS 639 112
law 18125
refl 18116
law 18127
subst 18124 18116 18065 18126 18128
mp 18119 18123 18129
mp 18103 18118 18130
+ 9998 1
= 18132 9998
imp 18133 89
all 18134
imp 18135 89
+ 10001 1
= 18137 10001
imp 18138 89
all 18139
imp 18140 89
+ 10001 5
= 18109 18142
imp 18143 89
all 18144
imp 18145 89
imp 7493 18146
imp 18141 18147
+ 18050 1
= 18149 18050
imp 18150 89
all 18151
imp 18152 89
+ 18050 17
+ 18154 1
+ 18050 5
= 18155 18156
imp 18157 89
all 18158
imp 18159 89
imp 108 18160
imp 18153 18161
all 18162
+ 16149 1
= 18164 112
imp 18165 89
all 18166
imp 18167 89
+ 16149 17
+ 18169 1
= 18170 135
imp 18171 89
all 18172
imp 18173 89
imp 108 18174
imp 18168 18175
all 18176
all 18177
spec 144 639 2370
spec 18178 639 18179
spec 18163 376 18180
spec 18148 632 18181
spec 92 639 2370
mp 18136 18182 18183
mp 638 18184 2370
mp 18099 18131 18185
mp 18078 18093 18186
+ 948 1
= 18188 17862
imp 18189 89
all 18190
imp 18191 89
= 18070 948
imp 18193 89
all 18194
imp 18195 89
= 18084 9997
imp 18197 89
all 18198
imp 18199 89
+ 9997 1
= 18201 5
imp 18202 89
all 18203
imp 18204 89
imp 18205 18088
imp 18200 18206
+ 18050 1022
+ 18208 1
= 18209 17
imp 18210 89
all 18211
imp 18212 89
= 18209 5
imp 18214 89
all 18215
imp 18216 89
imp 108 18217
imp 18213 18218
all 18219
spec 125 18091 2370
spec 18220 642 18221
spec 18207 643 18222
* 634 168
+ 18224 1
= 18225 948
imp 18226 89
all 18227
imp 18228 89
= 18070 18224
imp 18230 89
all 18231
imp 18232 89
* 844 376
= 18084 18234
imp 18235 89
all 18236
imp 18237 89
+ 18234 1
= 18239 5
imp 18240 89
all 18241
imp 18242 89
imp 18243 18088
imp 18238 18244
* 632 6
spec 18220 18246 18221
spec 18245 642 18247
= 18091 18246
= 18069 1
imp 18250 18088
spec 110 18091 2370
spec 18251 18246 18252
= 1 18224
mulS 632 5
law 18255
refl 18246
law 18257
subst 18254 18246 18091 18256 18258
mp 18249 18253 18259
mp 18233 18248 18260
= 18239 1120
imp 18262 89
all 18263
imp 18264 89
imp 13326 18265
imp 15146 18266
= 1023 1022
imp 18268 89
all 18269
imp 18270 89
+ 8868 1
= 18272 1634
imp 18273 89
all 18274
imp 18275 89
imp 108 18276
imp 18271 18277
all 18278
* 1222 17
+ 18280 1
= 18281 148
imp 18282 89
all 18283
imp 18284 89
imp 108 18285
imp 7202 18286
all 18287
all 18288
spec 157 632 2370
spec 18289 632 18290
spec 18279 6 18291
spec 18267 1 18292
mp 15142 18293 15180
mp 186 18294 2370
mp 18229 18261 18295
mp 18196 18223 18296
= 643 643
spec 18190 17 2370
mp 18298 18299 17954
intro 18300
mp 18192 18297 18301
mp 18074 18187 18302
mp 18030 18068 18303
= 643 640
= 17862 1
imp 18306 18043
spec 110 643 2370
spec 18307 640 18308
= 1 17849
refl 640
law 18311
subst 18310 640 442 2370 18312
subst 18306 442 640 18313 2370
mp 18305 18309 18314
mp 18026 18304 18315
mp 18020 18021 18316
intro 18317
mp 186 18318 14557
intro 18319
dne 18320
intro 18321
intro 18322
intro 18323
gen 18324
gen 18325
gen 18326
gen 18327
gen 18328
gen 18329
mp 653 18014 18330
intro 18331
+ 5 265
= 18333 127
spec 5504 265 2370
* 5 502
+ 17 18336
= 18337 1
= 25 42
spec 15 5 2370
spec 18339 265 18340
subst 18338 266 127 17815 18341
mp 18334 18335 18342
intro 18343
mp 5506 2370 18344
intro 18345
gen 18346
mp 269 17810 18347
intro 18348
dne 18349
intro 18350
gen 18351
gen 18352
gen 18353
gen 18354
mp 631 18332 18355
intro 18356
* 6 442
s 18358
* 18359 1
* 17094 17
s 18361
= 18360 18362
imp 18363 89
all 18364
imp 18365 89
imp 8322 18366
all 18367
imp 18368 89
all 18369
imp 204 446
imp 322 18371
all 18372
* 6 586
s 18374
* 18375 1
* 15764 17
s 18377
= 18376 18378
imp 18379 89
all 18380
imp 18381 89
imp 497 18382
all 18383
imp 18384 89
all 18385
imp 18386 89
imp 18373 18387
imp 437 18388
spec 516 17 2370
spec 18389 5 18390
mp 567 18391 2370
mp 574 18392 2370
+ 17099 112
= 5 18394
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
imp 17673 18399
imp 18400 89
imp 770 16767
imp 754 18402
all 18403
all 18404
imp 18405 89
imp 18401 18406
imp 18407 89
imp 18408 89
all 18409
imp 18410 89
s 17812
* 501 442
+ 18413 17
* 18412 18414
+ 442 18415
= 18416 536
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
imp 534 18421
imp 18422 89
* 17129 112
s 18424
* 17128 593
+ 18426 127
* 18425 18427
+ 593 18428
= 18429 595
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 592 18434
imp 18435 89
imp 602 18436
imp 585 18437
all 18438
all 18439
imp 18440 89
imp 18423 18441
imp 18442 89
s 395
* 259 127
+ 18445 5
* 18444 18446
+ 127 18447
spec 18409 18448 2370
= 25 501
imp 18450 89
all 18451
imp 18452 89
imp 121 15983
spec 175 5 2370
spec 18454 259 18455
= 128 501
imp 18457 89
all 18458
imp 18459 89
imp 16567 121
imp 6901 18461
= 128 17
imp 18463 89
all 18464
imp 18465 89
imp 108 706
imp 18466 18467
all 18468
spec 125 5 2370
spec 18469 112 18470
spec 18462 259 18471
mp 6592 18472 2370
+ 15665 1
= 18474 501
imp 18475 89
all 18476
imp 18477 89
= 128 15665
imp 18479 89
all 18480
imp 18481 89
* 51 442
= 2176 18483
imp 18484 89
all 18485
imp 18486 89
+ 18483 1
= 18488 5
imp 18489 89
all 18490
imp 18491 89
imp 18492 16567
imp 18487 18493
= 1030 17
imp 18495 89
all 18496
imp 18497 89
imp 108 16574
imp 18498 18499
all 18500
spec 125 112 2370
spec 18501 10026 18502
spec 18494 259 18503
= 112 10026
imp 13598 16567
spec 110 112 2370
spec 18506 10026 18507
= 1 15665
spec 56 112 2370
refl 10026
law 18511
subst 18509 10026 112 18510 18512
mp 18505 18508 18513
mp 18482 18504 18514
= 18488 639
imp 18516 89
all 18517
imp 18518 89
imp 16567 18519
imp 14507 18520
= 309 634
imp 18522 89
all 18523
imp 18524 89
+ 10023 1
= 18526 948
imp 18527 89
all 18528
imp 18529 89
imp 108 18530
imp 18525 18531
all 18532
= 18526 148
imp 18534 89
all 18535
imp 18536 89
imp 108 18537
imp 567 18538
all 18539
all 18540
spec 157 51 2370
spec 18541 168 18542
spec 18533 112 18543
spec 18521 112 18544
mp 14503 18545 14516
spec 92 112 2370
mp 8155 18546 18547
mp 18478 18515 18548
mp 18460 18473 18549
mp 18453 18456 18550
mp 534 2370 18551
* 1 18446
+ 18553 127
* 18554 260
+ 18555 5
= 18448 18556
spec 18418 18554 2370
s 544
* 18559 18414
+ 442 18560
* 1 18414
+ 18562 442
* 18563 502
+ 18564 17
= 18561 18565
s 17674
* 17093 586
+ 18568 5
* 18567 18569
+ 586 18570
* 1 18569
+ 18572 586
* 18573 17094
+ 18574 5
= 18571 18575
all 18576
s 17697
* 17128 17
+ 18579 5
* 18578 18580
+ 17 18581
* 1 18580
+ 18583 17
* 18584 17129
+ 18585 5
= 18582 18586
all 18587
all 18588
spec 529 259 2370
spec 18589 127 18590
spec 18577 5 18591
spec 18566 1 18592
mp 18557 18558 18593
intro 18594
mp 18420 18552 18595
intro 18596
mp 18423 2370 18597
= 17752 18428
imp 18599 89
all 18600
imp 18601 89
* 16309 1
= 18603 5
imp 18604 89
all 18605
imp 18606 89
+ 761 5
= 18608 16346
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 16345 18613
imp 18614 89
imp 18607 18615
imp 16353 18616
+ 18568 112
* 18362 18618
= 169 16355
imp 18620 89
all 18621
imp 18622 89
+ 16360 17
= 794 18624
imp 18625 89
all 18626
imp 18627 89
imp 18628 89
imp 18623 18629
imp 18630 89
* 16355 1
= 18632 5
imp 18633 89
all 18634
imp 18635 89
+ 794 5
= 18637 18624
imp 18638 89
all 18639
imp 18640 89
imp 18641 89
imp 18623 18642
imp 18643 89
imp 18636 18644
imp 18631 18645
all 18646
= 169 16878
imp 18648 89
all 18649
imp 18650 89
+ 16883 17
= 1036 18652
imp 18653 89
all 18654
imp 18655 89
imp 18656 89
imp 18651 18657
imp 18658 89
* 16878 1
= 18660 5
imp 18661 89
all 18662
imp 18663 89
= 5262 18652
imp 18665 89
all 18666
imp 18667 89
imp 18668 89
imp 18651 18669
imp 18670 89
imp 18664 18671
imp 18659 18672
all 18673
all 18674
= 1179 536
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
imp 534 18680
imp 18681 89
+ 1179 5
= 18683 536
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 534 18688
imp 18689 89
imp 548 18690
imp 18682 18691
all 18692
all 18693
all 18694
spec 562 586 2370
spec 18695 442 18696
spec 18675 5 18697
spec 18647 1 18698
spec 18617 18619 18699
mp 602 18700 2370
= 17752 18425
imp 18702 89
all 18703
imp 18704 89
* 844 593
s 18706
* 18707 127
s 18708
= 18603 18709
imp 18710 89
all 18711
imp 18712 89
* 18709 5
= 18603 18714
imp 18715 89
all 18716
imp 18717 89
imp 18713 18718
= 18632 17
imp 18720 89
all 18721
imp 18722 89
= 18632 69
imp 18724 89
all 18725
imp 18726 89
imp 18723 18727
all 18728
spec 342 18359 2370
spec 18729 18362 18730
spec 18719 18618 18731
= 7 586
imp 18733 89
all 18734
imp 18735 89
* 6 593
s 18737
* 18738 1
= 18739 18709
imp 18740 89
all 18741
imp 18742 89
imp 18736 18743
spec 18744 5 2370
mp 585 18745 2370
mp 18705 18732 18746
mp 18602 18701 18747
intro 18748
intro 18749
gen 18750
gen 18751
mp 18440 18598 18752
intro 18753
mp 18443 18449 18754
intro 18755
mp 18411 2370 18756
intro 18757
gen 18758
mp 18370 18393 18759
intro 18760
dne 18761
intro 18762
intro 18763
intro 18764
gen 18765
gen 18766
gen 18767
gen 18768
mp 626 18357 18769
intro 18770
mp 534 2370 2370
intro 18772
intro 18773
mp 542 2370 18774
intro 18775
dne 18776
mp 534 2370 18777
mp 540 2370 2370
intro 18779
intro 18780
mp 542 2370 18781
intro 18782
dne 18783
+ 586 17
= 18785 18394
imp 18786 89
all 18787
imp 18788 89
= 17674 17
imp 18790 89
all 18791
+ 17134 127
= 1505 18793
imp 18794 89
all 18795
imp 18796 89
* 8 17094
+ 18798 112
= 18785 18799
spec 18795 8 2370
* 18 17129
+ 18802 127
= 16816 18803
* 5 17094
+ 18805 112
subst 14113 586 18806 2370 14173
* 17 17129
+ 18808 127
+ 18809 1
= 18810 18803
* 17129 5
= 1 18812
refl 17674
law 18814
subst 18813 17674 17 2370 18815
subst 2689 17 17674 18816 2941
+ 18809 18812
= 18818 1
* 1 10709
+ 6227 112
+ 10710 18821
+ 5 18822
+ 6239 18823
+ 18820 18824
+ 1 18825
= 1 18803
= 18803 1
+ 10710 6227
+ 5 18829
+ 6239 18830
+ 18820 18831
+ 1 18832
+ 18833 112
+ 10730 3272
+ 17 18835
+ 11241 18836
+ 11939 18837
+ 5 18838
+ 18839 127
= 18840 1
+ 18832 112
+ 1 18842
+ 18838 127
+ 5 18844
= 18845 8
= 18844 1
+ 18831 112
+ 18820 18848
+ 18837 127
+ 11939 18850
+ 11939 1
= 18851 18852
= 18850 1
+ 18830 112
+ 6239 18855
+ 18836 127
+ 11241 18857
+ 11241 1
= 18858 18859
= 18857 1
+ 18829 112
+ 5 18862
+ 18835 127
+ 17 18864
= 18865 25
+ 18835 1
+ 3272 1
+ 10730 18868
= 18867 18869
+ 5349 5
+ 18871 1
+ 5349 8
= 18872 18873
all 18874
spec 23 10710 2370
spec 18875 6227 18876
spec 18870 112 18877
refl 18863
law 18879
subst 18866 18862 18822 18878 18880
+ 18836 1
+ 17 18867
= 18882 18883
+ 112 8
= 159 18885
all 18886
spec 23 5 2370
spec 18887 18829 18888
spec 18884 112 18889
subst 18861 18863 18823 18881 18890
refl 18856
law 18892
subst 18860 18855 18823 18891 18893
+ 18837 1
+ 11241 18882
= 18895 18896
+ 11379 5
+ 18898 1
+ 11379 8
= 18899 18900
all 18901
spec 23 6239 2370
spec 18902 18830 18903
spec 18897 112 18904
subst 18854 18856 18824 18894 18905
refl 18849
law 18907
subst 18853 18848 18824 18906 18908
+ 18838 1
+ 11939 18895
= 18910 18911
+ 11946 5
+ 18913 1
+ 11946 8
= 18914 18915
all 18916
spec 23 18820 2370
spec 18917 18831 18918
spec 18912 112 18919
subst 18847 18849 18825 18909 18920
refl 18843
law 18922
subst 18846 18842 18825 18921 18923
+ 18839 1
+ 5 18910
= 18925 18926
spec 23 1 2370
spec 22 18832 18928
spec 18927 112 18929
subst 18841 18843 18826 18924 18930
= 18803 14308
= 18802 1
+ 10709 442
+ 51 18934
* 13 18935
+ 5 17
+ 10703 586
+ 51 18938
* 18937 18939
= 18940 1
+ 18820 6239
+ 1 18942
+ 18943 18830
+ 11939 11241
+ 5 18945
+ 18946 18836
= 18947 1
+ 18942 18830
+ 1 18949
+ 18945 18836
+ 5 18951
= 18952 8
+ 18945 1
+ 11939 18859
= 18954 18955
spec 18917 6239 18918
spec 18956 18830 18957
refl 18950
law 18959
subst 18953 18949 18832 18958 18960
+ 18946 1
+ 5 18954
= 18962 18963
spec 22 18942 18928
spec 18964 18830 18965
subst 18948 18950 18833 18961 18966
* 1 18935
* 5 18935
+ 18968 18969
* 5 18939
* 17 18939
+ 18971 18972
= 18973 1
+ 18943 18969
+ 18946 18972
= 18976 18962
= 18972 1
* 5 18934
+ 8758 18979
* 17 51
* 17 18938
+ 18981 18982
= 18983 1
+ 5 18979
+ 17 18982
= 18986 25
+ 10703 1
* 17 18988
+ 10730 70
= 18989 18990
spec 11887 10709 11888
spec 18991 442 18992
refl 18985
law 18994
subst 18987 18979 18829 18993 18995
+ 1 18982
= 18983 18997
spec 53 5 2370
refl 18980
law 19000
subst 18998 8758 5 18999 19001
subst 18984 18985 18830 18996 19002
* 17 309
+ 18981 70
= 19004 19005
spec 11887 51 11888
spec 19006 18934 19007
subst 18978 18980 18830 19003 19008
refl 18975
law 19010
subst 18977 18969 18830 19009 19011
+ 1 18972
= 18973 19013
= 18971 1
* 1 18934
+ 52 19016
* 5 18938
+ 8758 19018
= 19019 1
+ 1 19016
+ 5 19018
= 19022 8
* 5 18988
+ 11939 59
= 19024 19025
spec 74 1 2370
spec 73 10709 19027
spec 19026 442 19028
refl 19021
law 19030
subst 19023 19016 18942 19029 19031
+ 1 19018
= 19019 19033
refl 19017
law 19035
subst 19034 52 1 8761 19036
subst 19020 19021 18943 19032 19037
* 5 309
+ 8758 59
= 19039 19040
spec 73 51 19027
spec 19041 18934 19042
subst 19015 19017 18943 19038 19043
refl 18970
law 19045
subst 19014 18968 18943 19044 19046
subst 18974 18975 18944 19012 19047
* 18937 1
+ 59 70
= 19049 19050
spec 80 1 2370
spec 79 5 19052
spec 19051 18935 19053
subst 18941 18970 18944 19048 19054
subst 18941 18944 18833 18967 19055
* 13 17094
* 18937 17129
= 19058 19049
= 17129 1
+ 18934 51
+ 18938 51
= 19062 1
+ 10709 9820
+ 10703 309
+ 51 18988
= 19065 19066
+ 5348 8
+ 5348 1
+ 5 19069
= 19068 19070
all 19071
spec 34 10709 2370
spec 19072 51 19073
spec 19067 442 19074
+ 10709 9849
+ 10703 9716
= 19077 18988
refl 19076
law 19079
subst 19078 9849 9820 9852 19080
+ 18938 1
+ 10703 1030
= 19082 19083
+ 5348 5
+ 19085 1
= 19086 19068
all 19087
spec 23 10709 2370
spec 19088 442 19089
spec 19084 51 19090
subst 19063 19076 19064 19081 19091
subst 19063 19064 18935 19075 19092
s 18934
= 1 19062
+ 18934 0
s 19096
+ 18938 0
s 19098
= 19099 193
add0 18934
law 19101
refl 19097
law 19103
subst 19100 19096 18934 19102 19104
addS 18934 0
law 19106
subst 19063 19097 19094 19105 19107
refl 19061
law 19109
subst 19095 19061 19094 19108 19110
= 17129 193
= 17128 1
+ 51 127
* 19114 442
* 9820 586
= 19116 1
+ 442 10709
spec 9850 10709 9851
+ 18483 10709
* 51 586
+ 19121 10703
+ 1 10703
= 19122 19123
spec 56 442 2370
refl 19120
law 19126
subst 19124 18483 442 19125 19127
= 11894 11896
spec 10089 127 10090
spec 19129 442 19130
subst 19117 19120 19118 19128 19131
subst 19117 19118 18934 19119 19132
= 17128 3278
= 634 1
+ 127 51
spec 12347 51 12348
= 1 9849
= 9849 1
s 8589
= 9856 193
add0 127
law 19142
refl 19140
law 19144
subst 19141 8589 127 19143 19145
addS 127 0
law 19147
subst 19139 19140 632 19146 19148
refl 19136
law 19150
subst 19138 19136 632 19149 19151
subst 19135 19136 19114 19137 19152
refl 17093
law 19154
subst 19134 632 19114 19153 19155
subst 19113 19115 18934 19133 19156
refl 17094
law 19158
subst 19112 17093 18934 19157 19159
subst 19060 19094 19061 19111 19160
subst 19060 19061 18935 19093 19161
refl 19057
law 19163
subst 19059 17094 18935 19162 19164
= 18802 17134
spec 18339 1 18340
refl 18798
law 19168
subst 19166 8 13 19167 19169
subst 18933 19057 18936 19165 19170
subst 18933 18936 18833 19056 19171
refl 18799
law 19173
subst 18932 18798 18833 19172 19174
subst 18828 18834 18826 18931 19175
subst 18827 18799 18826 19176 19174
+ 18823 18943
+ 3272 127
+ 10730 19179
+ 17 19180
+ 19181 18946
= 19182 1
+ 6239 18822
+ 18820 19184
+ 1 19185
+ 5 19186
+ 11241 19180
+ 11939 19188
+ 5 19189
+ 17 19190
= 19191 1
+ 5 19185
+ 1 19193
+ 17 19189
+ 5 19195
= 19196 8
= 19195 1
+ 5 19184
+ 18820 19199
+ 17 19188
+ 11939 19201
= 19202 18852
+ 17 18859
+ 11241 25
= 19204 19205
+ 5 113
= 18885 19207
all 19208
spec 34 5 2370
spec 19209 6239 19210
spec 19206 18822 19211
refl 19200
law 19213
subst 19203 19199 18824 19212 19214
+ 17 18852
+ 11939 25
= 19216 19217
spec 19209 18820 19210
spec 19218 19184 19219
subst 19198 19200 18825 19215 19220
refl 19194
law 19222
subst 19197 19193 18825 19221 19223
spec 19209 1 19210
spec 32 19185 19225
subst 19192 19194 18826 19224 19226
+ 18822 18943
+ 5 19228
+ 19180 18946
+ 17 19230
= 19231 25
= 19230 1
+ 6239 18821
+ 18820 19234
+ 1 19235
+ 10710 19236
+ 11241 19179
+ 11939 19238
+ 5 19239
+ 10730 19240
= 19241 1
+ 10710 19235
+ 1 19243
+ 10730 19239
+ 5 19245
= 19246 8
= 19245 1
+ 10710 19234
+ 18820 19249
+ 10730 19238
+ 11939 19251
= 19252 18852
+ 10730 18859
+ 10730 1
+ 11241 19255
= 19254 19256
+ 5349 1
+ 5 19258
= 18873 19259
all 19260
spec 34 10710 2370
spec 19261 6239 19262
spec 19257 18821 19263
refl 19250
law 19265
subst 19253 19249 19184 19264 19266
+ 10730 18852
+ 11939 19255
= 19268 19269
spec 19261 18820 19262
spec 19270 19234 19271
subst 19248 19250 19185 19267 19272
refl 19244
law 19274
subst 19247 19243 19185 19273 19275
+ 10730 8
+ 5 19255
= 19277 19278
spec 19261 1 19262
spec 19279 19235 19280
subst 19242 19244 19186 19276 19281
+ 18821 18943
+ 10710 19283
+ 19179 18946
+ 10730 19285
= 19286 19255
= 19285 1
+ 6239 112
+ 18820 19289
+ 1 19290
+ 6227 19291
+ 11241 127
+ 11939 19293
+ 5 19294
+ 3272 19295
= 19296 1
+ 6227 19290
+ 1 19298
+ 3272 19294
+ 5 19300
= 19301 8
= 19300 1
+ 6227 19289
+ 18820 19304
+ 3272 19293
+ 11939 19306
= 19307 18852
+ 3272 18859
+ 11241 18868
= 19309 19310
+ 3266 8
+ 5 10134
= 19312 19313
all 19314
spec 34 6227 2370
spec 19315 6239 19316
spec 19311 112 19317
refl 19305
law 19319
subst 19308 19304 19234 19318 19320
+ 3272 18852
+ 11939 18868
= 19322 19323
spec 19315 18820 19316
spec 19324 19289 19325
subst 19303 19305 19235 19321 19326
refl 19299
law 19328
subst 19302 19298 19235 19327 19329
+ 3272 8
+ 5 18868
= 19331 19332
spec 19315 1 19316
spec 19333 19290 19334
subst 19297 19299 19236 19330 19335
+ 112 18943
+ 6227 19337
+ 127 18946
+ 3272 19339
= 19340 18868
= 19339 1
+ 112 18942
+ 1 19343
+ 127 18945
+ 5 19345
= 19346 8
= 19345 1
+ 112 6239
+ 18820 19349
+ 127 11241
+ 11939 19351
= 19352 18852
= 128 14308
spec 15 112 2370
spec 19354 6239 19355
refl 19350
law 19357
subst 19353 19349 19289 19356 19358
+ 127 18852
+ 11939 128
= 19360 19361
+ 442 8
+ 5 2176
= 19363 19364
all 19365
spec 34 112 2370
spec 19366 18820 19367
spec 19362 6239 19368
subst 19348 19350 19290 19359 19369
refl 19344
law 19371
subst 19347 19343 19290 19370 19372
+ 5 128
= 10161 19374
spec 19366 1 19367
spec 19375 18942 19376
subst 19342 19344 19291 19373 19377
refl 19338
law 19379
subst 19341 19337 19291 19378 19380
+ 19179 1
+ 3272 128
= 19382 19383
+ 3266 5
+ 19385 1
= 19386 19312
all 19387
spec 23 6227 2370
spec 19388 112 19389
spec 19384 18943 19390
subst 19288 19338 19292 19381 19391
subst 19288 19292 19236 19336 19392
refl 19284
law 19394
subst 19287 19283 19236 19393 19395
+ 19180 1
+ 10730 19382
= 19397 19398
spec 18875 18821 18876
spec 19399 18943 19400
subst 19233 19284 19237 19396 19401
subst 19233 19237 19186 19282 19402
refl 19229
law 19404
subst 19232 19228 19186 19403 19405
+ 19181 1
+ 17 19397
= 19407 19408
spec 18887 18822 18888
spec 19409 18943 19410
subst 19183 19229 19187 19406 19411
subst 19183 19187 18826 19227 19412
+ 18823 17674
+ 19181 18812
= 19415 19407
= 18812 1
* 18935 1
* 18939 5
= 19419 1
* 18934 1
+ 55 19421
* 18938 5
+ 240 19423
= 19424 1
+ 1 19421
+ 5 19423
= 19427 8
= 19423 1
* 10709 1
+ 19430 6005
* 10703 5
+ 19432 6301
= 19433 1
+ 18820 6005
+ 11939 6301
= 19436 18852
refl 19435
law 19438
subst 19437 6005 6239 11251 19439
= 19433 11903
= 19432 1
* 127 6239
* 442 11241
= 19444 1
* 5435 442
spec 6291 442 6292
* 5353 442
* 3834 586
= 19449 3278
refl 19448
law 19451
subst 19450 5353 5435 6263 19452
= 1 19449
spec 5368 442 6307
subst 19454 19448 19443 19455 19452
subst 19445 19448 19446 19453 19456
subst 19445 19446 18820 19447 19457
* 127 6005
* 442 6301
= 19460 6005
refl 19459
law 19462
subst 19461 6005 6239 11251 19463
spec 12113 1 12114
subst 19442 19459 19443 19464 19465
subst 19442 19443 18820 19458 19466
refl 19431
law 19468
subst 19441 19430 18820 19467 19469
subst 19434 19435 18942 19440 19470
* 18938 1
+ 12111 3262
= 19472 19473
* 19085 1
+ 12137 59
= 19475 19476
all 19477
spec 80 10709 2370
spec 19478 442 19479
spec 19474 1 19480
subst 19429 19431 18942 19471 19481
refl 19426
law 19483
subst 19428 19421 18942 19482 19484
+ 1 19423
= 19424 19486
refl 19422
law 19488
subst 19487 55 1 11905 19489
subst 19425 19426 18943 19485 19490
* 18939 1
+ 55 19472
= 19492 19493
spec 10089 18934 10090
spec 19494 1 19495
subst 19420 19422 18943 19491 19496
= 18812 64
subst 19498 17094 18935 19162 18815
subst 19417 19418 18943 19497 19499
refl 19414
law 19501
subst 19416 17674 18943 19500 19502
+ 1 18812
= 18818 19504
= 18809 1
= 18809 14308
= 18808 1
= 18808 70
refl 18805
law 19510
subst 19509 17094 18935 19162 19511
subst 19508 18969 18830 19009 19512
refl 18806
law 19514
subst 19507 18805 18830 19513 19515
subst 19506 18855 18823 18891 19516
+ 18806 17674
refl 19518
law 19519
subst 19505 18806 18823 19517 19520
subst 18819 19414 19178 19503 19521
subst 18819 19178 18826 19413 19522
subst 18819 18826 18799 19177 19523
subst 18811 17674 17 18817 19524
subst 18804 18806 586 18807 19525
mp 18800 18801 19526
intro 19527
mp 18797 2370 19528
intro 19529
gen 19530
mp 18792 2370 19531
intro 19532
dne 19533
mp 18789 2370 19534
intro 19535
gen 19536
mp 539 18784 19537
intro 19538
dne 19539
mp 553 18778 19540
intro 19541
intro 19542
intro 19543
gen 19544
gen 19545
gen 19546
gen 19547
gen 19548
mp 563 18771 19549
intro 19550
+ 3136 17
* 737 19552
+ 112 19553
= 19554 1
* 1 11435
* 112 112
* 17 19557
* 1 19558
+ 17 11435
+ 5 19560
+ 19559 19561
+ 19556 19562
+ 10700 19563
+ 64 19564
* 5 19552
+ 19566 112
* 19567 632
+ 19568 17
= 1 19569
= 19569 1
+ 19559 19560
+ 19556 19572
+ 10700 19573
+ 64 19574
+ 19575 5
* 112 127
* 5 19577
* 127 127
* 112 19579
* 5 19580
+ 112 19577
+ 19581 19582
+ 19578 19583
+ 10742 19584
+ 6231 19585
+ 19586 17
= 19587 1
+ 19574 5
+ 64 19589
+ 19585 17
+ 6231 19591
= 19592 11459
= 19591 1
+ 19573 5
+ 10700 19595
+ 19584 17
+ 10742 19597
= 19598 10770
= 19597 1
+ 19572 5
+ 19556 19601
+ 19583 17
+ 19578 19603
+ 19578 1
= 19604 19605
= 19603 1
+ 19560 5
+ 19559 19608
+ 19582 17
+ 19581 19610
+ 19581 1
= 19611 19612
= 19610 1
+ 5 11435
+ 17 19615
+ 112 25
+ 17 113
= 19617 19618
all 19375
spec 34 17 2370
spec 19620 5 19621
spec 19619 11435 19622
+ 17 11436
+ 19577 17
+ 112 19625
= 19626 113
+ 19577 1
+ 1 19577
= 19628 19629
spec 15 11435 2370
spec 19630 5 19631
refl 19624
law 19633
subst 19627 11436 19615 19632 19634
+ 19582 1
+ 112 19628
= 19636 19637
spec 10163 11435 10164
spec 19638 5 19639
subst 19614 19624 19616 19635 19640
subst 19614 19616 19561 19623 19641
refl 19609
law 19643
subst 19613 19608 19561 19642 19644
+ 19583 1
+ 19581 19636
= 19646 19647
* 442 442
* 127 19649
* 17 19650
+ 19651 5
+ 19652 1
+ 19651 8
= 19653 19654
all 19655
spec 23 19559 2370
spec 19656 19560 19657
spec 19648 5 19658
subst 19607 19609 19562 19645 19659
refl 19602
law 19661
subst 19606 19601 19562 19660 19662
+ 19584 1
+ 19578 19646
= 19664 19665
* 17 10709
+ 19667 5
+ 19668 1
+ 19667 8
= 19669 19670
all 19671
spec 23 19556 2370
spec 19672 19572 19673
spec 19666 5 19674
subst 19600 19602 19563 19663 19675
refl 19596
law 19677
subst 19599 19595 19563 19676 19678
+ 19585 1
+ 10742 19664
= 19680 19681
spec 11144 19573 11145
spec 19682 5 19683
subst 19594 19596 19564 19679 19684
refl 19590
law 19686
subst 19593 19589 19564 19685 19687
+ 19586 1
+ 6231 19680
= 19689 19690
spec 12367 19574 12368
spec 19691 5 19692
subst 19588 19590 19565 19688 19693
= 19569 42
= 19568 1
+ 19556 17
+ 64 19697
+ 51 112
* 19698 19699
+ 19578 112
+ 6231 19701
* 19702 19114
= 19703 1
+ 64 10700
+ 19705 19573
+ 6231 10742
+ 19707 1
+ 6231 10770
= 19708 19709
spec 12367 10700 12368
spec 19710 19573 19711
* 64 19699
* 19697 19699
+ 19713 19714
* 6231 19114
* 19701 19114
+ 19716 19717
= 19718 1
+ 19705 19714
+ 19707 19717
= 19721 19708
= 19717 1
+ 19556 19559
+ 19724 19560
+ 19578 19581
+ 19726 1
+ 19578 19612
= 19727 19728
spec 19672 19559 19673
spec 19729 19560 19730
* 19556 19699
* 17 19699
+ 19732 19733
* 19578 19114
* 112 19114
+ 19735 19736
= 19737 1
+ 19724 19733
+ 19726 19736
= 19740 19727
= 19736 1
+ 18981 11435
* 112 51
+ 19744 19577
= 19745 19629
spec 53 17 2370
refl 19743
law 19748
subst 19746 18981 17 19747 19749
* 112 309
+ 19744 331
= 19751 19752
* 127 8
+ 4546 5353
= 19754 19755
all 19756
spec 74 17 2370
spec 19757 51 19758
spec 19753 112 19759
subst 19742 19743 19560 19750 19760
refl 19739
law 19762
subst 19741 19733 19560 19761 19763
+ 1 19736
= 19737 19765
= 19735 1
* 19556 51
* 19556 112
+ 19768 19769
* 19578 51
* 19578 127
+ 19771 19772
= 19773 1
+ 19556 19769
+ 19578 19772
= 19776 19605
= 19772 1
* 11435 112
* 1 19779
* 19577 127
* 5 19781
= 19782 59
* 19577 1
* 112 5353
= 19784 19785
* 4546 1
= 19787 6314
all 19788
spec 86 17 2370
spec 19789 112 19790
spec 19786 112 19791
refl 19780
law 19793
subst 19783 19779 19558 19792 19794
* 19578 1
* 5 19784
= 19796 19797
spec 85 11435 6235
spec 19798 112 19799
subst 19778 19780 19559 19795 19800
refl 19775
law 19802
subst 19777 19769 19559 19801 19803
+ 1 19772
= 19773 19805
spec 53 19556 2370
refl 19770
law 19808
subst 19806 19768 19556 19807 19809
subst 19774 19775 19724 19804 19810
* 19578 309
+ 19771 19796
= 19812 19813
* 19667 8
* 19667 5
* 19667 1
+ 19816 19817
= 19815 19818
all 19819
spec 74 19556 2370
spec 19820 51 19821
spec 19814 112 19822
subst 19767 19770 19724 19811 19823
refl 19734
law 19825
subst 19766 19732 19724 19824 19826
subst 19738 19739 19725 19764 19827
* 19701 1
+ 19796 331
= 19829 19830
* 19668 1
+ 19817 59
= 19832 19833
all 19834
spec 80 19556 2370
spec 19835 17 19836
spec 19831 19699 19837
subst 19723 19734 19725 19828 19838
subst 19723 19725 19573 19731 19839
refl 19720
law 19841
subst 19722 19714 19573 19840 19842
+ 1 19717
= 19718 19844
= 19716 1
* 64 51
+ 19847 11384
* 6231 51
+ 19849 11387
= 19850 1
+ 64 11384
+ 6231 11387
= 19853 11459
refl 19852
law 19855
subst 19854 11384 10700 11427 19856
+ 1 11387
= 19850 19858
spec 53 64 2370
refl 19848
law 19861
subst 19859 19847 64 19860 19862
subst 19851 19852 19705 19857 19863
* 6231 309
+ 19849 6232
= 19865 19866
spec 12328 51 12329
spec 19867 112 19868
subst 19846 19848 19705 19864 19869
refl 19715
law 19871
subst 19845 19713 19705 19870 19872
subst 19719 19720 19706 19843 19873
* 19702 1
+ 6232 19829
= 19875 19876
spec 11441 19697 11442
spec 19877 19699 19878
subst 19704 19715 19706 19874 19879
subst 19704 19706 19575 19712 19880
* 19698 376
* 19702 632
= 19883 19875
= 632 1
+ 112 51
spec 19354 51 19355
= 1 19136
= 19136 1
s 8556
= 19140 193
add0 112
law 19892
refl 19890
law 19894
subst 19891 8556 112 19893 19895
addS 112 0
law 19897
subst 19889 19890 376 19896 19898
refl 19886
law 19900
subst 19888 19886 376 19899 19901
subst 19885 19886 19699 19887 19902
refl 19882
law 19904
subst 19884 376 19699 19903 19905
* 1 632
= 19568 19907
= 19567 1
+ 64 19556
+ 19910 17
+ 6231 19578
+ 19912 1
+ 6231 19605
= 19913 19914
spec 12367 19556 12368
spec 19915 17 19916
= 19567 16816
= 19566 1
* 1 19615
* 5 25
+ 6231 59
= 19921 19922
spec 73 5 19027
spec 19923 11435 19924
= 19566 59
= 19552 1
= 19552 42
= 5353 5435
spec 66 112 2370
spec 19929 17 19930
refl 519
law 19932
subst 19928 426 11435 19931 19933
subst 19927 11436 19615 19632 19934
refl 522
law 19936
subst 19926 519 19615 19935 19937
subst 19919 19920 19910 19925 19938
refl 523
law 19940
subst 19918 522 19910 19939 19941
subst 19909 19911 19698 19917 19942
refl 524
law 19944
subst 19908 523 19698 19943 19945
subst 19696 19882 19700 19906 19946
subst 19696 19700 19575 19881 19947
refl 525
law 19949
subst 19695 524 19575 19948 19950
subst 19571 19576 19565 19694 19951
subst 19570 525 19565 19952 19950
+ 19559 19615
+ 19556 19954
+ 10700 19955
+ 64 19956
+ 17 19957
+ 17 19577
+ 19581 19959
+ 19578 19960
+ 10742 19961
+ 6231 19962
+ 112 19963
= 19964 1
+ 17 19956
+ 64 19966
+ 112 19962
+ 6231 19968
= 19969 11459
= 19968 1
+ 17 19955
+ 10700 19972
+ 112 19961
+ 10742 19974
= 19975 10770
= 19974 1
+ 17 19954
+ 19556 19978
+ 112 19960
+ 19578 19980
= 19981 19605
= 19980 1
+ 19559 19616
+ 112 19959
+ 19581 19985
= 19986 19612
refl 19984
law 19988
subst 19987 19616 19561 19623 19989
+ 112 19612
+ 19581 113
= 19991 19992
spec 19620 19559 19621
spec 19993 19615 19994
subst 19983 19984 19562 19990 19995
refl 19979
law 19997
subst 19982 19978 19562 19996 19998
+ 112 19605
+ 19578 113
= 20000 20001
spec 19620 19556 19621
spec 20002 19954 20003
subst 19977 19979 19563 19999 20004
refl 19973
law 20006
subst 19976 19972 19563 20005 20007
+ 112 10770
+ 10742 113
= 20009 20010
spec 19620 10700 19621
spec 20011 19955 20012
subst 19971 19973 19564 20008 20013
refl 19967
law 20015
subst 19970 19966 19564 20014 20016
+ 112 11459
+ 6231 113
= 20018 20019
spec 19620 64 19621
spec 20020 19956 20021
subst 19965 19967 19565 20017 20022
= 19554 113
= 19553 1
+ 1 10109
+ 51 20026
* 20027 19615
+ 5 5616
+ 51 20029
* 20030 19959
= 20031 1
+ 10700 19724
+ 64 20033
+ 19615 20034
+ 10742 19726
+ 6231 20036
+ 19959 20037
= 20038 1
+ 19559 11435
+ 19556 20040
+ 10700 20041
+ 64 20042
+ 5 20043
+ 19581 19577
+ 19578 20045
+ 10742 20046
+ 6231 20047
+ 17 20048
= 20049 1
+ 5 20042
+ 64 20051
+ 17 20047
+ 6231 20053
= 20054 11459
= 20053 1
+ 5 20041
+ 10700 20057
+ 17 20046
+ 10742 20059
= 20060 10770
= 20059 1
+ 5 20040
+ 19556 20063
+ 17 20045
+ 19578 20065
= 20066 19605
+ 17 19612
+ 19581 25
= 20068 20069
spec 19209 19559 19210
spec 20070 11435 20071
refl 20064
law 20073
subst 20067 20063 19954 20072 20074
+ 17 19605
+ 19578 25
= 20076 20077
spec 19209 19556 19210
spec 20078 20040 20079
subst 20062 20064 19955 20075 20080
refl 20058
law 20082
subst 20061 20057 19955 20081 20083
+ 17 10770
+ 10742 25
= 20085 20086
spec 19209 10700 19210
spec 20087 20041 20088
subst 20056 20058 19956 20084 20089
refl 20052
law 20091
subst 20055 20051 19956 20090 20092
+ 17 11459
+ 6231 25
= 20094 20095
spec 19209 64 19210
spec 20096 20042 20097
subst 20050 20052 19957 20093 20098
+ 11435 20034
+ 5 20100
+ 19577 20037
+ 17 20102
= 20103 25
= 20102 1
+ 11435 20033
+ 64 20106
+ 19577 20036
+ 6231 20108
= 20109 11459
= 20108 1
+ 11435 19724
+ 10700 20112
+ 19577 19726
+ 10742 20114
= 20115 10770
= 20114 1
+ 11435 19559
+ 19556 20118
+ 19577 19581
+ 19578 20120
= 20121 19605
spec 19630 19559 19631
refl 20119
law 20124
subst 20122 20118 20040 20123 20125
+ 19577 19605
+ 19578 19628
= 20127 20128
+ 10709 8
+ 10709 1
+ 5 20131
= 20130 20132
all 20133
spec 34 11435 2370
spec 20134 19556 20135
spec 20129 19559 20136
subst 20117 20119 20041 20126 20137
refl 20113
law 20139
subst 20116 20112 20041 20138 20140
+ 19577 10770
+ 10742 19628
= 20142 20143
spec 20134 10700 20135
spec 20144 19724 20145
subst 20111 20113 20042 20141 20146
refl 20107
law 20148
subst 20110 20106 20042 20147 20149
+ 19577 11459
+ 6231 19628
= 20151 20152
spec 20134 64 20135
spec 20153 20033 20154
subst 20105 20107 20043 20150 20155
refl 20101
law 20157
subst 20104 20100 20043 20156 20158
+ 19959 1
+ 17 19628
= 20160 20161
spec 18887 11435 18888
spec 20162 20034 20163
subst 20039 20101 20044 20159 20164
subst 20039 20044 19957 20099 20165
* 51 19615
* 20026 19615
+ 20167 20168
* 51 19959
* 20029 19959
+ 20170 20171
= 20172 1
+ 19615 20168
+ 19959 20171
= 20175 20160
= 20171 1
+ 10700 19559
+ 19910 20178
+ 10742 19581
+ 19912 20180
= 20181 1
+ 19556 20178
+ 64 20183
+ 19578 20180
+ 6231 20185
= 20186 11459
+ 19578 10770
+ 10742 19605
= 20188 20189
+ 19667 1
+ 5 20191
= 19670 20192
all 20193
spec 34 19556 2370
spec 20194 10700 20195
spec 20190 19559 20196
refl 20184
law 20198
subst 20187 20183 20033 20197 20199
spec 19915 20178 19916
subst 20182 20184 20034 20200 20201
* 10109 19615
+ 19920 20203
* 5 19959
* 5616 19959
+ 20205 20206
= 20207 1
+ 19910 20203
+ 19912 20206
= 20210 19913
= 20206 1
* 10109 5
* 10109 11435
+ 20213 20214
* 5616 17
* 5616 19577
+ 20216 20217
= 20218 1
+ 10700 20214
+ 10742 20217
= 20221 10770
= 20217 1
* 112 11435
* 1 20224
* 127 19577
* 5 20226
= 20227 59
= 20226 1
* 426 112
* 3136 127
= 20231 5435
refl 20230
law 20233
subst 20232 426 11435 19931 20234
= 1 20231
* 3136 1
* 127 331
= 20237 20238
spec 5369 17 5370
spec 20239 112 20240
subst 20236 20230 20224 20241 20234
subst 20229 20230 19779 20235 20242
subst 20229 19779 19558 19792 20243
refl 20225
law 20245
subst 20228 20224 19558 20244 20246
= 5617 6258
spec 85 112 6235
spec 20248 11435 20249
subst 20223 20225 19559 20247 20250
refl 20220
law 20252
subst 20222 20214 19559 20251 20253
+ 1 20217
= 20218 20255
= 20216 1
* 1 148
* 5 146
= 20259 59
spec 19929 5 19930
refl 20258
law 20262
subst 20260 148 10699 20261 20263
spec 20248 5 20249
subst 20257 20258 10700 20264 20265
refl 20215
law 20267
subst 20256 20213 10700 20266 20268
subst 20219 20220 20178 20254 20269
* 5616 25
+ 20216 5617
= 20271 20272
* 6006 8
+ 6007 6267
= 20274 20275
all 20276
spec 74 10109 2370
spec 20277 5 20278
spec 20273 11435 20279
subst 20212 20215 20178 20270 20280
refl 20209
law 20282
subst 20211 20203 20178 20281 20283
+ 1 20206
= 20207 20285
refl 20204
law 20287
subst 20286 19920 19910 19925 20288
subst 20208 20209 20179 20284 20289
* 20029 1
+ 59 5617
= 20291 20292
spec 79 10109 19052
spec 20293 19615 20294
subst 20177 20204 20179 20290 20295
subst 20177 20179 20034 20202 20296
refl 20174
law 20298
subst 20176 20168 20034 20297 20299
+ 1 20171
= 20172 20301
= 20170 1
* 51 11435
+ 240 20304
* 51 19577
+ 10023 20306
= 20307 1
+ 5 20304
+ 17 20306
= 20310 25
spec 56 11435 2370
refl 20309
law 20313
subst 20311 20304 11435 20312 20314
+ 1 20306
= 20307 20316
refl 20305
law 20318
subst 20317 240 5 11525 20319
subst 20308 20309 19615 20315 20320
* 51 25
+ 10023 55
= 20322 20323
spec 11360 5 11361
spec 20324 11435 20325
subst 20303 20305 19615 20321 20326
refl 20169
law 20328
subst 20302 20167 19615 20327 20329
subst 20173 20174 20035 20300 20330
* 20030 1
+ 55 20291
= 20332 20333
spec 10089 20026 10090
spec 20334 19615 20335
subst 20032 20169 20035 20331 20336
subst 20032 20035 19957 20166 20337
* 20027 519
* 20030 19552
= 20340 20332
refl 20339
law 20342
subst 20341 519 19615 19935 20343
* 1 19552
= 19553 20345
= 737 1
+ 20026 51
+ 20029 51
= 20349 1
+ 51 10109
+ 1 20351
+ 5 309
= 20353 9747
spec 34 1 2370
spec 33 51 20355
spec 20354 10109 20356
+ 10109 51
+ 1 20358
+ 5616 51
+ 5 20360
= 20361 8
+ 5616 1
+ 1 5616
= 20363 20364
spec 15 10109 2370
spec 20365 51 20366
refl 20359
law 20368
subst 20362 20358 20351 20367 20369
+ 20029 1
+ 5 20363
= 20371 20372
spec 22 10109 18928
spec 20373 51 20374
subst 20350 20359 20352 20370 20375
subst 20350 20352 20027 20357 20376
s 20026
= 1 20349
+ 20026 0
s 20380
+ 20029 0
s 20382
= 20383 193
add0 20026
law 20385
refl 20381
law 20387
subst 20384 20380 20026 20386 20388
addS 20026 0
law 20390
subst 20350 20381 20378 20389 20391
refl 20348
law 20393
subst 20379 20348 20378 20392 20394
= 737 193
= 639 1
* 19699 1
* 19114 5
= 20399 1
+ 55 331
+ 240 4546
= 20402 1
+ 1 331
+ 5 4546
= 20405 8
spec 19929 1 19930
refl 20404
law 20408
subst 20406 331 10109 20407 20409
+ 1 4546
= 20402 20411
refl 20401
law 20413
subst 20412 55 1 11905 20414
subst 20403 20404 20026 20410 20415
* 19114 1
+ 55 5353
= 20417 20418
spec 10089 112 10090
spec 20419 1 20420
subst 20400 20401 20026 20416 20421
= 639 64
refl 381
law 20424
subst 20423 376 19699 19903 20425
subst 20397 20398 20026 20422 20426
refl 518
law 20428
subst 20396 381 20026 20427 20429
subst 20347 20378 20348 20395 20430
subst 20347 20348 20027 20377 20431
refl 520
law 20433
subst 20346 518 20027 20432 20434
subst 20025 20339 20028 20344 20435
subst 20025 20028 19957 20338 20436
refl 521
law 20438
subst 20024 520 19957 20437 20439
subst 19555 19958 19565 20023 20440
subst 19555 19565 525 19953 20441
gen 20442
gen 20443
gen 20444
gen 20445
mp 530 19551 20446
intro 20447
imp 497 18366
all 20449
imp 20450 89
all 20451
imp 20452 89
imp 204 20453
all 20454
spec 20454 1 2370
spec 92 1 2370
mp 92 20456 20457
intro 20458
imp 380 18366
all 20460
imp 20461 89
all 20462
imp 20463 89
imp 234 20464
imp 20454 20465
all 20466
imp 1746 508
all 20468
imp 20469 89
all 20470
imp 20471 89
imp 97 20472
ind 20454
* 6 112
s 20475
* 20476 1
* 260 0
s 20478
= 20477 20479
imp 20480 89
all 20481
imp 20482 89
imp 1746 20483
all 20484
spec 20470 0 2370
spec 181 1 2370
imp 97 186
imp 258 20488
all 13328
spec 125 193 2370
spec 20490 0 20491
spec 20489 1 20492
mp 1746 20493 2370
mp 97 20494 6500
mp 180 20487 20495
intro 20496
dne 20497
intro 20498
gen 20499
mp 20485 20486 20500
intro 20501
intro 20502
mp 20473 20474 20503
spec 17633 5 17634
mp 102 20505 17636
mp 234 20506 2370
mp 204 2370 20507
* 17129 17
s 20509
= 18376 20510
imp 20511 89
all 20512
imp 20513 89
imp 8363 20514
all 20515
imp 20516 89
all 20517
imp 20518 89
* 458 5
= 20520 18567
imp 20521 89
all 20522
imp 20523 89
imp 20524 89
all 20525
* 588 5
= 20527 18578
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
imp 8322 20534
imp 8155 20535
imp 17127 20536
imp 17120 20537
imp 16705 17177
imp 322 20539
all 20540
* 756 5
s 18603
= 20542 20543
imp 20544 89
all 20545
imp 20546 89
imp 20547 89
all 20548
imp 20549 89
imp 234 20550
imp 5506 20551
imp 20541 20552
imp 17173 20553
all 20554
= 309 593
imp 20556 89
all 20557
imp 20558 89
= 59 761
imp 20560 89
all 20561
imp 20562 89
imp 441 20563
imp 322 20564
all 20565
* 789 5
* 16429 1
s 20568
= 20567 20569
imp 20570 89
all 20571
imp 20572 89
imp 20573 89
all 20574
imp 20575 89
imp 234 20576
imp 453 20577
imp 20566 20578
imp 20559 20579
all 20580
all 20581
spec 474 112 2370
spec 20582 17 20583
spec 20555 17 20584
spec 20538 5 20585
mp 437 20586 2370
mp 449 20587 2370
spec 92 17 2370
mp 8099 20588 20589
mp 811 20590 2370
= 7 634
imp 20592 89
all 20593
imp 20594 89
* 18707 17
s 20596
= 18739 20597
imp 20598 89
all 20599
imp 20600 89
imp 20595 20601
all 20602
imp 20603 89
all 20604
imp 20605 89
= 7 844
imp 20607 89
all 20608
imp 20609 89
* 17386 1
* 17417 17
s 20612
= 20611 20613
imp 20614 89
all 20615
imp 20616 89
imp 20610 20617
all 20618
imp 20619 89
all 20620
imp 20621 89
* 127 20597
+ 20623 17
* 18707 20624
s 20625
= 18739 20626
imp 20627 89
all 20628
imp 20629 89
imp 20595 20630
all 20631
* 17 18567
+ 20633 1
spec 20620 20634 2370
* 789 1
= 20636 5
imp 20637 89
all 20638
imp 20639 89
s 18812
* 18425 20641
* 112 20641
+ 20643 5
* 17129 20644
s 20645
= 1 20626
* 18707 1
s 20648
* 127 20649
+ 20650 1
* 18707 20651
s 20652
* 18709 20649
= 20653 20654
* 17417 1
s 20656
* 5 20657
+ 20658 1
* 17417 20659
s 20660
* 17417 5
s 20662
* 20663 20657
= 20661 20664
all 20665
spec 485 17129 2370
spec 20666 112 20667
spec 20655 5 20668
refl 20646
law 20670
subst 20647 20646 20642 20669 20671
imp 6009 89
* 18709 20597
= 18739 20674
imp 20675 89
all 20676
imp 20677 89
* 17417 442
s 20679
= 20636 20680
imp 20681 89
all 20682
imp 20683 89
* 20680 5
= 20636 20685
imp 20686 89
all 20687
imp 20688 89
imp 20684 20689
= 18660 17
imp 20691 89
all 20692
imp 20693 89
= 18660 69
imp 20695 89
all 20696
imp 20697 89
imp 20694 20698
all 20699
* 193 586
s 20701
spec 342 20702 2370
spec 20700 18425 20703
spec 20690 20641 20704
= 7 442
imp 20706 89
all 20707
imp 20708 89
= 20611 20680
imp 20710 89
all 20711
imp 20712 89
imp 18736 20713
spec 20714 1 2370
spec 210 1 2370
spec 209 127 20716
spec 345 1 2370
spec 344 127 20718
mp 20595 20719 2370
mp 7498 20717 20720
mp 20673 20721 2370
mp 20709 20715 20722
mp 18743 20705 20723
mp 20678 2370 20724
intro 20725
* 17417 112
s 20727
* 20680 20728
= 20611 20729
imp 20730 89
all 20731
imp 20732 89
subst 2377 1 127 2370 2679
* 844 761
s 20735
* 20736 1
= 20737 5
imp 20738 89
all 20739
imp 20740 89
* 20641 18425
= 1 20674
* 18709 1
* 1 18709
= 20744 20745
spec 66 18425 2370
spec 20746 20641 20747
refl 20642
law 20749
subst 20743 20642 20742 20748 20750
* 16399 1
= 20752 20597
imp 20753 89
all 20754
imp 20755 89
= 20737 20728
imp 20757 89
all 20758
imp 20759 89
* 20728 5
= 20737 20761
imp 20762 89
all 20763
imp 20764 89
imp 20760 20765
* 1022 794
s 20767
* 20768 1
= 20769 17
imp 20770 89
all 20771
imp 20772 89
= 20769 69
imp 20774 89
all 20775
imp 20776 89
imp 20773 20777
all 20778
spec 342 16370 2370
spec 20779 20641 20780
spec 20766 18425 20781
* 16370 17
= 20783 20641
spec 20754 17 2370
mp 20784 20785 2370
intro 20786
mp 20756 20782 20787
subst 20741 20742 20642 20751 20788
subst 20733 127 1 20734 20789
mp 20678 2370 20790
intro 20791
mp 20673 20726 20792
intro 20793
dne 20794
subst 20640 20642 20646 20672 20795
intro 20796
gen 20797
mp 20632 20635 20798
intro 20799
mp 20622 2370 20800
intro 20801
gen 20802
mp 20523 2370 20803
intro 20804
dne 20805
mp 20606 2370 20806
intro 20807
gen 20808
mp 20526 20591 20809
intro 20810
dne 20811
mp 20519 2370 20812
intro 20813
gen 20814
mp 20452 20508 20815
intro 20816
dne 20817
intro 20818
intro 20819
gen 20820
mp 20467 20504 20821
mp 20455 20459 20822
intro 20823
intro 20824
gen 20825
gen 20826
mp 517 20448 20827
intro 20828
s 148
* 17 20830
+ 20831 5
* 112 20832
s 20833
= 20834 1
* 17 17
* 5 20836
* 1 20837
+ 2687 6231
+ 20838 20839
+ 51 20840
s 426
* 20842 20830
= 1 20843
= 20843 1
+ 51 6231
+ 51 2687
* 20846 20847
+ 51 11435
+ 51 10699
* 20849 20850
= 20851 1
+ 20838 6231
+ 20847 20853
* 5 19558
+ 20855 11435
+ 20850 20856
= 20857 1
+ 2687 20853
+ 51 20859
+ 10699 20856
+ 51 20861
= 20862 309
+ 20855 1
+ 10699 20864
+ 10699 1
+ 20855 20866
= 20865 20867
+ 10741 8
+ 10741 1
+ 5 20870
= 20869 20871
all 20872
spec 34 2687 2370
spec 20873 20838 20874
spec 20868 6231 20875
refl 20860
law 20877
subst 20863 20859 20840 20876 20878
+ 20850 1
+ 51 20866
= 20880 20881
spec 9749 2687 9750
spec 20882 20853 20883
subst 20858 20860 20841 20879 20884
* 51 20847
* 6231 20847
+ 20886 20887
* 51 20850
* 11435 20850
+ 20889 20890
= 20891 1
+ 20847 20887
+ 20850 20890
= 20894 20880
= 20890 1
+ 6231 20838
+ 11435 1
+ 1 11435
= 20898 20899
spec 15 6231 2370
spec 20900 20838 20901
* 6231 2687
+ 19849 20903
* 11435 51
* 11435 10699
+ 20905 20906
= 20907 1
+ 6231 20903
+ 11435 20906
= 20910 20898
= 20906 1
* 1 20836
* 5 20913
* 5 19557
* 17 20915
= 20916 1
* 64 20836
spec 6234 20836 6236
* 59 20836
* 69 19557
* 1 19557
= 20921 20922
refl 20920
law 20924
subst 20923 59 64 6243 20925
= 1 20921
spec 84 20836 6253
subst 20927 20920 20914 20928 20925
subst 20917 20920 20918 20926 20929
subst 20917 20918 20838 20919 20930
* 17 2687
* 5 20932
* 112 10699
* 17 20934
= 20935 70
= 20934 1
* 2687 17
* 10699 1
* 5 331
= 20939 20940
spec 85 17 6235
spec 20941 17 20942
* 70 17
* 148 112
= 20945 10109
spec 13625 1 13626
refl 20944
law 20948
subst 20946 70 2687 20947 20949
= 1 20945
spec 19789 1 19790
spec 6250 17 20952
subst 20951 20944 20932 20953 20949
subst 20937 20944 20938 20950 20954
subst 20937 20938 20913 20943 20955
refl 20933
law 20957
subst 20936 20932 20913 20956 20958
spec 13634 2687 13635
subst 20912 20933 20914 20959 20960
subst 20912 20914 20838 20931 20961
refl 20909
law 20963
subst 20911 20903 20838 20962 20964
+ 1 20906
= 20907 20966
spec 53 6231 2370
refl 20904
law 20969
subst 20967 19849 6231 20968 20970
subst 20908 20909 20897 20965 20971
* 11435 309
+ 20905 11438
= 20973 20974
* 19577 8
* 19577 5
+ 20977 19784
= 20976 20978
all 20979
spec 74 6231 2370
spec 20980 51 20981
spec 20975 2687 20982
subst 20896 20904 20897 20972 20983
subst 20896 20897 20853 20902 20984
refl 20893
law 20986
subst 20895 20887 20853 20985 20987
+ 1 20890
= 20891 20989
= 20889 1
* 51 51
* 51 2687
+ 20992 20993
* 51 10699
+ 20992 20995
= 20996 1
+ 51 20993
+ 51 20995
= 20999 309
spec 56 2687 2370
refl 20998
law 21002
subst 21000 20993 2687 21001 21003
+ 1 20995
= 20996 21005
spec 56 51 2370
refl 20994
law 21008
subst 21006 20992 51 21007 21009
subst 20997 20998 20847 21004 21010
* 51 309
+ 20992 55
= 21012 21013
spec 11360 51 11361
spec 21014 2687 21015
subst 20991 20994 20847 21011 21016
refl 20888
law 21018
subst 20990 20886 20847 21017 21019
subst 20892 20893 20854 20988 21020
* 20849 1
+ 55 11438
= 21022 21023
spec 10089 6231 10090
spec 21024 20847 21025
subst 20852 20888 20854 21021 21026
subst 20852 20854 20841 20885 21027
* 20846 476
* 20849 20830
= 21030 21022
= 20830 1
+ 2687 51
+ 1 10699
= 20866 21034
spec 15 2687 2370
spec 21035 51 21036
s 2687
+ 10699 51
= 1 21039
= 21039 1
+ 2687 0
s 21042
+ 10699 0
s 21044
= 21045 193
add0 2687
law 21047
refl 21043
law 21049
subst 21046 21042 2687 21048 21050
addS 2687 0
law 21052
subst 21041 21043 21038 21051 21053
refl 21033
law 21055
subst 21040 21033 21038 21054 21056
= 20830 193
refl 476
law 21059
subst 21058 70 2687 20947 21060
subst 21032 21038 21033 21057 21061
subst 21032 21033 20847 21037 21062
refl 21029
law 21064
subst 21031 476 20847 21063 21065
* 1 20830
= 20843 21067
= 20842 1
+ 6231 51
spec 20900 51 20901
s 6231
+ 11435 51
= 1 21073
= 21073 1
+ 6231 0
s 21076
+ 11435 0
s 21078
= 21079 193
add0 6231
law 21081
refl 21077
law 21083
subst 21080 21076 6231 21082 21084
addS 6231 0
law 21086
subst 21075 21077 21072 21085 21087
refl 21070
law 21089
subst 21074 21070 21072 21088 21090
= 20842 193
refl 481
law 21093
subst 21092 69 6231 13627 21094
subst 21069 21072 21070 21091 21095
subst 21069 21070 20846 21071 21096
refl 482
law 21098
subst 21068 481 20846 21097 21099
subst 20845 21029 20848 21066 21100
subst 20845 20848 20841 21028 21101
subst 20844 482 20841 21102 21099
+ 20840 51
+ 10699 11435
+ 20855 21105
+ 21106 51
= 21107 1
+ 51 20839
+ 20838 21109
+ 20855 309
+ 51 20864
= 21111 21112
* 17 19580
+ 21114 8
+ 21114 1
+ 5 21116
= 21115 21117
all 21118
spec 34 20838 2370
spec 21119 51 21120
spec 21113 20839 21121
+ 20839 51
+ 20838 21123
+ 21105 51
+ 20855 21125
= 21126 20864
= 21125 1
+ 2687 20846
+ 10699 309
= 21130 20881
spec 20873 51 20874
spec 21131 6231 21132
+ 2687 21070
+ 10699 21073
= 21135 20866
refl 21134
law 21137
subst 21136 21070 20846 21071 21138
+ 21105 1
+ 10699 20898
= 21140 21141
+ 10741 5
+ 21143 1
= 21144 20869
all 21145
spec 23 2687 2370
spec 21146 6231 21147
spec 21142 51 21148
subst 21128 21134 21129 21139 21149
subst 21128 21129 21109 21133 21150
refl 21124
law 21152
subst 21127 21123 21109 21151 21153
+ 21106 1
+ 20855 21140
= 21155 21156
+ 21114 5
+ 21158 1
= 21159 21115
all 21160
spec 23 20838 2370
spec 21161 20839 21162
spec 21157 51 21163
subst 21108 21124 21110 21154 21164
subst 21108 21110 20841 21122 21165
s 20840
= 1 21107
+ 20840 0
s 21169
+ 21106 0
s 21171
= 21172 193
add0 20840
law 21174
refl 21170
law 21176
subst 21173 21169 20840 21175 21177
addS 20840 0
law 21179
subst 21108 21170 21167 21178 21180
refl 21104
law 21182
subst 21168 21104 21167 21181 21183
= 20834 193
= 20833 1
* 1 6231
+ 21187 5
+ 1 21188
* 17 21189
* 5 11435
+ 21191 17
+ 5 21192
* 112 21193
= 21194 1
* 17 21188
+ 70 21196
* 112 21192
+ 148 21198
= 21199 1
+ 2687 21196
+ 10699 21198
= 21202 20866
= 21198 1
* 17 21187
+ 21205 69
* 112 21191
+ 21207 426
= 21208 1
+ 20838 69
+ 20855 426
= 21211 20864
refl 21210
law 21213
subst 21212 69 6231 13627 21214
+ 1 426
= 21208 21216
= 21207 1
* 17 6231
* 1 21219
* 5 20224
= 21221 59
= 20224 1
* 6231 17
spec 13634 17 13635
* 69 17
= 20230 10109
refl 21226
law 21228
subst 21227 69 6231 13627 21229
= 1 20230
* 426 1
* 112 70
= 21232 21233
spec 19789 5 19790
spec 21234 17 21235
subst 21231 21226 21219 21236 21229
subst 21223 21226 21224 21230 21237
subst 21223 21224 20837 21225 21238
refl 21220
law 21240
subst 21222 21219 20837 21239 21241
* 2687 6231
spec 20941 6231 20942
* 70 6231
* 148 11435
= 21246 19556
refl 21245
law 21248
subst 21247 70 2687 20947 21249
= 1 21246
spec 6250 6231 20952
subst 21251 21245 21205 21252 21249
subst 21218 21245 21243 21250 21253
subst 21218 21243 21220 21244 21254
subst 21218 21220 20838 21242 21255
refl 21206
law 21257
subst 21217 21205 20838 21256 21258
subst 21209 21210 20853 21215 21259
+ 21191 1
* 112 21261
+ 21207 331
= 21262 21263
spec 19757 21187 19758
spec 21264 5 21265
subst 21204 21206 20853 21260 21266
refl 21201
law 21268
subst 21203 21196 20853 21267 21269
+ 1 21198
= 21199 21271
refl 21197
law 21273
subst 21272 70 2687 20947 21274
subst 21200 21201 20859 21270 21275
spec 19757 1 19758
spec 11886 21188 21277
subst 21195 21197 20859 21276 21278
subst 21195 20859 20840 20876 21279
= 20833 331
= 20832 1
+ 21188 1
+ 21192 5
= 21284 1
+ 21187 13
+ 21191 8
+ 5 21261
= 21287 21288
* 17 19577
+ 21290 8
+ 21290 1
+ 5 21292
= 21291 21293
all 21294
spec 34 21187 2370
spec 21295 1 21296
spec 21289 5 21297
+ 21187 8
+ 21191 18
= 21300 21261
refl 21299
law 21302
subst 21301 8 13 19167 21303
+ 21192 1
+ 21191 25
= 21305 21306
+ 21290 5
+ 21308 1
= 21309 21291
all 21310
spec 23 21187 2370
spec 21311 5 21312
spec 21307 1 21313
subst 21285 21299 21286 21304 21314
subst 21285 21286 21189 21298 21315
= 20832 13
= 20831 1
* 5 20847
* 17 20850
= 21320 1
+ 5 21187
spec 18339 21187 18340
* 5 2687
+ 8758 21324
* 17 10699
+ 18981 21326
= 21327 1
+ 5 21324
+ 17 21326
= 21330 25
= 21326 1
* 64 17
spec 6234 17 6236
* 69 112
= 21335 10109
refl 5773
law 21337
subst 21336 59 64 6243 21338
= 1 21335
spec 84 17 6253
subst 21340 5773 21324 21341 21338
subst 21332 5773 21333 21339 21342
subst 21332 21333 21187 21334 21343
refl 21329
law 21345
subst 21331 21324 21187 21344 21346
+ 1 21326
= 21327 21348
refl 21325
law 21350
subst 21349 8758 5 18999 21351
subst 21328 21329 21322 21347 21352
spec 19006 2687 19007
subst 21321 21325 21322 21353 21354
subst 21321 21322 21188 21323 21355
= 20831 70
refl 477
law 21358
subst 21357 476 20847 21063 21359
subst 21318 21319 21188 21356 21360
refl 478
law 21362
subst 21317 477 21188 21361 21363
subst 21282 21283 21189 21316 21364
refl 479
law 21366
subst 21281 478 21189 21365 21367
subst 21186 21190 20840 21280 21368
refl 480
law 21370
subst 21185 479 20840 21369 21371
subst 20835 21167 21104 21184 21372
subst 20835 21104 20841 21166 21373
subst 20835 20841 482 21103 21374
gen 21375
gen 21376
gen 21377
mp 486 20829 21378
intro 21379
* 15764 5
* 16370 1
s 21382
= 21381 21383
imp 21384 89
all 21385
imp 21386 89
imp 21387 89
all 21388
imp 21389 89
= 58 442
imp 21391 89
all 21392
spec 17126 193 2370
spec 313 1 2370
mp 313 21394 21395
imp 706 186
imp 16990 21397
spec 20490 17 20491
spec 21398 112 21399
+ 193 5
= 21401 17
spec 495 5 2370
+ 6 17
= 21404 1
+ 51 13
+ 168 5
= 1 21407
= 21407 1
+ 51 17
+ 21410 5
= 21411 1
+ 51 18
= 21413 309
refl 9747
law 21415
subst 21414 8 13 19167 21416
+ 21410 1
+ 51 25
= 21418 21419
spec 9749 5 9750
spec 21420 1 21421
subst 21412 9747 21406 21417 21422
= 21407 13
= 168 1
+ 5 51
spec 18339 51 18340
+ 17 51
= 1 21428
= 21428 1
s 8546
s 8548
= 21432 193
refl 21431
law 21434
subst 21433 8546 5 8753 21435
addS 5 0
law 21437
subst 21430 21431 6 21436 21438
refl 21426
law 21440
subst 21429 21426 6 21439 21441
subst 21425 21426 9745 21427 21442
refl 7
law 21444
subst 21424 6 9745 21443 21445
subst 21409 9746 21406 21423 21446
subst 21408 7 21406 21447 21445
+ 309 5
spec 9749 1 9750
spec 9748 5 21450
= 21404 42
= 6 1
+ 1 51
spec 15 1 2370
spec 14 51 21455
= 1 21426
= 21426 1
s 12985
= 21431 193
refl 21459
law 21461
subst 21460 12985 1 12999 21462
addS 1 0
law 21464
subst 21458 21459 193 21463 21465
refl 21454
law 21467
subst 21457 21454 193 21466 21468
subst 21453 21454 309 21456 21469
refl 21401
law 21471
subst 21452 193 309 21470 21472
subst 21405 21449 21406 21451 21473
subst 21405 21406 7 21448 21474
subst 21405 7 17 2370 21475
mp 21402 21403 21476
intro 21477
mp 497 21400 21478
mp 1311 21479 2370
mp 8322 21396 21480
* 17268 5
s 20752
= 21482 21483
imp 21484 89
all 21485
imp 21486 89
imp 21487 89
all 21488
imp 21489 89
* 15764 1
* 15763 15763
* 15763 21492
s 21493
= 21491 21494
imp 21495 89
all 21496
= 309 15763
imp 21498 89
all 21499
imp 21500 89
spec 424 454 2370
spec 14513 442 14514
mp 14503 21503 14516
mp 17173 21504 2370
mp 21501 21502 21505
* 634 761
s 21507
* 21508 5
s 20737
= 21509 21510
imp 21511 89
all 21512
imp 21513 89
imp 21514 89
all 21515
imp 21516 89
* 632 17
* 632 17267
* 21518 21519
+ 21520 5
* 17268 21521
= 21522 21483
imp 21523 89
all 21524
imp 21525 89
* 376 15763
* 14279 21527
+ 21528 1
spec 21515 21529 2370
* 15764 21529
* 16370 21528
s 21532
= 21531 21533
spec 21524 21528 2370
= 21522 1
* 15764 21528
+ 21537 21491
* 17268 21520
+ 21539 21482
= 21540 1
+ 21537 21494
* 17267 17267
* 17267 21543
s 21544
+ 21539 21545
= 21546 1
* 587 21528
s 21548
+ 21537 21549
* 16308 21520
s 21551
+ 21539 21552
= 21553 1
+ 15764 587
* 21555 21528
s 21556
+ 17268 16308
* 21558 21520
s 21559
* 1 21520
s 21561
= 21560 21562
= 1 16399
= 16399 1
+ 376 168
* 21566 586
s 21567
+ 632 376
* 21569 593
s 21570
= 21571 1
+ 15763 587
s 21573
= 1 21558
+ 17268 1
+ 17267 1
s 21577
= 21576 21578
spec 11 15763 2370
spec 21579 587 21580
refl 21555
law 21582
subst 21575 21555 21574 21581 21583
= 21571 193
* 21569 1
+ 642 381
= 21586 21587
* 13029 1
+ 8865 59
= 21589 21590
all 21591
spec 80 376 2370
spec 21592 168 21593
spec 21588 586 21594
refl 21568
law 21596
subst 21585 21567 21573 21595 21597
subst 21572 21574 21555 21584 21598
s 4752
= 16399 21600
s 1830
= 1 21569
addS 376 17
law 21604
refl 21566
law 21606
subst 21603 21566 21602 21605 21607
= 634 193
+ 632 112
= 1 21610
refl 1830
law 21612
subst 21611 1830 127 2370 21613
refl 632
law 21615
subst 21609 127 1830 21614 21616
subst 19135 21602 21566 21608 21617
refl 16370
law 21619
subst 21601 632 21566 21618 21620
subst 21565 21568 21555 21599 21621
subst 21564 16370 21555 21622 21620
refl 21557
law 21624
subst 21563 21555 16370 21623 21625
+ 21537 21548
s 21627
+ 21539 21551
s 21629
= 21630 193
= 1 21559
* 21558 1
* 17268 1
* 16308 1
+ 21634 21635
= 21633 21636
+ 21508 5
* 21638 1
* 21508 1
+ 21640 59
= 21639 21641
all 21642
spec 80 15764 2370
spec 21643 587 21644
spec 21637 21528 21645
refl 21556
law 21647
subst 21632 21556 21627 21646 21648
refl 21628
law 21650
subst 21631 21627 21556 21649 21651
addS 21537 21548
law 21653
subst 21554 21628 21557 21652 21654
subst 21554 21557 21533 21626 21655
+ 21539 193
= 21546 21657
= 1 21551
= 21551 1
* 168 14279
* 586 21527
* 21661 21662
* 593 21519
* 1 21664
= 21665 21544
* 376 21518
= 1 21667
= 21667 1
* 376 274
* 632 15528
= 21671 642
refl 21670
law 21673
subst 21672 274 586 2370 21674
+ 21191 10699
+ 6231 21676
+ 5 21677
= 1 21671
= 21671 1
+ 5 6231
* 19699 21681
* 19114 19560
= 21683 1
+ 21681 21676
+ 19560 1
+ 17 20898
= 21686 21687
spec 18887 6231 18888
spec 21688 21676 21689
* 51 21681
* 112 21681
+ 21691 21692
* 51 19560
* 127 19560
+ 21694 21695
= 21696 1
+ 21681 21692
+ 19560 21695
= 21699 21686
= 21695 1
+ 10699 21191
+ 1 10741
= 20870 21703
spec 15 10699 2370
spec 21704 21191 21705
* 112 6231
+ 148 21707
* 127 11435
+ 146 21709
= 21710 1
+ 10699 21707
+ 10741 21709
= 21713 20870
= 21709 1
* 5 426
* 17 3136
= 21717 70
refl 21716
law 21719
subst 21718 426 11435 19931 21720
* 10699 17
* 10741 1
* 17 5353
= 21723 21724
spec 6251 112 6252
spec 21725 17 21726
* 148 17
* 146 112
= 21729 10109
refl 21728
law 21731
subst 21730 148 10699 20261 21732
= 1 21729
* 146 1
* 127 70
= 21735 21736
spec 5369 5 5370
spec 21737 17 21738
subst 21734 21728 21707 21739 21732
subst 21715 21728 21722 21733 21740
subst 21715 21722 21716 21727 21741
subst 21715 21716 21191 21721 21742
refl 21712
law 21744
subst 21714 21707 21191 21743 21745
+ 1 21709
= 21710 21747
refl 21708
law 21749
subst 21748 148 10699 20261 21750
subst 21711 21712 21702 21746 21751
* 127 25
+ 146 5353
= 21753 21754
* 442 8
+ 3834 6005
= 21756 21757
all 21758
spec 74 112 2370
spec 21759 5 21760
spec 21755 6231 21761
subst 21701 21708 21702 21752 21762
subst 21701 21702 21676 21706 21763
refl 21698
law 21765
subst 21700 21692 21676 21764 21766
+ 1 21695
= 21696 21768
= 21694 1
* 51 6231
+ 240 21771
+ 10023 20304
= 21773 1
+ 5 21771
+ 17 20304
= 21776 25
spec 56 6231 2370
refl 21775
law 21779
subst 21777 21771 6231 21778 21780
+ 1 20304
= 21773 21782
refl 21772
law 21784
subst 21783 240 5 11525 21785
subst 21774 21775 21681 21781 21786
spec 20324 6231 20325
subst 21770 21772 21681 21787 21788
refl 21693
law 21790
subst 21769 21691 21681 21789 21791
subst 21697 21698 21685 21767 21792
spec 20419 21681 20420
subst 21684 21693 21685 21793 21794
subst 21684 21685 21678 21690 21795
* 19699 274
* 19114 15528
= 21798 20417
= 15528 1
* 21410 5
* 19699 17
= 21802 1
+ 240 69
+ 10023 426
= 21805 1
+ 5 69
+ 17 426
= 21808 25
refl 21807
law 21810
subst 21809 69 6231 13627 21811
= 21805 21216
refl 21804
law 21814
subst 21813 240 5 11525 21815
subst 21806 21807 21681 21812 21816
= 20398 20401
spec 10089 17 10090
spec 21818 5 21819
subst 21803 21804 21681 21817 21820
= 15528 2687
= 376 1
spec 16817 51 16818
= 1 19886
= 19886 1
= 19890 193
add0 17
law 21828
refl 21432
law 21830
subst 21827 8548 17 21829 21831
addS 17 0
law 21833
subst 21826 21432 168 21832 21834
refl 21428
law 21836
subst 21825 21428 168 21835 21837
subst 21823 21428 21410 21824 21838
refl 274
law 21840
subst 21822 168 21410 21839 21841
subst 21800 21801 21681 21821 21842
refl 21797
law 21844
subst 21799 274 21681 21843 21845
* 1 15528
= 21671 21847
subst 21848 376 19699 19903 21674
subst 21680 21797 21682 21846 21849
subst 21680 21682 21678 21796 21850
subst 21679 21670 21678 21851 21674
+ 5 10699
* 21410 21853
+ 17 10741
* 19699 21855
= 21856 1
+ 6231 21191
+ 21853 21858
+ 11435 21290
+ 21855 21860
= 21861 1
+ 10699 21858
+ 5 21863
+ 10741 21860
+ 17 21865
= 21866 25
= 21865 1
+ 6231 21702
+ 10741 21290
+ 11435 21870
= 21871 20898
refl 21869
law 21873
subst 21872 21702 21676 21706 21874
+ 10741 20898
+ 11435 20870
= 21876 21877
+ 3275 8
+ 3275 1
+ 5 21880
= 21879 21881
all 21882
spec 34 10699 2370
spec 21883 6231 21884
spec 21878 21191 21885
subst 21868 21869 21677 21875 21886
refl 21864
law 21888
subst 21867 21863 21677 21887 21889
+ 21855 1
+ 17 20870
= 21891 21892
spec 18887 10699 18888
spec 21893 21858 21894
subst 21862 21864 21678 21890 21895
* 51 21853
* 17 21853
+ 21897 21898
* 51 21855
* 112 21855
+ 21900 21901
= 21902 1
+ 21853 21898
+ 21855 21901
= 21905 21891
= 21901 1
+ 69 21326
* 112 10741
+ 426 21909
= 21910 1
+ 6231 21326
+ 11435 21909
= 21913 20898
= 21909 1
* 6231 112
spec 13634 112 13635
* 426 127
= 21918 5435
refl 21335
law 21920
subst 21919 69 6231 13627 21921
= 1 21918
spec 21234 112 21235
subst 21923 21335 21326 21924 21921
subst 21915 21335 21916 21922 21925
subst 21915 21916 21191 21917 21926
refl 21912
law 21928
subst 21914 21326 21191 21927 21929
+ 1 21909
= 21910 21931
refl 21908
law 21933
subst 21932 69 6231 13627 21934
subst 21911 21912 21858 21930 21935
* 112 25
+ 426 331
= 21937 21938
spec 19757 5 19758
spec 21939 10699 21940
subst 21907 21908 21858 21936 21941
refl 21904
law 21943
subst 21906 21898 21858 21942 21944
+ 1 21901
= 21902 21946
= 21900 1
+ 240 20995
* 51 10741
+ 10023 21950
= 21951 1
+ 5 20995
+ 17 21950
= 21954 25
spec 56 10699 2370
refl 21953
law 21957
subst 21955 20995 10699 21956 21958
+ 1 21950
= 21951 21960
refl 21949
law 21962
subst 21961 240 5 11525 21963
subst 21952 21953 21853 21959 21964
spec 20324 10699 20325
subst 21948 21949 21853 21965 21966
refl 21899
law 21968
subst 21947 21897 21853 21967 21969
subst 21903 21904 21859 21945 21970
spec 21818 21853 21819
subst 21857 21899 21859 21971 21972
subst 21857 21859 21678 21896 21973
* 21410 14279
* 19699 21518
= 21976 20398
= 21518 1
* 19699 5
* 19114 17
= 21980 1
+ 240 148
+ 10023 146
= 21983 1
+ 5 148
+ 17 146
= 21986 25
refl 21985
law 21988
subst 21987 148 10699 20261 21989
+ 1 146
= 21983 21991
refl 21982
law 21993
subst 21992 240 5 11525 21994
subst 21984 21985 21853 21990 21995
spec 20419 5 20420
subst 21981 21982 21853 21996 21997
= 21518 2687
refl 14279
law 22000
subst 21999 376 19699 19903 22001
subst 21978 21979 21853 21998 22002
refl 21975
law 22004
subst 21977 14279 21853 22003 22005
* 1 21518
= 21667 22007
refl 21661
law 22009
subst 22008 168 21410 21839 22010
subst 21669 21975 21854 22006 22011
subst 21669 21854 21678 21974 22012
subst 21669 21678 21670 21852 22013
subst 21669 21670 15763 21675 22014
subst 21668 21661 15763 22015 22010
* 17267 1
= 22017 21544
= 1 21664
= 21664 1
* 586 376
* 22021 15763
* 593 632
* 22023 17267
* 1 17267
= 22024 22025
spec 5398 376 5399
refl 22022
law 22028
subst 22026 22021 15763 22027 22029
= 1 22024
* 22023 1
* 593 642
= 22032 22033
spec 5412 376 5413
spec 22034 15763 22035
subst 22031 22022 21662 22036 22029
subst 22020 22022 21492 22030 22037
refl 21662
law 22039
subst 22019 21662 21492 22038 22040
refl 21493
law 22042
subst 22018 21492 21662 22041 22043
subst 21666 15763 21661 22016 22044
* 21518 1
* 16308 22046
* 21667 5388
= 22047 22048
* 16354 59
* 639 5355
= 22050 22051
all 22052
* 9998 59
* 948 70
= 22054 22055
all 22056
all 22057
spec 432 168 2370
spec 22058 586 22059
spec 22053 14279 22060
spec 22049 21527 22061
subst 21660 21663 21493 22045 22062
refl 21548
law 22064
subst 21659 21548 21493 22063 22065
refl 21542
law 22067
subst 21658 21493 21548 22066 22068
subst 21547 21550 21533 21656 22069
+ 21539 1
= 21540 22071
refl 21538
law 22073
subst 22072 21491 21494 2370 22074
subst 21541 21542 21533 22070 22075
+ 21520 1
* 17268 22077
+ 21539 21634
= 22078 22079
* 21508 8
+ 21509 21640
= 22081 22082
all 22083
spec 74 15764 2370
spec 22084 21528 22085
spec 22080 1 22086
subst 21536 21538 21533 22076 22087
mp 21534 21535 22088
intro 22089
mp 21526 21530 22090
intro 22091
mp 21517 2370 22092
intro 22093
gen 22094
mp 21497 21506 22095
intro 22096
dne 22097
mp 21490 2370 22098
intro 22099
gen 22100
mp 21393 21481 22101
intro 22102
dne 22103
mp 21390 2370 22104
intro 22105
gen 22106
mp 233 2370 22107
intro 22108
dne 22109
intro 22110
intro 22111
intro 22112
intro 22113
gen 22114
gen 22115
gen 22116
gen 22117
mp 475 21380 22118
intro 22119
* 3136 69
= 22121 1
* 112 83
* 112 69
* 127 22124
= 22125 1
* 112 6233
* 146 148
= 1 22128
spec 21737 70 21738
refl 428
law 22131
subst 22129 428 22127 22130 22132
= 22125 5353
= 22124 1
* 17 148
= 1 22136
= 22136 1
= 22136 70
refl 6233
law 22140
subst 22139 70 2687 20947 22141
subst 22138 21324 21187 21344 22142
subst 22137 6233 21187 22143 22141
* 17 64
= 21707 1
* 1 69
= 21716 59
refl 22147
law 22149
subst 22148 69 6231 13627 22150
* 2687 5
spec 20941 5 20942
= 21728 2687
refl 5705
law 22155
subst 22154 70 2687 20947 22156
= 1 21728
spec 6250 5 20952
subst 22158 5705 22145 22159 22156
subst 22146 5705 22152 22157 22160
subst 22146 22152 22147 22153 22161
subst 22146 22147 21187 22151 22162
= 22124 331
refl 83
law 22165
subst 22164 59 64 6243 22166
subst 22135 22145 21187 22163 22167
subst 22135 21187 6233 22144 22168
refl 22123
law 22170
subst 22134 83 6233 22169 22171
subst 22126 22127 428 22133 22172
spec 20239 59 20240
subst 22122 22123 428 22173 22174
gen 22175
gen 22176
gen 22177
gen 22178
mp 433 22120 22179
intro 22180
spec 415 1 2370
mp 322 22182 2370
* 17 20836
s 22184
= 975 22185
imp 22186 89
all 22187
imp 22188 89
s 59
* 6 22190
= 22191 419
spec 22187 22190 2370
s 64
* 193 22194
* 1 1
* 1 22196
s 22197
= 22195 22198
subst 2948 5 193 2370 3085
* 6 5
s 22201
* 15996 22202
= 22203 1
+ 22196 22197
+ 22196 22205
+ 22196 22206
+ 1 22207
+ 1 22208
+ 1 22209
+ 51 22210
+ 51 22211
* 193 193
* 193 22213
s 22214
* 6 6
* 6 22216
s 22217
= 1 22218
= 22218 1
+ 22211 51
+ 417 418
+ 417 22222
+ 417 22223
+ 5 22224
+ 5 22225
+ 5 22226
+ 51 22227
+ 22228 51
= 22229 1
+ 22210 51
+ 51 22231
+ 22227 51
+ 51 22233
= 22234 309
= 22233 1
+ 51 22209
+ 1 22237
spec 20354 22209 20356
+ 22209 51
+ 1 22240
+ 22226 51
+ 5 22242
= 22243 8
= 22242 1
+ 51 22208
+ 1 22246
spec 20354 22208 20356
+ 22208 51
+ 1 22249
+ 22225 51
+ 5 22251
= 22252 8
= 22251 1
+ 51 22207
+ 1 22255
spec 20354 22207 20356
+ 22207 51
+ 1 22258
+ 22224 51
+ 5 22260
= 22261 8
= 22260 1
+ 51 22206
+ 22196 22264
+ 417 309
+ 417 1
+ 51 22267
= 22266 22268
+ 20836 8
+ 20836 1
+ 5 22271
= 22270 22272
all 22273
spec 34 22196 2370
spec 22274 51 22275
spec 22269 22206 22276
+ 22206 51
+ 22196 22278
+ 22223 51
+ 417 22280
= 22281 22267
= 22280 1
+ 51 22205
+ 22196 22284
spec 22269 22205 22276
+ 22205 51
+ 22196 22287
+ 22222 51
+ 417 22289
= 22290 22267
= 22289 1
+ 51 22197
+ 22196 22293
spec 22269 22197 22276
+ 22197 51
+ 22196 22296
+ 418 51
+ 417 22298
= 22299 22267
+ 418 1
+ 1 418
= 22301 22302
spec 15 22197 2370
spec 22303 51 22304
refl 22297
law 22306
subst 22300 22296 22293 22305 22307
+ 22222 1
+ 417 22301
= 22309 22310
+ 20836 5
+ 22312 1
= 22313 22270
all 22314
spec 23 22196 2370
spec 22315 22197 22316
spec 22311 51 22317
subst 22292 22297 22294 22308 22318
subst 22292 22294 22284 22295 22319
refl 22288
law 22321
subst 22291 22287 22284 22320 22322
+ 22223 1
+ 417 22309
= 22324 22325
spec 22315 22205 22316
spec 22326 51 22327
subst 22283 22288 22285 22323 22328
subst 22283 22285 22264 22286 22329
refl 22279
law 22331
subst 22282 22278 22264 22330 22332
+ 22224 1
+ 417 22324
= 22334 22335
spec 22315 22206 22316
spec 22336 51 22337
subst 22263 22279 22265 22333 22338
subst 22263 22265 22255 22277 22339
refl 22259
law 22341
subst 22262 22258 22255 22340 22342
+ 22225 1
+ 5 22334
= 22344 22345
spec 22 22207 18928
spec 22346 51 22347
subst 22254 22259 22256 22343 22348
subst 22254 22256 22246 22257 22349
refl 22250
law 22351
subst 22253 22249 22246 22350 22352
+ 22226 1
+ 5 22344
= 22354 22355
spec 22 22208 18928
spec 22356 51 22357
subst 22245 22250 22247 22353 22358
subst 22245 22247 22237 22248 22359
refl 22241
law 22361
subst 22244 22240 22237 22360 22362
+ 22227 1
+ 5 22354
= 22364 22365
spec 22 22209 18928
spec 22366 51 22367
subst 22236 22241 22238 22363 22368
subst 22236 22238 22211 22239 22369
refl 22232
law 22371
subst 22235 22231 22211 22370 22372
+ 22228 1
+ 51 22364
= 22374 22375
spec 9749 22210 9750
spec 22376 51 22377
subst 22230 22232 22212 22373 22378
s 22211
= 1 22229
+ 22211 0
s 22382
+ 22228 0
s 22384
= 22385 193
add0 22211
law 22387
refl 22383
law 22389
subst 22386 22382 22211 22388 22390
addS 22211 0
law 22392
subst 22230 22383 22380 22391 22393
refl 22221
law 22395
subst 22381 22221 22380 22394 22396
= 22218 193
= 22217 1
+ 1 22196
+ 1 22400
+ 51 22401
* 309 22402
+ 5 417
+ 5 22404
+ 51 22405
* 9745 22406
= 22407 1
+ 1 22206
+ 22402 22409
+ 5 22223
+ 22406 22411
= 22412 1
+ 22401 22409
+ 51 22414
+ 22405 22411
+ 51 22416
= 22417 309
= 22416 1
+ 22400 22409
+ 1 22420
+ 22404 22411
+ 5 22422
= 22423 8
= 22422 1
+ 22196 22409
+ 1 22426
+ 417 22411
+ 5 22428
= 22429 8
+ 417 8
+ 5 22267
= 22431 22432
spec 22274 1 22275
spec 22433 22206 22434
refl 22427
law 22436
subst 22430 22426 22208 22435 22437
+ 22404 1
= 22439 22432
spec 22 22196 18928
spec 22440 22409 22441
subst 22425 22427 22209 22438 22442
refl 22421
law 22444
subst 22424 22420 22209 22443 22445
+ 22405 1
+ 5 22439
= 22447 22448
spec 22 22400 18928
spec 22449 22409 22450
subst 22419 22421 22210 22446 22451
refl 22415
law 22453
subst 22418 22414 22210 22452 22454
+ 22406 1
+ 51 22447
= 22456 22457
spec 9749 22401 9750
spec 22458 22409 22459
subst 22413 22415 22211 22455 22460
* 51 22402
* 1 22402
+ 22462 22463
* 51 22406
* 5 22406
+ 22465 22466
= 22467 1
+ 22402 22463
+ 22406 22466
= 22470 22456
= 22466 1
* 1 22401
+ 52 22473
* 5 22405
+ 8758 22475
= 22476 1
+ 1 22473
+ 5 22475
= 22479 8
= 22475 1
* 1 22400
+ 22196 22482
* 5 22404
+ 417 22484
= 22485 22267
* 5 8
+ 417 59
= 22487 22488
spec 73 1 19027
spec 22489 22196 22490
refl 22483
law 22492
subst 22486 22482 22205 22491 22493
spec 22489 22400 22490
subst 22481 22483 22206 22494 22495
refl 22478
law 22497
subst 22480 22473 22206 22496 22498
+ 1 22475
= 22476 22500
refl 22474
law 22502
subst 22501 52 1 8761 22503
subst 22477 22478 22409 22499 22504
spec 19041 22401 19042
subst 22472 22474 22409 22505 22506
refl 22469
law 22508
subst 22471 22463 22409 22507 22509
+ 1 22466
= 22467 22511
= 22465 1
* 51 22401
+ 20992 22514
* 51 22405
+ 20992 22516
= 22517 1
+ 51 22514
+ 51 22516
= 22520 309
= 22516 1
* 51 22400
+ 55 22523
* 51 22404
+ 240 22525
= 22526 1
+ 1 22523
+ 5 22525
= 22529 8
= 22525 1
* 51 22196
+ 55 22532
* 51 417
+ 240 22534
= 22535 1
+ 1 22532
+ 5 22534
= 22538 8
spec 56 22196 2370
refl 22537
law 22541
subst 22539 22532 22196 22540 22542
+ 1 22534
= 22535 22544
refl 22533
law 22546
subst 22545 55 1 11905 22547
subst 22536 22537 22400 22543 22548
spec 11360 1 11361
spec 11359 22196 22550
subst 22531 22533 22400 22549 22551
refl 22528
law 22553
subst 22530 22523 22400 22552 22554
+ 1 22525
= 22526 22556
refl 22524
law 22558
subst 22557 55 1 11905 22559
subst 22527 22528 22401 22555 22560
spec 11359 22400 22550
subst 22522 22524 22401 22561 22562
refl 22519
law 22564
subst 22521 22514 22401 22563 22565
+ 1 22516
= 22517 22567
refl 22515
law 22569
subst 22568 20992 51 21007 22570
subst 22518 22519 22402 22566 22571
spec 21014 22401 21015
subst 22513 22515 22402 22572 22573
refl 22464
law 22575
subst 22512 22462 22402 22574 22576
subst 22468 22469 22410 22510 22577
spec 10089 1 10090
spec 10088 22402 22579
subst 22408 22464 22410 22578 22580
subst 22408 22410 22211 22461 22581
* 309 22213
* 9745 22216
= 22584 10086
= 22216 1
* 309 309
* 9745 9745
= 22588 1
+ 309 22400
spec 9748 22400 21450
* 1 309
+ 21012 22592
* 51 9745
* 5 9745
+ 22594 22595
= 22596 1
+ 309 22592
+ 9745 22595
= 22599 9746
= 22595 1
+ 52 22196
+ 8758 417
+ 1 417
= 22603 22604
refl 22602
law 22606
subst 22605 52 1 8761 22607
spec 19041 1 19042
subst 22601 22602 22400 22608 22609
refl 22598
law 22611
subst 22600 22592 22400 22610 22612
+ 1 22595
= 22596 22614
= 22594 1
+ 20992 240
= 22617 1
+ 51 55
+ 51 240
= 22620 309
refl 22619
law 22622
subst 22621 55 1 11905 22623
+ 1 240
= 22617 22625
refl 21013
law 22627
subst 22626 20992 51 21007 22628
subst 22618 22619 309 22624 22629
spec 21014 1 21015
subst 22616 21013 309 22630 22631
refl 22593
law 22633
subst 22615 21012 309 22632 22634
subst 22597 22598 22590 22613 22635
spec 10088 309 22579
subst 22589 22593 22590 22636 22637
subst 22589 22590 22402 22591 22638
* 309 193
* 9745 6
= 22641 10086
refl 22640
law 22643
subst 22642 193 309 21470 22644
* 1 6
= 22216 22646
refl 22213
law 22648
subst 22647 193 309 21470 22649
subst 22586 22640 22587 22645 22650
subst 22586 22587 22402 22639 22651
refl 22583
law 22653
subst 22585 22213 22402 22652 22654
* 1 22216
= 22217 22656
refl 22214
law 22658
subst 22657 193 309 21470 22659
subst 22399 22583 22403 22655 22660
subst 22399 22403 22211 22582 22661
refl 22215
law 22663
subst 22398 22214 22211 22662 22664
subst 22220 22380 22221 22397 22665
subst 22220 22221 22212 22379 22666
subst 22219 22215 22212 22667 22664
+ 51 309
+ 51 22400
* 22669 22670
+ 51 9745
+ 51 22404
* 22672 22673
= 22674 1
+ 1 22409
+ 51 22676
+ 22670 22677
+ 5 22411
+ 51 22679
+ 22673 22680
= 22681 1
+ 22400 22677
+ 51 22683
+ 22404 22680
+ 51 22685
= 22686 309
= 22685 1
+ 22196 22677
+ 1 22689
+ 417 22680
+ 5 22691
= 22692 8
= 22691 1
+ 22196 22676
+ 51 22695
+ 417 22679
+ 51 22697
= 22698 309
= 22697 1
spec 22433 22409 22434
subst 22700 22427 22209 22438 22701
refl 22696
law 22703
subst 22699 22695 22209 22702 22704
spec 22269 22676 22276
subst 22694 22696 22237 22705 22706
refl 22690
law 22708
subst 22693 22689 22237 22707 22709
spec 22440 22677 22441
subst 22688 22690 22238 22710 22711
subst 22688 22238 22211 22239 22712
refl 22684
law 22714
subst 22687 22683 22211 22713 22715
+ 22673 1
+ 51 22439
= 22717 22718
spec 9749 22400 9750
spec 22719 22677 22720
subst 22682 22684 22212 22716 22721
* 51 22670
* 309 22670
+ 22723 22724
* 51 22673
* 9745 22673
+ 22726 22727
= 22728 1
+ 22670 22724
+ 22673 22727
= 22731 22717
= 22727 1
+ 1 22205
+ 22670 22734
+ 5 22222
+ 22673 22736
= 22737 1
+ 22400 22734
+ 51 22739
+ 22404 22736
+ 51 22741
= 22742 309
= 22741 1
+ 22196 22734
+ 1 22745
+ 417 22736
+ 5 22747
= 22748 8
spec 22433 22205 22434
refl 22746
law 22751
subst 22749 22745 22409 22750 22752
spec 22440 22734 22441
subst 22744 22746 22676 22753 22754
refl 22740
law 22756
subst 22743 22739 22676 22755 22757
spec 22719 22734 22720
subst 22738 22740 22677 22758 22759
* 1 22670
+ 22723 22761
* 5 22673
+ 22726 22763
= 22764 1
+ 22670 22761
+ 22673 22763
= 22767 22717
= 22763 1
+ 52 22482
+ 8758 22484
= 22771 1
+ 1 22482
+ 5 22484
= 22774 8
refl 22773
law 22776
subst 22775 22482 22205 22491 22777
+ 1 22484
= 22771 22779
refl 22770
law 22781
subst 22780 52 1 8761 22782
subst 22772 22773 22734 22778 22783
spec 19041 22400 19042
subst 22769 22770 22734 22784 22785
refl 22766
law 22787
subst 22768 22761 22734 22786 22788
+ 1 22763
= 22764 22790
= 22726 1
+ 20992 22523
+ 20992 22525
= 22794 1
+ 51 22523
+ 51 22525
= 22797 309
refl 22796
law 22799
subst 22798 22523 22400 22552 22800
= 22794 22556
refl 22793
law 22803
subst 22802 20992 51 21007 22804
subst 22795 22796 22670 22801 22805
spec 21014 22400 21015
subst 22792 22793 22670 22806 22807
refl 22762
law 22809
subst 22791 22723 22670 22808 22810
subst 22765 22766 22735 22789 22811
spec 10088 22670 22579
subst 22733 22762 22735 22812 22813
subst 22733 22735 22677 22760 22814
refl 22730
law 22816
subst 22732 22724 22677 22815 22817
+ 1 22727
= 22728 22819
refl 22725
law 22821
subst 22820 22723 22670 22808 22822
subst 22729 22730 22678 22818 22823
* 22672 1
+ 55 10086
= 22825 22826
spec 10089 309 10090
spec 22827 22670 22828
subst 22675 22725 22678 22824 22829
subst 22675 22678 22212 22722 22830
* 193 1
s 22832
* 22669 22833
* 22672 22202
= 22835 22825
= 22202 1
+ 22400 51
+ 22404 51
= 22839 1
+ 51 22196
+ 1 22841
spec 20354 22196 20356
+ 22196 51
+ 1 22844
+ 417 51
+ 5 22846
= 22847 8
= 22267 22604
spec 15 22196 2370
spec 22849 51 22850
refl 22845
law 22852
subst 22848 22844 22841 22851 22853
spec 22440 51 22441
subst 22840 22845 22842 22854 22855
subst 22840 22842 22670 22843 22856
s 22400
= 1 22839
+ 22400 0
s 22860
+ 22404 0
s 22862
= 22863 193
add0 22400
law 22865
refl 22861
law 22867
subst 22864 22860 22400 22866 22868
addS 22400 0
law 22870
subst 22840 22861 22858 22869 22871
refl 22838
law 22873
subst 22859 22838 22858 22872 22874
= 22202 193
= 22201 1
* 309 1
* 9745 5
= 22879 1
+ 55 22196
+ 240 417
= 22882 22604
refl 22881
law 22884
subst 22883 55 1 11905 22885
spec 10088 1 22579
subst 22880 22881 22400 22886 22887
= 22201 64
refl 22832
law 22890
subst 22889 193 309 21470 22891
subst 22877 22878 22400 22888 22892
refl 22833
law 22894
subst 22876 22832 22400 22893 22895
subst 22837 22858 22838 22875 22896
subst 22837 22838 22670 22857 22897
refl 22834
law 22899
subst 22836 22833 22670 22898 22900
* 1 22202
= 22203 22902
s 193
= 15996 1
+ 309 51
+ 9745 51
= 22907 1
+ 51 21454
+ 51 21426
= 22910 309
refl 22909
law 22912
subst 22911 21454 309 21456 22913
spec 9748 51 21450
subst 22908 22909 22669 22914 22915
s 309
= 1 22907
+ 309 0
s 22919
+ 9745 0
s 22921
= 22922 193
add0 309
law 22924
refl 22920
law 22926
subst 22923 22919 309 22925 22927
addS 309 0
law 22929
subst 22908 22920 22917 22928 22930
refl 22906
law 22932
subst 22918 22906 22917 22931 22933
= 15996 193
refl 22904
law 22936
subst 22935 193 309 21470 22937
subst 22905 22917 22906 22934 22938
subst 22905 22906 22669 22916 22939
* 22904 22833
refl 22941
law 22942
subst 22903 22904 22669 22940 22943
subst 22204 22834 22671 22901 22944
subst 22204 22671 22212 22831 22945
subst 22204 22212 22215 22668 22946
subst 22199 193 5 22200 22947
mp 22192 22193 22948
intro 22949
mp 22189 2370 22950
intro 22951
gen 22952
mp 196 22183 22953
intro 22954
dne 22955
intro 22956
gen 22957
mp 425 22181 22958
intro 22959
spec 3205 1 3206
mp 322 22961 2370
mp 3203 22962 6536
intro 22963
mp 192 6548 22964
intro 22965
gen 22966
mp 416 22960 22967
intro 22968
imp 403 89
all 22970
= 17654 17
imp 22972 89
all 22973
imp 22974 89
imp 22975 89
imp 687 22976
imp 22977 89
imp 22978 89
all 22979
imp 22980 89
* 193 5
spec 393 22982 2370
spec 22981 17 22983
imp 695 89
all 22985
imp 22986 89
spec 22985 1 2370
imp 17661 695
* 455 1
+ 22990 5
= 22991 586
imp 22992 89
all 22993
imp 22994 89
imp 22995 89
imp 15493 22996
imp 22997 89
imp 22998 15502
all 22999
= 396 593
imp 23001 89
all 23002
imp 23003 89
imp 23004 89
imp 264 23005
imp 23006 89
= 593 266
imp 23008 89
all 23009
imp 23010 89
imp 23011 89
imp 264 23012
imp 23013 89
imp 23007 23014
all 23015
all 23016
spec 407 112 2370
spec 23017 17 23018
spec 23000 5 23019
spec 22989 1 23020
mp 403 23021 2370
mp 273 22988 23022
intro 23023
mp 22987 2370 23024
intro 23025
gen 23026
mp 22971 22984 23027
intro 23028
dne 23029
gen 23030
gen 23031
gen 23032
mp 414 22969 23033
intro 23034
mp 402 2370 17800
intro 23036
dne 23037
mp 264 2370 23038
mp 400 2370 2370
intro 23040
intro 23041
mp 402 2370 23042
intro 23043
dne 23044
spec 538 1 2370
= 1 17813
subst 23047 396 127 2370 17821
subst 13350 396 266 17822 23048
mp 267 23046 23049
intro 23050
mp 540 2370 23051
intro 23052
gen 23053
mp 399 23045 23054
intro 23055
dne 23056
mp 270 23039 23057
intro 23058
intro 23059
gen 23060
gen 23061
gen 23062
gen 23063
mp 408 23035 23064
intro 23065
= 382 168
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
imp 380 23071
imp 23072 89
imp 23073 89
all 23074
imp 23075 89
imp 392 23076
all 23077
= 7 168
imp 23079 89
all 23080
imp 23081 89
+ 975 5
= 23083 0
imp 23084 89
all 23085
imp 23086 89
imp 23087 89
imp 23082 23088
imp 23089 89
imp 23090 89
all 23091
imp 23092 89
ind 392
+ 58 0
= 23095 0
imp 23096 89
all 23097
imp 23098 89
imp 23099 89
imp 313 23100
imp 23101 89
spec 23091 0 2370
mp 313 2370 21395
* 193 0
+ 23105 0
= 23106 0
spec 23097 0 2370
* 6 0
+ 23109 0
= 23110 1
mul0 193
law 23112
add0 23105
law 23114
subst 23111 23105 0 23113 23115
mp 23107 23108 23116
intro 23117
mp 23099 23104 23118
intro 23119
mp 23102 23103 23120
intro 23121
mp 23093 23094 23122
+ 642 5
= 23124 376
imp 23125 89
all 23126
imp 23127 89
imp 23128 89
imp 8363 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
mp 386 2370 2370
intro 23135
intro 23136
mp 388 2370 23137
intro 23138
dne 23139
+ 8865 5
= 23141 632
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
imp 20595 23146
imp 23147 89
imp 23148 89
all 23149
imp 23150 89
= 6 376
imp 23152 89
= 7362 632
imp 23154 89
all 23155
imp 23156 89
+ 642 168
= 23158 376
imp 23159 89
all 23160
imp 23161 89
imp 23162 89
imp 23157 23163
imp 23164 89
spec 23149 6 2370
imp 21425 89
imp 23167 7432
imp 13326 23168
spec 210 6 2370
spec 23169 376 23170
mp 17007 23171 2370
mp 23153 23172 2370
mp 23157 2370 23173
+ 381 6
= 23175 168
spec 23160 1 2370
+ 639 168
= 23178 1
s 382
s 17843
= 23181 193
refl 23180
law 23183
subst 23182 382 17 2370 23184
addS 381 5
law 23186
subst 23179 23180 168 23185 23187
mp 23176 23177 23188
intro 23189
mp 23162 23174 23190
intro 23191
mp 23165 23166 23192
intro 23193
mp 23151 2370 23194
intro 23195
+ 642 0
= 23197 376
imp 23198 89
all 23199
imp 23200 89
imp 23201 89
imp 14507 23202
imp 23203 89
spec 23149 0 2370
spec 313 112 2370
mp 14507 2370 23206
* 376 193
+ 23208 0
= 23209 168
spec 23199 193 2370
+ 18246 0
= 23212 1
+ 381 376
= 18091 1
+ 64 1
+ 64 168
= 23216 23217
= 1 632
= 1 168
refl 6
law 23221
subst 23220 6 376 2370 23222
refl 376
law 23224
subst 23219 376 6 23223 23225
+ 58 6
refl 23227
law 23228
subst 23218 6 376 23226 23229
subst 23215 23175 168 23188 23230
mulS 376 1
law 23232
add0 23208
law 23234
subst 23213 23208 23214 23233 23235
subst 23213 23214 168 23231 23236
mp 23210 23211 23237
intro 23238
mp 23201 23207 23239
intro 23240
mp 23204 23205 23241
intro 23242
mp 23151 2370 23243
intro 23244
mp 23153 23196 23245
intro 23246
dne 23247
mp 23151 2370 23248
intro 23249
gen 23250
mp 385 23140 23251
intro 23252
dne 23253
intro 23254
mp 388 2370 17982
intro 23256
dne 23257
mp 380 23255 23258
mp 23134 2370 23259
intro 23260
gen 23261
mp 391 2370 23262
intro 23263
dne 23264
intro 23265
gen 23266
mp 23078 23123 23267
gen 23268
mp 394 23066 23269
intro 23270
imp 7437 361
imp 322 23272
all 23273
imp 23274 365
imp 23275 89
imp 23276 89
imp 322 23277
imp 23278 89
imp 23279 89
all 23280
imp 23281 89
imp 373 23282
all 23283
imp 6469 361
imp 322 23285
all 23286
imp 23287 200
imp 23288 89
imp 23289 89
imp 322 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
ind 373
= 59 168
imp 23297 89
all 23298
imp 23299 89
imp 6469 23300
imp 322 23301
all 23302
imp 102 89
imp 23303 23304
imp 23305 89
imp 23306 89
imp 313 23307
imp 23308 89
spec 23293 193 2370
= 309 0
imp 23311 89
all 23312
imp 23313 89
spec 181 0 2370
imp 108 322
imp 318 23316
all 23317
spec 125 51 2370
spec 23318 1 23319
spec 23317 0 23320
mp 322 23321 2370
mp 6469 23322 2370
mp 23314 23315 23323
intro 23324
dne 23325
intro 23326
intro 23327
gen 23328
mp 23303 2370 23329
mp 102 23330 17636
intro 23331
mp 23306 23104 23332
intro 23333
mp 23309 23310 23334
intro 23335
mp 23295 23296 23336
= 8 632
imp 23338 89
all 23339
imp 23340 89
imp 23341 361
imp 322 23342
all 23343
imp 706 89
imp 23344 23345
imp 23346 89
imp 23347 89
imp 322 23348
imp 23349 89
imp 23350 89
all 23351
imp 23352 89
* 5 168
= 309 23354
imp 23355 89
all 23356
imp 23357 89
* 17 376
= 59 23359
imp 23360 89
all 23361
imp 23362 89
imp 7437 23363
imp 322 23364
all 23365
= 113 23354
imp 23367 89
all 23368
imp 23369 89
imp 23370 89
imp 23366 23371
imp 23372 89
imp 23373 89
imp 23358 23374
imp 23375 89
spec 23351 22646 2370
= 309 168
imp 23378 89
all 23379
imp 23380 89
spec 329 1 2370
spec 328 6 23382
mp 322 23383 2370
spec 313 5 2370
mp 23381 23384 23385
mp 23358 2370 23386
imp 23220 89
= 70 112
imp 23389 89
all 23390
imp 23391 89
= 70 148
imp 23393 89
all 23394
imp 23395 89
imp 23392 23396
spec 342 1 2370
spec 341 5 23398
spec 23397 168 23399
imp 441 490
imp 322 23401
spec 23402 1 2370
mp 322 23403 2370
spec 344 17 20718
spec 209 168 20716
mp 7437 23406 2370
mp 23388 23407 2370
mp 380 23405 23408
mp 357 23404 23409
mp 361 23400 23410
mp 23363 2370 23411
intro 23412
= 64 23354
spec 23361 5 2370
= 2687 23359
subst 2377 1 168 2370 2679
* 1 376
= 381 23418
spec 66 168 2370
spec 23419 5 23420
subst 23416 168 1 23417 23421
mp 23414 23415 23422
intro 23423
mp 23363 2370 23424
intro 23425
mp 23388 23413 23426
intro 23427
dne 23428
intro 23429
intro 23430
gen 23431
mp 23366 2370 23432
= 8 23354
imp 23434 89
all 23435
imp 23436 89
spec 16809 1 16810
spec 18468 22646 23438
mp 121 23439 2370
spec 352 1 2370
spec 351 6 23441
mp 23381 23442 23385
mp 23437 23440 23443
mp 23370 23433 23444
intro 23445
mp 23373 23387 23446
intro 23447
mp 23376 23377 23448
intro 23449
intro 23450
mp 121 2370 2370
intro 23452
intro 23453
mp 366 2370 23454
intro 23455
dne 23456
mp 121 23451 23457
intro 23458
mp 364 2370 2370
intro 23460
intro 23461
mp 366 2370 23462
intro 23463
dne 23464
mp 364 23459 23465
intro 23466
mp 367 2370 2370
intro 23468
intro 23469
mp 369 2370 23470
intro 23471
dne 23472
mp 367 23467 23473
intro 23474
mp 369 2370 16968
intro 23476
dne 23477
mp 322 23475 23478
intro 23479
mp 370 23480 2370
mp 23353 2370 23481
intro 23482
gen 23483
mp 372 2370 23484
intro 23485
dne 23486
intro 23487
gen 23488
mp 23284 23337 23489
gen 23490
mp 375 23271 23491
intro 23492
+ 18981 1
= 23494 69
imp 23495 89
all 23496
imp 23497 89
= 25 18981
imp 23499 89
all 23500
imp 23501 89
= 113 19744
imp 23503 89
all 23504
imp 23505 89
+ 19744 1
= 23507 5
imp 23508 89
all 23509
imp 23510 89
imp 23511 121
imp 23506 23512
spec 18469 8758 18470
spec 23513 59 23514
= 5 8758
imp 3274 121
spec 110 5 2370
spec 23517 8758 23518
= 1 18981
refl 8758
law 23521
subst 23520 8758 5 18999 23522
mp 23516 23519 23523
mp 23502 23515 23524
= 23507 148
imp 23526 89
all 23527
imp 23528 89
imp 322 23529
imp 8099 23530
= 147 4546
imp 23532 89
all 23533
imp 23534 89
imp 108 23535
imp 8155 23536
all 23537
= 2176 112
imp 23539 89
all 23540
imp 23541 89
+ 6281 1
= 23543 148
imp 23544 89
all 23545
imp 23546 89
imp 108 23547
imp 23542 23548
all 23549
all 23550
spec 157 5 2370
spec 23551 5 23552
spec 23538 51 23553
spec 23531 1 23554
mp 8518 23555 17001
mp 322 23556 2370
mp 23498 23525 23557
intro 23558
gen 23559
gen 23560
mp 353 23493 23561
intro 23562
+ 21428 1
= 23564 21426
imp 23565 89
all 23566
imp 23567 89
= 10160 18
imp 23569 89
all 23570
imp 23571 89
imp 23572 18466
all 23573
spec 166 5 2370
spec 23574 1 23575
spec 164 51 23576
= 169 21426
imp 23578 89
all 23579
imp 23580 89
= 23564 168
imp 23582 89
all 23583
imp 23584 89
+ 19886 1
= 23586 376
imp 23587 89
all 23588
imp 23589 89
= 23586 5
imp 23591 89
all 23592
imp 23593 89
imp 13326 23594
imp 23590 23595
+ 19136 1
= 23597 17
imp 23598 89
all 23599
imp 23600 89
= 23597 5
imp 23602 89
all 23603
imp 23604 89
imp 108 23605
imp 23601 23606
all 23607
spec 125 21426 2370
spec 23608 6 23609
spec 23596 21454 23610
= 21426 6
imp 21430 23594
spec 110 21426 2370
spec 23613 6 23614
subst 23220 6 9745 21443 23222
subst 21430 9745 6 23616 21427
mp 23612 23615 23617
mp 23585 23611 23618
= 7 21426
imp 23620 89
all 23621
imp 23622 89
= 736 168
imp 23624 89
all 23625
imp 23626 89
imp 186 13326
imp 23627 23628
spec 13331 193 13332
spec 23629 21454 23630
mp 173 23631 2370
= 193 21454
imp 21453 186
spec 110 193 2370
spec 23634 21454 23635
subst 21457 21454 309 21456 21468
subst 21453 309 21454 23637 21470
mp 23633 23636 23638
mp 23623 23632 23639
mp 23581 23619 23640
mp 23568 23577 23641
intro 23642
gen 23643
gen 23644
mp 346 23563 23645
intro 23646
= 5353 426
imp 23648 89
all 23649
imp 23650 89
* 112 64
= 23652 69
spec 23649 64 2370
* 127 6231
= 23655 1
* 331 5
* 4546 17
= 23658 2687
refl 23657
law 23660
subst 23659 331 17 2370 23661
= 1 23658
spec 5369 1 5370
spec 19788 5 23664
subst 23663 23657 23652 23665 23661
subst 23656 23657 69 23662 23666
mp 23653 23654 23667
intro 23668
mp 23651 2370 23669
intro 23670
gen 23671
mp 334 2370 23672
intro 23673
dne 23674
intro 23675
gen 23676
gen 23677
gen 23678
mp 343 23647 23679
intro 23680
+ 20992 1
= 23682 69
imp 23683 89
all 23684
imp 23685 89
= 309 20992
imp 23687 89
all 23688
imp 23689 89
= 23682 5
imp 23691 89
all 23692
imp 23693 89
imp 23694 322
imp 23690 23695
spec 23318 20992 23319
spec 23696 59 23697
= 51 20992
= 51 1
imp 23700 322
spec 110 51 2370
spec 23701 20992 23702
= 1 20992
refl 20992
law 23705
subst 23704 20992 51 21007 23706
mp 23699 23703 23707
mp 23690 23698 23708
= 23682 148
imp 23710 89
all 23711
imp 23712 89
imp 322 23713
imp 567 23714
= 18526 4546
imp 23716 89
all 23717
imp 23718 89
imp 108 23719
imp 437 23720
all 23721
spec 18541 5 18542
spec 23722 51 23723
spec 23715 1 23724
mp 318 23725 2370
mp 322 23726 2370
mp 23686 23709 23727
intro 23728
intro 23729
gen 23730
gen 23731
mp 330 23681 23732
intro 23733
imp 97 313
spec 175 0 2370
spec 23735 1 23736
mp 97 23737 6500
gen 23738
mp 314 23734 23739
intro 23740
= 51 247
imp 23742 89
all 23743
imp 23744 89
imp 23745 89
imp 245 23746
imp 23747 89
= 51 266
imp 23749 89
all 23750
imp 23751 89
imp 23752 89
imp 264 23753
imp 23754 89
= 51 285
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
imp 283 23760
imp 23761 89
imp 23755 23762
imp 258 23763
all 23764
all 23765
imp 23748 89
imp 23766 23767
imp 23768 89
imp 23769 89
imp 23748 23770
imp 23771 89
imp 23772 89
all 23773
imp 23774 89
spec 306 51 2370
s 20992
= 239 23777
imp 23778 89
all 23779
imp 23780 89
* 1 23777
+ 23782 51
= 51 23783
imp 23784 89
all 23785
imp 23786 89
imp 23787 89
imp 23781 23788
imp 23789 89
* 168 51
s 23791
= 7 23792
imp 23793 89
all 23794
imp 23795 89
* 1 23792
+ 23797 5
= 51 23798
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
imp 23796 23803
imp 23804 89
* 277 51
s 23806
= 276 23807
imp 23808 89
all 23809
imp 23810 89
* 1 23807
+ 23812 274
= 51 23813
imp 23814 89
all 23815
imp 23816 89
imp 23817 89
imp 23811 23818
imp 23819 89
imp 23805 23820
imp 258 23821
all 23822
all 23823
imp 23790 89
imp 23824 23825
imp 23826 89
imp 23827 89
imp 23790 23828
imp 23829 89
spec 23773 51 2370
+ 238 0
= 23832 23777
spec 23779 0 2370
= 23832 1
+ 51 51
= 1 23777
= 23777 1
= 1 23836
= 23836 1
+ 51 0
s 23841
= 23842 193
refl 23842
law 23844
subst 23843 23841 51 8371 23845
addS 51 0
law 23847
subst 23840 23842 238 23846 23848
refl 23836
law 23850
subst 23839 23836 238 23849 23851
= 23777 193
refl 23777
law 23854
subst 23853 20992 51 21007 23855
subst 23838 238 23836 23852 23856
subst 23837 23777 23836 23857 23855
+ 23836 0
add0 23836
law 23860
= 23832 12985
refl 23832
law 23863
subst 23862 238 23836 23852 23864
subst 23835 23859 23836 23861 23865
subst 23835 23836 23777 23858 23866
mp 23833 23834 23867
intro 23868
mp 23781 2370 23869
* 0 23777
+ 23871 51
= 51 23872
spec 23785 0 2370
= 1 23872
= 23872 1
+ 0 51
spec 3 51 2370
= 23872 21454
= 23871 1
* 0 23836
spec 49 23836 2370
= 23871 48
refl 23871
law 23884
subst 23883 23777 23836 23857 23885
subst 23880 23881 0 23882 23886
refl 23872
law 23888
subst 23879 23871 0 23887 23889
subst 23876 23877 51 23878 23890
subst 23875 23872 51 23891 23889
mp 23873 23874 23892
intro 23893
mp 23787 23870 23894
intro 23895
mp 23790 2370 23896
mp 23824 2370 17050
mp 23790 23898 23896
intro 23899
mp 23827 23897 23900
intro 23901
mp 23830 23831 23902
intro 23903
mp 23775 23776 23904
intro 23905
mp 308 23741 23906
intro 23907
imp 2377 89
spec 209 5 20716
mp 204 23910 12964
spec 23517 1 23518
subst 2377 1 5 2370 2679
mp 104 23912 23913
mp 108 2370 23914
intro 23915
mp 23909 23911 23916
intro 23917
gen 23918
gen 23919
mp 237 23908 23920
intro 23921
imp 117 89
= 221 220
* 112 193
= 220 23925
imp 23926 7478
imp 1311 23927
= 23925 221
= 112 5
imp 23929 23930
imp 18466 23931
all 23932
spec 226 5 2370
spec 23933 17 23934
spec 23928 1 23935
imp 23345 441
spec 206 17 2370
spec 23937 5 23938
mp 23923 23939 2370
mp 453 23936 23940
* 112 6
= 1 23942
refl 220
law 23944
subst 23943 220 221 2370 23945
mp 23924 23941 23946
subst 2948 5 17 23947 3085
mp 37 2370 23948
intro 23949
= 23925 220
imp 23951 7476
imp 132 23952
* 127 193
= 23954 221
= 127 5
imp 23955 23956
imp 5511 23957
all 23958
spec 226 17 2370
spec 23959 5 23960
spec 23953 1 23961
mp 117 23962 2370
mp 222 23963 2370
mp 37 2370 23964
intro 23965
mp 23923 23950 23966
intro 23967
dne 23968
intro 23969
gen 23970
gen 23971
gen 23972
mp 230 23922 23973
intro 23974
= 22646 0
= 127 128
= 1 8589
refl 8556
law 23979
subst 23978 8556 112 19893 23980
subst 23977 0 1 6536 23981
subst 13598 113 17 2370 23982
intro 23983
= 23216 0
= 11459 0
imp 23986 191
spec 218 64 2370
spec 23987 1 23988
+ 6231 5
= 23990 1
= 1 23354
mulS 1 5
law 23993
refl 22646
law 23995
subst 23992 22646 23216 23994 23996
subst 23991 22646 0 2370 23997
mp 23985 23989 23998
mp 191 23984 23999
intro 24000
+ 23942 22646
+ 23942 0
= 24002 24003
+ 1 23354
= 24005 12985
= 23354 0
imp 24006 24007
+ 1 23359
= 24009 13
= 23359 5
imp 24010 24011
all 24012
spec 46 22646 2370
spec 24013 0 24014
spec 24008 23942 24015
* 127 168
+ 24017 23354
= 24018 1
* 113 6
* 10159 168
= 24021 1
* 17 6
* 112 168
= 24024 1
+ 24017 0
= 1 24026
add0 23942
law 24028
refl 24003
law 24030
subst 24027 24003 23942 24029 24031
= 1 24017
refl 23942
law 24034
subst 24033 23942 24023 2370 24035
subst 24025 23942 24003 24032 24036
* 1 168
= 24021 24038
refl 24020
law 24040
subst 24039 113 17 2370 24041
subst 24022 24023 24003 24037 24042
+ 10699 112
+ 64 24044
+ 1 24045
= 1 24021
* 16816 9745
+ 5 127
* 24049 21410
= 24050 1
+ 1 64
+ 24052 24044
+ 21681 1
+ 5 11459
= 24054 24055
spec 22 64 18928
spec 24056 24044 24057
* 1 9745
* 112 9745
+ 24059 24060
* 5 21410
* 127 21410
+ 24062 24063
= 24064 1
+ 24052 24060
+ 21681 24063
= 24067 24054
= 24063 1
+ 112 10699
spec 19354 10699 19355
+ 19744 148
* 127 51
+ 24073 146
= 24074 1
+ 112 148
+ 127 146
= 24077 128
refl 24076
law 24079
subst 24078 148 10699 20261 24080
= 24074 21991
spec 53 112 2370
refl 24072
law 24084
subst 24082 19744 112 24083 24085
subst 24075 24076 24070 24081 24086
* 127 309
+ 24073 5353
= 24088 24089
spec 21759 51 21760
spec 24090 5 24091
subst 24069 24072 24070 24087 24092
subst 24069 24070 24044 24071 24093
refl 24066
law 24095
subst 24068 24060 24044 24094 24096
+ 1 24063
= 24064 24098
= 24062 1
+ 52 64
+ 8758 6231
+ 1 6231
= 24102 24103
refl 24101
law 24105
subst 24104 52 1 8761 24106
spec 19041 5 19042
subst 24100 24101 24052 24107 24108
refl 24061
law 24110
subst 24099 24059 24052 24109 24111
subst 24065 24066 24053 24097 24112
* 24049 1
+ 59 5353
= 24114 24115
spec 79 112 19052
spec 24116 9745 24117
subst 24051 24061 24053 24113 24118
subst 24051 24053 24046 24058 24119
* 16816 6
* 24049 168
= 24122 24114
refl 24121
law 24124
subst 24123 6 9745 21443 24125
spec 19354 1 19355
subst 24039 113 16816 24127 24041
subst 24022 24121 24048 24126 24128
subst 24022 24048 24046 24120 24129
subst 24047 24020 24046 24130 24041
+ 24044 24052
+ 10741 127
+ 24133 21681
= 24134 1
+ 64 112
+ 1 24136
+ 10699 24137
+ 6231 127
+ 5 24139
+ 10741 24140
= 24141 1
+ 10699 24136
+ 1 24143
+ 10741 24139
+ 5 24145
= 24146 8
+ 10741 11459
+ 6231 20870
= 24148 24149
spec 21883 64 21884
spec 24150 112 24151
refl 24144
law 24153
subst 24147 24143 24045 24152 24154
spec 21883 1 21884
spec 20872 24136 24156
subst 24142 24144 24046 24155 24157
+ 112 24052
+ 10699 24159
+ 127 21681
+ 10741 24161
= 24162 20870
= 24161 1
+ 112 64
+ 1 24165
+ 127 6231
+ 5 24167
= 24168 8
spec 19354 64 19355
refl 24166
law 24171
subst 24169 24165 24136 24170 24172
spec 19375 64 19376
subst 24164 24166 24137 24173 24174
refl 24160
law 24176
subst 24163 24159 24137 24175 24177
+ 24133 1
+ 10741 128
= 24179 24180
+ 3275 5
+ 24182 1
= 24183 21879
all 24184
spec 23 10699 2370
spec 24185 112 24186
spec 24181 24052 24187
subst 24135 24160 24138 24178 24188
subst 24135 24138 24046 24158 24189
+ 24044 22646
+ 24133 23354
= 24192 24179
= 23354 1
= 23354 59
subst 24195 6 9745 21443 23996
subst 24194 24059 24052 24109 24196
refl 24191
law 24198
subst 24193 22646 24052 24197 24199
= 24018 24005
= 24017 1
= 24017 5353
subst 24203 6 9745 21443 24035
subst 24202 24060 24044 24094 24204
refl 24002
law 24206
subst 24201 23942 24044 24205 24207
subst 24019 24191 24132 24200 24208
subst 24019 24132 24046 24190 24209
subst 24019 24046 24020 24131 24210
subst 24019 24020 24003 24043 24211
mp 24004 24016 24212
mp 23976 24001 24213
mp 7476 2370 24214
intro 24215
gen 24216
mp 116 2370 24217
intro 24218
dne 24219
intro 24220
intro 24221
gen 24222
gen 24223
gen 24224
mp 227 23975 24225
intro 24226
+ 5 193
= 24228 0
= 193 0
imp 24229 24230
imp 217 24231
all 24232
= 12985 0
imp 24234 1599
ind 217
mp 24235 24236 13003
= 9 0
nz 8
law 24239
s 18
= 24241 1
+ 17 6
= 1 24243
addS 5 1
law 24245
refl 24228
law 24247
subst 24244 24228 9 24246 24248
subst 24242 24228 0 2370 24249
mp 24238 24240 24250
intro 24251
dne 24252
intro 24253
intro 24254
gen 24255
mp 24233 24237 24256
gen 24257
mp 219 24227 24258
intro 24259
spec 15977 1 15978
mp 108 24261 2370
mp 187 24262 2370
mp 186 13334 24263
mp 204 24264 2370
mp 8513 13322 24265
intro 24266
dne 24267
intro 24268
intro 24269
gen 24270
gen 24271
mp 215 24260 24272
intro 24273
spec 1303 1 2370
= 7580 1
= 1 133
refl 135
law 24278
subst 24277 135 17 2370 24279
subst 2689 17 135 24280 2941
= 7580 128
+ 51 16816
+ 112 193
+ 127 6
= 1 24285
= 24285 1
+ 112 309
+ 127 9745
= 24289 1
+ 51 113
+ 51 10159
= 24292 309
refl 24291
law 24294
subst 24293 113 16816 24127 24295
+ 127 309
+ 51 128
= 24297 24298
spec 19366 51 19367
spec 24299 1 24300
subst 24290 24291 24283 24296 24301
= 24285 128
refl 24284
law 24304
subst 24303 193 309 21470 24305
subst 24287 24288 24283 24302 24306
subst 24286 24284 24283 24307 24305
+ 19699 1
+ 19114 5
= 24310 1
+ 19114 1
= 24312 24298
spec 9749 112 9750
spec 24313 1 24314
subst 24311 24291 24283 24296 24315
= 7580 13
refl 736
law 24318
subst 24317 376 19699 19903 24319
subst 24276 24309 24283 24316 24320
subst 24276 24283 24284 24308 24321
subst 24282 193 5 22200 24322
subst 24276 135 17 24281 24323
mp 1264 24275 24324
intro 24325
mp 1305 2370 24326
intro 24327
gen 24328
mp 196 6549 24329
intro 24330
dne 24331
mp 1267 2370 24332
intro 24333
= 112 113
= 1 8556
refl 8548
law 24337
subst 24336 8548 17 21829 24338
subst 24335 0 1 6536 24339
subst 7480 25 5 2370 24340
mp 37 2370 24341
intro 24342
dne 24343
mp 1267 2370 24344
intro 24345
mp 192 24334 24346
intro 24347
dne 24348
mp 1267 2370 24349
intro 24350
gen 24351
mp 107 2370 24352
intro 24353
dne 24354
intro 24355
intro 24356
gen 24357
gen 24358
mp 211 24274 24359
intro 24360
imp 1015 7371
all 24362
imp 206 24363
all 24364
imp 97 89
imp 24366 6469
all 24367
ind 206
mp 97 2370 6500
intro 24370
dne 24371
intro 24372
gen 24373
mp 24368 24369 24374
spec 175 1 2370
spec 174 17 24376
spec 23937 1 2370
= 633 6
imp 24379 89
all 24380
imp 24381 89
imp 706 24382
spec 175 17 2370
spec 24383 1 24384
mp 121 24385 2370
subst 7485 193 5 22200 24386
mp 1267 2370 24387
intro 24388
mp 365 24378 24389
mp 357 24377 24390
subst 23341 193 5 22200 24391
mp 6357 2370 24392
intro 24393
gen 24394
mp 196 6549 24395
intro 24396
dne 24397
mp 7371 2370 24398
intro 24399
spec 97 6 2370
subst 7437 0 1 6536 24401
mp 7371 2370 24402
intro 24403
mp 192 24400 24404
intro 24405
dne 24406
intro 24407
gen 24408
intro 24409
gen 24410
mp 24365 24375 24411
mp 207 24361 24412
intro 24413
imp 24230 89
= 6 193
imp 24416 89
all 24417
imp 24418 89
imp 24415 24419
imp 198 24420
all 24421
imp 1599 89
= 0 193
imp 24424 89
all 24425
imp 24426 89
imp 24423 24427
ind 198
mp 1599 2370 6503
intro 24430
dne 24431
intro 24432
mp 24428 24429 24433
= 193 193
spec 24417 1 2370
refl 193
law 24437
mp 24435 24436 24438
intro 24439
intro 24440
intro 24441
gen 24442
mp 24422 24434 24443
mp 199 24414 24444
intro 24445
spec 110 1 2370
spec 109 5 24447
subst 2948 5 1 2370 3085
mp 2377 24448 24449
mp 204 13335 24450
mp 8513 13322 24451
intro 24452
intro 24453
gen 24454
gen 24455
mp 190 24446 24456
intro 24457
nz 1
law 24459
= 24228 8546
+ 1 6
= 24462 12985
= 6 0
imp 24463 24464
+ 1 168
= 24466 13
= 168 5
imp 24467 24468
all 24469
spec 46 193 2370
spec 24470 0 24471
spec 24465 5 24472
= 24243 1
= 1 8548
refl 8546
law 24476
subst 24475 8546 5 8753 24477
subst 21409 5 8546 24478 2370
+ 17 9745
= 24480 1
+ 17 309
= 24482 21419
spec 19209 51 19210
spec 24483 1 24484
subst 24481 9747 21406 21417 24485
= 24243 25
subst 24487 193 309 21470 24248
subst 24474 20353 21406 24486 24488
subst 24474 21406 7 21448 24489
subst 24474 7 8546 24479 24490
mp 24461 24473 24491
mp 24230 24460 24492
mp 89 2370 24493
intro 24494
gen 24495
mp 179 2370 24496
intro 24497
dne 24498
intro 24499
gen 24500
mp 182 24458 24501
intro 24502
spec 23625 1 2370
= 13017 193
= 1 135
refl 25
law 24507
subst 24506 25 5 2370 24508
subst 2948 5 25 24509 3085
+ 51 42
= 1 1711
= 1711 1
+ 42 51
+ 5 112
+ 24515 51
= 24516 1
+ 1 21410
spec 20354 17 20356
+ 1 21428
+ 5 19886
= 24521 8
refl 24520
law 24523
subst 24522 21428 21410 21824 24524
+ 24515 1
= 24526 19207
spec 22 17 18928
spec 24527 51 24528
subst 24517 24520 24518 24525 24529
subst 24517 24518 24511 24519 24530
s 42
= 1 24516
+ 42 0
s 24534
+ 24515 0
s 24536
= 24537 193
add0 42
law 24539
refl 24535
law 24541
subst 24538 24534 42 24540 24542
addS 42 0
law 24544
subst 24517 24535 24532 24543 24545
refl 24514
law 24547
subst 24533 24514 24532 24546 24548
= 1711 193
spec 16817 1 16818
refl 13075
law 24552
subst 24550 25 42 24551 24553
subst 24513 24532 24514 24549 24554
subst 24513 24514 24511 24531 24555
subst 24512 13075 24511 24556 24553
+ 19699 5
= 24558 1
+ 51 135
= 24560 309
refl 21419
law 24562
subst 24561 25 42 24551 24563
= 24309 24291
spec 9749 17 9750
spec 24565 1 24566
subst 24559 21419 24511 24564 24567
= 13017 13
refl 169
law 24570
subst 24569 168 21410 21839 24571
subst 13080 21418 24511 24568 24572
subst 13080 24511 13075 24557 24573
subst 24505 25 5 24510 24574
mp 170 24504 24575
intro 24576
mp 23627 2370 24577
intro 24578
gen 24579
mp 107 2370 24580
intro 24581
dne 24582
intro 24583
gen 24584
gen 24585
mp 176 24503 24586
intro 24587
spec 130 1 2370
+ 113 5
= 24590 18
= 10160 113
= 10159 112
imp 24592 24593
= 16516 8
= 16515 5
imp 24595 24596
all 24597
spec 40 113 2370
spec 24598 17 24599
spec 24594 5 24600
+ 10159 17
= 24602 1
+ 1 24515
+ 133 5
= 1 24605
= 24605 1
+ 17 127
+ 24608 5
= 24609 1
+ 5 16816
spec 32 112 19225
+ 17 10159
= 24613 25
refl 19207
law 24615
subst 24614 113 16816 24127 24616
+ 24608 1
+ 17 128
= 24618 24619
spec 18887 112 18888
spec 24620 1 24621
subst 24610 19207 24611 24617 24622
subst 24610 24611 24604 24612 24623
= 24605 13
spec 19354 5 19355
refl 159
law 24627
subst 24625 135 24515 24626 24628
subst 24607 24526 24604 24624 24629
subst 24606 159 24604 24630 24628
+ 16816 5
+ 24049 17
= 24633 1
+ 1 135
+ 5 133
= 24636 8
refl 24635
law 24638
subst 24637 135 24515 24626 24639
+ 24049 1
= 24641 19374
spec 22 112 18928
spec 24642 5 24643
subst 24634 24635 24604 24640 24644
= 24602 42
refl 24590
law 24647
subst 24646 113 16816 24127 24648
subst 24603 24632 24604 24645 24649
subst 24603 24604 159 24631 24650
subst 24603 159 18 2370 24651
mp 24591 24601 24652
mp 114 24589 24653
intro 24654
mp 132 2370 24655
intro 24656
gen 24657
mp 162 2370 24658
intro 24659
dne 24660
intro 24661
gen 24662
gen 24663
gen 24664
mp 167 24588 24665
intro 24666
+ 3268 1
= 24668 146
imp 24669 89
all 24670
imp 24671 89
+ 3276 1
= 24673 3268
imp 24674 89
all 24675
imp 24676 89
+ 10699 5353
+ 3268 24678
= 24679 146
spec 24675 24678 2370
+ 10741 64
+ 3276 24682
= 24683 10109
= 1 18785
refl 549
law 24686
subst 24685 549 127 2370 24687
subst 14218 127 549 24688 14331
* 18785 5
+ 10741 24690
+ 3276 24691
* 18785 1
= 24692 24693
= 1 10159
refl 113
law 24696
subst 24695 113 17 2370 24697
subst 2689 17 113 24698 2941
= 24692 1
+ 10699 3275
+ 6239 24701
+ 64 24702
* 549 113
* 18785 10159
= 1 24705
= 24705 1
+ 5 442
* 24708 16816
+ 17 586
* 24710 24049
= 24711 1
+ 64 10699
+ 6239 3275
+ 24713 24714
+ 6231 10741
+ 11241 3285
+ 24716 24717
= 24718 1
+ 10699 24714
+ 64 24720
+ 10741 24717
+ 6231 24722
= 24723 11459
+ 10741 18859
+ 11241 20870
= 24725 24726
spec 21883 6239 21884
spec 24727 3275 24728
refl 24721
law 24730
subst 24724 24720 24702 24729 24731
+ 24716 1
= 24733 24149
spec 12367 10699 12368
spec 24734 24714 24735
subst 24719 24721 24703 24732 24736
* 5 16816
* 442 16816
+ 24738 24739
* 17 24049
* 586 24049
+ 24741 24742
= 24743 1
+ 24713 24739
+ 24716 24742
= 24746 24733
= 24742 1
+ 6005 3268
+ 6301 3276
= 24750 1
+ 6239 3268
+ 11241 3276
= 24753 18859
refl 24752
law 24755
subst 24754 3268 3275 3281 24756
+ 1 3276
= 24750 24758
refl 24749
law 24760
subst 24759 6005 6239 11251 24761
subst 24751 24752 24714 24757 24762
* 586 8
+ 6301 3262
= 24764 24765
spec 11322 1 11323
spec 24766 112 24767
subst 24748 24749 24714 24763 24768
refl 24745
law 24770
subst 24747 24739 24714 24769 24771
+ 1 24742
= 24743 24773
= 24741 1
+ 59 10699
+ 69 10741
= 24777 21703
refl 24776
law 24779
subst 24778 59 64 6243 24780
spec 72 112 11889
subst 24775 24776 24713 24781 24782
refl 24740
law 24784
subst 24774 24738 24713 24783 24785
subst 24744 24745 24715 24772 24786
* 24710 1
+ 70 3262
= 24788 24789
spec 11502 442 11503
spec 24790 16816 24791
subst 24712 24740 24715 24787 24792
subst 24712 24715 24703 24737 24793
* 24708 113
* 24710 10159
= 24796 24788
refl 24795
law 24798
subst 24797 113 16816 24127 24799
* 1 10159
= 24705 24801
spec 9850 5 9851
refl 24704
law 24804
subst 24802 549 24708 24803 24805
subst 24707 24795 24709 24800 24806
subst 24707 24709 24703 24794 24807
subst 24706 24704 24703 24808 24805
+ 6239 10699
+ 64 24810
+ 3275 24811
+ 11241 10741
+ 6231 24813
+ 3285 24814
= 24815 1
+ 3275 24810
+ 64 24817
+ 3285 24813
+ 6231 24819
= 24820 11459
= 24819 1
+ 3275 10699
+ 6239 24823
+ 3285 10741
+ 11241 24825
= 24826 18859
+ 3285 1
+ 1 3285
= 24828 24829
spec 15 3275 2370
spec 24830 10699 24831
refl 24824
law 24833
subst 24827 24823 24701 24832 24834
+ 3285 18859
+ 11241 24828
= 24836 24837
+ 10735 8
+ 10735 1
+ 5 24840
= 24839 24841
all 24842
spec 34 3275 2370
spec 24843 6239 24844
spec 24838 10699 24845
subst 24822 24824 24702 24835 24846
refl 24818
law 24848
subst 24821 24817 24702 24847 24849
+ 3285 11459
+ 6231 24828
= 24851 24852
spec 24843 64 24844
spec 24853 24810 24854
subst 24816 24818 24703 24850 24855
* 549 1
+ 10699 24857
+ 3275 24858
+ 3285 24691
= 24860 24828
= 24691 1
+ 64 6239
+ 10699 24863
+ 6231 11241
+ 10741 24865
= 24866 1
+ 10699 6239
+ 64 24868
+ 10741 11241
+ 6231 24870
= 24871 11459
spec 21704 6239 21705
refl 24869
law 24874
subst 24872 24868 24810 24873 24875
spec 24150 6239 24151
subst 24867 24869 24811 24876 24877
= 24691 20870
= 24690 1
* 24708 1
* 24710 5
= 24882 1
+ 59 6005
+ 69 6301
= 24885 1
+ 64 6005
+ 6231 6301
= 24888 11459
refl 24887
law 24890
subst 24889 6005 6239 11251 24891
= 24885 11903
refl 24884
law 24894
subst 24893 59 64 6243 24895
subst 24886 24887 24863 24892 24896
spec 24790 1 24791
subst 24883 24884 24863 24897 24898
= 24690 64
refl 24857
law 24901
subst 24900 549 24708 24803 24902
subst 24880 24881 24863 24899 24903
refl 24858
law 24905
subst 24879 24857 24863 24904 24906
subst 24862 24864 24811 24878 24907
refl 24859
law 24909
subst 24861 24858 24811 24908 24910
+ 1 24691
= 24692 24912
+ 3268 24858
refl 24914
law 24915
subst 24913 3268 3275 3281 24916
subst 24700 24859 24812 24911 24917
subst 24700 24812 24703 24856 24918
subst 24700 24703 24704 24809 24919
subst 24694 113 17 24699 24920
subst 24684 549 127 24689 24921
mp 24680 24681 24922
intro 24923
mp 24677 2370 24924
intro 24925
gen 24926
mp 116 2370 24927
intro 24928
dne 24929
mp 24672 2370 24930
intro 24931
gen 24932
mp 131 2370 24933
intro 24934
dne 24935
intro 24936
intro 24937
gen 24938
gen 24939
gen 24940
gen 24941
mp 158 24667 24942
intro 24943
+ 1177 1
= 24945 133
imp 24946 89
all 24947
imp 24948 89
+ 6999 1
= 24950 1177
imp 24951 89
all 24952
imp 24953 89
+ 1177 8
= 24955 133
spec 24952 8 2370
+ 6999 18
= 24958 16816
+ 18785 1
= 24958 24960
= 24958 1
+ 112 442
+ 5 24963
+ 1 24964
+ 549 113
+ 18785 10159
= 1 24967
= 24967 1
+ 24708 16816
+ 24710 24049
= 24971 1
+ 1 24963
+ 5 24973
spec 32 24963 19225
+ 442 16816
+ 5 24976
+ 586 24049
+ 17 24978
= 24979 25
= 24978 1
+ 1 1177
+ 5 6999
= 24983 8
spec 9850 112 9851
refl 24982
law 24986
subst 24984 1177 24963 24985 24987
+ 586 8
+ 5 1030
= 24989 24990
spec 9712 1 9713
spec 24991 112 24992
subst 24981 24982 24973 24988 24993
refl 24977
law 24995
subst 24980 24976 24973 24994 24996
+ 24710 1
+ 17 1030
= 24998 24999
spec 18887 442 18888
spec 25000 16816 25001
subst 24972 24977 24974 24997 25002
subst 24972 24974 24965 24975 25003
+ 24708 113
+ 24710 10159
= 25006 24998
refl 25005
law 25008
subst 25007 113 16816 24127 25009
+ 1 10159
= 24967 25011
refl 24966
law 25013
subst 25012 549 24708 24803 25014
subst 24969 25005 24970 25010 25015
subst 24969 24970 24965 25004 25016
subst 24968 24966 24965 25017 25014
+ 24963 13
+ 127 586
+ 25020 18937
= 25021 1
+ 1 24708
+ 112 25023
+ 5 24710
+ 127 25025
= 25026 1
+ 112 24708
+ 1 25028
+ 127 24710
+ 5 25030
= 25031 8
+ 127 25
= 25033 24619
spec 19366 5 19367
spec 25034 442 25035
refl 25029
law 25037
subst 25032 25028 24964 25036 25038
spec 19375 24708 19376
subst 25027 25029 24965 25039 25040
+ 442 13
+ 112 25042
+ 586 18937
+ 127 25044
= 25045 128
= 25044 1
+ 1 549
+ 5 18785
= 25049 8
refl 25048
law 25051
subst 25050 549 24708 24803 25052
spec 24991 5 24992
subst 25047 25048 25023 25053 25054
refl 25043
law 25056
subst 25046 25042 25023 25055 25057
+ 25020 1
+ 127 1030
= 25059 25060
+ 549 1
= 25062 19363
all 25063
spec 23 112 2370
spec 25064 442 25065
spec 25061 13 25066
subst 25022 25043 25024 25058 25067
subst 25022 25024 24965 25041 25068
+ 24963 8
+ 25020 18
= 25071 25059
refl 25070
law 25073
subst 25072 8 13 19167 25074
+ 1 18
= 24958 25076
refl 24955
law 25078
subst 25077 1177 24963 24985 25079
subst 24962 25070 25019 25075 25080
subst 24962 25019 24965 25069 25081
subst 24962 24965 24966 25018 25082
subst 24961 113 17 24699 25083
subst 24959 549 127 24689 25084
mp 24956 24957 25085
intro 25086
mp 24954 2370 25087
intro 25088
gen 25089
mp 116 2370 25090
intro 25091
dne 25092
mp 24949 2370 25093
intro 25094
gen 25095
mp 131 2370 25096
intro 25097
dne 25098
intro 25099
intro 25100
gen 25101
gen 25102
gen 25103
gen 25104
mp 145 24944 25105
intro 25106
= 10161 17
spec 23540 8 2370
+ 442 18
= 25110 1
= 25110 13
= 1 16515
subst 25113 10159 112 2370 16644
subst 6009 112 10159 25114 6219
+ 1 24049
+ 16515 5
= 1 25117
= 25117 1
+ 16813 5
= 25120 1
+ 5 14308
spec 32 127 19225
+ 17 549
= 25124 25
spec 12347 1 12348
refl 19374
law 25127
subst 25125 128 14308 25126 25128
+ 16813 1
+ 17 2176
= 25130 25131
spec 18887 127 18888
spec 25132 1 25133
subst 25121 19374 25122 25129 25134
subst 25121 25122 25116 25123 25135
= 25117 13
spec 12347 5 12348
refl 10160
law 25139
subst 25137 10159 24049 25138 25140
subst 25119 24641 25116 25136 25141
subst 25118 10160 25116 25142 25140
+ 127 13
+ 442 18937
= 25145 1
+ 5 16515
= 25147 8
refl 25011
law 25149
subst 25148 10159 24049 25138 25150
all 24991
spec 34 127 2370
spec 25152 1 25153
spec 19365 5 25154
subst 25146 25011 25116 25151 25155
= 25110 2176
refl 10161
law 25158
subst 25157 8 13 19167 25159
subst 25111 25144 25116 25156 25160
subst 25111 25116 10160 25143 25161
subst 25112 10159 112 25115 25162
subst 25111 113 17 24699 25163
mp 25108 25109 25164
intro 25165
mp 23542 2370 25166
intro 25167
gen 25168
mp 116 2370 25169
intro 25170
dne 25171
mp 18466 2370 25172
intro 25173
gen 25174
mp 116 2370 25175
intro 25176
dne 25177
intro 25178
intro 25179
gen 25180
gen 25181
gen 25182
mp 126 25107 25183
intro 25184
spec 106 0 2370
= 8548 1
subst 25187 5 1 2370 8753
mp 12993 25186 25188
intro 25189
intro 25190
gen 25191
gen 25192
mp 111 25185 25193
intro 25194
= 21454 193
spec 100 51 2370
= 1 6
subst 25198 193 309 21470 24438
subst 21458 309 193 25199 21456
mp 25196 25197 25200
intro 25201
gen 25202
mp 103 25195 25203
intro 25204
spec 95 1 2370
spec 3 1 2370
mp 3 25206 25207
intro 25208
gen 25209
mp 98 25205 25210
intro 25211
= 12985 1
spec 90 0 2370
mp 25213 25214 12999
intro 25215
gen 25216
mp 93 25212 25217
intro 25218
* 69 193
* 17 221
= 25220 25221
imp 84 25222
all 25223
* 5 13101
= 1661 25225
ind 84
* 69 0
= 25228 1
* 5 0
* 17 0
= 25231 70
= 1 25230
refl 13101
law 25234
subst 25233 13101 0 13103 25235
refl 25230
law 25237
subst 25232 0 13101 25236 25238
= 1 25231
mul0 5
law 25241
subst 25240 25230 0 25242 25238
subst 3203 25230 25225 25239 25243
mul0 59
law 25245
subst 25229 0 25225 25244 25246
mp 25226 25227 25247
* 426 6
= 25249 1
+ 82 69
* 426 5
+ 25252 426
= 25253 1
+ 83 69
+ 22124 426
= 25256 1
+ 59 5
* 17 25258
+ 69 17
* 112 25260
= 25261 331
= 1 24023
mulS 5 1
law 25264
refl 221
law 25266
subst 25263 221 25258 25265 25267
refl 25259
law 25269
subst 25262 25258 221 25268 25270
= 1 25261
+ 69 1
* 112 25273
+ 22124 331
= 25274 25275
spec 19757 59 19758
spec 25276 5 25277
subst 25272 25259 25255 25278 25270
subst 25257 25259 25221 25271 25279
= 25253 21216
refl 25251
law 25282
subst 25281 82 83 2370 25283
subst 25254 25255 25221 25280 25284
mulS 69 1
law 25286
subst 25250 25251 25221 25285 25287
intro 25288
gen 25289
mp 25224 25248 25290
gen 25291
gen 25292
mp 87 25219 25293
intro 25294
* 5544 5
= 25296 1
* 1 18
* 5 5544
= 25299 1
+ 2687 64
+ 10699 6231
= 25302 1
+ 70 64
+ 148 6231
+ 148 1
= 25305 25306
spec 66 1 2370
spec 65 5 25308
refl 25304
law 25310
subst 25307 64 59 25309 25311
= 25302 24103
spec 65 17 25308
refl 25301
law 25315
subst 25313 2687 70 25314 25316
subst 25303 25304 77 25312 25317
* 5 113
+ 10699 59
= 25319 25320
spec 73 17 19027
spec 25321 5 25322
subst 25300 25301 77 25318 25323
* 5544 1
* 1 5544
= 25325 25326
spec 66 18 2370
spec 25327 1 25328
subst 25297 25298 77 25324 25329
gen 25330
gen 25331
gen 25332
mp 81 25295 25333
intro 25334
* 17 24228
+ 69 220
= 25336 25337
imp 72 25338
all 25339
* 5 12985
+ 59 25230
= 25341 25342
ind 72
* 17 8546
= 25345 1
+ 59 0
+ 69 0
= 25348 25273
refl 25347
law 25350
subst 25349 0 25230 25243 25351
= 1 25348
add0 59
law 25354
subst 25353 25347 59 25355 25351
subst 2349 25347 25342 25352 25356
= 25345 70
refl 25341
law 25359
subst 25358 12985 1 12999 25360
subst 25346 59 25342 25357 25361
mp 25343 25344 25362
* 112 24243
= 25364 1
* 17 9
* 112 24241
= 25367 1
+ 68 17
* 112 18
+ 25370 112
= 25371 1
+ 71 17
+ 426 148
+ 25374 112
= 25375 1
+ 70 17
+ 69 25377
+ 148 112
+ 426 25379
+ 426 1
= 25380 25381
mulS 17 1
law 25383
subst 23943 220 25377 25384 23945
refl 25378
law 25386
subst 25382 25377 220 25385 25387
+ 25374 1
+ 426 25306
= 25389 25390
+ 3136 5
+ 25392 1
+ 3136 8
= 25393 25394
all 25395
spec 23 69 2370
spec 25396 70 25397
spec 25391 17 25398
subst 25376 25378 25337 25388 25399
= 25371 16816
refl 25369
law 25402
subst 25401 68 71 2370 25403
subst 25372 25373 25337 25400 25404
mulS 17 8
law 25406
subst 25368 25369 25337 25405 25407
= 25364 331
refl 25336
law 25410
subst 25409 24228 9 24246 25411
subst 25365 25366 25337 25408 25412
intro 25413
gen 25414
mp 25340 25363 25415
gen 25416
gen 25417
mp 75 25335 25418
intro 25419
= 221 22982
imp 65 25421
all 25422
= 13101 48
ind 65
= 25230 1
* 0 5
= 1 25427
spec 49 1 2370
refl 48
law 25430
subst 25428 48 0 25429 25431
subst 25426 0 48 25432 13103
mp 25424 25425 25433
= 24023 1
= 25260 1
+ 64 5
= 1 15993
spec 62 1 2370
spec 61 5 25439
refl 22982
law 25441
subst 25438 22982 25437 25440 25442
= 25260 42
refl 25258
law 25445
subst 25444 59 64 2370 25446
subst 25436 25437 22982 25443 25447
subst 25435 25258 22982 25448 25265
intro 25449
gen 25450
mp 25423 25434 25451
gen 25452
mp 67 25420 25453
intro 25454
* 6 193
+ 221 193
= 25456 25457
imp 61 25458
all 25459
+ 13101 0
= 23105 25461
ind 61
= 23109 1
+ 25230 0
= 1 25465
add0 13101
law 25467
refl 25461
law 25469
subst 25466 25461 13101 25468 25470
subst 3203 13101 25461 25471 25236
subst 25464 0 25461 25472 23113
mp 25462 25463 25473
* 168 6
= 25475 1
+ 274 168
= 25477 1
+ 60 6
+ 69 5
+ 25480 168
= 25481 1
+ 60 5
s 25483
+ 25480 17
s 25485
= 25486 1
+ 25258 1
s 25488
+ 25260 5
s 25490
= 25491 1
+ 25258 193
+ 25260 6
= 25494 24462
refl 25493
law 25496
subst 25495 25258 221 25268 25497
= 1 25494
addS 25258 1
law 25500
subst 25499 25493 25489 25501 25497
subst 25492 25493 25457 25498 25502
= 25486 193
+ 25480 1
+ 25273 5
= 25505 25506
+ 519 1
+ 25381 5
= 25508 25509
all 25510
spec 29 59 2370
spec 25511 1 25512
spec 25507 5 25513
refl 25484
law 25515
subst 25504 25483 25488 25514 25516
subst 25487 25489 25457 25503 25517
addS 60 5
law 25519
subst 25482 25484 25457 25518 25520
= 25477 24466
subst 25522 58 60 2370 23229
subst 25478 25479 25457 25521 25523
mulS 6 1
law 25525
subst 25476 23227 25457 25524 25526
intro 25527
gen 25528
mp 25460 25474 25529
gen 25530
mp 63 25455 25531
intro 25532
* 51 193
= 25534 193
imp 56 25535
all 25536
* 51 0
= 25538 0
ind 56
mul0 51
law 25541
mp 25539 25540 25542
* 51 6
= 25544 1
+ 55 51
+ 240 51
= 25547 1
+ 55 0
s 25549
+ 240 0
s 25551
= 25552 1
s 55
= 241 193
refl 25554
law 25556
subst 25555 55 1 2370 25557
= 25552 193
add0 55
law 25560
refl 25550
law 25562
subst 25559 25549 55 25561 25563
subst 25553 25554 193 25558 25564
addS 55 0
law 25566
subst 25548 25550 193 25565 25567
mulS 51 1
law 25569
subst 25545 25546 193 25568 25570
intro 25571
gen 25572
mp 25537 25543 25573
mp 57 25533 25574
intro 25575
= 8758 1
+ 13101 1
+ 25230 5
= 25579 1
= 25579 13
refl 25578
law 25582
subst 25581 13101 0 13103 25583
subst 25580 2 1 25207 25584
mulS 1 0
law 25586
subst 25577 25578 1 25585 25587
gen 25588
mp 54 25576 25589
intro 25590
* 0 193
= 25592 0
imp 49 25593
all 25594
* 0 0
= 25596 0
ind 49
mul0 0
law 25599
mp 25597 25598 25600
* 0 6
= 25602 1
+ 48 0
+ 25427 0
= 25605 1
add0 48
law 25607
subst 25606 48 0 2370 25608
mulS 0 1
law 25610
subst 25603 25604 0 25609 25611
intro 25612
gen 25613
mp 25595 25601 25614
mp 50 25591 25615
intro 25616
= 113 25
imp 25618 7476
= 128 8
imp 25620 23956
all 25621
spec 40 17 2370
spec 25622 5 25623
spec 25619 1 25624
= 24515 1
spec 14 5 21455
subst 25626 13 8 25627 2370
subst 5543 42 8 25628 24551
mp 36 25625 25629
intro 25630
gen 25631
gen 25632
gen 25633
mp 47 25617 25634
intro 25635
+ 17 193
= 25637 24228
imp 25638 37
imp 38 25639
all 25640
= 8546 12985
imp 25642 104
ind 38
subst 25187 12985 1 12999 2370
subst 3274 8546 1 25645 24478
intro 25646
mp 25643 25644 25647
= 13075 9
inj 25 8
law 25650
+ 112 6
= 25652 1
subst 25653 24228 9 24246 2370
= 1 25652
addS 17 1
law 25656
refl 25637
law 25658
subst 25655 25637 13075 25657 25659
subst 24513 25637 9 25654 25660
mp 25649 25651 25661
mp 36 2370 25662
intro 25663
intro 25664
gen 25665
mp 25641 25648 25666
gen 25667
gen 25668
mp 41 25636 25669
intro 25670
+ 112 18
= 25672 1
+ 5544 5
= 25674 1
+ 18937 1
+ 17 112
+ 25677 1
= 25678 19618
spec 18887 17 18888
spec 25679 1 25680
= 25674 13
spec 16817 5 16818
refl 19
law 25684
subst 25682 18 18937 25683 25685
subst 25675 25676 31 25681 25686
= 1 25674
+ 5544 1
= 25689 19617
spec 10163 5 10164
spec 25690 1 25691
subst 25688 19 20 25692 25685
subst 25673 19 31 25687 25693
gen 25694
gen 25695
gen 25696
mp 35 25671 25697
intro 25698
+ 17 13
+ 135 17
= 1 25701
spec 10163 1 10164
spec 18886 5 25703
refl 26
law 25705
subst 25702 26 25700 25704 25706
= 25672 113
refl 20
law 25709
subst 25708 8 13 19167 25710
subst 25673 25700 26 25707 25711
subst 25675 20 26 25712 25692
gen 25713
gen 25714
gen 25715
mp 30 25699 25716
intro 25717
+ 18 193
+ 17 24228
= 25719 25720
imp 21 25721
all 25722
+ 8 0
+ 5 12985
= 25724 25725
ind 21
+ 18 0
= 25728 1
= 18 25
= 1 8546
refl 12985
law 25732
subst 25731 12985 1 12999 25733
subst 25730 1 12985 25734 8375
add0 8
law 25736
subst 25729 8 25725 25735 25737
mp 25726 25727 25738
+ 5544 6
= 25740 1
s 19
s 25674
= 25743 1
s 20
s 25672
= 25746 1
+ 17 9
+ 112 24241
= 25749 113
refl 25748
law 25751
subst 25750 9 24228 24249 25752
= 1 25749
addS 17 8
law 25755
subst 25754 25748 25745 25756 25752
subst 25747 25748 25720 25753 25757
= 25743 193
refl 25742
law 25760
subst 25759 19 20 2370 25761
subst 25744 25745 25720 25758 25762
addS 18 1
law 25764
subst 25741 25742 25720 25763 25765
intro 25766
gen 25767
mp 25723 25739 25768
gen 25769
gen 25770
mp 24 25718 25771
intro 25772
= 24228 21401
imp 14 25774
all 25775
= 12985 2
ind 14
= 1 12558
refl 2
law 25780
subst 25779 2 1 25207 25781
subst 12993 1 2 25782 12999
mp 25777 25778 25783
s 13
= 1 21404
spec 11 1 2370
spec 10 5 25787
subst 25786 21401 25785 25788 21472
= 24241 193
refl 9
law 25791
subst 25790 8 13 2370 25792
subst 24242 25785 21401 25789 25793
subst 24474 9 21401 25794 24246
intro 25795
gen 25796
mp 25776 25784 25797
gen 25798
mp 16 25773 25799
intro 25800
+ 6 193
s 24228
= 25802 25803
imp 10 25804
all 25805
+ 193 0
= 25807 21459
ind 10
+ 6 0
= 25810 1
subst 24416 1 12985 25734 24438
add0 193
law 25813
subst 25811 193 21459 25812 25814
mp 25808 25809 25815
+ 168 6
= 25817 1
s 7
s 21407
= 25820 1
s 9
s 24241
= 25823 193
refl 25822
law 25825
subst 25824 9 24228 24249 25826
= 25820 193
refl 25819
law 25829
subst 25828 7 9 2370 25830
subst 25821 25822 25803 25827 25831
addS 6 1
law 25833
subst 25818 25819 25803 25832 25834
intro 25835
gen 25836
mp 25806 25816 25837
gen 25838
mp 12 25801 25839
intro 25840
+ 0 193
= 25842 193
imp 3 25843
all 25844
+ 0 0
= 25846 0
ind 3
mp 25847 25848 8449
+ 0 6
= 25850 1
s 2
s 12558
= 25853 193
refl 25852
law 25855
subst 25854 2 1 2370 25856
addS 0 1
law 25858
subst 25851 25852 193 25857 25859
intro 25860
gen 25861
mp 25845 25849 25862
mp 4 25841 25863"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((∀ n8 : Nat, (((n0 + n8) = n2) → False)) → False) → ((n0 + n3) = n2)) → ((((∀ n8 : Nat, (((n2 + n8) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n8 : Nat, (((n0 + n8) = n1) → False)) → False) → ((n0 + n4) = n1)) → ((((∀ n8 : Nat, (((n1 + n8) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n4) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n3) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n5 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n0) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n0 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n0 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n1) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n1 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n1 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n1) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n5 * n6) = n7))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, ((n0 + n8) = n2)) → ((n0 + n3) = n2)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n0)) → (n3 = 0))) → ((((∃ n8 : Nat, ((n0 + n8) = n1)) → ((n0 + n4) = n1)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n0)) → (n4 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ n3) + n10) = n4)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n3) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n5 = (n8 * n9)))))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n0)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n0 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n0 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n6 = (n8 * n9)))))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n1)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n1 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n1 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n1)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n1) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n1) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n7 = (n8 * n9)))))) → ((n5 * n6) = n7))))))))))))))) :=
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
