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
= 24 1
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
* 23 5
s 48
+ 49 3
s 23
* 51 31
s 52
= 50 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 48
= 38 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
imp 47 66
imp 28 67
all 68
all 69
s 38
+ 71 3
* 2 5
s 73
= 72 74
imp 75 9
all 76
imp 77 9
* 3 74
+ 79 38
= 13 80
imp 81 9
all 82
imp 83 9
imp 84 9
imp 78 85
imp 86 9
imp 87 9
imp 70 88
imp 89 9
imp 90 9
imp 22 91
imp 92 9
imp 93 9
all 94
imp 95 9
imp 96 9
all 97
imp 98 9
= 72 1
imp 100 9
all 101
imp 102 9
= 3 0
imp 103 104
+ 1 3
= 106 38
imp 107 9
all 108
imp 109 9
+ 1 31
v n7
= 111 112
v n12
= 24 114
imp 115 9
all 116
imp 117 9
imp 118 67
all 119
all 120
v n5
s 122
+ 123 3
v n10
s 125
* 126 5
s 127
= 124 128
imp 129 9
all 130
imp 131 9
* 3 128
+ 133 122
= 13 134
imp 135 9
all 136
imp 137 9
imp 138 9
imp 132 139
imp 140 9
imp 141 9
imp 121 142
imp 143 9
imp 144 9
imp 22 145
imp 146 9
imp 147 9
all 148
imp 149 9
imp 150 9
all 151
imp 152 9
v n8
= 24 154
imp 155 9
all 156
imp 157 9
imp 158 67
all 159
all 160
s 31
+ 162 3
v n6
s 164
* 165 5
s 166
= 163 167
imp 168 9
all 169
imp 170 9
* 3 167
+ 172 31
= 13 173
imp 174 9
all 175
imp 176 9
imp 177 9
imp 171 178
imp 179 9
imp 180 9
imp 161 181
imp 182 9
imp 183 9
imp 22 184
imp 185 9
imp 186 9
all 187
imp 188 9
imp 189 9
all 190
imp 191 9
* 5 3
* 193 38
= 194 13
imp 195 9
imp 192 196
imp 197 9
imp 198 9
imp 99 199
imp 200 9
imp 201 9
imp 153 202
imp 203 9
imp 204 9
imp 113 205
imp 206 9
imp 207 9
all 208
imp 209 9
imp 210 9
all 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
all 217
imp 218 9
imp 110 219
imp 220 9
imp 105 221
imp 222 9
= 13 193
imp 224 9
imp 223 225
imp 226 9
imp 227 9
imp 99 228
imp 229 9
imp 230 9
all 231
imp 232 9
imp 233 9
all 234
imp 235 9
= 3 5
imp 236 237
all 238
all 239"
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
imp 1470 89
= 239 1121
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
imp 372 1487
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
= 128 240
imp 1501 89
all 1502
imp 1503 89
+ 494 112
= 1505 902
= 169 1047
imp 1507 89
all 1508
imp 1509 89
imp 1510 396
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
+ 1521 240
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
imp 372 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
= 239 1323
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
imp 372 1557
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
= 169 51
imp 1599 89
all 1600
imp 1601 89
imp 1602 396
all 1603
all 1604
* 356 5
s 1606
= 357 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 51
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 89
imp 1605 1621
imp 1622 89
imp 1623 89
imp 372 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
= 0 0
imp 186 1633
+ 127 112
= 1635 240
= 1046 1224
imp 1637 89
all 1638
imp 1639 89
+ 1229 240
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 1648 89
imp 1221 1649
imp 1650 89
imp 1651 89
imp 372 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
= 169 935
imp 1661 89
all 1662
imp 1663 89
imp 1664 396
all 1665
all 1666
* 1022 5
s 1668
= 239 1669
imp 1670 89
all 1671
imp 1672 89
* 1 1669
+ 1674 127
= 17 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1673 1680
imp 1681 89
imp 1682 89
imp 1667 1683
imp 1684 89
imp 1685 89
imp 372 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
* 59 0
= 1695 17
imp 1696 89
imp 1146 1697
imp 1698 89
imp 1699 89
imp 1694 1700
imp 1701 89
imp 1702 89
imp 1660 1703
imp 1704 89
imp 1705 89
imp 1636 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 204 1720
imp 1721 89
imp 1634 1722
imp 1723 89
imp 186 1724
all 1725
all 1726
imp 1251 1176
imp 1146 1728
imp 1249 1729
imp 1214 1730
imp 1178 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1737
all 1738
+ 261 17
= 1740 127
imp 1499 1306
imp 1565 1378
imp 1743 89
imp 1744 89
imp 1541 1745
imp 1746 89
imp 1747 89
imp 1506 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1504 1762
imp 1763 89
imp 1742 1764
imp 1765 89
= 1046 238
imp 1767 89
all 1768
imp 1769 89
imp 1770 191
= 239 240
imp 1772 89
all 1773
imp 1774 89
+ 1022 112
= 1776 902
= 169 1085
imp 1778 89
all 1779
imp 1780 89
imp 1781 396
all 1782
all 1783
s 1321
* 1785 5
s 1786
= 239 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 127
= 17 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1784 1801
imp 1802 89
imp 1803 89
imp 372 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 1272
imp 1813 89
imp 1814 89
imp 1541 1815
imp 1816 89
imp 1817 89
imp 1777 1818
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
imp 1775 1832
imp 1833 89
imp 1771 1834
imp 1835 89
s 241
+ 1837 1
= 1838 238
imp 1839 89
all 1840
imp 1841 89
imp 1842 216
= 1776 1222
= 169 1048
imp 1845 89
all 1846
imp 1847 89
imp 1848 396
all 1849
all 1850
s 1514
* 1852 5
s 1853
= 1046 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 240
= 17 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
imp 1867 89
imp 1851 1868
imp 1869 89
imp 1870 89
imp 372 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
+ 240 127
* 59 1880
= 1881 17
imp 1882 89
imp 1146 1883
imp 1884 89
imp 1885 89
imp 1812 1886
imp 1887 89
imp 1888 89
imp 1879 1889
imp 1890 89
imp 1891 89
imp 1844 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 245 1906
imp 1907 89
imp 1843 1908
imp 1909 89
imp 1836 1910
imp 1766 1911
imp 1741 1912
all 1913
all 1914
all 1915
all 1916
all 1917
= 51 0
imp 180 1919
= 1635 127
= 1046 1669
imp 1922 89
all 1923
imp 1924 89
+ 1674 240
= 17 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 1933 89
imp 1667 1934
imp 1935 89
imp 1936 89
imp 372 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
* 59 51
= 1946 17
imp 1947 89
imp 1146 1948
imp 1949 89
imp 1950 89
imp 1694 1951
imp 1952 89
imp 1953 89
imp 1945 1954
imp 1955 89
imp 1956 89
imp 1921 1957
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
imp 1968 89
all 1969
imp 1970 89
imp 92 1971
imp 1972 89
imp 1920 1973
imp 1974 89
all 1975
= 239 261
imp 1977 89
all 1978
imp 1979 89
imp 1980 191
= 400 127
imp 1982 89
all 1983
imp 1984 89
+ 458 112
= 1986 494
= 169 1514
imp 1988 89
all 1989
imp 1990 89
imp 1991 396
all 1992
all 1993
s 1187
* 1995 5
s 1996
= 239 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 127
= 17 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 2010 89
imp 1994 2011
imp 2012 89
imp 2013 89
imp 372 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 1272
imp 2023 89
imp 2024 89
imp 1348 2025
imp 2026 89
imp 2027 89
imp 1987 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1985 2042
imp 2043 89
imp 1981 2044
imp 2045 89
+ 466 1
= 2047 261
imp 2048 89
all 2049
imp 2050 89
imp 2051 216
= 400 238
imp 2053 89
all 2054
imp 2055 89
= 1986 1022
= 1046 1787
imp 2058 89
all 2059
imp 2060 89
+ 1792 240
= 17 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2061 2067
imp 2068 89
imp 2069 89
imp 1784 2070
imp 2071 89
imp 2072 89
imp 372 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2022 1886
imp 2082 89
imp 2083 89
imp 2081 2084
imp 2085 89
imp 2086 89
imp 2057 2087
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
imp 2056 2101
imp 2102 89
imp 2052 2103
imp 2104 89
imp 2046 2105
imp 1402 2106
all 2107
all 2108
all 2109
all 2110
= 7 0
imp 2112 89
all 2113
imp 2114 89
imp 2115 1919
+ 0 112
= 2117 127
= 239 359
imp 2119 89
all 2120
imp 2121 89
+ 364 127
= 17 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 2130 89
imp 399 2131
imp 2132 89
imp 2133 89
imp 372 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 1951
imp 2143 89
imp 2144 89
imp 1945 2145
imp 2146 89
imp 2147 89
imp 2118 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 97 2162
imp 2163 89
imp 2116 2164
imp 2165 89
all 2166
= 7 51
imp 2168 89
all 2169
imp 2170 89
imp 2171 191
+ 51 112
= 2173 127
= 239 1607
imp 2175 89
all 2176
imp 2177 89
+ 1612 127
= 17 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2178 2184
imp 2185 89
imp 2186 89
imp 1605 2187
imp 2188 89
imp 2189 89
imp 372 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 1272
imp 2199 89
imp 2200 89
imp 1945 2201
imp 2202 89
imp 2203 89
imp 2174 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 592 2218
imp 2219 89
imp 2172 2220
imp 2221 89
all 2222
hyp
spec 56 5 2224
imp 1602 1306
= 2173 240
imp 2198 1378
imp 2228 89
imp 2229 89
imp 1660 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 588 2247
imp 2248 89
imp 2226 2249
imp 2250 89
= 239 51
imp 2252 89
all 2253
imp 2254 89
imp 2255 191
= 2173 494
imp 1348 2201
imp 2258 89
imp 2259 89
imp 2257 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 668 2274
imp 2275 89
imp 2256 2276
imp 2277 89
imp 1590 89
imp 2278 2279
imp 2280 89
imp 2281 89
imp 2198 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
= 1046 51
imp 2291 89
all 2292
imp 2293 89
imp 2294 191
= 428 240
imp 2296 89
all 2297
imp 2298 89
= 2173 902
imp 1541 2201
imp 2301 89
imp 2302 89
imp 2300 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2299 2317
imp 2318 89
imp 2295 2319
imp 2320 89
= 112 59
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2325 89
imp 2198 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
= 400 51
imp 2335 89
all 2336
imp 2337 89
imp 2338 191
= 2173 457
imp 1214 2201
imp 2341 89
imp 2342 89
imp 2340 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 782 2357
imp 2358 89
imp 2339 2359
imp 2360 89
= 5 55
imp 2361 2362
imp 1632 2363
imp 2334 2364
+ 458 1
= 2366 51
imp 2367 89
all 2368
imp 2369 89
imp 2370 191
= 428 457
imp 2372 89
all 2373
imp 2374 89
= 2173 935
= 1046 1087
imp 2377 89
all 2378
imp 2379 89
+ 1092 240
= 17 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
imp 2388 89
imp 1083 2389
imp 2390 89
imp 2391 89
imp 372 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 2201
imp 2401 89
imp 2402 89
imp 2376 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2375 2417
imp 2418 89
imp 2371 2419
imp 2420 89
imp 2421 1460
imp 2422 89
imp 2423 89
imp 2198 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2278 1590
imp 2198 2433
imp 2432 2434
all 2435
= 1023 51
imp 2437 89
all 2438
imp 2439 89
imp 2440 191
= 428 494
imp 2442 89
all 2443
imp 2444 89
= 2173 1036
imp 1075 2201
imp 2447 89
imp 2448 89
imp 2446 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2445 2463
imp 2464 89
imp 2441 2465
imp 2466 89
imp 2467 1460
imp 2468 89
imp 2469 89
imp 2198 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2321 1590
imp 2198 2479
imp 2478 2480
all 2481
all 2482
+ 1222 1
= 2484 457
imp 2485 89
all 2486
imp 2487 89
imp 2488 191
= 1030 902
imp 2490 89
all 2491
imp 2492 89
= 1035 1179
v n16
= 169 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 396
all 2500
all 2501
s 1076
* 2503 5
s 2504
= 1046 2505
imp 2506 89
all 2507
imp 2508 89
* 1 2505
+ 2510 240
= 17 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2509 2516
imp 2517 89
imp 2518 89
imp 2502 2519
imp 2520 89
imp 2521 89
imp 372 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 1437
imp 2531 89
imp 2532 89
imp 2494 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2493 2547
imp 2548 89
imp 2489 2549
imp 2550 89
imp 2551 1460
imp 2552 89
imp 2553 89
imp 1249 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
= 2366 127
imp 2563 89
all 2564
imp 2565 89
imp 2566 191
= 128 457
imp 2568 89
all 2569
imp 2570 89
= 1505 935
imp 2400 1568
imp 2573 89
imp 2574 89
imp 2572 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2571 2589
imp 2590 89
imp 2567 2591
imp 2592 89
imp 2593 1590
imp 1495 2594
imp 2562 2595
all 2596
all 2597
all 2598
spec 1597 5 2224
spec 2599 51 2600
spec 2483 1 2601
spec 2436 51 2602
spec 2365 5 2603
mp 2290 2604 2224
mp 1632 2605 2224
spec 2222 5 2224
mp 2251 2606 2607
subst 104 358 5 2225 2608
intro 2609
gen 2610
gen 2611
intro 2612
s 6
+ 2614 1
= 2615 51
imp 2616 89
all 2617
imp 2618 89
= 193 0
imp 2619 2620
= 2173 238
= 169 1187
imp 2623 89
all 2624
imp 2625 89
imp 2626 396
all 2627
all 2628
s 1022
* 2630 5
s 2631
= 1046 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 240
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
imp 2645 89
imp 2629 2646
imp 2647 89
imp 2648 89
imp 372 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
* 59 238
= 2658 17
imp 2659 89
imp 1146 2660
imp 2661 89
imp 2662 89
imp 2198 2663
imp 2664 89
imp 2665 89
imp 2657 2666
imp 2667 89
imp 2668 89
imp 2622 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 432 2683
imp 2684 89
imp 2621 2685
imp 2686 89
imp 2222 2687
all 2688
= 428 51
imp 2690 89
all 2691
imp 2692 89
imp 2693 1633
= 428 0
imp 2695 89
all 2696
imp 2697 89
= 2173 0
= 1046 359
imp 2700 89
all 2701
imp 2702 89
+ 364 240
= 17 2704
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
imp 2703 2709
imp 2710 89
imp 2711 89
imp 399 2712
imp 2713 89
imp 2714 89
imp 372 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2198 1700
imp 2724 89
imp 2725 89
imp 2723 2726
imp 2727 89
imp 2728 89
imp 2699 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2698 2743
imp 2744 89
imp 2694 2745
imp 2746 89
ind 2222
imp 592 1633
imp 216 89
all 2750
imp 2751 89
= 1635 0
imp 2723 1703
imp 2754 89
imp 2755 89
imp 2753 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2752 2770
imp 2771 89
imp 2749 2772
imp 2773 89
imp 592 2774
spec 1726 0 2224
spec 2775 51 2776
spec 92 51 2224
mp 2693 2777 2778
mp 2747 2748 2779
+ 380 1
= 2781 51
imp 2782 89
all 2783
imp 2784 89
imp 2785 191
= 428 168
imp 2787 89
all 2788
imp 2789 89
= 2173 241
= 169 1321
imp 2792 89
all 2793
imp 2794 89
imp 2795 396
all 2796
all 2797
s 1222
* 2799 5
s 2800
= 1046 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 240
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 2798 2815
imp 2816 89
imp 2817 89
imp 372 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 2201
imp 2827 89
imp 2828 89
imp 2791 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2790 2843
imp 2844 89
imp 2786 2845
imp 2846 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2224
spec 14 51 2851
+ 5 51
= 1 2853
= 2853 1
+ 1 0
s 2856
+ 5 0
s 2858
= 2859 193
add0 1
law 2861
refl 2857
law 2863
subst 2860 2856 1 2862 2864
addS 1 0
law 2866
subst 2855 2857 193 2865 2867
refl 2850
law 2869
subst 2854 2850 193 2868 2870
subst 2849 2850 428 2852 2871
refl 193
law 2873
subst 2848 193 428 2872 2874
imp 376 1919
= 2 17
imp 2877 89
all 2878
imp 2879 89
= 2117 240
imp 1660 2145
imp 2882 89
imp 2883 89
imp 2881 2884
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
imp 2895 89
all 2896
imp 2897 89
imp 2880 2898
imp 2899 89
imp 2876 2900
imp 2901 89
imp 1602 191
imp 1660 2201
imp 2904 89
imp 2905 89
imp 2227 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 588 2920
imp 2921 89
imp 2903 2922
imp 2923 89
imp 2785 2695
+ 51 127
* 59 2926
= 2927 17
imp 2928 89
imp 1146 2929
imp 2930 89
imp 2931 89
imp 2198 2932
imp 2933 89
imp 2934 89
imp 2826 2935
imp 2936 89
imp 2937 89
imp 2791 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2790 2952
imp 2953 89
imp 2925 2954
imp 2955 89
imp 2924 2956
imp 2902 2957
= 400 0
imp 2959 89
all 2960
imp 2961 89
imp 2962 1306
= 2 112
imp 2964 89
all 2965
imp 2966 89
= 2117 457
imp 2142 1378
imp 2969 89
imp 2970 89
imp 1214 2971
imp 2972 89
imp 2973 89
imp 2968 2974
imp 2975 89
imp 2976 89
all 2977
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
imp 2967 2988
imp 2989 89
imp 2963 2990
imp 2991 89
s 261
+ 2993 1
= 2994 51
imp 2995 89
all 2996
imp 2997 89
imp 2998 216
= 428 261
imp 3000 89
all 3001
imp 3002 89
= 2173 458
= 1046 1997
imp 3005 89
all 3006
imp 3007 89
+ 2002 240
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3008 3014
imp 3015 89
imp 3016 89
imp 1994 3017
imp 3018 89
imp 3019 89
imp 372 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 2198 1886
imp 3029 89
imp 3030 89
imp 3028 3031
imp 3032 89
imp 3033 89
imp 3004 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3003 3048
imp 3049 89
imp 2999 3050
imp 3051 89
imp 2361 3052
imp 2992 3053
all 3054
spec 2110 1 2224
spec 2109 0 3056
spec 3055 51 3057
spec 2958 1 3058
spec 2166 1 2224
mp 2166 3059 3060
mp 2222 3061 2224
subst 2847 428 193 2875 3062
intro 3063
gen 3064
mp 2689 2780 3065
mp 2223 2613 3066
intro 3067
spec 1017 1 2224
* 55 51
= 3070 1
+ 0 5
= 3072 5
+ 0 17
= 3074 17
= 3070 5
imp 2962 1919
imp 1214 2145
imp 3078 89
imp 3079 89
imp 2968 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2967 3094
imp 3095 89
imp 3077 3096
imp 3097 89
imp 3076 3098
imp 528 3099
imp 584 3100
imp 563 3101
imp 3075 3102
= 2117 112
= 1046 1121
imp 3105 89
all 3106
imp 3107 89
+ 1126 240
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 3116 89
imp 1119 3117
imp 3118 89
imp 3119 89
imp 372 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
= 239 0
imp 3129 89
all 3130
imp 3131 89
imp 3132 1919
= 2 127
imp 3134 89
all 3135
imp 3136 89
= 2117 494
imp 1348 2145
imp 3139 89
imp 3140 89
imp 3138 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3137 3155
imp 3156 89
imp 3133 3157
imp 3158 89
imp 1947 3159
imp 1146 3160
imp 2142 3161
imp 3128 3162
imp 3104 3163
all 3164
+ 0 127
= 3166 127
= 400 1669
imp 3168 89
all 3169
imp 3170 89
+ 1674 112
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 89
imp 1667 3180
imp 3181 89
imp 3182 89
imp 372 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
= 1046 0
imp 3192 89
all 3193
imp 3194 89
imp 3195 1919
= 2 240
imp 3197 89
all 3198
imp 3199 89
= 2117 902
imp 1541 2145
imp 3202 89
imp 3203 89
imp 3201 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3200 3218
imp 3219 89
imp 3196 3220
imp 3221 89
imp 1947 3222
imp 3191 3223
imp 2142 3224
imp 1945 3225
imp 3167 3226
all 3227
all 3228
= 2366 0
imp 3230 89
all 3231
imp 3232 89
imp 3233 1919
= 2 457
imp 3235 89
all 3236
imp 3237 89
= 2117 935
imp 2400 2145
imp 3240 89
imp 3241 89
imp 3239 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3238 3256
imp 3257 89
imp 3234 3258
imp 3259 89
imp 1947 3260
imp 1146 3261
imp 2142 3262
imp 1660 3263
imp 2881 3264
all 3265
all 3266
all 3267
= 1023 0
imp 3269 89
all 3270
imp 3271 89
imp 3272 1028
= 2 494
imp 3274 89
all 3275
imp 3276 89
= 2117 1036
imp 2142 1152
imp 3279 89
imp 3280 89
imp 1075 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3277 3298
imp 3299 89
imp 3273 3300
imp 3301 89
imp 1251 3302
imp 1146 3303
imp 2142 3304
imp 1214 3305
imp 2968 3306
all 3307
all 3308
all 3309
all 3310
= 1177 494
imp 2488 1028
imp 2530 1155
imp 3314 89
imp 3315 89
imp 2494 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 2493 3330
imp 3331 89
imp 3313 3332
imp 3333 89
imp 1251 3334
imp 1146 3335
imp 1249 3336
imp 1348 3337
imp 3312 3338
all 3339
all 3340
all 3341
all 3342
all 3343
spec 1738 5 2224
spec 3344 0 3345
spec 3311 51 3346
spec 3268 5 3347
spec 3229 1 3348
spec 3165 51 3349
spec 3103 1 3350
spec 3 5 2224
mp 3073 3351 3352
mp 984 3353 2224
mp 584 3354 2224
mp 984 3355 2224
* 358 51
= 3357 1
spec 53 1 2224
= 3357 52
spec 56 1 2224
refl 3070
law 3362
subst 3360 55 1 3361 3363
subst 3358 52 1 3359 3364
mp 3071 3356 3365
mp 2902 2224 3366
intro 3367
gen 3368
mp 1016 3069 3369
intro 3370
dne 3371
gen 3372
mp 2167 3068 3373
intro 3374
imp 1305 89
= 112 17
imp 3377 89
= 17 112
imp 3379 89
= 112 1
imp 3381 89
= 239 5
imp 3383 89
all 3384
imp 3385 89
imp 3382 3386
imp 848 3387
spec 210 17 2224
spec 3388 112 3389
= 1046 5
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
= 8 240
imp 3396 89
all 3397
imp 3398 89
imp 3395 3399
spec 571 112 2224
spec 3400 17 3401
mp 3376 3402 2224
mp 1311 3390 3403
= 1 112
refl 17
law 3406
subst 3405 17 112 2224 3407
mp 3377 2224 3408
intro 3409
mp 3380 3404 3410
= 18 0
imp 1842 3412
+ 457 240
* 59 3414
= 3415 17
imp 3416 89
imp 1146 3417
imp 3418 89
imp 3419 89
imp 1812 3420
imp 3421 89
imp 3422 89
imp 1879 3423
imp 3424 89
imp 3425 89
imp 1844 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
imp 245 3440
imp 3441 89
imp 3413 3442
imp 3443 89
imp 1770 1306
imp 1812 1378
imp 3446 89
imp 3447 89
imp 1541 3448
imp 3449 89
imp 3450 89
imp 1777 3451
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
imp 1775 3465
imp 3466 89
imp 3445 3467
imp 3468 89
= 17 0
imp 1499 3470
* 59 457
= 3472 17
imp 3473 89
imp 1146 3474
imp 3475 89
imp 3476 89
imp 1565 3477
imp 3478 89
imp 3479 89
imp 1541 3480
imp 3481 89
imp 3482 89
imp 1506 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 1504 3497
imp 3498 89
imp 3471 3499
imp 3500 89
+ 238 5
= 3502 240
= 2366 240
imp 3504 89
all 3505
imp 3506 89
= 112 0
imp 3507 3508
+ 240 1
= 3510 457
imp 3511 89
all 3512
imp 3513 89
+ 902 112
= 3515 935
= 239 1516
imp 3517 89
all 3518
imp 3519 89
+ 1521 127
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3528 89
imp 1513 3529
imp 3530 89
imp 3531 89
imp 372 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
* 59 494
= 3541 17
imp 3542 89
imp 1146 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 89
imp 2400 3549
imp 3550 89
imp 3551 89
imp 3516 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3514 3566
imp 3567 89
imp 3509 3568
imp 3569 89
= 2366 241
imp 3571 89
all 3572
imp 3573 89
imp 3574 191
= 1046 457
imp 3576 89
all 3577
imp 3578 89
+ 1222 112
= 3580 935
= 239 1854
imp 3582 89
all 3583
imp 3584 89
+ 1859 127
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
imp 3593 89
imp 1851 3594
imp 3595 89
imp 3596 89
imp 372 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 1272
imp 3606 89
imp 3607 89
imp 2400 3608
imp 3609 89
imp 3610 89
imp 3581 3611
imp 3612 89
imp 3613 89
all 3614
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
imp 3579 3625
imp 3626 89
imp 3575 3627
imp 3628 89
s 458
+ 3630 1
= 3631 241
imp 3632 89
all 3633
imp 3634 89
= 113 0
imp 3635 3636
= 1046 458
imp 3638 89
all 3639
imp 3640 89
= 3580 1187
= 169 2503
imp 3643 89
all 3644
imp 3645 89
imp 3646 396
all 3647
all 3648
s 1085
* 3650 5
s 3651
= 1046 3652
imp 3653 89
all 3654
imp 3655 89
* 1 3652
+ 3657 240
= 17 3658
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
imp 3656 3663
imp 3664 89
imp 3665 89
imp 3649 3666
imp 3667 89
imp 3668 89
imp 372 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
+ 494 127
* 59 3678
= 3679 17
imp 3680 89
imp 1146 3681
imp 3682 89
imp 3683 89
imp 3605 3684
imp 3685 89
imp 3686 89
imp 3677 3687
imp 3688 89
imp 3689 89
imp 3642 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3641 3704
imp 3705 89
imp 3637 3706
imp 3707 89
imp 3629 3708
imp 3570 3709
imp 3503 3710
+ 241 17
= 3712 457
imp 1027 1306
imp 1112 1378
imp 3715 89
imp 3716 89
imp 1075 3717
imp 3718 89
imp 3719 89
imp 1037 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 1034 3734
imp 3735 89
imp 3714 3736
imp 3737 89
= 1023 458
imp 3739 89
all 3740
imp 3741 89
imp 3742 191
= 2366 494
imp 3744 89
all 3745
imp 3746 89
+ 1187 112
= 3748 1036
= 239 3652
imp 3750 89
all 3751
imp 3752 89
+ 3657 127
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 89
imp 3649 3762
imp 3763 89
imp 3764 89
imp 372 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 1272
imp 3774 89
imp 3775 89
imp 1075 3776
imp 3777 89
imp 3778 89
imp 3749 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3747 3793
imp 3794 89
imp 3743 3795
imp 3796 89
+ 2630 1
= 3798 458
imp 3799 89
all 3800
imp 3801 89
imp 3802 216
= 2366 1022
imp 3804 89
all 3805
imp 3806 89
= 3748 1321
s 1038
= 169 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 396
all 3814
all 3815
s 1048
* 3817 5
s 3818
= 1046 3819
imp 3820 89
all 3821
imp 3822 89
* 1 3819
+ 3824 240
= 17 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 3823 3830
imp 3831 89
imp 3832 89
imp 3816 3833
imp 3834 89
imp 3835 89
imp 372 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3773 1886
imp 3845 89
imp 3846 89
imp 3844 3847
imp 3848 89
imp 3849 89
imp 3808 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3807 3864
imp 3865 89
imp 3803 3866
imp 3867 89
imp 3797 3868
imp 3738 3869
imp 3713 3870
all 3871
+ 458 17
= 3873 494
= 2484 494
imp 3875 89
all 3876
imp 3877 89
imp 3878 1306
+ 494 1
= 3880 902
imp 3881 89
all 3882
imp 3883 89
+ 1036 112
= 3885 1179
= 239 1050
imp 3887 89
all 3888
imp 3889 89
+ 1055 127
= 17 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 3898 89
imp 1045 3899
imp 3900 89
imp 3901 89
imp 372 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 1378
imp 3911 89
imp 3912 89
imp 2530 3913
imp 3914 89
imp 3915 89
imp 3886 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3884 3930
imp 3931 89
imp 3879 3932
imp 3933 89
= 2484 1022
imp 3935 89
all 3936
imp 3937 89
imp 3938 191
= 1023 902
imp 3940 89
all 3941
imp 3942 89
+ 1321 112
= 3944 1179
= 239 3819
imp 3946 89
all 3947
imp 3948 89
+ 3824 127
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
imp 3957 89
imp 3816 3958
imp 3959 89
imp 3960 89
imp 372 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 1272
imp 3970 89
imp 3971 89
imp 2530 3972
imp 3973 89
imp 3974 89
imp 3945 3975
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
imp 3986 89
all 3987
imp 3988 89
imp 3943 3989
imp 3990 89
imp 3939 3991
imp 3992 89
+ 2799 1
= 3994 1022
imp 3995 89
all 3996
imp 3997 89
imp 3998 216
= 1023 1222
imp 4000 89
all 4001
imp 4002 89
= 3944 1514
s 2495
= 169 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 396
all 4010
all 4011
s 2503
* 4013 5
s 4014
= 1046 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 240
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
imp 4028 89
imp 4012 4029
imp 4030 89
imp 4031 89
imp 372 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 3969 1886
imp 4041 89
imp 4042 89
imp 4040 4043
imp 4044 89
imp 4045 89
imp 4004 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4003 4060
imp 4061 89
imp 3999 4062
imp 4063 89
imp 3993 4064
imp 3934 4065
imp 3874 4066
all 4067
all 4068
= 1740 902
+ 1187 1
= 4071 127
imp 4072 89
all 4073
imp 4074 89
imp 4075 1306
= 128 935
imp 4077 89
all 4078
imp 4079 89
= 1505 1084
v n17
= 169 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 396
all 4087
all 4088
* 3809 5
s 4090
= 1046 4091
imp 4092 89
all 4093
imp 4094 89
* 1 4091
+ 4096 240
= 17 4097
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
imp 4095 4102
imp 4103 89
imp 4104 89
imp 4089 4105
imp 4106 89
imp 4107 89
imp 372 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 1745
imp 4117 89
imp 4118 89
imp 4081 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4080 4133
imp 4134 89
imp 4076 4135
imp 4136 89
= 4071 238
imp 4138 89
all 4139
imp 4140 89
imp 4141 191
= 239 935
imp 4143 89
all 4144
imp 4145 89
= 1776 1084
imp 4116 1815
imp 4148 89
imp 4149 89
imp 4147 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4146 4164
imp 4165 89
imp 4142 4166
imp 4167 89
+ 1995 1
= 4169 238
imp 4170 89
all 4171
imp 4172 89
imp 4173 216
= 239 1187
imp 4175 89
all 4176
imp 4177 89
= 1776 1085
s 4082
= 169 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 396
all 4185
all 4186
s 3809
* 4188 5
s 4189
= 1046 4190
imp 4191 89
all 4192
imp 4193 89
* 1 4190
+ 4195 240
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4194 4201
imp 4202 89
imp 4203 89
imp 4187 4204
imp 4205 89
imp 4206 89
imp 372 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 1889
imp 4216 89
imp 4217 89
imp 4179 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4178 4232
imp 4233 89
imp 4174 4234
imp 4235 89
imp 4168 4236
imp 4137 4237
imp 4070 4238
all 4239
all 4240
all 4241
spec 1917 127 2224
spec 4242 112 4243
spec 4069 1 4244
spec 3872 17 4245
spec 3711 5 4246
mp 1982 4247 2224
mp 3501 4248 2224
mp 3469 4249 2224
mp 3444 2224 4250
intro 4251
gen 4252
mp 1984 3411 4253
intro 4254
dne 4255
mp 2105 2224 4256
intro 4257
imp 1842 191
imp 1879 1815
imp 4260 89
imp 4261 89
imp 1844 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 245 4276
imp 4277 89
imp 4259 4278
imp 4279 89
= 1 18
= 13 51
= 1 17
= 400 112
imp 4284 89
all 4285
imp 4286 89
imp 4287 1919
= 113 112
imp 4289 89
all 4290
imp 4291 89
= 1312 457
imp 1372 1951
imp 4294 89
imp 4295 89
imp 1214 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4292 4313
imp 4314 89
imp 4288 4315
imp 4316 89
imp 4287 1306
imp 1214 1381
imp 4319 89
imp 4320 89
imp 4293 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4292 4335
imp 4336 89
imp 4318 4337
imp 4338 89
= 239 127
imp 4340 89
all 4341
imp 4342 89
imp 4343 3470
= 128 127
imp 4345 89
all 4346
imp 4347 89
= 1505 494
imp 1348 3480
imp 4350 89
imp 4351 89
imp 4349 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4348 4366
imp 4367 89
imp 4344 4368
imp 4369 89
imp 4343 191
imp 1348 1568
imp 4372 89
imp 4373 89
imp 4349 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4348 4388
imp 4389 89
imp 4371 4390
imp 4391 89
= 17 1
imp 4392 4393
imp 4370 4394
= 1046 240
imp 4396 89
all 4397
imp 4398 89
imp 4399 1306
= 3510 240
imp 4401 89
all 4402
imp 4403 89
= 3515 902
imp 3540 1378
imp 4406 89
imp 4407 89
imp 1541 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4404 4425
imp 4426 89
imp 4400 4427
imp 4428 89
imp 4399 191
imp 3540 1272
imp 4431 89
imp 4432 89
imp 1541 4433
imp 4434 89
imp 4435 89
imp 4405 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4404 4450
imp 4451 89
imp 4430 4452
imp 4453 89
imp 4454 104
imp 4429 4455
all 4456
= 2366 112
imp 4458 89
all 4459
imp 4460 89
imp 4461 1306
= 113 457
imp 4463 89
all 4464
imp 4465 89
= 1312 935
imp 2400 1381
imp 4468 89
imp 4469 89
imp 4467 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4466 4484
imp 4485 89
imp 4462 4486
imp 4487 89
imp 4461 191
imp 2400 1406
imp 4490 89
imp 4491 89
imp 4467 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4466 4506
imp 4507 89
imp 4489 4508
imp 4509 89
imp 4510 104
imp 4488 4511
all 4512
all 4513
spec 1432 17 2224
spec 4514 17 4515
spec 4457 5 4516
spec 4395 51 4517
= 7 127
imp 4519 89
all 4520
imp 4521 89
imp 4522 3470
= 1505 127
imp 1945 3480
imp 4525 89
imp 4526 89
imp 4524 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 848 4541
imp 4542 89
imp 4523 4543
imp 4544 89
subst 4545 112 17 2224 2224
mp 4339 4518 4546
spec 1975 17 2224
mp 4317 4547 4548
refl 5
law 4550
subst 4283 5 51 4549 4551
= 1 5
imp 1836 191
imp 1770 4554
= 2366 17
imp 4556 89
all 4557
imp 4558 89
imp 4559 191
= 25 457
imp 4561 89
all 4562
imp 4563 89
= 1177 935
imp 2400 1275
imp 4566 89
imp 4567 89
imp 4565 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4564 4582
imp 4583 89
imp 4560 4584
imp 4585 89
imp 4586 191
imp 4559 4587
all 4588
spec 1300 112 2224
spec 4589 168 4590
spec 4555 1 4591
= 7 238
imp 4593 89
all 4594
imp 4595 89
= 1 127
refl 112
law 4598
subst 4597 112 17 2224 4599
spec 92 168 2224
subst 4596 17 112 4600 4601
mp 1980 4592 4602
mp 2046 4603 2224
refl 1
law 4605
subst 4553 1 0 4604 4606
add0 51
law 4608
subst 2690 0 1 4607 4609
subst 4282 51 5 4552 4610
refl 8
law 4612
subst 4281 8 51 4611 4613
imp 4596 1919
= 1776 127
imp 1812 1951
imp 4617 89
imp 4618 89
imp 1945 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 3386 4636
imp 4637 89
imp 4615 4638
imp 4639 89
= 261 193
refl 168
law 4642
subst 4641 17 112 4600 4643
spec 1975 168 2224
subst 4640 168 261 4644 4645
subst 4280 51 8 4614 4646
mp 2105 2224 4647
intro 4648
mp 3378 4258 4649
intro 4650
dne 4651
mp 2105 2224 4652
intro 4653
= 13 0
imp 1589 191
imp 1499 4656
spec 4589 17 4590
spec 4657 5 4658
mp 1305 4659 2224
mp 1402 4660 2224
subst 4283 5 0 4661 4551
= 2 0
= 113 261
imp 4664 89
all 4665
imp 4666 89
imp 848 3394
imp 1499 4668
= 2366 5
imp 4670 89
all 4671
imp 4672 89
imp 108 4673
imp 4559 4674
all 4675
spec 125 261 2224
spec 4676 17 4677
spec 4669 168 4678
mp 1305 4679 2224
spec 102 17 2224
mp 4667 4680 4681
mp 1980 4592 4682
mp 2046 4683 2224
subst 4553 1 0 4684 4606
add0 0
law 4686
subst 4663 0 1 4685 4687
subst 4655 0 5 4662 4688
subst 4281 8 0 4689 4613
= 1838 5
imp 4691 89
all 4692
imp 4693 89
imp 4694 1633
= 8 241
imp 4696 89
all 4697
imp 4698 89
= 1635 1222
imp 1879 1703
imp 4701 89
imp 4702 89
imp 4700 4703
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
imp 4714 89
all 4715
imp 4716 89
imp 4699 4717
imp 4718 89
imp 4695 4719
imp 4720 89
imp 4694 4721
spec 1726 261 2224
spec 4722 168 4723
= 1838 6
imp 4725 89
all 4726
imp 4727 89
imp 3394 4728
spec 175 261 2224
spec 4729 17 4730
mp 1305 4731 2224
mp 2051 4724 4732
subst 4280 0 8 4690 4733
mp 2105 2224 4734
intro 4735
mp 3376 4654 4736
intro 4737
dne 4738
intro 4739
intro 4740
gen 4741
gen 4742
gen 4743
gen 4744
mp 2111 3375 4745
intro 4746
= 169 17
imp 4748 89
all 4749
imp 4750 89
imp 4751 1919
= 25 17
imp 4753 89
all 4754
imp 4755 89
= 1177 240
imp 1249 1951
imp 4758 89
imp 4759 89
imp 1660 4760
imp 4761 89
imp 4762 89
imp 4757 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4756 4777
imp 4778 89
imp 4752 4779
imp 4780 89
* 52 51
= 4782 1
= 2858 5
+ 17 0
= 4785 17
= 1946 5
imp 4787 4317
imp 424 4788
imp 563 4789
imp 563 4790
imp 4786 4791
+ 112 0
= 4793 112
imp 4343 1919
imp 1565 1951
imp 4796 89
imp 4797 89
imp 1348 4798
imp 4799 89
imp 4800 89
imp 4349 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4348 4815
imp 4816 89
imp 4795 4817
imp 4818 89
imp 1947 4819
imp 424 4820
imp 1495 4821
imp 3128 4822
imp 4794 4823
all 4824
+ 127 0
= 4826 127
imp 4399 1919
imp 3540 1951
imp 4829 89
imp 4830 89
imp 1541 4831
imp 4832 89
imp 4833 89
imp 4405 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4404 4848
imp 4849 89
imp 4828 4850
imp 4851 89
imp 1947 4852
imp 424 4853
imp 1694 4854
imp 1945 4855
imp 4827 4856
all 4857
all 4858
= 2366 457
imp 4860 89
all 4861
imp 4862 89
imp 4863 1919
= 1030 457
imp 4865 89
all 4866
imp 4867 89
= 1035 935
imp 1112 1951
imp 4870 89
imp 4871 89
imp 2400 4872
imp 4873 89
imp 4874 89
imp 4869 4875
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
imp 4886 89
all 4887
imp 4888 89
imp 4868 4889
imp 4890 89
imp 4864 4891
imp 4892 89
imp 1947 4893
imp 1146 4894
imp 1249 4895
imp 1660 4896
imp 4757 4897
all 4898
all 4899
all 4900
= 1023 494
imp 4902 89
all 4903
imp 4904 89
imp 4905 1028
= 3880 494
imp 4907 89
all 4908
imp 4909 89
= 3885 1036
imp 3910 1152
imp 4912 89
imp 4913 89
imp 1075 4914
imp 4915 89
imp 4916 89
imp 4911 4917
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
imp 4928 89
all 4929
imp 4930 89
imp 4910 4931
imp 4932 89
imp 4906 4933
imp 4934 89
imp 1251 4935
imp 1146 4936
imp 1372 4937
imp 1214 4938
imp 4293 4939
all 4940
all 4941
all 4942
all 4943
spec 3344 5 3345
spec 4944 51 4945
spec 4901 0 4946
spec 4859 1 4947
spec 4825 1 4948
spec 4792 51 4949
add0 5
law 4951
mp 4784 4950 4952
mp 984 4953 2224
mp 984 4954 2224
mp 584 4955 2224
* 5 51
* 4957 51
= 4958 1
= 4958 52
refl 4782
law 4961
subst 4960 52 1 3359 4962
subst 4959 52 1 3359 4963
mp 4783 4956 4964
mp 4781 2224 4965
intro 4966
gen 4967
mp 1016 3069 4968
intro 4969
dne 4970
gen 4971
mp 1976 4747 4972
intro 4973
= 400 1224
imp 4975 89
all 4976
imp 4977 89
+ 1229 112
= 17 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4978 4984
imp 4985 89
imp 4986 89
imp 1221 4987
imp 4988 89
imp 4989 89
imp 372 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
spec 1017 127 2224
imp 3635 3412
imp 3605 3420
imp 5003 89
imp 5004 89
imp 3677 5005
imp 5006 89
imp 5007 89
imp 3642 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 3641 5022
imp 5023 89
imp 5002 5024
imp 5025 89
+ 112 17
= 5027 0
imp 3802 5028
+ 494 457
* 59 5030
= 5031 17
imp 5032 89
imp 1146 5033
imp 5034 89
imp 5035 89
imp 3773 5036
imp 5037 89
imp 5038 89
imp 3844 5039
imp 5040 89
imp 5041 89
imp 3808 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 3807 5056
imp 5057 89
imp 5029 5058
imp 5059 89
imp 3998 2753
+ 902 494
* 59 5062
= 5063 17
imp 5064 89
imp 1146 5065
imp 5066 89
imp 5067 89
imp 3969 5068
imp 5069 89
imp 5070 89
imp 4040 5071
imp 5072 89
imp 5073 89
imp 4004 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 4003 5088
imp 5089 89
imp 5061 5090
imp 5091 89
* 241 1
* 1120 5093
* 5094 1635
* 1022 17
= 5095 5096
* 1222 112
s 5098
+ 5099 1
= 5100 2801
imp 5101 89
all 5102
imp 5103 89
+ 2806 5098
= 17 5105
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 5104 5110
imp 5111 89
imp 5112 89
imp 2798 5113
imp 5114 89
imp 5115 89
imp 372 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
* 1187 127
s 5125
+ 5126 1
= 5127 1997
imp 5128 89
all 5129
imp 5130 89
+ 2002 5125
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 1994 5140
imp 5141 89
imp 5142 89
imp 372 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
* 1321 240
s 5152
+ 5153 1
= 5154 1787
imp 5155 89
all 5156
imp 5157 89
+ 1792 5152
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5158 5164
imp 5165 89
imp 5166 89
imp 1784 5167
imp 5168 89
imp 5169 89
imp 372 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
+ 458 241
= 5179 1022
+ 1022 458
= 5181 1222
* 1514 457
s 5183
+ 5184 1
= 5185 1854
imp 5186 89
all 5187
imp 5188 89
+ 1859 5183
= 17 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
imp 5197 89
imp 1851 5198
imp 5199 89
imp 5200 89
imp 372 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
= 400 1997
imp 5210 89
all 5211
imp 5212 89
+ 2002 112
= 17 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5213 5219
imp 5220 89
imp 5221 89
imp 1994 5222
imp 5223 89
imp 5224 89
imp 372 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
* 5096 1
* 5234 1880
= 5235 5098
= 4169 1222
imp 5237 89
all 5238
imp 5239 89
= 1880 0
imp 5240 5241
= 2484 1187
imp 5243 89
all 5244
imp 5245 89
+ 1514 112
= 5247 1085
= 239 4015
imp 5249 89
all 5250
imp 5251 89
+ 4020 127
= 17 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5252 5258
imp 5259 89
imp 5260 89
imp 4012 5261
imp 5262 89
imp 5263 89
imp 372 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
+ 935 902
* 59 5273
= 5274 17
imp 5275 89
imp 1146 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
imp 5281 89
imp 4215 5282
imp 5283 89
imp 5284 89
imp 5248 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5246 5299
imp 5300 89
imp 5242 5301
imp 5302 89
imp 5236 5303
imp 5233 5304
imp 5178 5305
imp 5209 5306
imp 5182 5307
+ 1222 1022
= 5309 1187
* 1085 494
s 5311
+ 5312 1
= 5313 3652
imp 5314 89
all 5315
imp 5316 89
+ 3657 5311
= 17 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
imp 5325 89
imp 3649 5326
imp 5327 89
imp 5328 89
imp 372 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
= 400 1787
imp 5338 89
all 5339
imp 5340 89
+ 1792 112
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 1784 5350
imp 5351 89
imp 5352 89
imp 372 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
= 3415 5125
+ 1785 1
= 5363 1187
imp 5364 89
all 5365
imp 5366 89
= 3414 0
imp 5367 5368
= 4071 1321
imp 5370 89
all 5371
imp 5372 89
+ 1085 112
= 5374 1048
v n18
s 5376
= 169 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 396
all 5382
all 5383
s 4005
* 5385 5
s 5386
= 1046 5387
imp 5388 89
all 5389
imp 5390 89
* 1 5387
+ 5392 240
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5391 5398
imp 5399 89
imp 5400 89
imp 5384 5401
imp 5402 89
imp 5403 89
imp 372 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
= 239 4190
imp 5413 89
all 5414
imp 5415 89
+ 4195 127
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5416 5422
imp 5423 89
imp 5424 89
imp 4187 5425
imp 5426 89
imp 5427 89
imp 372 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
+ 1036 935
* 59 5437
= 5438 17
imp 5439 89
imp 1146 5440
imp 5441 89
imp 5442 89
imp 5436 5443
imp 5444 89
imp 5445 89
imp 5412 5446
imp 5447 89
imp 5448 89
imp 5375 5449
imp 5450 89
imp 5451 89
all 5452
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
imp 5373 5463
imp 5464 89
imp 5369 5465
imp 5466 89
imp 5362 5467
imp 5361 5468
imp 3605 5469
imp 5337 5470
imp 5310 5471
all 5472
+ 1187 1222
= 5474 1321
= 400 1854
imp 5476 89
all 5477
imp 5478 89
+ 1859 112
= 17 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5479 5485
imp 5486 89
imp 5487 89
imp 1851 5488
imp 5489 89
imp 5490 89
imp 372 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
+ 1852 1
= 5500 1321
imp 5501 89
all 5502
imp 5503 89
= 5030 0
imp 5504 5505
+ 1321 1
= 5507 1514
imp 5508 89
all 5509
imp 5510 89
+ 1048 112
= 5512 2503
v n19
s 5514
= 169 5515
imp 5516 89
all 5517
imp 5518 89
imp 5519 396
all 5520
all 5521
s 4180
* 5523 5
s 5524
= 1046 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 240
= 17 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 89
imp 5522 5539
imp 5540 89
imp 5541 89
imp 372 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
= 239 5387
imp 5551 89
all 5552
imp 5553 89
+ 5392 127
= 17 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
imp 5554 5560
imp 5561 89
imp 5562 89
imp 5384 5563
imp 5564 89
imp 5565 89
imp 372 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
+ 1179 1036
* 59 5575
= 5576 17
imp 5577 89
imp 1146 5578
imp 5579 89
imp 5580 89
imp 5574 5581
imp 5582 89
imp 5583 89
imp 5550 5584
imp 5585 89
imp 5586 89
imp 5513 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5511 5601
imp 5602 89
imp 5506 5603
imp 5604 89
imp 5032 5605
imp 5499 5606
imp 3773 5607
imp 3844 5608
imp 5475 5609
all 5610
all 5611
+ 3650 1
= 5613 1514
imp 5614 89
all 5615
imp 5616 89
= 5062 0
imp 5617 5618
+ 1514 1
= 5620 1085
imp 5621 89
all 5622
imp 5623 89
+ 2503 112
= 5625 3809
v n20
s 5627
= 169 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 396
all 5633
all 5634
s 5377
* 5636 5
s 5637
= 1046 5638
imp 5639 89
all 5640
imp 5641 89
* 1 5638
+ 5643 240
= 17 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5642 5649
imp 5650 89
imp 5651 89
imp 5635 5652
imp 5653 89
imp 5654 89
imp 372 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
= 239 5525
imp 5664 89
all 5665
imp 5666 89
+ 5530 127
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 5522 5676
imp 5677 89
imp 5678 89
imp 372 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
+ 1084 1179
* 59 5688
= 5689 17
imp 5690 89
imp 1146 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
imp 5696 89
imp 5663 5697
imp 5698 89
imp 5699 89
imp 5626 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5624 5714
imp 5715 89
imp 5619 5716
imp 5717 89
imp 5064 5718
imp 1146 5719
imp 3969 5720
imp 4040 5721
imp 4004 5722
all 5723
all 5724
all 5725
+ 3817 1
= 5727 1085
imp 5728 89
all 5729
imp 5730 89
imp 5731 1028
+ 1085 1
= 5733 1048
imp 5734 89
all 5735
imp 5736 89
+ 3809 112
= 5738 4005
v n21
s 5740
= 169 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 396
all 5746
all 5747
s 5515
* 5749 5
s 5750
= 1046 5751
imp 5752 89
all 5753
imp 5754 89
* 1 5751
+ 5756 240
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5755 5762
imp 5763 89
imp 5764 89
imp 5748 5765
imp 5766 89
imp 5767 89
imp 372 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
all 5774
imp 5775 89
= 239 5638
imp 5777 89
all 5778
imp 5779 89
+ 5643 127
= 17 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5780 5786
imp 5787 89
imp 5788 89
imp 5635 5789
imp 5790 89
imp 5791 89
imp 372 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 1152
imp 5801 89
imp 5802 89
imp 5776 5803
imp 5804 89
imp 5805 89
imp 5739 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5737 5820
imp 5821 89
imp 5732 5822
imp 5823 89
imp 1251 5824
imp 1146 5825
imp 5272 5826
imp 4215 5827
imp 5248 5828
all 5829
all 5830
all 5831
all 5832
= 1177 1048
+ 4013 1
= 5835 457
imp 5836 89
all 5837
imp 5838 89
imp 5839 1028
= 1030 2503
imp 5841 89
all 5842
imp 5843 89
= 1035 4180
v n22
s 5846
= 169 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 396
all 5852
all 5853
s 5628
* 5855 5
s 5856
= 1046 5857
imp 5858 89
all 5859
imp 5860 89
* 1 5857
+ 5862 240
= 17 5863
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5861 5868
imp 5869 89
imp 5870 89
imp 5854 5871
imp 5872 89
imp 5873 89
imp 372 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 1155
imp 5883 89
imp 5884 89
imp 5845 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5844 5899
imp 5900 89
imp 5840 5901
imp 5902 89
imp 1251 5903
imp 1146 5904
imp 1249 5905
imp 5412 5906
imp 5834 5907
all 5908
all 5909
all 5910
all 5911
all 5912
spec 1738 1022 2224
spec 5913 458 5914
spec 5833 1635 5915
spec 5726 241 5916
spec 5612 5096 5917
spec 5473 1120 5918
spec 5308 5093 5919
= 5181 1
+ 458 240
s 5922
+ 1022 457
s 5924
= 5925 193
refl 5923
law 5927
subst 5926 5922 494 2224 5928
+ 240 457
+ 51 5930
+ 51 5931
= 1 5925
= 5925 1
+ 5931 51
+ 457 494
+ 51 5936
+ 5937 51
= 5938 1
+ 5930 51
+ 51 5940
+ 5936 51
+ 51 5942
= 5943 428
= 5942 1
+ 51 457
+ 240 5946
+ 457 428
+ 51 1030
= 5948 5949
+ 494 8
+ 5 3880
= 5951 5952
all 5953
spec 34 240 2224
spec 5954 51 5955
spec 5950 457 5956
+ 457 51
+ 240 5958
+ 494 51
+ 457 5960
= 5961 1030
+ 1 494
= 3880 5963
spec 15 457 2224
spec 5964 51 5965
refl 5959
law 5967
subst 5962 5958 5946 5966 5968
+ 5936 1
+ 457 3880
= 5970 5971
+ 494 5
+ 5973 1
= 5974 5951
all 5975
spec 23 240 2224
spec 5976 457 5977
spec 5972 51 5978
subst 5945 5959 5947 5969 5979
subst 5945 5947 5931 5957 5980
refl 5941
law 5982
subst 5944 5940 5931 5981 5983
+ 5937 1
+ 51 5970
= 5985 5986
+ 51 5
+ 5988 1
+ 51 8
= 5989 5990
all 5991
spec 23 51 2224
spec 5992 5930 5993
spec 5987 51 5994
subst 5939 5941 5932 5984 5995
s 5931
= 1 5938
+ 5931 0
s 5999
+ 5937 0
s 6001
= 6002 193
add0 5931
law 6004
refl 6000
law 6006
subst 6003 5999 5931 6005 6007
addS 5931 0
law 6009
subst 5939 6000 5997 6008 6010
refl 5935
law 6012
subst 5998 5935 5997 6011 6013
= 5924 1
+ 5946 240
+ 51 494
+ 6017 457
= 6018 1
+ 51 3414
+ 51 5030
= 6021 428
spec 5964 240 5965
refl 6020
law 6024
subst 6022 3414 5930 6023 6025
+ 6017 1
+ 51 3880
= 6027 6028
spec 5992 457 5993
spec 6029 240 6030
subst 6019 6020 5931 6026 6031
+ 1 457
= 5924 6033
= 1022 1
= 1 5960
= 5960 1
+ 457 0
s 6038
+ 494 0
s 6040
= 6041 193
add0 457
law 6043
refl 6039
law 6045
subst 6042 6038 457 6044 6046
addS 457 0
law 6048
subst 6037 6039 458 6047 6049
refl 5958
law 6051
subst 6036 5958 458 6050 6052
subst 6035 5958 5946 5966 6053
refl 5922
law 6055
subst 6034 458 5946 6054 6056
subst 6015 6016 5931 6032 6057
subst 5926 5922 5931 6058 5928
subst 5934 5997 5935 6014 6059
subst 5934 5935 5932 5996 6060
subst 5933 5923 5932 6061 5928
+ 51 240
+ 5946 6063
+ 6017 5946
= 6065 1
+ 457 6063
+ 51 6067
+ 494 5946
+ 51 6069
= 6070 428
= 6069 1
+ 494 428
= 6073 6028
+ 902 8
+ 902 1
+ 5 6076
= 6075 6077
all 6078
spec 34 457 2224
spec 6079 51 6080
spec 6074 240 6081
subst 6072 6020 5931 6026 6082
refl 6068
law 6084
subst 6071 6067 5931 6083 6085
spec 6029 6063 6030
subst 6066 6068 5932 6086 6087
+ 5946 241
+ 6017 458
= 6090 6027
= 458 1
+ 240 51
= 1030 6033
spec 15 240 2224
spec 6094 51 6095
= 1 5958
= 5958 1
+ 240 0
s 6099
= 6039 193
add0 240
law 6102
refl 6100
law 6104
subst 6101 6099 240 6103 6105
addS 240 0
law 6107
subst 6098 6100 241 6106 6108
refl 6093
law 6110
subst 6097 6093 241 6109 6111
subst 6092 6093 6063 6096 6112
refl 6089
law 6114
subst 6091 241 6063 6113 6115
+ 1 458
= 5181 6117
refl 5179
law 6119
subst 6118 458 5946 6054 6120
subst 5921 6089 6064 6116 6121
subst 5921 6064 5932 6088 6122
subst 5921 5932 5923 6062 6123
subst 5921 5923 1022 5929 6124
mp 5180 5920 6125
= 400 1516
imp 6127 89
all 6128
imp 6129 89
+ 1521 112
= 17 6131
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 6130 6136
imp 6137 89
imp 6138 89
imp 1513 6139
imp 6140 89
imp 6141 89
imp 372 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
* 1514 112
s 6151
+ 6152 1
= 6153 1854
imp 6154 89
all 6155
imp 6156 89
+ 1859 6151
= 17 6158
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6157 6163
imp 6164 89
imp 6165 89
imp 1851 6166
imp 6167 89
imp 6168 89
imp 372 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6150 6177
spec 1013 494 2224
spec 6178 17 6179
mp 1348 6180 2224
mp 5178 6126 6181
= 400 1323
imp 6183 89
all 6184
imp 6185 89
+ 1328 112
= 17 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6186 6192
imp 6193 89
imp 6194 89
imp 1320 6195
imp 6196 89
imp 6197 89
imp 372 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
* 1321 112
s 6207
+ 6208 1
= 6209 1787
imp 6210 89
all 6211
imp 6212 89
+ 1792 6207
= 17 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 6221 89
imp 1784 6222
imp 6223 89
imp 6224 89
imp 372 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6206 6233
spec 1013 457 2224
spec 6234 5 6235
mp 1372 6236 2224
mp 5151 6182 6237
= 400 1189
imp 6239 89
all 6240
imp 6241 89
+ 1194 112
= 17 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 89
imp 1186 6251
imp 6252 89
imp 6253 89
imp 372 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
* 1187 112
s 6263
+ 6264 1
= 6265 1997
imp 6266 89
all 6267
imp 6268 89
+ 2002 6263
= 17 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6269 6275
imp 6276 89
imp 6277 89
imp 1994 6278
imp 6279 89
imp 6280 89
imp 372 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6262 6289
spec 1013 240 2224
spec 6290 1 6291
mp 4998 6292 2224
mp 5124 6238 6293
* 5096 1120
* 6295 1880
= 6296 1
* 5 5093
* 6298 127
* 458 6299
* 1120 1
* 6301 112
* 241 6302
+ 6300 6303
* 17 1120
* 6305 240
* 1022 6306
* 5096 5
* 6308 127
* 458 6309
+ 6307 6310
= 6311 1
* 458 17
* 241 17
+ 6313 6314
* 1022 112
* 458 112
+ 6316 6317
* 193 112
= 6318 6319
= 1 902
= 1 5924
subst 6322 5922 494 2224 6056
refl 494
law 6324
subst 6321 494 5922 6323 6325
= 6318 1
* 17 240
* 17 457
+ 6328 6329
+ 17 6330
+ 17 6331
* 5923 17
* 5925 112
= 1 6334
= 6334 1
* 5932 17
+ 51 5937
* 6338 112
= 6339 1
* 51 17
* 5931 17
+ 6341 6342
* 51 112
* 5937 112
+ 6344 6345
= 6346 1
+ 17 6342
+ 112 6345
= 6349 113
= 6345 1
* 5930 17
+ 6341 6352
* 5936 112
+ 6344 6354
= 6355 1
+ 17 6352
+ 112 6354
= 6358 113
= 6354 1
* 240 17
* 457 17
+ 6361 6362
* 457 112
* 494 112
+ 6364 6365
= 6366 1
+ 6328 6362
* 112 457
+ 6369 6365
+ 6369 1
= 6370 6371
* 494 1
* 1 494
= 6373 6374
spec 66 457 2224
spec 6375 17 6376
refl 6368
law 6378
subst 6372 6362 6329 6377 6379
+ 1 6365
= 6366 6381
* 457 1
* 1 457
= 6383 6384
spec 66 240 2224
spec 6385 17 6386
refl 6363
law 6388
subst 6382 6361 6328 6387 6389
subst 6367 6368 6330 6380 6390
* 5936 1
+ 6383 6373
= 6392 6393
* 5973 1
+ 6373 59
= 6395 6396
all 6397
spec 80 240 2224
spec 6398 457 6399
spec 6394 17 6400
subst 6360 6363 6330 6391 6401
refl 6357
law 6403
subst 6359 6352 6330 6402 6404
+ 1 6354
= 6355 6406
spec 56 17 2224
refl 6353
law 6409
subst 6407 6341 17 6408 6410
subst 6356 6357 6331 6405 6411
* 5937 1
+ 55 6392
= 6413 6414
* 5988 1
+ 55 59
= 6416 6417
all 6418
spec 80 51 2224
spec 6419 5930 6420
spec 6415 17 6421
subst 6351 6353 6331 6412 6422
refl 6348
law 6424
subst 6350 6342 6331 6423 6425
+ 1 6345
= 6346 6427
refl 6343
law 6429
subst 6428 6341 17 6408 6430
subst 6347 6348 6332 6426 6431
* 6338 1
+ 55 6413
= 6433 6434
spec 6419 5931 6420
spec 6435 17 6436
subst 6340 6343 6332 6432 6437
* 1 112
= 6334 6439
refl 6333
law 6441
subst 6440 5923 5932 6061 6442
subst 6336 6337 6332 6438 6443
subst 6335 6333 6332 6444 6442
+ 17 6329
+ 17 6328
+ 6446 6447
* 112 494
+ 112 6449
+ 112 6369
+ 6450 6451
= 6452 1
+ 6329 6447
+ 17 6454
+ 6449 6451
+ 112 6456
= 6457 113
= 6456 1
+ 6329 6328
+ 17 6460
+ 6449 6369
+ 112 6462
= 6463 113
+ 6449 1
+ 1 6449
= 6465 6466
spec 15 6329 2224
spec 6467 6328 6468
refl 6461
law 6470
subst 6464 6460 6330 6469 6471
+ 6449 113
+ 112 6465
= 6473 6474
* 127 902
+ 6476 8
+ 6476 1
+ 5 6478
= 6477 6479
all 6480
spec 34 6329 2224
spec 6481 17 6482
spec 6475 6328 6483
subst 6459 6461 6331 6472 6484
refl 6455
law 6486
subst 6458 6454 6331 6485 6487
+ 6450 1
= 6489 6474
+ 127 5
+ 6491 1
+ 127 8
= 6492 6493
all 6494
spec 23 17 2224
spec 6495 6329 6496
spec 6490 6447 6497
subst 6453 6455 6332 6488 6498
+ 6446 6314
+ 6450 6317
= 6501 6489
= 6317 1
* 6063 17
* 5946 112
= 6505 1
+ 6341 6361
+ 6344 6364
= 6508 1
+ 17 6361
+ 112 6364
= 6511 113
refl 6510
law 6513
subst 6512 6361 6328 6387 6514
+ 1 6364
= 6508 6516
refl 6507
law 6518
subst 6517 6341 17 6408 6519
subst 6509 6510 6447 6515 6520
* 5946 1
+ 55 6383
= 6522 6523
spec 6419 240 6420
spec 6524 17 6525
subst 6506 6507 6447 6521 6526
= 6317 6439
refl 6314
law 6529
subst 6528 241 6063 6113 6530
subst 6503 6504 6447 6527 6531
refl 6500
law 6533
subst 6502 6314 6447 6532 6534
+ 1 6317
= 6318 6536
= 6316 1
* 5946 17
* 6017 112
= 6540 1
+ 6341 6362
+ 6344 6365
= 6543 1
+ 17 6362
+ 112 6365
= 6546 113
refl 6545
law 6548
subst 6547 6362 6329 6377 6549
= 6543 6381
refl 6542
law 6552
subst 6551 6341 17 6408 6553
subst 6544 6545 6446 6550 6554
* 6017 1
+ 55 6373
= 6556 6557
spec 6419 457 6420
spec 6558 17 6559
subst 6541 6542 6446 6555 6560
= 6316 6439
refl 6313
law 6563
subst 6562 458 5946 6054 6564
subst 6538 6539 6446 6561 6565
refl 6315
law 6567
subst 6537 6313 6446 6566 6568
subst 6327 6500 6448 6535 6569
subst 6327 6448 6332 6499 6570
subst 6327 6332 6333 6445 6571
subst 6320 5922 494 6326 6572
* 1022 1
+ 6574 6310
= 6575 6318
= 1 6306
+ 457 241
= 6578 494
imp 3878 1028
imp 2530 4914
imp 6581 89
imp 6582 89
imp 3886 6583
imp 6584 89
imp 6585 89
all 6586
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
imp 3884 6597
imp 6598 89
imp 6580 6599
imp 6600 89
= 4071 902
imp 6602 89
all 6603
imp 6604 89
= 240 0
imp 6605 6606
= 6076 935
imp 6608 89
all 6609
imp 6610 89
+ 1179 112
= 6612 1084
= 239 2505
imp 6614 89
all 6615
imp 6616 89
+ 2510 127
= 17 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6617 6623
imp 6624 89
imp 6625 89
imp 2502 6626
imp 6627 89
imp 6628 89
imp 372 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
* 59 935
= 6638 17
imp 6639 89
imp 1146 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 6645 89
imp 4116 6646
imp 6647 89
imp 6648 89
imp 6613 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6611 6663
imp 6664 89
imp 6607 6665
imp 6666 89
+ 494 458
= 6668 902
= 2366 1516
imp 6670 89
all 6671
imp 6672 89
+ 1521 457
= 17 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6673 6679
imp 6680 89
imp 6681 89
imp 1513 6682
imp 6683 89
imp 6684 89
imp 372 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
* 70 240
= 6694 112
imp 5233 6695
imp 1348 6696
imp 6693 6697
imp 6669 6698
imp 6667 6699
= 5507 935
imp 6701 89
all 6702
imp 6703 89
= 457 0
imp 6704 6705
+ 935 1
= 6707 1036
imp 6708 89
all 6709
imp 6710 89
+ 1084 112
= 6712 1047
= 169 5376
imp 6714 89
all 6715
imp 6716 89
imp 6717 396
all 6718
all 6719
* 4005 5
s 6721
= 1046 6722
imp 6723 89
all 6724
imp 6725 89
* 1 6722
+ 6727 240
= 17 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6726 6733
imp 6734 89
imp 6735 89
imp 6720 6736
imp 6737 89
imp 6738 89
imp 372 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
= 239 4091
imp 6748 89
all 6749
imp 6750 89
+ 4096 127
= 17 6752
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 6751 6757
imp 6758 89
imp 6759 89
imp 4089 6760
imp 6761 89
imp 6762 89
imp 372 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
* 59 1036
= 6772 17
imp 6773 89
imp 1146 6774
imp 6775 89
imp 6776 89
imp 6771 6777
imp 6778 89
imp 6779 89
imp 6747 6780
imp 6781 89
imp 6782 89
imp 6713 6783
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
imp 6794 89
all 6795
imp 6796 89
imp 6711 6797
imp 6798 89
imp 6706 6799
imp 6800 89
+ 902 1022
= 6802 935
= 1023 1087
imp 6804 89
all 6805
imp 6806 89
+ 1092 494
= 17 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 6815 89
imp 1083 6816
imp 6817 89
imp 6818 89
imp 372 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
= 3472 127
imp 5361 6828
imp 3540 6829
imp 6827 6830
imp 6803 6831
imp 6801 6832
all 6833
= 5620 1036
imp 6835 89
all 6836
imp 6837 89
= 494 0
imp 6838 6839
+ 1036 1
= 6841 1179
imp 6842 89
all 6843
imp 6844 89
+ 1047 112
= 6846 1076
= 169 5514
imp 6848 89
all 6849
imp 6850 89
imp 6851 396
all 6852
all 6853
* 4180 5
s 6855
= 1046 6856
imp 6857 89
all 6858
imp 6859 89
* 1 6856
+ 6861 240
= 17 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 6869 89
imp 6854 6870
imp 6871 89
imp 6872 89
imp 372 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
= 239 6722
imp 6882 89
all 6883
imp 6884 89
+ 6727 127
= 17 6886
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
imp 6885 6891
imp 6892 89
imp 6893 89
imp 6720 6894
imp 6895 89
imp 6896 89
imp 372 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
* 59 1179
= 6906 17
imp 6907 89
imp 1146 6908
imp 6909 89
imp 6910 89
imp 6905 6911
imp 6912 89
imp 6913 89
imp 6881 6914
imp 6915 89
imp 6916 89
imp 6847 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6845 6931
imp 6932 89
imp 6840 6933
imp 6934 89
+ 935 1222
= 6936 1036
imp 5499 3542
imp 1112 6938
imp 1075 6939
imp 6937 6940
imp 6935 6941
all 6942
all 6943
= 5733 1179
imp 6945 89
all 6946
imp 6947 89
= 902 0
imp 6948 6949
+ 1179 1
= 6951 1084
imp 6952 89
all 6953
imp 6954 89
+ 1076 112
= 6956 1038
= 169 5627
imp 6958 89
all 6959
imp 6960 89
imp 6961 396
all 6962
all 6963
* 5377 5
s 6965
= 1046 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 240
= 17 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
imp 6979 89
imp 6964 6980
imp 6981 89
imp 6982 89
imp 372 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
= 239 6856
imp 6992 89
all 6993
imp 6994 89
+ 6861 127
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6995 7001
imp 7002 89
imp 7003 89
imp 6854 7004
imp 7005 89
imp 7006 89
imp 372 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
* 59 1084
= 7016 17
imp 7017 89
imp 1146 7018
imp 7019 89
imp 7020 89
imp 7015 7021
imp 7022 89
imp 7023 89
imp 6991 7024
imp 7025 89
imp 7026 89
imp 6957 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 6955 7041
imp 7042 89
imp 6950 7043
imp 7044 89
imp 1146 1148
imp 3910 7046
imp 2530 7047
imp 3886 7048
imp 7045 7049
all 7050
all 7051
all 7052
+ 1048 1
= 7054 1084
imp 7055 89
all 7056
imp 7057 89
imp 7058 1028
+ 1084 1
= 7060 1047
imp 7061 89
all 7062
imp 7063 89
+ 1038 112
= 7065 2495
= 169 5740
imp 7067 89
all 7068
imp 7069 89
imp 7070 396
all 7071
all 7072
* 5515 5
s 7074
= 1046 7075
imp 7076 89
all 7077
imp 7078 89
* 1 7075
+ 7080 240
= 17 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
imp 7079 7086
imp 7087 89
imp 7088 89
imp 7073 7089
imp 7090 89
imp 7091 89
imp 372 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
= 239 6966
imp 7101 89
all 7102
imp 7103 89
+ 6971 127
= 17 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7104 7110
imp 7111 89
imp 7112 89
imp 6964 7113
imp 7114 89
imp 7115 89
imp 372 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 1152
imp 7125 89
imp 7126 89
imp 7100 7127
imp 7128 89
imp 7129 89
imp 7066 7130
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
imp 7141 89
all 7142
imp 7143 89
imp 7064 7144
imp 7145 89
imp 7059 7146
imp 7147 89
imp 6637 1252
imp 4116 7149
imp 6613 7150
imp 7148 7151
all 7152
all 7153
all 7154
all 7155
+ 2503 1
= 7157 457
imp 7158 89
all 7159
imp 7160 89
imp 7161 1028
= 1030 1076
imp 7163 89
all 7164
imp 7165 89
= 1035 4082
= 169 5846
imp 7168 89
all 7169
imp 7170 89
imp 7171 396
all 7172
all 7173
* 5628 5
s 7175
= 1046 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 240
= 17 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
imp 7189 89
imp 7174 7190
imp 7191 89
imp 7192 89
imp 372 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 1155
imp 7202 89
imp 7203 89
imp 7167 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7166 7218
imp 7219 89
imp 7162 7220
imp 7221 89
= 1177 1047
imp 6747 1253
imp 7223 7224
imp 7222 7225
all 7226
all 7227
all 7228
all 7229
all 7230
spec 1262 494 2224
spec 7231 457 7232
spec 7156 127 7233
spec 7053 241 7234
spec 6944 17 7235
spec 6834 5 7236
spec 6700 5093 7237
mp 6601 7238 2224
= 6668 1
subst 6322 5922 5931 6058 6056
= 6668 3880
refl 6578
law 7243
subst 7242 241 6063 6113 7244
subst 7240 6067 5931 6083 7245
subst 7240 5931 5922 7241 7246
subst 7240 5922 494 2224 7247
mp 6579 7239 7248
mp 1348 7249 2224
mp 1372 7250 2224
mp 5124 7251 6293
refl 6299
law 7253
subst 6577 6299 17 7252 7254
* 458 1
+ 6316 7256
= 7257 6318
= 1 6309
= 5922 494
imp 3938 3508
imp 3969 3546
imp 7262 89
imp 7263 89
imp 2530 7264
imp 7265 89
imp 7266 89
imp 3945 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 3943 7281
imp 7282 89
imp 7261 7283
imp 7284 89
= 4071 1222
imp 7286 89
all 7287
imp 7288 89
imp 7289 1028
= 2484 935
imp 7291 89
all 7292
imp 7293 89
= 5247 1084
imp 5272 1152
imp 7296 89
imp 7297 89
imp 4116 7298
imp 7299 89
imp 7300 89
imp 7295 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7294 7315
imp 7316 89
imp 7290 7317
imp 7318 89
= 5924 902
* 5234 127
= 7321 112
imp 6262 7322
imp 5178 7323
imp 6693 7324
imp 7320 7325
imp 7319 7326
= 5507 1187
imp 7328 89
all 7329
imp 7330 89
imp 7331 6606
= 4071 1036
imp 7333 89
all 7334
imp 7335 89
= 5374 1047
imp 5436 6643
imp 7338 89
imp 7339 89
imp 6747 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7336 7357
imp 7358 89
imp 7332 7359
imp 7360 89
+ 1222 494
= 7362 935
= 1373 127
imp 6206 7364
imp 3605 7365
imp 6827 7366
imp 7363 7367
imp 7361 7368
all 7369
= 5620 1321
imp 7371 89
all 7372
imp 7373 89
imp 7374 6705
= 5507 1179
imp 7376 89
all 7377
imp 7378 89
= 5512 1076
imp 5574 6777
imp 7381 89
imp 7382 89
imp 6881 7383
imp 7384 89
imp 7385 89
imp 7380 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7379 7400
imp 7401 89
imp 7375 7402
imp 7403 89
+ 1187 902
= 7405 1036
imp 6150 3473
imp 3773 7407
imp 1075 7408
imp 7406 7409
imp 7404 7410
all 7411
all 7412
= 5733 1514
imp 7414 89
all 7415
imp 7416 89
imp 7417 6839
= 5620 1084
imp 7419 89
all 7420
imp 7421 89
= 5625 1038
imp 5687 6911
imp 7424 89
imp 7425 89
imp 6991 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7422 7443
imp 7444 89
imp 7418 7445
imp 7446 89
imp 1146 3542
imp 3969 7448
imp 2530 7449
imp 3945 7450
imp 7447 7451
all 7452
all 7453
all 7454
= 7054 1085
imp 7456 89
all 7457
imp 7458 89
imp 7459 1028
= 5733 1047
imp 7461 89
all 7462
imp 7463 89
= 5738 2495
imp 7100 5803
imp 7466 89
imp 7467 89
imp 7465 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7464 7482
imp 7483 89
imp 7460 7484
imp 7485 89
imp 5272 1252
imp 4116 7487
imp 7295 7488
imp 7486 7489
all 7490
all 7491
all 7492
all 7493
spec 7231 458 7232
spec 7494 112 7495
spec 7455 240 7496
spec 7413 17 7497
spec 7370 1120 7498
spec 7327 1 7499
mp 7285 7500 2224
mp 7260 7501 2224
mp 1348 7502 2224
mp 5151 7503 6237
mp 4998 7504 2224
refl 6302
law 7506
subst 7259 6302 17 7505 7507
subst 7258 17 6302 7508 6568
subst 6576 17 6299 7255 7509
subst 6312 6315 5096 6573 7510
* 5 112
* 1 7512
* 112 240
* 5 7514
* 1 7515
* 240 457
* 112 7517
* 5 7518
* 1 7519
* 5 6369
* 1 7521
* 5 127
* 1 7523
* 127 240
* 5 7525
* 1 7526
* 127 7517
* 5 7528
* 1 7529
* 127 457
* 5 7531
* 1 7532
+ 7530 7533
+ 7527 7534
+ 7524 7535
+ 7522 7536
+ 7520 7537
+ 7516 7538
+ 7513 7539
= 1 6311
+ 7520 7522
+ 7516 7542
+ 7513 7543
+ 7536 7544
* 5 6328
* 17 7517
* 5 7547
* 457 494
* 240 7549
* 17 7550
* 5 7551
* 240 494
* 17 7553
* 5 7554
+ 7552 7555
+ 7548 7556
+ 7546 7557
* 17 127
* 5 7559
* 17 7531
* 5 7561
* 127 7549
* 17 7563
* 5 7564
* 127 494
* 17 7566
* 5 7567
+ 7565 7568
+ 7562 7569
+ 7560 7570
+ 7558 7571
= 7572 1
+ 7522 7535
+ 7520 7574
+ 7516 7575
+ 7513 7576
+ 7524 7577
+ 7568 7557
+ 7565 7579
+ 7562 7580
+ 7560 7581
+ 7546 7582
= 7583 1
+ 7524 7576
+ 7513 7585
+ 7546 7581
+ 7560 7587
+ 7560 1
= 7588 7589
= 7587 1
+ 7524 7575
+ 7516 7592
+ 7546 7580
+ 7562 7594
+ 7562 1
= 7595 7596
= 7594 1
+ 7524 7574
+ 7520 7599
+ 7546 7579
+ 7565 7601
+ 7565 1
= 7602 7603
+ 7568 1
+ 7546 7605
+ 7546 1
+ 7568 7607
= 7606 7608
* 17 6369
+ 7610 8
+ 7610 1
+ 5 7612
= 7611 7613
all 7614
spec 34 7524 2224
spec 7615 7522 7616
spec 7609 7535 7617
refl 7600
law 7619
subst 7604 7599 7537 7618 7620
+ 7546 7603
+ 7565 7607
= 7622 7623
spec 7615 7520 7616
spec 7624 7574 7625
subst 7598 7600 7538 7621 7626
refl 7593
law 7628
subst 7597 7592 7538 7627 7629
+ 7546 7596
+ 7562 7607
= 7631 7632
spec 7615 7516 7616
spec 7633 7575 7634
subst 7591 7593 7539 7630 7635
refl 7586
law 7637
subst 7590 7585 7539 7636 7638
+ 7546 7589
+ 7560 7607
= 7640 7641
spec 7615 7513 7616
spec 7642 7576 7643
subst 7584 7586 7540 7639 7644
+ 7535 7544
+ 7524 7646
+ 7557 7571
+ 7546 7648
= 7649 7607
= 7648 1
+ 7522 7534
+ 7520 7652
+ 7516 7653
+ 7513 7654
+ 7527 7655
+ 7568 7556
+ 7565 7657
+ 7562 7658
+ 7560 7659
+ 7548 7660
= 7661 1
+ 7527 7654
+ 7513 7663
+ 7548 7659
+ 7560 7665
= 7666 7589
= 7665 1
+ 7527 7653
+ 7516 7669
+ 7548 7658
+ 7562 7671
= 7672 7596
= 7671 1
+ 7527 7652
+ 7520 7675
+ 7548 7657
+ 7565 7677
= 7678 7603
+ 7548 7605
+ 7548 1
+ 7568 7681
= 7680 7682
* 112 7549
* 17 7684
+ 7685 8
+ 7685 1
+ 5 7687
= 7686 7688
all 7689
spec 34 7527 2224
spec 7690 7522 7691
spec 7683 7534 7692
refl 7676
law 7694
subst 7679 7675 7574 7693 7695
+ 7548 7603
+ 7565 7681
= 7697 7698
spec 7690 7520 7691
spec 7699 7652 7700
subst 7674 7676 7575 7696 7701
refl 7670
law 7703
subst 7673 7669 7575 7702 7704
+ 7548 7596
+ 7562 7681
= 7706 7707
spec 7690 7516 7691
spec 7708 7653 7709
subst 7668 7670 7576 7705 7710
refl 7664
law 7712
subst 7667 7663 7576 7711 7713
+ 7548 7589
+ 7560 7681
= 7715 7716
spec 7690 7513 7691
spec 7717 7654 7718
subst 7662 7664 7577 7714 7719
+ 7534 7544
+ 7527 7721
+ 7556 7571
+ 7548 7723
= 7724 7681
= 7723 1
+ 7522 7533
+ 7520 7727
+ 7516 7728
+ 7513 7729
+ 7530 7730
+ 7568 7555
+ 7565 7732
+ 7562 7733
+ 7560 7734
+ 7552 7735
= 7736 1
+ 7530 7729
+ 7513 7738
+ 7552 7734
+ 7560 7740
= 7741 7589
= 7740 1
+ 7530 7728
+ 7516 7744
+ 7552 7733
+ 7562 7746
= 7747 7596
= 7746 1
+ 7530 7727
+ 7520 7750
+ 7552 7732
+ 7565 7752
= 7753 7603
+ 7552 7605
+ 7552 1
+ 7568 7756
= 7755 7757
* 494 902
* 457 7759
* 112 7760
* 17 7761
+ 7762 8
+ 7762 1
+ 5 7764
= 7763 7765
all 7766
spec 34 7530 2224
spec 7767 7522 7768
spec 7758 7533 7769
refl 7751
law 7771
subst 7754 7750 7652 7770 7772
+ 7552 7603
+ 7565 7756
= 7774 7775
spec 7767 7520 7768
spec 7776 7727 7777
subst 7749 7751 7653 7773 7778
refl 7745
law 7780
subst 7748 7744 7653 7779 7781
+ 7552 7596
+ 7562 7756
= 7783 7784
spec 7767 7516 7768
spec 7785 7728 7786
subst 7743 7745 7654 7782 7787
refl 7739
law 7789
subst 7742 7738 7654 7788 7790
+ 7552 7589
+ 7560 7756
= 7792 7793
spec 7767 7513 7768
spec 7794 7729 7795
subst 7737 7739 7655 7791 7796
+ 7533 7544
+ 7530 7798
+ 7555 7571
+ 7552 7800
= 7801 7756
= 7800 1
+ 7533 7543
+ 7513 7804
+ 7555 7570
+ 7560 7806
= 7807 7589
= 7806 1
+ 7533 7542
+ 7516 7810
+ 7555 7569
+ 7562 7812
= 7813 7596
= 7812 1
+ 7533 7522
+ 7520 7816
+ 7555 7568
+ 7565 7818
= 7819 7603
+ 7555 1
+ 1 7555
= 7821 7822
spec 15 7533 2224
spec 7823 7522 7824
refl 7817
law 7826
subst 7820 7816 7727 7825 7827
+ 7555 7603
+ 7565 7821
= 7829 7830
* 457 902
* 112 7832
* 17 7833
+ 7834 8
+ 7834 1
+ 5 7836
= 7835 7837
all 7838
spec 34 7533 2224
spec 7839 7520 7840
spec 7831 7522 7841
subst 7815 7817 7728 7828 7842
refl 7811
law 7844
subst 7814 7810 7728 7843 7845
+ 7555 7596
+ 7562 7821
= 7847 7848
spec 7839 7516 7840
spec 7849 7542 7850
subst 7809 7811 7729 7846 7851
refl 7805
law 7853
subst 7808 7804 7729 7852 7854
+ 7555 7589
+ 7560 7821
= 7856 7857
spec 7839 7513 7840
spec 7858 7543 7859
subst 7803 7805 7730 7855 7860
refl 7799
law 7862
subst 7802 7798 7730 7861 7863
+ 7556 1
+ 7552 7821
= 7865 7866
+ 7762 5
+ 7868 1
= 7869 7763
all 7870
spec 23 7530 2224
spec 7871 7533 7872
spec 7867 7544 7873
subst 7726 7799 7731 7864 7874
subst 7726 7731 7655 7797 7875
refl 7722
law 7877
subst 7725 7721 7655 7876 7878
+ 7557 1
+ 7548 7865
= 7880 7881
+ 7685 5
+ 7883 1
= 7884 7686
all 7885
spec 23 7527 2224
spec 7886 7534 7887
spec 7882 7544 7888
subst 7651 7722 7656 7879 7889
subst 7651 7656 7577 7720 7890
refl 7647
law 7892
subst 7650 7646 7577 7891 7893
+ 7558 1
+ 7546 7880
= 7895 7896
+ 7610 5
+ 7898 1
= 7899 7611
all 7900
spec 23 7524 2224
spec 7901 7535 7902
spec 7897 7544 7903
subst 7573 7647 7578 7894 7904
subst 7573 7578 7540 7645 7905
+ 7536 6303
+ 7558 6310
= 7908 7895
= 6310 1
+ 7513 7522
* 6063 7911
+ 7560 7568
* 5946 7913
= 7914 1
+ 7516 7520
+ 7911 7916
+ 7562 7565
+ 7913 7918
= 7919 1
+ 7522 7916
+ 7513 7921
+ 7568 7918
+ 7560 7923
= 7924 7589
= 7923 1
+ 7522 7520
+ 7516 7927
+ 7568 7565
+ 7562 7929
= 7930 7596
+ 1 7568
= 7605 7932
spec 15 7522 2224
spec 7933 7520 7934
refl 7928
law 7936
subst 7931 7927 7542 7935 7937
+ 7568 7596
+ 7562 7605
= 7939 7940
* 240 902
* 112 7942
* 17 7943
+ 7944 8
+ 7944 1
+ 5 7946
= 7945 7947
all 7948
spec 34 7522 2224
spec 7949 7516 7950
spec 7941 7520 7951
subst 7926 7928 7543 7938 7952
refl 7922
law 7954
subst 7925 7921 7543 7953 7955
+ 7913 1
+ 7560 7605
= 7957 7958
* 17 7514
+ 7960 5
+ 7961 1
+ 7960 8
= 7962 7963
all 7964
spec 23 7513 2224
spec 7965 7522 7966
spec 7959 7916 7967
subst 7920 7922 7544 7956 7968
* 51 7911
* 240 7911
+ 7970 7971
* 51 7913
* 457 7913
+ 7973 7974
= 7975 1
+ 7911 7971
+ 7913 7974
= 7978 7957
= 7974 1
* 240 7513
* 240 7522
+ 7981 7982
* 457 7560
* 457 7568
+ 7984 7985
= 7986 1
+ 7516 7982
+ 7562 7985
= 7989 7596
= 7985 1
* 240 7521
* 1 7992
* 457 7567
* 5 7994
= 7995 59
= 7994 1
* 240 6369
* 5 7998
* 457 7566
* 17 8000
= 8001 70
= 8000 1
* 7514 457
* 7531 1
* 127 6383
= 8005 8006
* 240 5
* 8008 1
* 240 59
= 8009 8010
all 8011
spec 86 112 2224
spec 8012 240 8013
spec 8007 457 8014
* 240 112
* 8016 457
* 457 127
* 8018 494
= 8019 6374
spec 6385 112 6386
refl 8017
law 8022
subst 8020 8016 7514 8021 8023
= 1 8019
* 8018 1
* 127 1
* 457 8027
= 8026 8028
* 494 5
* 8030 1
* 494 59
= 8031 8032
all 8033
spec 86 240 2224
spec 8034 112 8035
spec 8029 457 8036
subst 8025 8017 7998 8037 8023
subst 8003 8017 8004 8024 8038
subst 8003 8004 7518 8015 8039
refl 7999
law 8041
subst 8002 7998 7518 8040 8042
* 5 240
* 8044 6369
* 6329 1
* 17 6383
= 8046 8047
* 148 1
* 112 59
= 8049 8050
all 8051
spec 86 5 2224
spec 8052 240 8053
spec 8048 6369 8054
* 8008 6369
* 6362 7566
* 1 7566
= 8057 8058
spec 6385 5 6386
refl 8056
law 8061
subst 8059 8008 8044 8060 8062
= 1 8057
* 6362 1
* 457 70
= 8065 8066
spec 8034 5 8035
spec 8067 6369 8068
subst 8064 8056 7992 8069 8062
subst 7997 8056 8045 8063 8070
subst 7997 8045 7999 8055 8071
subst 7997 7999 7519 8043 8072
refl 7993
law 8074
subst 7996 7992 7519 8073 8075
* 1 240
* 8077 7521
* 5 457
* 8079 1
* 5 6383
= 8080 8081
spec 86 1 2224
spec 85 240 8083
spec 8082 7521 8084
* 240 1
* 8086 7521
* 457 5
* 8088 7567
* 1 7567
= 8089 8090
spec 6385 1 6386
refl 8087
law 8093
subst 8091 8086 8077 8092 8094
= 1 8089
* 8088 1
* 457 59
= 8097 8098
spec 8034 1 8035
spec 8099 7521 8100
subst 8096 8087 7982 8101 8094
subst 7991 8087 8078 8095 8102
subst 7991 8078 7993 8085 8103
subst 7991 7993 7520 8076 8104
refl 7988
law 8106
subst 7990 7982 7520 8105 8107
+ 1 7985
= 7986 8109
= 7984 1
* 240 7512
* 1 8112
* 457 7559
* 5 8114
= 8115 59
= 8114 1
* 5 8016
* 17 8018
= 8119 70
refl 8118
law 8121
subst 8120 8016 7514 8021 8122
* 8044 112
spec 8048 112 8054
* 8008 112
* 6362 127
* 1 127
= 8127 8128
refl 8126
law 8130
subst 8129 8008 8044 8060 8131
= 1 8127
spec 8067 112 8068
subst 8133 8126 8112 8134 8131
subst 8117 8126 8124 8132 8135
subst 8117 8124 8118 8125 8136
subst 8117 8118 7515 8123 8137
refl 8113
law 8139
subst 8116 8112 7515 8138 8140
* 8077 7512
spec 8082 7512 8084
* 8086 7512
* 8088 7559
* 1 7559
= 8145 8146
refl 8144
law 8148
subst 8147 8086 8077 8092 8149
= 1 8145
spec 8099 7512 8100
subst 8151 8144 7981 8152 8149
subst 8111 8144 8142 8150 8153
subst 8111 8142 8113 8143 8154
subst 8111 8113 7516 8141 8155
refl 7983
law 8157
subst 8110 7981 7516 8156 8158
subst 7987 7988 7916 8108 8159
* 457 7589
+ 7984 6383
= 8161 8162
* 494 8
+ 8030 6373
= 8164 8165
all 8166
spec 74 240 2224
spec 8167 7513 8168
spec 8163 7522 8169
subst 7980 7983 7916 8160 8170
refl 7977
law 8172
subst 7979 7971 7916 8171 8173
+ 1 7974
= 7975 8175
= 7973 1
* 51 7513
* 51 7522
+ 8178 8179
* 51 7560
* 51 7568
+ 8181 8182
= 8183 1
+ 7513 8179
+ 7560 8182
= 8186 7589
spec 56 7522 2224
refl 8185
law 8189
subst 8187 8179 7522 8188 8190
+ 1 8182
= 8183 8192
spec 56 7513 2224
refl 8180
law 8195
subst 8193 8178 7513 8194 8196
subst 8184 8185 7911 8191 8197
* 51 7589
+ 8181 55
= 8199 8200
* 51 8
+ 358 55
= 8202 8203
all 8204
spec 74 51 2224
spec 8205 7513 8206
spec 8201 7522 8207
subst 8177 8180 7911 8198 8208
refl 7972
law 8210
subst 8176 7970 7911 8209 8211
subst 7976 7977 7917 8174 8212
spec 6524 7911 6525
subst 7915 7972 7917 8213 8214
subst 7915 7917 7544 7969 8215
* 6063 6302
* 5946 6309
= 8218 6522
= 6309 1
* 1 8079
+ 64 8221
* 8222 112
* 5 17
* 17 494
* 5 8225
+ 8224 8226
* 8227 127
= 8228 1
* 64 112
* 8221 112
+ 8230 8231
* 8224 127
* 8226 127
+ 8233 8234
= 8235 1
+ 7513 8231
+ 7560 8234
= 8238 7589
= 8234 1
* 8079 112
* 1 8241
* 8225 127
* 5 8243
= 8244 59
= 8243 1
* 5 6364
* 494 127
* 17 8248
= 8249 70
spec 6375 112 6376
refl 8247
law 8252
subst 8250 6364 6369 8251 8253
* 8225 1
* 17 6373
= 8255 8256
spec 8052 457 8053
spec 8257 112 8258
subst 8246 8247 7521 8254 8259
refl 8242
law 8261
subst 8245 8241 7521 8260 8262
* 8226 1
* 5 8255
= 8264 8265
spec 85 8079 8083
spec 8266 112 8267
subst 8240 8242 7522 8263 8268
refl 8237
law 8270
subst 8239 8231 7522 8269 8271
+ 1 8234
= 8235 8273
* 8224 1
* 5 70
= 8275 8276
spec 85 5 8083
spec 8277 112 8278
refl 8232
law 8280
subst 8274 8230 7513 8279 8281
subst 8236 8237 7911 8272 8282
* 8227 1
+ 8275 8264
= 8284 8285
* 17 112
+ 8287 5
* 8288 1
* 8287 1
+ 8290 59
= 8289 8291
all 8292
spec 80 64 2224
spec 8293 8221 8294
spec 8286 112 8295
subst 8229 8232 7911 8283 8296
= 6309 8128
= 6308 1
+ 5 8079
* 8300 1
+ 17 8225
* 8302 5
= 8303 1
+ 59 8080
* 8225 5
+ 69 8306
= 8307 1
+ 64 8080
+ 8224 8306
+ 8224 1
= 8310 8311
= 8306 1
* 5 6384
* 5 494
* 17 8315
= 8316 1
* 64 457
spec 8277 457 8278
* 69 494
= 8320 6374
* 1 17
= 70 8322
spec 66 5 2224
spec 8323 1 8324
refl 3472
law 8326
subst 8321 59 64 8325 8327
= 1 8320
spec 8052 1 8053
spec 84 457 8330
subst 8329 3472 8314 8331 8327
subst 8317 3472 8318 8328 8332
subst 8317 8318 8221 8319 8333
* 17 8030
= 8335 70
spec 6375 1 6376
refl 8081
law 8338
subst 8336 6383 6384 8337 8339
spec 8257 1 8258
subst 8313 8081 8314 8340 8341
subst 8313 8314 8221 8334 8342
refl 8309
law 8344
subst 8312 8080 8221 8343 8345
+ 1 8306
= 8307 8347
refl 8305
law 8349
subst 8348 59 64 8325 8350
subst 8308 8309 8222 8346 8351
* 8302 1
+ 70 8255
= 8353 8354
* 135 1
+ 601 59
= 8356 8357
all 8358
spec 80 5 2224
spec 8359 8079 8360
spec 8355 1 8361
subst 8304 8305 8222 8352 8362
= 6308 64
= 5096 1
* 5946 5
* 6017 17
= 8367 1
+ 358 8088
* 494 17
+ 6341 8370
= 8371 1
+ 5 8088
+ 17 8370
= 8374 25
spec 6375 5 6376
refl 8373
law 8377
subst 8375 8088 8079 8376 8378
+ 1 8370
= 8371 8380
refl 8369
law 8382
subst 8381 358 5 2225 8383
subst 8372 8373 8300 8379 8384
spec 6558 5 6559
subst 8368 8369 8300 8385 8386
= 5096 8322
refl 1120
law 8389
subst 8388 458 5946 6054 8390
subst 8365 8366 8300 8387 8391
refl 6301
law 8393
subst 8364 1120 8300 8392 8394
subst 8299 8301 8222 8363 8395
subst 8298 6301 8222 8396 7507
subst 8220 8223 7911 8297 8397
refl 8217
law 8399
subst 8219 6302 7911 8398 8400
* 1 6309
= 6310 8402
refl 6303
law 8404
subst 8403 241 6063 6113 8405
subst 7910 8217 7912 8401 8406
subst 7910 7912 7544 8216 8407
refl 7907
law 8409
subst 7909 6303 7544 8408 8410
+ 1 6310
= 6311 8412
= 6307 1
+ 7524 7527
* 5946 8415
+ 7546 7548
* 6017 8417
= 8418 1
+ 8415 7534
+ 8417 1
+ 7546 7681
= 8421 8422
spec 7901 7527 7902
spec 8423 7534 8424
* 51 8415
* 457 8415
+ 8426 8427
* 51 8417
* 494 8417
+ 8429 8430
= 8431 1
+ 8415 8427
+ 8417 8430
= 8434 8421
= 8430 1
+ 7533 7530
spec 7823 7530 7824
* 457 7524
* 457 7527
+ 8439 8440
* 494 7546
* 494 7548
+ 8442 8443
= 8444 1
+ 7533 8440
+ 7555 8443
= 8447 7821
= 8443 1
* 457 7526
* 1 8450
* 494 7547
* 5 8452
= 8453 59
= 8452 1
* 457 7525
* 5 8456
* 494 7517
* 17 8458
= 8459 70
= 8458 1
* 457 240
* 127 8462
* 494 457
* 240 8464
= 8465 8086
spec 6375 240 6376
refl 8463
law 8468
subst 8466 8462 7517 8467 8469
* 7531 240
* 7553 1
* 240 6373
= 8472 8473
all 8099
spec 86 127 2224
spec 8475 457 8476
spec 8474 240 8477
* 8018 240
* 494 240
* 8480 457
= 8481 6384
spec 6375 127 6376
refl 8479
law 8484
subst 8482 8018 7531 8483 8485
= 1 8481
* 8480 1
* 494 8086
= 8488 8489
* 902 5
* 8491 1
* 902 59
= 8492 8493
all 8494
spec 86 457 2224
spec 8495 127 8496
spec 8490 240 8497
subst 8487 8479 8456 8498 8485
subst 8461 8479 8471 8486 8499
subst 8461 8471 8463 8478 8500
subst 8461 8463 7528 8470 8501
refl 8457
law 8503
subst 8460 8456 7528 8502 8504
* 8079 7525
spec 8257 7525 8258
* 8088 7525
* 8370 7517
* 1 7517
= 8509 8510
refl 8508
law 8512
subst 8511 8088 8079 8376 8513
= 1 8509
* 8370 1
* 494 70
= 8516 8517
spec 8495 5 8496
spec 8518 7525 8519
subst 8515 8508 8450 8520 8513
subst 8455 8508 8506 8514 8521
subst 8455 8506 8457 8507 8522
subst 8455 8457 7529 8505 8523
refl 8451
law 8525
subst 8454 8450 7529 8524 8526
* 6384 7526
* 8315 1
* 5 6373
= 8529 8530
spec 85 457 8083
spec 8531 7526 8532
* 6383 7526
* 8030 7547
* 1 7547
= 8535 8536
refl 8534
law 8538
subst 8537 6383 6384 8337 8539
= 1 8535
spec 8495 1 8496
spec 8033 7526 8542
subst 8541 8534 8440 8543 8539
subst 8449 8534 8528 8540 8544
subst 8449 8528 8451 8533 8545
subst 8449 8451 7530 8527 8546
refl 8446
law 8548
subst 8448 8440 7530 8547 8549
+ 1 8443
= 8444 8551
= 8442 1
* 457 7523
* 1 8554
* 494 6328
* 5 8556
= 8557 59
= 8556 1
* 5 8018
* 17 8480
= 8561 70
refl 8560
law 8563
subst 8562 8018 7531 8483 8564
* 8079 127
spec 8257 127 8258
* 8088 127
* 8370 240
= 8569 8077
refl 8568
law 8571
subst 8570 8088 8079 8376 8572
= 1 8569
spec 8518 127 8519
subst 8574 8568 8554 8575 8572
subst 8559 8568 8566 8573 8576
subst 8559 8566 8560 8567 8577
subst 8559 8560 7532 8565 8578
refl 8555
law 8580
subst 8558 8554 7532 8579 8581
* 6384 7523
spec 8531 7523 8532
* 6383 7523
* 8030 6328
* 1 6328
= 8586 8587
refl 8585
law 8589
subst 8588 6383 6384 8337 8590
= 1 8586
spec 8033 7523 8542
subst 8592 8585 8439 8593 8590
subst 8553 8585 8583 8591 8594
subst 8553 8583 8555 8584 8595
subst 8553 8555 7533 8582 8596
refl 8441
law 8598
subst 8552 8439 7533 8597 8599
subst 8445 8446 8437 8550 8600
* 494 7607
+ 8442 6373
= 8602 8603
* 902 8
* 902 1
+ 8491 8606
= 8605 8607
all 8608
spec 74 457 2224
spec 8609 7524 8610
spec 8604 7527 8611
subst 8436 8441 8437 8601 8612
subst 8436 8437 7534 8438 8613
refl 8433
law 8615
subst 8435 8427 7534 8614 8616
+ 1 8430
= 8431 8618
= 8429 1
* 51 7524
* 51 7527
+ 8621 8622
* 51 7546
* 51 7548
+ 8624 8625
= 8626 1
+ 7524 8622
+ 7546 8625
= 8629 7607
spec 56 7527 2224
refl 8628
law 8632
subst 8630 8622 7527 8631 8633
+ 1 8625
= 8626 8635
spec 56 7524 2224
refl 8623
law 8638
subst 8636 8621 7524 8637 8639
subst 8627 8628 8415 8634 8640
* 51 7607
+ 8624 55
= 8642 8643
spec 8205 7524 8206
spec 8644 7527 8645
subst 8620 8623 8415 8641 8646
refl 8428
law 8648
subst 8619 8426 8415 8647 8649
subst 8432 8433 8420 8617 8650
spec 6558 8415 6559
subst 8419 8428 8420 8651 8652
subst 8419 8420 7536 8425 8653
* 5946 6299
* 6017 6306
= 8656 6556
= 6306 1
* 1 8044
+ 64 8659
* 8660 127
* 5 6329
+ 8224 8662
* 8663 240
= 8664 1
* 64 127
* 8659 127
+ 8666 8667
* 8224 240
* 8662 240
+ 8669 8670
= 8671 1
+ 7524 8667
+ 7546 8670
= 8674 7607
= 8670 1
* 8044 127
* 1 8677
* 6329 240
* 5 8679
= 8680 59
= 8679 1
* 240 127
* 5 8683
* 17 8462
= 8685 70
spec 6385 127 6386
refl 8684
law 8688
subst 8686 8683 7525 8687 8689
spec 8048 127 8054
subst 8682 8684 7526 8690 8691
refl 8678
law 8693
subst 8681 8677 7526 8692 8694
* 8662 1
* 5 8046
= 8696 8697
spec 85 8044 8083
spec 8698 127 8699
subst 8676 8678 7527 8695 8700
refl 8673
law 8702
subst 8675 8667 7527 8701 8703
+ 1 8670
= 8671 8705
spec 8277 127 8278
refl 8668
law 8708
subst 8706 8666 7524 8707 8709
subst 8672 8673 8415 8704 8710
* 8663 1
+ 8275 8696
= 8712 8713
spec 8293 8659 8294
spec 8714 127 8715
subst 8665 8668 8415 8711 8716
= 6306 8077
= 6305 1
+ 1 8077
* 5 8720
* 17 8300
= 8722 1
* 5 8077
+ 59 8724
* 17 8079
+ 69 8726
= 8727 1
+ 64 8724
+ 8224 8726
= 8730 8311
= 8726 1
* 64 240
spec 8277 240 8278
* 69 457
= 8735 6384
refl 1373
law 8737
subst 8736 59 64 8325 8738
= 1 8735
spec 84 240 8330
subst 8740 1373 8724 8741 8738
subst 8732 1373 8733 8739 8742
subst 8732 8733 8659 8734 8743
refl 8729
law 8745
subst 8731 8724 8659 8744 8746
+ 1 8726
= 8727 8748
refl 8725
law 8750
subst 8749 59 64 8325 8751
subst 8728 8729 8660 8747 8752
* 112 8
+ 148 601
= 8754 8755
all 8756
spec 74 5 2224
spec 8757 1 8758
spec 72 8077 8759
subst 8723 8725 8660 8753 8760
= 6305 70
= 1120 1
* 6063 1
= 8366 1
+ 55 8086
= 8369 1
+ 1 8086
= 8373 8
refl 8768
law 8770
subst 8769 8086 8077 8092 8771
+ 1 8088
= 8369 8773
refl 8766
law 8775
subst 8774 55 1 3361 8776
subst 8767 8768 8720 8772 8777
spec 6524 1 6525
subst 8765 8766 8720 8778 8779
= 1120 64
refl 5093
law 8782
subst 8781 241 6063 6113 8783
subst 8763 8764 8720 8780 8784
refl 6298
law 8786
subst 8762 5093 8720 8785 8787
subst 8719 8721 8660 8761 8788
subst 8718 6298 8660 8789 7254
subst 8658 8661 8415 8717 8790
refl 8655
law 8792
subst 8657 6299 8415 8791 8793
* 1 6306
= 6307 8795
refl 6300
law 8797
subst 8796 458 5946 6054 8798
subst 8414 8655 8416 8794 8799
subst 8414 8416 7536 8654 8800
refl 6304
law 8802
subst 8413 6300 7536 8801 8803
subst 6312 7907 7545 8411 8804
subst 6312 7545 7540 7906 8805
subst 7541 6304 7540 8806 8803
* 5 7517
* 1 8808
+ 8809 8221
+ 8659 8810
+ 64 8811
+ 112 127
* 8812 8813
* 17 7549
* 5 8815
+ 8816 8226
+ 8662 8817
+ 8224 8818
+ 127 240
* 8819 8820
= 8821 1
+ 7513 7524
+ 8823 7576
+ 7560 7546
+ 8825 7581
= 8826 1
+ 8825 1
= 8828 7641
spec 7965 7524 7966
spec 8829 7576 8830
subst 8827 7586 7540 7639 8831
* 64 8813
* 8811 8813
+ 8833 8834
* 8224 8820
* 8818 8820
+ 8836 8837
= 8838 1
+ 8823 8834
+ 8825 8837
= 8841 8828
= 8837 1
+ 7516 7527
+ 8844 7653
+ 7562 7548
+ 8846 7658
= 8847 1
+ 8846 1
= 8849 7707
* 112 7553
* 17 8851
+ 8852 5
+ 8853 1
+ 8852 8
= 8854 8855
all 8856
spec 23 7516 2224
spec 8857 7527 8858
spec 8850 7653 8859
subst 8848 7670 7576 7705 8860
* 8659 8813
* 8810 8813
+ 8862 8863
* 8662 8820
* 8817 8820
+ 8865 8866
= 8867 1
+ 8844 8863
+ 8846 8866
= 8870 8849
= 8866 1
+ 7520 7530
+ 8873 7727
+ 7565 7552
+ 8875 7732
= 8876 1
+ 8875 1
= 8878 7775
* 240 7759
* 112 8880
* 17 8881
+ 8882 5
+ 8883 1
+ 8882 8
= 8884 8885
all 8886
spec 23 7520 2224
spec 8887 7530 8888
spec 8879 7727 8889
subst 8877 7751 7653 7773 8890
* 8809 8813
* 8221 8813
+ 8892 8893
* 8816 8820
* 8226 8820
+ 8895 8896
= 8897 1
+ 8873 8893
+ 8875 8896
= 8900 8878
= 8896 1
* 8221 127
+ 8231 8903
* 8226 240
+ 8234 8905
= 8906 1
+ 7522 8903
+ 7568 8905
= 8909 7605
= 8905 1
* 1 8566
* 8225 240
* 5 8913
= 8914 59
= 8913 1
subst 8916 8560 7532 8565 8567
refl 8912
law 8918
subst 8915 8566 7532 8917 8919
spec 8266 127 8267
subst 8911 8912 7533 8920 8921
refl 8908
law 8923
subst 8910 8903 7533 8922 8924
+ 1 8905
= 8906 8926
refl 8904
law 8928
subst 8927 8231 7522 8269 8929
subst 8907 8908 7727 8925 8930
* 8226 128
+ 8234 8264
= 8932 8933
* 112 902
* 17 8935
* 8936 8
* 8936 5
* 8936 1
+ 8938 8939
= 8937 8940
all 8941
spec 74 8221 2224
spec 8942 112 8943
spec 8934 127 8944
subst 8902 8904 7727 8931 8945
refl 8899
law 8947
subst 8901 8893 7727 8946 8948
+ 1 8896
= 8897 8950
= 8895 1
* 8809 112
* 8809 127
+ 8953 8954
* 8816 127
* 8816 240
+ 8956 8957
= 8958 1
+ 7520 8954
+ 7565 8957
= 8961 7603
= 8957 1
* 8808 127
* 1 8964
* 8815 240
* 5 8966
= 8967 59
= 8966 1
* 7517 127
* 5 8970
* 7549 240
* 17 8972
= 8973 70
= 8972 1
* 240 7531
* 457 7553
= 8977 1
* 7525 457
* 7517 1
* 240 6383
= 8980 8981
spec 8475 240 8476
spec 8982 457 8983
* 8683 457
* 8462 494
= 8986 6374
refl 8985
law 8988
subst 8987 8683 7525 8687 8989
= 1 8986
* 8462 1
* 457 8086
= 8992 8993
spec 8034 127 8035
spec 8994 457 8995
subst 8991 8985 8976 8996 8989
subst 8978 8985 8979 8990 8997
subst 8978 8979 7528 8984 8998
* 240 8018
* 457 8480
= 9001 6383
refl 9000
law 9003
subst 9002 8018 7531 8483 9004
* 7549 1
* 457 6373
= 9006 9007
spec 8034 457 8035
spec 9008 127 9009
subst 8975 9000 8976 9005 9010
subst 8975 8976 7528 8999 9011
refl 8971
law 9013
subst 8974 8970 7528 9012 9014
* 8815 1
* 17 9006
= 9016 9017
spec 8052 7517 8053
spec 9018 127 9019
subst 8969 8971 7529 9015 9020
refl 8965
law 9022
subst 8968 8964 7529 9021 9023
* 8816 1
* 5 9016
= 9025 9026
spec 85 8808 8083
spec 9027 127 9028
subst 8963 8965 7530 9024 9029
refl 8960
law 9031
subst 8962 8954 7530 9030 9032
+ 1 8957
= 8958 9034
= 8956 1
* 8808 112
* 1 9037
* 8815 127
* 5 9039
= 9040 59
= 9039 1
* 7517 112
* 5 9043
* 7549 127
* 17 9045
= 9046 70
= 9045 1
* 240 6364
* 457 8248
= 9050 6383
refl 9049
law 9052
subst 9051 6364 6369 8251 9053
spec 9008 112 9009
subst 9048 9049 7998 9054 9055
subst 9048 7998 7518 8040 9056
refl 9044
law 9058
subst 9047 9043 7518 9057 9059
spec 9018 112 9019
subst 9042 9044 7519 9060 9061
refl 9038
law 9063
subst 9041 9037 7519 9062 9064
spec 9027 112 9028
subst 9036 9038 7520 9065 9066
refl 8955
law 9068
subst 9035 8953 7520 9067 9069
subst 8959 8960 8873 9033 9070
* 8816 128
+ 8956 9025
= 9072 9073
* 112 7759
* 17 9075
* 9076 8
* 9076 5
* 9076 1
+ 9078 9079
= 9077 9080
all 9081
spec 74 8809 2224
spec 9082 112 9083
spec 9074 127 9084
subst 8952 8955 8873 9071 9085
refl 8894
law 9087
subst 8951 8892 8873 9086 9088
subst 8898 8899 8874 8949 9089
* 8817 1
+ 9025 8264
= 9091 9092
+ 9076 5
* 9094 1
+ 9079 59
= 9095 9096
all 9097
spec 80 8809 2224
spec 9098 8221 9099
spec 9093 8813 9100
subst 8872 8894 8874 9090 9101
subst 8872 8874 7653 8891 9102
refl 8869
law 9104
subst 8871 8863 7653 9103 9105
+ 1 8866
= 8867 9107
= 8865 1
* 8659 112
+ 9110 8667
* 8662 127
+ 9112 8670
= 9113 1
+ 7516 8667
+ 7562 8670
= 9116 7596
refl 9115
law 9118
subst 9117 8667 7527 8701 9119
= 9113 8705
= 9112 1
* 1 8124
* 6329 127
* 5 9124
= 9125 59
= 9124 1
subst 9127 8118 7515 8123 8125
refl 9123
law 9129
subst 9126 8124 7515 9128 9130
spec 8698 112 8699
subst 9122 9123 7516 9131 9132
refl 9111
law 9134
subst 9121 9110 7516 9133 9135
subst 9114 9115 8844 9120 9136
* 8662 128
+ 9112 8696
= 9138 9139
* 17 6449
* 9141 8
* 9141 5
* 9141 1
+ 9143 9144
= 9142 9145
all 9146
spec 74 8659 2224
spec 9147 112 9148
spec 9140 127 9149
subst 9109 9111 8844 9137 9150
refl 8864
law 9152
subst 9108 8862 8844 9151 9153
subst 8868 8869 8845 9106 9154
* 8818 1
+ 8696 9091
= 9156 9157
+ 9141 5
* 9159 1
+ 9144 59
= 9160 9161
all 9162
spec 80 8659 2224
spec 9163 8810 9164
spec 9158 8813 9165
subst 8843 8864 8845 9155 9166
subst 8843 8845 7576 8861 9167
refl 8840
law 9169
subst 8842 8834 7576 9168 9170
+ 1 8837
= 8838 9172
= 8836 1
+ 8230 8666
+ 8233 8669
= 9176 1
+ 7513 8666
+ 7560 8669
= 9179 7589
refl 9178
law 9181
subst 9180 8666 7524 8707 9182
+ 1 8669
= 9176 9184
refl 9175
law 9186
subst 9185 8230 7513 8279 9187
subst 9177 9178 8823 9183 9188
* 8224 128
+ 8233 8275
= 9190 9191
* 8287 8
* 8287 5
+ 9194 8290
= 9193 9195
all 9196
spec 74 64 2224
spec 9197 112 9198
spec 9192 127 9199
subst 9174 9175 8823 9189 9200
refl 8835
law 9202
subst 9173 8833 8823 9201 9203
subst 8839 8840 8824 9171 9204
* 8819 1
+ 8275 9156
= 9206 9207
spec 8293 8811 8294
spec 9208 8813 9209
subst 8822 8835 8824 9205 9210
subst 8822 8824 7540 8832 9211
* 8812 1635
* 8819 1880
= 9214 9206
+ 1 240
= 3510 9216
spec 15 127 2224
spec 9217 112 9218
refl 9213
law 9220
subst 9215 1635 8813 9219 9221
* 1 1880
= 6296 9223
= 6295 1
* 8300 8720
* 8302 8300
= 9227 1
+ 8660 8810
+ 8663 1
+ 8662 1
+ 8224 9231
= 9230 9232
+ 8288 1
+ 8287 8
= 9234 9235
all 9236
spec 23 64 2224
spec 9237 8659 9238
spec 9233 8810 9239
* 8079 8720
+ 8721 9241
* 8225 8300
+ 8722 9243
= 9244 1
+ 8660 9241
+ 8663 9243
= 9247 9230
= 9243 1
+ 8221 8809
+ 8226 1
+ 1 8226
= 9251 9252
spec 15 8221 2224
spec 9253 8809 9254
* 8079 8077
+ 8080 9256
* 8225 8079
+ 8306 9258
= 9259 1
+ 8221 9256
+ 8226 9258
= 9262 9251
= 9258 1
* 5 8510
* 5 7549
* 17 9266
= 9267 1
* 64 7517
spec 8277 7517 8278
* 59 7517
* 69 7549
* 1 7549
= 9272 9273
refl 9271
law 9275
subst 9274 59 64 8325 9276
= 1 9272
spec 84 7517 8330
subst 9278 9271 9265 9279 9276
subst 9268 9271 9269 9277 9280
subst 9268 9269 8809 9270 9281
* 457 8077
* 5 9283
* 494 8079
* 17 9285
= 9286 70
= 9285 1
* 1 8462
* 5 8464
= 9290 59
refl 9289
law 9292
subst 9291 8462 7517 8467 9293
* 6384 240
spec 8531 240 8532
* 6383 240
* 8030 457
= 9298 6384
refl 9297
law 9300
subst 9299 6383 6384 8337 9301
= 1 9298
spec 8033 240 8542
subst 9303 9297 9283 9304 9301
subst 9288 9297 9295 9302 9305
subst 9288 9295 9289 9296 9306
subst 9288 9289 8510 9294 9307
refl 9284
law 9309
subst 9287 9283 8510 9308 9310
spec 8257 8077 8258
subst 9264 9284 9265 9311 9312
subst 9264 9265 8809 9282 9313
refl 9261
law 9315
subst 9263 9256 8809 9314 9316
+ 1 9258
= 9259 9318
refl 9257
law 9320
subst 9319 8080 8221 8343 9321
subst 9260 9261 9250 9317 9322
* 8225 8
+ 8306 8255
= 9324 9325
* 8935 8
* 8935 5
* 8935 1
+ 9328 9329
= 9327 9330
all 9331
spec 74 8079 2224
spec 9332 1 9333
spec 9326 8077 9334
subst 9249 9257 9250 9323 9335
subst 9249 9250 8810 9255 9336
refl 9246
law 9338
subst 9248 9241 8810 9337 9339
+ 1 9243
= 9244 9341
refl 9242
law 9343
subst 9342 8721 8660 8761 9344
subst 9245 9246 9229 9340 9345
spec 8355 8720 8361
subst 9228 9242 9229 9346 9347
subst 9228 9229 8812 9240 9348
* 8300 5093
* 8302 1120
= 9351 8353
refl 9350
law 9353
subst 9352 5093 8720 8785 9354
* 1 1120
= 6295 9356
refl 5094
law 9358
subst 9357 1120 8300 8392 9359
subst 9225 9350 9226 9355 9360
subst 9225 9226 8812 9349 9361
refl 5095
law 9363
subst 9224 5094 8812 9362 9364
subst 6297 9213 8814 9222 9365
subst 6297 8814 7540 9212 9366
subst 6297 7540 6304 8807 9367
subst 6297 6304 5096 7511 9368
mp 5097 6294 9369
mp 5092 2224 9370
intro 9371
gen 9372
mp 5000 5001 9373
intro 9374
dne 9375
mp 5060 2224 9376
intro 9377
gen 9378
mp 5000 5001 9379
intro 9380
dne 9381
mp 5026 2224 9382
intro 9383
gen 9384
mp 5000 5001 9385
intro 9386
dne 9387
intro 9388
intro 9389
intro 9390
gen 9391
gen 9392
gen 9393
gen 9394
gen 9395
mp 1918 4974 9396
intro 9397
spec 181 457 2224
= 3880 5
imp 9400 89
all 9401
imp 9402 89
= 2484 5
imp 9404 89
all 9405
imp 9406 89
imp 9403 9407
imp 3878 9408
= 4071 17
imp 9410 89
all 9411
imp 9412 89
= 4071 5
imp 9414 89
all 9415
imp 9416 89
imp 108 9417
imp 9413 9418
all 9419
spec 125 458 2224
spec 9420 240 9421
spec 9409 457 9422
mp 1027 9423 2224
spec 1032 112 2224
mp 1178 9425 2224
intro 9426
mp 1034 9424 9427
mp 4905 9399 9428
intro 9429
dne 9430
intro 9431
mp 1029 2224 9432
+ 902 457
= 9434 935
imp 6262 3543
imp 9436 89
imp 9437 89
imp 3540 9438
imp 9439 89
imp 9440 89
imp 2400 9441
imp 9442 89
imp 9443 89
imp 9435 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
spec 1170 112 2224
+ 494 240
= 9457 902
= 1023 1516
imp 9459 89
all 9460
imp 9461 89
+ 1521 494
= 17 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
imp 9462 9468
imp 9469 89
imp 9470 89
imp 1513 9471
imp 9472 89
imp 9473 89
imp 372 9474
imp 9475 89
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 6828 89
imp 4998 9483
imp 9484 89
imp 9485 89
imp 1565 9486
imp 9487 89
imp 9488 89
imp 9482 9489
imp 9490 89
imp 9491 89
imp 9458 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
spec 9453 17 2224
+ 457 127
= 9502 494
= 2366 1323
imp 9504 89
all 9505
imp 9506 89
+ 1328 457
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
imp 9515 89
imp 1320 9516
imp 9517 89
imp 9518 89
imp 372 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 6695 89
imp 3191 9528
imp 9529 89
imp 9530 89
imp 1214 9531
imp 9532 89
imp 9533 89
imp 9527 9534
imp 9535 89
imp 9536 89
imp 9503 9537
imp 9538 89
imp 9539 89
all 9540
imp 9541 89
spec 9498 5 2224
spec 9540 1 2224
mp 1178 2224 2224
mp 1214 2224 2224
mp 1249 2224 2224
mp 1146 2224 2224
mp 1251 9548 2224
intro 9549
mp 1271 9547 9550
intro 9551
mp 1274 9546 9552
intro 9553
mp 1277 9545 9554
intro 9555
mp 1280 9544 9556
intro 9557
mp 9542 9543 9558
intro 9559
mp 9500 9501 9560
intro 9561
mp 9455 9456 9562
intro 9563
intro 9564
mp 1173 9433 9565
intro 9566
intro 9567
intro 9568
intro 9569
intro 9570
intro 9571
gen 9572
gen 9573
gen 9574
gen 9575
gen 9576
gen 9577
gen 9578
mp 1739 9398 9579
intro 9580
refl 0
law 9582
intro 9583
mp 1634 2224 9584
spec 181 5 2224
= 400 5
imp 9587 89
all 9588
imp 9589 89
imp 108 9590
imp 1267 9591
= 239 17
imp 9593 89
all 9594
imp 9595 89
imp 108 3386
imp 9596 9597
all 9598
spec 125 6 2224
spec 9599 1 9600
spec 9592 5 9601
mp 186 9602 2224
mp 204 9603 2224
mp 4751 9586 9604
intro 9605
dne 9606
intro 9607
mp 1721 9585 9608
intro 9609
intro 9610
gen 9611
gen 9612
mp 1727 9581 9613
intro 9614
= 400 1607
imp 9616 89
all 9617
imp 9618 89
+ 1612 112
= 17 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9619 9625
imp 9626 89
imp 9627 89
imp 1605 9628
imp 9629 89
imp 9630 89
imp 372 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
* 51 51
spec 56 51 2224
s 6344
+ 9642 1
= 9643 1607
imp 9644 89
all 9645
imp 9646 89
+ 1612 6344
= 17 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9647 9653
imp 9654 89
imp 9655 89
imp 1605 9656
imp 9657 89
imp 9658 89
imp 372 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 424 9667
spec 1013 0 2224
spec 9668 51 9669
mp 584 9670 2224
subst 9639 9640 51 9641 9671
mp 1632 9615 9672
intro 9673
= 112 69
= 127 657
= 240 1
* 127 112
= 64 9678
= 2366 1224
imp 9680 89
all 9681
imp 9682 89
+ 1229 457
= 17 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 9683 9689
imp 9690 89
imp 9691 89
imp 1221 9692
imp 9693 89
imp 9694 89
imp 372 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 6262 4393
imp 1214 9704
imp 6206 104
imp 1565 9706
all 9707
spec 567 240 2224
spec 9708 5 9709
spec 9705 112 9710
mp 1249 9711 2224
mp 9703 9712 2224
subst 4283 5 112 9713 4551
= 8027 9678
imp 1027 3470
imp 1112 3477
imp 9717 89
imp 9718 89
imp 1075 9719
imp 9720 89
imp 9721 89
imp 1037 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 1034 9736
imp 9737 89
imp 9716 9738
imp 9739 89
imp 3878 191
imp 3910 1272
imp 9742 89
imp 9743 89
imp 2530 9744
imp 9745 89
imp 9746 89
imp 3886 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 3884 9761
imp 9762 89
imp 9741 9763
imp 9764 89
imp 9765 104
imp 3934 9766
imp 6605 1306
imp 6637 1378
imp 9769 89
imp 9770 89
imp 4116 9771
imp 9772 89
imp 9773 89
imp 6613 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 6611 9788
imp 9789 89
imp 9768 9790
imp 9791 89
imp 6605 191
imp 6637 1272
imp 9794 89
imp 9795 89
imp 4116 9796
imp 9797 89
imp 9798 89
imp 6613 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 6611 9813
imp 9814 89
imp 9793 9815
imp 9816 89
imp 9817 104
imp 9792 9818
all 9819
= 5507 112
imp 9821 89
all 9822
imp 9823 89
imp 9824 1306
= 113 1036
imp 9826 89
all 9827
imp 9828 89
= 1312 1047
imp 6747 1381
imp 9831 89
imp 9832 89
imp 9830 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9829 9847
imp 9848 89
imp 9825 9849
imp 9850 89
imp 9824 191
imp 6747 1406
imp 9853 89
imp 9854 89
imp 9830 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9829 9869
imp 9870 89
imp 9852 9871
imp 9872 89
imp 9873 104
imp 9851 9874
all 9875
all 9876
spec 1432 457 2224
spec 9877 240 9878
spec 9820 1 9879
spec 9767 17 9880
mp 1458 9881 2224
mp 9740 9882 2224
subst 4553 1 17 9883 4606
refl 657
law 9885
subst 9715 17 1 9884 9886
subst 9679 112 5 9714 9887
subst 9677 59 657 9888 2224
intro 9889
mp 1459 2224 2224
intro 9891
intro 9892
mp 1461 2224 9893
intro 9894
dne 9895
mp 1459 9890 9896
intro 9897
mp 1458 2224 2224
intro 9899
intro 9900
mp 1461 2224 9901
intro 9902
dne 9903
mp 1458 9898 9904
intro 9905
mp 1462 2224 2224
intro 9907
intro 9908
mp 1464 2224 9909
intro 9910
dne 9911
mp 1462 9906 9912
intro 9913
intro 9547
intro 9915
mp 1464 2224 9916
intro 9917
dne 9918
mp 1249 9914 9919
intro 9920
mp 1465 9921 2224
mp 9676 2224 9922
intro 9923
gen 9924
mp 1467 2224 9925
intro 9926
dne 9927
mp 9675 2224 9928
intro 9929
gen 9930
mp 1470 2224 9931
intro 9932
dne 9933
intro 9934
intro 9935
intro 9936
gen 9937
gen 9938
gen 9939
gen 9940
gen 9941
mp 1598 9674 9942
intro 9943
= 127 112
imp 1146 89
all 9946
spec 1017 17 2224
= 240 127
= 69 193
imp 9950 89
all 9951
= 59 0
imp 9953 89
spec 198 59 2224
= 0 59
= 0 1
imp 9957 89
imp 592 9958
spec 189 0 2224
spec 9959 59 9960
= 428 148
imp 9962 89
all 9963
imp 9964 89
imp 592 9965
imp 782 9966
spec 599 5 2224
spec 9967 1 9968
imp 6206 592
spec 1020 457 2224
spec 9970 5 9971
mp 1372 9972 2224
mp 588 9969 9973
imp 3191 592
spec 1020 112 2224
spec 9975 1 9976
mp 1146 9977 2224
mp 592 9974 9978
mp 596 9961 9979
= 1 69
refl 59
law 9982
subst 9981 59 0 2224 9983
mp 9956 9980 9984
intro 9985
mp 9954 9955 9986
= 457 240
* 457 193
* 240 193
= 9989 9990
* 494 193
= 9992 9989
= 494 457
imp 9993 9994
* 902 193
= 9996 221
= 902 5
imp 9997 9998
all 9999
spec 229 457 2224
spec 10000 240 10001
spec 9995 1 10002
= 6373 6383
* 494 657
= 10005 1
* 240 69
* 657 494
= 10008 1
= 127 1
* 69 240
* 657 457
= 10012 1
* 457 657
= 1 10014
= 10014 1
* 240 8224
* 457 8287
= 10018 1
* 5 6361
* 17 6364
= 10021 70
refl 10020
law 10023
subst 10022 6361 6328 6387 10024
* 8044 17
spec 8048 17 8054
* 8008 17
* 6362 112
= 10029 6439
refl 10028
law 10031
subst 10030 8008 8044 8060 10032
= 1 10029
spec 8067 17 8068
subst 10034 10028 10017 10035 10032
subst 10019 10028 10026 10033 10036
subst 10019 10026 10020 10027 10037
subst 10019 10020 7546 10025 10038
= 10014 6383
= 601 6439
spec 66 17 2224
spec 10041 5 10042
refl 10007
law 10044
subst 10040 69 8224 10043 10045
subst 10016 10017 7546 10039 10046
subst 10015 10007 7546 10047 10045
* 17 601
= 8290 10049
spec 8052 17 8053
spec 10050 240 10051
= 10012 6384
refl 10011
law 10054
subst 10053 69 8224 10043 10055
subst 10013 8669 7546 10052 10056
subst 10013 7546 10007 10048 10057
= 1 10012
= 3678 902
+ 902 240
= 10061 935
* 601 457
= 10063 127
imp 4998 10064
imp 6693 10065
imp 6827 10066
imp 10062 10067
imp 6801 10068
+ 935 457
= 10070 1036
= 2484 1050
imp 10072 89
all 10073
imp 10074 89
+ 1055 902
= 17 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10075 10081
imp 10082 89
imp 10083 89
imp 1045 10084
imp 10085 89
imp 10086 89
imp 372 10087
imp 10088 89
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
= 3541 240
imp 6262 10096
imp 1112 10097
imp 10095 10098
imp 10071 10099
imp 6935 10100
all 10101
+ 1036 494
= 10103 1179
imp 6206 1148
imp 3910 10105
imp 2530 10106
imp 10104 10107
imp 7045 10108
all 10109
all 10110
= 935 0
imp 7058 10112
* 59 1047
= 10114 17
imp 10115 89
imp 1146 10116
imp 10117 89
imp 10118 89
imp 7124 10119
imp 10120 89
imp 10121 89
imp 7100 10122
imp 10123 89
imp 10124 89
imp 7066 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 7064 10139
imp 10140 89
imp 10113 10141
imp 10142 89
imp 1146 6639
imp 6637 10144
imp 4116 10145
imp 6613 10146
imp 10143 10147
all 10148
all 10149
all 10150
= 7157 1047
imp 10152 89
all 10153
imp 10154 89
imp 10155 1028
+ 1047 1
= 10157 1076
imp 10158 89
all 10159
imp 10160 89
+ 2495 112
= 10162 4082
= 239 7075
imp 10164 89
all 10165
imp 10166 89
+ 7080 127
= 17 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 89
imp 7073 10176
imp 10177 89
imp 10178 89
imp 372 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 1152
imp 10188 89
imp 10189 89
imp 7201 10190
imp 10191 89
imp 10192 89
imp 10163 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 10161 10207
imp 10208 89
imp 10156 10209
imp 10210 89
imp 6771 1252
imp 6747 10212
imp 6713 10213
imp 10211 10214
all 10215
all 10216
all 10217
all 10218
+ 3809 1
= 10220 457
imp 10221 89
all 10222
imp 10223 89
imp 10224 1028
= 1030 1038
imp 10226 89
all 10227
imp 10228 89
= 1035 5376
v n23
= 169 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 396
all 10236
all 10237
* 5741 5
s 10239
= 1046 10240
imp 10241 89
all 10242
imp 10243 89
* 1 10240
+ 10245 240
= 17 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10244 10251
imp 10252 89
imp 10253 89
imp 10238 10254
imp 10255 89
imp 10256 89
imp 372 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 1155
imp 10266 89
imp 10267 89
imp 10230 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
all 10280
imp 10281 89
imp 10229 10282
imp 10283 89
imp 10225 10284
imp 10285 89
= 1177 1076
imp 6881 1253
imp 10287 10288
imp 10286 10289
all 10290
all 10291
all 10292
all 10293
all 10294
spec 1262 902 2224
spec 10295 494 10296
spec 10219 240 10297
spec 10151 127 10298
spec 10111 112 10299
spec 10102 17 10300
spec 10069 5 10301
mp 6667 10302 2224
mp 10060 10303 2224
mp 6693 10304 2224
mp 1348 10305 2224
mp 1694 10306 2224
subst 10059 10011 112 10307 10055
subst 10010 10011 10007 10058 10308
imp 6605 6705
imp 6637 6777
imp 10311 89
imp 10312 89
imp 4116 10313
imp 10314 89
imp 10315 89
imp 6613 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 6611 10330
imp 10331 89
imp 10310 10332
imp 10333 89
imp 6704 6839
imp 6771 6911
imp 10336 89
imp 10337 89
imp 6747 10338
imp 10339 89
imp 10340 89
imp 6713 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 6711 10355
imp 10356 89
imp 10335 10357
imp 10358 89
* 601 494
= 10360 127
imp 4998 10361
imp 6693 10362
imp 6827 10363
imp 10062 10364
imp 10359 10365
imp 6838 6949
imp 6905 7021
imp 10368 89
imp 10369 89
imp 6881 10370
imp 10371 89
imp 10372 89
imp 6847 10373
imp 10374 89
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
all 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
all 10385
imp 10386 89
imp 6845 10387
imp 10388 89
imp 10367 10389
imp 10390 89
= 1147 240
imp 6262 10392
imp 1112 10393
imp 10095 10394
imp 10071 10395
imp 10391 10396
all 10397
imp 6948 10112
imp 7015 10119
imp 10400 89
imp 10401 89
imp 6991 10402
imp 10403 89
imp 10404 89
imp 6957 10405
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
imp 10416 89
all 10417
imp 10418 89
imp 6955 10419
imp 10420 89
imp 10399 10421
imp 10422 89
imp 6206 6639
imp 3910 10424
imp 2530 10425
imp 10104 10426
imp 10423 10427
all 10428
all 10429
= 1036 0
imp 7058 10431
* 59 1076
= 10433 17
imp 10434 89
imp 1146 10435
imp 10436 89
imp 10437 89
imp 7124 10438
imp 10439 89
imp 10440 89
imp 7100 10441
imp 10442 89
imp 10443 89
imp 7066 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
all 10456
imp 10457 89
imp 7064 10458
imp 10459 89
imp 10432 10460
imp 10461 89
imp 1146 6773
imp 6637 10463
imp 4116 10464
imp 6613 10465
imp 10462 10466
all 10467
all 10468
all 10469
spec 10219 457 10297
spec 10470 127 10471
spec 10430 112 10472
spec 10398 17 10473
spec 10366 5 10474
mp 10334 10475 2224
mp 10060 10476 2224
mp 6693 10477 2224
mp 1348 10478 2224
mp 1694 10479 2224
subst 10009 112 10007 10309 10480
= 1 10008
* 8224 457
spec 10050 457 10051
= 10008 6374
refl 8735
law 10486
subst 10485 69 8224 10043 10487
subst 10009 10483 8662 10484 10488
subst 10482 8735 8662 10489 10487
* 457 8224
* 494 8287
= 10492 1
* 5 6362
* 17 6365
= 10495 70
refl 10494
law 10497
subst 10496 6362 6329 6377 10498
* 8079 17
spec 8257 17 8258
* 8088 17
* 8370 112
= 10503 6439
refl 10502
law 10505
subst 10504 8088 8079 8376 10506
= 1 10503
spec 8518 17 8519
subst 10508 10502 10491 10509 10506
subst 10493 10502 10500 10507 10510
subst 10493 10500 10494 10501 10511
subst 10493 10494 8662 10499 10512
= 10005 6373
* 457 69
refl 10515
law 10516
subst 10514 69 8224 10043 10517
subst 10006 10491 8662 10513 10518
subst 10006 8662 8735 10490 10519
subst 10006 8735 10007 10481 10520
subst 10004 69 193 2224 10521
mp 9991 10003 10522
mp 9988 2224 10523
intro 10524
gen 10525
mp 9952 9987 10526
intro 10527
dne 10528
mp 9949 2224 10529
intro 10530
gen 10531
mp 9947 9948 10532
intro 10533
dne 10534
mp 9945 2224 10535
intro 10536
gen 10537
mp 5000 5001 10538
intro 10539
dne 10540
mp 3377 2224 10541
intro 10542
gen 10543
mp 5000 5001 10544
intro 10545
dne 10546
mp 37 2224 10547
intro 10548
gen 10549
mp 1310 3403 10550
intro 10551
dne 10552
mp 104 2224 10553
intro 10554
spec 4657 1 4658
mp 1305 10556 2224
mp 1427 10557 2224
subst 4553 1 0 10558 4606
subst 4393 0 1 10559 4661
mp 104 2224 10560
intro 10561
mp 3376 10555 10562
intro 10563
dne 10564
intro 10565
intro 10566
gen 10567
gen 10568
gen 10569
gen 10570
mp 1433 9944 10571
intro 10572
mp 1268 2224 2224
intro 10574
intro 10575
mp 1295 2224 10576
intro 10577
dne 10578
mp 1267 10579 2224
intro 10580
intro 10581
gen 10582
gen 10583
gen 10584
mp 1301 10573 10585
intro 10586
mp 1173 2224 2224
intro 10588
intro 10589
mp 1175 2224 10590
intro 10591
dne 10592
mp 1034 10593 9427
= 10011 112
= 10012 127
* 9678 494
= 10597 240
* 8683 902
= 10599 457
* 8462 935
= 10601 1
= 1 494
= 4071 1050
imp 10604 89
all 10605
imp 10606 89
+ 1055 935
= 17 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10607 10613
imp 10614 89
imp 10615 89
imp 1045 10616
imp 10617 89
imp 10618 89
imp 372 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
= 5507 2505
imp 10628 89
all 10629
imp 10630 89
+ 2510 1036
= 17 10632
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10631 10637
imp 10638 89
imp 10639 89
imp 2502 10640
imp 10641 89
imp 10642 89
imp 372 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
= 400 2505
imp 10652 89
all 10653
imp 10654 89
+ 2510 112
= 17 10656
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
imp 10655 10661
imp 10662 89
imp 10663 89
imp 2502 10664
imp 10665 89
imp 10666 89
imp 372 10667
imp 10668 89
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
all 10673
imp 10674 89
= 494 1
imp 10675 10676
imp 10651 10677
= 400 4091
imp 10679 89
all 10680
imp 10681 89
+ 4096 112
= 17 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
imp 10682 10688
imp 10689 89
imp 10690 89
imp 4089 10691
imp 10692 89
imp 10693 89
imp 372 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
all 10700
imp 10701 89
imp 10702 104
imp 6771 10703
all 10704
spec 567 1036 2224
spec 10705 457 10706
spec 10678 17 10707
mp 10627 10708 2224
mp 1075 10709 2224
refl 457
law 10711
subst 10603 457 17 10710 10712
* 8077 935
= 10714 112
= 1 457
= 2484 1087
imp 10717 89
all 10718
imp 10719 89
+ 1092 902
= 17 10721
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 10720 10726
imp 10727 89
imp 10728 89
imp 1083 10729
imp 10730 89
imp 10731 89
imp 372 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
= 400 1050
imp 10741 89
all 10742
imp 10743 89
+ 1055 112
= 17 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10744 10750
imp 10751 89
imp 10752 89
imp 1045 10753
imp 10754 89
imp 10755 89
imp 372 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
= 457 1
imp 10764 10765
imp 10627 10766
imp 10675 104
imp 6637 10768
all 10769
spec 567 935 2224
spec 10770 240 10771
spec 10767 5 10772
mp 10740 10773 2224
mp 1112 10774 2224
refl 240
law 10776
subst 10716 240 5 10775 10777
* 70 935
= 10779 112
= 1 240
= 1023 1323
imp 10782 89
all 10783
imp 10784 89
+ 1328 494
= 17 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10785 10791
imp 10792 89
imp 10793 89
imp 1320 10794
imp 10795 89
imp 10796 89
imp 372 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
= 2484 1516
imp 10806 89
all 10807
imp 10808 89
+ 1521 902
= 17 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10809 10815
imp 10816 89
imp 10817 89
imp 1513 10818
imp 10819 89
imp 10820 89
imp 372 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 6150 9677
imp 10829 10830
= 400 1087
imp 10832 89
all 10833
imp 10834 89
+ 1092 112
= 17 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10835 10841
imp 10842 89
imp 10843 89
imp 1083 10844
imp 10845 89
imp 10846 89
imp 372 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 104
imp 1112 10856
all 10857
spec 567 494 2224
spec 10858 127 10859
spec 10831 1 10860
mp 10805 10861 2224
imp 800 396
all 10863
all 10864
* 261 5
s 10866
= 239 10867
imp 10868 89
all 10869
imp 10870 89
* 1 10867
+ 10872 127
= 17 10873
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 10871 10878
imp 10879 89
imp 10880 89
imp 10865 10881
imp 10882 89
imp 10883 89
imp 372 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
+ 935 494
= 1035 10893
+ 1 127
+ 1 902
= 10895 10896
= 127 902
imp 10897 10898
= 9216 13
= 240 5
imp 10900 10901
all 10902
spec 46 112 2224
spec 10903 494 10904
spec 10899 935 10905
+ 1036 127
= 10907 1
+ 1036 902
= 1 10909
refl 10893
law 10911
subst 10910 10893 1036 2224 10912
subst 10908 1036 10893 10913 2224
mp 10894 10906 10914
subst 10892 112 494 10915 2224
mp 6206 10862 10916
refl 127
law 10918
subst 10781 127 1 10917 10919
subst 10780 1 127 10920 2224
subst 10715 5 240 10778 10921
subst 10602 17 457 10713 10922
intro 10923
mp 1148 2224 2224
intro 10925
intro 10926
mp 1150 2224 10927
intro 10928
dne 10929
mp 1148 10924 10930
intro 10931
intro 9548
intro 10933
mp 1150 2224 10934
intro 10935
dne 10936
mp 1146 10932 10937
intro 10938
mp 1151 2224 2224
intro 10940
intro 10941
mp 1153 2224 10942
intro 10943
dne 10944
mp 1151 10939 10945
intro 10946
mp 1112 2224 2224
intro 10948
intro 10949
mp 1153 2224 10950
intro 10951
dne 10952
mp 1112 10947 10953
intro 10954
mp 1154 2224 2224
intro 10956
intro 10957
mp 1156 2224 10958
intro 10959
dne 10960
mp 1154 10955 10961
intro 10962
mp 1075 2224 2224
intro 10964
intro 10965
mp 1156 2224 10966
intro 10967
dne 10968
mp 1075 10963 10969
intro 10970
mp 1157 2224 2224
intro 10972
intro 10973
mp 1159 2224 10974
intro 10975
dne 10976
mp 1157 10971 10977
intro 10978
mp 1037 2224 2224
intro 10980
intro 10981
mp 1159 2224 10982
intro 10983
dne 10984
mp 1037 10979 10985
intro 10986
mp 1160 10987 2224
mp 10600 2224 10988
intro 10989
gen 10990
mp 1162 2224 10991
intro 10992
dne 10993
mp 10598 2224 10994
intro 10995
gen 10996
mp 1165 2224 10997
intro 10998
dne 10999
mp 10596 2224 11000
intro 11001
gen 11002
mp 1168 2224 11003
intro 11004
dne 11005
mp 10595 2224 11006
intro 11007
gen 11008
mp 1171 10594 11009
intro 11010
dne 11011
intro 11012
intro 11013
intro 11014
intro 11015
intro 11016
gen 11017
gen 11018
gen 11019
gen 11020
gen 11021
gen 11022
gen 11023
mp 1263 10587 11024
intro 11025
imp 493 592
all 11027
imp 1020 11028
all 11029
imp 424 592
all 11031
ind 1020
spec 426 1 2224
mp 424 11034 2224
subst 4553 1 51 11035 4606
spec 432 0 2224
subst 592 51 1 11036 11037
intro 11038
gen 11039
mp 11032 11033 11040
= 169 1022
imp 11042 89
all 11043
imp 11044 89
imp 11045 396
all 11046
all 11047
* 1837 5
s 11049
= 400 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 112
= 17 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
imp 11063 89
imp 11048 11064
imp 11065 89
imp 11066 89
imp 372 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
= 5 266
imp 11076 89
imp 1146 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11075 11082
spec 538 5 2224
spec 11083 1 11084
mp 493 11085 2224
subst 4283 5 529 2224 4551
= 428 238
imp 11088 89
all 11089
imp 11090 89
= 428 246
imp 11092 89
all 11093
imp 11094 89
imp 592 11095
imp 11091 11096
spec 599 168 2224
spec 11097 1 11098
spec 432 17 2224
mp 3003 11099 11100
imp 1146 592
spec 11102 1 2224
mp 528 11103 2224
mp 592 11101 11104
subst 592 529 5 11087 11105
intro 11106
mp 530 2224 2224
intro 11108
intro 11109
mp 532 2224 11110
intro 11111
dne 11112
mp 530 11107 11113
intro 11114
mp 528 2224 2224
intro 11116
intro 11117
mp 532 2224 11118
intro 11119
dne 11120
mp 528 11115 11121
intro 11122
mp 533 11123 2224
mp 588 2224 11124
intro 11125
gen 11126
mp 535 11086 11127
intro 11128
dne 11129
intro 11130
gen 11131
intro 11132
gen 11133
mp 11030 11041 11134
mp 1021 11026 11135
intro 11136
imp 493 89
all 11138
imp 11139 89
imp 1017 11140
all 11141
imp 424 89
all 11143
imp 11144 89
ind 1017
spec 11143 51 2224
mp 584 11147 2224
intro 11148
mp 11145 11146 11149
imp 11075 89
all 11151
imp 11152 89
spec 11151 58 2224
* 241 112
s 11155
+ 11156 1
= 11157 11050
imp 11158 89
all 11159
imp 11160 89
+ 11055 11155
= 17 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11161 11167
imp 11168 89
imp 11169 89
imp 11048 11170
imp 11171 89
imp 11172 89
imp 372 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 528 11181
spec 1013 5 2224
spec 11182 1 11183
mp 984 11184 2224
mp 1011 11154 11185
intro 11186
mp 11153 2224 11187
intro 11188
gen 11189
mp 1016 2224 11190
intro 11191
dne 11192
intro 11193
gen 11194
mp 11142 11150 11195
mp 1018 11137 11196
intro 11197
* 241 127
s 11199
+ 11200 1
= 11201 11050
imp 11202 89
all 11203
imp 11204 89
+ 11055 11199
= 17 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 11205 11211
imp 11212 89
imp 11213 89
imp 11048 11214
imp 11215 89
imp 11216 89
imp 372 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
= 169 1222
imp 11226 89
all 11227
imp 11228 89
imp 11229 396
all 11230
all 11231
* 458 240
s 11233
+ 11234 1
* 3630 5
s 11236
= 11235 11237
imp 11238 89
all 11239
imp 11240 89
* 1 11237
+ 11242 11233
= 17 11243
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 11241 11248
imp 11249 89
imp 11250 89
imp 11232 11251
imp 11252 89
imp 11253 89
imp 372 11254
imp 11255 89
imp 11256 89
all 11257
imp 11258 89
imp 11259 89
all 11260
imp 11261 89
= 7 685
imp 11263 89
all 11264
imp 11265 89
* 1 685
+ 11267 5
= 457 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11266 11273
imp 11274 89
imp 11275 307
imp 11229 11276
all 11277
all 11278
imp 11279 89
imp 11250 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
all 11286
= 400 2632
imp 11288 89
all 11289
imp 11290 89
+ 2637 112
= 17 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11291 11297
imp 11298 89
imp 815 307
imp 2626 11300
all 11301
all 11302
imp 11303 89
imp 11299 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
* 261 17
= 935 904
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 901 11318
imp 11319 89
imp 11320 307
imp 895 11321
all 11322
all 11323
imp 11324 89
imp 891 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
all 11333
all 11334
spec 927 5 2224
spec 11335 1 11336
spec 925 261 11337
spec 11312 11313 11338
* 1022 457
s 11340
+ 11341 1
= 11342 2632
imp 11343 89
all 11344
imp 11345 89
+ 2637 11340
= 17 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
imp 11354 89
imp 2629 11355
imp 11356 89
imp 11357 89
imp 372 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
* 1222 494
s 11367
+ 11368 1
= 11369 2801
imp 11370 89
all 11371
imp 11372 89
+ 2806 11367
= 17 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
imp 11373 11379
imp 11380 89
imp 11381 89
imp 2798 11382
imp 11383 89
imp 11384 89
imp 372 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
= 112 365
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 363 11398
imp 11399 89
= 240 300
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 298 11405
imp 11406 89
= 240 388
imp 11408 89
all 11409
imp 11410 89
imp 11411 89
imp 386 11412
imp 11413 89
imp 11407 11414
imp 2626 11415
all 11416
all 11417
= 112 11347
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11346 11423
imp 11424 89
imp 11425 89
imp 11418 11426
imp 11427 89
imp 11428 89
imp 11400 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
spec 11391 5 2224
spec 11432 1 2224
= 357 9642
imp 11437 89
all 11438
imp 11439 89
* 1 9642
+ 11441 51
= 127 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11440 11447
imp 11448 89
= 428 458
imp 11450 89
all 11451
imp 11452 89
= 428 1022
imp 11454 89
all 11455
imp 11456 89
* 51 127
s 11458
= 7 11459
imp 11460 89
all 11461
imp 11462 89
* 1 11459
+ 11464 5
= 240 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11463 11470
imp 11471 89
s 6341
= 7 11473
imp 11474 89
all 11475
imp 11476 89
* 1 11473
+ 11478 5
= 112 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11477 11484
imp 11485 89
imp 11472 11486
imp 11457 11487
spec 11278 0 2224
spec 11488 51 11489
spec 432 240 2224
mp 11453 11490 11491
mp 11449 11492 2224
mp 372 2224 11493
= 5 494
imp 11495 89
* 380 240
s 11497
= 379 11498
imp 11499 89
all 11500
imp 11501 89
* 1 11498
+ 11503 377
= 457 11504
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 11502 11509
imp 11510 89
= 2781 1222
imp 11512 89
all 11513
imp 11514 89
= 2994 1187
imp 11516 89
all 11517
imp 11518 89
* 2993 457
s 11520
= 7 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 5
= 494 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
* 2993 127
s 11535
= 7 11536
imp 11537 89
all 11538
imp 11539 89
* 1 11536
+ 11541 5
= 240 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11540 11547
imp 11548 89
imp 11534 11549
imp 11519 11550
imp 911 11275
imp 2795 11552
all 11553
spec 11554 6 2224
spec 11551 58 11555
= 2994 6
imp 11557 89
all 11558
imp 11559 89
imp 9590 11560
spec 175 6 2224
spec 11561 494 11562
mp 1116 11563 2224
mp 11515 11556 11564
= 400 935
imp 11566 89
all 11567
imp 11568 89
* 261 457
s 11570
= 7 11571
imp 11572 89
all 11573
imp 11574 89
* 1 11571
+ 11576 5
= 494 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
imp 11575 11582
imp 11583 89
+ 10867 1
= 11585 11521
imp 11586 89
all 11587
imp 11588 89
+ 11526 10866
= 494 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11589 11595
imp 11596 89
imp 11584 11597
imp 11569 11598
* 380 494
s 11600
= 379 11601
imp 11602 89
all 11603
imp 11604 89
* 1 11601
+ 11606 377
= 902 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
imp 11605 11612
imp 11613 89
imp 911 11614
imp 1218 11615
all 11616
spec 11617 5 2224
spec 11599 1 11618
mp 1116 11619 2224
all 11554
imp 1991 945
all 11622
all 11623
= 400 1187
imp 11625 89
all 11626
imp 11627 89
imp 348 11584
imp 11628 11629
imp 11624 11630
* 168 935
s 11632
= 7 11633
imp 11634 89
all 11635
imp 11636 89
* 1 11633
+ 11638 5
= 1036 11639
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
imp 11637 11644
imp 11645 89
imp 11646 911
imp 1781 11647
all 11648
all 11649
imp 11275 911
imp 2795 11651
imp 11650 11652
all 11653
* 168 1036
s 11655
= 7 11656
imp 11657 89
all 11658
imp 11659 89
* 1 11656
+ 11661 5
= 1179 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 11660 11667
imp 11668 89
imp 11669 944
imp 800 11670
all 11671
all 11672
imp 815 944
imp 952 11674
imp 11673 11675
all 11676
all 11677
* 168 1179
s 11679
= 7 11680
imp 11681 89
all 11682
imp 11683 89
* 1 11680
+ 11685 5
= 1084 11686
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
imp 11684 11691
imp 11692 89
= 1036 808
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 806 11698
imp 11699 89
imp 11693 11700
imp 800 11701
all 11702
all 11703
= 902 856
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 854 11709
imp 11710 89
imp 11711 11646
imp 952 11712
imp 11704 11713
all 11714
all 11715
all 11716
* 168 1084
s 11718
= 7 11719
imp 11720 89
all 11721
imp 11722 89
* 1 11719
+ 11724 5
= 1047 11725
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 11723 11730
imp 11731 89
imp 11732 815
imp 800 11733
all 11734
all 11735
imp 959 11669
imp 952 11737
imp 11736 11738
all 11739
all 11740
all 11741
all 11742
= 1076 937
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
imp 934 11748
imp 11749 89
imp 11750 815
imp 800 11751
all 11752
all 11753
= 1084 808
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 806 11759
imp 11760 89
imp 959 11761
imp 952 11762
imp 11754 11763
all 11764
all 11765
all 11766
all 11767
all 11768
spec 968 240 2224
spec 11769 127 11770
spec 11743 112 11771
spec 11717 17 11772
spec 11678 1022 11773
spec 11654 5 11774
spec 11631 1 11775
mp 11621 11776 2224
mp 11229 11777 2224
mp 307 11778 2224
mp 11275 11620 11779
mp 11511 11565 11780
intro 11781
= 25 902
imp 11783 89
all 11784
imp 11785 89
imp 4393 89
imp 11787 9590
imp 121 11788
spec 210 5 2224
spec 11789 494 11790
= 400 6
imp 11792 89
all 11793
imp 11794 89
imp 11795 121
spec 615 5 2224
spec 11796 494 11797
mp 11229 11798 2224
mp 11786 11791 11799
mp 11496 11800 2224
mp 1116 11782 11801
mp 395 2224 11802
intro 11803
* 6 17
s 11805
+ 11806 1
* 2614 127
s 11808
= 11807 11809
imp 11810 89
all 11811
imp 11812 89
* 1 11809
+ 11814 11805
= 240 11815
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
imp 11813 11820
imp 11821 89
subst 4283 5 494 2224 4551
+ 1189 1
* 1995 127
s 11825
= 11824 11826
imp 11827 89
all 11828
imp 11829 89
* 1 11826
+ 11831 1188
= 240 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 11830 11837
imp 11838 89
= 7 5099
imp 11840 89
all 11841
imp 11842 89
* 1 5099
+ 11844 5
= 127 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
imp 11843 11850
imp 11851 89
= 1023 5099
imp 11853 89
all 11854
imp 11855 89
+ 11844 494
= 127 11857
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 11856 11862
imp 11863 89
= 2484 5126
imp 11865 89
all 11866
imp 11867 89
* 1 5126
+ 11869 902
= 240 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11868 11875
imp 11876 89
= 7 5126
imp 11878 89
all 11879
imp 11880 89
+ 11869 5
= 240 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11881 11887
imp 11888 89
imp 11889 10676
imp 11877 11890
= 169 5153
imp 11892 89
all 11893
imp 11894 89
* 1 5153
+ 11896 17
= 457 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11895 11902
imp 11903 89
= 7 5153
imp 11905 89
all 11906
imp 11907 89
+ 11896 5
= 457 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11908 11914
imp 11915 89
imp 11916 104
imp 11904 11917
all 11918
= 169 11571
imp 11920 89
all 11921
imp 11922 89
+ 11576 17
= 494 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 11923 11929
imp 11930 89
imp 11584 104
imp 11931 11932
all 11933
all 11934
= 902 329
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 327 11940
imp 11941 89
= 902 341
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 340 11947
imp 11948 89
imp 11949 104
imp 11942 11950
all 11951
all 11952
all 11953
spec 354 112 2224
spec 11954 17 11955
spec 11935 494 11956
spec 11919 457 11957
spec 11891 1 11958
* 1222 240
s 11960
= 1023 11961
imp 11962 89
all 11963
imp 11964 89
* 1 11961
+ 11966 494
= 457 11967
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 11965 11972
imp 11973 89
= 2484 1222
imp 11975 89
all 11976
imp 11977 89
= 4071 1187
imp 11979 89
all 11980
imp 11981 89
* 1187 457
s 11983
= 7 11984
imp 11985 89
all 11986
imp 11987 89
* 1 11984
+ 11989 5
= 494 11990
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 11988 11995
imp 11996 89
imp 11997 11889
imp 11982 11998
spec 11554 494 2224
spec 11999 457 12000
spec 92 1022 2224
mp 11978 12001 12002
mp 11974 12003 2224
mp 11864 11959 12004
= 169 729
imp 12006 89
all 12007
imp 12008 89
* 1 729
+ 12010 17
= 240 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 12009 12016
imp 12017 89
subst 12018 5 494 2224 2224
mp 11852 12005 12019
subst 11839 457 1 12020 2224
subst 11822 494 5 11823 12021
mp 395 2224 12022
intro 12023
mp 11496 11804 12024
intro 12025
dne 12026
intro 12027
intro 12028
gen 12029
gen 12030
mp 11232 2224 12031
mp 11250 12032 2224
intro 12033
mp 11253 11494 12034
intro 12035
mp 11256 11436 12036
intro 12037
mp 11434 11435 12038
intro 12039
intro 12040
mp 11279 2224 2224
intro 12042
intro 12043
mp 11281 2224 12044
intro 12045
dne 12046
mp 11279 12041 12047
intro 12048
mp 11250 2224 2224
intro 12050
intro 12051
mp 11281 2224 12052
intro 12053
dne 12054
mp 11250 12049 12055
intro 12056
mp 11282 12057 2224
mp 11393 2224 12058
intro 12059
gen 12060
mp 11284 2224 12061
intro 12062
dne 12063
mp 11366 2224 12064
intro 12065
gen 12066
mp 11287 11339 12067
intro 12068
dne 12069
intro 12070
mp 891 2224 2224
intro 12072
intro 12073
mp 974 2224 12074
intro 12075
dne 12076
mp 891 12071 12077
intro 12078
mp 972 2224 2224
intro 12080
intro 12081
mp 974 2224 12082
intro 12083
dne 12084
mp 972 12079 12085
intro 12086
mp 975 2224 2224
intro 12088
intro 12089
mp 977 2224 12090
intro 12091
dne 12092
mp 975 12087 12093
intro 12094
mp 372 2224 2224
intro 12096
intro 12097
mp 977 2224 12098
intro 12099
dne 12100
mp 372 12095 12101
intro 12102
mp 978 12103 2224
mp 11262 2224 12104
intro 12105
gen 12106
mp 980 2224 12107
intro 12108
dne 12109
mp 11225 2224 12110
intro 12111
gen 12112
mp 983 2224 12113
intro 12114
dne 12115
intro 12116
gen 12117
gen 12118
mp 1014 11198 12119
intro 12120
* 261 494
s 12122
= 7 12123
imp 12124 89
all 12125
imp 12126 89
* 1 12123
+ 12128 5
= 902 12129
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 12127 12134
imp 12135 89
imp 12136 89
all 12137
imp 944 89
all 12139
imp 12140 89
= 1036 300
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 298 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
all 12151
spec 455 457 2224
spec 12152 240 12153
spec 12141 5 12154
= 169 12123
imp 12156 89
all 12157
imp 12158 89
+ 12128 17
= 902 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12159 12165
imp 12166 89
* 238 902
s 12168
= 7 12169
imp 12170 89
all 12171
imp 12172 89
* 1 12169
+ 12174 5
= 935 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 12173 12180
imp 12181 89
= 169 688
imp 12183 89
all 12184
imp 12185 89
* 1 688
+ 12187 17
= 457 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12186 12193
imp 12194 89
= 7 688
imp 12196 89
all 12197
imp 12198 89
+ 12187 5
= 457 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12199 12205
imp 12206 89
* 238 457
s 12208
= 169 12209
imp 12210 89
all 12211
imp 12212 89
* 1 12209
+ 12214 17
= 494 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12213 12220
imp 12221 89
= 7 12209
imp 12223 89
all 12224
imp 12225 89
+ 12214 5
= 494 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12226 12232
imp 12233 89
imp 12234 104
imp 12222 12235
* 241 494
s 12237
= 169 12238
imp 12239 89
all 12240
imp 12241 89
* 1 12238
+ 12243 17
= 902 12244
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12242 12249
imp 12250 89
= 7 12238
imp 12252 89
all 12253
imp 12254 89
+ 12243 5
= 902 12256
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
imp 12255 12261
imp 12262 89
imp 12263 104
imp 12251 12264
all 12265
* 261 902
s 12267
= 169 12268
imp 12269 89
all 12270
imp 12271 89
* 1 12268
+ 12273 17
= 935 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12272 12279
imp 12280 89
= 7 12268
imp 12282 89
all 12283
imp 12284 89
+ 12273 5
= 935 12286
imp 12287 89
all 12288
imp 12289 89
imp 12290 89
imp 12285 12291
imp 12292 89
imp 12293 104
imp 12281 12294
all 12295
all 12296
= 1036 329
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 327 12302
imp 12303 89
= 1036 341
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
imp 340 12309
imp 12310 89
imp 12311 104
imp 12304 12312
all 12313
all 12314
all 12315
spec 354 240 2224
spec 12316 127 12317
spec 12297 17 12318
spec 12266 1 12319
spec 12236 5 12320
imp 12182 12234
imp 1775 12322
imp 895 11647
all 12324
spec 12325 17 2224
spec 12323 1 12326
mp 1985 12327 2224
mp 12136 12328 2224
mp 12207 12321 12329
mp 12195 12330 2224
subst 12182 1 5 12331 2224
mp 12167 2224 12332
intro 12333
gen 12334
mp 12138 12155 12335
intro 12336
dne 12337
intro 12338
intro 12339
intro 12340
gen 12341
gen 12342
gen 12343
gen 12344
gen 12345
gen 12346
gen 12347
mp 969 12121 12348
intro 12349
imp 672 631
imp 592 12351
all 12352
+ 240 17
+ 12354 1
= 12355 5
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12353 12360
imp 12361 89
imp 12362 89
imp 592 12363
imp 12364 89
imp 12365 89
all 12366
+ 1312 1
= 12368 5
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
imp 634 12373
imp 12374 89
imp 12375 89
imp 592 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
spec 644 113 2224
spec 12381 5 12382
imp 944 307
imp 498 12384
all 12385
all 12386
imp 12387 89
imp 551 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 911 863
imp 895 12397
all 12398
all 12399
imp 12400 89
all 12401
= 3510 5
imp 12403 89
all 12404
imp 12405 89
imp 3399 631
imp 592 12407
all 12408
= 1030 5
imp 12410 89
all 12411
imp 12412 89
imp 944 863
imp 498 12414
all 12415
all 12416
imp 12417 89
all 12418
imp 12419 89
imp 12413 12420
imp 12409 12421
imp 592 12422
imp 11646 863
imp 800 12424
all 12425
all 12426
imp 12427 89
all 12428
imp 12429 89
imp 9403 12430
imp 634 12431
imp 592 12432
all 12433
= 6076 5
imp 12435 89
all 12436
imp 12437 89
= 1179 808
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 806 12443
imp 12444 89
imp 12445 863
imp 800 12446
all 12447
all 12448
imp 12449 89
all 12450
imp 12451 89
imp 12438 12452
imp 634 12453
imp 592 12454
all 12455
all 12456
spec 876 127 2224
spec 12457 112 12458
spec 12434 17 12459
spec 12423 1 12460
mp 592 12461 2224
mp 12353 12462 2224
= 3510 12354
imp 12464 89
all 12465
imp 12466 89
= 1030 1312
imp 12468 89
all 12469
imp 12470 89
imp 12372 12413
imp 12471 12472
= 3880 17
imp 12474 89
all 12475
imp 12476 89
imp 108 9403
imp 12477 12478
all 12479
spec 125 127 2224
spec 12480 6491 12481
spec 12473 1 12482
= 6491 6491
spec 12465 5 2224
refl 6491
law 12486
mp 12484 12485 12487
intro 12488
mp 12467 12483 12489
mp 12359 12490 2224
mp 12406 12463 12491
imp 11646 307
imp 1116 12493
all 12494
all 12495
imp 12496 89
imp 3116 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
all 12503
imp 12504 89
= 239 11156
imp 12506 89
all 12507
imp 12508 89
* 1 11156
+ 12510 127
= 5 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12509 12516
imp 12517 89
= 127 11268
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 11266 12523
imp 12524 89
= 112 11268
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 11266 12530
imp 12531 89
imp 12525 12532
imp 498 12533
all 12534
all 12535
imp 12536 89
imp 12518 12537
imp 12538 89
imp 12539 89
all 12540
imp 3399 720
imp 592 12542
all 12543
= 8 457
imp 12545 89
all 12546
imp 12547 89
imp 12548 786
imp 592 12549
all 12550
* 458 127
s 12552
= 169 12553
imp 12554 89
all 12555
imp 12556 89
* 1 12553
+ 12558 17
= 5 12559
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
imp 12557 12564
imp 12565 89
= 240 808
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 806 12571
imp 12572 89
imp 12573 822
imp 1116 12574
all 12575
all 12576
imp 12577 89
imp 12566 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 627 12583
imp 12551 12584
imp 782 12585
imp 627 676
imp 592 12587
all 12588
= 5 12188
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12186 12594
imp 12595 89
= 457 904
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 901 12601
imp 12602 89
= 112 904
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 901 12608
imp 12609 89
imp 12603 12610
imp 800 12611
all 12612
all 12613
imp 12614 89
imp 12596 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 672 12620
imp 12589 12621
imp 668 12622
all 12623
spec 838 1 2224
spec 837 5 12625
spec 12624 112 12626
spec 12586 17 12627
mp 588 12628 2224
mp 12544 12629 2224
= 12368 17
imp 12631 89
all 12632
imp 12633 89
= 113 1312
imp 12635 89
all 12636
imp 12637 89
= 128 3678
imp 12639 89
all 12640
imp 12641 89
+ 3678 1
= 12643 5
imp 12644 89
all 12645
imp 12646 89
imp 12647 848
imp 12642 12648
= 3510 17
imp 12650 89
all 12651
imp 12652 89
imp 108 12406
imp 12653 12654
all 12655
spec 125 17 2224
spec 12656 12354 12657
spec 12649 5 12658
+ 17 240
= 12660 12354
spec 12636 240 2224
+ 1 112
= 113 12663
spec 15 17 2224
spec 12664 240 12665
mp 12661 12662 12666
intro 12667
mp 12638 12659 12668
mp 12634 12669 2224
mp 117 12630 12670
= 2366 1669
imp 12672 89
all 12673
imp 12674 89
+ 1674 457
= 17 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12675 12681
imp 12682 89
imp 11669 307
imp 1664 12684
all 12685
all 12686
imp 12687 89
imp 12683 12688
imp 12689 89
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
all 12694
imp 12695 89
spec 12694 1 2224
imp 944 12532
imp 498 12698
all 12699
all 12700
imp 12701 89
imp 12518 12702
imp 12703 89
spec 12500 17 2224
mp 12518 2224 2224
= 400 902
imp 12707 89
all 12708
imp 12709 89
= 240 11577
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 11575 12715
imp 12716 89
= 127 11577
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 11575 12722
imp 12723 89
imp 12717 12724
imp 12710 12725
= 240 904
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 901 12731
imp 12732 89
imp 12603 12733
imp 1664 12734
all 12735
spec 12736 5 2224
spec 12726 1 12737
mp 498 12738 2224
* 261 935
s 12740
= 7 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 5
= 1036 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
imp 12754 12717
imp 12710 12755
imp 11669 12603
imp 1664 12757
all 12758
spec 12759 5 2224
spec 12756 1 12760
mp 498 12761 2224
mp 944 12762 2224
mp 12525 12739 12763
intro 12764
intro 12765
gen 12766
gen 12767
mp 12701 12706 12768
intro 12769
mp 12704 12705 12770
intro 12771
mp 12502 12697 12772
intro 12773
intro 12774
mp 12536 2224 2224
intro 12776
intro 12777
mp 12538 2224 12778
intro 12779
dne 12780
mp 12536 12775 12781
intro 12782
intro 12706
intro 12784
mp 12538 2224 12785
intro 12786
dne 12787
mp 12518 12783 12788
intro 12789
mp 12539 12790 2224
mp 12696 2224 12791
intro 12792
gen 12793
mp 12541 12671 12794
intro 12795
dne 12796
mp 12505 2224 12797
intro 12798
gen 12799
mp 12402 12492 12800
intro 12801
dne 12802
intro 12803
mp 12359 2224 2224
intro 12805
intro 12806
mp 12361 2224 12807
intro 12808
dne 12809
mp 12359 12804 12810
intro 12811
mp 12353 2224 2224
intro 12813
intro 12814
mp 12361 2224 12815
intro 12816
dne 12817
mp 12353 12812 12818
intro 12819
mp 12362 2224 2224
intro 12821
intro 12822
mp 12364 2224 12823
intro 12824
dne 12825
mp 12362 12820 12826
intro 12827
mp 592 2224 2224
intro 12829
intro 12830
mp 12364 2224 12831
intro 12832
dne 12833
mp 592 12828 12834
intro 12835
mp 12365 12836 2224
mp 12396 2224 12837
intro 12838
gen 12839
mp 12367 12383 12840
intro 12841
dne 12842
gen 12843
gen 12844
gen 12845
gen 12846
mp 928 12350 12847
intro 12848
= 169 127
imp 12850 89
all 12851
imp 12852 89
imp 911 12532
imp 12853 12854
all 12855
all 12856
imp 12857 89
all 12858
imp 12859 89
imp 627 12860
all 12861
spec 12861 5 2224
spec 92 5 2224
mp 4756 12863 12864
intro 12865
= 169 238
imp 12867 89
all 12868
imp 12869 89
imp 12870 12854
all 12871
all 12872
imp 12873 89
all 12874
imp 12875 89
imp 727 12876
imp 12861 12877
all 12878
imp 376 864
all 12880
all 12881
imp 12882 89
all 12883
imp 12884 89
imp 2880 12885
ind 12861
= 0 300
imp 12888 89
all 12889
imp 12890 89
imp 12891 89
imp 298 12892
imp 12893 89
imp 11275 12894
imp 376 12895
all 12896
all 12897
spec 12883 0 2224
imp 97 9590
imp 2962 12900
spec 9599 0 9600
spec 12901 5 12902
mp 376 12903 2224
spec 97 5 2224
mp 2880 12904 12905
mp 4751 9586 12906
intro 12907
dne 12908
intro 12909
intro 12910
gen 12911
gen 12912
mp 12898 12899 12913
intro 12914
intro 12915
mp 12886 12887 12916
mp 627 2224 2224
= 169 241
imp 12919 89
all 12920
imp 12921 89
imp 944 822
imp 12922 12923
all 12924
all 12925
imp 12926 89
all 12927
imp 12928 89
imp 11584 89
all 12930
imp 911 89
all 12932
imp 12933 89
= 935 300
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 298 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
all 12944
spec 455 240 2224
spec 12945 127 12946
spec 12934 5 12947
imp 11646 12610
imp 462 12949
all 12950
all 12951
imp 12952 89
all 12953
imp 12954 89
* 238 240
s 12956
= 169 12957
imp 12958 89
all 12959
imp 12960 89
* 1 12957
+ 12962 17
= 5 12963
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
imp 12961 12968
imp 12969 89
imp 12733 12610
imp 895 12971
all 12972
all 12973
imp 12974 89
imp 12970 12975
imp 12976 89
imp 12977 89
all 12978
= 59 457
imp 12980 89
all 12981
imp 12982 89
imp 3399 12983
imp 592 12984
all 12985
* 241 457
s 12987
= 169 12988
imp 12989 89
all 12990
imp 12991 89
* 1 12988
+ 12993 17
= 5 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12992 12999
imp 13000 89
= 457 937
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 934 13006
imp 13007 89
= 112 937
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 934 13013
imp 13014 89
imp 13008 13015
imp 498 13016
all 13017
all 13018
imp 13019 89
imp 13001 13020
imp 13021 89
imp 13022 89
all 13023
imp 13024 89
imp 3399 13025
imp 12986 13026
imp 2299 13027
= 59 494
imp 13029 89
all 13030
imp 13031 89
imp 627 13032
imp 592 13033
all 13034
= 5 12160
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 12159 13040
imp 13041 89
= 494 11639
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 11637 13047
imp 13048 89
= 112 11639
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 11637 13054
imp 13055 89
imp 13049 13056
imp 800 13057
all 13058
all 13059
imp 13060 89
imp 13042 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 12548 13066
imp 13035 13067
imp 2375 13068
all 13069
= 902 808
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 806 13075
imp 13076 89
imp 13077 822
imp 800 13078
all 13079
all 13080
imp 13081 89
imp 796 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 627 13087
imp 789 13088
imp 782 13089
all 13090
all 13091
spec 838 5 2224
spec 13092 112 13093
spec 13070 17 13094
spec 13028 1 13095
mp 668 13096 2224
= 8 494
imp 13098 89
all 13099
imp 13100 89
imp 13101 12983
imp 592 13102
spec 13103 1 2224
mp 592 13104 2224
= 25 240
imp 13106 89
all 13107
imp 13108 89
imp 12406 108
imp 13109 13110
spec 125 1 2224
spec 124 112 13112
spec 13111 240 13113
mp 672 13114 2224
mp 2571 13115 2224
mp 12548 13105 13116
intro 13117
intro 13118
gen 13119
mp 679 13097 13120
= 3880 127
imp 13122 89
all 13123
imp 13124 89
imp 12438 108
imp 11786 13126
spec 124 457 13112
spec 13127 112 13128
* 238 494
s 13130
= 7 13131
imp 13132 89
all 13133
imp 13134 89
* 1 13131
+ 13136 5
= 902 13137
imp 13138 89
all 13139
imp 13140 89
imp 13141 89
imp 13135 13142
imp 13143 89
= 8 902
imp 13145 89
all 13146
imp 13147 89
imp 13144 13148
= 8 935
imp 13150 89
all 13151
imp 13152 89
imp 944 13153
all 13154
= 8 1036
imp 13156 89
all 13157
imp 13158 89
imp 12148 13159
all 13160
all 13161
spec 843 457 2224
spec 13162 240 13163
spec 13155 17 13164
spec 13149 1 13165
mp 11584 13166 2224
mp 13101 13129 13167
mp 13125 13168 2224
mp 672 13121 13169
imp 11669 13015
imp 11045 13171
all 13172
all 13173
imp 13174 89
all 13175
imp 13176 89
spec 13175 1 2224
= 5 240
imp 13179 89
= 400 494
imp 13181 89
all 13182
imp 13183 89
= 457 12286
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 12285 13189
imp 13190 89
= 127 12286
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 12285 13196
imp 13197 89
imp 13191 13198
imp 13184 13199
= 240 11639
imp 13201 89
all 13202
imp 13203 89
imp 13204 89
imp 11637 13205
imp 13206 89
imp 13049 13207
imp 1116 13208
all 13209
spec 13210 5 2224
spec 13200 1 13211
mp 895 13212 2224
* 261 1036
s 13214
= 7 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 5
= 1179 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
imp 13228 13191
imp 13184 13229
imp 11693 13049
imp 1116 13231
all 13232
spec 13233 5 2224
spec 13230 1 13234
mp 895 13235 2224
mp 11646 13236 2224
mp 12733 13213 13237
intro 13238
spec 11789 240 11790
spec 11796 240 11797
mp 462 13241 2224
mp 4564 13240 13242
mp 13180 13243 2224
mp 895 13239 13244
mp 12610 2224 13245
intro 13246
* 6 902
s 13248
= 169 13249
imp 13250 89
all 13251
imp 13252 89
* 1 13249
+ 13254 17
= 127 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 13253 13260
imp 13261 89
subst 4283 5 240 2224 4551
* 458 935
s 13264
= 7 13265
imp 13266 89
all 13267
imp 13268 89
* 1 13265
+ 13270 5
= 1036 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13269 13276
imp 13277 89
* 1022 902
s 13279
= 7 13280
imp 13281 89
all 13282
imp 13283 89
* 1 13280
+ 13285 5
= 127 13286
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 13284 13291
imp 13292 89
= 239 13265
imp 13294 89
all 13295
imp 13296 89
+ 13270 127
= 1036 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 13297 13303
imp 13304 89
* 1022 1036
s 13306
= 1046 13307
imp 13308 89
all 13309
imp 13310 89
* 1 13307
+ 13312 240
= 1179 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13311 13318
imp 13319 89
= 7 13307
imp 13321 89
all 13322
imp 13323 89
+ 13312 5
= 1179 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13324 13330
imp 13331 89
imp 13332 10010
imp 13320 13333
* 1222 1179
s 13335
= 169 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 17
= 1084 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
= 7 13336
imp 13350 89
all 13351
imp 13352 89
+ 13341 5
= 1084 13354
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 13353 13359
imp 13360 89
imp 13361 104
imp 13349 13362
all 13363
* 261 1084
s 13365
= 169 13366
imp 13367 89
all 13368
imp 13369 89
* 1 13366
+ 13371 17
= 1047 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13370 13377
imp 13378 89
= 7 13366
imp 13380 89
all 13381
imp 13382 89
+ 13371 5
= 1047 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13383 13389
imp 13390 89
imp 13391 104
imp 13379 13392
all 13393
all 13394
= 1076 329
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 327 13400
imp 13401 89
= 1076 341
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 340 13407
imp 13408 89
imp 13409 104
imp 13402 13410
all 13411
all 13412
all 13413
spec 354 935 2224
spec 13414 902 13415
spec 13395 240 13416
spec 13364 112 13417
spec 13334 1 13418
mp 13305 13419 2224
mp 13278 13420 2224
subst 13293 112 1 13421 2224
intro 13422
* 6 1036
s 13424
= 169 13425
imp 13426 89
all 13427
imp 13428 89
* 1 13425
+ 13430 17
= 1179 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13429 13436
imp 13437 89
subst 10716 240 5 13263 10777
subst 13438 5 240 13439 2224
mp 13278 13423 13440
subst 13262 240 5 13263 13441
mp 12610 2224 13442
intro 13443
mp 13180 13247 13444
intro 13445
dne 13446
intro 13447
intro 13448
gen 13449
gen 13450
mp 12952 13178 13451
intro 13452
intro 13453
mp 12974 2224 2224
intro 13455
intro 13456
mp 12976 2224 13457
intro 13458
dne 13459
mp 12974 13454 13460
intro 13461
mp 12970 2224 2224
intro 13463
intro 13464
mp 12976 2224 13465
intro 13466
dne 13467
mp 12970 13462 13468
intro 13469
mp 12977 13470 2224
mp 13177 2224 13471
intro 13472
gen 13473
mp 12979 13170 13474
intro 13475
dne 13476
mp 12955 2224 13477
intro 13478
gen 13479
mp 12931 12948 13480
intro 13481
dne 13482
mp 12929 2224 13483
intro 13484
gen 13485
mp 12859 12918 13486
intro 13487
dne 13488
intro 13489
= 25 168
imp 13491 89
all 13492
imp 13493 89
imp 186 108
imp 13494 13495
spec 124 193 13112
spec 13496 17 13497
spec 102 1 2224
mp 102 13498 13499
mp 727 13500 2224
mp 627 13490 13501
intro 13502
intro 13503
gen 13504
mp 12879 12917 13505
mp 12862 12866 13506
intro 13507
intro 13508
intro 13509
gen 13510
gen 13511
gen 13512
gen 13513
mp 877 12849 13514
intro 13515
mp 304 2224 2224
intro 13517
intro 13518
mp 306 2224 13519
intro 13520
dne 13521
+ 5 299
= 13523 127
spec 13107 299 2224
* 5 323
+ 17 13526
= 13527 1
subst 10781 127 300 2224 10919
= 25 42
spec 15 5 2224
spec 13530 299 13531
subst 13528 300 127 13529 13532
mp 13524 13525 13533
intro 13534
mp 13109 2224 13535
intro 13536
gen 13537
mp 303 13522 13538
intro 13539
dne 13540
intro 13541
gen 13542
gen 13543
gen 13544
gen 13545
mp 844 13516 13546
intro 13547
* 6 240
s 13549
* 13550 1
* 12957 17
s 13552
= 13551 13553
imp 13554 89
all 13555
imp 13556 89
imp 4522 13557
all 13558
imp 13559 89
all 13560
imp 204 676
imp 592 13562
all 13563
* 6 457
s 13565
* 13566 1
* 11571 17
s 13568
= 13567 13569
imp 13570 89
all 13571
imp 13572 89
imp 727 13573
all 13574
imp 13575 89
all 13576
imp 13577 89
imp 13564 13578
imp 668 13579
spec 744 17 2224
spec 13580 5 13581
mp 782 13582 2224
mp 789 13583 2224
= 400 12957
imp 13585 89
all 13586
imp 13587 89
+ 12962 112
= 5 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13588 13594
imp 13595 89
imp 911 12610
imp 895 13597
all 13598
all 13599
imp 13600 89
imp 13596 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
* 323 5
s 13607
* 322 240
+ 13609 17
* 13608 13610
+ 240 13611
= 13612 329
imp 13613 89
all 13614
imp 13615 89
imp 13616 89
imp 327 13617
imp 13618 89
* 12988 112
s 13620
* 12987 494
+ 13622 127
* 13621 13623
+ 494 13624
= 13625 808
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 806 13630
imp 13631 89
imp 815 13632
imp 800 13633
all 13634
all 13635
imp 13636 89
imp 13619 13637
imp 13638 89
s 308
* 293 127
+ 13641 5
* 13640 13642
+ 127 13643
spec 13604 13644 2224
= 25 322
imp 13646 89
all 13647
imp 13648 89
imp 121 11795
spec 175 5 2224
spec 13650 293 13651
= 128 322
imp 13653 89
all 13654
imp 13655 89
= 25 127
imp 13657 89
all 13658
imp 13659 89
= 113 240
imp 13661 89
all 13662
imp 13663 89
imp 12406 121
imp 13664 13665
= 128 17
imp 13667 89
all 13668
imp 13669 89
imp 108 848
imp 13670 13671
all 13672
spec 125 5 2224
spec 13673 112 13674
spec 13666 293 13675
mp 13660 13676 2224
+ 11458 1
= 13678 322
imp 13679 89
all 13680
imp 13681 89
= 128 11458
imp 13683 89
all 13684
imp 13685 89
* 51 240
= 3510 13687
imp 13688 89
all 13689
imp 13690 89
+ 13687 1
= 13692 5
imp 13693 89
all 13694
imp 13695 89
imp 13696 12406
imp 13691 13697
= 1030 17
imp 13699 89
all 13700
imp 13701 89
imp 108 12413
imp 13702 13703
all 13704
spec 125 112 2224
spec 13705 6344 13706
spec 13698 293 13707
= 112 6344
imp 10010 12406
spec 110 112 2224
spec 13710 6344 13711
= 1 11458
spec 56 112 2224
refl 6344
law 13715
subst 13713 6344 112 13714 13716
mp 13709 13712 13717
mp 13686 13708 13718
= 13692 246
imp 13720 89
all 13721
imp 13722 89
imp 12406 13723
imp 11091 13724
= 428 241
imp 13726 89
all 13727
imp 13728 89
+ 6341 1
= 13730 502
imp 13731 89
all 13732
imp 13733 89
imp 108 13734
imp 13729 13735
all 13736
= 13730 148
imp 13738 89
all 13739
imp 13740 89
imp 108 13741
imp 782 13742
all 13743
all 13744
spec 157 51 2224
spec 13745 168 13746
spec 13737 112 13747
spec 13725 112 13748
mp 3003 13749 11100
spec 92 112 2224
mp 4348 13750 13751
mp 13682 13719 13752
mp 13656 13677 13753
mp 13649 13652 13754
mp 327 2224 13755
* 1 13642
+ 13757 127
* 13758 294
+ 13759 5
= 13644 13760
spec 13614 13758 2224
s 759
* 13763 13610
+ 240 13764
* 1 13610
+ 13766 240
* 13767 323
+ 13768 17
= 13765 13769
* 12957 1
s 13771
* 12956 457
+ 13773 5
* 13772 13774
+ 457 13775
* 1 13774
+ 13777 457
* 13778 12957
+ 13779 5
= 13776 13780
all 13781
* 12988 1
s 13783
* 12987 17
+ 13785 5
* 13784 13786
+ 17 13787
* 1 13786
+ 13789 17
* 13790 12988
+ 13791 5
= 13788 13792
all 13793
all 13794
spec 757 293 2224
spec 13795 127 13796
spec 13782 5 13797
spec 13770 1 13798
mp 13761 13762 13799
intro 13800
mp 13616 13756 13801
intro 13802
mp 13619 2224 13803
* 802 1
= 13805 13624
imp 13806 89
all 13807
imp 13808 89
* 12123 1
= 13810 5
imp 13811 89
all 13812
imp 13813 89
+ 902 5
= 13815 12160
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 12159 13820
imp 13821 89
imp 13814 13822
imp 12167 13823
+ 13773 112
* 13553 13825
= 169 12169
imp 13827 89
all 13828
imp 13829 89
+ 12174 17
= 935 13831
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
imp 13830 13836
imp 13837 89
* 12169 1
= 13839 5
imp 13840 89
all 13841
imp 13842 89
+ 935 5
= 13844 13831
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 13830 13849
imp 13850 89
imp 13843 13851
imp 13838 13852
all 13853
= 169 12741
imp 13855 89
all 13856
imp 13857 89
+ 12746 17
= 1036 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13858 13864
imp 13865 89
* 12741 1
= 13867 5
imp 13868 89
all 13869
imp 13870 89
+ 1036 5
= 13872 13859
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13858 13877
imp 13878 89
imp 13871 13879
imp 13866 13880
all 13881
all 13882
= 1179 329
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
imp 327 13888
imp 13889 89
+ 1179 5
= 13891 329
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
imp 327 13896
imp 13897 89
imp 763 13898
imp 13890 13899
all 13900
all 13901
all 13902
spec 777 457 2224
spec 13903 240 13904
spec 13883 5 13905
spec 13854 1 13906
spec 13824 13826 13907
mp 815 13908 2224
= 13805 13621
imp 13910 89
all 13911
imp 13912 89
* 458 494
s 13914
* 13915 127
s 13916
= 13810 13917
imp 13918 89
all 13919
imp 13920 89
* 13917 5
= 13810 13922
imp 13923 89
all 13924
imp 13925 89
imp 13921 13926
= 13839 17
imp 13928 89
all 13929
imp 13930 89
= 13839 69
imp 13932 89
all 13933
imp 13934 89
imp 13931 13935
all 13936
spec 612 13550 2224
spec 13937 13553 13938
spec 13927 13825 13939
= 7 457
imp 13941 89
all 13942
imp 13943 89
* 6 494
s 13945
* 13946 1
= 13947 13917
imp 13948 89
all 13949
imp 13950 89
imp 13944 13951
spec 13952 5 2224
mp 800 13953 2224
mp 13913 13940 13954
mp 13809 13909 13955
intro 13956
intro 13957
gen 13958
gen 13959
mp 13636 13804 13960
intro 13961
mp 13639 13645 13962
intro 13963
mp 13606 2224 13964
intro 13965
gen 13966
mp 13561 13584 13967
intro 13968
dne 13969
intro 13970
intro 13971
intro 13972
gen 13973
gen 13974
gen 13975
gen 13976
mp 839 13548 13977
intro 13978
mp 327 2224 2224
intro 13980
intro 13981
mp 335 2224 13982
intro 13983
dne 13984
mp 327 2224 13985
mp 333 2224 2224
intro 13987
intro 13988
mp 335 2224 13989
intro 13990
dne 13991
+ 457 17
= 13993 13589
imp 13994 89
all 13995
imp 13996 89
= 13771 17
imp 13998 89
all 13999
+ 12993 127
= 1505 14001
imp 14002 89
all 14003
imp 14004 89
* 8 12957
+ 14006 112
= 13993 14007
spec 14003 8 2224
* 18 12988
+ 14010 127
= 12663 14011
* 5 12957
+ 14013 112
subst 10603 457 14014 2224 10712
* 17 12988
+ 14016 127
+ 14017 1
= 14018 14011
* 12988 5
= 1 14020
refl 13771
law 14022
subst 14021 13771 17 2224 14023
subst 3405 17 13771 14024 3407
+ 14017 14020
= 14026 1
* 1 7525
+ 8044 112
+ 7526 14029
+ 5 14030
+ 8077 14031
+ 14028 14032
+ 1 14033
= 1 14011
= 14011 1
+ 7526 8044
+ 5 14037
+ 8077 14038
+ 14028 14039
+ 1 14040
+ 14041 112
+ 7547 6329
+ 17 14043
+ 8079 14044
+ 8808 14045
+ 5 14046
+ 14047 127
= 14048 1
+ 14040 112
+ 1 14050
+ 14046 127
+ 5 14052
= 14053 8
= 14052 1
+ 14039 112
+ 14028 14056
+ 14045 127
+ 8808 14058
+ 8808 1
= 14059 14060
= 14058 1
+ 14038 112
+ 8077 14063
+ 14044 127
+ 8079 14065
+ 8079 1
= 14066 14067
= 14065 1
+ 14037 112
+ 5 14070
+ 14043 127
+ 17 14072
= 14073 25
+ 14043 1
+ 6329 1
+ 7547 14076
= 14075 14077
+ 7684 5
+ 14079 1
+ 7684 8
= 14080 14081
all 14082
spec 23 7526 2224
spec 14083 8044 14084
spec 14078 112 14085
refl 14071
law 14087
subst 14074 14070 14030 14086 14088
+ 14044 1
+ 17 14075
= 14090 14091
+ 112 8
= 159 14093
all 14094
spec 23 5 2224
spec 14095 14037 14096
spec 14092 112 14097
subst 14069 14071 14031 14089 14098
refl 14064
law 14100
subst 14068 14063 14031 14099 14101
+ 14045 1
+ 8079 14090
= 14103 14104
+ 8225 5
+ 14106 1
+ 8225 8
= 14107 14108
all 14109
spec 23 8077 2224
spec 14110 14038 14111
spec 14105 112 14112
subst 14062 14064 14032 14102 14113
refl 14057
law 14115
subst 14061 14056 14032 14114 14116
+ 14046 1
+ 8808 14103
= 14118 14119
+ 8815 5
+ 14121 1
+ 8815 8
= 14122 14123
all 14124
spec 23 14028 2224
spec 14125 14039 14126
spec 14120 112 14127
subst 14055 14057 14033 14117 14128
refl 14051
law 14130
subst 14054 14050 14033 14129 14131
+ 14047 1
+ 5 14118
= 14133 14134
spec 23 1 2224
spec 22 14040 14136
spec 14135 112 14137
subst 14049 14051 14034 14132 14138
= 14011 10895
= 14010 1
+ 7525 240
+ 51 14142
* 13 14143
+ 5 17
+ 7517 457
+ 51 14146
* 14145 14147
= 14148 1
+ 14028 8077
+ 1 14150
+ 14151 14038
+ 8808 8079
+ 5 14153
+ 14154 14044
= 14155 1
+ 14150 14038
+ 1 14157
+ 14153 14044
+ 5 14159
= 14160 8
+ 14153 1
+ 8808 14067
= 14162 14163
spec 14125 8077 14126
spec 14164 14038 14165
refl 14158
law 14167
subst 14161 14157 14040 14166 14168
+ 14154 1
+ 5 14162
= 14170 14171
spec 22 14150 14136
spec 14172 14038 14173
subst 14156 14158 14041 14169 14174
* 1 14143
* 5 14143
+ 14176 14177
* 5 14147
* 17 14147
+ 14179 14180
= 14181 1
+ 14151 14177
+ 14154 14180
= 14184 14170
= 14180 1
* 5 14142
+ 4957 14187
* 17 51
* 17 14146
+ 14189 14190
= 14191 1
+ 5 14187
+ 17 14190
= 14194 25
+ 7517 1
* 17 14196
+ 7547 70
= 14197 14198
spec 8757 7525 8758
spec 14199 240 14200
refl 14193
law 14202
subst 14195 14187 14037 14201 14203
+ 1 14190
= 14191 14205
spec 53 5 2224
refl 14188
law 14208
subst 14206 4957 5 14207 14209
subst 14192 14193 14038 14204 14210
* 17 428
+ 14189 70
= 14212 14213
spec 8757 51 8758
spec 14214 14142 14215
subst 14186 14188 14038 14211 14216
refl 14183
law 14218
subst 14185 14177 14038 14217 14219
+ 1 14180
= 14181 14221
= 14179 1
* 1 14142
+ 52 14224
* 5 14146
+ 4957 14226
= 14227 1
+ 1 14224
+ 5 14226
= 14230 8
* 5 14196
+ 8808 59
= 14232 14233
spec 74 1 2224
spec 73 7525 14235
spec 14234 240 14236
refl 14229
law 14238
subst 14231 14224 14150 14237 14239
+ 1 14226
= 14227 14241
refl 14225
law 14243
subst 14242 52 1 3359 14244
subst 14228 14229 14151 14240 14245
* 5 428
+ 4957 59
= 14247 14248
spec 73 51 14235
spec 14249 14142 14250
subst 14223 14225 14151 14246 14251
refl 14178
law 14253
subst 14222 14176 14151 14252 14254
subst 14182 14183 14152 14220 14255
* 14145 1
+ 59 70
= 14257 14258
spec 80 1 2224
spec 79 5 14260
spec 14259 14143 14261
subst 14149 14178 14152 14256 14262
subst 14149 14152 14041 14175 14263
* 13 12957
* 14145 12988
= 14266 14257
= 12988 1
+ 14142 51
+ 14146 51
= 14270 1
+ 7525 6063
+ 7517 428
+ 51 14196
= 14273 14274
+ 7549 8
+ 7549 1
+ 5 14277
= 14276 14278
all 14279
spec 34 7525 2224
spec 14280 51 14281
spec 14275 240 14282
+ 7525 6093
+ 7517 5958
= 14285 14196
refl 14284
law 14287
subst 14286 6093 6063 6096 14288
+ 14146 1
+ 7517 1030
= 14290 14291
+ 7549 5
+ 14293 1
= 14294 14276
all 14295
spec 23 7525 2224
spec 14296 240 14297
spec 14292 51 14298
subst 14271 14284 14272 14289 14299
subst 14271 14272 14143 14283 14300
s 14142
= 1 14270
+ 14142 0
s 14304
+ 14146 0
s 14306
= 14307 193
add0 14142
law 14309
refl 14305
law 14311
subst 14308 14304 14142 14310 14312
addS 14142 0
law 14314
subst 14271 14305 14302 14313 14315
refl 14269
law 14317
subst 14303 14269 14302 14316 14318
= 12988 193
= 12987 1
* 2926 240
* 6063 457
= 14323 1
+ 240 7525
spec 6094 7525 6095
+ 13687 7525
* 51 457
+ 14328 7517
+ 1 7517
= 14329 14330
spec 56 240 2224
refl 14327
law 14333
subst 14331 13687 240 14332 14334
= 8764 8766
spec 6419 127 6420
spec 14336 240 14337
subst 14324 14327 14325 14335 14338
subst 14324 14325 14142 14326 14339
= 12987 6384
= 241 1
+ 127 51
spec 9217 51 9218
= 1 6093
= 6093 1
s 4826
= 6100 193
add0 127
law 14349
refl 14347
law 14351
subst 14348 4826 127 14350 14352
addS 127 0
law 14354
subst 14346 14347 238 14353 14355
refl 14343
law 14357
subst 14345 14343 238 14356 14358
subst 14342 14343 2926 14344 14359
refl 12956
law 14361
subst 14341 238 2926 14360 14362
subst 14321 14322 14142 14340 14363
refl 12957
law 14365
subst 14320 12956 14142 14364 14366
subst 14268 14302 14269 14319 14367
subst 14268 14269 14143 14301 14368
refl 14265
law 14370
subst 14267 12957 14143 14369 14371
= 14010 12993
spec 13530 1 13531
refl 14006
law 14375
subst 14373 8 13 14374 14376
subst 14141 14265 14144 14372 14377
subst 14141 14144 14041 14264 14378
refl 14007
law 14380
subst 14140 14006 14041 14379 14381
subst 14036 14042 14034 14139 14382
subst 14035 14007 14034 14383 14381
+ 14031 14151
+ 6329 127
+ 7547 14386
+ 17 14387
+ 14388 14154
= 14389 1
+ 8077 14030
+ 14028 14391
+ 1 14392
+ 5 14393
+ 8079 14387
+ 8808 14395
+ 5 14396
+ 17 14397
= 14398 1
+ 5 14392
+ 1 14400
+ 17 14396
+ 5 14402
= 14403 8
= 14402 1
+ 5 14391
+ 14028 14406
+ 17 14395
+ 8808 14408
= 14409 14060
+ 17 14067
+ 8079 25
= 14411 14412
+ 5 113
= 14093 14414
all 14415
spec 34 5 2224
spec 14416 8077 14417
spec 14413 14030 14418
refl 14407
law 14420
subst 14410 14406 14032 14419 14421
+ 17 14060
+ 8808 25
= 14423 14424
spec 14416 14028 14417
spec 14425 14391 14426
subst 14405 14407 14033 14422 14427
refl 14401
law 14429
subst 14404 14400 14033 14428 14430
spec 14416 1 14417
spec 32 14392 14432
subst 14399 14401 14034 14431 14433
+ 14030 14151
+ 5 14435
+ 14387 14154
+ 17 14437
= 14438 25
= 14437 1
+ 8077 14029
+ 14028 14441
+ 1 14442
+ 7526 14443
+ 8079 14386
+ 8808 14445
+ 5 14446
+ 7547 14447
= 14448 1
+ 7526 14442
+ 1 14450
+ 7547 14446
+ 5 14452
= 14453 8
= 14452 1
+ 7526 14441
+ 14028 14456
+ 7547 14445
+ 8808 14458
= 14459 14060
+ 7547 14067
+ 7547 1
+ 8079 14462
= 14461 14463
+ 7684 1
+ 5 14465
= 14081 14466
all 14467
spec 34 7526 2224
spec 14468 8077 14469
spec 14464 14029 14470
refl 14457
law 14472
subst 14460 14456 14391 14471 14473
+ 7547 14060
+ 8808 14462
= 14475 14476
spec 14468 14028 14469
spec 14477 14441 14478
subst 14455 14457 14392 14474 14479
refl 14451
law 14481
subst 14454 14450 14392 14480 14482
+ 7547 8
+ 5 14462
= 14484 14485
spec 14468 1 14469
spec 14486 14442 14487
subst 14449 14451 14393 14483 14488
+ 14029 14151
+ 7526 14490
+ 14386 14154
+ 7547 14492
= 14493 14462
= 14492 1
+ 8077 112
+ 14028 14496
+ 1 14497
+ 8044 14498
+ 8079 127
+ 8808 14500
+ 5 14501
+ 6329 14502
= 14503 1
+ 8044 14497
+ 1 14505
+ 6329 14501
+ 5 14507
= 14508 8
= 14507 1
+ 8044 14496
+ 14028 14511
+ 6329 14500
+ 8808 14513
= 14514 14060
+ 6329 14067
+ 8079 14076
= 14516 14517
+ 6449 8
+ 5 6465
= 14519 14520
all 14521
spec 34 8044 2224
spec 14522 8077 14523
spec 14518 112 14524
refl 14512
law 14526
subst 14515 14511 14441 14525 14527
+ 6329 14060
+ 8808 14076
= 14529 14530
spec 14522 14028 14523
spec 14531 14496 14532
subst 14510 14512 14442 14528 14533
refl 14506
law 14535
subst 14509 14505 14442 14534 14536
+ 6329 8
+ 5 14076
= 14538 14539
spec 14522 1 14523
spec 14540 14497 14541
subst 14504 14506 14443 14537 14542
+ 112 14151
+ 8044 14544
+ 127 14154
+ 6329 14546
= 14547 14076
= 14546 1
+ 112 14150
+ 1 14550
+ 127 14153
+ 5 14552
= 14553 8
= 14552 1
+ 112 8077
+ 14028 14556
+ 127 8079
+ 8808 14558
= 14559 14060
= 128 10895
spec 15 112 2224
spec 14561 8077 14562
refl 14557
law 14564
subst 14560 14556 14496 14563 14565
+ 127 14060
+ 8808 128
= 14567 14568
+ 240 8
+ 5 3510
= 14570 14571
all 14572
spec 34 112 2224
spec 14573 14028 14574
spec 14569 8077 14575
subst 14555 14557 14497 14566 14576
refl 14551
law 14578
subst 14554 14550 14497 14577 14579
+ 5 128
= 6493 14581
spec 14573 1 14574
spec 14582 14150 14583
subst 14549 14551 14498 14580 14584
refl 14545
law 14586
subst 14548 14544 14498 14585 14587
+ 14386 1
+ 6329 128
= 14589 14590
+ 6449 5
+ 14592 1
= 14593 14519
all 14594
spec 23 8044 2224
spec 14595 112 14596
spec 14591 14151 14597
subst 14495 14545 14499 14588 14598
subst 14495 14499 14443 14543 14599
refl 14491
law 14601
subst 14494 14490 14443 14600 14602
+ 14387 1
+ 7547 14589
= 14604 14605
spec 14083 14029 14084
spec 14606 14151 14607
subst 14440 14491 14444 14603 14608
subst 14440 14444 14393 14489 14609
refl 14436
law 14611
subst 14439 14435 14393 14610 14612
+ 14388 1
+ 17 14604
= 14614 14615
spec 14095 14030 14096
spec 14616 14151 14617
subst 14390 14436 14394 14613 14618
subst 14390 14394 14034 14434 14619
+ 14031 13771
+ 14388 14020
= 14622 14614
= 14020 1
* 14143 1
* 14147 5
= 14626 1
* 14142 1
+ 55 14628
* 14146 5
+ 358 14630
= 14631 1
+ 1 14628
+ 5 14630
= 14634 8
= 14630 1
* 7525 1
+ 14637 8086
* 7517 5
+ 14639 8088
= 14640 1
+ 14028 8086
+ 8808 8088
= 14643 14060
refl 14642
law 14645
subst 14644 8086 8077 8092 14646
= 14640 8773
= 14639 1
* 127 8077
* 240 8079
= 14651 1
* 8128 240
* 8044 1
* 5 8086
= 14654 14655
spec 85 127 8083
spec 14656 240 14657
* 8027 240
* 8008 457
= 14660 6384
= 8086 8077
spec 66 127 2224
spec 14662 1 14663
refl 14659
law 14665
subst 14661 8027 8128 14664 14666
= 1 14660
spec 8475 1 8476
spec 8011 240 14669
subst 14668 14659 14650 14670 14666
subst 14652 14659 14653 14667 14671
subst 14652 14653 14028 14658 14672
* 127 8086
* 240 8088
= 14675 8086
refl 14674
law 14677
subst 14676 8086 8077 8092 14678
spec 8982 1 8983
subst 14649 14674 14650 14679 14680
subst 14649 14650 14028 14673 14681
refl 14638
law 14683
subst 14648 14637 14028 14682 14684
subst 14641 14642 14150 14647 14685
* 14146 1
+ 8980 6383
= 14687 14688
* 14293 1
+ 9006 59
= 14690 14691
all 14692
spec 80 7525 2224
spec 14693 240 14694
spec 14689 1 14695
subst 14636 14638 14150 14686 14696
refl 14633
law 14698
subst 14635 14628 14150 14697 14699
+ 1 14630
= 14631 14701
refl 14629
law 14703
subst 14702 55 1 3361 14704
subst 14632 14633 14151 14700 14705
* 14147 1
+ 55 14687
= 14707 14708
spec 6419 14142 6420
spec 14709 1 14710
subst 14627 14629 14151 14706 14711
= 14020 64
subst 14713 12957 14143 14369 14023
subst 14624 14625 14151 14712 14714
refl 14621
law 14716
subst 14623 13771 14151 14715 14717
+ 1 14020
= 14026 14719
= 14017 1
= 14017 10895
= 14016 1
= 14016 70
refl 14013
law 14725
subst 14724 12957 14143 14369 14726
subst 14723 14177 14038 14217 14727
refl 14014
law 14729
subst 14722 14013 14038 14728 14730
subst 14721 14063 14031 14099 14731
+ 14014 13771
refl 14733
law 14734
subst 14720 14014 14031 14732 14735
subst 14027 14621 14385 14718 14736
subst 14027 14385 14034 14620 14737
subst 14027 14034 14007 14384 14738
subst 14019 13771 17 14025 14739
subst 14012 14014 457 14015 14740
mp 14008 14009 14741
intro 14742
mp 14005 2224 14743
intro 14744
gen 14745
mp 14000 2224 14746
intro 14747
dne 14748
mp 13997 2224 14749
intro 14750
gen 14751
mp 332 13992 14752
intro 14753
dne 14754
mp 768 13986 14755
intro 14756
intro 14757
intro 14758
gen 14759
gen 14760
gen 14761
gen 14762
gen 14763
mp 778 13979 14764
intro 14765
+ 9678 17
* 878 14767
+ 112 14768
= 14769 1
* 1 8287
* 112 112
* 17 14772
* 1 14773
+ 17 8287
+ 5 14775
+ 14774 14776
+ 14771 14777
+ 7513 14778
+ 64 14779
* 5 14767
+ 14781 112
* 14782 238
+ 14783 17
= 1 14784
= 14784 1
+ 14774 14775
+ 14771 14787
+ 7513 14788
+ 64 14789
+ 14790 5
* 112 127
* 5 14792
* 127 127
* 112 14794
* 5 14795
+ 112 14792
+ 14796 14797
+ 14793 14798
+ 7560 14799
+ 8224 14800
+ 14801 17
= 14802 1
+ 14789 5
+ 64 14804
+ 14800 17
+ 8224 14806
= 14807 8311
= 14806 1
+ 14788 5
+ 7513 14810
+ 14799 17
+ 7560 14812
= 14813 7589
= 14812 1
+ 14787 5
+ 14771 14816
+ 14798 17
+ 14793 14818
+ 14793 1
= 14819 14820
= 14818 1
+ 14775 5
+ 14774 14823
+ 14797 17
+ 14796 14825
+ 14796 1
= 14826 14827
= 14825 1
+ 5 8287
+ 17 14830
+ 112 25
+ 17 113
= 14832 14833
all 14582
spec 34 17 2224
spec 14835 5 14836
spec 14834 8287 14837
+ 17 8288
+ 14792 17
+ 112 14840
= 14841 113
+ 14792 1
+ 1 14792
= 14843 14844
spec 15 8287 2224
spec 14845 5 14846
refl 14839
law 14848
subst 14842 8288 14830 14847 14849
+ 14797 1
+ 112 14843
= 14851 14852
spec 6495 8287 6496
spec 14853 5 14854
subst 14829 14839 14831 14850 14855
subst 14829 14831 14776 14838 14856
refl 14824
law 14858
subst 14828 14823 14776 14857 14859
+ 14798 1
+ 14796 14851
= 14861 14862
* 240 240
* 127 14864
* 17 14865
+ 14866 5
+ 14867 1
+ 14866 8
= 14868 14869
all 14870
spec 23 14774 2224
spec 14871 14775 14872
spec 14863 5 14873
subst 14822 14824 14777 14860 14874
refl 14817
law 14876
subst 14821 14816 14777 14875 14877
+ 14799 1
+ 14793 14861
= 14879 14880
* 17 7525
+ 14882 5
+ 14883 1
+ 14882 8
= 14884 14885
all 14886
spec 23 14771 2224
spec 14887 14787 14888
spec 14881 5 14889
subst 14815 14817 14778 14878 14890
refl 14811
law 14892
subst 14814 14810 14778 14891 14893
+ 14800 1
+ 7560 14879
= 14895 14896
spec 7965 14788 7966
spec 14897 5 14898
subst 14809 14811 14779 14894 14899
refl 14805
law 14901
subst 14808 14804 14779 14900 14902
+ 14801 1
+ 8224 14895
= 14904 14905
spec 9237 14789 9238
spec 14906 5 14907
subst 14803 14805 14780 14903 14908
= 14784 42
= 14783 1
+ 14771 17
+ 64 14912
* 14913 2173
+ 14793 112
+ 8224 14915
* 14916 2926
= 14917 1
+ 64 7513
+ 14919 14788
+ 8224 7560
+ 14921 1
+ 8224 7589
= 14922 14923
spec 9237 7513 9238
spec 14924 14788 14925
* 64 2173
* 14912 2173
+ 14927 14928
* 8224 2926
* 14915 2926
+ 14930 14931
= 14932 1
+ 14919 14928
+ 14921 14931
= 14935 14922
= 14931 1
+ 14771 14774
+ 14938 14775
+ 14793 14796
+ 14940 1
+ 14793 14827
= 14941 14942
spec 14887 14774 14888
spec 14943 14775 14944
* 14771 2173
* 17 2173
+ 14946 14947
* 14793 2926
* 112 2926
+ 14949 14950
= 14951 1
+ 14938 14947
+ 14940 14950
= 14954 14941
= 14950 1
+ 14189 8287
* 112 51
+ 14958 14792
= 14959 14844
spec 53 17 2224
refl 14957
law 14962
subst 14960 14189 17 14961 14963
* 112 428
+ 14958 601
= 14965 14966
* 127 8
* 127 5
+ 14969 8027
= 14968 14970
all 14971
spec 74 17 2224
spec 14972 51 14973
spec 14967 112 14974
subst 14956 14957 14775 14964 14975
refl 14953
law 14977
subst 14955 14947 14775 14976 14978
+ 1 14950
= 14951 14980
= 14949 1
* 14771 51
* 14771 112
+ 14983 14984
* 14793 51
* 14793 127
+ 14986 14987
= 14988 1
+ 14771 14984
+ 14793 14987
= 14991 14820
= 14987 1
* 8287 112
* 1 14994
* 14792 127
* 5 14996
= 14997 59
* 14792 1
* 112 8027
= 14999 15000
* 14969 1
* 127 59
= 15002 15003
all 15004
spec 86 17 2224
spec 15005 112 15006
spec 15001 112 15007
refl 14995
law 15009
subst 14998 14994 14773 15008 15010
* 14793 1
* 5 14999
= 15012 15013
spec 85 8287 8083
spec 15014 112 15015
subst 14993 14995 14774 15011 15016
refl 14990
law 15018
subst 14992 14984 14774 15017 15019
+ 1 14987
= 14988 15021
spec 53 14771 2224
refl 14985
law 15024
subst 15022 14983 14771 15023 15025
subst 14989 14990 14938 15020 15026
* 14793 428
+ 14986 15012
= 15028 15029
* 14882 8
* 14882 5
* 14882 1
+ 15032 15033
= 15031 15034
all 15035
spec 74 14771 2224
spec 15036 51 15037
spec 15030 112 15038
subst 14982 14985 14938 15027 15039
refl 14948
law 15041
subst 14981 14946 14938 15040 15042
subst 14952 14953 14939 14979 15043
* 14915 1
+ 15012 601
= 15045 15046
* 14883 1
+ 15033 59
= 15048 15049
all 15050
spec 80 14771 2224
spec 15051 17 15052
spec 15047 2173 15053
subst 14937 14948 14939 15044 15054
subst 14937 14939 14788 14945 15055
refl 14934
law 15057
subst 14936 14928 14788 15056 15058
+ 1 14931
= 14932 15060
= 14930 1
* 64 51
+ 15063 8230
* 8224 51
+ 15065 8233
= 15066 1
+ 64 8230
+ 8224 8233
= 15069 8311
refl 15068
law 15071
subst 15070 8230 7513 8279 15072
+ 1 8233
= 15066 15074
spec 53 64 2224
refl 15064
law 15077
subst 15075 15063 64 15076 15078
subst 15067 15068 14919 15073 15079
* 8224 428
+ 15065 8275
= 15081 15082
spec 9197 51 9198
spec 15083 112 15084
subst 15062 15064 14919 15080 15085
refl 14929
law 15087
subst 15061 14927 14919 15086 15088
subst 14933 14934 14920 15059 15089
* 14916 1
+ 8275 15045
= 15091 15092
spec 8293 14912 8294
spec 15093 2173 15094
subst 14918 14929 14920 15090 15095
subst 14918 14920 14790 14926 15096
* 14913 261
* 14916 238
= 15099 15091
= 238 1
+ 112 51
spec 14561 51 14562
= 1 14343
= 14343 1
s 4793
= 14347 193
add0 112
law 15108
refl 15106
law 15110
subst 15107 4793 112 15109 15111
addS 112 0
law 15113
subst 15105 15106 261 15112 15114
refl 15102
law 15116
subst 15104 15102 261 15115 15117
subst 15101 15102 2173 15103 15118
refl 15098
law 15120
subst 15100 261 2173 15119 15121
* 1 238
= 14783 15123
= 14782 1
+ 64 14771
+ 15126 17
+ 8224 14793
+ 15128 1
+ 8224 14820
= 15129 15130
spec 9237 14771 9238
spec 15131 17 15132
= 14782 12663
= 14781 1
* 1 14830
* 5 25
+ 8224 59
= 15137 15138
spec 73 5 14235
spec 15139 8287 15140
= 14781 59
= 14767 1
= 14767 42
= 8027 8128
spec 66 112 2224
spec 15145 17 15146
refl 747
law 15148
subst 15144 657 8287 15147 15149
subst 15143 8288 14830 14847 15150
refl 750
law 15152
subst 15142 747 14830 15151 15153
subst 15135 15136 15126 15141 15154
refl 751
law 15156
subst 15134 750 15126 15155 15157
subst 15125 15127 14913 15133 15158
refl 752
law 15160
subst 15124 751 14913 15159 15161
subst 14911 15098 14914 15122 15162
subst 14911 14914 14790 15097 15163
refl 753
law 15165
subst 14910 752 14790 15164 15166
subst 14786 14791 14780 14909 15167
subst 14785 753 14780 15168 15166
+ 14774 14830
+ 14771 15170
+ 7513 15171
+ 64 15172
+ 17 15173
+ 17 14792
+ 14796 15175
+ 14793 15176
+ 7560 15177
+ 8224 15178
+ 112 15179
= 15180 1
+ 17 15172
+ 64 15182
+ 112 15178
+ 8224 15184
= 15185 8311
= 15184 1
+ 17 15171
+ 7513 15188
+ 112 15177
+ 7560 15190
= 15191 7589
= 15190 1
+ 17 15170
+ 14771 15194
+ 112 15176
+ 14793 15196
= 15197 14820
= 15196 1
+ 14774 14831
+ 112 15175
+ 14796 15201
= 15202 14827
refl 15200
law 15204
subst 15203 14831 14776 14838 15205
+ 112 14827
+ 14796 113
= 15207 15208
spec 14835 14774 14836
spec 15209 14830 15210
subst 15199 15200 14777 15206 15211
refl 15195
law 15213
subst 15198 15194 14777 15212 15214
+ 112 14820
+ 14793 113
= 15216 15217
spec 14835 14771 14836
spec 15218 15170 15219
subst 15193 15195 14778 15215 15220
refl 15189
law 15222
subst 15192 15188 14778 15221 15223
+ 112 7589
+ 7560 113
= 15225 15226
spec 14835 7513 14836
spec 15227 15171 15228
subst 15187 15189 14779 15224 15229
refl 15183
law 15231
subst 15186 15182 14779 15230 15232
+ 112 8311
+ 8224 113
= 15234 15235
spec 14835 64 14836
spec 15236 15172 15237
subst 15181 15183 14780 15233 15238
= 14769 113
= 14768 1
+ 1 6439
+ 51 15242
* 15243 14830
+ 5 7523
+ 51 15245
* 15246 15175
= 15247 1
+ 7513 14938
+ 64 15249
+ 14830 15250
+ 7560 14940
+ 8224 15252
+ 15175 15253
= 15254 1
+ 14774 8287
+ 14771 15256
+ 7513 15257
+ 64 15258
+ 5 15259
+ 14796 14792
+ 14793 15261
+ 7560 15262
+ 8224 15263
+ 17 15264
= 15265 1
+ 5 15258
+ 64 15267
+ 17 15263
+ 8224 15269
= 15270 8311
= 15269 1
+ 5 15257
+ 7513 15273
+ 17 15262
+ 7560 15275
= 15276 7589
= 15275 1
+ 5 15256
+ 14771 15279
+ 17 15261
+ 14793 15281
= 15282 14820
+ 17 14827
+ 14796 25
= 15284 15285
spec 14416 14774 14417
spec 15286 8287 15287
refl 15280
law 15289
subst 15283 15279 15170 15288 15290
+ 17 14820
+ 14793 25
= 15292 15293
spec 14416 14771 14417
spec 15294 15256 15295
subst 15278 15280 15171 15291 15296
refl 15274
law 15298
subst 15277 15273 15171 15297 15299
+ 17 7589
+ 7560 25
= 15301 15302
spec 14416 7513 14417
spec 15303 15257 15304
subst 15272 15274 15172 15300 15305
refl 15268
law 15307
subst 15271 15267 15172 15306 15308
+ 17 8311
+ 8224 25
= 15310 15311
spec 14416 64 14417
spec 15312 15258 15313
subst 15266 15268 15173 15309 15314
+ 8287 15250
+ 5 15316
+ 14792 15253
+ 17 15318
= 15319 25
= 15318 1
+ 8287 15249
+ 64 15322
+ 14792 15252
+ 8224 15324
= 15325 8311
= 15324 1
+ 8287 14938
+ 7513 15328
+ 14792 14940
+ 7560 15330
= 15331 7589
= 15330 1
+ 8287 14774
+ 14771 15334
+ 14792 14796
+ 14793 15336
= 15337 14820
spec 14845 14774 14846
refl 15335
law 15340
subst 15338 15334 15256 15339 15341
+ 14792 14820
+ 14793 14843
= 15343 15344
+ 7525 8
+ 7525 1
+ 5 15347
= 15346 15348
all 15349
spec 34 8287 2224
spec 15350 14771 15351
spec 15345 14774 15352
subst 15333 15335 15257 15342 15353
refl 15329
law 15355
subst 15332 15328 15257 15354 15356
+ 14792 7589
+ 7560 14843
= 15358 15359
spec 15350 7513 15351
spec 15360 14938 15361
subst 15327 15329 15258 15357 15362
refl 15323
law 15364
subst 15326 15322 15258 15363 15365
+ 14792 8311
+ 8224 14843
= 15367 15368
spec 15350 64 15351
spec 15369 15249 15370
subst 15321 15323 15259 15366 15371
refl 15317
law 15373
subst 15320 15316 15259 15372 15374
+ 15175 1
+ 17 14843
= 15376 15377
spec 14095 8287 14096
spec 15378 15250 15379
subst 15255 15317 15260 15375 15380
subst 15255 15260 15173 15315 15381
* 51 14830
* 15242 14830
+ 15383 15384
* 51 15175
* 15245 15175
+ 15386 15387
= 15388 1
+ 14830 15384
+ 15175 15387
= 15391 15376
= 15387 1
+ 7513 14774
+ 15126 15394
+ 7560 14796
+ 15128 15396
= 15397 1
+ 14771 15394
+ 64 15399
+ 14793 15396
+ 8224 15401
= 15402 8311
+ 14793 7589
+ 7560 14820
= 15404 15405
+ 14882 1
+ 5 15407
= 14885 15408
all 15409
spec 34 14771 2224
spec 15410 7513 15411
spec 15406 14774 15412
refl 15400
law 15414
subst 15403 15399 15249 15413 15415
spec 15131 15394 15132
subst 15398 15400 15250 15416 15417
* 6439 14830
+ 15136 15419
* 5 15175
* 7523 15175
+ 15421 15422
= 15423 1
+ 15126 15419
+ 15128 15422
= 15426 15129
= 15422 1
* 6439 5
* 6439 8287
+ 15429 15430
* 7523 17
* 7523 14792
+ 15432 15433
= 15434 1
+ 7513 15430
+ 7560 15433
= 15437 7589
= 15433 1
* 112 8287
* 1 15440
* 127 14792
* 5 15442
= 15443 59
= 15442 1
* 657 112
* 9678 127
= 15447 8128
refl 15446
law 15449
subst 15448 657 8287 15147 15450
= 1 15447
* 9678 1
* 127 601
= 15453 15454
spec 8012 17 8013
spec 15455 112 15456
subst 15452 15446 15440 15457 15450
subst 15445 15446 14994 15451 15458
subst 15445 14994 14773 15008 15459
refl 15441
law 15461
subst 15444 15440 14773 15460 15462
* 7523 1
* 5 8027
= 15464 15465
spec 85 112 8083
spec 15466 8287 15467
subst 15439 15441 14774 15463 15468
refl 15436
law 15470
subst 15438 15430 14774 15469 15471
+ 1 15433
= 15434 15473
= 15432 1
* 1 148
* 5 146
= 15477 59
spec 15145 5 15146
refl 15476
law 15480
subst 15478 148 7512 15479 15481
spec 15466 5 15467
subst 15475 15476 7513 15482 15483
refl 15431
law 15485
subst 15474 15429 7513 15484 15486
subst 15435 15436 15394 15472 15487
* 7523 25
+ 15432 15464
= 15489 15490
* 6328 8
* 6328 5
* 6328 1
+ 15493 15494
= 15492 15495
all 15496
spec 74 6439 2224
spec 15497 5 15498
spec 15491 8287 15499
subst 15428 15431 15394 15488 15500
refl 15425
law 15502
subst 15427 15419 15394 15501 15503
+ 1 15422
= 15423 15505
refl 15420
law 15507
subst 15506 15136 15126 15141 15508
subst 15424 15425 15395 15504 15509
* 15245 1
+ 59 15464
= 15511 15512
spec 79 6439 14260
spec 15513 14830 15514
subst 15393 15420 15395 15510 15515
subst 15393 15395 15250 15418 15516
refl 15390
law 15518
subst 15392 15384 15250 15517 15519
+ 1 15387
= 15388 15521
= 15386 1
* 51 8287
+ 358 15524
* 51 14792
+ 6341 15526
= 15527 1
+ 5 15524
+ 17 15526
= 15530 25
spec 56 8287 2224
refl 15529
law 15533
subst 15531 15524 8287 15532 15534
+ 1 15526
= 15527 15536
refl 15525
law 15538
subst 15537 358 5 2225 15539
subst 15528 15529 14830 15535 15540
* 51 25
+ 6341 55
= 15542 15543
spec 8205 5 8206
spec 15544 8287 15545
subst 15523 15525 14830 15541 15546
refl 15385
law 15548
subst 15522 15383 14830 15547 15549
subst 15389 15390 15251 15520 15550
* 15246 1
+ 55 15511
= 15552 15553
spec 6419 15242 6420
spec 15554 14830 15555
subst 15248 15385 15251 15551 15556
subst 15248 15251 15173 15382 15557
* 15243 747
* 15246 14767
= 15560 15552
refl 15559
law 15562
subst 15561 747 14830 15151 15563
* 1 14767
= 14768 15565
= 878 1
+ 15242 51
+ 15245 51
= 15569 1
+ 51 6439
+ 1 15571
+ 5 428
= 15573 5990
spec 34 1 2224
spec 33 51 15575
spec 15574 6439 15576
+ 6439 51
+ 1 15578
+ 7523 51
+ 5 15580
= 15581 8
+ 7523 1
+ 1 7523
= 15583 15584
spec 15 6439 2224
spec 15585 51 15586
refl 15579
law 15588
subst 15582 15578 15571 15587 15589
+ 15245 1
+ 5 15583
= 15591 15592
spec 22 6439 14136
spec 15593 51 15594
subst 15570 15579 15572 15590 15595
subst 15570 15572 15243 15577 15596
s 15242
= 1 15569
+ 15242 0
s 15600
+ 15245 0
s 15602
= 15603 193
add0 15242
law 15605
refl 15601
law 15607
subst 15604 15600 15242 15606 15608
addS 15242 0
law 15610
subst 15570 15601 15598 15609 15611
refl 15568
law 15613
subst 15599 15568 15598 15612 15614
= 878 193
= 246 1
* 2173 1
* 2926 5
= 15619 1
+ 55 601
+ 358 14969
= 15622 1
+ 1 601
+ 5 14969
= 15625 8
spec 15145 1 15146
refl 15624
law 15628
subst 15626 601 6439 15627 15629
+ 1 14969
= 15622 15631
refl 15621
law 15633
subst 15632 55 1 3361 15634
subst 15623 15624 15242 15630 15635
* 2926 1
+ 55 8027
= 15637 15638
spec 6419 112 6420
spec 15639 1 15640
subst 15620 15621 15242 15636 15641
= 246 64
refl 266
law 15644
subst 15643 261 2173 15119 15645
subst 15617 15618 15242 15642 15646
refl 746
law 15648
subst 15616 266 15242 15647 15649
subst 15567 15598 15568 15615 15650
subst 15567 15568 15243 15597 15651
refl 748
law 15653
subst 15566 746 15243 15652 15654
subst 15241 15559 15244 15564 15655
subst 15241 15244 15173 15558 15656
refl 749
law 15658
subst 15240 748 15173 15657 15659
subst 14770 15174 14780 15239 15660
subst 14770 14780 753 15169 15661
gen 15662
gen 15663
gen 15664
gen 15665
mp 758 14766 15666
intro 15667
imp 727 13557
all 15669
imp 15670 89
all 15671
imp 15672 89
imp 204 15673
all 15674
spec 15674 1 2224
spec 92 1 2224
mp 92 15676 15677
intro 15678
imp 278 13557
all 15680
imp 15681 89
all 15682
imp 15683 89
imp 234 15684
imp 15674 15685
all 15686
imp 2115 736
all 15688
imp 15689 89
all 15690
imp 15691 89
imp 97 15692
ind 15674
* 6 112
s 15695
* 15696 1
* 294 0
s 15698
= 15697 15699
imp 15700 89
all 15701
imp 15702 89
imp 2115 15703
all 15704
spec 15690 0 2224
spec 181 1 2224
imp 97 186
imp 376 15708
all 9592
spec 125 193 2224
spec 15710 0 15711
spec 15709 1 15712
mp 2115 15713 2224
spec 97 1 2224
mp 97 15714 15715
mp 180 15707 15716
intro 15717
dne 15718
intro 15719
gen 15720
mp 15705 15706 15721
intro 15722
intro 15723
mp 15693 15694 15724
spec 13496 5 13497
mp 102 15726 13499
mp 234 15727 2224
mp 204 2224 15728
* 12988 17
s 15730
= 13567 15731
imp 15732 89
all 15733
imp 15734 89
imp 4596 15735
all 15736
imp 15737 89
all 15738
imp 15739 89
* 688 5
= 15741 13772
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
all 15746
* 802 5
= 15748 13784
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
imp 4522 15755
imp 4348 15756
imp 12986 15757
imp 2299 15758
imp 12548 13032
imp 592 15760
all 15761
* 897 5
s 13810
= 15763 15764
imp 15765 89
all 15766
imp 15767 89
imp 15768 89
all 15769
imp 15770 89
imp 234 15771
imp 13109 15772
imp 15762 15773
imp 2375 15774
all 15775
= 59 902
imp 15777 89
all 15778
imp 15779 89
imp 672 15780
imp 592 15781
all 15782
* 930 5
* 12268 1
s 15785
= 15784 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
imp 234 15793
imp 683 15794
imp 15783 15795
imp 2445 15796
all 15797
all 15798
spec 704 112 2224
spec 15799 17 15800
spec 15776 17 15801
spec 15759 5 15802
mp 668 15803 2224
mp 679 15804 2224
spec 92 17 2224
mp 4292 15805 15806
mp 952 15807 2224
= 7 241
imp 15809 89
all 15810
imp 15811 89
* 13915 17
s 15813
= 13947 15814
imp 15815 89
all 15816
imp 15817 89
imp 15812 15818
all 15819
imp 15820 89
all 15821
imp 15822 89
= 7 458
imp 15824 89
all 15825
imp 15826 89
* 13249 1
* 13280 17
s 15829
= 15828 15830
imp 15831 89
all 15832
imp 15833 89
imp 15827 15834
all 15835
imp 15836 89
all 15837
imp 15838 89
* 127 15814
+ 15840 17
* 13915 15841
s 15842
= 13947 15843
imp 15844 89
all 15845
imp 15846 89
imp 15812 15847
all 15848
* 17 13772
+ 15850 1
spec 15837 15851 2224
* 930 1
= 15853 5
imp 15854 89
all 15855
imp 15856 89
s 14020
* 13621 15858
* 112 15858
+ 15860 5
* 12988 15861
s 15862
= 1 15843
* 13915 1
s 15865
* 127 15866
+ 15867 1
* 13915 15868
s 15869
* 13917 15866
= 15870 15871
* 13280 1
s 15873
* 5 15874
+ 15875 1
* 13280 15876
s 15877
* 13280 5
s 15879
* 15880 15874
= 15878 15881
all 15882
spec 715 12988 2224
spec 15883 112 15884
spec 15872 5 15885
refl 15863
law 15887
subst 15864 15863 15859 15886 15888
imp 4597 89
* 13917 15814
= 13947 15891
imp 15892 89
all 15893
imp 15894 89
* 13280 240
s 15896
= 15853 15897
imp 15898 89
all 15899
imp 15900 89
* 15897 5
= 15853 15902
imp 15903 89
all 15904
imp 15905 89
imp 15901 15906
= 13867 17
imp 15908 89
all 15909
imp 15910 89
= 13867 69
imp 15912 89
all 15913
imp 15914 89
imp 15911 15915
all 15916
* 193 457
s 15918
spec 612 15919 2224
spec 15917 13621 15920
spec 15907 15858 15921
= 7 240
imp 15923 89
all 15924
imp 15925 89
= 15828 15897
imp 15927 89
all 15928
imp 15929 89
imp 13944 15930
spec 15931 1 2224
spec 210 1 2224
spec 209 127 15933
spec 615 1 2224
spec 614 127 15935
mp 15812 15936 2224
mp 3399 15934 15937
mp 15890 15938 2224
mp 15926 15932 15939
mp 13951 15922 15940
mp 15895 2224 15941
intro 15942
* 13280 112
s 15944
* 15897 15945
= 15828 15946
imp 15947 89
all 15948
imp 15949 89
subst 4553 1 127 2224 4606
* 458 902
s 15952
* 15953 1
= 15954 5
imp 15955 89
all 15956
imp 15957 89
* 15858 13621
= 1 15891
* 13917 1
* 1 13917
= 15961 15962
spec 66 13621 2224
spec 15963 15858 15964
refl 15859
law 15966
subst 15960 15859 15959 15965 15967
* 12238 1
= 15969 15814
imp 15970 89
all 15971
imp 15972 89
= 15954 15945
imp 15974 89
all 15975
imp 15976 89
* 15945 5
= 15954 15978
imp 15979 89
all 15980
imp 15981 89
imp 15977 15982
* 1022 935
s 15984
* 15985 1
= 15986 17
imp 15987 89
all 15988
imp 15989 89
= 15986 69
imp 15991 89
all 15992
imp 15993 89
imp 15990 15994
all 15995
spec 612 12209 2224
spec 15996 15858 15997
spec 15983 13621 15998
* 12209 17
= 16000 15858
spec 15971 17 2224
mp 16001 16002 2224
intro 16003
mp 15973 15999 16004
subst 15958 15959 15859 15968 16005
subst 15950 127 1 15951 16006
mp 15895 2224 16007
intro 16008
mp 15890 15943 16009
intro 16010
dne 16011
subst 15857 15859 15863 15889 16012
intro 16013
gen 16014
mp 15849 15852 16015
intro 16016
mp 15839 2224 16017
intro 16018
gen 16019
mp 15744 2224 16020
intro 16021
dne 16022
mp 15823 2224 16023
intro 16024
gen 16025
mp 15747 15808 16026
intro 16027
dne 16028
mp 15740 2224 16029
intro 16030
gen 16031
mp 15672 15729 16032
intro 16033
dne 16034
intro 16035
intro 16036
gen 16037
mp 15687 15725 16038
mp 15675 15679 16039
intro 16040
intro 16041
gen 16042
gen 16043
mp 745 15668 16044
intro 16045
s 148
* 17 16047
+ 16048 5
* 112 16049
s 16050
= 16051 1
* 17 17
* 5 16053
* 1 16054
+ 8322 8224
+ 16055 16056
+ 51 16057
s 657
* 16059 16047
= 1 16060
= 16060 1
+ 51 8224
+ 51 8322
* 16063 16064
+ 51 8287
+ 51 7512
* 16066 16067
= 16068 1
+ 16055 8224
+ 16064 16070
* 5 14773
+ 16072 8287
+ 16067 16073
= 16074 1
+ 8322 16070
+ 51 16076
+ 7512 16073
+ 51 16078
= 16079 428
+ 16072 1
+ 7512 16081
+ 7512 1
+ 16072 16083
= 16082 16084
+ 7559 8
+ 7559 1
+ 5 16087
= 16086 16088
all 16089
spec 34 8322 2224
spec 16090 16055 16091
spec 16085 8224 16092
refl 16077
law 16094
subst 16080 16076 16057 16093 16095
+ 16067 1
+ 51 16083
= 16097 16098
spec 5992 8322 5993
spec 16099 16070 16100
subst 16075 16077 16058 16096 16101
* 51 16064
* 8224 16064
+ 16103 16104
* 51 16067
* 8287 16067
+ 16106 16107
= 16108 1
+ 16064 16104
+ 16067 16107
= 16111 16097
= 16107 1
+ 8224 16055
+ 8287 1
+ 1 8287
= 16115 16116
spec 15 8224 2224
spec 16117 16055 16118
* 8224 8322
+ 15065 16120
* 8287 51
* 8287 7512
+ 16122 16123
= 16124 1
+ 8224 16120
+ 8287 16123
= 16127 16115
= 16123 1
* 1 16053
* 5 16130
* 5 14772
* 17 16132
= 16133 1
* 64 16053
spec 8277 16053 8278
* 59 16053
* 69 14772
* 1 14772
= 16138 16139
refl 16137
law 16141
subst 16140 59 64 8325 16142
= 1 16138
spec 84 16053 8330
subst 16144 16137 16131 16145 16142
subst 16134 16137 16135 16143 16146
subst 16134 16135 16055 16136 16147
* 17 8322
* 5 16149
* 112 7512
* 17 16151
= 16152 70
= 16151 1
* 8322 17
* 7512 1
* 5 601
= 16156 16157
spec 85 17 8083
spec 16158 17 16159
* 70 17
* 148 112
= 16162 6439
spec 10041 1 10042
refl 16161
law 16165
subst 16163 70 8322 16164 16166
= 1 16162
spec 15005 1 15006
spec 8051 17 16169
subst 16168 16161 16149 16170 16166
subst 16154 16161 16155 16167 16171
subst 16154 16155 16130 16160 16172
refl 16150
law 16174
subst 16153 16149 16130 16173 16175
spec 10050 8322 10051
subst 16129 16150 16131 16176 16177
subst 16129 16131 16055 16148 16178
refl 16126
law 16180
subst 16128 16120 16055 16179 16181
+ 1 16123
= 16124 16183
spec 53 8224 2224
refl 16121
law 16186
subst 16184 15065 8224 16185 16187
subst 16125 16126 16114 16182 16188
* 8287 428
+ 16122 8290
= 16190 16191
* 14792 8
* 14792 5
+ 16194 14999
= 16193 16195
all 16196
spec 74 8224 2224
spec 16197 51 16198
spec 16192 8322 16199
subst 16113 16121 16114 16189 16200
subst 16113 16114 16070 16119 16201
refl 16110
law 16203
subst 16112 16104 16070 16202 16204
+ 1 16107
= 16108 16206
= 16106 1
* 51 8322
+ 9640 16209
* 51 7512
+ 9640 16211
= 16212 1
+ 51 16209
+ 51 16211
= 16215 428
spec 56 8322 2224
refl 16214
law 16218
subst 16216 16209 8322 16217 16219
+ 1 16211
= 16212 16221
refl 16210
law 16223
subst 16222 9640 51 9641 16224
subst 16213 16214 16064 16220 16225
* 51 428
+ 9640 55
= 16227 16228
spec 8205 51 8206
spec 16229 8322 16230
subst 16208 16210 16064 16226 16231
refl 16105
law 16233
subst 16207 16103 16064 16232 16234
subst 16109 16110 16071 16205 16235
* 16066 1
+ 55 8290
= 16237 16238
spec 6419 8224 6420
spec 16239 16064 16240
subst 16069 16105 16071 16236 16241
subst 16069 16071 16058 16102 16242
* 16063 706
* 16066 16047
= 16245 16237
= 16047 1
+ 8322 51
+ 1 7512
= 16083 16249
spec 15 8322 2224
spec 16250 51 16251
s 8322
+ 7512 51
= 1 16254
= 16254 1
+ 8322 0
s 16257
+ 7512 0
s 16259
= 16260 193
add0 8322
law 16262
refl 16258
law 16264
subst 16261 16257 8322 16263 16265
addS 8322 0
law 16267
subst 16256 16258 16253 16266 16268
refl 16248
law 16270
subst 16255 16248 16253 16269 16271
= 16047 193
refl 706
law 16274
subst 16273 70 8322 16164 16275
subst 16247 16253 16248 16272 16276
subst 16247 16248 16064 16252 16277
refl 16244
law 16279
subst 16246 706 16064 16278 16280
* 1 16047
= 16060 16282
= 16059 1
+ 8224 51
spec 16117 51 16118
s 8224
+ 8287 51
= 1 16288
= 16288 1
+ 8224 0
s 16291
+ 8287 0
s 16293
= 16294 193
add0 8224
law 16296
refl 16292
law 16298
subst 16295 16291 8224 16297 16299
addS 8224 0
law 16301
subst 16290 16292 16287 16300 16302
refl 16285
law 16304
subst 16289 16285 16287 16303 16305
= 16059 193
refl 711
law 16308
subst 16307 69 8224 10043 16309
subst 16284 16287 16285 16306 16310
subst 16284 16285 16063 16286 16311
refl 712
law 16313
subst 16283 711 16063 16312 16314
subst 16062 16244 16065 16281 16315
subst 16062 16065 16058 16243 16316
subst 16061 712 16058 16317 16314
+ 16057 51
+ 7512 8287
+ 16072 16320
+ 16321 51
= 16322 1
+ 51 16056
+ 16055 16324
+ 16072 428
+ 51 16081
= 16326 16327
* 17 14795
+ 16329 8
+ 16329 1
+ 5 16331
= 16330 16332
all 16333
spec 34 16055 2224
spec 16334 51 16335
spec 16328 16056 16336
+ 16056 51
+ 16055 16338
+ 16320 51
+ 16072 16340
= 16341 16081
= 16340 1
+ 8322 16063
+ 7512 428
= 16345 16098
spec 16090 51 16091
spec 16346 8224 16347
+ 8322 16285
+ 7512 16288
= 16350 16083
refl 16349
law 16352
subst 16351 16285 16063 16286 16353
+ 16320 1
+ 7512 16115
= 16355 16356
+ 7559 5
+ 16358 1
= 16359 16086
all 16360
spec 23 8322 2224
spec 16361 8224 16362
spec 16357 51 16363
subst 16343 16349 16344 16354 16364
subst 16343 16344 16324 16348 16365
refl 16339
law 16367
subst 16342 16338 16324 16366 16368
+ 16321 1
+ 16072 16355
= 16370 16371
+ 16329 5
+ 16373 1
= 16374 16330
all 16375
spec 23 16055 2224
spec 16376 16056 16377
spec 16372 51 16378
subst 16323 16339 16325 16369 16379
subst 16323 16325 16058 16337 16380
s 16057
= 1 16322
+ 16057 0
s 16384
+ 16321 0
s 16386
= 16387 193
add0 16057
law 16389
refl 16385
law 16391
subst 16388 16384 16057 16390 16392
addS 16057 0
law 16394
subst 16323 16385 16382 16393 16395
refl 16319
law 16397
subst 16383 16319 16382 16396 16398
= 16051 193
= 16050 1
* 1 8224
+ 16402 5
+ 1 16403
* 17 16404
* 5 8287
+ 16406 17
+ 5 16407
* 112 16408
= 16409 1
* 17 16403
+ 70 16411
* 112 16407
+ 148 16413
= 16414 1
+ 8322 16411
+ 7512 16413
= 16417 16083
= 16413 1
* 17 16402
+ 16420 69
* 112 16406
+ 16422 657
= 16423 1
+ 16055 69
+ 16072 657
= 16426 16081
refl 16425
law 16428
subst 16427 69 8224 10043 16429
+ 1 657
= 16423 16431
= 16422 1
* 17 8224
* 1 16434
* 5 15440
= 16436 59
= 15440 1
* 8224 17
spec 10050 17 10051
* 69 17
= 15446 6439
refl 16441
law 16443
subst 16442 69 8224 10043 16444
= 1 15446
* 657 1
* 112 70
= 16447 16448
spec 15005 5 15006
spec 16449 17 16450
subst 16446 16441 16434 16451 16444
subst 16438 16441 16439 16445 16452
subst 16438 16439 16054 16440 16453
refl 16435
law 16455
subst 16437 16434 16054 16454 16456
* 8322 8224
spec 16158 8224 16159
* 70 8224
* 148 8287
= 16461 14771
refl 16460
law 16463
subst 16462 70 8322 16164 16464
= 1 16461
spec 8051 8224 16169
subst 16466 16460 16420 16467 16464
subst 16433 16460 16458 16465 16468
subst 16433 16458 16435 16459 16469
subst 16433 16435 16055 16457 16470
refl 16421
law 16472
subst 16432 16420 16055 16471 16473
subst 16424 16425 16070 16430 16474
+ 16406 1
* 112 16476
+ 16422 601
= 16477 16478
spec 14972 16402 14973
spec 16479 5 16480
subst 16419 16421 16070 16475 16481
refl 16416
law 16483
subst 16418 16411 16070 16482 16484
+ 1 16413
= 16414 16486
refl 16412
law 16488
subst 16487 70 8322 16164 16489
subst 16415 16416 16076 16485 16490
spec 14972 1 14973
spec 8756 16403 16492
subst 16410 16412 16076 16491 16493
subst 16410 16076 16057 16093 16494
= 16050 601
= 16049 1
+ 16403 1
+ 16407 5
= 16499 1
+ 16402 13
+ 16406 8
+ 5 16476
= 16502 16503
* 17 14792
+ 16505 8
+ 16505 1
+ 5 16507
= 16506 16508
all 16509
spec 34 16402 2224
spec 16510 1 16511
spec 16504 5 16512
+ 16402 8
+ 16406 18
= 16515 16476
refl 16514
law 16517
subst 16516 8 13 14374 16518
+ 16407 1
+ 16406 25
= 16520 16521
+ 16505 5
+ 16523 1
= 16524 16506
all 16525
spec 23 16402 2224
spec 16526 5 16527
spec 16522 1 16528
subst 16500 16514 16501 16519 16529
subst 16500 16501 16404 16513 16530
= 16049 13
= 16048 1
* 5 16064
* 17 16067
= 16535 1
+ 5 16402
spec 13530 16402 13531
* 5 8322
+ 4957 16539
* 17 7512
+ 14189 16541
= 16542 1
+ 5 16539
+ 17 16541
= 16545 25
= 16541 1
* 64 17
spec 8277 17 8278
* 59 17
* 69 112
= 16551 6439
refl 16550
law 16553
subst 16552 59 64 8325 16554
= 1 16551
spec 84 17 8330
subst 16556 16550 16539 16557 16554
subst 16547 16550 16548 16555 16558
subst 16547 16548 16402 16549 16559
refl 16544
law 16561
subst 16546 16539 16402 16560 16562
+ 1 16541
= 16542 16564
refl 16540
law 16566
subst 16565 4957 5 14207 16567
subst 16543 16544 16537 16563 16568
spec 14214 8322 14215
subst 16536 16540 16537 16569 16570
subst 16536 16537 16403 16538 16571
= 16048 70
refl 707
law 16574
subst 16573 706 16064 16278 16575
subst 16533 16534 16403 16572 16576
refl 708
law 16578
subst 16532 707 16403 16577 16579
subst 16497 16498 16404 16531 16580
refl 709
law 16582
subst 16496 708 16404 16581 16583
subst 16401 16405 16057 16495 16584
refl 710
law 16586
subst 16400 709 16057 16585 16587
subst 16052 16382 16319 16399 16588
subst 16052 16319 16058 16381 16589
subst 16052 16058 712 16318 16590
gen 16591
gen 16592
gen 16593
mp 716 16046 16594
intro 16595
* 11571 5
* 12209 1
s 16598
= 16597 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
= 58 240
imp 16607 89
all 16608
spec 12985 193 2224
spec 432 1 2224
mp 432 16610 16611
imp 848 186
imp 12853 16613
spec 15710 17 15711
spec 16614 112 16615
+ 193 5
= 16617 17
spec 725 5 2224
+ 6 17
= 16620 1
+ 51 13
+ 168 5
= 1 16623
= 16623 1
+ 51 17
+ 16626 5
= 16627 1
+ 51 18
= 16629 428
refl 5990
law 16631
subst 16630 8 13 14374 16632
+ 16626 1
+ 51 25
= 16634 16635
spec 5992 5 5993
spec 16636 1 16637
subst 16628 5990 16622 16633 16638
= 16623 13
= 168 1
spec 13530 51 13531
+ 17 51
= 1 16643
= 16643 1
s 4785
= 16646 193
refl 2859
law 16648
subst 16647 2858 5 4952 16649
addS 5 0
law 16651
subst 16645 2859 6 16650 16652
refl 2853
law 16654
subst 16644 2853 6 16653 16655
subst 16641 2853 5988 16642 16656
refl 7
law 16658
subst 16640 6 5988 16657 16659
subst 16625 5989 16622 16639 16660
subst 16624 7 16622 16661 16659
+ 428 5
spec 5992 1 5993
spec 5991 5 16664
= 16620 42
refl 16617
law 16667
subst 16666 193 428 2872 16668
subst 16621 16663 16622 16665 16669
subst 16621 16622 7 16662 16670
subst 16621 7 17 2224 16671
mp 16618 16619 16672
intro 16673
mp 727 16616 16674
mp 1311 16675 2224
mp 4522 16612 16676
* 13131 5
s 15969
= 16678 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
* 11571 1
* 11570 11570
* 11570 16688
s 16689
= 16687 16690
imp 16691 89
all 16692
= 428 11570
imp 16694 89
all 16695
imp 16696 89
spec 655 684 2224
spec 11097 240 11098
mp 3003 16699 11100
mp 2375 16700 2224
mp 16697 16698 16701
* 241 902
s 16703
* 16704 5
s 15954
= 16705 16706
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
all 16711
imp 16712 89
* 238 17
* 238 13130
* 16714 16715
+ 16716 5
* 13131 16717
= 16718 16679
imp 16719 89
all 16720
imp 16721 89
* 261 11570
* 10866 16723
+ 16724 1
spec 16711 16725 2224
* 11571 16725
* 12209 16724
s 16728
= 16727 16729
spec 16720 16724 2224
= 16718 1
* 11571 16724
+ 16733 16687
* 13131 16716
+ 16735 16678
= 16736 1
+ 16733 16690
* 13130 13130
* 13130 16739
s 16740
+ 16735 16741
= 16742 1
* 801 16724
s 16744
+ 16733 16745
* 12122 16716
s 16747
+ 16735 16748
= 16749 1
+ 11571 801
* 16751 16724
s 16752
+ 13131 12122
* 16754 16716
s 16755
* 1 16716
s 16757
= 16756 16758
= 1 12238
= 12238 1
+ 261 168
* 16762 457
s 16763
+ 238 261
* 16765 494
s 16766
= 16767 1
+ 11570 801
s 16769
= 1 16754
+ 13131 1
+ 13130 1
s 16773
= 16772 16774
spec 11 11570 2224
spec 16775 801 16776
refl 16751
law 16778
subst 16771 16751 16770 16777 16779
= 16767 193
* 16765 1
+ 249 266
= 16782 16783
+ 241 5
* 16785 1
+ 5093 59
= 16786 16787
all 16788
spec 80 261 2224
spec 16789 168 16790
spec 16784 457 16791
refl 16764
law 16793
subst 16781 16763 16769 16792 16794
subst 16768 16770 16751 16780 16795
s 6374
= 12238 16797
s 1740
= 1 16765
addS 261 17
law 16801
refl 16762
law 16803
subst 16800 16762 16799 16802 16804
= 241 193
+ 238 112
= 1 16807
refl 1740
law 16809
subst 16808 1740 127 2224 16810
refl 238
law 16812
subst 16806 127 1740 16811 16813
subst 14342 16799 16762 16805 16814
refl 12209
law 16816
subst 16798 238 16762 16815 16817
subst 16761 16764 16751 16796 16818
subst 16760 12209 16751 16819 16817
refl 16753
law 16821
subst 16759 16751 12209 16820 16822
+ 16733 16744
s 16824
+ 16735 16747
s 16826
= 16827 193
= 1 16755
* 16754 1
* 13131 1
* 12122 1
+ 16831 16832
= 16830 16833
+ 16704 5
* 16835 1
* 16704 1
+ 16837 59
= 16836 16838
all 16839
spec 80 11571 2224
spec 16840 801 16841
spec 16834 16724 16842
refl 16752
law 16844
subst 16829 16752 16824 16843 16845
refl 16825
law 16847
subst 16828 16824 16752 16846 16848
addS 16733 16744
law 16850
subst 16750 16825 16753 16849 16851
subst 16750 16753 16729 16823 16852
+ 16735 193
= 16742 16854
= 1 16747
= 16747 1
* 168 10866
* 457 16723
* 16858 16859
* 494 16715
* 1 16861
= 16862 16740
* 261 16714
= 1 16864
= 16864 1
* 261 377
* 238 11313
= 16868 249
refl 16867
law 16870
subst 16869 377 457 2224 16871
+ 16406 7512
+ 8224 16873
+ 5 16874
= 1 16868
= 16868 1
+ 5 8224
* 2173 16878
* 2926 14775
= 16880 1
+ 16878 16873
+ 14775 1
+ 17 16115
= 16883 16884
spec 14095 8224 14096
spec 16885 16873 16886
* 51 16878
* 112 16878
+ 16888 16889
* 51 14775
* 127 14775
+ 16891 16892
= 16893 1
+ 16878 16889
+ 14775 16892
= 16896 16883
= 16892 1
+ 7512 16406
+ 1 7559
= 16087 16900
spec 15 7512 2224
spec 16901 16406 16902
* 112 8224
+ 148 16904
* 127 8287
+ 146 16906
= 16907 1
+ 7512 16904
+ 7559 16906
= 16910 16087
= 16906 1
* 5 657
* 17 9678
= 16914 70
refl 16913
law 16916
subst 16915 657 8287 15147 16917
* 7512 17
* 7559 1
* 17 8027
= 16920 16921
spec 8052 112 8053
spec 16922 17 16923
* 148 17
* 146 112
= 16926 6439
refl 16925
law 16928
subst 16927 148 7512 15479 16929
= 1 16926
* 146 1
* 127 70
= 16932 16933
spec 8012 5 8013
spec 16934 17 16935
subst 16931 16925 16904 16936 16929
subst 16912 16925 16919 16930 16937
subst 16912 16919 16913 16924 16938
subst 16912 16913 16406 16918 16939
refl 16909
law 16941
subst 16911 16904 16406 16940 16942
+ 1 16906
= 16907 16944
refl 16905
law 16946
subst 16945 148 7512 15479 16947
subst 16908 16909 16899 16943 16948
* 127 25
+ 146 8027
= 16950 16951
* 240 8
+ 8008 8086
= 16953 16954
all 16955
spec 74 112 2224
spec 16956 5 16957
spec 16952 8224 16958
subst 16898 16905 16899 16949 16959
subst 16898 16899 16873 16903 16960
refl 16895
law 16962
subst 16897 16889 16873 16961 16963
+ 1 16892
= 16893 16965
= 16891 1
* 51 8224
+ 358 16968
+ 6341 15524
= 16970 1
+ 5 16968
+ 17 15524
= 16973 25
spec 56 8224 2224
refl 16972
law 16976
subst 16974 16968 8224 16975 16977
+ 1 15524
= 16970 16979
refl 16969
law 16981
subst 16980 358 5 2225 16982
subst 16971 16972 16878 16978 16983
spec 15544 8224 15545
subst 16967 16969 16878 16984 16985
refl 16890
law 16987
subst 16966 16888 16878 16986 16988
subst 16894 16895 16882 16964 16989
spec 15639 16878 15640
subst 16881 16890 16882 16990 16991
subst 16881 16882 16875 16887 16992
* 2173 377
* 2926 11313
= 16995 15637
= 11313 1
* 16626 5
* 2173 17
= 16999 1
+ 358 69
+ 6341 657
= 17002 1
+ 5 69
+ 17 657
= 17005 25
refl 17004
law 17007
subst 17006 69 8224 10043 17008
= 17002 16431
refl 17001
law 17011
subst 17010 358 5 2225 17012
subst 17003 17004 16878 17009 17013
= 15618 15621
spec 6419 17 6420
spec 17015 5 17016
subst 17000 17001 16878 17014 17017
= 11313 8322
= 261 1
spec 12664 51 12665
= 1 15102
= 15102 1
= 15106 193
add0 17
law 17025
refl 16646
law 17027
subst 17024 4785 17 17026 17028
addS 17 0
law 17030
subst 17023 16646 168 17029 17031
refl 16643
law 17033
subst 17022 16643 168 17032 17034
subst 17020 16643 16626 17021 17035
refl 377
law 17037
subst 17019 168 16626 17036 17038
subst 16997 16998 16878 17018 17039
refl 16994
law 17041
subst 16996 377 16878 17040 17042
* 1 11313
= 16868 17044
subst 17045 261 2173 15119 16871
subst 16877 16994 16879 17043 17046
subst 16877 16879 16875 16993 17047
subst 16876 16867 16875 17048 16871
+ 5 7512
* 16626 17050
+ 17 7559
* 2173 17052
= 17053 1
+ 8224 16406
+ 17050 17055
+ 8287 16505
+ 17052 17057
= 17058 1
+ 7512 17055
+ 5 17060
+ 7559 17057
+ 17 17062
= 17063 25
= 17062 1
+ 8224 16899
+ 7559 16505
+ 8287 17067
= 17068 16115
refl 17066
law 17070
subst 17069 16899 16873 16903 17071
+ 7559 16115
+ 8287 16087
= 17073 17074
+ 7514 8
+ 7514 1
+ 5 17077
= 17076 17078
all 17079
spec 34 7512 2224
spec 17080 8224 17081
spec 17075 16406 17082
subst 17065 17066 16874 17072 17083
refl 17061
law 17085
subst 17064 17060 16874 17084 17086
+ 17052 1
+ 17 16087
= 17088 17089
spec 14095 7512 14096
spec 17090 17055 17091
subst 17059 17061 16875 17087 17092
* 51 17050
* 17 17050
+ 17094 17095
* 51 17052
* 112 17052
+ 17097 17098
= 17099 1
+ 17050 17095
+ 17052 17098
= 17102 17088
= 17098 1
+ 69 16541
* 112 7559
+ 657 17106
= 17107 1
+ 8224 16541
+ 8287 17106
= 17110 16115
= 17106 1
* 8224 112
spec 10050 112 10051
* 657 127
= 17115 8128
refl 16551
law 17117
subst 17116 69 8224 10043 17118
= 1 17115
spec 16449 112 16450
subst 17120 16551 16541 17121 17118
subst 17112 16551 17113 17119 17122
subst 17112 17113 16406 17114 17123
refl 17109
law 17125
subst 17111 16541 16406 17124 17126
+ 1 17106
= 17107 17128
refl 17105
law 17130
subst 17129 69 8224 10043 17131
subst 17108 17109 17055 17127 17132
* 112 25
+ 657 601
= 17134 17135
spec 14972 5 14973
spec 17136 7512 17137
subst 17104 17105 17055 17133 17138
refl 17101
law 17140
subst 17103 17095 17055 17139 17141
+ 1 17098
= 17099 17143
= 17097 1
+ 358 16211
* 51 7559
+ 6341 17147
= 17148 1
+ 5 16211
+ 17 17147
= 17151 25
spec 56 7512 2224
refl 17150
law 17154
subst 17152 16211 7512 17153 17155
+ 1 17147
= 17148 17157
refl 17146
law 17159
subst 17158 358 5 2225 17160
subst 17149 17150 17050 17156 17161
spec 15544 7512 15545
subst 17145 17146 17050 17162 17163
refl 17096
law 17165
subst 17144 17094 17050 17164 17166
subst 17100 17101 17056 17142 17167
spec 17015 17050 17016
subst 17054 17096 17056 17168 17169
subst 17054 17056 16875 17093 17170
* 16626 10866
* 2173 16714
= 17173 15618
= 16714 1
* 2173 5
* 2926 17
= 17177 1
+ 358 148
+ 6341 146
= 17180 1
+ 5 148
+ 17 146
= 17183 25
refl 17182
law 17185
subst 17184 148 7512 15479 17186
+ 1 146
= 17180 17188
refl 17179
law 17190
subst 17189 358 5 2225 17191
subst 17181 17182 17050 17187 17192
spec 15639 5 15640
subst 17178 17179 17050 17193 17194
= 16714 8322
refl 10866
law 17197
subst 17196 261 2173 15119 17198
subst 17175 17176 17050 17195 17199
refl 17172
law 17201
subst 17174 10866 17050 17200 17202
* 1 16714
= 16864 17204
refl 16858
law 17206
subst 17205 168 16626 17036 17207
subst 16866 17172 17051 17203 17208
subst 16866 17051 16875 17171 17209
subst 16866 16875 16867 17049 17210
subst 16866 16867 11570 16872 17211
subst 16865 16858 11570 17212 17207
* 13130 1
= 17214 16740
= 1 16861
= 16861 1
* 457 261
* 17218 11570
* 494 238
* 17220 13130
* 1 13130
= 17221 17222
spec 6375 261 6376
refl 17219
law 17225
subst 17223 17218 11570 17224 17226
= 1 17221
* 17220 1
* 494 249
= 17229 17230
spec 8495 261 8496
spec 17231 11570 17232
subst 17228 17219 16859 17233 17226
subst 17217 17219 16688 17227 17234
refl 16859
law 17236
subst 17216 16859 16688 17235 17237
refl 16689
law 17239
subst 17215 16688 16859 17238 17240
subst 16863 11570 16858 17213 17241
* 16714 1
* 12122 17243
* 16864 6373
= 17244 17245
* 12168 59
* 246 8606
= 17247 17248
all 17249
* 6314 59
* 502 70
= 17251 17252
all 17253
all 17254
spec 663 168 2224
spec 17255 457 17256
spec 17250 10866 17257
spec 17246 16723 17258
subst 16857 16860 16689 17242 17259
refl 16744
law 17261
subst 16856 16744 16689 17260 17262
refl 16738
law 17264
subst 16855 16689 16744 17263 17265
subst 16743 16746 16729 16853 17266
+ 16735 1
= 16736 17268
refl 16734
law 17270
subst 17269 16687 16690 2224 17271
subst 16737 16738 16729 17267 17272
+ 16716 1
* 13131 17274
+ 16735 16831
= 17275 17276
* 16704 8
+ 16705 16837
= 17278 17279
all 17280
spec 74 11571 2224
spec 17281 16724 17282
spec 17277 1 17283
subst 16732 16734 16729 17273 17284
mp 16730 16731 17285
intro 17286
mp 16722 16726 17287
intro 17288
mp 16713 2224 17289
intro 17290
gen 17291
mp 16693 16702 17292
intro 17293
dne 17294
mp 16686 2224 17295
intro 17296
gen 17297
mp 16609 16677 17298
intro 17299
dne 17300
mp 16606 2224 17301
intro 17302
gen 17303
mp 233 2224 17304
intro 17305
dne 17306
intro 17307
intro 17308
intro 17309
intro 17310
gen 17311
gen 17312
gen 17313
gen 17314
mp 705 16596 17315
intro 17316
* 9678 69
= 17318 1
* 112 83
* 112 69
* 127 17321
= 17322 1
* 112 8276
* 146 148
= 1 17325
spec 16934 70 16935
refl 659
law 17328
subst 17326 659 17324 17327 17329
= 17322 8027
= 17321 1
* 17 148
= 1 17333
= 17333 1
= 17333 70
refl 8276
law 17337
subst 17336 70 8322 16164 17338
subst 17335 16539 16402 16560 17339
subst 17334 8276 16402 17340 17338
* 17 64
= 16904 1
* 1 69
= 16913 59
refl 17344
law 17346
subst 17345 69 8224 10043 17347
* 8322 5
spec 16158 5 16159
* 70 5
= 16925 8322
refl 17351
law 17353
subst 17352 70 8322 16164 17354
= 1 16925
spec 8051 5 16169
subst 17356 17351 17342 17357 17354
subst 17343 17351 17349 17355 17358
subst 17343 17349 17344 17350 17359
subst 17343 17344 16402 17348 17360
= 17321 601
refl 83
law 17363
subst 17362 59 64 8325 17364
subst 17332 17342 16402 17361 17365
subst 17332 16402 8276 17341 17366
refl 17320
law 17368
subst 17331 83 8276 17367 17369
subst 17323 17324 659 17330 17370
spec 15455 59 15456
subst 17319 17320 659 17371 17372
gen 17373
gen 17374
gen 17375
gen 17376
mp 664 17317 17377
intro 17378
spec 646 1 2224
mp 592 17380 2224
* 17 16053
s 17382
= 529 17383
imp 17384 89
all 17385
imp 17386 89
s 59
* 6 17388
= 17389 650
spec 17385 17388 2224
s 64
* 193 17392
* 1 1
* 1 17394
s 17395
= 17393 17396
subst 4283 5 193 2224 4551
* 6 5
s 17399
* 2614 17400
= 17401 1
+ 17394 17395
+ 17394 17403
+ 17394 17404
+ 1 17405
+ 1 17406
+ 1 17407
+ 51 17408
+ 51 17409
* 193 193
* 193 17411
s 17412
* 6 6
* 6 17414
s 17415
= 1 17416
= 17416 1
+ 17409 51
+ 648 649
+ 648 17420
+ 648 17421
+ 5 17422
+ 5 17423
+ 5 17424
+ 51 17425
+ 17426 51
= 17427 1
+ 17408 51
+ 51 17429
+ 17425 51
+ 51 17431
= 17432 428
= 17431 1
+ 51 17407
+ 1 17435
spec 15574 17407 15576
+ 17407 51
+ 1 17438
+ 17424 51
+ 5 17440
= 17441 8
= 17440 1
+ 51 17406
+ 1 17444
spec 15574 17406 15576
+ 17406 51
+ 1 17447
+ 17423 51
+ 5 17449
= 17450 8
= 17449 1
+ 51 17405
+ 1 17453
spec 15574 17405 15576
+ 17405 51
+ 1 17456
+ 17422 51
+ 5 17458
= 17459 8
= 17458 1
+ 51 17404
+ 17394 17462
+ 648 428
+ 648 1
+ 51 17465
= 17464 17466
+ 16053 8
+ 16053 1
+ 5 17469
= 17468 17470
all 17471
spec 34 17394 2224
spec 17472 51 17473
spec 17467 17404 17474
+ 17404 51
+ 17394 17476
+ 17421 51
+ 648 17478
= 17479 17465
= 17478 1
+ 51 17403
+ 17394 17482
spec 17467 17403 17474
+ 17403 51
+ 17394 17485
+ 17420 51
+ 648 17487
= 17488 17465
= 17487 1
+ 51 17395
+ 17394 17491
spec 17467 17395 17474
+ 17395 51
+ 17394 17494
+ 649 51
+ 648 17496
= 17497 17465
+ 649 1
+ 1 649
= 17499 17500
spec 15 17395 2224
spec 17501 51 17502
refl 17495
law 17504
subst 17498 17494 17491 17503 17505
+ 17420 1
+ 648 17499
= 17507 17508
+ 16053 5
+ 17510 1
= 17511 17468
all 17512
spec 23 17394 2224
spec 17513 17395 17514
spec 17509 51 17515
subst 17490 17495 17492 17506 17516
subst 17490 17492 17482 17493 17517
refl 17486
law 17519
subst 17489 17485 17482 17518 17520
+ 17421 1
+ 648 17507
= 17522 17523
spec 17513 17403 17514
spec 17524 51 17525
subst 17481 17486 17483 17521 17526
subst 17481 17483 17462 17484 17527
refl 17477
law 17529
subst 17480 17476 17462 17528 17530
+ 17422 1
+ 648 17522
= 17532 17533
spec 17513 17404 17514
spec 17534 51 17535
subst 17461 17477 17463 17531 17536
subst 17461 17463 17453 17475 17537
refl 17457
law 17539
subst 17460 17456 17453 17538 17540
+ 17423 1
+ 5 17532
= 17542 17543
spec 22 17405 14136
spec 17544 51 17545
subst 17452 17457 17454 17541 17546
subst 17452 17454 17444 17455 17547
refl 17448
law 17549
subst 17451 17447 17444 17548 17550
+ 17424 1
+ 5 17542
= 17552 17553
spec 22 17406 14136
spec 17554 51 17555
subst 17443 17448 17445 17551 17556
subst 17443 17445 17435 17446 17557
refl 17439
law 17559
subst 17442 17438 17435 17558 17560
+ 17425 1
+ 5 17552
= 17562 17563
spec 22 17407 14136
spec 17564 51 17565
subst 17434 17439 17436 17561 17566
subst 17434 17436 17409 17437 17567
refl 17430
law 17569
subst 17433 17429 17409 17568 17570
+ 17426 1
+ 51 17562
= 17572 17573
spec 5992 17408 5993
spec 17574 51 17575
subst 17428 17430 17410 17571 17576
s 17409
= 1 17427
+ 17409 0
s 17580
+ 17426 0
s 17582
= 17583 193
add0 17409
law 17585
refl 17581
law 17587
subst 17584 17580 17409 17586 17588
addS 17409 0
law 17590
subst 17428 17581 17578 17589 17591
refl 17419
law 17593
subst 17579 17419 17578 17592 17594
= 17416 193
= 17415 1
+ 1 17394
+ 1 17598
+ 51 17599
* 428 17600
+ 5 648
+ 5 17602
+ 51 17603
* 5988 17604
= 17605 1
+ 1 17404
+ 17600 17607
+ 5 17421
+ 17604 17609
= 17610 1
+ 17599 17607
+ 51 17612
+ 17603 17609
+ 51 17614
= 17615 428
= 17614 1
+ 17598 17607
+ 1 17618
+ 17602 17609
+ 5 17620
= 17621 8
= 17620 1
+ 17394 17607
+ 1 17624
+ 648 17609
+ 5 17626
= 17627 8
+ 648 8
+ 5 17465
= 17629 17630
spec 17472 1 17473
spec 17631 17404 17632
refl 17625
law 17634
subst 17628 17624 17406 17633 17635
+ 17602 1
= 17637 17630
spec 22 17394 14136
spec 17638 17607 17639
subst 17623 17625 17407 17636 17640
refl 17619
law 17642
subst 17622 17618 17407 17641 17643
+ 17603 1
+ 5 17637
= 17645 17646
spec 22 17598 14136
spec 17647 17607 17648
subst 17617 17619 17408 17644 17649
refl 17613
law 17651
subst 17616 17612 17408 17650 17652
+ 17604 1
+ 51 17645
= 17654 17655
spec 5992 17599 5993
spec 17656 17607 17657
subst 17611 17613 17409 17653 17658
* 51 17600
* 1 17600
+ 17660 17661
* 51 17604
* 5 17604
+ 17663 17664
= 17665 1
+ 17600 17661
+ 17604 17664
= 17668 17654
= 17664 1
* 1 17599
+ 52 17671
* 5 17603
+ 4957 17673
= 17674 1
+ 1 17671
+ 5 17673
= 17677 8
= 17673 1
* 1 17598
+ 17394 17680
* 5 17602
+ 648 17682
= 17683 17465
* 5 8
+ 648 59
= 17685 17686
spec 73 1 14235
spec 17687 17394 17688
refl 17681
law 17690
subst 17684 17680 17403 17689 17691
spec 17687 17598 17688
subst 17679 17681 17404 17692 17693
refl 17676
law 17695
subst 17678 17671 17404 17694 17696
+ 1 17673
= 17674 17698
refl 17672
law 17700
subst 17699 52 1 3359 17701
subst 17675 17676 17607 17697 17702
spec 14249 17599 14250
subst 17670 17672 17607 17703 17704
refl 17667
law 17706
subst 17669 17661 17607 17705 17707
+ 1 17664
= 17665 17709
= 17663 1
* 51 17599
+ 9640 17712
* 51 17603
+ 9640 17714
= 17715 1
+ 51 17712
+ 51 17714
= 17718 428
= 17714 1
* 51 17598
+ 55 17721
* 51 17602
+ 358 17723
= 17724 1
+ 1 17721
+ 5 17723
= 17727 8
= 17723 1
* 51 17394
+ 55 17730
* 51 648
+ 358 17732
= 17733 1
+ 1 17730
+ 5 17732
= 17736 8
spec 56 17394 2224
refl 17735
law 17739
subst 17737 17730 17394 17738 17740
+ 1 17732
= 17733 17742
refl 17731
law 17744
subst 17743 55 1 3361 17745
subst 17734 17735 17598 17741 17746
spec 8205 1 8206
spec 8204 17394 17748
subst 17729 17731 17598 17747 17749
refl 17726
law 17751
subst 17728 17721 17598 17750 17752
+ 1 17723
= 17724 17754
refl 17722
law 17756
subst 17755 55 1 3361 17757
subst 17725 17726 17599 17753 17758
spec 8204 17598 17748
subst 17720 17722 17599 17759 17760
refl 17717
law 17762
subst 17719 17712 17599 17761 17763
+ 1 17714
= 17715 17765
refl 17713
law 17767
subst 17766 9640 51 9641 17768
subst 17716 17717 17600 17764 17769
spec 16229 17599 16230
subst 17711 17713 17600 17770 17771
refl 17662
law 17773
subst 17710 17660 17600 17772 17774
subst 17666 17667 17608 17708 17775
spec 6419 1 6420
spec 6418 17600 17777
subst 17606 17662 17608 17776 17778
subst 17606 17608 17409 17659 17779
* 428 17411
* 5988 17414
= 17782 6416
= 17414 1
* 428 428
* 5988 5988
= 17786 1
+ 428 17598
spec 5991 17598 16664
* 1 428
+ 16227 17790
* 51 5988
* 5 5988
+ 17792 17793
= 17794 1
+ 428 17790
+ 5988 17793
= 17797 5989
= 17793 1
+ 52 17394
+ 4957 648
+ 1 648
= 17801 17802
refl 17800
law 17804
subst 17803 52 1 3359 17805
spec 14249 1 14250
subst 17799 17800 17598 17806 17807
refl 17796
law 17809
subst 17798 17790 17598 17808 17810
+ 1 17793
= 17794 17812
= 17792 1
+ 9640 358
= 17815 1
+ 51 55
+ 51 358
= 17818 428
refl 17817
law 17820
subst 17819 55 1 3361 17821
+ 1 358
= 17815 17823
refl 16228
law 17825
subst 17824 9640 51 9641 17826
subst 17816 17817 428 17822 17827
spec 16229 1 16230
subst 17814 16228 428 17828 17829
refl 17791
law 17831
subst 17813 16227 428 17830 17832
subst 17795 17796 17788 17811 17833
spec 6418 428 17777
subst 17787 17791 17788 17834 17835
subst 17787 17788 17600 17789 17836
* 428 193
* 5988 6
= 17839 6416
refl 17838
law 17841
subst 17840 193 428 2872 17842
* 1 6
= 17414 17844
refl 17411
law 17846
subst 17845 193 428 2872 17847
subst 17784 17838 17785 17843 17848
subst 17784 17785 17600 17837 17849
refl 17781
law 17851
subst 17783 17411 17600 17850 17852
* 1 17414
= 17415 17854
refl 17412
law 17856
subst 17855 193 428 2872 17857
subst 17597 17781 17601 17853 17858
subst 17597 17601 17409 17780 17859
refl 17413
law 17861
subst 17596 17412 17409 17860 17862
subst 17418 17578 17419 17595 17863
subst 17418 17419 17410 17577 17864
subst 17417 17413 17410 17865 17862
+ 51 428
+ 51 17598
* 17867 17868
+ 51 5988
+ 51 17602
* 17870 17871
= 17872 1
+ 1 17607
+ 51 17874
+ 17868 17875
+ 5 17609
+ 51 17877
+ 17871 17878
= 17879 1
+ 17598 17875
+ 51 17881
+ 17602 17878
+ 51 17883
= 17884 428
= 17883 1
+ 17394 17875
+ 1 17887
+ 648 17878
+ 5 17889
= 17890 8
= 17889 1
+ 17394 17874
+ 51 17893
+ 648 17877
+ 51 17895
= 17896 428
= 17895 1
spec 17631 17607 17632
subst 17898 17625 17407 17636 17899
refl 17894
law 17901
subst 17897 17893 17407 17900 17902
spec 17467 17874 17474
subst 17892 17894 17435 17903 17904
refl 17888
law 17906
subst 17891 17887 17435 17905 17907
spec 17638 17875 17639
subst 17886 17888 17436 17908 17909
subst 17886 17436 17409 17437 17910
refl 17882
law 17912
subst 17885 17881 17409 17911 17913
+ 17871 1
+ 51 17637
= 17915 17916
spec 5992 17598 5993
spec 17917 17875 17918
subst 17880 17882 17410 17914 17919
* 51 17868
* 428 17868
+ 17921 17922
* 51 17871
* 5988 17871
+ 17924 17925
= 17926 1
+ 17868 17922
+ 17871 17925
= 17929 17915
= 17925 1
+ 1 17403
+ 17868 17932
+ 5 17420
+ 17871 17934
= 17935 1
+ 17598 17932
+ 51 17937
+ 17602 17934
+ 51 17939
= 17940 428
= 17939 1
+ 17394 17932
+ 1 17943
+ 648 17934
+ 5 17945
= 17946 8
spec 17631 17403 17632
refl 17944
law 17949
subst 17947 17943 17607 17948 17950
spec 17638 17932 17639
subst 17942 17944 17874 17951 17952
refl 17938
law 17954
subst 17941 17937 17874 17953 17955
spec 17917 17932 17918
subst 17936 17938 17875 17956 17957
* 1 17868
+ 17921 17959
* 5 17871
+ 17924 17961
= 17962 1
+ 17868 17959
+ 17871 17961
= 17965 17915
= 17961 1
+ 52 17680
+ 4957 17682
= 17969 1
+ 1 17680
+ 5 17682
= 17972 8
refl 17971
law 17974
subst 17973 17680 17403 17689 17975
+ 1 17682
= 17969 17977
refl 17968
law 17979
subst 17978 52 1 3359 17980
subst 17970 17971 17932 17976 17981
spec 14249 17598 14250
subst 17967 17968 17932 17982 17983
refl 17964
law 17985
subst 17966 17959 17932 17984 17986
+ 1 17961
= 17962 17988
= 17924 1
+ 9640 17721
+ 9640 17723
= 17992 1
+ 51 17721
+ 51 17723
= 17995 428
refl 17994
law 17997
subst 17996 17721 17598 17750 17998
= 17992 17754
refl 17991
law 18001
subst 18000 9640 51 9641 18002
subst 17993 17994 17868 17999 18003
spec 16229 17598 16230
subst 17990 17991 17868 18004 18005
refl 17960
law 18007
subst 17989 17921 17868 18006 18008
subst 17963 17964 17933 17987 18009
spec 6418 17868 17777
subst 17931 17960 17933 18010 18011
subst 17931 17933 17875 17958 18012
refl 17928
law 18014
subst 17930 17922 17875 18013 18015
+ 1 17925
= 17926 18017
refl 17923
law 18019
subst 18018 17921 17868 18006 18020
subst 17927 17928 17876 18016 18021
* 17870 1
+ 55 6416
= 18023 18024
spec 6419 428 6420
spec 18025 17868 18026
subst 17873 17923 17876 18022 18027
subst 17873 17876 17410 17920 18028
* 193 1
s 18030
* 17867 18031
* 17870 17400
= 18033 18023
= 17400 1
+ 17598 51
+ 17602 51
= 18037 1
+ 51 17394
+ 1 18039
spec 15574 17394 15576
+ 17394 51
+ 1 18042
+ 648 51
+ 5 18044
= 18045 8
= 17465 17802
spec 15 17394 2224
spec 18047 51 18048
refl 18043
law 18050
subst 18046 18042 18039 18049 18051
spec 17638 51 17639
subst 18038 18043 18040 18052 18053
subst 18038 18040 17868 18041 18054
s 17598
= 1 18037
+ 17598 0
s 18058
+ 17602 0
s 18060
= 18061 193
add0 17598
law 18063
refl 18059
law 18065
subst 18062 18058 17598 18064 18066
addS 17598 0
law 18068
subst 18038 18059 18056 18067 18069
refl 18036
law 18071
subst 18057 18036 18056 18070 18072
= 17400 193
= 17399 1
* 428 1
* 5988 5
= 18077 1
+ 55 17394
+ 358 648
= 18080 17802
refl 18079
law 18082
subst 18081 55 1 3361 18083
spec 6418 1 17777
subst 18078 18079 17598 18084 18085
= 17399 64
refl 18030
law 18088
subst 18087 193 428 2872 18089
subst 18075 18076 17598 18086 18090
refl 18031
law 18092
subst 18074 18030 17598 18091 18093
subst 18035 18056 18036 18073 18094
subst 18035 18036 17868 18055 18095
refl 18032
law 18097
subst 18034 18031 17868 18096 18098
* 1 17400
= 17401 18100
s 193
= 2614 1
+ 428 51
+ 5988 51
= 18105 1
+ 51 2850
+ 51 2853
= 18108 428
refl 18107
law 18110
subst 18109 2850 428 2852 18111
spec 5991 51 16664
subst 18106 18107 17867 18112 18113
s 428
= 1 18105
+ 428 0
s 18117
+ 5988 0
s 18119
= 18120 193
add0 428
law 18122
refl 18118
law 18124
subst 18121 18117 428 18123 18125
addS 428 0
law 18127
subst 18106 18118 18115 18126 18128
refl 18104
law 18130
subst 18116 18104 18115 18129 18131
= 2614 193
refl 18102
law 18134
subst 18133 193 428 2872 18135
subst 18103 18115 18104 18132 18136
subst 18103 18104 17867 18114 18137
* 18102 18031
refl 18139
law 18140
subst 18101 18102 17867 18138 18141
subst 17402 18032 17869 18099 18142
subst 17402 17869 17410 18029 18143
subst 17402 17410 17413 17866 18144
subst 17397 193 5 17398 18145
mp 17390 17391 18146
intro 18147
mp 17387 2224 18148
intro 18149
gen 18150
mp 196 17381 18151
intro 18152
dne 18153
intro 18154
gen 18155
mp 656 17379 18156
intro 18157
spec 198 1 2224
spec 9959 1 9960
mp 592 18160 2224
subst 4553 1 0 2224 4606
mp 9957 18161 18162
intro 18163
mp 192 18159 18164
intro 18165
gen 18166
mp 647 18158 18167
intro 18168
= 8 261
imp 18170 89
all 18171
imp 18172 89
imp 18173 631
imp 592 18174
all 18175
imp 18176 635
imp 18177 89
imp 18178 89
imp 592 18179
imp 18180 89
imp 18181 89
all 18182
imp 18183 89
imp 643 18184
all 18185
imp 2752 631
imp 592 18187
all 18188
imp 18189 200
imp 18190 89
imp 18191 89
imp 592 18192
imp 18193 89
imp 18194 89
all 18195
imp 18196 89
ind 643
= 59 168
imp 18199 89
all 18200
imp 18201 89
imp 2752 18202
imp 592 18203
all 18204
imp 102 89
imp 18205 18206
imp 18207 89
imp 18208 89
imp 432 18209
imp 18210 89
spec 18195 193 2224
mp 432 2224 16611
spec 181 0 2224
imp 108 592
imp 588 18215
all 18216
spec 125 51 2224
spec 18217 1 18218
spec 18216 0 18219
mp 592 18220 2224
mp 2752 18221 2224
mp 2698 18214 18222
intro 18223
dne 18224
intro 18225
intro 18226
gen 18227
mp 18205 2224 18228
mp 102 18229 13499
intro 18230
mp 18208 18213 18231
intro 18232
mp 18211 18212 18233
intro 18234
mp 18197 18198 18235
= 8 238
imp 18237 89
all 18238
imp 18239 89
imp 18240 631
imp 592 18241
all 18242
imp 848 89
imp 18243 18244
imp 18245 89
imp 18246 89
imp 592 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
* 5 168
= 428 18253
imp 18254 89
all 18255
imp 18256 89
* 17 261
= 59 18258
imp 18259 89
all 18260
imp 18261 89
imp 18173 18262
imp 592 18263
all 18264
= 113 18253
imp 18266 89
all 18267
imp 18268 89
imp 18269 89
imp 18265 18270
imp 18271 89
imp 18272 89
imp 18257 18273
imp 18274 89
spec 18250 17844 2224
spec 599 1 2224
spec 598 6 18277
mp 592 18278 2224
spec 432 5 2224
mp 2790 18279 18280
mp 18257 2224 18281
= 1 168
imp 18283 89
= 70 112
imp 18285 89
all 18286
imp 18287 89
= 70 148
imp 18289 89
all 18290
imp 18291 89
imp 18288 18292
spec 612 1 2224
spec 611 5 18294
spec 18293 168 18295
imp 672 720
imp 592 18297
spec 18298 1 2224
mp 592 18299 2224
spec 614 17 15935
spec 209 168 15933
mp 18173 18302 2224
mp 18284 18303 2224
mp 278 18301 18304
mp 627 18300 18305
mp 631 18296 18306
mp 18262 2224 18307
intro 18308
= 64 18253
spec 18260 5 2224
= 8322 18258
subst 4553 1 168 2224 4606
* 1 261
= 266 18314
spec 66 168 2224
spec 18315 5 18316
subst 18312 168 1 18313 18317
mp 18310 18311 18318
intro 18319
mp 18262 2224 18320
intro 18321
mp 18284 18309 18322
intro 18323
dne 18324
intro 18325
intro 18326
gen 18327
mp 18265 2224 18328
= 8 18253
imp 18330 89
all 18331
imp 18332 89
spec 12656 1 12657
spec 13672 17844 18334
mp 121 18335 2224
spec 622 1 2224
spec 621 6 18337
mp 2790 18338 18280
mp 18333 18336 18339
mp 18269 18329 18340
intro 18341
mp 18272 18282 18342
intro 18343
mp 18275 18276 18344
intro 18345
intro 18346
mp 121 2224 2224
intro 18348
intro 18349
mp 636 2224 18350
intro 18351
dne 18352
mp 121 18347 18353
intro 18354
mp 634 2224 2224
intro 18356
intro 18357
mp 636 2224 18358
intro 18359
dne 18360
mp 634 18355 18361
intro 18362
mp 637 2224 2224
intro 18364
intro 18365
mp 639 2224 18366
intro 18367
dne 18368
mp 637 18363 18369
intro 18370
mp 639 2224 12831
intro 18372
dne 18373
mp 592 18371 18374
intro 18375
mp 640 18376 2224
mp 18252 2224 18377
intro 18378
gen 18379
mp 642 2224 18380
intro 18381
dne 18382
intro 18383
gen 18384
mp 18186 18236 18385
gen 18386
mp 645 18169 18387
intro 18388
+ 14189 1
= 18390 69
imp 18391 89
all 18392
imp 18393 89
= 25 14189
imp 18395 89
all 18396
imp 18397 89
= 113 14958
imp 18399 89
all 18400
imp 18401 89
+ 14958 1
= 18403 5
imp 18404 89
all 18405
imp 18406 89
imp 18407 121
imp 18402 18408
spec 13673 4957 13674
spec 18409 59 18410
= 5 4957
imp 4393 121
spec 110 5 2224
spec 18413 4957 18414
= 1 14189
refl 4957
law 18417
subst 18416 4957 5 14207 18418
mp 18412 18415 18419
mp 18398 18411 18420
= 18403 148
imp 18422 89
all 18423
imp 18424 89
imp 592 18425
imp 4292 18426
= 147 14969
imp 18428 89
all 18429
imp 18430 89
imp 108 18431
imp 4348 18432
all 18433
= 3510 112
imp 18435 89
all 18436
imp 18437 89
+ 6361 1
= 18439 148
imp 18440 89
all 18441
imp 18442 89
imp 108 18443
imp 18438 18444
all 18445
all 18446
spec 157 5 2224
spec 18447 5 18448
spec 18434 51 18449
spec 18427 1 18450
mp 4756 18451 12864
mp 592 18452 2224
mp 18394 18421 18453
intro 18454
gen 18455
gen 18456
mp 623 18389 18457
intro 18458
+ 16643 1
= 18460 2853
imp 18461 89
all 18462
imp 18463 89
= 6492 18
imp 18465 89
all 18466
imp 18467 89
imp 18468 13670
all 18469
spec 166 5 2224
spec 18470 1 18471
spec 164 51 18472
= 169 2853
imp 18474 89
all 18475
imp 18476 89
= 18460 168
imp 18478 89
all 18479
imp 18480 89
+ 15102 1
= 18482 261
imp 18483 89
all 18484
imp 18485 89
= 18482 5
imp 18487 89
all 18488
imp 18489 89
imp 9590 18490
imp 18486 18491
+ 14343 1
= 18493 17
imp 18494 89
all 18495
imp 18496 89
= 18493 5
imp 18498 89
all 18499
imp 18500 89
imp 108 18501
imp 18497 18502
all 18503
spec 125 2853 2224
spec 18504 6 18505
spec 18492 2850 18506
= 2853 6
imp 16645 18490
spec 110 2853 2224
spec 18509 6 18510
refl 6
law 18512
subst 18283 6 5988 16657 18513
subst 16645 5988 6 18514 16642
mp 18508 18511 18515
mp 18481 18507 18516
= 7 2853
imp 18518 89
all 18519
imp 18520 89
= 400 168
imp 18522 89
all 18523
imp 18524 89
imp 186 9590
imp 18525 18526
spec 9599 193 9600
spec 18527 2850 18528
mp 173 18529 2224
= 193 2850
imp 2849 186
spec 110 193 2224
spec 18532 2850 18533
subst 2854 2850 428 2852 2870
subst 2849 428 2850 18535 2872
mp 18531 18534 18536
mp 18521 18530 18537
mp 18477 18517 18538
mp 18464 18473 18539
intro 18540
gen 18541
gen 18542
mp 616 18459 18543
intro 18544
= 8027 657
imp 18546 89
all 18547
imp 18548 89
* 112 64
= 18550 69
spec 18547 64 2224
* 127 8224
= 18553 1
* 601 5
* 14969 17
= 18556 8322
refl 18555
law 18558
subst 18557 601 17 2224 18559
= 1 18556
spec 8012 1 8013
spec 15004 5 18562
subst 18561 18555 18550 18563 18559
subst 18554 18555 69 18560 18564
mp 18551 18552 18565
intro 18566
mp 18549 2224 18567
intro 18568
gen 18569
mp 604 2224 18570
intro 18571
dne 18572
intro 18573
gen 18574
gen 18575
gen 18576
mp 613 18545 18577
intro 18578
+ 9640 1
= 18580 69
imp 18581 89
all 18582
imp 18583 89
= 428 9640
imp 18585 89
all 18586
imp 18587 89
= 18580 5
imp 18589 89
all 18590
imp 18591 89
imp 18592 592
imp 18588 18593
spec 18217 9640 18218
spec 18594 59 18595
= 51 9640
= 51 1
imp 18598 592
spec 110 51 2224
spec 18599 9640 18600
= 1 9640
refl 9640
law 18603
subst 18602 9640 51 9641 18604
mp 18597 18601 18605
mp 18588 18596 18606
= 18580 148
imp 18608 89
all 18609
imp 18610 89
imp 592 18611
imp 782 18612
= 13730 14969
imp 18614 89
all 18615
imp 18616 89
imp 108 18617
imp 668 18618
all 18619
spec 13745 5 13746
spec 18620 51 18621
spec 18613 1 18622
mp 588 18623 2224
mp 592 18624 2224
mp 18584 18607 18625
intro 18626
intro 18627
gen 18628
gen 18629
mp 600 18579 18630
intro 18631
= 51 365
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 363 18637
imp 18638 89
= 51 300
imp 18640 89
all 18641
imp 18642 89
imp 18643 89
imp 298 18644
imp 18645 89
= 51 388
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
imp 386 18651
imp 18652 89
imp 18646 18653
imp 376 18654
all 18655
all 18656
imp 18639 89
imp 18657 18658
imp 18659 89
imp 18660 89
imp 18639 18661
imp 18662 89
imp 18663 89
all 18664
imp 18665 89
spec 582 51 2224
s 9640
= 357 18668
imp 18669 89
all 18670
imp 18671 89
* 1 18668
+ 18673 51
= 51 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18672 18679
imp 18680 89
* 168 51
s 18682
= 7 18683
imp 18684 89
all 18685
imp 18686 89
* 1 18683
+ 18688 5
= 51 18689
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
imp 18687 18694
imp 18695 89
* 380 51
s 18697
= 379 18698
imp 18699 89
all 18700
imp 18701 89
* 1 18698
+ 18703 377
= 51 18704
imp 18705 89
all 18706
imp 18707 89
imp 18708 89
imp 18702 18709
imp 18710 89
imp 18696 18711
imp 376 18712
all 18713
all 18714
imp 18681 89
imp 18715 18716
imp 18717 89
imp 18718 89
imp 18681 18719
imp 18720 89
spec 18664 51 2224
+ 356 0
= 18723 18668
spec 18670 0 2224
= 18723 1
+ 51 51
= 1 18668
= 18668 1
= 1 18727
= 18727 1
+ 51 0
s 18732
= 18733 193
refl 18733
law 18735
subst 18734 18732 51 4609 18736
addS 51 0
law 18738
subst 18731 18733 356 18737 18739
refl 18727
law 18741
subst 18730 18727 356 18740 18742
= 18668 193
refl 18668
law 18745
subst 18744 9640 51 9641 18746
subst 18729 356 18727 18743 18747
subst 18728 18668 18727 18748 18746
+ 18727 0
add0 18727
law 18751
= 18723 2856
refl 18723
law 18754
subst 18753 356 18727 18743 18755
subst 18726 18750 18727 18752 18756
subst 18726 18727 18668 18749 18757
mp 18724 18725 18758
intro 18759
mp 18672 2224 18760
* 0 18668
+ 18762 51
= 51 18763
spec 18676 0 2224
= 1 18763
= 18763 1
+ 0 51
spec 3 51 2224
= 18763 2850
= 18762 1
* 0 18727
spec 49 18727 2224
= 18762 48
refl 18762
law 18775
subst 18774 18668 18727 18748 18776
subst 18771 18772 0 18773 18777
refl 18763
law 18779
subst 18770 18762 0 18778 18780
subst 18767 18768 51 18769 18781
subst 18766 18763 51 18782 18780
mp 18764 18765 18783
intro 18784
mp 18678 18761 18785
intro 18786
mp 18681 2224 18787
mp 18715 2224 12913
mp 18681 18789 18787
intro 18790
mp 18718 18788 18791
intro 18792
mp 18721 18722 18793
intro 18794
mp 18666 18667 18795
intro 18796
mp 584 18632 18797
intro 18798
imp 204 89
spec 236 1 2224
spec 235 5 18801
mp 18800 18802 2224
mp 186 2224 18803
intro 18804
dne 18805
intro 18806
gen 18807
gen 18808
mp 572 18799 18809
intro 18810
= 239 11050
imp 18812 89
all 18813
imp 18814 89
+ 11055 127
= 17 18816
imp 18817 89
all 18818
imp 18819 89
imp 18820 89
imp 18815 18821
imp 18822 89
imp 18823 89
imp 11048 18824
imp 18825 89
imp 18826 89
imp 372 18827
imp 18828 89
imp 18829 89
all 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
imp 11075 104
imp 18835 18836
all 18837
all 18838
imp 567 18839
all 18840
imp 424 104
imp 2142 18842
all 18843
all 18844
ind 567
spec 426 5 2224
mp 2142 18847 2224
subst 4393 51 1 11036 18848
intro 18849
intro 18850
gen 18851
gen 18852
mp 18845 18846 18853
= 17 266
imp 18855 89
imp 1146 18856
imp 18857 89
imp 18858 89
all 18859
= 400 11237
imp 18861 89
all 18862
imp 18863 89
+ 11242 112
= 17 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 18864 18870
imp 18871 89
imp 18872 89
imp 11232 18873
imp 18874 89
imp 18875 89
imp 372 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
= 5 249
imp 18885 89
imp 3191 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18884 18891
spec 538 17 2224
spec 18892 5 18893
mp 18835 18894 2224
= 17 249
imp 18896 89
imp 3191 18897
imp 18898 89
imp 18899 89
all 18900
= 239 11237
imp 18902 89
all 18903
imp 18904 89
+ 11242 127
= 17 18906
imp 18907 89
all 18908
imp 18909 89
imp 18910 89
imp 18905 18911
imp 18912 89
imp 18913 89
imp 11232 18914
imp 18915 89
imp 18916 89
imp 372 18917
imp 18918 89
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
all 18923
imp 18924 89
imp 11299 89
imp 2629 18926
imp 18927 89
imp 18928 89
imp 372 18929
imp 18930 89
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
all 18935
imp 18936 89
= 5 5093
imp 18938 89
imp 4998 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 18937 18944
spec 538 112 2224
spec 18945 5 18946
mp 18925 18947 2224
= 6314 1
mp 18896 2224 2224
intro 18950
intro 18951
mp 18898 2224 18952
intro 18953
dne 18954
subst 3405 17 249 18955 3407
= 6314 5093
imp 4998 4393
imp 1660 18958
imp 6262 104
imp 1372 18960
all 18961
spec 18962 5 2224
spec 18959 1 18963
= 112 246
imp 18965 89
imp 1694 18966
mp 1694 2224 2224
intro 18968
intro 18969
mp 18967 2224 18970
intro 18971
dne 18972
mp 1694 18964 18973
mp 3191 2224 2224
intro 18975
intro 18976
mp 18898 2224 18977
intro 18978
dne 18979
mp 3191 18974 18980
refl 246
law 18982
subst 18957 5 1 18981 18983
subst 18949 249 17 18956 18984
mp 18965 2224 2224
intro 18986
intro 18987
mp 18967 2224 18988
intro 18989
dne 18990
subst 10010 246 17 18985 18991
mp 3377 2224 18992
intro 18993
gen 18994
mp 18901 18948 18995
intro 18996
dne 18997
mp 37 2224 18998
intro 18999
gen 19000
mp 18860 18895 19001
intro 19002
dne 19003
intro 19004
intro 19005
gen 19006
gen 19007
intro 19008
gen 19009
mp 18841 18854 19010
mp 568 18811 19011
intro 19012
imp 18860 89
= 112 249
imp 19015 89
imp 3191 19016
imp 19017 89
imp 19018 89
all 19019
imp 19020 89
s 6314
= 7 19022
imp 19023 89
all 19024
imp 19025 89
* 1 19022
+ 19027 5
= 112 19028
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
imp 19026 19033
imp 19034 89
imp 19035 89
all 19036
imp 11407 89
all 19038
imp 19039 89
all 19040
spec 455 5 2224
spec 19041 1 19042
spec 453 112 19043
= 127 5093
imp 19045 89
imp 4998 19046
imp 19047 89
imp 19048 89
all 19049
imp 19050 89
spec 19049 1 2224
= 127 365
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
imp 363 19057
imp 19058 89
= 457 300
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 298 19064
imp 19065 89
= 457 388
imp 19067 89
all 19068
imp 19069 89
imp 19070 89
imp 386 19071
imp 19072 89
imp 19066 19073
imp 1116 19074
all 19075
all 19076
= 169 1121
imp 19078 89
all 19079
imp 19080 89
+ 1126 17
= 127 19082
imp 19083 89
all 19084
imp 19085 89
imp 19086 89
imp 19081 19087
imp 19088 89
imp 19089 89
imp 19077 19090
imp 19091 89
imp 19092 89
imp 19059 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
spec 3189 17 2224
= 357 11473
imp 19100 89
all 19101
imp 19102 89
+ 11478 51
= 112 19104
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
imp 19103 19109
imp 19110 89
* 380 127
s 19112
= 379 19113
imp 19114 89
all 19115
imp 19116 89
* 1 19113
+ 19118 377
= 240 19119
imp 19120 89
all 19121
imp 19122 89
imp 19123 89
imp 19117 19124
imp 19125 89
imp 959 19126
imp 498 19127
all 19128
all 19129
imp 19130 19036
imp 19131 89
imp 19132 89
imp 19111 19133
imp 19134 89
spec 19096 5 2224
mp 19111 2224 2224
= 400 1222
imp 19138 89
all 19139
imp 19140 89
* 2993 240
s 19142
= 11585 19143
imp 19144 89
all 19145
imp 19146 89
* 1 19143
+ 19148 10866
= 457 19149
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 19147 19154
imp 19155 89
imp 12207 19156
imp 19141 19157
* 380 457
s 19159
= 379 19160
imp 19161 89
all 19162
imp 19163 89
* 1 19160
+ 19165 377
= 494 19166
imp 19167 89
all 19168
imp 19169 89
imp 19170 89
imp 19164 19171
imp 19172 89
imp 815 19173
imp 2626 19174
all 19175
spec 19176 5 2224
spec 19158 1 19177
= 3880 1022
imp 19179 89
all 19180
imp 19181 89
imp 12438 9590
imp 12710 19183
spec 9599 457 9600
spec 19184 458 19185
mp 498 19186 2224
spec 102 457 2224
mp 19182 19187 19188
mp 11045 19178 19189
mp 959 19190 2224
intro 19191
intro 19192
gen 19193
gen 19194
mp 19130 2224 19195
mp 19035 19196 2224
intro 19197
mp 19132 19137 19198
intro 19199
mp 19135 19136 19200
intro 19201
mp 19098 19099 19202
intro 19203
mp 3191 2224 19204
+ 503 1
* 1837 17
s 19207
= 19206 19208
imp 19209 89
all 19210
imp 19211 89
* 1 19208
+ 19213 502
= 112 19214
imp 19215 89
all 19216
imp 19217 89
imp 19218 89
imp 19212 19219
imp 19220 89
= 239 19208
imp 19222 89
all 19223
imp 19224 89
+ 19213 127
= 112 19226
imp 19227 89
all 19228
imp 19229 89
imp 19230 89
imp 19225 19231
imp 19232 89
* 3630 112
s 19234
= 1046 19235
imp 19236 89
all 19237
imp 19238 89
* 1 19235
+ 19240 240
= 127 19241
imp 19242 89
all 19243
imp 19244 89
imp 19245 89
imp 19239 19246
imp 19247 89
= 7 19235
imp 19249 89
all 19250
imp 19251 89
+ 19240 5
= 127 19253
imp 19254 89
all 19255
imp 19256 89
imp 19257 89
imp 19252 19258
imp 19259 89
imp 19260 10010
imp 19248 19261
* 2630 127
s 19263
= 169 19264
imp 19265 89
all 19266
imp 19267 89
* 1 19264
+ 19269 17
= 240 19270
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
imp 19268 19275
imp 19276 89
= 7 19264
imp 19278 89
all 19279
imp 19280 89
+ 19269 5
= 240 19282
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 19281 19287
imp 19288 89
imp 19289 104
imp 19277 19290
all 19291
imp 12207 104
imp 12195 19293
all 19294
all 19295
= 494 329
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 327 19301
imp 19302 89
= 494 341
imp 19304 89
all 19305
imp 19306 89
imp 19307 89
imp 340 19308
imp 19309 89
imp 19310 104
imp 19303 19311
all 19312
all 19313
all 19314
spec 354 17 2224
spec 19315 5 19316
spec 19296 238 19317
spec 19292 112 19318
spec 19262 249 19319
mp 19233 19320 2224
= 1046 241
imp 19322 89
all 19323
imp 19324 89
= 2366 458
imp 19326 89
all 19327
imp 19328 89
s 6317
= 7 19330
imp 19331 89
all 19332
imp 19333 89
* 1 19330
+ 19335 5
= 127 19336
imp 19337 89
all 19338
imp 19339 89
imp 19340 89
imp 19334 19341
imp 19342 89
+ 1121 1
= 19344 19235
imp 19345 89
all 19346
imp 19347 89
+ 19240 1120
= 127 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19348 19354
imp 19355 89
imp 19343 19356
imp 19329 19357
imp 11045 19127
all 19359
spec 19360 127 2224
spec 19358 1 19361
spec 92 238 2224
mp 19325 19362 19363
mp 19035 19364 2224
mp 19221 19321 19365
mp 19015 19205 19366
intro 19367
mp 19018 19052 19368
intro 19369
mp 19051 2224 19370
intro 19371
gen 19372
mp 19037 19044 19373
intro 19374
dne 19375
intro 19376
mp 481 2224 2224
intro 19378
intro 19379
mp 483 2224 19380
intro 19381
dne 19382
mp 481 19377 19383
intro 19384
mp 465 2224 2224
intro 19386
intro 19387
mp 483 2224 19388
intro 19389
dne 19390
mp 465 19385 19391
intro 19392
mp 484 2224 2224
intro 19394
intro 19395
mp 486 2224 19396
intro 19397
dne 19398
mp 484 19393 19399
intro 19400
mp 486 2224 12098
intro 19402
dne 19403
mp 372 19401 19404
intro 19405
mp 487 19406 2224
mp 19021 2224 19407
intro 19408
gen 19409
mp 489 2224 19410
intro 19411
dne 19412
mp 19014 2224 19413
intro 19414
gen 19415
mp 492 2224 19416
intro 19417
dne 19418
intro 19419
gen 19420
gen 19421
mp 539 19013 19422
intro 19423
imp 316 89
all 19425
+ 759 5
= 19427 17
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 340 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
* 193 5
spec 444 19438 2224
spec 19437 17 19439
imp 348 89
all 19441
imp 19442 89
spec 19441 1 2224
= 19427 240
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
imp 340 19449
imp 19450 89
imp 19451 348
* 685 1
+ 19453 5
= 19454 457
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
imp 11266 19459
imp 19460 89
imp 19461 11275
all 19462
= 309 494
imp 19464 89
all 19465
imp 19466 89
imp 19467 89
imp 298 19468
imp 19469 89
= 494 300
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 298 19475
imp 19476 89
imp 19470 19477
all 19478
all 19479
spec 449 112 2224
spec 19480 17 19481
spec 19463 5 19482
spec 19452 1 19483
mp 316 19484 2224
mp 307 19444 19485
intro 19486
mp 19443 2224 19487
intro 19488
gen 19489
mp 19426 19440 19490
intro 19491
dne 19492
gen 19493
gen 19494
gen 19495
mp 456 19424 19496
intro 19497
mp 298 2224 2224
intro 19499
intro 19500
mp 315 2224 19501
intro 19502
dne 19503
mp 298 2224 19504
mp 313 2224 2224
intro 19506
intro 19507
mp 315 2224 19508
intro 19509
dne 19510
spec 331 1 2224
+ 13607 17
= 19513 42
= 759 328
spec 66 294 2224
spec 19515 1 19516
refl 309
law 19518
subst 19514 308 299 19517 19519
= 1 19513
subst 19521 309 127 2224 19519
subst 9677 309 300 19520 19522
mp 301 19512 19523
intro 19524
mp 333 2224 19525
intro 19526
gen 19527
mp 312 19511 19528
intro 19529
dne 19530
mp 304 19505 19531
intro 19532
intro 19533
gen 19534
gen 19535
gen 19536
gen 19537
mp 450 19498 19538
intro 19539
= 279 168
imp 19541 89
all 19542
imp 19543 89
imp 19544 89
imp 278 19545
imp 19546 89
imp 19547 89
all 19548
imp 19549 89
imp 443 19550
all 19551
= 7 168
imp 19553 89
all 19554
imp 19555 89
+ 529 5
= 19557 0
imp 19558 89
all 19559
imp 19560 89
imp 19561 89
imp 19556 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
ind 443
+ 58 0
= 19569 0
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 432 19574
imp 19575 89
spec 19565 0 2224
* 193 0
+ 19578 0
= 19579 0
spec 19571 0 2224
* 6 0
+ 19582 0
= 19583 1
mul0 193
law 19585
add0 19578
law 19587
subst 19584 19578 0 19586 19588
mp 19580 19581 19589
intro 19590
mp 19573 18213 19591
intro 19592
mp 19576 19577 19593
intro 19594
mp 19567 19568 19595
+ 249 5
= 19597 261
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 4596 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
mp 437 2224 2224
intro 19608
intro 19609
mp 439 2224 19610
intro 19611
dne 19612
+ 5093 5
= 19614 238
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 15812 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
= 6 261
imp 19625 89
= 2781 238
imp 19627 89
all 19628
imp 19629 89
+ 249 168
= 19631 261
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
imp 19630 19636
imp 19637 89
spec 19622 6 2224
imp 16641 89
= 2994 5
imp 19641 89
all 19642
imp 19643 89
imp 19640 19644
imp 9590 19645
spec 210 6 2224
spec 19646 261 19647
mp 12870 19648 2224
mp 19626 19649 2224
mp 19630 2224 19650
+ 266 6
= 19652 168
spec 19633 1 2224
+ 246 168
= 19655 1
s 279
+ 246 17
s 19658
= 19659 193
refl 19657
law 19661
subst 19660 279 17 2224 19662
addS 266 5
law 19664
subst 19656 19657 168 19663 19665
mp 19653 19654 19666
intro 19667
mp 19635 19651 19668
intro 19669
mp 19638 19639 19670
intro 19671
mp 19624 2224 19672
intro 19673
+ 249 0
= 19675 261
imp 19676 89
all 19677
imp 19678 89
imp 19679 89
imp 11091 19680
imp 19681 89
spec 19622 0 2224
spec 432 112 2224
mp 11091 2224 19684
* 261 193
+ 19686 0
= 19687 168
spec 19677 193 2224
* 238 6
+ 19690 0
= 19691 1
+ 266 261
+ 246 238
= 19694 1
+ 64 1
+ 64 168
= 19696 19697
= 1 238
subst 18283 6 261 2224 18513
refl 261
law 19701
subst 19699 261 6 19700 19702
+ 58 6
refl 19704
law 19705
subst 19698 6 261 19703 19706
subst 19695 19652 168 19666 19707
mulS 261 1
law 19709
add0 19686
law 19711
subst 19692 19686 19693 19710 19712
subst 19692 19693 168 19708 19713
mp 19688 19689 19714
intro 19715
mp 19679 19685 19716
intro 19717
mp 19682 19683 19718
intro 19719
mp 19624 2224 19720
intro 19721
mp 19626 19674 19722
intro 19723
dne 19724
mp 19624 2224 19725
intro 19726
gen 19727
mp 436 19613 19728
intro 19729
dne 19730
intro 19731
mp 278 2224 2224
intro 19733
intro 19734
mp 439 2224 19735
intro 19736
dne 19737
mp 278 19732 19738
mp 19607 2224 19739
intro 19740
gen 19741
mp 442 2224 19742
intro 19743
dne 19744
intro 19745
gen 19746
mp 19552 19596 19747
gen 19748
mp 445 19540 19749
intro 19750
imp 97 432
spec 175 0 2224
spec 19752 1 19753
mp 97 19754 15715
gen 19755
mp 433 19751 19756
intro 19757
= 5 51
= 17 51
= 239 11473
imp 19761 89
all 19762
imp 19763 89
+ 11478 127
= 112 19765
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 19764 19770
imp 19771 89
imp 11486 3381
imp 19772 19773
= 169 9642
imp 19775 89
all 19776
imp 19777 89
+ 11441 17
= 127 19779
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
imp 19778 19784
imp 19785 89
= 7 9642
imp 19787 89
all 19788
imp 19789 89
+ 11441 5
= 127 19791
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 19790 19796
imp 19797 89
imp 19798 104
imp 19786 19799
all 19800
= 457 329
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 327 19806
imp 19807 89
= 457 341
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
imp 340 19813
imp 19814 89
imp 19815 104
imp 19808 19816
all 19817
all 19818
all 19819
spec 354 5 2224
spec 19820 1 19821
spec 352 0 19822
spec 19801 17 19823
spec 19774 51 19824
mp 412 19825 2224
mp 372 19826 2224
intro 19827
mp 412 2224 2224
intro 19829
intro 19830
mp 414 2224 19831
intro 19832
dne 19833
mp 412 19828 19834
intro 19835
mp 399 2224 2224
intro 19837
intro 19838
mp 414 2224 19839
intro 19840
dne 19841
mp 399 19836 19842
intro 19843
mp 415 2224 2224
intro 19845
intro 19846
mp 417 2224 19847
intro 19848
dne 19849
mp 415 19844 19850
intro 19851
mp 417 2224 12098
intro 19853
dne 19854
mp 372 19852 19855
intro 19856
mp 418 19857 2224
mp 19760 2224 19858
intro 19859
gen 19860
mp 420 2224 19861
intro 19862
dne 19863
mp 19759 2224 19864
intro 19865
gen 19866
mp 423 2224 19867
intro 19868
dne 19869
intro 19870
gen 19871
mp 427 19758 19872
intro 19873
+ 759 17
= 19875 240
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
imp 327 19880
imp 19881 89
+ 13771 112
= 19883 457
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
imp 13588 19888
imp 19889 89
= 7 12957
imp 19891 89
all 19892
imp 19893 89
+ 13771 5
= 19895 457
imp 19896 89
all 19897
imp 19898 89
imp 19899 89
imp 19894 19900
imp 19901 89
imp 19902 4393
imp 19890 19903
+ 13783 17
= 19905 494
imp 19906 89
all 19907
imp 19908 89
imp 19909 89
imp 12992 19910
imp 19911 89
= 7 12988
imp 19913 89
all 19914
imp 19915 89
+ 13783 5
= 19917 494
imp 19918 89
all 19919
imp 19920 89
imp 19921 89
imp 19916 19922
imp 19923 89
imp 19924 104
imp 19912 19925
all 19926
= 267 902
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 265 19932
imp 19933 89
= 279 902
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
imp 278 19939
imp 19940 89
imp 19941 104
imp 19934 19942
all 19943
all 19944
spec 291 127 2224
spec 19945 293 19946
spec 19927 5 19947
spec 19904 1 19948
+ 12962 5
= 457 19950
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
imp 19894 19955
imp 19956 89
imp 19957 19902
+ 13805 5
= 19959 494
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
imp 806 19964
imp 19965 89
imp 815 19966
all 19967
= 902 300
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 298 19973
imp 19974 89
= 309 902
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 298 19980
imp 19981 89
imp 19975 19982
all 19983
all 19984
spec 320 127 2224
spec 19985 112 19986
spec 19968 17 19987
spec 19958 5 19988
mp 336 19989 2224
mp 19882 19949 19990
spec 19958 1 19988
mp 348 19992 2224
mp 19451 19991 19993
intro 19994
intro 19995
gen 19996
gen 19997
gen 19998
gen 19999
gen 20000
mp 355 19874 20001
intro 20002
mp 306 2224 19501
intro 20004
dne 20005
mp 298 2224 20006
spec 19877 1 2224
= 19513 1
subst 20009 300 127 13529 19520
mp 310 20008 20010
intro 20011
mp 19879 2224 20012
intro 20013
gen 20014
mp 303 13522 20015
intro 20016
dne 20017
mp 313 20007 20018
intro 20019
intro 20020
gen 20021
gen 20022
gen 20023
gen 20024
mp 321 20003 20025
intro 20026
imp 251 89
all 20028
= 247 19658
= 10895 12663
imp 20031 9945
spec 10903 17 10904
spec 20032 246 20033
+ 6314 127
= 20035 1
+ 5093 112
+ 6314 112
= 20037 20038
imp 627 4393
imp 121 20040
spec 214 5 2224
spec 20041 1 20042
= 400 241
imp 20044 89
all 20045
imp 20046 89
= 239 458
imp 20048 89
all 20049
imp 20050 89
+ 502 112
= 20052 457
+ 5093 127
= 20054 457
imp 20055 204
imp 20053 20056
imp 20051 20057
= 1046 1022
imp 20059 89
all 20060
imp 20061 89
+ 1120 127
= 20063 494
+ 7256 240
= 20065 494
imp 20066 204
imp 20064 20067
imp 20062 20068
all 20069
= 2366 1222
imp 20071 89
all 20072
imp 20073 89
+ 1668 240
= 20075 902
+ 6574 17
= 20077 902
imp 20078 204
imp 20076 20079
imp 20074 20080
all 20081
all 20082
+ 1223 112
= 20084 935
* 1222 1
+ 20086 17
= 20087 935
imp 20088 204
imp 20085 20089
imp 4178 20090
all 20091
all 20092
all 20093
= 247 1036
= 250 1036
imp 20096 204
imp 20095 20097
imp 245 20098
all 20099
all 20100
all 20101
all 20102
spec 259 240 2224
spec 20103 127 20104
spec 20094 17 20105
spec 20083 112 20106
spec 20070 1 20107
spec 20058 5 20108
mp 20047 20109 2224
mp 251 20110 2224
mp 248 20111 2224
mp 108 20043 20112
= 20035 457
= 20037 457
imp 20115 627
imp 20114 20116
imp 3641 20117
+ 1120 240
= 20119 494
+ 7256 127
= 20121 494
imp 20122 204
imp 20120 20123
imp 3807 20124
all 20125
+ 1668 457
= 20127 902
imp 20128 20079
imp 4003 20129
all 20130
all 20131
spec 20094 112 20105
spec 20132 17 20133
spec 20126 5 20134
spec 20118 1 20135
mp 245 20136 2224
mp 248 20137 2224
mp 251 20138 2224
mp 204 20113 20139
subst 4283 5 1 20140 4551
subst 4553 1 5 20141 4606
refl 19658
law 20143
subst 20039 5 1 20142 20144
= 1 20052
refl 250
law 20147
subst 20146 250 240 2224 20148
subst 10765 250 19658 20145 20149
subst 20036 240 19658 20150 2224
mp 20030 20034 20151
mp 3377 2224 20152
intro 20153
gen 20154
mp 20029 2224 20155
intro 20156
dne 20157
mp 37 2224 20158
intro 20159
gen 20160
mp 270 2224 20161
intro 20162
dne 20163
intro 20164
mp 283 2224 2224
intro 20166
intro 20167
mp 285 2224 20168
intro 20169
dne 20170
mp 283 20165 20171
intro 20172
mp 285 2224 19735
intro 20174
dne 20175
mp 278 20173 20176
intro 20177
mp 286 20178 2224
intro 20179
mp 271 2224 2224
intro 20181
intro 20182
mp 273 2224 20183
intro 20184
dne 20185
mp 271 20180 20186
intro 20187
mp 265 2224 2224
intro 20189
intro 20190
mp 273 2224 20191
intro 20192
dne 20193
mp 265 20188 20194
intro 20195
mp 274 20196 2224
intro 20197
intro 20198
gen 20199
gen 20200
gen 20201
gen 20202
mp 292 20027 20203
intro 20204
s 20035
+ 20206 1
= 20207 20035
imp 20208 89
all 20209
imp 20210 89
spec 181 247 2224
+ 20052 1
= 20213 20035
imp 20214 89
all 20215
imp 20216 89
= 20207 20052
imp 20218 89
all 20219
imp 20220 89
+ 6317 240
s 20222
+ 20223 1
+ 6313 127
= 20224 20225
imp 20226 89
all 20227
imp 20228 89
+ 20225 1
= 20230 5
imp 20231 89
all 20232
imp 20233 89
= 20224 5
imp 20235 89
all 20236
imp 20237 89
imp 20234 20238
imp 20229 20239
* 1022 127
+ 20241 457
s 20242
+ 20243 1
= 20244 17
imp 20245 89
all 20246
imp 20247 89
= 20244 5
imp 20249 89
all 20250
imp 20251 89
imp 108 20252
imp 20248 20253
all 20254
s 247
spec 125 20256 2224
spec 20255 250 20257
spec 20240 247 20258
+ 6314 241
+ 20260 1
= 20261 20052
imp 20262 89
all 20263
imp 20264 89
= 20207 20260
imp 20266 89
all 20267
imp 20268 89
+ 6317 458
= 20224 20270
imp 20271 89
all 20272
imp 20273 89
+ 20270 1
= 20275 5
imp 20276 89
all 20277
imp 20278 89
imp 20279 20238
imp 20274 20280
spec 20255 19694 20257
spec 20281 250 20282
+ 6314 238
+ 20284 1
= 20285 20260
imp 20286 89
all 20287
imp 20288 89
= 20207 20284
imp 20290 89
all 20291
imp 20292 89
+ 6317 241
= 20224 20294
imp 20295 89
all 20296
imp 20297 89
+ 20294 1
= 20299 5
imp 20300 89
all 20301
imp 20302 89
imp 20303 20238
imp 20298 20304
+ 246 261
spec 20255 20306 20257
spec 20305 19694 20307
= 20256 20306
= 20206 1
imp 20310 20238
spec 110 20256 2224
spec 20311 20306 20312
= 1 20284
addS 246 112
law 20315
refl 20306
law 20317
subst 20314 20306 20256 20316 20318
mp 20309 20313 20319
mp 20293 20308 20320
+ 6314 1
= 20322 6314
imp 20323 89
all 20324
imp 20325 89
+ 6317 1
= 20327 6317
imp 20328 89
all 20329
imp 20330 89
+ 6317 5
= 20299 20332
imp 20333 89
all 20334
imp 20335 89
imp 3394 20336
imp 20331 20337
+ 20241 1
= 20339 20241
imp 20340 89
all 20341
imp 20342 89
+ 20241 17
+ 20344 1
+ 20241 5
= 20345 20346
imp 20347 89
all 20348
imp 20349 89
imp 108 20350
imp 20343 20351
all 20352
+ 11960 1
= 20354 112
imp 20355 89
all 20356
imp 20357 89
+ 11960 17
+ 20359 1
= 20360 135
imp 20361 89
all 20362
imp 20363 89
imp 108 20364
imp 20358 20365
all 20366
all 20367
spec 144 246 2224
spec 20368 246 20369
spec 20353 261 20370
spec 20338 238 20371
spec 92 246 2224
mp 20326 20372 20373
mp 245 20374 2224
mp 20289 20321 20375
mp 20269 20283 20376
+ 502 1
= 20378 20052
imp 20379 89
all 20380
imp 20381 89
= 20261 502
imp 20383 89
all 20384
imp 20385 89
= 20275 6313
imp 20387 89
all 20388
imp 20389 89
+ 6313 1
= 20391 5
imp 20392 89
all 20393
imp 20394 89
imp 20395 20279
imp 20390 20396
+ 20241 1022
+ 20398 1
= 20399 17
imp 20400 89
all 20401
imp 20402 89
= 20399 5
imp 20404 89
all 20405
imp 20406 89
imp 108 20407
imp 20403 20408
all 20409
spec 125 19694 2224
spec 20410 249 20411
spec 20397 250 20412
* 241 168
+ 20414 1
= 20415 502
imp 20416 89
all 20417
imp 20418 89
= 20261 20414
imp 20420 89
all 20421
imp 20422 89
* 458 261
= 20275 20424
imp 20425 89
all 20426
imp 20427 89
+ 20424 1
= 20429 5
imp 20430 89
all 20431
imp 20432 89
imp 20433 20279
imp 20428 20434
spec 20410 19690 20411
spec 20435 249 20436
= 19694 19690
= 20260 1
imp 20439 20279
spec 110 19694 2224
spec 20440 19690 20441
= 1 20414
mulS 238 5
law 20444
refl 19690
law 20446
subst 20443 19690 19694 20445 20447
mp 20438 20442 20448
mp 20423 20437 20449
= 20429 1120
imp 20451 89
all 20452
imp 20453 89
imp 9590 20454
imp 19329 20455
= 1023 1022
imp 20457 89
all 20458
imp 20459 89
+ 5096 1
= 20461 1668
imp 20462 89
all 20463
imp 20464 89
imp 108 20465
imp 20460 20466
all 20467
= 2484 112
imp 20469 89
all 20470
imp 20471 89
* 1222 17
+ 20473 1
= 20474 148
imp 20475 89
all 20476
imp 20477 89
imp 108 20478
imp 20472 20479
all 20480
all 20481
spec 157 238 2224
spec 20482 238 20483
spec 20468 6 20484
spec 20456 1 20485
mp 19325 20486 19363
mp 186 20487 2224
mp 20419 20450 20488
mp 20386 20413 20489
= 250 250
spec 20380 17 2224
mp 20491 20492 20148
intro 20493
mp 20382 20490 20494
mp 20265 20377 20495
mp 20221 20259 20496
= 250 247
= 20052 1
imp 20499 20234
spec 110 250 2224
spec 20500 247 20501
= 1 20035
refl 247
law 20504
subst 20503 247 240 2224 20505
subst 20499 240 247 20506 2224
mp 20498 20502 20507
mp 20217 20497 20508
mp 20211 20212 20509
intro 20510
mp 186 20511 18803
intro 20512
dne 20513
intro 20514
intro 20515
intro 20516
gen 20517
gen 20518
gen 20519
gen 20520
gen 20521
gen 20522
mp 260 20205 20523
intro 20524
imp 4553 89
spec 209 5 15933
imp 635 627
spec 206 5 2224
spec 20528 1 20529
mp 200 20530 2224
mp 204 20527 20531
spec 18413 1 18414
subst 4553 1 5 2224 4606
mp 104 20533 20534
mp 108 2224 20535
intro 20536
mp 20526 20532 20537
intro 20538
gen 20539
gen 20540
mp 237 20525 20541
intro 20542
imp 117 89
= 221 220
* 112 193
= 220 20546
imp 20547 3379
imp 1311 20548
= 20546 221
= 112 5
imp 20550 20551
imp 13670 20552
all 20553
spec 226 5 2224
spec 20554 17 20555
spec 20549 1 20556
imp 18244 672
spec 206 17 2224
spec 20558 5 20559
mp 20544 20560 2224
mp 683 20557 20561
* 112 6
= 1 20563
refl 220
law 20565
subst 20564 220 221 2224 20566
mp 20545 20562 20567
subst 4283 5 17 20568 4551
mp 37 2224 20569
intro 20570
= 20546 220
imp 20572 3377
imp 132 20573
* 127 193
= 20575 221
= 127 5
imp 20576 20577
imp 12653 20578
all 20579
spec 226 17 2224
spec 20580 5 20581
spec 20574 1 20582
mp 117 20583 2224
mp 222 20584 2224
mp 37 2224 20585
intro 20586
mp 20544 20571 20587
intro 20588
dne 20589
intro 20590
gen 20591
gen 20592
gen 20593
mp 230 20543 20594
intro 20595
= 17844 0
= 127 128
= 1 4826
refl 4793
law 20600
subst 20599 4793 112 15109 20601
subst 20598 0 1 18162 20602
subst 10010 113 17 2224 20603
intro 20604
= 19696 0
= 8311 0
imp 20607 191
spec 218 64 2224
spec 20608 1 20609
+ 8224 5
= 20611 1
= 1 18253
mulS 1 5
law 20614
refl 17844
law 20616
subst 20613 17844 19696 20615 20617
subst 20612 17844 0 2224 20618
mp 20606 20610 20619
mp 191 20605 20620
intro 20621
+ 20563 17844
+ 20563 0
= 20623 20624
+ 1 18253
= 20626 2856
= 18253 0
imp 20627 20628
+ 1 18258
= 20630 13
= 18258 5
imp 20631 20632
all 20633
spec 46 17844 2224
spec 20634 0 20635
spec 20629 20563 20636
* 127 168
+ 20638 18253
= 20639 1
* 113 6
* 6491 168
= 20642 1
* 17 6
* 112 168
= 20645 1
+ 20638 0
= 1 20647
add0 20563
law 20649
refl 20624
law 20651
subst 20648 20624 20563 20650 20652
= 1 20638
refl 20563
law 20655
subst 20654 20563 20644 2224 20656
subst 20646 20563 20624 20653 20657
* 1 168
= 20642 20659
refl 20641
law 20661
subst 20660 113 17 2224 20662
subst 20643 20644 20624 20658 20663
+ 7512 112
+ 64 20665
+ 1 20666
= 1 20642
* 12663 5988
+ 5 127
* 20670 16626
= 20671 1
+ 1 64
+ 20673 20665
+ 16878 1
+ 5 8311
= 20675 20676
spec 22 64 14136
spec 20677 20665 20678
* 1 5988
* 112 5988
+ 20680 20681
* 5 16626
* 127 16626
+ 20683 20684
= 20685 1
+ 20673 20681
+ 16878 20684
= 20688 20675
= 20684 1
+ 112 7512
spec 14561 7512 14562
+ 14958 148
* 127 51
+ 20694 146
= 20695 1
+ 112 148
+ 127 146
= 20698 128
refl 20697
law 20700
subst 20699 148 7512 15479 20701
= 20695 17188
spec 53 112 2224
refl 20693
law 20705
subst 20703 14958 112 20704 20706
subst 20696 20697 20691 20702 20707
* 127 428
+ 20694 8027
= 20709 20710
spec 16956 51 16957
spec 20711 5 20712
subst 20690 20693 20691 20708 20713
subst 20690 20691 20665 20692 20714
refl 20687
law 20716
subst 20689 20681 20665 20715 20717
+ 1 20684
= 20685 20719
= 20683 1
+ 52 64
+ 4957 8224
+ 1 8224
= 20723 20724
refl 20722
law 20726
subst 20725 52 1 3359 20727
spec 14249 5 14250
subst 20721 20722 20673 20728 20729
refl 20682
law 20731
subst 20720 20680 20673 20730 20732
subst 20686 20687 20674 20718 20733
* 20670 1
+ 59 8027
= 20735 20736
spec 79 112 14260
spec 20737 5988 20738
subst 20672 20682 20674 20734 20739
subst 20672 20674 20667 20679 20740
* 12663 6
* 20670 168
= 20743 20735
refl 20742
law 20745
subst 20744 6 5988 16657 20746
spec 14561 1 14562
subst 20660 113 12663 20748 20662
subst 20643 20742 20669 20747 20749
subst 20643 20669 20667 20741 20750
subst 20668 20641 20667 20751 20662
+ 20665 20673
+ 7559 127
+ 20754 16878
= 20755 1
+ 64 112
+ 1 20757
+ 7512 20758
+ 8224 127
+ 5 20760
+ 7559 20761
= 20762 1
+ 7512 20757
+ 1 20764
+ 7559 20760
+ 5 20766
= 20767 8
+ 7559 8311
+ 8224 16087
= 20769 20770
spec 17080 64 17081
spec 20771 112 20772
refl 20765
law 20774
subst 20768 20764 20666 20773 20775
spec 17080 1 17081
spec 16089 20757 20777
subst 20763 20765 20667 20776 20778
+ 112 20673
+ 7512 20780
+ 127 16878
+ 7559 20782
= 20783 16087
= 20782 1
+ 112 64
+ 1 20786
+ 127 8224
+ 5 20788
= 20789 8
spec 14561 64 14562
refl 20787
law 20792
subst 20790 20786 20757 20791 20793
spec 14582 64 14583
subst 20785 20787 20758 20794 20795
refl 20781
law 20797
subst 20784 20780 20758 20796 20798
+ 20754 1
+ 7559 128
= 20800 20801
+ 7514 5
+ 20803 1
= 20804 17076
all 20805
spec 23 7512 2224
spec 20806 112 20807
spec 20802 20673 20808
subst 20756 20781 20759 20799 20809
subst 20756 20759 20667 20779 20810
+ 20665 17844
+ 20754 18253
= 20813 20800
= 18253 1
= 18253 59
subst 20816 6 5988 16657 20617
subst 20815 20680 20673 20730 20817
refl 20812
law 20819
subst 20814 17844 20673 20818 20820
= 20639 20626
= 20638 1
= 20638 8027
subst 20824 6 5988 16657 20656
subst 20823 20681 20665 20715 20825
refl 20623
law 20827
subst 20822 20563 20665 20826 20828
subst 20640 20812 20753 20821 20829
subst 20640 20753 20667 20811 20830
subst 20640 20667 20641 20752 20831
subst 20640 20641 20624 20664 20832
mp 20625 20637 20833
mp 20597 20622 20834
mp 3377 2224 20835
intro 20836
gen 20837
mp 116 2224 20838
intro 20839
dne 20840
intro 20841
intro 20842
gen 20843
gen 20844
gen 20845
mp 227 20596 20846
intro 20847
+ 5 193
= 20849 0
imp 20850 2620
imp 217 20851
all 20852
= 2856 0
imp 20854 1633
ind 217
mp 20855 20856 9584
= 9 0
nz 8
law 20859
s 18
= 20861 1
+ 17 6
= 1 20863
addS 5 1
law 20865
refl 20849
law 20867
subst 20864 20849 9 20866 20868
subst 20862 20849 0 2224 20869
mp 20858 20860 20870
intro 20871
dne 20872
intro 20873
intro 20874
gen 20875
mp 20853 20857 20876
gen 20877
mp 219 20848 20878
intro 20879
spec 11789 1 11790
mp 108 20881 2224
mp 187 20882 2224
mp 186 9602 20883
mp 204 20884 2224
mp 4751 9586 20885
intro 20886
dne 20887
intro 20888
intro 20889
gen 20890
gen 20891
mp 215 20880 20892
intro 20893
mp 192 18159 2224
spec 1303 1 2224
= 3502 1
= 1 133
refl 135
law 20899
subst 20898 135 17 2224 20900
subst 3405 17 135 20901 3407
= 3502 128
+ 51 12663
+ 112 193
+ 127 6
= 1 20906
= 20906 1
+ 112 428
+ 127 5988
= 20910 1
+ 51 113
+ 51 6491
= 20913 428
refl 20912
law 20915
subst 20914 113 12663 20748 20916
+ 127 428
+ 51 128
= 20918 20919
spec 14573 51 14574
spec 20920 1 20921
subst 20911 20912 20904 20917 20922
= 20906 128
refl 20905
law 20925
subst 20924 193 428 2872 20926
subst 20908 20909 20904 20923 20927
subst 20907 20905 20904 20928 20926
+ 2173 1
+ 2926 5
= 20931 1
+ 2926 1
= 20933 20919
spec 5992 112 5993
spec 20934 1 20935
subst 20932 20912 20904 20917 20936
= 3502 13
refl 400
law 20939
subst 20938 261 2173 15119 20940
subst 20897 20930 20904 20937 20941
subst 20897 20904 20905 20929 20942
subst 20903 193 5 17398 20943
subst 20897 135 17 20902 20944
mp 1264 20896 20945
intro 20946
mp 1305 2224 20947
intro 20948
gen 20949
mp 196 20895 20950
intro 20951
dne 20952
mp 1267 2224 20953
intro 20954
= 112 113
= 1 4793
refl 4785
law 20958
subst 20957 4785 17 17026 20959
subst 20956 0 1 18162 20960
subst 3381 25 5 2224 20961
mp 37 2224 20962
intro 20963
dne 20964
mp 1267 2224 20965
intro 20966
mp 192 20955 20967
intro 20968
dne 20969
mp 1267 2224 20970
intro 20971
gen 20972
mp 107 2224 20973
intro 20974
dne 20975
intro 20976
intro 20977
gen 20978
gen 20979
mp 211 20894 20980
intro 20981
= 8 168
imp 20983 89
all 20984
imp 20985 89
imp 569 20986
all 20987
imp 206 20988
all 20989
imp 97 89
imp 20991 2752
all 20992
ind 206
mp 97 2224 15715
intro 20995
dne 20996
intro 20997
gen 20998
mp 20993 20994 20999
= 25 261
imp 21001 89
all 21002
imp 21003 89
spec 175 1 2224
spec 174 17 21005
spec 20558 1 2224
= 239 6
imp 21008 89
all 21009
imp 21010 89
imp 848 21011
spec 175 17 2224
spec 21012 1 21013
mp 121 21014 2224
subst 3386 193 5 17398 21015
mp 1267 2224 21016
intro 21017
mp 635 21007 21018
mp 627 21006 21019
subst 18240 193 5 17398 21020
mp 21004 2224 21021
intro 21022
gen 21023
mp 196 20895 21024
intro 21025
dne 21026
mp 20986 2224 21027
intro 21028
spec 97 6 2224
subst 18173 0 1 18162 21030
mp 20986 2224 21031
intro 21032
mp 192 21029 21033
intro 21034
dne 21035
intro 21036
gen 21037
intro 21038
gen 21039
mp 20990 21000 21040
mp 207 20982 21041
intro 21042
imp 2620 89
= 6 193
imp 21045 89
all 21046
imp 21047 89
imp 21044 21048
imp 198 21049
all 21050
imp 1633 89
= 0 193
imp 21053 89
all 21054
imp 21055 89
imp 21052 21056
ind 198
mp 1633 2224 9583
intro 21059
dne 21060
intro 21061
mp 21057 21058 21062
= 193 193
spec 21046 1 2224
mp 21064 21065 2874
intro 21066
intro 21067
intro 21068
gen 21069
mp 21051 21063 21070
mp 199 21043 21071
intro 21072
spec 110 1 2224
spec 109 5 21074
subst 4283 5 1 2224 4551
mp 4553 21075 21076
mp 204 9603 21077
mp 4751 9586 21078
intro 21079
intro 21080
gen 21081
gen 21082
mp 190 21073 21083
intro 21084
nz 1
law 21086
= 20849 2858
+ 1 6
= 21089 2856
= 6 0
imp 21090 21091
+ 1 168
= 21093 13
= 168 5
imp 21094 21095
all 21096
spec 46 193 2224
spec 21097 0 21098
spec 21092 5 21099
= 20863 1
= 1 4785
refl 2858
law 21103
subst 21102 2858 5 4952 21104
subst 16625 5 2858 21105 2224
+ 17 5988
= 21107 1
+ 17 428
= 21109 16635
spec 14416 51 14417
spec 21110 1 21111
subst 21108 5990 16622 16633 21112
= 20863 25
subst 21114 193 428 2872 20868
subst 21101 15573 16622 21113 21115
subst 21101 16622 7 16662 21116
subst 21101 7 2858 21106 21117
mp 21088 21100 21118
mp 2620 21087 21119
mp 89 2224 21120
intro 21121
gen 21122
mp 179 2224 21123
intro 21124
dne 21125
intro 21126
gen 21127
mp 182 21085 21128
intro 21129
spec 18523 1 2224
+ 261 5
= 21132 193
= 1 135
refl 25
law 21135
subst 21134 25 5 2224 21136
subst 4283 5 25 21137 4551
= 21132 1
+ 51 42
s 25
s 135
= 1 21142
= 21142 1
+ 42 51
+ 5 112
+ 21146 51
= 21147 1
+ 1 16626
spec 15574 17 15576
+ 1 16643
+ 5 15102
= 21152 8
refl 21151
law 21154
subst 21153 16643 16626 17021 21155
+ 21146 1
= 21157 14414
spec 22 17 14136
spec 21158 51 21159
subst 21148 21151 21149 21156 21160
subst 21148 21149 21140 21150 21161
s 42
= 1 21147
+ 42 0
s 21165
+ 21146 0
s 21167
= 21168 193
add0 42
law 21170
refl 21166
law 21172
subst 21169 21165 42 21171 21173
addS 42 0
law 21175
subst 21148 21166 21163 21174 21176
refl 21145
law 21178
subst 21164 21145 21163 21177 21179
= 21142 193
spec 12664 1 12665
refl 21141
law 21183
subst 21181 25 42 21182 21184
subst 21144 21163 21145 21180 21185
subst 21144 21145 21140 21162 21186
subst 21143 21141 21140 21187 21184
+ 2173 5
= 21189 1
+ 51 135
= 21191 428
refl 16635
law 21193
subst 21192 25 42 21182 21194
= 20930 20912
spec 5992 17 5993
spec 21196 1 21197
subst 21190 16635 21140 21195 21198
= 21132 13
refl 169
law 21201
subst 21200 168 16626 17036 21202
subst 21139 16634 21140 21199 21203
subst 21139 21140 21141 21188 21204
subst 21133 25 5 21138 21205
mp 170 21131 21206
intro 21207
mp 18525 2224 21208
intro 21209
gen 21210
mp 107 2224 21211
intro 21212
dne 21213
intro 21214
gen 21215
gen 21216
mp 176 21130 21217
intro 21218
spec 130 1 2224
+ 113 5
= 21221 18
= 6492 113
= 6491 112
imp 21223 21224
= 12355 8
= 12354 5
imp 21226 21227
all 21228
spec 40 113 2224
spec 21229 17 21230
spec 21225 5 21231
+ 6491 17
= 21233 1
+ 1 21146
+ 133 5
= 1 21236
= 21236 1
+ 17 127
+ 21239 5
= 21240 1
+ 5 12663
spec 32 112 14432
+ 17 6491
= 21244 25
refl 14414
law 21246
subst 21245 113 12663 20748 21247
+ 21239 1
+ 17 128
= 21249 21250
spec 14095 112 14096
spec 21251 1 21252
subst 21241 14414 21242 21248 21253
subst 21241 21242 21235 21243 21254
= 21236 13
spec 14561 5 14562
refl 159
law 21258
subst 21256 135 21146 21257 21259
subst 21238 21157 21235 21255 21260
subst 21237 159 21235 21261 21259
+ 12663 5
+ 20670 17
= 21264 1
+ 1 135
+ 5 133
= 21267 8
refl 21266
law 21269
subst 21268 135 21146 21257 21270
+ 20670 1
= 21272 14581
spec 22 112 14136
spec 21273 5 21274
subst 21265 21266 21235 21271 21275
= 21233 42
refl 21221
law 21278
subst 21277 113 12663 20748 21279
subst 21234 21263 21235 21276 21280
subst 21234 21235 159 21262 21281
subst 21234 159 18 2224 21282
mp 21222 21232 21283
mp 114 21220 21284
intro 21285
mp 132 2224 21286
intro 21287
gen 21288
mp 162 2224 21289
intro 21290
dne 21291
intro 21292
gen 21293
gen 21294
gen 21295
mp 167 21219 21296
intro 21297
+ 8016 1
= 21299 146
imp 21300 89
all 21301
imp 21302 89
+ 8018 1
= 21304 8016
imp 21305 89
all 21306
imp 21307 89
+ 7512 8027
+ 8016 21309
= 21310 146
spec 21306 21309 2224
+ 7559 64
+ 8018 21313
= 21314 6439
= 1 13993
refl 764
law 21317
subst 21316 764 127 2224 21318
subst 10781 127 764 21319 10919
* 13993 5
+ 7559 21321
+ 8018 21322
* 13993 1
= 21323 21324
= 1 6491
refl 113
law 21327
subst 21326 113 17 2224 21328
subst 3405 17 113 21329 3407
= 21323 1
+ 7512 7514
+ 8077 21332
+ 64 21333
* 764 113
* 13993 6491
= 1 21336
= 21336 1
+ 5 240
* 21339 12663
+ 17 457
* 21341 20670
= 21342 1
+ 64 7512
+ 8077 7514
+ 21344 21345
+ 8224 7559
+ 8079 7531
+ 21347 21348
= 21349 1
+ 7512 21345
+ 64 21351
+ 7559 21348
+ 8224 21353
= 21354 8311
+ 7559 14067
+ 8079 16087
= 21356 21357
spec 17080 8077 17081
spec 21358 7514 21359
refl 21352
law 21361
subst 21355 21351 21333 21360 21362
+ 21347 1
= 21364 20770
spec 9237 7512 9238
spec 21365 21345 21366
subst 21350 21352 21334 21363 21367
* 5 12663
* 240 12663
+ 21369 21370
* 17 20670
* 457 20670
+ 21372 21373
= 21374 1
+ 21344 21370
+ 21347 21373
= 21377 21364
= 21373 1
+ 8086 8016
+ 8088 8018
= 21381 1
+ 8077 8016
+ 8079 8018
= 21384 14067
refl 21383
law 21386
subst 21385 8016 7514 8021 21387
+ 1 8018
= 21381 21389
refl 21380
law 21391
subst 21390 8086 8077 8092 21392
subst 21382 21383 21345 21388 21393
* 457 8
+ 8088 6383
= 21395 21396
spec 8167 1 8168
spec 21397 112 21398
subst 21379 21380 21345 21394 21399
refl 21376
law 21401
subst 21378 21370 21345 21400 21402
+ 1 21373
= 21374 21404
= 21372 1
+ 59 7512
+ 69 7559
= 21408 16900
refl 21407
law 21410
subst 21409 59 64 8325 21411
spec 72 112 8759
subst 21406 21407 21344 21412 21413
refl 21371
law 21415
subst 21405 21369 21344 21414 21416
subst 21375 21376 21346 21403 21417
* 21341 1
+ 70 6383
= 21419 21420
spec 8359 240 8360
spec 21421 12663 21422
subst 21343 21371 21346 21418 21423
subst 21343 21346 21334 21368 21424
* 21339 113
* 21341 6491
= 21427 21419
refl 21426
law 21429
subst 21428 113 12663 20748 21430
* 1 6491
= 21336 21432
spec 6094 5 6095
refl 21335
law 21435
subst 21433 764 21339 21434 21436
subst 21338 21426 21340 21431 21437
subst 21338 21340 21334 21425 21438
subst 21337 21335 21334 21439 21436
+ 8077 7512
+ 64 21441
+ 7514 21442
+ 8079 7559
+ 8224 21444
+ 7531 21445
= 21446 1
+ 7514 21441
+ 64 21448
+ 7531 21444
+ 8224 21450
= 21451 8311
= 21450 1
+ 7514 7512
+ 8077 21454
+ 7531 7559
+ 8079 21456
= 21457 14067
+ 7531 1
+ 1 7531
= 21459 21460
spec 15 7514 2224
spec 21461 7512 21462
refl 21455
law 21464
subst 21458 21454 21332 21463 21465
+ 7531 14067
+ 8079 21459
= 21467 21468
+ 7553 8
+ 7553 1
+ 5 21471
= 21470 21472
all 21473
spec 34 7514 2224
spec 21474 8077 21475
spec 21469 7512 21476
subst 21453 21455 21333 21466 21477
refl 21449
law 21479
subst 21452 21448 21333 21478 21480
+ 7531 8311
+ 8224 21459
= 21482 21483
spec 21474 64 21475
spec 21484 21441 21485
subst 21447 21449 21334 21481 21486
* 764 1
+ 7512 21488
+ 7514 21489
+ 7531 21322
= 21491 21459
= 21322 1
+ 64 8077
+ 7512 21494
+ 8224 8079
+ 7559 21496
= 21497 1
+ 7512 8077
+ 64 21499
+ 7559 8079
+ 8224 21501
= 21502 8311
spec 16901 8077 16902
refl 21500
law 21505
subst 21503 21499 21441 21504 21506
spec 20771 8077 20772
subst 21498 21500 21442 21507 21508
= 21322 16087
= 21321 1
* 21339 1
* 21341 5
= 21513 1
+ 59 8086
+ 69 8088
= 21516 1
+ 64 8086
+ 8224 8088
= 21519 8311
refl 21518
law 21521
subst 21520 8086 8077 8092 21522
= 21516 8773
refl 21515
law 21525
subst 21524 59 64 8325 21526
subst 21517 21518 21494 21523 21527
spec 21421 1 21422
subst 21514 21515 21494 21528 21529
= 21321 64
refl 21488
law 21532
subst 21531 764 21339 21434 21533
subst 21511 21512 21494 21530 21534
refl 21489
law 21536
subst 21510 21488 21494 21535 21537
subst 21493 21495 21442 21509 21538
refl 21490
law 21540
subst 21492 21489 21442 21539 21541
+ 1 21322
= 21323 21543
+ 8016 21489
refl 21545
law 21546
subst 21544 8016 7514 8021 21547
subst 21331 21490 21443 21542 21548
subst 21331 21443 21334 21487 21549
subst 21331 21334 21335 21440 21550
subst 21325 113 17 21330 21551
subst 21315 764 127 21320 21552
mp 21311 21312 21553
intro 21554
mp 21308 2224 21555
intro 21556
gen 21557
mp 116 2224 21558
intro 21559
dne 21560
mp 21303 2224 21561
intro 21562
gen 21563
mp 131 2224 21564
intro 21565
dne 21566
intro 21567
intro 21568
gen 21569
gen 21570
gen 21571
gen 21572
mp 158 21298 21573
intro 21574
+ 1177 1
= 21576 133
imp 21577 89
all 21578
imp 21579 89
+ 9502 1
= 21581 1177
imp 21582 89
all 21583
imp 21584 89
+ 1177 8
= 21586 133
spec 21583 8 2224
+ 9502 18
= 21589 12663
+ 13993 1
= 21589 21591
= 21589 1
+ 112 240
+ 5 21594
+ 1 21595
+ 764 113
+ 13993 6491
= 1 21598
= 21598 1
+ 21339 12663
+ 21341 20670
= 21602 1
+ 1 21594
+ 5 21604
spec 32 21594 14432
+ 240 12663
+ 5 21607
+ 457 20670
+ 17 21609
= 21610 25
= 21609 1
+ 1 1177
+ 5 9502
= 21614 8
spec 6094 112 6095
refl 21613
law 21617
subst 21615 1177 21594 21616 21618
+ 457 8
+ 5 1030
= 21620 21621
spec 5954 1 5955
spec 21622 112 21623
subst 21612 21613 21604 21619 21624
refl 21608
law 21626
subst 21611 21607 21604 21625 21627
+ 21341 1
+ 17 1030
= 21629 21630
spec 14095 240 14096
spec 21631 12663 21632
subst 21603 21608 21605 21628 21633
subst 21603 21605 21596 21606 21634
+ 21339 113
+ 21341 6491
= 21637 21629
refl 21636
law 21639
subst 21638 113 12663 20748 21640
+ 1 6491
= 21598 21642
refl 21597
law 21644
subst 21643 764 21339 21434 21645
subst 21600 21636 21601 21641 21646
subst 21600 21601 21596 21635 21647
subst 21599 21597 21596 21648 21645
+ 21594 13
+ 127 457
+ 21651 14145
= 21652 1
+ 1 21339
+ 112 21654
+ 5 21341
+ 127 21656
= 21657 1
+ 112 21339
+ 1 21659
+ 127 21341
+ 5 21661
= 21662 8
+ 127 25
= 21664 21250
spec 14573 5 14574
spec 21665 240 21666
refl 21660
law 21668
subst 21663 21659 21595 21667 21669
spec 14582 21339 14583
subst 21658 21660 21596 21670 21671
+ 240 13
+ 112 21673
+ 457 14145
+ 127 21675
= 21676 128
= 21675 1
+ 1 764
+ 5 13993
= 21680 8
refl 21679
law 21682
subst 21681 764 21339 21434 21683
spec 21622 5 21623
subst 21678 21679 21654 21684 21685
refl 21674
law 21687
subst 21677 21673 21654 21686 21688
+ 21651 1
+ 127 1030
= 21690 21691
+ 764 1
= 21693 14570
all 21694
spec 23 112 2224
spec 21695 240 21696
spec 21692 13 21697
subst 21653 21674 21655 21689 21698
subst 21653 21655 21596 21672 21699
+ 21594 8
+ 21651 18
= 21702 21690
refl 21701
law 21704
subst 21703 8 13 14374 21705
+ 1 18
= 21589 21707
refl 21586
law 21709
subst 21708 1177 21594 21616 21710
subst 21593 21701 21650 21706 21711
subst 21593 21650 21596 21700 21712
subst 21593 21596 21597 21649 21713
subst 21592 113 17 21330 21714
subst 21590 764 127 21320 21715
mp 21587 21588 21716
intro 21717
mp 21585 2224 21718
intro 21719
gen 21720
mp 116 2224 21721
intro 21722
dne 21723
mp 21580 2224 21724
intro 21725
gen 21726
mp 131 2224 21727
intro 21728
dne 21729
intro 21730
intro 21731
gen 21732
gen 21733
gen 21734
gen 21735
mp 145 21575 21736
intro 21737
= 6493 17
spec 18436 8 2224
+ 240 18
= 21741 1
= 21741 13
= 1 12354
subst 21744 6491 112 2224 12487
subst 4597 112 6491 21745 4599
+ 1 20670
+ 12354 5
= 1 21748
= 21748 1
+ 12660 5
= 21751 1
+ 5 10895
spec 32 127 14432
+ 17 764
= 21755 25
spec 9217 1 9218
refl 14581
law 21758
subst 21756 128 10895 21757 21759
+ 12660 1
+ 17 3510
= 21761 21762
spec 14095 127 14096
spec 21763 1 21764
subst 21752 14581 21753 21760 21765
subst 21752 21753 21747 21754 21766
= 21748 13
spec 9217 5 9218
refl 6492
law 21770
subst 21768 6491 20670 21769 21771
subst 21750 21272 21747 21767 21772
subst 21749 6492 21747 21773 21771
+ 127 13
+ 240 14145
= 21776 1
+ 5 12354
= 21778 8
refl 21642
law 21780
subst 21779 6491 20670 21769 21781
all 21622
spec 34 127 2224
spec 21783 1 21784
spec 14572 5 21785
subst 21777 21642 21747 21782 21786
= 21741 3510
refl 6493
law 21789
subst 21788 8 13 14374 21790
subst 21742 21775 21747 21787 21791
subst 21742 21747 6492 21774 21792
subst 21743 6491 112 21746 21793
subst 21742 113 17 21330 21794
mp 21739 21740 21795
intro 21796
mp 18438 2224 21797
intro 21798
gen 21799
mp 116 2224 21800
intro 21801
dne 21802
mp 13670 2224 21803
intro 21804
gen 21805
mp 116 2224 21806
intro 21807
dne 21808
intro 21809
intro 21810
gen 21811
gen 21812
gen 21813
mp 126 21738 21814
intro 21815
= 2858 1
spec 106 0 2224
= 4785 1
subst 21819 5 1 2224 4952
mp 21817 21818 21820
intro 21821
intro 21822
gen 21823
gen 21824
mp 111 21816 21825
intro 21826
= 2850 193
spec 100 51 2224
subst 2855 428 193 2875 2852
mp 21828 21829 21830
intro 21831
gen 21832
mp 103 21827 21833
intro 21834
spec 95 1 2224
spec 3 1 2224
mp 3 21836 21837
intro 21838
gen 21839
mp 98 21835 21840
intro 21841
= 2856 1
spec 90 0 2224
mp 21843 21844 2862
intro 21845
gen 21846
mp 93 21842 21847
intro 21848
* 69 193
* 17 221
= 21850 21851
imp 84 21852
all 21853
* 1 0
* 5 21855
= 1695 21856
ind 84
* 69 0
= 21859 1
* 5 0
* 17 0
= 21862 70
= 1 21861
mul0 1
law 21865
refl 21855
law 21867
subst 21864 21855 0 21866 21868
refl 21861
law 21870
subst 21863 0 21855 21869 21871
= 1 21862
mul0 5
law 21874
subst 21873 21861 0 21875 21871
subst 9957 21861 21856 21872 21876
mul0 59
law 21878
subst 21860 0 21856 21877 21879
mp 21857 21858 21880
* 657 6
= 21882 1
+ 82 69
* 657 5
+ 21885 657
= 21886 1
+ 83 69
+ 17321 657
= 21889 1
+ 59 5
* 17 21891
+ 69 17
* 112 21893
= 21894 601
= 1 20644
mulS 5 1
law 21897
refl 221
law 21899
subst 21896 221 21891 21898 21900
refl 21892
law 21902
subst 21895 21891 221 21901 21903
= 1 21894
+ 69 1
* 112 21906
+ 17321 601
= 21907 21908
spec 14972 59 14973
spec 21909 5 21910
subst 21905 21892 21888 21911 21903
subst 21890 21892 21851 21904 21912
= 21886 16431
refl 21884
law 21915
subst 21914 82 83 2224 21916
subst 21887 21888 21851 21913 21917
mulS 69 1
law 21919
subst 21883 21884 21851 21918 21920
intro 21921
gen 21922
mp 21854 21881 21923
gen 21924
gen 21925
mp 87 21849 21926
intro 21927
* 5027 5
= 21929 1
* 1 18
* 5 5027
= 21932 1
+ 8322 64
+ 7512 8224
= 21935 1
+ 70 64
+ 148 8224
+ 148 1
= 21938 21939
spec 66 1 2224
spec 65 5 21941
refl 21937
law 21943
subst 21940 64 59 21942 21944
= 21935 20724
spec 65 17 21941
refl 21934
law 21948
subst 21946 8322 70 21947 21949
subst 21936 21937 77 21945 21950
* 5 113
+ 7512 59
= 21952 21953
spec 73 17 14235
spec 21954 5 21955
subst 21933 21934 77 21951 21956
* 5027 1
* 1 5027
= 21958 21959
spec 66 18 2224
spec 21960 1 21961
subst 21930 21931 77 21957 21962
gen 21963
gen 21964
gen 21965
mp 81 21928 21966
intro 21967
* 17 20849
+ 69 220
= 21969 21970
imp 72 21971
all 21972
* 5 2856
+ 59 21861
= 21974 21975
ind 72
* 17 2858
= 21978 1
= 69 1
+ 59 0
+ 69 0
= 21982 21906
refl 21981
law 21984
subst 21983 0 21861 21876 21985
= 1 21982
add0 59
law 21988
subst 21987 21981 59 21989 21985
subst 21980 21981 21975 21986 21990
= 21978 70
refl 21974
law 21993
subst 21992 2856 1 2862 21994
subst 21979 59 21975 21991 21995
mp 21976 21977 21996
* 112 20863
= 21998 1
* 17 9
* 112 20861
= 22001 1
+ 68 17
* 112 18
+ 22004 112
= 22005 1
+ 71 17
+ 657 148
+ 22008 112
= 22009 1
+ 70 17
+ 69 22011
+ 148 112
+ 657 22013
+ 657 1
= 22014 22015
mulS 17 1
law 22017
subst 20564 220 22011 22018 20566
refl 22012
law 22020
subst 22016 22011 220 22019 22021
+ 22008 1
+ 657 21939
= 22023 22024
+ 9678 5
+ 22026 1
+ 9678 8
= 22027 22028
all 22029
spec 23 69 2224
spec 22030 70 22031
spec 22025 17 22032
subst 22010 22012 21970 22022 22033
= 22005 12663
refl 22003
law 22036
subst 22035 68 71 2224 22037
subst 22006 22007 21970 22034 22038
mulS 17 8
law 22040
subst 22002 22003 21970 22039 22041
= 21998 601
refl 21969
law 22044
subst 22043 20849 9 20866 22045
subst 21999 22000 21970 22042 22046
intro 22047
gen 22048
mp 21973 21997 22049
gen 22050
gen 22051
mp 75 21968 22052
intro 22053
= 221 19438
imp 65 22055
all 22056
= 21855 48
ind 65
= 21861 1
* 0 5
= 1 22061
spec 49 1 2224
refl 48
law 22064
subst 22062 48 0 22063 22065
subst 22060 0 48 22066 21866
mp 22058 22059 22067
= 20644 1
= 21893 1
+ 64 5
= 1 11805
spec 62 1 2224
spec 61 5 22073
refl 19438
law 22075
subst 22072 19438 22071 22074 22076
= 21893 42
refl 21891
law 22079
subst 22078 59 64 2224 22080
subst 22070 22071 19438 22077 22081
subst 22069 21891 19438 22082 21898
intro 22083
gen 22084
mp 22057 22068 22085
gen 22086
mp 67 22054 22087
intro 22088
* 6 193
+ 221 193
= 22090 22091
imp 61 22092
all 22093
+ 21855 0
= 19578 22095
ind 61
= 19582 1
+ 21861 0
= 1 22099
add0 21855
law 22101
refl 22095
law 22103
subst 22100 22095 21855 22102 22104
subst 9957 21855 22095 22105 21869
subst 22098 0 22095 22106 19586
mp 22096 22097 22107
* 168 6
= 22109 1
+ 377 168
= 22111 1
+ 60 6
+ 69 5
+ 22114 168
= 22115 1
+ 60 5
s 22117
+ 22114 17
s 22119
= 22120 1
+ 21891 1
s 22122
+ 21893 5
s 22124
= 22125 1
+ 21891 193
+ 21893 6
= 22128 21089
refl 22127
law 22130
subst 22129 21891 221 21901 22131
= 1 22128
addS 21891 1
law 22134
subst 22133 22127 22123 22135 22131
subst 22126 22127 22091 22132 22136
= 22120 193
+ 22114 1
+ 21906 5
= 22139 22140
+ 747 1
+ 22015 5
= 22142 22143
all 22144
spec 29 59 2224
spec 22145 1 22146
spec 22141 5 22147
refl 22118
law 22149
subst 22138 22117 22122 22148 22150
subst 22121 22123 22091 22137 22151
addS 60 5
law 22153
subst 22116 22118 22091 22152 22154
= 22111 21093
subst 22156 58 60 2224 19706
subst 22112 22113 22091 22155 22157
mulS 6 1
law 22159
subst 22110 19704 22091 22158 22160
intro 22161
gen 22162
mp 22094 22108 22163
gen 22164
mp 63 22089 22165
intro 22166
* 51 193
= 22168 193
imp 56 22169
all 22170
* 51 0
= 22172 0
ind 56
mul0 51
law 22175
mp 22173 22174 22176
* 51 6
= 22178 1
+ 55 51
+ 358 51
= 22181 1
+ 55 0
s 22183
+ 358 0
s 22185
= 22186 1
s 55
= 359 193
refl 22188
law 22190
subst 22189 55 1 2224 22191
= 22186 193
add0 55
law 22194
refl 22184
law 22196
subst 22193 22183 55 22195 22197
subst 22187 22188 193 22192 22198
addS 55 0
law 22200
subst 22182 22184 193 22199 22201
mulS 51 1
law 22203
subst 22179 22180 193 22202 22204
intro 22205
gen 22206
mp 22171 22177 22207
mp 57 22167 22208
intro 22209
= 4957 1
+ 21855 1
+ 21861 5
= 22213 1
= 22213 13
refl 22212
law 22216
subst 22215 21855 0 21866 22217
subst 22214 2 1 21837 22218
mulS 1 0
law 22220
subst 22211 22212 1 22219 22221
gen 22222
mp 54 22210 22223
intro 22224
* 0 193
= 22226 0
imp 49 22227
all 22228
* 0 0
= 22230 0
ind 49
mul0 0
law 22233
mp 22231 22232 22234
* 0 6
= 22236 1
+ 48 0
+ 22061 0
= 22239 1
add0 48
law 22241
subst 22240 48 0 2224 22242
mulS 0 1
law 22244
subst 22237 22238 0 22243 22245
intro 22246
gen 22247
mp 22229 22235 22248
mp 50 22225 22249
intro 22250
= 113 25
imp 22252 3377
= 128 8
imp 22254 20577
all 22255
spec 40 17 2224
spec 22256 5 22257
spec 22253 1 22258
= 135 1
= 21146 1
spec 14 5 2851
subst 22261 13 8 22262 2224
subst 22260 42 8 22263 21182
mp 36 22259 22264
intro 22265
gen 22266
gen 22267
gen 22268
mp 47 22251 22269
intro 22270
+ 17 193
= 22272 20849
imp 22273 37
imp 38 22274
all 22275
= 2858 2856
imp 22277 104
ind 38
subst 21819 2856 1 2862 2224
subst 4393 2858 1 22280 21105
intro 22281
mp 22278 22279 22282
= 21141 9
inj 25 8
law 22285
+ 112 6
= 22287 1
subst 22288 20849 9 20866 2224
= 1 22287
addS 17 1
law 22291
refl 22272
law 22293
subst 22290 22272 21141 22292 22294
subst 21144 22272 9 22289 22295
mp 22284 22286 22296
mp 36 2224 22297
intro 22298
intro 22299
gen 22300
mp 22276 22283 22301
gen 22302
gen 22303
mp 41 22271 22304
intro 22305
+ 112 18
= 22307 1
+ 5027 5
= 22309 1
+ 14145 1
+ 17 112
+ 22312 1
= 22313 14833
spec 14095 17 14096
spec 22314 1 22315
= 22309 13
spec 12664 5 12665
refl 19
law 22319
subst 22317 18 14145 22318 22320
subst 22310 22311 31 22316 22321
= 1 22309
+ 5027 1
= 22324 14832
spec 6495 5 6496
spec 22325 1 22326
subst 22323 19 20 22327 22320
subst 22308 19 31 22322 22328
gen 22329
gen 22330
gen 22331
mp 35 22306 22332
intro 22333
+ 17 13
+ 135 17
= 1 22336
spec 6495 1 6496
spec 14094 5 22338
refl 26
law 22340
subst 22337 26 22335 22339 22341
= 22307 113
refl 20
law 22344
subst 22343 8 13 14374 22345
subst 22308 22335 26 22342 22346
subst 22310 20 26 22347 22327
gen 22348
gen 22349
gen 22350
mp 30 22334 22351
intro 22352
+ 18 193
+ 17 20849
= 22354 22355
imp 21 22356
all 22357
+ 8 0
+ 5 2856
= 22359 22360
ind 21
+ 18 0
= 22363 1
= 18 25
= 1 2858
refl 2856
law 22367
subst 22366 2856 1 2862 22368
subst 22365 1 2856 22369 4613
add0 8
law 22371
subst 22364 8 22360 22370 22372
mp 22361 22362 22373
+ 5027 6
= 22375 1
s 19
s 22309
= 22378 1
s 20
s 22307
= 22381 1
+ 17 9
+ 112 20861
= 22384 113
refl 22383
law 22386
subst 22385 9 20849 20869 22387
= 1 22384
addS 17 8
law 22390
subst 22389 22383 22380 22391 22387
subst 22382 22383 22355 22388 22392
= 22378 193
refl 22377
law 22395
subst 22394 19 20 2224 22396
subst 22379 22380 22355 22393 22397
addS 18 1
law 22399
subst 22376 22377 22355 22398 22400
intro 22401
gen 22402
mp 22358 22374 22403
gen 22404
gen 22405
mp 24 22353 22406
intro 22407
= 20849 16617
imp 14 22409
all 22410
= 2856 2
ind 14
= 1 3072
refl 2
law 22415
subst 22414 2 1 21837 22416
subst 21817 1 2 22417 2862
mp 22412 22413 22418
s 13
= 1 16620
spec 11 1 2224
spec 10 5 22422
subst 22421 16617 22420 22423 16668
= 20861 193
refl 9
law 22426
subst 22425 8 13 2224 22427
subst 20862 22420 16617 22424 22428
subst 21101 9 16617 22429 20866
intro 22430
gen 22431
mp 22411 22419 22432
gen 22433
mp 16 22408 22434
intro 22435
+ 6 193
s 20849
= 22437 22438
imp 10 22439
all 22440
+ 193 0
= 22442 2857
ind 10
+ 6 0
= 22445 1
subst 21045 1 2856 22369 2874
add0 193
law 22448
subst 22446 193 2857 22447 22449
mp 22443 22444 22450
+ 168 6
= 22452 1
s 7
s 16623
= 22455 1
s 9
s 20861
= 22458 193
refl 22457
law 22460
subst 22459 9 20849 20869 22461
= 22455 193
refl 22454
law 22464
subst 22463 7 9 2224 22465
subst 22456 22457 22438 22462 22466
addS 6 1
law 22468
subst 22453 22454 22438 22467 22469
intro 22470
gen 22471
mp 22441 22451 22472
gen 22473
mp 12 22436 22474
intro 22475
+ 0 193
= 22477 193
imp 3 22478
all 22479
+ 0 0
= 22481 0
ind 3
mp 22482 22483 4687
+ 0 6
= 22485 1
s 2
s 3072
= 22488 193
refl 22487
law 22490
subst 22489 2 1 2224 22491
addS 0 1
law 22493
subst 22486 22487 193 22492 22494
intro 22495
gen 22496
mp 22480 22484 22497
mp 4 22476 22498"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ 0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ 0) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ 0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ 0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n2)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ 0) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ 0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) ∧ (n1 = (n2 * n3)))))) → (n1 = n0)))) :=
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
