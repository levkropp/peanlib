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
+ 1 3
= 264 5
imp 265 9
all 266
imp 267 9
imp 263 268
all 269
+ 5 3
= 271 13
imp 272 9
all 273
imp 274 9
imp 270 275
imp 275 270
imp 277 9
imp 276 278
imp 279 9
all 280
all 281"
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
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 0 0
imp 186 894
+ 127 112
= 896 446
v n10
= 169 898
imp 899 89
all 900
imp 901 89
imp 902 297
all 903
all 904
+ 638 1
s 765
* 907 5
s 908
= 906 909
imp 910 89
all 911
imp 912 89
* 1 909
+ 914 446
= 17 915
imp 916 89
all 917
imp 918 89
imp 919 89
imp 913 920
imp 921 89
imp 922 89
imp 905 923
imp 924 89
imp 925 89
imp 258 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
= 169 798
imp 935 89
all 936
imp 937 89
imp 938 297
all 939
all 940
s 597
* 942 5
s 943
= 637 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 127
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 89
imp 941 958
imp 959 89
imp 960 89
imp 258 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 169 765
imp 970 89
all 971
imp 972 89
imp 973 297
all 974
all 975
* 848 5
s 977
= 740 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 112
= 17 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
imp 991 89
imp 976 992
imp 993 89
imp 994 89
imp 258 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
* 59 0
= 1004 17
imp 1005 89
imp 1003 1006
imp 1007 89
imp 1008 89
imp 969 1009
imp 1010 89
imp 1011 89
imp 934 1012
imp 1013 89
imp 1014 89
imp 897 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
all 1027
imp 1028 89
imp 204 1029
imp 1030 89
imp 895 1031
imp 1032 89
imp 186 1033
all 1034
all 1035
+ 446 112
= 1037 590
v n11
= 169 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 297
all 1044
all 1045
s 798
* 1047 5
s 1048
= 906 1049
imp 1050 89
all 1051
imp 1052 89
* 1 1049
+ 1054 446
= 17 1055
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1053 1060
imp 1061 89
imp 1062 89
imp 1046 1063
imp 1064 89
imp 1065 89
imp 258 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
= 637 909
imp 1075 89
all 1076
imp 1077 89
+ 914 127
= 17 1079
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1078 1084
imp 1085 89
imp 1086 89
imp 905 1087
imp 1088 89
imp 1089 89
imp 258 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
* 59 127
= 1099 17
+ 942 1
= 1101 590
imp 1102 89
all 1103
imp 1104 89
= 127 0
imp 1105 1106
+ 590 1
= 1108 597
imp 1109 89
all 1110
imp 1111 89
+ 798 112
= 1113 898
v n15
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 297
all 1120
all 1121
v n13
s 1123
* 1124 5
s 1125
= 906 1126
imp 1127 89
all 1128
imp 1129 89
* 1 1126
+ 1131 446
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1130 1137
imp 1138 89
imp 1139 89
imp 1122 1140
imp 1141 89
imp 1142 89
imp 258 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
v n14
= 169 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 297
all 1157
all 1158
v n12
s 1160
* 1161 5
s 1162
= 637 1163
imp 1164 89
all 1165
imp 1166 89
* 1 1163
+ 1168 127
= 17 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1167 1174
imp 1175 89
imp 1176 89
imp 1159 1177
imp 1178 89
imp 1179 89
imp 258 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
* 59 765
= 1189 17
imp 1190 89
imp 1003 1191
imp 1192 89
imp 1193 89
imp 1188 1194
imp 1195 89
imp 1196 89
imp 1151 1197
imp 1198 89
imp 1199 89
imp 1114 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1112 1214
imp 1215 89
imp 1107 1216
imp 1217 89
imp 1100 1218
imp 1003 1219
imp 1098 1220
imp 1074 1221
imp 1038 1222
all 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
= 7 0
imp 1231 89
all 1232
imp 1233 89
= 51 0
imp 1234 1235
+ 0 112
= 1237 127
= 906 944
imp 1239 89
all 1240
imp 1241 89
+ 949 446
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1242 1248
imp 1249 89
imp 1250 89
imp 941 1251
imp 1252 89
imp 1253 89
imp 258 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
= 637 245
imp 1263 89
all 1264
imp 1265 89
+ 250 127
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 1274 89
imp 300 1275
imp 1276 89
imp 1277 89
imp 258 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
* 59 51
= 1287 17
imp 1288 89
imp 1003 1289
imp 1290 89
imp 1291 89
imp 1286 1292
imp 1293 89
imp 1294 89
imp 1262 1295
imp 1296 89
imp 1297 89
imp 1238 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 97 1312
imp 1313 89
imp 1236 1314
imp 1315 89
all 1316
= 740 245
imp 1318 89
all 1319
imp 1320 89
+ 250 112
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1321 1327
imp 1328 89
imp 1329 89
imp 300 1330
imp 1331 89
imp 1332 89
imp 258 1333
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
= 740 861
imp 1345 89
all 1346
imp 1347 89
+ 866 112
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 855 1357
imp 1358 89
imp 1359 89
imp 258 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
= 169 597
imp 1369 89
all 1370
imp 1371 89
imp 1372 297
all 1373
all 1374
* 638 5
s 1376
= 740 1377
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
imp 258 1394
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
= 637 1377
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
imp 258 1429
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
imp 1003 1100
imp 1098 1443
imp 1074 1444
imp 1038 1445
imp 1218 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
+ 380 17
= 1455 127
= 906 127
imp 1457 89
all 1458
imp 1459 89
= 5 0
imp 1460 1461
= 128 446
imp 1463 89
all 1464
imp 1465 89
+ 597 112
= 1467 765
= 169 1123
imp 1469 89
all 1470
imp 1471 89
imp 1472 297
all 1473
all 1474
s 1039
* 1476 5
s 1477
= 906 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 446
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
imp 258 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 169 1160
imp 1504 89
all 1505
imp 1506 89
imp 1507 297
all 1508
all 1509
s 898
* 1511 5
s 1512
= 637 1513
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
imp 258 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
* 59 446
= 1539 17
imp 1540 89
imp 1003 1541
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
= 906 636
imp 1569 89
all 1570
imp 1571 89
imp 1572 191
= 637 446
imp 1574 89
all 1575
imp 1576 89
+ 942 112
= 1578 765
= 169 1161
imp 1580 89
all 1581
imp 1582 89
imp 1583 297
all 1584
all 1585
s 1511
* 1587 5
s 1588
= 637 1589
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
imp 258 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1100 89
imp 1003 1615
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
s 638
+ 1643 1
= 1644 636
imp 1645 89
all 1646
imp 1647 89
imp 1648 216
= 1578 907
= 169 1124
imp 1651 89
all 1652
imp 1653 89
imp 1654 297
all 1655
all 1656
s 1476
* 1658 5
s 1659
= 906 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 446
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
imp 258 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
+ 446 127
* 59 1686
= 1687 17
imp 1688 89
imp 1003 1689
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
imp 642 1712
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
imp 847 326
all 1725
all 1726
= 740 17
imp 1728 89
all 1729
imp 1730 89
imp 1731 191
imp 1098 1618
imp 1733 89
imp 1734 89
imp 1074 1735
imp 1736 89
imp 1737 89
imp 1038 1738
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
imp 457 1752
imp 1753 89
imp 1732 1754
imp 1755 89
imp 1756 191
imp 1731 1757
all 1758
all 1759
all 1760
= 637 112
imp 1762 89
all 1763
imp 1764 89
imp 1765 1461
= 113 127
imp 1767 89
all 1768
imp 1769 89
+ 590 112
= 1771 597
= 906 1513
imp 1773 89
all 1774
imp 1775 89
+ 1518 446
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
imp 258 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
= 637 1049
imp 1797 89
all 1798
imp 1799 89
+ 1054 127
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1046 1809
imp 1810 89
imp 1811 89
imp 258 1812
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
imp 180 1235
= 896 127
imp 969 1292
imp 1878 89
imp 1879 89
imp 1262 1880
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
= 637 380
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 740 127
imp 1908 89
all 1909
imp 1910 89
+ 848 112
= 1912 597
= 169 1476
imp 1914 89
all 1915
imp 1916 89
imp 1917 297
all 1918
all 1919
s 1047
* 1921 5
s 1922
= 637 1923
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
imp 258 1940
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
+ 859 1
= 1973 380
imp 1974 89
all 1975
imp 1976 89
imp 1977 216
= 740 636
imp 1979 89
all 1980
imp 1981 89
= 1912 942
= 906 1589
imp 1984 89
all 1985
imp 1986 89
+ 1594 446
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
imp 258 1999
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
= 637 978
imp 2043 89
all 2044
imp 2045 89
+ 983 127
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 976 2055
imp 2056 89
imp 2057 89
imp 258 2058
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
imp 1105 191
imp 1188 1618
imp 2111 89
imp 2112 89
imp 1151 2113
imp 2114 89
imp 2115 89
imp 1114 2116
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
imp 2127 89
all 2128
imp 2129 89
imp 1112 2130
imp 2131 89
imp 2110 2132
imp 2133 89
= 127 59
imp 2135 89
imp 2134 2136
imp 2137 89
imp 2138 89
imp 1098 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2091 2092
imp 2066 2148
imp 2147 2149
all 2150
all 2151
all 2152
all 2153
all 2154
imp 2104 191
imp 1731 2156
all 2157
all 2158
all 2159
imp 1756 326
imp 457 2161
all 2162
all 2163
all 2164
+ 848 1
= 2166 446
imp 2167 89
all 2168
imp 2169 89
imp 2170 191
+ 446 1
= 2172 590
imp 2173 89
all 2174
imp 2175 89
+ 765 112
= 2177 798
= 906 1163
imp 2179 89
all 2180
imp 2181 89
+ 1168 446
= 17 2183
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
imp 2182 2188
imp 2189 89
imp 2190 89
imp 1159 2191
imp 2192 89
imp 2193 89
imp 258 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
= 637 1478
imp 2203 89
all 2204
imp 2205 89
+ 1483 127
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 2214 89
imp 1475 2215
imp 2216 89
imp 2217 89
imp 258 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 1618
imp 2227 89
imp 2228 89
imp 2202 2229
imp 2230 89
imp 2231 89
imp 2178 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2176 2246
imp 2247 89
imp 2171 2248
imp 2249 89
imp 2250 2093
imp 2251 89
imp 2252 89
imp 969 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 108
imp 1844 2262
all 2263
all 2264
all 2265
all 2266
imp 2104 326
imp 457 2268
all 2269
all 2270
all 2271
all 2268
imp 204 2273
imp 2273 204
hyp
= 740 5
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2281 361
spec 240 5 2276
spec 2282 1 2283
= 2166 127
imp 2285 89
all 2286
imp 2287 89
imp 2288 191
= 128 590
imp 2290 89
all 2291
imp 2292 89
= 1467 798
imp 2202 2070
imp 2295 89
imp 2296 89
imp 2294 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2293 2311
imp 2312 89
imp 2289 2313
imp 2314 89
imp 2315 2093
imp 2316 89
imp 2317 89
imp 2066 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
spec 2108 5 2276
spec 2329 1 2330
= 0 1
imp 2332 89
imp 326 2333
spec 189 0 2276
spec 2334 1 2335
imp 2261 326
spec 2337 1 2276
mp 2104 2338 2276
mp 326 2336 2339
= 1 5
refl 1
law 2342
subst 2341 1 0 2276 2343
mp 2332 2340 2344
intro 2345
imp 2261 191
imp 1765 2347
= 906 17
imp 2349 89
all 2350
imp 2351 89
= 1101 127
imp 2353 89
all 2354
imp 2355 89
imp 2356 191
= 128 597
imp 2358 89
all 2359
imp 2360 89
= 1467 898
imp 1151 2070
imp 2363 89
imp 2364 89
imp 2362 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2361 2379
imp 2380 89
imp 2357 2381
imp 2382 89
imp 2383 2093
imp 2384 89
imp 2385 89
imp 2066 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 191
imp 2352 2395
all 2396
spec 2159 17 2276
spec 2397 5 2398
spec 2348 1 2399
mp 1731 2400 2276
mp 2104 2401 2276
mp 191 2346 2402
mp 89 2276 2403
intro 2404
gen 2405
mp 2106 2331 2406
intro 2407
dne 2408
intro 2409
mp 238 2284 2410
intro 2411
mp 2275 2276 2412
imp 1770 2337
= 25 446
imp 2415 89
all 2416
imp 2417 89
imp 2394 326
imp 2418 2419
all 2420
spec 2271 17 2276
spec 2421 5 2422
spec 2414 1 2423
mp 457 2424 2276
mp 2104 2425 2276
intro 2426
gen 2427
intro 2428
mp 2274 2413 2429
intro 2430
gen 2431
gen 2432
intro 2433
imp 1869 89
all 2435
imp 2352 191
= 1037 765
imp 1503 1735
imp 2439 89
imp 2440 89
imp 2438 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2418 2455
imp 2456 89
imp 2437 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
spec 2041 17 2276
spec 2462 5 2463
imp 108 326
imp 322 2465
all 2466
spec 125 51 2276
spec 2467 1 2468
spec 2466 5 2469
imp 2091 326
imp 1466 2471
= 25 590
imp 2473 89
all 2474
imp 2475 89
= 2166 17
imp 2477 89
all 2478
imp 2479 89
imp 2480 191
= 1037 798
imp 2202 1735
imp 2483 89
imp 2484 89
imp 2482 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2476 2499
imp 2500 89
imp 2481 2501
imp 2502 89
imp 2503 326
imp 2476 2504
all 2505
spec 2164 112 2276
spec 2506 17 2507
spec 2472 1 2508
mp 1770 2509 2276
mp 1869 2510 2276
mp 326 2470 2511
= 112 59
imp 2513 89
imp 2250 2514
imp 2515 89
imp 2516 89
imp 969 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2134 2093
imp 2526 89
imp 2527 89
imp 1098 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 108
imp 1568 2537
imp 2170 1461
imp 2226 1544
imp 2540 89
imp 2541 89
imp 2202 2542
imp 2543 89
imp 2544 89
imp 2178 2545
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
imp 2176 2559
imp 2560 89
imp 2539 2561
imp 2562 89
+ 907 1
= 2564 597
imp 2565 89
all 2566
imp 2567 89
imp 2568 191
+ 597 1
= 2570 765
imp 2571 89
all 2572
imp 2573 89
+ 898 112
= 2575 1039
v n16
= 169 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 297
all 2582
all 2583
s 1152
* 2585 5
s 2586
= 906 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 446
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2584 2601
imp 2602 89
imp 2603 89
imp 258 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
= 637 1126
imp 2613 89
all 2614
imp 2615 89
+ 1131 127
= 17 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
imp 2624 89
imp 1122 2625
imp 2626 89
imp 2627 89
imp 258 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 1618
imp 2637 89
imp 2638 89
imp 2612 2639
imp 2640 89
imp 2641 89
imp 2576 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2574 2656
imp 2657 89
imp 2569 2658
imp 2659 89
imp 2660 2093
imp 2661 89
imp 2662 89
imp 1820 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2671 108
imp 2563 2672
all 2673
= 1101 112
imp 2675 89
all 2676
imp 2677 89
imp 2678 1461
= 113 597
imp 2680 89
all 2681
imp 2682 89
= 1771 898
imp 1151 1823
imp 2685 89
imp 2686 89
imp 2684 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2683 2701
imp 2702 89
imp 2679 2703
imp 2704 89
+ 1047 1
= 2706 446
imp 2707 89
all 2708
imp 2709 89
imp 2710 191
= 2172 798
imp 2712 89
all 2713
imp 2714 89
= 2177 1160
v n17
= 169 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 297
all 2722
all 2723
s 1115
* 2725 5
s 2726
= 906 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 446
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 89
imp 2724 2741
imp 2742 89
imp 2743 89
imp 258 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 2229
imp 2753 89
imp 2754 89
imp 2716 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2715 2769
imp 2770 89
imp 2711 2771
imp 2772 89
imp 2773 2093
imp 2774 89
imp 2775 89
imp 969 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 108
imp 2705 2785
all 2786
all 2787
spec 2266 112 2276
spec 2788 17 2789
spec 2674 1 2790
spec 2538 5 2791
mp 1869 2792 2276
mp 2525 2793 2276
mp 204 2512 2794
mp 322 2276 2795
intro 2796
gen 2797
mp 2436 2464 2798
intro 2799
dne 2800
intro 2801
intro 2802
gen 2803
gen 2804
gen 2805
mp 2272 2434 2806
intro 2807
imp 1003 89
all 2809
spec 892 17 2276
* 51 112
+ 2812 1
= 2813 17
imp 2814 89
all 2815
imp 2816 89
= 113 2812
imp 2818 89
all 2819
imp 2820 89
* 51 127
= 128 2822
imp 2823 89
all 2824
imp 2825 89
+ 2822 1
= 2827 5
imp 2828 89
all 2829
imp 2830 89
imp 2831 710
imp 2826 2832
= 2172 17
imp 2834 89
all 2835
imp 2836 89
= 2172 5
imp 2838 89
all 2839
imp 2840 89
imp 108 2841
imp 2837 2842
all 2843
* 51 17
spec 125 17 2276
spec 2844 2845 2846
spec 2833 5 2847
= 17 2845
= 112 1
imp 2850 710
spec 110 17 2276
spec 2851 2845 2852
= 1 2812
spec 56 17 2276
refl 2845
law 2856
subst 2854 2845 17 2855 2857
mp 2849 2853 2858
mp 2821 2848 2859
* 5 112
+ 2861 1
= 2862 17
imp 2863 89
all 2864
imp 2865 89
= 2813 2861
imp 2867 89
all 2868
imp 2869 89
* 17 127
= 2827 2871
imp 2872 89
all 2873
imp 2874 89
+ 2871 1
= 2876 5
imp 2877 89
all 2878
imp 2879 89
imp 2880 2831
imp 2875 2881
* 51 446
+ 2883 1
= 2884 17
imp 2885 89
all 2886
imp 2887 89
= 2884 5
imp 2889 89
all 2890
imp 2891 89
imp 108 2892
imp 2888 2893
all 2894
* 1 17
spec 125 2845 2276
spec 2895 2896 2897
spec 2882 5 2898
= 113 112
imp 2900 89
all 2901
imp 2902 89
= 2827 69
imp 2904 89
all 2905
imp 2906 89
imp 710 2907
imp 322 2908
+ 2845 1
= 2910 148
imp 2911 89
all 2912
imp 2913 89
imp 108 2914
imp 571 2915
all 2916
all 2917
spec 157 51 2276
spec 2918 1 2919
spec 2917 17 2920
spec 2909 17 2921
= 740 944
imp 2923 89
all 2924
imp 2925 89
+ 949 112
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 941 2935
imp 2936 89
imp 2937 89
imp 258 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 326
spec 1726 112 2276
spec 2947 1 2948
mp 1003 2949 2276
mp 326 2922 2950
spec 92 17 2276
mp 2903 2951 2952
mp 2870 2899 2953
= 2896 5
= 2861 1
imp 2956 2880
spec 110 2896 2276
spec 2957 5 2958
= 1 17
= 17 0
imp 1460 2961
* 59 590
= 2963 17
imp 2964 89
imp 1003 2965
imp 2966 89
imp 2967 89
imp 1538 2968
imp 2969 89
imp 2970 89
imp 1503 2971
imp 2972 89
imp 2973 89
imp 1468 2974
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
imp 1466 2988
imp 2989 89
imp 2962 2990
imp 2991 89
imp 2134 2514
imp 2993 89
imp 2994 89
imp 1098 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 2660 2136
imp 3004 89
imp 3005 89
imp 1820 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 2250 2092
imp 969 3015
imp 3014 3016
= 2706 765
imp 3018 89
all 3019
imp 3020 89
imp 3021 191
+ 765 1
= 3023 798
imp 3024 89
all 3025
imp 3026 89
+ 1039 112
= 3028 1160
= 637 2587
imp 3030 89
all 3031
imp 3032 89
+ 2592 127
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
imp 2584 3042
imp 3043 89
imp 3044 89
imp 258 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 1618
imp 3054 89
imp 3055 89
imp 2752 3056
imp 3057 89
imp 3058 89
imp 3029 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3027 3073
imp 3074 89
imp 3022 3075
imp 3076 89
= 446 59
imp 3078 89
imp 3077 3079
imp 3080 89
imp 3081 89
imp 1538 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 2134 2513
imp 1098 3091
imp 3090 3092
all 3093
+ 1511 1
= 3095 798
imp 3096 89
all 3097
imp 3098 89
imp 3099 191
+ 798 1
= 3101 898
imp 3102 89
all 3103
imp 3104 89
+ 1160 112
= 3106 1123
v n18
= 169 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 297
all 3113
all 3114
s 2577
* 3116 5
s 3117
= 906 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 446
= 17 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
imp 3131 89
imp 3115 3132
imp 3133 89
imp 3134 89
imp 258 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
= 637 2727
imp 3144 89
all 3145
imp 3146 89
+ 2732 127
= 17 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
imp 3155 89
imp 2724 3156
imp 3157 89
imp 3158 89
imp 258 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 1618
imp 3168 89
imp 3169 89
imp 3143 3170
imp 3171 89
imp 3172 89
imp 3107 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3105 3187
imp 3188 89
imp 3100 3189
imp 3190 89
imp 3191 2136
imp 3192 89
imp 3193 89
imp 2226 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 2660 2092
imp 1820 3203
imp 3202 3204
all 3205
all 3206
+ 1476 1
= 3208 590
imp 3209 89
all 3210
imp 3211 89
imp 3212 191
= 1108 1039
imp 3214 89
all 3215
imp 3216 89
= 1113 1152
v n19
= 169 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 297
all 3224
all 3225
s 2717
* 3227 5
s 3228
= 906 3229
imp 3230 89
all 3231
imp 3232 89
* 1 3229
+ 3234 446
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
imp 3242 89
imp 3226 3243
imp 3244 89
imp 3245 89
imp 258 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 2113
imp 3255 89
imp 3256 89
imp 3218 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3217 3271
imp 3272 89
imp 3213 3273
imp 3274 89
imp 3275 2136
imp 3276 89
imp 3277 89
imp 1098 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
= 2706 127
imp 3287 89
all 3288
imp 3289 89
imp 3290 191
= 128 798
imp 3292 89
all 3293
imp 3294 89
= 1467 1160
imp 2752 2070
imp 3297 89
imp 3298 89
imp 3296 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3295 3313
imp 3314 89
imp 3291 3315
imp 3316 89
imp 3317 2092
imp 2066 3318
imp 3286 3319
all 3320
all 3321
all 3322
spec 2154 127 2276
spec 3323 112 3324
spec 3207 5 3325
spec 3094 1 3326
spec 3017 17 3327
mp 3003 3328 2276
mp 1003 3329 2276
mp 2992 3330 2276
refl 5
law 3332
subst 2960 5 2896 3331 3333
mp 2955 2959 3334
mp 2866 2954 3335
mp 2817 2860 3336
mp 117 2276 3337
intro 3338
gen 3339
mp 2810 2811 3340
intro 3341
dne 3342
intro 3343
intro 3344
gen 3345
gen 3346
gen 3347
gen 3348
mp 2267 2808 3349
intro 3350
imp 2946 89
all 3352
spec 892 112 2276
= 313 446
imp 3355 89
all 3356
imp 3357 89
= 0 127
imp 3359 89
= 2 446
imp 3361 89
all 3362
imp 3363 89
imp 2333 326
imp 97 3365
spec 210 0 2276
spec 3366 127 3367
spec 97 127 2276
mp 3364 3368 3369
= 0 17
spec 2334 17 2335
= 740 1513
imp 3373 89
all 3374
imp 3375 89
+ 1518 112
= 17 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3376 3382
imp 3383 89
imp 3384 89
imp 1510 3385
imp 3386 89
imp 3387 89
imp 258 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 326
spec 1726 590 2276
spec 3397 17 3398
mp 1074 3399 2276
mp 571 3372 3400
= 1 112
refl 17
law 3403
subst 3402 17 0 2276 3404
mp 3371 3401 3405
intro 3406
= 82 0
= 1 446
refl 127
law 3410
subst 3409 127 0 2276 3411
* 69 0
= 3413 1
* 64 0
mul0 64
law 3416
* 1 0
= 3413 3418
= 70 2896
spec 66 5 2276
spec 3420 1 3421
refl 1004
law 3423
subst 3419 59 64 3422 3424
subst 3414 3415 0 3417 3425
subst 3408 0 127 3412 3426
* 69 446
= 1 3428
= 446 0
imp 2568 3430
* 59 798
= 3432 17
imp 3433 89
imp 1003 3434
imp 3435 89
imp 3436 89
imp 2636 3437
imp 3438 89
imp 3439 89
imp 2612 3440
imp 3441 89
imp 3442 89
imp 2576 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 2574 3457
imp 3458 89
imp 3431 3459
imp 3460 89
+ 590 127
= 3462 597
= 2166 1513
imp 3464 89
all 3465
imp 3466 89
+ 1518 590
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3467 3473
imp 3474 89
imp 3475 89
imp 1510 3476
imp 3477 89
imp 3478 89
imp 258 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
* 70 446
= 3488 112
imp 2946 3489
imp 1074 3490
imp 3487 3491
imp 3463 3492
imp 3461 3493
= 590 0
imp 3021 3495
* 59 898
= 3497 17
imp 3498 89
imp 1003 3499
imp 3500 89
imp 3501 89
imp 3053 3502
imp 3503 89
imp 3504 89
imp 2752 3505
imp 3506 89
imp 3507 89
imp 3029 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3027 3522
imp 3523 89
imp 3496 3524
imp 3525 89
+ 597 446
= 3527 765
= 1101 1478
imp 3529 89
all 3530
imp 3531 89
+ 1483 597
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3540 89
imp 1475 3541
imp 3542 89
imp 3543 89
imp 258 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
= 740 909
imp 3553 89
all 3554
imp 3555 89
+ 914 112
= 17 3557
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3556 3562
imp 3563 89
imp 3564 89
imp 905 3565
imp 3566 89
imp 3567 89
imp 258 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
= 2963 127
imp 3576 3577
imp 1538 3578
imp 3552 3579
imp 3528 3580
imp 3526 3581
all 3582
= 597 0
imp 3099 3584
* 59 1039
= 3586 17
imp 3587 89
imp 1003 3588
imp 3589 89
imp 3590 89
imp 3167 3591
imp 3592 89
imp 3593 89
imp 3143 3594
imp 3595 89
imp 3596 89
imp 3107 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3105 3611
imp 3612 89
imp 3585 3613
imp 3614 89
+ 765 590
= 3616 798
= 740 1049
imp 3618 89
all 3619
imp 3620 89
+ 1054 112
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3629 89
imp 1046 3630
imp 3631 89
imp 3632 89
imp 258 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
* 59 597
= 3642 17
imp 3641 3643
imp 2226 3644
imp 2202 3645
imp 3617 3646
imp 3615 3647
all 3648
all 3649
= 3208 898
imp 3651 89
all 3652
imp 3653 89
= 765 0
imp 3654 3655
+ 898 1
= 3657 1039
imp 3658 89
all 3659
imp 3660 89
+ 1123 112
= 3662 1152
= 637 3118
imp 3664 89
all 3665
imp 3666 89
+ 3123 127
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
imp 3115 3676
imp 3677 89
imp 3678 89
imp 258 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
* 59 1160
= 3688 17
imp 3689 89
imp 1003 3690
imp 3691 89
imp 3692 89
imp 3687 3693
imp 3694 89
imp 3695 89
imp 3254 3696
imp 3697 89
imp 3698 89
imp 3663 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3661 3713
imp 3714 89
imp 3656 3715
imp 3716 89
imp 1003 1190
imp 1188 3718
imp 1151 3719
imp 1114 3720
imp 3717 3721
all 3722
all 3723
all 3724
+ 1161 1
= 3726 1039
imp 3727 89
all 3728
imp 3729 89
imp 3730 1106
+ 1039 1
= 3732 1160
imp 3733 89
all 3734
imp 3735 89
+ 1152 112
= 3737 1115
v n20
= 169 3739
imp 3740 89
all 3741
imp 3742 89
imp 3743 297
all 3744
all 3745
s 3108
* 3747 5
s 3748
= 906 3749
imp 3750 89
all 3751
imp 3752 89
* 1 3749
+ 3754 446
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
imp 258 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
= 637 3229
imp 3775 89
all 3776
imp 3777 89
+ 3234 127
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 3226 3787
imp 3788 89
imp 3789 89
imp 258 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 1194
imp 3799 89
imp 3800 89
imp 3774 3801
imp 3802 89
imp 3803 89
imp 3738 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3736 3818
imp 3819 89
imp 3731 3820
imp 3821 89
imp 2636 1443
imp 2612 3823
imp 2576 3824
imp 3822 3825
all 3826
all 3827
all 3828
all 3829
+ 1124 1
= 3831 590
imp 3832 89
all 3833
imp 3834 89
imp 3835 1106
= 1108 1123
imp 3837 89
all 3838
imp 3839 89
= 1113 2577
v n21
= 169 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 297
all 3847
all 3848
s 3219
* 3850 5
s 3851
= 906 3852
imp 3853 89
all 3854
imp 3855 89
* 1 3852
+ 3857 446
= 17 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3856 3863
imp 3864 89
imp 3865 89
imp 3849 3866
imp 3867 89
imp 3868 89
imp 258 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 1197
imp 3878 89
imp 3879 89
imp 3841 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3840 3894
imp 3895 89
imp 3836 3896
imp 3897 89
= 1037 1160
imp 2752 1444
imp 3899 3900
imp 3898 3901
all 3902
all 3903
all 3904
all 3905
all 3906
spec 1453 590 2276
spec 3907 446 3908
spec 3830 127 3909
spec 3725 112 3910
spec 3650 17 3911
spec 3583 5 3912
spec 3494 1 3913
mp 1218 3914 2276
mp 1038 3915 2276
mp 1074 3916 2276
mp 1098 3917 2276
mp 1003 3918 2276
refl 1099
law 3920
subst 3429 1099 17 3919 3921
subst 2850 1099 0 3427 3922
mp 2961 3407 3923
intro 3924
refl 0
law 3926
subst 191 0 127 2276 3927
mp 1106 3925 3928
intro 3929
mp 3360 3370 3930
mp 3358 2276 3931
intro 3932
gen 3933
mp 2810 2811 3934
intro 3935
dne 3936
mp 441 2276 3937
intro 3938
gen 3939
mp 3353 3354 3940
intro 3941
dne 3942
mp 571 2276 3943
intro 3944
gen 3945
mp 3353 3354 3946
intro 3947
dne 3948
mp 322 2276 3949
intro 3950
gen 3951
mp 456 2276 3952
intro 3953
dne 3954
intro 3955
intro 3956
gen 3957
gen 3958
gen 3959
mp 2165 3351 3960
intro 3961
imp 1402 89
all 3963
spec 892 5 2276
= 17 1
mul0 1
law 3967
imp 1765 894
imp 1820 1009
imp 3970 89
imp 3971 89
imp 1796 3972
imp 3973 89
imp 3974 89
imp 1772 3975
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
imp 1770 3989
imp 3990 89
imp 3969 3991
imp 3992 89
imp 2660 3079
imp 3994 89
imp 3995 89
imp 1820 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 2250 2513
imp 969 4005
imp 4004 4006
all 4007
imp 3077 2136
imp 4009 89
imp 4010 89
imp 1538 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 2134 2092
imp 1098 4020
imp 4019 4021
all 4022
all 4023
= 3095 590
imp 4025 89
all 4026
imp 4027 89
imp 4028 191
= 1108 898
imp 4030 89
all 4031
imp 4032 89
= 1113 1123
imp 3143 2113
imp 4035 89
imp 4036 89
imp 4034 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4033 4051
imp 4052 89
imp 4029 4053
imp 4054 89
imp 4055 2136
imp 4056 89
imp 4057 89
imp 1098 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
= 2564 127
imp 4067 89
all 4068
imp 4069 89
imp 4070 191
= 128 765
imp 4072 89
all 4073
imp 4074 89
= 1467 1039
imp 2612 2070
imp 4077 89
imp 4078 89
imp 4076 4079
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
imp 4075 4093
imp 4094 89
imp 4071 4095
imp 4096 89
imp 4097 2092
imp 2066 4098
imp 4066 4099
all 4100
all 4101
all 4102
spec 2154 112 2276
spec 4103 17 4104
spec 4024 5 4105
spec 4008 1 4106
spec 2150 0 4107
mp 2525 4108 2276
mp 1402 4109 2276
= 906 5
imp 4111 89
all 4112
imp 4113 89
imp 4114 894
= 8 446
imp 4116 89
all 4117
imp 4118 89
= 896 765
imp 1503 1012
imp 4121 89
imp 4122 89
imp 4120 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4119 4137
imp 4138 89
imp 4115 4139
imp 4140 89
imp 4114 4141
spec 1035 112 2276
spec 4142 17 4143
mp 1765 4144 2276
mp 3993 4110 4145
subst 3966 3418 0 3968 4146
mp 1461 2276 4147
intro 4148
gen 4149
mp 3964 3965 4150
intro 4151
dne 4152
intro 4153
intro 4154
gen 4155
gen 4156
gen 4157
mp 2160 3962 4158
intro 4159
= 112 69
= 127 430
= 446 1
* 127 112
= 64 4164
= 2166 909
imp 4166 89
all 4167
imp 4168 89
+ 914 590
= 17 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4169 4175
imp 4176 89
imp 4177 89
imp 905 4178
imp 4179 89
imp 4180 89
imp 258 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 3641 3966
imp 1074 4190
imp 3396 104
imp 1538 4192
all 4193
spec 1441 446 2276
spec 4194 5 4195
spec 4191 112 4196
mp 1098 4197 2276
mp 4189 4198 2276
subst 2960 5 112 4199 3333
* 127 1
= 4201 4164
imp 1105 2961
imp 1188 2968
imp 4204 89
imp 4205 89
imp 1151 4206
imp 4207 89
imp 4208 89
imp 1114 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 1112 4223
imp 4224 89
imp 4203 4225
imp 4226 89
imp 2568 1461
imp 2636 1544
imp 4229 89
imp 4230 89
imp 2612 4231
imp 4232 89
imp 4233 89
imp 2576 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 2574 4248
imp 4249 89
imp 4228 4250
imp 4251 89
imp 2660 104
imp 4252 4253
imp 3021 1461
imp 3053 1544
imp 4256 89
imp 4257 89
imp 2752 4258
imp 4259 89
imp 4260 89
imp 3029 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 3027 4275
imp 4276 89
imp 4255 4277
imp 4278 89
imp 3077 104
imp 4279 4280
all 4281
= 3095 112
imp 4283 89
all 4284
imp 4285 89
imp 4286 1461
= 113 898
imp 4288 89
all 4289
imp 4290 89
= 1771 1123
imp 3143 1823
imp 4293 89
imp 4294 89
imp 4292 4295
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
imp 4291 4309
imp 4310 89
imp 4287 4311
imp 4312 89
imp 4286 191
imp 3143 1848
imp 4315 89
imp 4316 89
imp 4292 4317
imp 4318 89
imp 4319 89
all 4320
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
imp 4291 4331
imp 4332 89
imp 4314 4333
imp 4334 89
imp 4335 104
imp 4313 4336
all 4337
all 4338
spec 1874 590 2276
spec 4339 446 4340
spec 4282 1 4341
spec 4254 17 4342
mp 2134 4343 2276
mp 4227 4344 2276
subst 2341 1 17 4345 2343
refl 430
law 4347
subst 4202 17 1 4346 4348
subst 4165 112 5 4200 4349
subst 4163 59 430 4350 2276
intro 4351
mp 2135 2276 2276
intro 4353
intro 4354
mp 2137 2276 4355
intro 4356
dne 4357
mp 2135 4352 4358
intro 4359
mp 2134 2276 2276
intro 4361
intro 4362
mp 2137 2276 4363
intro 4364
dne 4365
mp 2134 4360 4366
intro 4367
mp 2138 2276 2276
intro 4369
intro 4370
mp 2140 2276 4371
intro 4372
dne 4373
mp 2138 4368 4374
intro 4375
mp 1098 2276 2276
intro 4377
intro 4378
mp 2140 2276 4379
intro 4380
dne 4381
mp 1098 4376 4382
intro 4383
mp 2141 4384 2276
mp 4162 2276 4385
intro 4386
gen 4387
mp 2143 2276 4388
intro 4389
dne 4390
mp 4161 2276 4391
intro 4392
gen 4393
mp 2146 2276 4394
intro 4395
dne 4396
intro 4397
intro 4398
intro 4399
gen 4400
gen 4401
gen 4402
gen 4403
gen 4404
mp 2155 4160 4405
intro 4406
spec 892 1 2276
imp 2261 89
all 4409
imp 4410 89
imp 2536 89
all 4412
imp 4413 89
= 430 59
imp 4415 89
imp 2250 4416
imp 4417 89
imp 4418 89
imp 969 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
spec 4412 59 2276
= 906 978
imp 4429 89
all 4430
imp 4431 89
+ 983 446
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 976 4441
imp 4442 89
imp 4443 89
imp 258 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
= 69 70
imp 4453 89
imp 2091 4454
imp 4455 89
imp 4456 89
imp 4452 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
spec 4425 5 2276
= 59 59
imp 4464 89
imp 1869 4465
imp 4466 89
imp 4467 89
imp 1437 4468
imp 4469 89
spec 4460 1 2276
mp 1437 2276 2276
mp 1869 2276 2276
refl 59
law 4474
mp 4464 4473 4475
intro 4476
mp 4467 4472 4477
intro 4478
mp 4470 4471 4479
intro 4480
mp 4462 4463 4481
intro 4482
mp 4427 4428 4483
intro 4484
mp 4414 2276 4485
intro 4486
gen 4487
mp 2436 2464 4488
intro 4489
dne 4490
mp 4411 2276 4491
intro 4492
gen 4493
mp 891 4408 4494
intro 4495
dne 4496
gen 4497
gen 4498
mp 2109 4407 4499
intro 4500
s 380
+ 4502 1
= 4503 17
imp 4504 89
all 4505
imp 4506 89
imp 4507 191
= 25 380
imp 4509 89
all 4510
imp 4511 89
= 1037 848
= 906 1923
imp 4514 89
all 4515
imp 4516 89
+ 1928 446
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 89
imp 1920 4526
imp 4527 89
imp 4528 89
imp 258 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 1735
imp 4538 89
imp 4539 89
imp 4513 4540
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
imp 4551 89
all 4552
imp 4553 89
imp 4512 4554
imp 4555 89
imp 4508 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
all 4561
imp 2041 4562
all 4563
imp 322 191
= 25 0
imp 4566 89
all 4567
imp 4568 89
= 1037 0
= 906 245
imp 4571 89
all 4572
imp 4573 89
+ 250 446
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 89
imp 300 4583
imp 4584 89
imp 4585 89
imp 258 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 1735
imp 4595 89
imp 4596 89
imp 4570 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4569 4611
imp 4612 89
imp 4565 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
all 4618
ind 2041
imp 326 894
imp 216 89
all 4622
imp 4623 89
= 896 0
imp 4594 1012
imp 4626 89
imp 4627 89
imp 4625 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4624 4642
imp 4643 89
imp 4621 4644
imp 4645 89
spec 4616 0 2276
imp 326 4646
spec 1035 0 2276
spec 4648 1 4649
spec 3366 1 3367
spec 97 1 2276
mp 97 4651 4652
subst 191 0 1 2276 3927
mp 191 2276 4654
intro 4655
mp 2333 4653 4656
mp 326 4650 4657
mp 4646 4647 4658
intro 4659
mp 4618 2276 4660
intro 4661
imp 326 1235
imp 4594 1880
imp 4664 89
imp 4665 89
imp 4625 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4624 4680
imp 4681 89
imp 4663 4682
imp 4683 89
spec 4616 51 2276
spec 1316 0 2276
subst 4684 0 1 2344 4686
mp 4684 4685 4687
intro 4688
mp 4618 2276 4689
intro 4690
mp 192 4662 4691
intro 4692
dne 4693
gen 4694
mp 4619 4620 4695
spec 198 1 2276
mp 192 4697 2276
= 1973 112
imp 4699 89
all 4700
imp 4701 89
imp 4702 191
= 113 636
imp 4704 89
all 4705
imp 4706 89
= 1771 942
imp 2007 1848
imp 4709 89
imp 4710 89
imp 4708 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4707 4725
imp 4726 89
imp 4703 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
= 637 17
imp 4733 89
all 4734
imp 4735 89
imp 4736 191
= 25 127
imp 4738 89
all 4739
imp 4740 89
= 1037 597
imp 1796 1735
imp 4743 89
imp 4744 89
imp 4742 4745
imp 4746 89
imp 4747 89
all 4748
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
imp 4741 4759
imp 4760 89
imp 4737 4761
imp 4762 89
imp 4763 89
all 4764
spec 2462 1 2276
= 1644 127
imp 4767 89
all 4768
imp 4769 89
imp 4770 191
= 128 638
imp 4772 89
all 4773
imp 4774 89
= 1467 907
imp 1685 2070
imp 4777 89
imp 4778 89
imp 4776 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4775 4793
imp 4794 89
imp 4771 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
= 906 380
imp 4801 89
all 4802
imp 4803 89
imp 4804 191
= 740 446
imp 4806 89
all 4807
imp 4808 89
= 1912 765
imp 1503 1951
imp 4811 89
imp 4812 89
imp 4810 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4809 4827
imp 4828 89
imp 4805 4829
imp 4830 89
imp 4831 89
all 4832
imp 2503 89
all 4834
imp 4835 89
spec 4836 6 2276
s 848
+ 4838 1
= 4839 446
imp 4840 89
all 4841
imp 4842 89
imp 4843 191
= 2172 848
imp 4845 89
all 4846
imp 4847 89
= 2177 1047
= 169 2585
imp 4850 89
all 4851
imp 4852 89
imp 4853 297
all 4854
all 4855
s 1161
* 4857 5
s 4858
= 906 4859
imp 4860 89
all 4861
imp 4862 89
* 1 4859
+ 4864 446
= 17 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4863 4870
imp 4871 89
imp 4872 89
imp 4856 4873
imp 4874 89
imp 4875 89
imp 258 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 2229
imp 4885 89
imp 4886 89
imp 4849 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4848 4901
imp 4902 89
imp 4844 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4770 216
imp 1538 1692
imp 4910 89
imp 4911 89
imp 1685 4912
imp 4913 89
imp 4914 89
imp 4776 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4775 4929
imp 4930 89
imp 4909 4931
imp 4932 89
spec 4906 8 2276
= 4839 5
imp 4935 89
all 4936
imp 4937 89
= 18 0
imp 4938 4939
= 8 848
imp 4941 89
all 4942
imp 4943 89
= 896 1047
+ 590 446
* 59 4946
= 4947 17
imp 4948 89
imp 1003 4949
imp 4950 89
imp 4951 89
imp 969 4952
imp 4953 89
imp 4954 89
imp 4884 4955
imp 4956 89
imp 4957 89
imp 4945 4958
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
imp 4944 4972
imp 4973 89
imp 4940 4974
imp 4975 89
= 1 127
refl 112
law 4978
subst 4977 112 168 2276 4979
= 906 112
imp 4981 89
all 4982
imp 4983 89
imp 4984 1461
= 113 446
imp 4986 89
all 4987
imp 4988 89
= 1771 765
imp 1503 1823
imp 4991 89
imp 4992 89
imp 4990 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 4989 5007
imp 5008 89
imp 4985 5009
imp 5010 89
imp 2288 2961
imp 2202 2971
imp 5013 89
imp 5014 89
imp 2294 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 2293 5029
imp 5030 89
imp 5012 5031
imp 5032 89
= 2166 636
imp 5034 89
all 5035
imp 5036 89
imp 5037 191
= 637 590
imp 5039 89
all 5040
imp 5041 89
= 1578 798
imp 2202 1621
imp 5044 89
imp 5045 89
imp 5043 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5042 5060
imp 5061 89
imp 5038 5062
imp 5063 89
= 4839 636
imp 5065 89
all 5066
imp 5067 89
imp 5068 4566
= 637 848
imp 5070 89
all 5071
imp 5072 89
= 1578 1047
* 59 3462
= 5075 17
imp 5076 89
imp 1003 5077
imp 5078 89
imp 5079 89
imp 1614 5080
imp 5081 89
imp 5082 89
imp 4884 5083
imp 5084 89
imp 5085 89
imp 5074 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5073 5100
imp 5101 89
imp 5069 5102
imp 5103 89
imp 5064 5104
imp 5033 5105
= 1101 446
imp 5107 89
all 5108
imp 5109 89
imp 5110 1461
= 2172 597
imp 5112 89
all 5113
imp 5114 89
= 2177 898
imp 1151 2542
imp 5117 89
imp 5118 89
imp 5116 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5115 5133
imp 5134 89
imp 5111 5135
imp 5136 89
= 1101 638
imp 5138 89
all 5139
imp 5140 89
imp 5141 191
= 906 597
imp 5143 89
all 5144
imp 5145 89
+ 907 112
= 5147 898
= 637 1660
imp 5149 89
all 5150
imp 5151 89
+ 1665 127
= 17 5153
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
imp 5152 5158
imp 5159 89
imp 5160 89
imp 1657 5161
imp 5162 89
imp 5163 89
imp 258 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 1618
imp 5173 89
imp 5174 89
imp 1151 5175
imp 5176 89
imp 5177 89
imp 5148 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5146 5192
imp 5193 89
imp 5142 5194
imp 5195 89
s 942
+ 5197 1
= 5198 638
imp 5199 89
all 5200
imp 5201 89
imp 5202 216
= 906 942
imp 5204 89
all 5205
imp 5206 89
= 5147 1511
= 169 2725
imp 5209 89
all 5210
imp 5211 89
imp 5212 297
all 5213
all 5214
s 1124
* 5216 5
s 5217
= 906 5218
imp 5219 89
all 5220
imp 5221 89
* 1 5218
+ 5223 446
= 17 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5222 5229
imp 5230 89
imp 5231 89
imp 5215 5232
imp 5233 89
imp 5234 89
imp 258 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5172 1692
imp 5244 89
imp 5245 89
imp 5243 5246
imp 5247 89
imp 5248 89
imp 5208 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5207 5263
imp 5264 89
imp 5203 5265
imp 5266 89
imp 5196 5267
imp 5137 5268
all 5269
= 2564 112
imp 5271 89
all 5272
imp 5273 89
imp 5274 1461
= 113 765
imp 5276 89
all 5277
imp 5278 89
= 1771 1039
imp 2612 1823
imp 5281 89
imp 5282 89
imp 5280 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5279 5297
imp 5298 89
imp 5275 5299
imp 5300 89
= 2564 380
imp 5302 89
all 5303
imp 5304 89
imp 5305 191
= 740 765
imp 5307 89
all 5308
imp 5309 89
= 1912 1039
imp 2612 1951
imp 5312 89
imp 5313 89
imp 5311 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5310 5328
imp 5329 89
imp 5306 5330
imp 5331 89
s 907
+ 5333 1
= 5334 380
imp 5335 89
all 5336
imp 5337 89
imp 5338 216
= 740 907
imp 5340 89
all 5341
imp 5342 89
= 1912 1476
= 169 3116
imp 5345 89
all 5346
imp 5347 89
imp 5348 297
all 5349
all 5350
s 2585
* 5352 5
s 5353
= 906 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 446
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
imp 5367 89
imp 5351 5368
imp 5369 89
imp 5370 89
imp 258 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 2010
imp 5380 89
imp 5381 89
imp 5344 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5343 5396
imp 5397 89
imp 5339 5398
imp 5399 89
imp 5332 5400
imp 5301 5401
all 5402
all 5403
spec 2036 127 2276
spec 5404 17 5405
spec 5270 5 5406
spec 5106 1 5407
mp 5011 5408 2276
mp 4831 5409 2276
subst 4976 168 112 4980 5410
mp 4933 4934 5411
intro 5412
mp 4908 2276 5413
intro 5414
gen 5415
mp 4833 4837 5416
intro 5417
dne 5418
mp 4800 2276 5419
intro 5420
gen 5421
mp 4765 4766 5422
intro 5423
dne 5424
mp 4732 2276 5425
intro 5426
gen 5427
mp 196 4698 5428
intro 5429
dne 5430
mp 4561 2276 5431
intro 5432
+ 281 1
= 5434 5
imp 5435 89
all 5436
imp 5437 89
imp 5438 1235
= 8 168
imp 5440 89
all 5441
imp 5442 89
= 896 638
= 169 1511
imp 5445 89
all 5446
imp 5447 89
imp 5448 297
all 5449
all 5450
* 5333 5
s 5452
= 906 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 446
= 17 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
imp 5466 89
imp 5451 5467
imp 5468 89
imp 5469 89
imp 258 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 1880
imp 5479 89
imp 5480 89
imp 5444 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5443 5495
imp 5496 89
imp 5439 5497
imp 5498 89
spec 4559 51 2276
= 4503 5
imp 5501 89
all 5502
imp 5503 89
imp 5504 1235
= 8 380
imp 5506 89
all 5507
imp 5508 89
= 896 848
imp 4537 1880
imp 5511 89
imp 5512 89
imp 5510 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5509 5527
imp 5528 89
imp 5505 5529
imp 5530 89
spec 1316 6 2276
subst 5531 0 1 2344 5532
mp 5499 5500 5533
intro 5534
mp 4561 2276 5535
intro 5536
mp 192 5433 5537
intro 5538
dne 5539
gen 5540
intro 5541
gen 5542
mp 4564 4696 5543
mp 2042 4501 5544
intro 5545
imp 1765 89
= 112 17
imp 5548 89
= 17 112
imp 5550 89
imp 2850 89
= 637 5
imp 5553 89
all 5554
imp 5555 89
imp 5552 5556
imp 710 5557
spec 210 17 2276
spec 5558 112 5559
imp 4114 89
imp 5561 4119
spec 240 112 2276
spec 5562 17 5563
mp 5547 5564 2276
mp 1770 5560 5565
subst 3402 17 112 2276 3404
mp 5548 2276 5567
intro 5568
mp 5551 5566 5569
imp 1648 4939
imp 1614 4952
imp 5572 89
imp 5573 89
imp 1685 5574
imp 5575 89
imp 5576 89
imp 1650 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 642 5591
imp 5592 89
imp 5571 5593
imp 5594 89
imp 1572 1461
imp 1614 1544
imp 5597 89
imp 5598 89
imp 1503 5599
imp 5600 89
imp 5601 89
imp 1579 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 1577 5616
imp 5617 89
imp 5596 5618
imp 5619 89
+ 636 5
= 5621 446
= 112 0
imp 2170 5623
imp 3643 89
imp 1003 5625
imp 5626 89
imp 5627 89
imp 2226 5628
imp 5629 89
imp 5630 89
imp 2202 5631
imp 5632 89
imp 5633 89
imp 2178 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 2176 5648
imp 5649 89
imp 5624 5650
imp 5651 89
= 2166 638
imp 5653 89
all 5654
imp 5655 89
imp 5656 191
= 906 590
imp 5658 89
all 5659
imp 5660 89
= 5147 798
imp 2202 5175
imp 5663 89
imp 5664 89
imp 5662 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5661 5679
imp 5680 89
imp 5657 5681
imp 5682 89
= 4839 638
imp 5684 89
all 5685
imp 5686 89
= 113 0
imp 5687 5688
= 906 848
imp 5690 89
all 5691
imp 5692 89
= 5147 1047
+ 597 127
* 59 5695
= 5696 17
imp 5697 89
imp 1003 5698
imp 5699 89
imp 5700 89
imp 5172 5701
imp 5702 89
imp 5703 89
imp 4884 5704
imp 5705 89
imp 5706 89
imp 5694 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5693 5721
imp 5722 89
imp 5689 5723
imp 5724 89
imp 5683 5725
imp 5652 5726
imp 5622 5727
+ 638 17
= 5729 590
imp 1105 1461
imp 1188 1544
imp 5732 89
imp 5733 89
imp 1151 5734
imp 5735 89
imp 5736 89
imp 1114 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 1112 5751
imp 5752 89
imp 5731 5753
imp 5754 89
= 1101 848
imp 5756 89
all 5757
imp 5758 89
imp 5759 191
= 2166 597
imp 5761 89
all 5762
imp 5763 89
+ 1047 112
= 5765 898
= 637 4859
imp 5767 89
all 5768
imp 5769 89
+ 4864 127
= 17 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5770 5776
imp 5777 89
imp 5778 89
imp 4856 5779
imp 5780 89
imp 5781 89
imp 258 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 1618
imp 5791 89
imp 5792 89
imp 1151 5793
imp 5794 89
imp 5795 89
imp 5766 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5764 5810
imp 5811 89
imp 5760 5812
imp 5813 89
= 5198 848
imp 5815 89
all 5816
imp 5817 89
imp 5818 216
= 2166 942
imp 5820 89
all 5821
imp 5822 89
= 5765 1511
imp 5790 1692
imp 5825 89
imp 5826 89
imp 5243 5827
imp 5828 89
imp 5829 89
imp 5824 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5823 5844
imp 5845 89
imp 5819 5846
imp 5847 89
imp 5814 5848
imp 5755 5849
imp 5730 5850
all 5851
+ 848 17
= 5853 597
= 2564 942
imp 5855 89
all 5856
imp 5857 89
imp 5858 191
= 1101 765
imp 5860 89
all 5861
imp 5862 89
+ 1511 112
= 5864 1039
= 637 5218
imp 5866 89
all 5867
imp 5868 89
+ 5223 127
= 17 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5869 5875
imp 5876 89
imp 5877 89
imp 5215 5878
imp 5879 89
imp 5880 89
imp 258 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 1618
imp 5890 89
imp 5891 89
imp 2612 5892
imp 5893 89
imp 5894 89
imp 5865 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5863 5909
imp 5910 89
imp 5859 5911
imp 5912 89
= 5334 942
imp 5914 89
all 5915
imp 5916 89
imp 5917 216
= 1101 907
imp 5919 89
all 5920
imp 5921 89
= 5864 1476
imp 5889 1692
imp 5924 89
imp 5925 89
imp 5379 5926
imp 5927 89
imp 5928 89
imp 5923 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5922 5943
imp 5944 89
imp 5918 5945
imp 5946 89
imp 5913 5947
imp 4252 5948
imp 5854 5949
all 5950
all 5951
= 1455 765
imp 3290 1461
imp 2752 1547
imp 5955 89
imp 5956 89
imp 3296 5957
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
imp 5968 89
all 5969
imp 5970 89
imp 3295 5971
imp 5972 89
imp 5954 5973
imp 5974 89
= 2706 636
imp 5976 89
all 5977
imp 5978 89
imp 5979 191
= 637 798
imp 5981 89
all 5982
imp 5983 89
= 1578 1160
imp 2752 1621
imp 5986 89
imp 5987 89
imp 5985 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 5984 6002
imp 6003 89
imp 5980 6004
imp 6005 89
+ 1921 1
= 6007 636
imp 6008 89
all 6009
imp 6010 89
imp 6011 216
= 637 1047
imp 6013 89
all 6014
imp 6015 89
= 1578 1161
= 169 3227
imp 6018 89
all 6019
imp 6020 89
imp 6021 297
all 6022
all 6023
s 2725
* 6025 5
s 6026
= 906 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 446
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
imp 6040 89
imp 6024 6041
imp 6042 89
imp 6043 89
imp 258 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 1695
imp 6053 89
imp 6054 89
imp 6017 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
imp 6016 6069
imp 6070 89
imp 6012 6071
imp 6072 89
imp 6006 6073
imp 5975 6074
imp 5953 6075
all 6076
all 6077
all 6078
spec 1723 127 2276
spec 6079 112 6080
spec 5952 1 6081
spec 5852 17 6082
spec 5728 5 6083
mp 1908 6084 2276
mp 2992 6085 2276
mp 5620 6086 2276
mp 5595 2276 6087
intro 6088
gen 6089
mp 1910 5570 6090
intro 6091
dne 6092
mp 2031 2276 6093
intro 6094
imp 1648 191
imp 1685 1621
imp 6097 89
imp 6098 89
imp 1650 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 642 6113
imp 6114 89
imp 6096 6115
imp 6116 89
= 1 18
= 13 51
= 740 112
imp 6120 89
all 6121
imp 6122 89
imp 6123 1235
= 1771 590
imp 1820 1292
imp 6126 89
imp 6127 89
imp 1074 6128
imp 6129 89
imp 6130 89
imp 6125 6131
imp 6132 89
imp 6133 89
all 6134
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
imp 2903 6145
imp 6146 89
imp 6124 6147
imp 6148 89
imp 6123 1461
imp 1074 1823
imp 6151 89
imp 6152 89
imp 6125 6153
imp 6154 89
imp 6155 89
all 6156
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
imp 2903 6167
imp 6168 89
imp 6150 6169
imp 6170 89
= 637 127
imp 6172 89
all 6173
imp 6174 89
imp 6175 2961
= 128 127
imp 6177 89
all 6178
imp 6179 89
= 1467 597
imp 1796 2971
imp 6182 89
imp 6183 89
imp 6181 6184
imp 6185 89
imp 6186 89
all 6187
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
imp 6180 6198
imp 6199 89
imp 6176 6200
imp 6201 89
imp 6175 191
imp 1796 2070
imp 6204 89
imp 6205 89
imp 6181 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6180 6220
imp 6221 89
imp 6203 6222
imp 6223 89
imp 6224 3966
imp 6202 6225
= 906 446
imp 6227 89
all 6228
imp 6229 89
imp 6230 1461
= 2172 446
imp 6232 89
all 6233
imp 6234 89
= 2177 765
imp 1503 2542
imp 6237 89
imp 6238 89
imp 6236 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6235 6253
imp 6254 89
imp 6231 6255
imp 6256 89
imp 6230 191
imp 1503 2229
imp 6259 89
imp 6260 89
imp 6236 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6235 6275
imp 6276 89
imp 6258 6277
imp 6278 89
imp 6279 104
imp 6257 6280
all 6281
= 2166 112
imp 6283 89
all 6284
imp 6285 89
imp 6286 1461
= 113 590
imp 6288 89
all 6289
imp 6290 89
= 1771 798
imp 2202 1823
imp 6293 89
imp 6294 89
imp 6292 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6291 6309
imp 6310 89
imp 6287 6311
imp 6312 89
imp 6286 191
imp 2202 1848
imp 6315 89
imp 6316 89
imp 6292 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6291 6331
imp 6332 89
imp 6314 6333
imp 6334 89
imp 6335 104
imp 6313 6336
all 6337
all 6338
spec 1874 17 2276
spec 6339 17 6340
spec 6282 5 6341
spec 6226 51 6342
= 7 127
imp 6344 89
all 6345
imp 6346 89
imp 6347 2961
= 1467 127
imp 1262 2971
imp 6350 89
imp 6351 89
imp 6349 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 710 6366
imp 6367 89
imp 6348 6368
imp 6369 89
subst 6370 112 17 2276 2276
mp 6171 6343 6371
spec 1901 17 2276
mp 6149 6372 6373
subst 2960 5 51 6374 3333
= 313 51
imp 1642 191
imp 1572 6377
imp 2503 191
imp 2480 6379
all 6380
spec 1760 112 2276
spec 6381 168 6382
spec 6378 1 6383
= 7 636
imp 6385 89
all 6386
imp 6387 89
subst 4977 112 17 2276 4979
spec 92 168 2276
subst 6388 17 112 6389 6390
mp 1906 6384 6391
mp 1972 6392 2276
subst 2341 1 0 6393 2343
add0 51
law 6395
subst 6376 0 1 6394 6396
subst 6119 51 5 6375 6397
refl 8
law 6399
subst 6118 8 51 6398 6400
imp 6388 1235
= 1578 127
imp 1614 1292
imp 6404 89
imp 6405 89
imp 1262 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 5556 6423
imp 6424 89
imp 6402 6425
imp 6426 89
= 380 193
refl 168
law 6429
subst 6428 17 112 6389 6430
spec 1901 168 2276
subst 6427 168 380 6431 6432
subst 6117 51 8 6401 6433
mp 2031 2276 6434
intro 6435
mp 5549 6095 6436
intro 6437
dne 6438
mp 2031 2276 6439
intro 6440
= 13 0
imp 2091 191
imp 1460 6443
spec 6381 17 6382
spec 6444 5 6445
mp 1765 6446 2276
mp 1844 6447 2276
subst 2960 5 0 6448 3333
= 2 0
= 113 380
imp 6451 89
all 6452
imp 6453 89
imp 710 4114
imp 1460 6455
= 2166 5
imp 6457 89
all 6458
imp 6459 89
imp 108 6460
imp 2480 6461
all 6462
spec 125 380 2276
spec 6463 17 6464
spec 6456 168 6465
mp 1765 6466 2276
spec 102 17 2276
mp 6454 6467 6468
mp 1906 6384 6469
mp 1972 6470 2276
subst 2341 1 0 6471 2343
add0 0
law 6473
subst 6450 0 1 6472 6474
subst 6442 0 5 6449 6475
subst 6118 8 0 6476 6400
= 1644 5
imp 6478 89
all 6479
imp 6480 89
imp 6481 894
= 8 638
imp 6483 89
all 6484
imp 6485 89
= 896 907
imp 1685 1012
imp 6488 89
imp 6489 89
imp 6487 6490
imp 6491 89
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6486 6504
imp 6505 89
imp 6482 6506
imp 6507 89
imp 6481 6508
spec 1035 380 2276
spec 6509 168 6510
= 1644 6
imp 6512 89
all 6513
imp 6514 89
imp 4114 6515
spec 175 380 2276
spec 6516 17 6517
mp 1765 6518 2276
mp 1977 6511 6519
subst 6117 0 8 6477 6520
mp 2031 2276 6521
intro 6522
mp 5547 6441 6523
intro 6524
dne 6525
intro 6526
intro 6527
gen 6528
gen 6529
gen 6530
gen 6531
mp 2037 5546 6532
intro 6533
= 169 17
imp 6535 89
all 6536
imp 6537 89
imp 6538 1235
= 25 17
imp 6540 89
all 6541
imp 6542 89
= 1037 446
imp 1098 1292
imp 6545 89
imp 6546 89
imp 934 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6543 6564
imp 6565 89
imp 6539 6566
imp 6567 89
* 52 51
= 6569 1
+ 5 0
= 6571 5
+ 17 0
= 6573 17
= 1287 5
imp 6575 6149
imp 1341 6576
imp 1437 6577
imp 1437 6578
imp 6574 6579
+ 112 0
= 6581 112
imp 6175 1235
imp 1538 1292
imp 6584 89
imp 6585 89
imp 1796 6586
imp 6587 89
imp 6588 89
imp 6181 6589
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
imp 6600 89
all 6601
imp 6602 89
imp 6180 6603
imp 6604 89
imp 6583 6605
imp 6606 89
imp 1288 6607
imp 1341 6608
imp 2066 6609
imp 4452 6610
imp 6582 6611
all 6612
+ 127 0
= 6614 127
imp 6230 1235
imp 2226 1292
imp 6617 89
imp 6618 89
imp 1503 6619
imp 6620 89
imp 6621 89
imp 6236 6622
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
imp 6235 6636
imp 6637 89
imp 6616 6638
imp 6639 89
imp 1288 6640
imp 1341 6641
imp 969 6642
imp 1262 6643
imp 6615 6644
all 6645
all 6646
= 2166 590
imp 6648 89
all 6649
imp 6650 89
imp 6651 1235
= 1108 590
imp 6653 89
all 6654
imp 6655 89
= 1113 798
imp 1188 1292
imp 6658 89
imp 6659 89
imp 2202 6660
imp 6661 89
imp 6662 89
imp 6657 6663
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
imp 6674 89
all 6675
imp 6676 89
imp 6656 6677
imp 6678 89
imp 6652 6679
imp 6680 89
imp 1288 6681
imp 1003 6682
imp 1098 6683
imp 934 6684
imp 6544 6685
all 6686
all 6687
all 6688
= 1101 597
imp 6690 89
all 6691
imp 6692 89
imp 6693 1106
= 2570 597
imp 6695 89
all 6696
imp 6697 89
= 2575 898
imp 2636 1194
imp 6700 89
imp 6701 89
imp 1151 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6698 6719
imp 6720 89
imp 6694 6721
imp 6722 89
imp 1100 6723
imp 1003 6724
imp 1820 6725
imp 1074 6726
imp 6125 6727
all 6728
all 6729
all 6730
all 6731
= 2564 590
imp 6733 89
all 6734
imp 6735 89
imp 6736 1106
= 1108 765
imp 6738 89
all 6739
imp 6740 89
= 1113 1039
imp 2612 1197
imp 6743 89
imp 6744 89
imp 6742 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
imp 6741 6759
imp 6760 89
imp 6737 6761
imp 6762 89
imp 1100 6763
imp 1003 6764
imp 1098 6765
imp 1796 6766
imp 4742 6767
all 6768
all 6769
all 6770
all 6771
all 6772
spec 1229 5 2276
spec 6773 5 6774
spec 6732 51 6775
spec 6689 0 6776
spec 6647 1 6777
spec 6613 1 6778
spec 6580 51 6779
add0 5
law 6781
mp 6572 6780 6782
mp 847 6783 2276
mp 847 6784 2276
mp 312 6785 2276
* 5 51
* 6787 51
= 6788 1
spec 53 1 2276
= 6788 52
refl 6569
law 6792
subst 6791 52 1 6790 6793
subst 6789 52 1 6790 6794
mp 6570 6786 6795
mp 6568 2276 6796
intro 6797
gen 6798
mp 891 4408 6799
intro 6800
dne 6801
gen 6802
mp 1902 6534 6803
intro 6804
imp 3576 89
all 6806
spec 892 127 2276
= 127 112
= 446 127
= 69 193
imp 6811 89
all 6812
= 59 0
imp 6814 89
spec 198 59 2276
= 0 59
spec 2334 59 2335
= 313 148
imp 6819 89
all 6820
imp 6821 89
imp 326 6822
imp 571 6823
spec 333 5 2276
spec 6824 1 6825
spec 3397 5 3398
mp 1820 6827 2276
mp 322 6826 6828
mp 326 6829 2950
mp 330 6818 6830
= 1 69
subst 6832 59 0 2276 4475
mp 6817 6831 6833
intro 6834
mp 6815 6816 6835
= 590 446
* 590 193
* 446 193
= 6838 6839
* 597 193
= 6841 6838
= 597 590
imp 6842 6843
* 765 193
= 6845 221
= 765 5
imp 6846 6847
all 6848
spec 229 590 2276
spec 6849 446 6850
spec 6844 1 6851
* 597 1
* 590 1
= 6853 6854
* 597 430
= 6856 1
* 69 590
* 446 69
* 430 597
= 6860 1
= 127 1
* 430 590
= 6863 1
* 17 446
* 5 6865
* 590 430
= 1 6867
= 6867 1
* 5 17
* 446 6870
* 17 112
* 590 6872
= 6873 1
* 446 17
* 5 6875
* 590 112
* 17 6877
= 6878 70
* 1 590
= 6854 6880
spec 66 446 2276
spec 6881 17 6882
refl 6876
law 6884
subst 6879 6875 6865 6883 6885
* 5 446
* 6887 17
* 17 590
* 6889 1
* 17 6854
= 6890 6891
* 148 1
* 112 59
= 6893 6894
all 6895
spec 86 5 2276
spec 6896 446 6897
spec 6892 17 6898
* 446 5
* 6900 17
* 590 17
* 6902 112
* 1 112
= 6903 6904
spec 6881 5 6882
refl 6901
law 6907
subst 6905 6900 6887 6906 6908
= 1 6903
* 6902 1
* 590 70
= 6911 6912
* 597 5
* 6914 1
* 597 59
= 6915 6916
all 6917
spec 86 446 2276
spec 6918 5 6919
spec 6913 17 6920
subst 6910 6901 6871 6921 6908
subst 6874 6901 6888 6909 6922
subst 6874 6888 6876 6899 6923
subst 6874 6876 6866 6886 6924
= 6867 6854
= 335 6904
spec 66 17 2276
spec 6927 5 6928
refl 6859
law 6930
subst 6926 69 6870 6929 6931
subst 6869 6871 6866 6925 6932
subst 6868 6859 6866 6933 6931
* 6870 446
* 6872 1
* 17 335
= 6936 6937
spec 6896 17 6897
spec 6938 446 6939
= 6863 6880
refl 3428
law 6942
subst 6941 69 6870 6929 6943
subst 6864 6935 6866 6940 6944
subst 6864 6866 6859 6934 6945
= 1 6863
= 2166 1478
imp 6948 89
all 6949
imp 6950 89
+ 1483 590
= 17 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6951 6957
imp 6958 89
imp 6959 89
imp 1475 6960
imp 6961 89
imp 6962 89
imp 258 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
= 5695 765
imp 3021 3430
imp 3053 3437
imp 6974 89
imp 6975 89
imp 2752 6976
imp 6977 89
imp 6978 89
imp 3029 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 3027 6993
imp 6994 89
imp 6973 6995
imp 6996 89
imp 3099 3495
imp 3167 3502
imp 6999 89
imp 7000 89
imp 3143 7001
imp 7002 89
imp 7003 89
imp 3107 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 3105 7018
imp 7019 89
imp 6998 7020
imp 7021 89
+ 765 446
= 7023 798
= 1101 1163
imp 7025 89
all 7026
imp 7027 89
+ 1168 597
= 17 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7028 7034
imp 7035 89
imp 7036 89
imp 1159 7037
imp 7038 89
imp 7039 89
imp 258 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
* 335 590
= 7049 127
imp 3576 7050
imp 6971 7051
imp 7048 7052
imp 7024 7053
imp 7022 7054
imp 3654 3584
imp 3687 3591
imp 7057 89
imp 7058 89
imp 3254 7059
imp 7060 89
imp 7061 89
imp 3663 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 3661 7076
imp 7077 89
imp 7056 7078
imp 7079 89
+ 798 590
= 7081 898
= 2564 1126
imp 7083 89
all 7084
imp 7085 89
+ 1131 765
= 17 7087
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 7086 7092
imp 7093 89
imp 7094 89
imp 1122 7095
imp 7096 89
imp 7097 89
imp 258 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
all 7104
imp 7105 89
= 3642 446
imp 3641 7107
imp 1188 7108
imp 7106 7109
imp 7082 7110
imp 7080 7111
all 7112
imp 3730 3655
imp 3798 3693
imp 7115 89
imp 7116 89
imp 3774 7117
imp 7118 89
imp 7119 89
imp 3738 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 3736 7134
imp 7135 89
imp 7114 7136
imp 7137 89
+ 898 597
= 7139 1039
imp 3396 1190
imp 2636 7141
imp 2612 7142
imp 7140 7143
imp 7138 7144
all 7145
all 7146
= 3831 1160
imp 7148 89
all 7149
imp 7150 89
= 798 0
imp 7151 7152
+ 1160 1
= 7154 1123
imp 7155 89
all 7156
imp 7157 89
+ 1115 112
= 7159 2577
= 637 3749
imp 7161 89
all 7162
imp 7163 89
+ 3754 127
= 17 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7164 7170
imp 7171 89
imp 7172 89
imp 3746 7173
imp 7174 89
imp 7175 89
imp 258 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
* 59 1123
= 7185 17
imp 7186 89
imp 1003 7187
imp 7188 89
imp 7189 89
imp 7184 7190
imp 7191 89
imp 7192 89
imp 3877 7193
imp 7194 89
imp 7195 89
imp 7160 7196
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
imp 7207 89
all 7208
imp 7209 89
imp 7158 7210
imp 7211 89
imp 7153 7212
imp 7213 89
imp 1003 3433
imp 3053 7215
imp 2752 7216
imp 3029 7217
imp 7214 7218
all 7219
all 7220
all 7221
+ 2585 1
= 7223 1123
imp 7224 89
all 7225
imp 7226 89
imp 7227 1106
+ 1123 1
= 7229 1152
imp 7230 89
all 7231
imp 7232 89
+ 2577 112
= 7234 2717
v n22
= 169 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 297
all 7241
all 7242
s 3739
* 7244 5
s 7245
= 906 7246
imp 7247 89
all 7248
imp 7249 89
* 1 7246
+ 7251 446
= 17 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7250 7257
imp 7258 89
imp 7259 89
imp 7243 7260
imp 7261 89
imp 7262 89
imp 258 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
= 637 3852
imp 7272 89
all 7273
imp 7274 89
+ 3857 127
= 17 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7275 7281
imp 7282 89
imp 7283 89
imp 3849 7284
imp 7285 89
imp 7286 89
imp 258 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 1194
imp 7296 89
imp 7297 89
imp 7271 7298
imp 7299 89
imp 7300 89
imp 7235 7301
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
imp 7233 7315
imp 7316 89
imp 7228 7317
imp 7318 89
imp 3167 1443
imp 3143 7320
imp 3107 7321
imp 7319 7322
all 7323
all 7324
all 7325
all 7326
+ 2725 1
= 7328 590
imp 7329 89
all 7330
imp 7331 89
imp 7332 1106
= 1108 1115
imp 7334 89
all 7335
imp 7336 89
= 1113 3108
v n23
= 169 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 297
all 7344
all 7345
s 3842
* 7347 5
s 7348
= 906 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 446
= 17 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
imp 7362 89
imp 7346 7363
imp 7364 89
imp 7365 89
imp 258 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 1197
imp 7375 89
imp 7376 89
imp 7338 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7337 7391
imp 7392 89
imp 7333 7393
imp 7394 89
= 1037 1152
imp 3254 1444
imp 7396 7397
imp 7395 7398
all 7399
all 7400
all 7401
all 7402
all 7403
spec 1453 765 2276
spec 7404 597 7405
spec 7327 446 7406
spec 7222 127 7407
spec 7147 112 7408
spec 7113 17 7409
spec 7055 5 7410
mp 6997 7411 2276
mp 6972 7412 2276
mp 6971 7413 2276
mp 1796 7414 2276
mp 969 7415 2276
subst 6947 3428 112 7416 6943
subst 6862 3428 6859 6946 7417
* 335 597
= 7419 127
imp 3576 7420
imp 6971 7421
imp 7048 7422
imp 7024 7423
imp 3615 7424
= 1189 446
imp 3641 7426
imp 1188 7427
imp 7106 7428
imp 7082 7429
imp 3717 7430
all 7431
imp 3730 7152
imp 3798 7190
imp 7434 89
imp 7435 89
imp 3774 7436
imp 7437 89
imp 7438 89
imp 3738 7439
imp 7440 89
imp 7441 89
all 7442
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
imp 3736 7453
imp 7454 89
imp 7433 7455
imp 7456 89
imp 3396 3433
imp 2636 7458
imp 2612 7459
imp 7140 7460
imp 7457 7461
all 7462
all 7463
= 898 0
imp 7151 7465
* 59 1152
= 7467 17
imp 7468 89
imp 1003 7469
imp 7470 89
imp 7471 89
imp 7184 7472
imp 7473 89
imp 7474 89
imp 3877 7475
imp 7476 89
imp 7477 89
imp 7160 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7158 7492
imp 7493 89
imp 7466 7494
imp 7495 89
imp 1003 3498
imp 3053 7497
imp 2752 7498
imp 3029 7499
imp 7496 7500
all 7501
all 7502
all 7503
spec 7327 590 7406
spec 7504 127 7505
spec 7464 112 7506
spec 7432 17 7507
spec 7425 5 7508
mp 3526 7509 2276
mp 6972 7510 2276
mp 6971 7511 2276
mp 1796 7512 2276
mp 969 7513 2276
subst 6861 112 6859 7418 7514
* 5 6889
= 1 6860
* 6870 590
spec 6938 590 6939
* 1 597
= 6860 7520
refl 6858
law 7522
subst 7521 69 6870 6929 7523
subst 6861 7518 7516 7519 7524
subst 7517 6858 7516 7525 7523
* 590 6870
* 597 6872
= 7528 1
* 5 6902
* 597 112
* 17 7531
= 7532 70
= 6853 7520
spec 66 590 2276
spec 7534 17 7535
refl 7530
law 7537
subst 7533 6902 6889 7536 7538
* 5 590
* 7540 17
* 17 597
* 7542 1
* 17 6853
= 7543 7544
spec 6896 590 6897
spec 7545 17 7546
* 590 5
* 7548 17
* 597 17
* 7550 112
= 7551 6904
spec 7534 5 7535
refl 7549
law 7554
subst 7552 7548 7540 7553 7555
= 1 7551
* 7550 1
* 597 70
= 7558 7559
* 765 5
* 7561 1
* 765 59
= 7562 7563
all 7564
spec 86 590 2276
spec 7565 5 7566
spec 7560 17 7567
subst 7557 7549 7527 7568 7555
subst 7529 7549 7541 7556 7569
subst 7529 7541 7530 7547 7570
subst 7529 7530 7516 7539 7571
= 6856 6853
* 590 69
refl 7574
law 7575
subst 7573 69 6870 6929 7576
subst 6857 7527 7516 7572 7577
subst 6857 7516 6858 7526 7578
subst 6857 6858 6859 7515 7579
subst 6855 69 193 2276 7580
mp 6840 6852 7581
mp 6837 2276 7582
intro 7583
gen 7584
mp 6813 6836 7585
intro 7586
dne 7587
mp 6810 2276 7588
intro 7589
gen 7590
mp 2810 2811 7591
intro 7592
dne 7593
mp 6809 2276 7594
intro 7595
gen 7596
mp 6807 6808 7597
intro 7598
dne 7599
mp 5548 2276 7600
intro 7601
gen 7602
mp 6807 6808 7603
intro 7604
dne 7605
mp 37 2276 7606
intro 7607
gen 7608
mp 1769 5565 7609
intro 7610
dne 7611
mp 104 2276 7612
intro 7613
spec 6444 1 6445
mp 1765 7615 2276
mp 1869 7616 2276
subst 2341 1 0 7617 2343
subst 3966 0 1 7618 6448
mp 104 2276 7619
intro 7620
mp 5547 7614 7621
intro 7622
dne 7623
intro 7624
intro 7625
gen 7626
gen 7627
gen 7628
gen 7629
mp 1875 6805 7630
intro 7631
mp 1732 2276 2276
intro 7633
intro 7634
mp 1755 2276 7635
intro 7636
dne 7637
mp 1731 7638 2276
intro 7639
intro 7640
gen 7641
gen 7642
gen 7643
mp 1761 7632 7644
intro 7645
imp 1368 326
all 7647
imp 1726 7648
all 7649
imp 1341 326
all 7651
ind 1726
spec 1343 1 2276
mp 1341 7654 2276
subst 2341 1 51 7655 2343
spec 317 0 2276
subst 326 51 1 7656 7657
intro 7658
gen 7659
mp 7652 7653 7660
= 169 942
imp 7662 89
all 7663
imp 7664 89
imp 7665 297
all 7666
all 7667
* 1643 5
s 7669
= 740 7670
imp 7671 89
all 7672
imp 7673 89
* 1 7670
+ 7675 112
= 17 7676
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
imp 7674 7681
imp 7682 89
imp 7683 89
imp 7668 7684
imp 7685 89
imp 7686 89
imp 258 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
= 5 385
imp 7696 89
imp 1003 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7695 7702
spec 1412 5 2276
spec 7703 1 7704
mp 1368 7705 2276
subst 2960 5 1403 2276 3333
= 313 380
imp 7708 89
all 7709
imp 7710 89
= 313 636
imp 7712 89
all 7713
imp 7714 89
= 313 643
imp 7716 89
all 7717
imp 7718 89
imp 326 7719
imp 7715 7720
spec 333 168 2276
spec 7721 1 7722
spec 317 17 2276
mp 7711 7723 7724
imp 1003 326
spec 7726 1 2276
mp 1402 7727 2276
mp 326 7725 7728
subst 326 1403 5 7707 7729
intro 7730
mp 1404 2276 2276
intro 7732
intro 7733
mp 1406 2276 7734
intro 7735
dne 7736
mp 1404 7731 7737
intro 7738
mp 1402 2276 2276
intro 7740
intro 7741
mp 1406 2276 7742
intro 7743
dne 7744
mp 1402 7739 7745
intro 7746
mp 1407 7747 2276
mp 322 2276 7748
intro 7749
gen 7750
mp 1409 7706 7751
intro 7752
dne 7753
intro 7754
gen 7755
intro 7756
gen 7757
mp 7650 7661 7758
mp 1727 7646 7759
intro 7760
imp 5687 4939
imp 5172 4952
imp 7763 89
imp 7764 89
imp 4884 7765
imp 7766 89
imp 7767 89
imp 5694 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 5693 7782
imp 7783 89
imp 7762 7784
imp 7785 89
+ 112 17
= 7787 0
imp 5818 7788
+ 597 590
* 59 7790
= 7791 17
imp 7792 89
imp 1003 7793
imp 7794 89
imp 7795 89
imp 5790 7796
imp 7797 89
imp 7798 89
imp 5243 7799
imp 7800 89
imp 7801 89
imp 5824 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 5823 7816
imp 7817 89
imp 7789 7818
imp 7819 89
imp 5917 4625
+ 765 597
* 59 7822
= 7823 17
imp 7824 89
imp 1003 7825
imp 7826 89
imp 7827 89
imp 5889 7828
imp 7829 89
imp 7830 89
imp 5379 7831
imp 7832 89
imp 7833 89
imp 5923 7834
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
imp 5922 7848
imp 7849 89
imp 7821 7850
imp 7851 89
* 638 1
* 977 7853
* 7854 896
* 942 17
= 7855 7856
* 907 112
s 7858
+ 7859 1
= 7860 5453
imp 7861 89
all 7862
imp 7863 89
+ 5458 7858
= 17 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7864 7870
imp 7871 89
imp 7872 89
imp 5451 7873
imp 7874 89
imp 7875 89
imp 258 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
* 1047 127
s 7885
+ 7886 1
= 7887 1923
imp 7888 89
all 7889
imp 7890 89
+ 1928 7885
= 17 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
imp 7899 89
imp 1920 7900
imp 7901 89
imp 7902 89
imp 258 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
* 1511 446
s 7912
+ 7913 1
= 7914 1589
imp 7915 89
all 7916
imp 7917 89
+ 1594 7912
= 17 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7918 7924
imp 7925 89
imp 7926 89
imp 1586 7927
imp 7928 89
imp 7929 89
imp 258 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
+ 848 638
= 7939 942
+ 942 848
= 7941 907
* 1476 590
s 7943
+ 7944 1
= 7945 1660
imp 7946 89
all 7947
imp 7948 89
+ 1665 7943
= 17 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7949 7955
imp 7956 89
imp 7957 89
imp 1657 7958
imp 7959 89
imp 7960 89
imp 258 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
= 740 1923
imp 7970 89
all 7971
imp 7972 89
+ 1928 112
= 17 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7973 7979
imp 7980 89
imp 7981 89
imp 1920 7982
imp 7983 89
imp 7984 89
imp 258 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
* 7856 1
* 7994 1686
= 7995 7858
= 6007 907
imp 7997 89
all 7998
imp 7999 89
= 1686 0
imp 8000 8001
= 2564 1047
imp 8003 89
all 8004
imp 8005 89
+ 1476 112
= 8007 1161
= 637 5354
imp 8009 89
all 8010
imp 8011 89
+ 5359 127
= 17 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8012 8018
imp 8019 89
imp 8020 89
imp 5351 8021
imp 8022 89
imp 8023 89
imp 258 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
+ 798 765
* 59 8033
= 8034 17
imp 8035 89
imp 1003 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
imp 8041 89
imp 6052 8042
imp 8043 89
imp 8044 89
imp 8008 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8006 8059
imp 8060 89
imp 8002 8061
imp 8062 89
imp 7996 8063
imp 7993 8064
imp 7938 8065
imp 7969 8066
imp 7942 8067
+ 907 942
= 8069 1047
* 1161 597
s 8071
+ 8072 1
= 8073 4859
imp 8074 89
all 8075
imp 8076 89
+ 4864 8071
= 17 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8077 8083
imp 8084 89
imp 8085 89
imp 4856 8086
imp 8087 89
imp 8088 89
imp 258 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
= 740 1589
imp 8098 89
all 8099
imp 8100 89
+ 1594 112
= 17 8102
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 8101 8107
imp 8108 89
imp 8109 89
imp 1586 8110
imp 8111 89
imp 8112 89
imp 258 8113
imp 8114 89
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
all 8119
imp 8120 89
= 4947 7885
+ 1587 1
= 8123 1047
imp 8124 89
all 8125
imp 8126 89
= 4946 0
imp 8127 8128
= 2706 1511
imp 8130 89
all 8131
imp 8132 89
+ 1161 112
= 8134 1124
= 169 3747
imp 8136 89
all 8137
imp 8138 89
imp 8139 297
all 8140
all 8141
s 3116
* 8143 5
s 8144
= 906 8145
imp 8146 89
all 8147
imp 8148 89
* 1 8145
+ 8150 446
= 17 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8149 8156
imp 8157 89
imp 8158 89
imp 8142 8159
imp 8160 89
imp 8161 89
imp 258 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
= 637 6027
imp 8171 89
all 8172
imp 8173 89
+ 6032 127
= 17 8175
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
imp 8174 8180
imp 8181 89
imp 8182 89
imp 6024 8183
imp 8184 89
imp 8185 89
imp 258 8186
imp 8187 89
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
+ 898 798
* 59 8195
= 8196 17
imp 8197 89
imp 1003 8198
imp 8199 89
imp 8200 89
imp 8194 8201
imp 8202 89
imp 8203 89
imp 8170 8204
imp 8205 89
imp 8206 89
imp 8135 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8133 8221
imp 8222 89
imp 8129 8223
imp 8224 89
imp 8122 8225
imp 8121 8226
imp 5172 8227
imp 8097 8228
imp 8070 8229
all 8230
+ 1047 907
= 8232 1511
= 740 1660
imp 8234 89
all 8235
imp 8236 89
+ 1665 112
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8237 8243
imp 8244 89
imp 8245 89
imp 1657 8246
imp 8247 89
imp 8248 89
imp 258 8249
imp 8250 89
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
all 8255
imp 8256 89
+ 1658 1
= 8258 1511
imp 8259 89
all 8260
imp 8261 89
= 7790 0
imp 8262 8263
= 3095 1476
imp 8265 89
all 8266
imp 8267 89
+ 1124 112
= 8269 2585
= 169 3850
imp 8271 89
all 8272
imp 8273 89
imp 8274 297
all 8275
all 8276
s 3227
* 8278 5
s 8279
= 906 8280
imp 8281 89
all 8282
imp 8283 89
* 1 8280
+ 8285 446
= 17 8286
imp 8287 89
all 8288
imp 8289 89
imp 8290 89
imp 8284 8291
imp 8292 89
imp 8293 89
imp 8277 8294
imp 8295 89
imp 8296 89
imp 258 8297
imp 8298 89
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
= 637 8145
imp 8306 89
all 8307
imp 8308 89
+ 8150 127
= 17 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
imp 8309 8315
imp 8316 89
imp 8317 89
imp 8142 8318
imp 8319 89
imp 8320 89
imp 258 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
+ 1039 898
* 59 8330
= 8331 17
imp 8332 89
imp 1003 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
imp 8338 89
imp 8305 8339
imp 8340 89
imp 8341 89
imp 8270 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8268 8356
imp 8357 89
imp 8264 8358
imp 8359 89
imp 7792 8360
imp 8257 8361
imp 5790 8362
imp 5243 8363
imp 8233 8364
all 8365
all 8366
+ 4857 1
= 8368 1476
imp 8369 89
all 8370
imp 8371 89
= 7822 0
imp 8372 8373
= 3208 1161
imp 8375 89
all 8376
imp 8377 89
+ 2585 112
= 8379 2725
= 169 7244
imp 8381 89
all 8382
imp 8383 89
imp 8384 297
all 8385
all 8386
s 3747
* 8388 5
s 8389
= 906 8390
imp 8391 89
all 8392
imp 8393 89
* 1 8390
+ 8395 446
= 17 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8394 8401
imp 8402 89
imp 8403 89
imp 8387 8404
imp 8405 89
imp 8406 89
imp 258 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
= 637 8280
imp 8416 89
all 8417
imp 8418 89
+ 8285 127
= 17 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8419 8425
imp 8426 89
imp 8427 89
imp 8277 8428
imp 8429 89
imp 8430 89
imp 258 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
+ 1160 1039
* 59 8440
= 8441 17
imp 8442 89
imp 1003 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
imp 8448 89
imp 8415 8449
imp 8450 89
imp 8451 89
imp 8380 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
all 8464
imp 8465 89
imp 8378 8466
imp 8467 89
imp 8374 8468
imp 8469 89
imp 7824 8470
imp 1003 8471
imp 5889 8472
imp 5379 8473
imp 5923 8474
all 8475
all 8476
all 8477
+ 5216 1
= 8479 1161
imp 8480 89
all 8481
imp 8482 89
imp 8483 1106
= 3726 1124
imp 8485 89
all 8486
imp 8487 89
+ 2725 112
= 8489 3116
= 169 7347
imp 8491 89
all 8492
imp 8493 89
imp 8494 297
all 8495
all 8496
s 3850
* 8498 5
s 8499
= 906 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 446
= 17 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
imp 8513 89
imp 8497 8514
imp 8515 89
imp 8516 89
imp 258 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
= 637 8390
imp 8526 89
all 8527
imp 8528 89
+ 8395 127
= 17 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
imp 8537 89
imp 8387 8538
imp 8539 89
imp 8540 89
imp 258 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8549 1194
imp 8550 89
imp 8551 89
imp 8525 8552
imp 8553 89
imp 8554 89
imp 8490 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8488 8569
imp 8570 89
imp 8484 8571
imp 8572 89
imp 1100 8573
imp 1003 8574
imp 8032 8575
imp 6052 8576
imp 8008 8577
all 8578
all 8579
all 8580
all 8581
= 1037 1124
+ 5352 1
= 8584 590
imp 8585 89
all 8586
imp 8587 89
imp 8588 1106
= 1108 2585
imp 8590 89
all 8591
imp 8592 89
= 1113 3227
s 7236
= 169 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 297
all 8600
all 8601
s 7244
* 8603 5
s 8604
= 906 8605
imp 8606 89
all 8607
imp 8608 89
* 1 8605
+ 8610 446
= 17 8611
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
imp 8609 8616
imp 8617 89
imp 8618 89
imp 8602 8619
imp 8620 89
imp 8621 89
imp 258 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 1197
imp 8631 89
imp 8632 89
imp 8594 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8593 8647
imp 8648 89
imp 8589 8649
imp 8650 89
imp 1100 8651
imp 1003 8652
imp 1098 8653
imp 8170 8654
imp 8583 8655
all 8656
all 8657
all 8658
all 8659
all 8660
spec 1229 942 2276
spec 8661 848 8662
spec 8582 896 8663
spec 8478 638 8664
spec 8367 7856 8665
spec 8231 977 8666
spec 8068 7853 8667
= 7941 1
+ 848 446
s 8670
+ 942 590
s 8672
= 8673 193
refl 8671
law 8675
subst 8674 8670 597 2276 8676
+ 446 590
+ 51 8678
+ 51 8679
= 1 8673
= 8673 1
+ 8679 51
+ 590 597
+ 51 8684
+ 8685 51
= 8686 1
+ 8678 51
+ 51 8688
+ 8684 51
+ 51 8690
= 8691 313
= 8690 1
+ 51 590
+ 446 8694
+ 590 313
+ 51 1108
= 8696 8697
+ 597 8
+ 5 2570
= 8699 8700
all 8701
spec 34 446 2276
spec 8702 51 8703
spec 8698 590 8704
+ 590 51
+ 446 8706
+ 597 51
+ 590 8708
= 8709 1108
+ 1 597
= 2570 8711
spec 15 590 2276
spec 8712 51 8713
refl 8707
law 8715
subst 8710 8706 8694 8714 8716
+ 8684 1
+ 590 2570
= 8718 8719
+ 597 5
+ 8721 1
= 8722 8699
all 8723
spec 23 446 2276
spec 8724 590 8725
spec 8720 51 8726
subst 8693 8707 8695 8717 8727
subst 8693 8695 8679 8705 8728
refl 8689
law 8730
subst 8692 8688 8679 8729 8731
+ 8685 1
+ 51 8718
= 8733 8734
+ 51 5
+ 8736 1
+ 51 8
= 8737 8738
all 8739
spec 23 51 2276
spec 8740 8678 8741
spec 8735 51 8742
subst 8687 8689 8680 8732 8743
s 8679
= 1 8686
+ 8679 0
s 8747
+ 8685 0
s 8749
= 8750 193
add0 8679
law 8752
refl 8748
law 8754
subst 8751 8747 8679 8753 8755
addS 8679 0
law 8757
subst 8687 8748 8745 8756 8758
refl 8683
law 8760
subst 8746 8683 8745 8759 8761
= 8672 1
+ 8694 446
+ 51 597
+ 8765 590
= 8766 1
+ 51 4946
+ 51 7790
= 8769 313
spec 8712 446 8713
refl 8768
law 8772
subst 8770 4946 8678 8771 8773
+ 8765 1
+ 51 2570
= 8775 8776
spec 8740 590 8741
spec 8777 446 8778
subst 8767 8768 8679 8774 8779
+ 1 590
= 8672 8781
= 942 1
= 1 8708
= 8708 1
+ 590 0
s 8786
+ 597 0
s 8788
= 8789 193
add0 590
law 8791
refl 8787
law 8793
subst 8790 8786 590 8792 8794
addS 590 0
law 8796
subst 8785 8787 848 8795 8797
refl 8706
law 8799
subst 8784 8706 848 8798 8800
subst 8783 8706 8694 8714 8801
refl 8670
law 8803
subst 8782 848 8694 8802 8804
subst 8763 8764 8679 8780 8805
subst 8674 8670 8679 8806 8676
subst 8682 8745 8683 8762 8807
subst 8682 8683 8680 8744 8808
subst 8681 8671 8680 8809 8676
+ 51 446
+ 8694 8811
+ 8765 8694
= 8813 1
+ 590 8811
+ 51 8815
+ 597 8694
+ 51 8817
= 8818 313
= 8817 1
+ 597 313
= 8821 8776
+ 765 8
+ 5 3023
= 8823 8824
all 8825
spec 34 590 2276
spec 8826 51 8827
spec 8822 446 8828
subst 8820 8768 8679 8774 8829
refl 8816
law 8831
subst 8819 8815 8679 8830 8832
spec 8777 8811 8778
subst 8814 8816 8680 8833 8834
+ 8694 638
+ 8765 848
= 8837 8775
= 848 1
+ 446 51
= 1108 8781
spec 15 446 2276
spec 8841 51 8842
= 1 8706
= 8706 1
+ 446 0
s 8846
= 8787 193
add0 446
law 8849
refl 8847
law 8851
subst 8848 8846 446 8850 8852
addS 446 0
law 8854
subst 8845 8847 638 8853 8855
refl 8840
law 8857
subst 8844 8840 638 8856 8858
subst 8839 8840 8811 8843 8859
refl 8836
law 8861
subst 8838 638 8811 8860 8862
+ 1 848
= 7941 8864
refl 7939
law 8866
subst 8865 848 8694 8802 8867
subst 8669 8836 8812 8863 8868
subst 8669 8812 8680 8835 8869
subst 8669 8680 8671 8810 8870
subst 8669 8671 942 8677 8871
mp 7940 8668 8872
= 740 1478
imp 8874 89
all 8875
imp 8876 89
+ 1483 112
= 17 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8877 8883
imp 8884 89
imp 8885 89
imp 1475 8886
imp 8887 89
imp 8888 89
imp 258 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
* 1476 112
s 8898
+ 8899 1
= 8900 1660
imp 8901 89
all 8902
imp 8903 89
+ 1665 8898
= 17 8905
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 8904 8910
imp 8911 89
imp 8912 89
imp 1657 8913
imp 8914 89
imp 8915 89
imp 258 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
all 8922
imp 8923 89
imp 8897 8924
spec 888 597 2276
spec 8925 17 8926
mp 1796 8927 2276
mp 7938 8873 8928
* 1511 112
s 8930
+ 8931 1
= 8932 1589
imp 8933 89
all 8934
imp 8935 89
+ 1594 8930
= 17 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 8936 8942
imp 8943 89
imp 8944 89
imp 1586 8945
imp 8946 89
imp 8947 89
imp 258 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 3396 8956
spec 888 590 2276
spec 8957 5 8958
mp 1820 8959 2276
mp 7911 8929 8960
* 1047 112
s 8962
+ 8963 1
= 8964 1923
imp 8965 89
all 8966
imp 8967 89
+ 1928 8962
= 17 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8968 8974
imp 8975 89
imp 8976 89
imp 1920 8977
imp 8978 89
imp 8979 89
imp 258 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 3641 8988
spec 888 446 2276
spec 8989 1 8990
mp 3576 8991 2276
mp 7884 8961 8992
* 7856 977
* 8994 1686
= 8995 1
* 5 7853
* 8997 127
* 848 8998
* 977 1
* 9000 112
* 638 9001
+ 8999 9002
* 17 977
* 9004 446
* 942 9005
* 7856 5
* 9007 127
* 848 9008
+ 9006 9009
= 9010 1
* 848 17
* 638 17
+ 9012 9013
* 942 112
* 848 112
+ 9015 9016
* 193 112
= 9017 9018
= 1 765
= 1 8672
subst 9021 8670 597 2276 8804
refl 597
law 9023
subst 9020 597 8670 9022 9024
= 9017 1
+ 6865 6889
+ 17 9027
+ 17 9028
* 8671 17
* 8673 112
= 1 9031
= 9031 1
* 8680 17
+ 51 8685
* 9035 112
= 9036 1
* 8679 17
+ 2845 9038
* 8685 112
+ 2812 9040
= 9041 1
+ 17 9038
+ 112 9040
= 9044 113
= 9040 1
* 8678 17
+ 2845 9047
* 8684 112
+ 2812 9049
= 9050 1
+ 17 9047
+ 112 9049
= 9053 113
= 9049 1
+ 6875 6902
+ 6877 7531
= 9057 1
+ 6865 6902
* 112 590
+ 9060 7531
+ 9060 1
= 9061 9062
refl 9059
law 9064
subst 9063 6902 6889 7536 9065
+ 1 7531
= 9057 9067
refl 9056
law 9069
subst 9068 6875 6865 6883 9070
subst 9058 9059 9027 9066 9071
* 8684 1
+ 6854 6853
= 9073 9074
* 8721 1
+ 6853 59
= 9076 9077
all 9078
spec 80 446 2276
spec 9079 590 9080
spec 9075 17 9081
subst 9055 9056 9027 9072 9082
refl 9052
law 9084
subst 9054 9047 9027 9083 9085
+ 1 9049
= 9050 9087
refl 9048
law 9089
subst 9088 2845 17 2855 9090
subst 9051 9052 9028 9086 9091
* 8685 1
+ 55 9073
= 9093 9094
* 8736 1
+ 55 59
= 9096 9097
all 9098
spec 80 51 2276
spec 9099 8678 9100
spec 9095 17 9101
subst 9046 9048 9028 9092 9102
refl 9043
law 9104
subst 9045 9038 9028 9103 9105
+ 1 9040
= 9041 9107
refl 9039
law 9109
subst 9108 2845 17 2855 9110
subst 9042 9043 9029 9106 9111
* 9035 1
+ 55 9093
= 9113 9114
spec 9099 8679 9100
spec 9115 17 9116
subst 9037 9039 9029 9112 9117
= 9031 6904
refl 9030
law 9120
subst 9119 8671 8680 8809 9121
subst 9033 9034 9029 9118 9122
subst 9032 9030 9029 9123 9121
+ 17 6889
+ 17 6865
+ 9125 9126
* 112 597
+ 112 9128
+ 112 9060
+ 9129 9130
= 9131 1
+ 6889 9126
+ 17 9133
+ 9128 9130
+ 112 9135
= 9136 113
= 9135 1
+ 6889 6865
+ 17 9139
+ 9128 9060
+ 112 9141
= 9142 113
+ 9128 1
+ 1 9128
= 9144 9145
spec 15 6889 2276
spec 9146 6865 9147
refl 9140
law 9149
subst 9143 9139 9027 9148 9150
+ 9128 113
+ 112 9144
= 9152 9153
* 127 765
+ 9155 8
+ 9155 1
+ 5 9157
= 9156 9158
all 9159
spec 34 6889 2276
spec 9160 17 9161
spec 9154 6865 9162
subst 9138 9140 9028 9151 9163
refl 9134
law 9165
subst 9137 9133 9028 9164 9166
+ 9129 1
= 9168 9153
+ 127 5
+ 9170 1
+ 127 8
= 9171 9172
all 9173
spec 23 17 2276
spec 9174 6889 9175
spec 9169 9126 9176
subst 9132 9134 9029 9167 9177
+ 9125 9013
+ 9129 9016
= 9180 9168
= 9016 1
* 8811 17
* 8694 112
= 9184 1
+ 2845 6875
+ 2812 6877
= 9187 1
+ 17 6875
+ 112 6877
= 9190 113
refl 9189
law 9192
subst 9191 6875 6865 6883 9193
+ 1 6877
= 9187 9195
refl 9186
law 9197
subst 9196 2845 17 2855 9198
subst 9188 9189 9126 9194 9199
* 8694 1
+ 55 6854
= 9201 9202
spec 9099 446 9100
spec 9203 17 9204
subst 9185 9186 9126 9200 9205
= 9016 6904
refl 9013
law 9208
subst 9207 638 8811 8860 9209
subst 9182 9183 9126 9206 9210
refl 9179
law 9212
subst 9181 9013 9126 9211 9213
+ 1 9016
= 9017 9215
= 9015 1
* 8694 17
* 8765 112
= 9219 1
+ 2845 6902
+ 2812 7531
= 9222 1
+ 17 6902
+ 112 7531
= 9225 113
refl 9224
law 9227
subst 9226 6902 6889 7536 9228
= 9222 9067
refl 9221
law 9231
subst 9230 2845 17 2855 9232
subst 9223 9224 9125 9229 9233
* 8765 1
+ 55 6853
= 9235 9236
spec 9099 590 9100
spec 9237 17 9238
subst 9220 9221 9125 9234 9239
= 9015 6904
refl 9012
law 9242
subst 9241 848 8694 8802 9243
subst 9217 9218 9125 9240 9244
refl 9014
law 9246
subst 9216 9012 9125 9245 9247
subst 9026 9179 9127 9214 9248
subst 9026 9127 9029 9178 9249
subst 9026 9029 9030 9124 9250
subst 9019 8670 597 9025 9251
* 942 1
+ 9253 9009
= 9254 9017
= 1 9005
+ 590 638
= 9257 597
imp 2568 1106
imp 2612 6702
imp 9260 89
imp 9261 89
imp 2576 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 2574 9276
imp 9277 89
imp 9259 9278
imp 9279 89
+ 597 848
= 9281 765
imp 7993 3489
imp 1796 9283
imp 6971 9284
imp 9282 9285
imp 6997 9286
+ 765 942
= 9288 798
imp 8121 3577
imp 2226 9290
imp 7048 9291
imp 9289 9292
imp 7022 9293
all 9294
+ 798 907
= 9296 898
imp 8257 3643
imp 1188 9298
imp 1151 9299
imp 9297 9300
imp 7080 9301
all 9302
all 9303
imp 2636 3718
imp 2612 9305
imp 2576 9306
imp 7138 9307
all 9308
all 9309
all 9310
imp 7151 1106
imp 7184 1194
imp 9313 89
imp 9314 89
imp 3877 9315
imp 9316 89
imp 9317 89
imp 7160 9318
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
imp 7158 9332
imp 9333 89
imp 9312 9334
imp 9335 89
imp 3053 1443
imp 2752 9337
imp 3029 9338
imp 9336 9339
all 9340
all 9341
all 9342
all 9343
= 7223 590
imp 9345 89
all 9346
imp 9347 89
imp 9348 1106
= 1108 1152
imp 9350 89
all 9351
imp 9352 89
= 1113 2717
imp 7271 1197
imp 9355 89
imp 9356 89
imp 9354 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 9353 9371
imp 9372 89
imp 9349 9373
imp 9374 89
= 1037 1123
imp 3143 1444
imp 9376 9377
imp 9375 9378
all 9379
all 9380
all 9381
all 9382
all 9383
spec 1453 597 2276
spec 9384 590 9385
spec 9344 127 9386
spec 9311 638 9387
spec 9304 17 9388
spec 9295 5 9389
spec 9287 7853 9390
mp 9280 9391 2276
= 9281 1
subst 9021 8670 8679 8806 8804
= 9281 2570
refl 9257
law 9396
subst 9395 638 8811 8860 9397
subst 9393 8815 8679 8830 9398
subst 9393 8679 8670 9394 9399
subst 9393 8670 597 2276 9400
mp 9258 9392 9401
mp 1796 9402 2276
mp 1820 9403 2276
mp 7884 9404 8992
refl 8998
law 9406
subst 9256 8998 17 9405 9407
* 848 1
+ 9015 9409
= 9410 9017
= 1 9008
= 8670 597
imp 5858 5623
imp 5889 5628
imp 9415 89
imp 9416 89
imp 2612 9417
imp 9418 89
imp 9419 89
imp 5865 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
all 9432
imp 9433 89
imp 5863 9434
imp 9435 89
imp 9414 9436
imp 9437 89
= 2706 907
imp 9439 89
all 9440
imp 9441 89
imp 9442 1106
= 2564 798
imp 9444 89
all 9445
imp 9446 89
= 8007 1160
imp 8032 1194
imp 9449 89
imp 9450 89
imp 2752 9451
imp 9452 89
imp 9453 89
imp 9448 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9447 9468
imp 9469 89
imp 9443 9470
imp 9471 89
= 8672 765
* 7994 127
= 9474 112
imp 3641 9475
imp 7938 9476
imp 6971 9477
imp 9473 9478
imp 9472 9479
= 3095 1047
imp 9481 89
all 9482
imp 9483 89
imp 9484 3430
= 2706 898
imp 9486 89
all 9487
imp 9488 89
= 8134 1123
imp 8194 3437
imp 9491 89
imp 9492 89
imp 3143 9493
imp 9494 89
imp 9495 89
imp 9490 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9489 9510
imp 9511 89
imp 9485 9512
imp 9513 89
+ 907 597
= 9515 798
= 1539 127
imp 3396 9517
imp 5172 9518
imp 7048 9519
imp 9516 9520
imp 9514 9521
all 9522
= 3208 1511
imp 9524 89
all 9525
imp 9526 89
imp 9527 3495
= 3095 1039
imp 9529 89
all 9530
imp 9531 89
= 8269 1152
imp 8329 3502
imp 9534 89
imp 9535 89
imp 3254 9536
imp 9537 89
imp 9538 89
imp 9533 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
imp 9532 9553
imp 9554 89
imp 9528 9555
imp 9556 89
+ 1047 765
= 9558 898
imp 8897 2964
imp 5790 9560
imp 1151 9561
imp 9559 9562
imp 9557 9563
all 9564
all 9565
= 3726 1476
imp 9567 89
all 9568
imp 9569 89
imp 9570 3584
= 3208 1160
imp 9572 89
all 9573
imp 9574 89
= 8379 1115
imp 8439 3591
imp 9577 89
imp 9578 89
imp 3774 9579
imp 9580 89
imp 9581 89
imp 9576 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9575 9596
imp 9597 89
imp 9571 9598
imp 9599 89
imp 1003 3643
imp 5889 9601
imp 2612 9602
imp 5865 9603
imp 9600 9604
all 9605
all 9606
all 9607
= 3831 1161
imp 9609 89
all 9610
imp 9611 89
imp 9612 1106
= 3726 1123
imp 9614 89
all 9615
imp 9616 89
= 8489 2577
imp 3877 8552
imp 9619 89
imp 9620 89
imp 9618 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 9617 9635
imp 9636 89
imp 9613 9637
imp 9638 89
imp 8032 1443
imp 2752 9640
imp 9448 9641
imp 9639 9642
all 9643
all 9644
all 9645
all 9646
spec 9384 848 9385
spec 9647 112 9648
spec 9608 446 9649
spec 9566 17 9650
spec 9523 977 9651
spec 9480 1 9652
mp 9438 9653 2276
mp 9413 9654 2276
mp 1796 9655 2276
mp 7911 9656 8960
mp 3576 9657 2276
refl 9001
law 9659
subst 9412 9001 17 9658 9660
subst 9411 17 9001 9661 9247
subst 9255 17 8998 9408 9662
subst 9011 9014 7856 9252 9663
* 1 2861
* 112 446
* 5 9666
* 1 9667
* 446 590
* 112 9669
* 5 9670
* 1 9671
* 5 9060
* 1 9673
* 5 127
* 1 9675
* 127 446
* 5 9677
* 1 9678
* 127 9669
* 5 9680
* 1 9681
* 127 590
* 5 9683
* 1 9684
+ 9682 9685
+ 9679 9686
+ 9676 9687
+ 9674 9688
+ 9672 9689
+ 9668 9690
+ 9665 9691
= 1 9010
+ 9672 9674
+ 9668 9694
+ 9665 9695
+ 9688 9696
* 17 9669
* 5 9698
* 590 597
* 446 9700
* 17 9701
* 5 9702
* 446 597
* 17 9704
* 5 9705
+ 9703 9706
+ 9699 9707
+ 6866 9708
* 5 2871
* 17 9683
* 5 9711
* 127 9700
* 17 9713
* 5 9714
* 127 597
* 17 9716
* 5 9717
+ 9715 9718
+ 9712 9719
+ 9710 9720
+ 9709 9721
= 9722 1
+ 9674 9687
+ 9672 9724
+ 9668 9725
+ 9665 9726
+ 9676 9727
+ 9718 9708
+ 9715 9729
+ 9712 9730
+ 9710 9731
+ 6866 9732
= 9733 1
+ 9676 9726
+ 9665 9735
+ 6866 9731
+ 9710 9737
+ 9710 1
= 9738 9739
= 9737 1
+ 9676 9725
+ 9668 9742
+ 6866 9730
+ 9712 9744
+ 9712 1
= 9745 9746
= 9744 1
+ 9676 9724
+ 9672 9749
+ 6866 9729
+ 9715 9751
+ 9715 1
= 9752 9753
+ 9718 1
+ 6866 9755
+ 6866 1
+ 9718 9757
= 9756 9758
* 17 9060
+ 9760 8
+ 9760 1
+ 5 9762
= 9761 9763
all 9764
spec 34 9676 2276
spec 9765 9674 9766
spec 9759 9687 9767
refl 9750
law 9769
subst 9754 9749 9689 9768 9770
+ 6866 9753
+ 9715 9757
= 9772 9773
spec 9765 9672 9766
spec 9774 9724 9775
subst 9748 9750 9690 9771 9776
refl 9743
law 9778
subst 9747 9742 9690 9777 9779
+ 6866 9746
+ 9712 9757
= 9781 9782
spec 9765 9668 9766
spec 9783 9725 9784
subst 9741 9743 9691 9780 9785
refl 9736
law 9787
subst 9740 9735 9691 9786 9788
+ 6866 9739
+ 9710 9757
= 9790 9791
spec 9765 9665 9766
spec 9792 9726 9793
subst 9734 9736 9692 9789 9794
+ 9687 9696
+ 9676 9796
+ 9708 9721
+ 6866 9798
= 9799 9757
= 9798 1
+ 9674 9686
+ 9672 9802
+ 9668 9803
+ 9665 9804
+ 9679 9805
+ 9718 9707
+ 9715 9807
+ 9712 9808
+ 9710 9809
+ 9699 9810
= 9811 1
+ 9679 9804
+ 9665 9813
+ 9699 9809
+ 9710 9815
= 9816 9739
= 9815 1
+ 9679 9803
+ 9668 9819
+ 9699 9808
+ 9712 9821
= 9822 9746
= 9821 1
+ 9679 9802
+ 9672 9825
+ 9699 9807
+ 9715 9827
= 9828 9753
+ 9699 9755
+ 9699 1
+ 9718 9831
= 9830 9832
* 112 9700
* 17 9834
+ 9835 8
+ 9835 1
+ 5 9837
= 9836 9838
all 9839
spec 34 9679 2276
spec 9840 9674 9841
spec 9833 9686 9842
refl 9826
law 9844
subst 9829 9825 9724 9843 9845
+ 9699 9753
+ 9715 9831
= 9847 9848
spec 9840 9672 9841
spec 9849 9802 9850
subst 9824 9826 9725 9846 9851
refl 9820
law 9853
subst 9823 9819 9725 9852 9854
+ 9699 9746
+ 9712 9831
= 9856 9857
spec 9840 9668 9841
spec 9858 9803 9859
subst 9818 9820 9726 9855 9860
refl 9814
law 9862
subst 9817 9813 9726 9861 9863
+ 9699 9739
+ 9710 9831
= 9865 9866
spec 9840 9665 9841
spec 9867 9804 9868
subst 9812 9814 9727 9864 9869
+ 9686 9696
+ 9679 9871
+ 9707 9721
+ 9699 9873
= 9874 9831
= 9873 1
+ 9674 9685
+ 9672 9877
+ 9668 9878
+ 9665 9879
+ 9682 9880
+ 9718 9706
+ 9715 9882
+ 9712 9883
+ 9710 9884
+ 9703 9885
= 9886 1
+ 9682 9879
+ 9665 9888
+ 9703 9884
+ 9710 9890
= 9891 9739
= 9890 1
+ 9682 9878
+ 9668 9894
+ 9703 9883
+ 9712 9896
= 9897 9746
= 9896 1
+ 9682 9877
+ 9672 9900
+ 9703 9882
+ 9715 9902
= 9903 9753
+ 9703 9755
+ 9703 1
+ 9718 9906
= 9905 9907
* 597 765
* 590 9909
* 112 9910
* 17 9911
+ 9912 8
+ 9912 1
+ 5 9914
= 9913 9915
all 9916
spec 34 9682 2276
spec 9917 9674 9918
spec 9908 9685 9919
refl 9901
law 9921
subst 9904 9900 9802 9920 9922
+ 9703 9753
+ 9715 9906
= 9924 9925
spec 9917 9672 9918
spec 9926 9877 9927
subst 9899 9901 9803 9923 9928
refl 9895
law 9930
subst 9898 9894 9803 9929 9931
+ 9703 9746
+ 9712 9906
= 9933 9934
spec 9917 9668 9918
spec 9935 9878 9936
subst 9893 9895 9804 9932 9937
refl 9889
law 9939
subst 9892 9888 9804 9938 9940
+ 9703 9739
+ 9710 9906
= 9942 9943
spec 9917 9665 9918
spec 9944 9879 9945
subst 9887 9889 9805 9941 9946
+ 9685 9696
+ 9682 9948
+ 9706 9721
+ 9703 9950
= 9951 9906
= 9950 1
+ 9685 9695
+ 9665 9954
+ 9706 9720
+ 9710 9956
= 9957 9739
= 9956 1
+ 9685 9694
+ 9668 9960
+ 9706 9719
+ 9712 9962
= 9963 9746
= 9962 1
+ 9685 9674
+ 9672 9966
+ 9706 9718
+ 9715 9968
= 9969 9753
+ 9706 1
+ 1 9706
= 9971 9972
spec 15 9685 2276
spec 9973 9674 9974
refl 9967
law 9976
subst 9970 9966 9877 9975 9977
+ 9706 9753
+ 9715 9971
= 9979 9980
* 590 765
* 112 9982
* 17 9983
+ 9984 8
+ 9984 1
+ 5 9986
= 9985 9987
all 9988
spec 34 9685 2276
spec 9989 9672 9990
spec 9981 9674 9991
subst 9965 9967 9878 9978 9992
refl 9961
law 9994
subst 9964 9960 9878 9993 9995
+ 9706 9746
+ 9712 9971
= 9997 9998
spec 9989 9668 9990
spec 9999 9694 10000
subst 9959 9961 9879 9996 10001
refl 9955
law 10003
subst 9958 9954 9879 10002 10004
+ 9706 9739
+ 9710 9971
= 10006 10007
spec 9989 9665 9990
spec 10008 9695 10009
subst 9953 9955 9880 10005 10010
refl 9949
law 10012
subst 9952 9948 9880 10011 10013
+ 9707 1
+ 9703 9971
= 10015 10016
+ 9912 5
+ 10018 1
= 10019 9913
all 10020
spec 23 9682 2276
spec 10021 9685 10022
spec 10017 9696 10023
subst 9876 9949 9881 10014 10024
subst 9876 9881 9805 9947 10025
refl 9872
law 10027
subst 9875 9871 9805 10026 10028
+ 9708 1
+ 9699 10015
= 10030 10031
+ 9835 5
+ 10033 1
= 10034 9836
all 10035
spec 23 9679 2276
spec 10036 9686 10037
spec 10032 9696 10038
subst 9801 9872 9806 10029 10039
subst 9801 9806 9727 9870 10040
refl 9797
law 10042
subst 9800 9796 9727 10041 10043
+ 9709 1
+ 6866 10030
= 10045 10046
+ 9760 5
+ 10048 1
= 10049 9761
all 10050
spec 23 9676 2276
spec 10051 9687 10052
spec 10047 9696 10053
subst 9723 9797 9728 10044 10054
subst 9723 9728 9692 9795 10055
+ 9688 9002
+ 9709 9009
= 10058 10045
= 9009 1
+ 9665 9674
* 8811 10061
+ 9710 9718
* 8694 10063
= 10064 1
+ 9668 9672
+ 10061 10066
+ 9712 9715
+ 10063 10068
= 10069 1
+ 9674 10066
+ 9665 10071
+ 9718 10068
+ 9710 10073
= 10074 9739
= 10073 1
+ 9674 9672
+ 9668 10077
+ 9718 9715
+ 9712 10079
= 10080 9746
+ 1 9718
= 9755 10082
spec 15 9674 2276
spec 10083 9672 10084
refl 10078
law 10086
subst 10081 10077 9694 10085 10087
+ 9718 9746
+ 9712 9755
= 10089 10090
* 446 765
* 112 10092
* 17 10093
+ 10094 8
+ 10094 1
+ 5 10096
= 10095 10097
all 10098
spec 34 9674 2276
spec 10099 9668 10100
spec 10091 9672 10101
subst 10076 10078 9695 10088 10102
refl 10072
law 10104
subst 10075 10071 9695 10103 10105
+ 10063 1
+ 9710 9755
= 10107 10108
* 17 9666
+ 10110 5
+ 10111 1
+ 10110 8
= 10112 10113
all 10114
spec 23 9665 2276
spec 10115 9674 10116
spec 10109 10066 10117
subst 10070 10072 9696 10106 10118
* 51 10061
* 446 10061
+ 10120 10121
* 51 10063
* 590 10063
+ 10123 10124
= 10125 1
+ 10061 10121
+ 10063 10124
= 10128 10107
= 10124 1
* 446 9665
* 446 9674
+ 10131 10132
* 590 9710
* 590 9718
+ 10134 10135
= 10136 1
+ 9668 10132
+ 9712 10135
= 10139 9746
= 10135 1
* 446 9673
* 1 10142
* 590 9717
* 5 10144
= 10145 59
= 10144 1
* 446 9060
* 5 10148
* 590 9716
* 17 10150
= 10151 70
= 10150 1
* 9666 590
* 9683 1
* 127 6854
= 10155 10156
* 6900 1
* 446 59
= 10158 10159
all 10160
spec 86 112 2276
spec 10161 446 10162
spec 10157 590 10163
* 446 112
* 10165 590
* 590 127
* 10167 597
= 10168 7520
spec 6881 112 6882
refl 10166
law 10171
subst 10169 10165 9666 10170 10172
= 1 10168
* 10167 1
* 590 4201
= 10175 10176
spec 6918 112 6919
spec 10177 590 10178
subst 10174 10166 10148 10179 10172
subst 10153 10166 10154 10173 10180
subst 10153 10154 9670 10164 10181
refl 10149
law 10183
subst 10152 10148 9670 10182 10184
* 6887 9060
spec 6892 9060 6898
* 6900 9060
* 6902 9716
* 1 9716
= 10189 10190
refl 10188
law 10192
subst 10191 6900 6887 6906 10193
= 1 10189
spec 6913 9060 6920
subst 10195 10188 10142 10196 10193
subst 10147 10188 10186 10194 10197
subst 10147 10186 10149 10187 10198
subst 10147 10149 9671 10185 10199
refl 10143
law 10201
subst 10146 10142 9671 10200 10202
* 1 446
* 10204 9673
* 7540 1
* 5 6854
= 10206 10207
spec 86 1 2276
spec 85 446 10209
spec 10208 9673 10210
* 446 1
* 10212 9673
* 7548 9717
* 1 9717
= 10214 10215
spec 6881 1 6882
refl 10213
law 10218
subst 10216 10212 10204 10217 10219
= 1 10214
* 7548 1
* 590 59
= 10222 10223
spec 6918 1 6919
spec 10224 9673 10225
subst 10221 10213 10132 10226 10219
subst 10141 10213 10205 10220 10227
subst 10141 10205 10143 10211 10228
subst 10141 10143 9672 10203 10229
refl 10138
law 10231
subst 10140 10132 9672 10230 10232
+ 1 10135
= 10136 10234
= 10134 1
* 446 2861
* 1 10237
* 590 2871
* 5 10239
= 10240 59
= 10239 1
* 5 10165
* 17 10167
= 10244 70
refl 10243
law 10246
subst 10245 10165 9666 10170 10247
* 6887 112
spec 6892 112 6898
* 6900 112
* 6902 127
* 1 127
= 10252 10253
refl 10251
law 10255
subst 10254 6900 6887 6906 10256
= 1 10252
spec 6913 112 6920
subst 10258 10251 10237 10259 10256
subst 10242 10251 10249 10257 10260
subst 10242 10249 10243 10250 10261
subst 10242 10243 9667 10248 10262
refl 10238
law 10264
subst 10241 10237 9667 10263 10265
* 10204 2861
spec 10208 2861 10210
* 10212 2861
* 7548 2871
* 1 2871
= 10270 10271
refl 10269
law 10273
subst 10272 10212 10204 10217 10274
= 1 10270
spec 10224 2861 10225
subst 10276 10269 10131 10277 10274
subst 10236 10269 10267 10275 10278
subst 10236 10267 10238 10268 10279
subst 10236 10238 9668 10266 10280
refl 10133
law 10282
subst 10235 10131 9668 10281 10283
subst 10137 10138 10066 10233 10284
* 590 9739
+ 10134 6854
= 10286 10287
* 597 8
+ 6914 6853
= 10289 10290
all 10291
spec 74 446 2276
spec 10292 9665 10293
spec 10288 9674 10294
subst 10130 10133 10066 10285 10295
refl 10127
law 10297
subst 10129 10121 10066 10296 10298
+ 1 10124
= 10125 10300
= 10123 1
* 51 9665
* 51 9674
+ 10303 10304
* 51 9710
* 51 9718
+ 10306 10307
= 10308 1
+ 9665 10304
+ 9710 10307
= 10311 9739
spec 56 9674 2276
refl 10310
law 10314
subst 10312 10304 9674 10313 10315
+ 1 10307
= 10308 10317
spec 56 9665 2276
refl 10305
law 10320
subst 10318 10303 9665 10319 10321
subst 10309 10310 10061 10316 10322
* 51 9739
+ 10306 55
= 10324 10325
* 51 8
+ 244 55
= 10327 10328
all 10329
spec 74 51 2276
spec 10330 9665 10331
spec 10326 9674 10332
subst 10302 10305 10061 10323 10333
refl 10122
law 10335
subst 10301 10120 10061 10334 10336
subst 10126 10127 10067 10299 10337
spec 9203 10061 9204
subst 10065 10122 10067 10338 10339
subst 10065 10067 9696 10119 10340
* 8811 9001
* 8694 9008
= 10343 9201
= 9008 1
* 1 7540
+ 64 10346
* 10347 112
* 5 7542
+ 6870 10349
* 10350 127
= 10351 1
* 64 112
* 10346 112
+ 10353 10354
* 6870 127
* 10349 127
+ 10356 10357
= 10358 1
+ 9665 10354
+ 9710 10357
= 10361 9739
= 10357 1
* 7540 112
* 1 10364
* 7542 127
* 5 10366
= 10367 59
= 10366 1
* 5 6877
* 597 127
* 17 10371
= 10372 70
spec 7534 112 7535
refl 10370
law 10375
subst 10373 6877 9060 10374 10376
spec 7545 112 7546
subst 10369 10370 9673 10377 10378
refl 10365
law 10380
subst 10368 10364 9673 10379 10381
* 10349 1
* 5 7543
= 10383 10384
spec 85 7540 10209
spec 10385 112 10386
subst 10363 10365 9674 10382 10387
refl 10360
law 10389
subst 10362 10354 9674 10388 10390
+ 1 10357
= 10358 10392
* 6870 1
* 5 70
= 10394 10395
spec 85 5 10209
spec 10396 112 10397
refl 10355
law 10399
subst 10393 10353 9665 10398 10400
subst 10359 10360 10061 10391 10401
* 10350 1
+ 10394 10383
= 10403 10404
+ 6872 5
* 10406 1
+ 6936 59
= 10407 10408
all 10409
spec 80 64 2276
spec 10410 10346 10411
spec 10405 112 10412
subst 10352 10355 10061 10402 10413
= 9008 10253
= 9007 1
+ 5 7540
* 10417 1
+ 17 7542
* 10419 5
= 10420 1
+ 59 10206
* 7542 5
+ 69 10423
= 10424 1
+ 64 10206
+ 6870 10423
+ 6870 1
= 10427 10428
= 10423 1
* 5 6880
* 5 597
* 17 10432
= 10433 1
* 64 590
spec 10396 590 10397
* 69 597
= 10437 7520
refl 2963
law 10439
subst 10438 59 64 3422 10440
= 1 10437
spec 6896 1 6897
spec 84 590 10443
subst 10442 2963 10431 10444 10440
subst 10434 2963 10435 10441 10445
subst 10434 10435 10346 10436 10446
* 17 6914
= 10448 70
spec 7534 1 7535
refl 10207
law 10451
subst 10449 6854 6880 10450 10452
spec 7545 1 7546
subst 10430 10207 10431 10453 10454
subst 10430 10431 10346 10447 10455
refl 10426
law 10457
subst 10429 10206 10346 10456 10458
+ 1 10423
= 10424 10460
refl 10422
law 10462
subst 10461 59 64 3422 10463
subst 10425 10426 10347 10459 10464
* 10419 1
+ 70 7543
= 10466 10467
* 135 1
+ 335 59
= 10469 10470
all 10471
spec 80 5 2276
spec 10472 7540 10473
spec 10468 1 10474
subst 10421 10422 10347 10465 10475
= 9007 64
= 7856 1
* 8694 5
* 8765 17
= 10480 1
+ 244 7548
+ 2845 7550
= 10483 1
+ 5 7548
+ 17 7550
= 10486 25
refl 10485
law 10488
subst 10487 7548 7540 7553 10489
+ 1 7550
= 10483 10491
spec 56 5 2276
refl 10482
law 10494
subst 10492 244 5 10493 10495
subst 10484 10485 10417 10490 10496
spec 9237 5 9238
subst 10481 10482 10417 10497 10498
= 7856 2896
refl 977
law 10501
subst 10500 848 8694 8802 10502
subst 10478 10479 10417 10499 10503
refl 9000
law 10505
subst 10477 977 10417 10504 10506
subst 10416 10418 10347 10476 10507
subst 10415 9000 10347 10508 9660
subst 10345 10348 10061 10414 10509
refl 10342
law 10511
subst 10344 9001 10061 10510 10512
* 1 9008
= 9009 10514
refl 9002
law 10516
subst 10515 638 8811 8860 10517
subst 10060 10342 10062 10513 10518
subst 10060 10062 9696 10341 10519
refl 10057
law 10521
subst 10059 9002 9696 10520 10522
+ 1 9009
= 9010 10524
= 9006 1
+ 9676 9679
* 8694 10527
+ 6866 9699
* 8765 10529
= 10530 1
+ 10527 9686
+ 10529 1
+ 6866 9831
= 10533 10534
spec 10051 9679 10052
spec 10535 9686 10536
* 51 10527
* 590 10527
+ 10538 10539
* 51 10529
* 597 10529
+ 10541 10542
= 10543 1
+ 10527 10539
+ 10529 10542
= 10546 10533
= 10542 1
+ 9685 9682
spec 9973 9682 9974
* 590 9676
* 590 9679
+ 10551 10552
* 597 6866
* 597 9699
+ 10554 10555
= 10556 1
+ 9685 10552
+ 9706 10555
= 10559 9971
= 10555 1
* 590 9678
* 1 10562
* 597 9698
* 5 10564
= 10565 59
= 10564 1
* 590 9677
* 5 10568
* 597 9669
* 17 10570
= 10571 70
= 10570 1
* 590 446
* 127 10574
* 597 590
* 446 10576
= 10577 10212
spec 7534 446 7535
refl 10575
law 10580
subst 10578 10574 9669 10579 10581
* 9683 446
* 9704 1
* 446 6853
= 10584 10585
all 10224
spec 86 127 2276
spec 10587 590 10588
spec 10586 446 10589
* 10167 446
* 597 446
* 10592 590
= 10593 6880
spec 7534 127 7535
refl 10591
law 10596
subst 10594 10167 9683 10595 10597
= 1 10593
* 10592 1
* 597 10212
= 10600 10601
spec 7565 127 7566
spec 10602 446 10603
subst 10599 10591 10568 10604 10597
subst 10573 10591 10583 10598 10605
subst 10573 10583 10575 10590 10606
subst 10573 10575 9680 10582 10607
refl 10569
law 10609
subst 10572 10568 9680 10608 10610
* 7540 9677
spec 7545 9677 7546
* 7548 9677
* 7550 9669
* 1 9669
= 10615 10616
refl 10614
law 10618
subst 10617 7548 7540 7553 10619
= 1 10615
spec 7560 9677 7567
subst 10621 10614 10562 10622 10619
subst 10567 10614 10612 10620 10623
subst 10567 10612 10569 10613 10624
subst 10567 10569 9681 10611 10625
refl 10563
law 10627
subst 10566 10562 9681 10626 10628
* 6880 9678
* 10432 1
* 5 6853
= 10631 10632
spec 85 590 10209
spec 10633 9678 10634
* 6854 9678
* 6914 9698
* 1 9698
= 10637 10638
refl 10636
law 10640
subst 10639 6854 6880 10450 10641
= 1 10637
spec 7565 1 7566
spec 6917 9678 10644
subst 10643 10636 10552 10645 10641
subst 10561 10636 10630 10642 10646
subst 10561 10630 10563 10635 10647
subst 10561 10563 9682 10629 10648
refl 10558
law 10650
subst 10560 10552 9682 10649 10651
+ 1 10555
= 10556 10653
= 10554 1
* 590 9675
* 1 10656
* 597 6865
* 5 10658
= 10659 59
= 10658 1
* 5 10167
* 17 10592
= 10663 70
refl 10662
law 10665
subst 10664 10167 9683 10595 10666
* 7540 127
spec 7545 127 7546
* 7548 127
* 7550 446
= 10671 10204
refl 10670
law 10673
subst 10672 7548 7540 7553 10674
= 1 10671
spec 7560 127 7567
subst 10676 10670 10656 10677 10674
subst 10661 10670 10668 10675 10678
subst 10661 10668 10662 10669 10679
subst 10661 10662 9684 10667 10680
refl 10657
law 10682
subst 10660 10656 9684 10681 10683
* 6880 9675
spec 10633 9675 10634
* 6854 9675
* 6914 6865
* 1 6865
= 10688 10689
refl 10687
law 10691
subst 10690 6854 6880 10450 10692
= 1 10688
spec 6917 9675 10644
subst 10694 10687 10551 10695 10692
subst 10655 10687 10685 10693 10696
subst 10655 10685 10657 10686 10697
subst 10655 10657 9685 10684 10698
refl 10553
law 10700
subst 10654 10551 9685 10699 10701
subst 10557 10558 10549 10652 10702
* 597 9757
+ 10554 6853
= 10704 10705
* 765 8
* 765 1
+ 7561 10708
= 10707 10709
all 10710
spec 74 590 2276
spec 10711 9676 10712
spec 10706 9679 10713
subst 10548 10553 10549 10703 10714
subst 10548 10549 9686 10550 10715
refl 10545
law 10717
subst 10547 10539 9686 10716 10718
+ 1 10542
= 10543 10720
= 10541 1
* 51 9676
* 51 9679
+ 10723 10724
* 51 6866
* 51 9699
+ 10726 10727
= 10728 1
+ 9676 10724
+ 6866 10727
= 10731 9757
spec 56 9679 2276
refl 10730
law 10734
subst 10732 10724 9679 10733 10735
+ 1 10727
= 10728 10737
spec 56 9676 2276
refl 10725
law 10740
subst 10738 10723 9676 10739 10741
subst 10729 10730 10527 10736 10742
* 51 9757
+ 10726 55
= 10744 10745
spec 10330 9676 10331
spec 10746 9679 10747
subst 10722 10725 10527 10743 10748
refl 10540
law 10750
subst 10721 10538 10527 10749 10751
subst 10544 10545 10532 10719 10752
spec 9237 10527 9238
subst 10531 10540 10532 10753 10754
subst 10531 10532 9688 10537 10755
* 8694 8998
* 8765 9005
= 10758 9235
= 9005 1
* 1 6887
+ 64 10761
* 10762 127
+ 6870 7516
* 10764 446
= 10765 1
* 64 127
* 10761 127
+ 10767 10768
* 7516 446
+ 6935 10770
= 10771 1
+ 9676 10768
+ 6866 10770
= 10774 9757
= 10770 1
* 6887 127
* 1 10777
* 6889 446
* 5 10779
= 10780 59
= 10779 1
* 446 127
* 5 10783
* 17 10574
= 10785 70
spec 6881 127 6882
refl 10784
law 10788
subst 10786 10783 9677 10787 10789
spec 6892 127 6898
subst 10782 10784 9678 10790 10791
refl 10778
law 10793
subst 10781 10777 9678 10792 10794
* 7516 1
* 5 6890
= 10796 10797
spec 85 6887 10209
spec 10798 127 10799
subst 10776 10778 9679 10795 10800
refl 10773
law 10802
subst 10775 10768 9679 10801 10803
+ 1 10770
= 10771 10805
spec 10396 127 10397
refl 10769
law 10808
subst 10806 10767 9676 10807 10809
subst 10772 10773 10527 10804 10810
* 10764 1
+ 10394 10796
= 10812 10813
spec 10410 10761 10411
spec 10814 127 10815
subst 10766 10769 10527 10811 10816
= 9005 10204
= 9004 1
+ 1 10204
* 5 10820
* 17 10417
= 10822 1
* 5 10204
+ 59 10824
* 17 7540
+ 69 10826
= 10827 1
+ 64 10824
+ 6870 10826
= 10830 10428
= 10826 1
* 64 446
spec 10396 446 10397
= 6858 6880
refl 1539
law 10836
subst 10835 59 64 3422 10837
= 1 6858
spec 84 446 10443
subst 10839 1539 10824 10840 10837
subst 10832 1539 10833 10838 10841
subst 10832 10833 10761 10834 10842
refl 10829
law 10844
subst 10831 10824 10761 10843 10845
+ 1 10826
= 10827 10847
refl 10825
law 10849
subst 10848 59 64 3422 10850
subst 10828 10829 10762 10846 10851
* 112 8
+ 148 335
= 10853 10854
all 10855
spec 74 5 2276
spec 10856 1 10857
spec 72 10204 10858
subst 10823 10825 10762 10852 10859
= 9004 70
= 977 1
* 8811 1
= 10479 1
+ 55 10212
= 10482 1
+ 1 10212
= 10485 8
refl 10867
law 10869
subst 10868 10212 10204 10217 10870
+ 1 7548
= 10482 10872
spec 56 1 2276
refl 10865
law 10875
subst 10873 55 1 10874 10876
subst 10866 10867 10820 10871 10877
spec 9203 1 9204
subst 10864 10865 10820 10878 10879
= 977 64
refl 7853
law 10882
subst 10881 638 8811 8860 10883
subst 10862 10863 10820 10880 10884
refl 8997
law 10886
subst 10861 7853 10820 10885 10887
subst 10819 10821 10762 10860 10888
subst 10818 8997 10762 10889 9407
subst 10760 10763 10527 10817 10890
refl 10757
law 10892
subst 10759 8998 10527 10891 10893
* 1 9005
= 9006 10895
refl 8999
law 10897
subst 10896 848 8694 8802 10898
subst 10526 10757 10528 10894 10899
subst 10526 10528 9688 10756 10900
refl 9003
law 10902
subst 10525 8999 9688 10901 10903
subst 9011 10057 9697 10523 10904
subst 9011 9697 9692 10056 10905
subst 9693 9003 9692 10906 10903
* 5 9669
* 1 10908
+ 10909 10346
+ 10761 10910
+ 64 10911
+ 112 127
* 10912 10913
* 17 9700
* 5 10915
+ 10916 10349
+ 7516 10917
+ 6870 10918
+ 127 446
* 10919 10920
= 10921 1
+ 9665 9676
+ 10923 9726
+ 9710 6866
+ 10925 9731
= 10926 1
+ 10925 1
= 10928 9791
spec 10115 9676 10116
spec 10929 9726 10930
subst 10927 9736 9692 9789 10931
* 64 10913
* 10911 10913
+ 10933 10934
* 6870 10920
* 10918 10920
+ 10936 10937
= 10938 1
+ 10923 10934
+ 10925 10937
= 10941 10928
= 10937 1
+ 9668 9679
+ 10944 9803
+ 9712 9699
+ 10946 9808
= 10947 1
+ 10946 1
= 10949 9857
* 112 9704
* 17 10951
+ 10952 5
+ 10953 1
+ 10952 8
= 10954 10955
all 10956
spec 23 9668 2276
spec 10957 9679 10958
spec 10950 9803 10959
subst 10948 9820 9726 9855 10960
* 10761 10913
* 10910 10913
+ 10962 10963
* 7516 10920
* 10917 10920
+ 10965 10966
= 10967 1
+ 10944 10963
+ 10946 10966
= 10970 10949
= 10966 1
+ 9672 9682
+ 10973 9877
+ 9715 9703
+ 10975 9882
= 10976 1
+ 10975 1
= 10978 9925
* 446 9909
* 112 10980
* 17 10981
+ 10982 5
+ 10983 1
+ 10982 8
= 10984 10985
all 10986
spec 23 9672 2276
spec 10987 9682 10988
spec 10979 9877 10989
subst 10977 9901 9803 9923 10990
* 10909 10913
* 10346 10913
+ 10992 10993
* 10916 10920
* 10349 10920
+ 10995 10996
= 10997 1
+ 10973 10993
+ 10975 10996
= 11000 10978
= 10996 1
* 10346 127
+ 10354 11003
* 10349 446
+ 10357 11005
= 11006 1
+ 9674 11003
+ 9718 11005
= 11009 9755
= 11005 1
* 1 10668
* 7542 446
* 5 11013
= 11014 59
= 11013 1
subst 11016 10662 9684 10667 10669
refl 11012
law 11018
subst 11015 10668 9684 11017 11019
spec 10385 127 10386
subst 11011 11012 9685 11020 11021
refl 11008
law 11023
subst 11010 11003 9685 11022 11024
+ 1 11005
= 11006 11026
refl 11004
law 11028
subst 11027 10354 9674 10388 11029
subst 11007 11008 9877 11025 11030
* 10349 128
+ 10357 10383
= 11032 11033
* 112 765
* 17 11035
* 11036 8
* 11036 5
* 11036 1
+ 11038 11039
= 11037 11040
all 11041
spec 74 10346 2276
spec 11042 112 11043
spec 11034 127 11044
subst 11002 11004 9877 11031 11045
refl 10999
law 11047
subst 11001 10993 9877 11046 11048
+ 1 10996
= 10997 11050
= 10995 1
* 10909 112
* 10909 127
+ 11053 11054
* 10916 127
* 10916 446
+ 11056 11057
= 11058 1
+ 9672 11054
+ 9715 11057
= 11061 9753
= 11057 1
* 10908 127
* 1 11064
* 10915 446
* 5 11066
= 11067 59
= 11066 1
* 9669 127
* 5 11070
* 9700 446
* 17 11072
= 11073 70
= 11072 1
* 446 9683
* 590 9704
= 11077 1
* 9677 590
* 9669 1
* 446 6854
= 11080 11081
spec 10587 446 10588
spec 11082 590 11083
* 10783 590
* 10574 597
= 11086 7520
refl 11085
law 11088
subst 11087 10783 9677 10787 11089
= 1 11086
* 10574 1
* 590 10212
= 11092 11093
spec 6918 127 6919
spec 11094 590 11095
subst 11091 11085 11076 11096 11089
subst 11078 11085 11079 11090 11097
subst 11078 11079 9680 11084 11098
* 446 10167
* 590 10592
= 11101 6854
refl 11100
law 11103
subst 11102 10167 9683 10595 11104
* 9700 1
* 590 6853
= 11106 11107
spec 6918 590 6919
spec 11108 127 11109
subst 11075 11100 11076 11105 11110
subst 11075 11076 9680 11099 11111
refl 11071
law 11113
subst 11074 11070 9680 11112 11114
* 10915 1
* 17 11106
= 11116 11117
spec 6896 9669 6897
spec 11118 127 11119
subst 11069 11071 9681 11115 11120
refl 11065
law 11122
subst 11068 11064 9681 11121 11123
* 10916 1
* 5 11116
= 11125 11126
spec 85 10908 10209
spec 11127 127 11128
subst 11063 11065 9682 11124 11129
refl 11060
law 11131
subst 11062 11054 9682 11130 11132
+ 1 11057
= 11058 11134
= 11056 1
* 10908 112
* 1 11137
* 10915 127
* 5 11139
= 11140 59
= 11139 1
* 9669 112
* 5 11143
* 9700 127
* 17 11145
= 11146 70
= 11145 1
* 446 6877
* 590 10371
= 11150 6854
refl 11149
law 11152
subst 11151 6877 9060 10374 11153
spec 11108 112 11109
subst 11148 11149 10148 11154 11155
subst 11148 10148 9670 10182 11156
refl 11144
law 11158
subst 11147 11143 9670 11157 11159
spec 11118 112 11119
subst 11142 11144 9671 11160 11161
refl 11138
law 11163
subst 11141 11137 9671 11162 11164
spec 11127 112 11128
subst 11136 11138 9672 11165 11166
refl 11055
law 11168
subst 11135 11053 9672 11167 11169
subst 11059 11060 10973 11133 11170
* 10916 128
+ 11056 11125
= 11172 11173
* 112 9909
* 17 11175
* 11176 8
* 11176 5
* 11176 1
+ 11178 11179
= 11177 11180
all 11181
spec 74 10909 2276
spec 11182 112 11183
spec 11174 127 11184
subst 11052 11055 10973 11171 11185
refl 10994
law 11187
subst 11051 10992 10973 11186 11188
subst 10998 10999 10974 11049 11189
* 10917 1
+ 11125 10383
= 11191 11192
+ 11176 5
* 11194 1
+ 11179 59
= 11195 11196
all 11197
spec 80 10909 2276
spec 11198 10346 11199
spec 11193 10913 11200
subst 10972 10994 10974 11190 11201
subst 10972 10974 9803 10991 11202
refl 10969
law 11204
subst 10971 10963 9803 11203 11205
+ 1 10966
= 10967 11207
= 10965 1
* 10761 112
+ 11210 10768
* 7516 127
+ 11212 10770
= 11213 1
+ 9668 10768
+ 9712 10770
= 11216 9746
refl 11215
law 11218
subst 11217 10768 9679 10801 11219
= 11213 10805
= 11212 1
* 1 10249
* 6889 127
* 5 11224
= 11225 59
= 11224 1
subst 11227 10243 9667 10248 10250
refl 11223
law 11229
subst 11226 10249 9667 11228 11230
spec 10798 112 10799
subst 11222 11223 9668 11231 11232
refl 11211
law 11234
subst 11221 11210 9668 11233 11235
subst 11214 11215 10944 11220 11236
* 7516 128
+ 11212 10796
= 11238 11239
* 17 9128
* 11241 8
* 11241 5
* 11241 1
+ 11243 11244
= 11242 11245
all 11246
spec 74 10761 2276
spec 11247 112 11248
spec 11240 127 11249
subst 11209 11211 10944 11237 11250
refl 10964
law 11252
subst 11208 10962 10944 11251 11253
subst 10968 10969 10945 11206 11254
* 10918 1
+ 10796 11191
= 11256 11257
+ 11241 5
* 11259 1
+ 11244 59
= 11260 11261
all 11262
spec 80 10761 2276
spec 11263 10910 11264
spec 11258 10913 11265
subst 10943 10964 10945 11255 11266
subst 10943 10945 9726 10961 11267
refl 10940
law 11269
subst 10942 10934 9726 11268 11270
+ 1 10937
= 10938 11272
= 10936 1
+ 10353 10767
+ 10356 6935
= 11276 1
+ 9665 10767
+ 9710 6935
= 11279 9739
refl 11278
law 11281
subst 11280 10767 9676 10807 11282
+ 1 6935
= 11276 11284
refl 11275
law 11286
subst 11285 10353 9665 10398 11287
subst 11277 11278 10923 11283 11288
* 6870 128
+ 10356 10394
= 11290 11291
* 6872 8
* 6872 5
+ 11294 6936
= 11293 11295
all 11296
spec 74 64 2276
spec 11297 112 11298
spec 11292 127 11299
subst 11274 11275 10923 11289 11300
refl 10935
law 11302
subst 11273 10933 10923 11301 11303
subst 10939 10940 10924 11271 11304
* 10919 1
+ 10394 11256
= 11306 11307
spec 10410 10911 10411
spec 11308 10913 11309
subst 10922 10935 10924 11305 11310
subst 10922 10924 9692 10932 11311
* 10912 896
* 10919 1686
= 11314 11306
+ 1 446
= 2172 11316
spec 15 127 2276
spec 11317 112 11318
refl 11313
law 11320
subst 11315 896 10913 11319 11321
* 1 1686
= 8995 11323
= 8994 1
* 10417 10820
* 10419 10417
= 11327 1
+ 10762 10910
+ 10764 1
+ 7516 1
+ 6870 11331
= 11330 11332
+ 10406 1
+ 6872 8
= 11334 11335
all 11336
spec 23 64 2276
spec 11337 10761 11338
spec 11333 10910 11339
* 7540 10820
+ 10821 11341
* 7542 10417
+ 10822 11343
= 11344 1
+ 10762 11341
+ 10764 11343
= 11347 11330
= 11343 1
+ 10346 10909
+ 10349 1
+ 1 10349
= 11351 11352
spec 15 10346 2276
spec 11353 10909 11354
* 7540 10204
+ 10206 11356
* 7542 7540
+ 10423 11358
= 11359 1
+ 10346 11356
+ 10349 11358
= 11362 11351
= 11358 1
* 5 10616
* 5 9700
* 17 11366
= 11367 1
* 64 9669
spec 10396 9669 10397
* 59 9669
* 69 9700
* 1 9700
= 11372 11373
refl 11371
law 11375
subst 11374 59 64 3422 11376
= 1 11372
spec 84 9669 10443
subst 11378 11371 11365 11379 11376
subst 11368 11371 11369 11377 11380
subst 11368 11369 10909 11370 11381
* 590 10204
* 5 11383
* 597 7540
* 17 11385
= 11386 70
= 11385 1
* 1 10574
* 5 10576
= 11390 59
refl 11389
law 11392
subst 11391 10574 9669 10579 11393
* 6880 446
spec 10633 446 10634
* 6854 446
* 6914 590
= 11398 6880
refl 11397
law 11400
subst 11399 6854 6880 10450 11401
= 1 11398
spec 6917 446 10644
subst 11403 11397 11383 11404 11401
subst 11388 11397 11395 11402 11405
subst 11388 11395 11389 11396 11406
subst 11388 11389 10616 11394 11407
refl 11384
law 11409
subst 11387 11383 10616 11408 11410
spec 7545 10204 7546
subst 11364 11384 11365 11411 11412
subst 11364 11365 10909 11382 11413
refl 11361
law 11415
subst 11363 11356 10909 11414 11416
+ 1 11358
= 11359 11418
refl 11357
law 11420
subst 11419 10206 10346 10456 11421
subst 11360 11361 11350 11417 11422
* 7542 8
+ 10423 7543
= 11424 11425
* 11035 8
* 11035 5
* 11035 1
+ 11428 11429
= 11427 11430
all 11431
spec 74 7540 2276
spec 11432 1 11433
spec 11426 10204 11434
subst 11349 11357 11350 11423 11435
subst 11349 11350 10910 11355 11436
refl 11346
law 11438
subst 11348 11341 10910 11437 11439
+ 1 11343
= 11344 11441
refl 11342
law 11443
subst 11442 10821 10762 10860 11444
subst 11345 11346 11329 11440 11445
spec 10468 10820 10474
subst 11328 11342 11329 11446 11447
subst 11328 11329 10912 11340 11448
* 10417 7853
* 10419 977
= 11451 10466
refl 11450
law 11453
subst 11452 7853 10820 10885 11454
* 1 977
= 8994 11456
refl 7854
law 11458
subst 11457 977 10417 10504 11459
subst 11325 11450 11326 11455 11460
subst 11325 11326 10912 11449 11461
refl 7855
law 11463
subst 11324 7854 10912 11462 11464
subst 8996 11313 10914 11322 11465
subst 8996 10914 9692 11312 11466
subst 8996 9692 9003 10907 11467
subst 8996 9003 7856 9664 11468
mp 7857 8993 11469
mp 7852 2276 11470
intro 11471
gen 11472
mp 6807 6808 11473
intro 11474
dne 11475
mp 7820 2276 11476
intro 11477
gen 11478
mp 6807 6808 11479
intro 11480
dne 11481
mp 7786 2276 11482
intro 11483
gen 11484
mp 6807 6808 11485
intro 11486
dne 11487
intro 11488
intro 11489
intro 11490
gen 11491
gen 11492
gen 11493
gen 11494
gen 11495
mp 1724 7761 11496
intro 11497
mp 1215 2276 2276
intro 11499
intro 11500
mp 1217 2276 11501
intro 11502
dne 11503
spec 1110 112 2276
mp 1038 11505 2276
intro 11506
mp 1112 11504 11507
= 3428 112
= 6863 127
* 4164 597
= 11511 446
* 10783 765
= 11513 590
* 10574 798
= 11515 1
= 1 597
= 2706 1126
imp 11518 89
all 11519
imp 11520 89
+ 1131 798
= 17 11522
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 11521 11527
imp 11528 89
imp 11529 89
imp 1122 11530
imp 11531 89
imp 11532 89
imp 258 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
= 3095 2587
imp 11542 89
all 11543
imp 11544 89
+ 2592 898
= 17 11546
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11545 11551
imp 11552 89
imp 11553 89
imp 2584 11554
imp 11555 89
imp 11556 89
imp 258 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
= 740 2587
imp 11566 89
all 11567
imp 11568 89
+ 2592 112
= 17 11570
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 11569 11575
imp 11576 89
imp 11577 89
imp 2584 11578
imp 11579 89
imp 11580 89
imp 258 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
= 597 1
imp 11589 11590
imp 11565 11591
= 740 2727
imp 11593 89
all 11594
imp 11595 89
+ 2732 112
= 17 11597
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
imp 11596 11602
imp 11603 89
imp 11604 89
imp 2724 11605
imp 11606 89
imp 11607 89
imp 258 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 104
imp 3167 11617
all 11618
spec 1441 898 2276
spec 11619 590 11620
spec 11592 17 11621
mp 11541 11622 2276
mp 1151 11623 2276
refl 590
law 11625
subst 11517 590 17 11624 11626
* 10204 798
= 11628 112
= 1 590
= 2564 1163
imp 11631 89
all 11632
imp 11633 89
+ 1168 765
= 17 11635
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
imp 11634 11640
imp 11641 89
imp 11642 89
imp 1159 11643
imp 11644 89
imp 11645 89
imp 258 11646
imp 11647 89
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
= 740 1126
imp 11655 89
all 11656
imp 11657 89
+ 1131 112
= 17 11659
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
imp 11658 11664
imp 11665 89
imp 11666 89
imp 1122 11667
imp 11668 89
imp 11669 89
imp 258 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
= 590 1
imp 11678 11679
imp 11541 11680
imp 11589 104
imp 3053 11682
all 11683
spec 1441 798 2276
spec 11684 446 11685
spec 11681 5 11686
mp 11654 11687 2276
mp 1188 11688 2276
refl 446
law 11690
subst 11630 446 5 11689 11691
* 70 798
= 11693 112
= 1101 1513
imp 11695 89
all 11696
imp 11697 89
+ 1518 597
= 17 11699
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
imp 11698 11704
imp 11705 89
imp 11706 89
imp 1510 11707
imp 11708 89
imp 11709 89
imp 258 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
= 2564 1478
imp 11719 89
all 11720
imp 11721 89
+ 1483 765
= 17 11723
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
imp 11722 11728
imp 11729 89
imp 11730 89
imp 1475 11731
imp 11732 89
imp 11733 89
imp 258 11734
imp 11735 89
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 8897 4163
imp 11742 11743
= 740 1163
imp 11745 89
all 11746
imp 11747 89
+ 1168 112
= 17 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11748 11754
imp 11755 89
imp 11756 89
imp 1159 11757
imp 11758 89
imp 11759 89
imp 258 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 104
imp 1188 11769
all 11770
spec 1441 597 2276
spec 11771 127 11772
spec 11744 1 11773
mp 11718 11774 2276
imp 589 297
all 11776
all 11777
* 380 5
s 11779
= 637 11780
imp 11781 89
all 11782
imp 11783 89
* 1 11780
+ 11785 127
= 17 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 11784 11791
imp 11792 89
imp 11793 89
imp 11778 11794
imp 11795 89
imp 11796 89
imp 258 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
+ 798 597
= 1113 11806
+ 1 127
+ 1 765
= 11808 11809
= 127 765
imp 11810 11811
= 11316 13
= 446 5
imp 11813 11814
all 11815
spec 46 112 2276
spec 11816 597 11817
spec 11812 798 11818
+ 898 127
= 11820 1
+ 898 765
= 1 11822
refl 11806
law 11824
subst 11823 11806 898 2276 11825
subst 11821 898 11806 11826 2276
mp 11807 11819 11827
subst 11805 112 597 11828 2276
mp 3396 11775 11829
subst 3409 127 1 11830 3411
subst 11694 1 127 11831 2276
subst 11629 5 446 11692 11832
subst 11516 17 590 11627 11833
intro 11834
mp 1190 2276 2276
intro 11836
intro 11837
mp 1192 2276 11838
intro 11839
dne 11840
mp 1190 11835 11841
intro 11842
mp 1003 2276 2276
intro 11844
intro 11845
mp 1192 2276 11846
intro 11847
dne 11848
mp 1003 11843 11849
intro 11850
mp 1193 2276 2276
intro 11852
intro 11853
mp 1195 2276 11854
intro 11855
dne 11856
mp 1193 11851 11857
intro 11858
mp 1188 2276 2276
intro 11860
intro 11861
mp 1195 2276 11862
intro 11863
dne 11864
mp 1188 11859 11865
intro 11866
mp 1196 2276 2276
intro 11868
intro 11869
mp 1198 2276 11870
intro 11871
dne 11872
mp 1196 11867 11873
intro 11874
mp 1151 2276 2276
intro 11876
intro 11877
mp 1198 2276 11878
intro 11879
dne 11880
mp 1151 11875 11881
intro 11882
mp 1199 2276 2276
intro 11884
intro 11885
mp 1201 2276 11886
intro 11887
dne 11888
mp 1199 11883 11889
intro 11890
mp 1114 2276 2276
intro 11892
intro 11893
mp 1201 2276 11894
intro 11895
dne 11896
mp 1114 11891 11897
intro 11898
mp 1202 11899 2276
mp 11514 2276 11900
intro 11901
gen 11902
mp 1204 2276 11903
intro 11904
dne 11905
mp 11512 2276 11906
intro 11907
gen 11908
mp 1207 2276 11909
intro 11910
dne 11911
mp 11510 2276 11912
intro 11913
gen 11914
mp 1210 2276 11915
intro 11916
dne 11917
mp 11509 2276 11918
intro 11919
gen 11920
mp 1213 11508 11921
intro 11922
dne 11923
intro 11924
intro 11925
intro 11926
intro 11927
intro 11928
gen 11929
gen 11930
gen 11931
gen 11932
gen 11933
gen 11934
gen 11935
mp 1454 11498 11936
intro 11937
= 637 7670
imp 11939 89
all 11940
imp 11941 89
+ 7675 127
= 17 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11942 11948
imp 11949 89
imp 11950 89
imp 7668 11951
imp 11952 89
imp 11953 89
imp 258 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 7695 104
imp 11962 11963
all 11964
all 11965
imp 1441 11966
all 11967
imp 1341 104
imp 1286 11969
all 11970
all 11971
ind 1441
spec 1343 5 2276
mp 1286 11974 2276
subst 3966 51 1 7656 11975
intro 11976
intro 11977
gen 11978
gen 11979
mp 11972 11973 11980
= 17 385
imp 11982 89
imp 1003 11983
imp 11984 89
imp 11985 89
all 11986
= 169 907
imp 11988 89
all 11989
imp 11990 89
imp 11991 297
all 11992
all 11993
* 4838 5
s 11995
= 740 11996
imp 11997 89
all 11998
imp 11999 89
* 1 11996
+ 12001 112
= 17 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12000 12007
imp 12008 89
imp 12009 89
imp 11994 12010
imp 12011 89
imp 12012 89
imp 258 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
imp 12018 89
all 12019
imp 12020 89
= 5 646
imp 12022 89
imp 2946 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12021 12028
spec 1412 17 2276
spec 12029 5 12030
mp 11962 12031 2276
= 17 646
imp 12033 89
imp 2946 12034
imp 12035 89
imp 12036 89
all 12037
= 637 11996
imp 12039 89
all 12040
imp 12041 89
+ 12001 127
= 17 12043
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 12042 12048
imp 12049 89
imp 12050 89
imp 11994 12051
imp 12052 89
imp 12053 89
imp 258 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
= 169 1047
imp 12063 89
all 12064
imp 12065 89
imp 12066 297
all 12067
all 12068
* 5197 5
s 12070
= 740 12071
imp 12072 89
all 12073
imp 12074 89
* 1 12071
+ 12076 112
= 17 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12075 12082
imp 12083 89
imp 12084 89
imp 12069 12085
imp 12086 89
imp 12087 89
imp 258 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
= 5 7853
imp 12097 89
imp 3576 12098
imp 12099 89
imp 12100 89
all 12101
imp 12102 89
imp 12096 12103
spec 1412 112 2276
spec 12104 5 12105
mp 12062 12106 2276
= 9013 1
mp 12033 2276 2276
intro 12109
intro 12110
mp 12035 2276 12111
intro 12112
dne 12113
subst 3402 17 646 12114 3404
= 9013 7853
imp 3576 3966
imp 934 12117
imp 3641 104
imp 1820 12119
all 12120
spec 12121 5 2276
spec 12118 1 12122
= 112 643
imp 12124 89
imp 969 12125
mp 969 2276 2276
intro 12127
intro 12128
mp 12126 2276 12129
intro 12130
dne 12131
mp 969 12123 12132
mp 2946 2276 2276
intro 12134
intro 12135
mp 12035 2276 12136
intro 12137
dne 12138
mp 2946 12133 12139
refl 643
law 12141
subst 12116 5 1 12140 12142
subst 12108 646 17 12115 12143
mp 12124 2276 2276
intro 12145
intro 12146
mp 12126 2276 12147
intro 12148
dne 12149
subst 6862 643 17 12144 12150
mp 5548 2276 12151
intro 12152
gen 12153
mp 12038 12107 12154
intro 12155
dne 12156
mp 37 2276 12157
intro 12158
gen 12159
mp 11987 12032 12160
intro 12161
dne 12162
intro 12163
intro 12164
gen 12165
gen 12166
intro 12167
gen 12168
mp 11968 11981 12169
mp 1442 11938 12170
intro 12171
imp 11987 89
= 112 646
imp 12174 89
imp 2946 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
s 9013
= 7 12181
imp 12182 89
all 12183
imp 12184 89
* 1 12181
+ 12186 5
= 112 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12185 12192
imp 12193 89
imp 12194 89
all 12195
= 446 270
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
imp 268 12201
imp 12202 89
imp 12203 89
all 12204
imp 12205 89
all 12206
spec 417 5 2276
spec 12207 1 12208
spec 415 112 12209
= 127 7853
imp 12211 89
imp 3576 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
spec 12215 1 2276
= 127 251
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 249 12223
imp 12224 89
= 590 270
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 268 12230
imp 12231 89
= 590 289
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 287 12237
imp 12238 89
imp 12232 12239
imp 973 12240
all 12241
all 12242
= 169 978
imp 12244 89
all 12245
imp 12246 89
+ 983 17
= 127 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12247 12253
imp 12254 89
imp 12255 89
imp 12243 12256
imp 12257 89
imp 12258 89
imp 12225 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
spec 2944 17 2276
s 2845
= 243 12266
imp 12267 89
all 12268
imp 12269 89
* 1 12266
+ 12271 51
= 112 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12270 12277
imp 12278 89
* 281 127
s 12280
= 280 12281
imp 12282 89
all 12283
imp 12284 89
* 1 12281
+ 12286 278
= 446 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
imp 822 12294
imp 1372 12295
all 12296
all 12297
imp 12298 12195
imp 12299 89
imp 12300 89
imp 12279 12301
imp 12302 89
spec 12262 5 2276
mp 12279 2276 2276
= 7 462
imp 12306 89
all 12307
imp 12308 89
* 1 462
+ 12310 5
= 590 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 12309 12316
imp 12317 89
+ 11780 1
* 4502 446
s 12320
= 12319 12321
imp 12322 89
all 12323
imp 12324 89
* 1 12321
+ 12326 11779
= 590 12327
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 12325 12332
imp 12333 89
imp 12318 12334
imp 5343 12335
* 281 590
s 12337
= 280 12338
imp 12339 89
all 12340
imp 12341 89
* 1 12338
+ 12343 278
= 597 12344
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 12342 12349
imp 12350 89
imp 606 12351
imp 12066 12352
all 12353
spec 12354 5 2276
spec 12336 1 12355
= 2570 942
imp 12357 89
all 12358
imp 12359 89
= 3023 5
imp 12361 89
all 12362
imp 12363 89
imp 12364 2280
imp 5310 12365
imp 108 5556
imp 4736 12367
all 12368
spec 125 6 2276
spec 12369 590 12370
spec 12366 848 12371
mp 1372 12372 2276
spec 102 590 2276
mp 12360 12373 12374
mp 7665 12356 12375
mp 822 12376 2276
intro 12377
intro 12378
gen 12379
gen 12380
mp 12298 2276 12381
mp 12194 12382 2276
intro 12383
mp 12300 12305 12384
intro 12385
mp 12303 12304 12386
intro 12387
mp 12264 12265 12388
intro 12389
mp 2946 2276 12390
+ 1377 1
* 1643 17
s 12393
= 12392 12394
imp 12395 89
all 12396
imp 12397 89
* 1 12394
+ 12399 1376
= 112 12400
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
imp 12398 12405
imp 12406 89
= 637 12394
imp 12408 89
all 12409
imp 12410 89
+ 12399 127
= 112 12412
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
imp 12411 12417
imp 12418 89
* 4838 112
s 12420
= 906 12421
imp 12422 89
all 12423
imp 12424 89
* 1 12421
+ 12426 446
= 127 12427
imp 12428 89
all 12429
imp 12430 89
imp 12431 89
imp 12425 12432
imp 12433 89
= 7 12421
imp 12435 89
all 12436
imp 12437 89
+ 12426 5
= 127 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12438 12444
imp 12445 89
imp 12446 6862
imp 12434 12447
* 5197 127
s 12449
= 169 12450
imp 12451 89
all 12452
imp 12453 89
* 1 12450
+ 12455 17
= 446 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 12454 12461
imp 12462 89
= 7 12450
imp 12464 89
all 12465
imp 12466 89
+ 12455 5
= 446 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12467 12473
imp 12474 89
imp 12475 104
imp 12463 12476
all 12477
= 169 462
imp 12479 89
all 12480
imp 12481 89
+ 12310 17
= 590 12483
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
imp 12482 12488
imp 12489 89
imp 12318 104
imp 12490 12491
all 12492
all 12493
= 597 540
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 538 12499
imp 12500 89
= 597 692
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 691 12506
imp 12507 89
imp 12508 104
imp 12501 12509
all 12510
all 12511
all 12512
spec 705 17 2276
spec 12513 5 12514
spec 12494 636 12515
spec 12478 112 12516
spec 12448 646 12517
mp 12419 12518 2276
= 906 638
imp 12520 89
all 12521
imp 12522 89
= 2166 848
imp 12524 89
all 12525
imp 12526 89
s 9016
= 7 12528
imp 12529 89
all 12530
imp 12531 89
* 1 12528
+ 12533 5
= 127 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
+ 978 1
= 12542 12421
imp 12543 89
all 12544
imp 12545 89
+ 12426 977
= 127 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12546 12552
imp 12553 89
imp 12541 12554
imp 12527 12555
imp 7665 12295
all 12557
spec 12558 127 2276
spec 12556 1 12559
spec 92 636 2276
mp 12523 12560 12561
mp 12194 12562 2276
mp 12407 12519 12563
mp 12174 12391 12564
intro 12565
mp 12177 12218 12566
intro 12567
mp 12217 2276 12568
intro 12569
gen 12570
mp 12196 12210 12571
intro 12572
dne 12573
intro 12574
mp 1356 2276 2276
intro 12576
intro 12577
mp 1358 2276 12578
intro 12579
dne 12580
mp 1356 12575 12581
intro 12582
mp 855 2276 2276
intro 12584
intro 12585
mp 1358 2276 12586
intro 12587
dne 12588
mp 855 12583 12589
intro 12590
mp 1359 2276 2276
intro 12592
intro 12593
mp 1361 2276 12594
intro 12595
dne 12596
mp 1359 12591 12597
intro 12598
mp 258 2276 2276
intro 12600
intro 12601
mp 1361 2276 12602
intro 12603
dne 12604
mp 258 12599 12605
intro 12606
mp 1362 12607 2276
mp 12180 2276 12608
intro 12609
gen 12610
mp 1364 2276 12611
intro 12612
dne 12613
mp 12173 2276 12614
intro 12615
gen 12616
mp 1367 2276 12617
intro 12618
dne 12619
intro 12620
gen 12621
gen 12622
mp 1413 12172 12623
intro 12624
= 5 51
= 17 51
= 637 12266
imp 12628 89
all 12629
imp 12630 89
+ 12271 127
= 112 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12631 12637
imp 12638 89
= 7 12266
imp 12640 89
all 12641
imp 12642 89
+ 12271 5
= 112 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 12643 12649
imp 12650 89
imp 12651 2850
imp 12639 12652
s 2812
= 169 12654
imp 12655 89
all 12656
imp 12657 89
* 1 12654
+ 12659 17
= 127 12660
imp 12661 89
all 12662
imp 12663 89
imp 12664 89
imp 12658 12665
imp 12666 89
= 7 12654
imp 12668 89
all 12669
imp 12670 89
+ 12659 5
= 127 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12671 12677
imp 12678 89
imp 12679 104
imp 12667 12680
all 12681
= 590 540
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 538 12687
imp 12688 89
= 590 692
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 691 12694
imp 12695 89
imp 12696 104
imp 12689 12697
all 12698
all 12699
all 12700
spec 705 5 2276
spec 12701 1 12702
spec 703 0 12703
spec 12682 17 12704
spec 12653 51 12705
mp 1329 12706 2276
mp 258 12707 2276
intro 12708
mp 1329 2276 2276
intro 12710
intro 12711
mp 1331 2276 12712
intro 12713
dne 12714
mp 1329 12709 12715
intro 12716
mp 300 2276 2276
intro 12718
intro 12719
mp 1331 2276 12720
intro 12721
dne 12722
mp 300 12717 12723
intro 12724
mp 1332 2276 2276
intro 12726
intro 12727
mp 1334 2276 12728
intro 12729
dne 12730
mp 1332 12725 12731
intro 12732
mp 1334 2276 12602
intro 12734
dne 12735
mp 258 12733 12736
intro 12737
mp 1335 12738 2276
mp 12627 2276 12739
intro 12740
gen 12741
mp 1337 2276 12742
intro 12743
dne 12744
mp 12626 2276 12745
intro 12746
gen 12747
mp 1340 2276 12748
intro 12749
dne 12750
intro 12751
gen 12752
mp 1344 12625 12753
intro 12754
imp 262 1235
= 2 17
imp 12757 89
all 12758
imp 12759 89
= 1237 446
imp 934 1295
imp 12762 89
imp 12763 89
imp 12761 12764
imp 12765 89
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12760 12778
imp 12779 89
imp 12756 12780
imp 12781 89
* 55 51
= 12783 1
+ 0 5
= 12785 5
+ 0 17
= 12787 17
= 12783 5
= 740 0
imp 12790 89
all 12791
imp 12792 89
imp 12793 1235
= 2 112
imp 12795 89
all 12796
imp 12797 89
= 1237 590
imp 1074 1295
imp 12800 89
imp 12801 89
imp 12799 12802
imp 12803 89
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
all 12814
imp 12815 89
imp 12798 12816
imp 12817 89
imp 12794 12818
imp 12819 89
imp 12789 12820
imp 1402 12821
imp 312 12822
imp 1437 12823
imp 12788 12824
= 1237 112
= 637 0
imp 12827 89
all 12828
imp 12829 89
imp 12830 1235
= 2 127
imp 12832 89
all 12833
imp 12834 89
= 1237 597
imp 1796 1295
imp 12837 89
imp 12838 89
imp 12836 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
all 12851
imp 12852 89
imp 12835 12853
imp 12854 89
imp 12831 12855
imp 12856 89
imp 1288 12857
imp 1003 12858
imp 1286 12859
imp 4452 12860
imp 12826 12861
all 12862
+ 0 127
= 12864 127
= 906 0
imp 12866 89
all 12867
imp 12868 89
imp 12869 1235
= 1237 765
imp 1503 1295
imp 12872 89
imp 12873 89
imp 12871 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
all 12886
imp 12887 89
imp 3364 12888
imp 12889 89
imp 12870 12890
imp 12891 89
imp 1288 12892
imp 2946 12893
imp 1286 12894
imp 1262 12895
imp 12865 12896
all 12897
all 12898
= 2166 0
imp 12900 89
all 12901
imp 12902 89
imp 12903 1235
= 2 590
imp 12905 89
all 12906
imp 12907 89
= 1237 798
imp 2202 1295
imp 12910 89
imp 12911 89
imp 12909 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
all 12921
imp 12922 89
imp 12923 89
all 12924
imp 12925 89
imp 12908 12926
imp 12927 89
imp 12904 12928
imp 12929 89
imp 1288 12930
imp 1003 12931
imp 1286 12932
imp 934 12933
imp 12761 12934
all 12935
all 12936
all 12937
= 1101 0
imp 12939 89
all 12940
imp 12941 89
imp 12942 1106
= 2 597
imp 12944 89
all 12945
imp 12946 89
= 1237 898
imp 1286 1194
imp 12949 89
imp 12950 89
imp 1151 12951
imp 12952 89
imp 12953 89
imp 12948 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12947 12968
imp 12969 89
imp 12943 12970
imp 12971 89
imp 1100 12972
imp 1003 12973
imp 1286 12974
imp 1074 12975
imp 12799 12976
all 12977
all 12978
all 12979
all 12980
spec 6773 0 6774
spec 12981 51 12982
spec 12938 5 12983
spec 12899 1 12984
spec 12863 51 12985
spec 12825 1 12986
spec 3 5 2276
mp 12786 12987 12988
mp 847 12989 2276
mp 312 12990 2276
mp 847 12991 2276
* 244 51
= 12993 1
= 12993 52
refl 12783
law 12996
subst 12995 55 1 10874 12997
subst 12994 52 1 6790 12998
mp 12784 12992 12999
mp 12782 2276 13000
intro 13001
gen 13002
mp 891 4408 13003
intro 13004
dne 13005
gen 13006
mp 1317 12755 13007
intro 13008
spec 181 590 2276
= 2570 5
imp 13011 89
all 13012
imp 13013 89
= 2564 5
imp 13015 89
all 13016
imp 13017 89
imp 13014 13018
imp 2568 13019
= 2706 17
imp 13021 89
all 13022
imp 13023 89
= 2706 5
imp 13025 89
all 13026
imp 13027 89
imp 108 13028
imp 13024 13029
all 13030
spec 125 848 2276
spec 13031 446 13032
spec 13020 590 13033
mp 1105 13034 2276
mp 1112 13035 11507
mp 6693 13010 13036
intro 13037
dne 13038
intro 13039
mp 1107 2276 13040
imp 3641 5625
imp 13042 89
imp 13043 89
imp 2226 13044
imp 13045 89
imp 13046 89
imp 2202 13047
imp 13048 89
imp 13049 89
imp 3617 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
spec 1212 112 2276
imp 3577 89
imp 3576 13063
imp 13064 89
imp 13065 89
imp 1538 13066
imp 13067 89
imp 13068 89
imp 3552 13069
imp 13070 89
imp 13071 89
imp 3528 13072
imp 13073 89
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
spec 13059 17 2276
imp 3489 89
imp 2946 13082
imp 13083 89
imp 13084 89
imp 1074 13085
imp 13086 89
imp 13087 89
imp 3487 13088
imp 13089 89
imp 13090 89
imp 3463 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
spec 13078 5 2276
spec 13094 1 2276
mp 1038 2276 2276
mp 1074 2276 2276
mp 1100 11844 2276
intro 13101
mp 1617 4377 13102
intro 13103
mp 1734 13100 13104
intro 13105
mp 1737 13099 13106
intro 13107
mp 1740 13098 13108
intro 13109
mp 13096 13097 13110
intro 13111
mp 13080 13081 13112
intro 13113
mp 13061 13062 13114
intro 13115
intro 13116
mp 1215 13041 13117
intro 13118
intro 13119
intro 13120
intro 13121
intro 13122
intro 13123
gen 13124
gen 13125
gen 13126
gen 13127
gen 13128
gen 13129
gen 13130
mp 1230 13009 13131
intro 13132
intro 3927
mp 895 2276 13134
spec 181 5 2276
imp 108 2280
imp 1731 13137
spec 12369 1 12370
spec 13138 5 13139
mp 186 13140 2276
mp 204 13141 2276
mp 6538 13136 13142
intro 13143
dne 13144
intro 13145
mp 1030 13135 13146
intro 13147
intro 13148
gen 13149
gen 13150
mp 1036 13133 13151
intro 13152
imp 1368 89
all 13154
imp 13155 89
imp 892 13156
all 13157
imp 1341 89
all 13159
imp 13160 89
ind 892
spec 13159 51 2276
mp 312 13163 2276
intro 13164
mp 13161 13162 13165
imp 7695 89
all 13167
imp 13168 89
spec 13167 58 2276
* 638 112
s 13171
+ 13172 1
= 13173 7670
imp 13174 89
all 13175
imp 13176 89
+ 7675 13171
= 17 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13177 13183
imp 13184 89
imp 13185 89
imp 7668 13186
imp 13187 89
imp 13188 89
imp 258 13189
imp 13190 89
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
all 13195
imp 13196 89
imp 1402 13197
spec 888 5 2276
spec 13198 1 13199
mp 847 13200 2276
mp 886 13170 13201
intro 13202
mp 13169 2276 13203
intro 13204
gen 13205
mp 891 2276 13206
intro 13207
dne 13208
intro 13209
gen 13210
mp 13158 13166 13211
mp 893 13153 13212
intro 13213
* 638 127
s 13215
+ 13216 1
= 13217 7670
imp 13218 89
all 13219
imp 13220 89
+ 7675 13215
= 17 13222
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 13221 13227
imp 13228 89
imp 13229 89
imp 7668 13230
imp 13231 89
imp 13232 89
imp 258 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
* 848 446
s 13242
+ 13243 1
= 13244 11996
imp 13245 89
all 13246
imp 13247 89
+ 12001 13242
= 17 13249
imp 13250 89
all 13251
imp 13252 89
imp 13253 89
imp 13248 13254
imp 13255 89
imp 13256 89
imp 11994 13257
imp 13258 89
imp 13259 89
imp 258 13260
imp 13261 89
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
= 7 459
imp 13269 89
all 13270
imp 13271 89
* 1 459
+ 13273 5
= 590 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13272 13279
imp 13280 89
imp 13281 277
imp 11991 13282
all 13283
all 13284
imp 13285 89
imp 13256 13286
imp 13287 89
imp 13288 89
all 13289
imp 13290 89
imp 13291 89
all 13292
imp 606 277
imp 12066 13294
all 13295
all 13296
imp 13297 89
imp 12084 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
* 380 17
= 798 767
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 764 13312
imp 13313 89
imp 13314 277
imp 758 13315
all 13316
all 13317
imp 13318 89
imp 754 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
all 13327
all 13328
spec 790 5 2276
spec 13329 1 13330
spec 788 380 13331
spec 13306 13307 13332
* 942 590
s 13334
+ 13335 1
= 13336 12071
imp 13337 89
all 13338
imp 13339 89
+ 12076 13334
= 17 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
imp 13340 13346
imp 13347 89
imp 13348 89
imp 12069 13349
imp 13350 89
imp 13351 89
imp 258 13352
imp 13353 89
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
* 907 597
s 13361
+ 13362 1
= 13363 5453
imp 13364 89
all 13365
imp 13366 89
+ 5458 13361
= 17 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
imp 13375 89
imp 5451 13376
imp 13377 89
imp 13378 89
imp 258 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
= 112 251
imp 13388 89
all 13389
imp 13390 89
imp 13391 89
imp 249 13392
imp 13393 89
= 446 289
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 287 13399
imp 13400 89
imp 12203 13401
imp 12066 13402
all 13403
all 13404
= 112 13341
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
imp 13340 13410
imp 13411 89
imp 13412 89
imp 13405 13413
imp 13414 89
imp 13415 89
imp 13394 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
spec 13385 5 2276
spec 13419 1 2276
= 243 12654
imp 13424 89
all 13425
imp 13426 89
+ 12659 51
= 127 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
= 313 848
imp 13436 89
all 13437
imp 13438 89
= 313 942
imp 13440 89
all 13441
imp 13442 89
s 2822
= 7 13444
imp 13445 89
all 13446
imp 13447 89
* 1 13444
+ 13449 5
= 446 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13448 13455
imp 13456 89
imp 13457 12651
imp 13443 13458
spec 13284 0 2276
spec 13459 51 13460
spec 317 446 2276
mp 13439 13461 13462
mp 13435 13463 2276
mp 258 2276 13464
= 5 597
imp 13466 89
* 281 446
s 13468
= 280 13469
imp 13470 89
all 13471
imp 13472 89
* 1 13469
+ 13474 278
= 590 13475
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 13473 13480
imp 13481 89
= 5434 907
imp 13483 89
all 13484
imp 13485 89
= 4503 1047
imp 13487 89
all 13488
imp 13489 89
* 4502 590
s 13491
= 7 13492
imp 13493 89
all 13494
imp 13495 89
* 1 13492
+ 13497 5
= 597 13498
imp 13499 89
all 13500
imp 13501 89
imp 13502 89
imp 13496 13503
imp 13504 89
* 4502 127
s 13506
= 7 13507
imp 13508 89
all 13509
imp 13510 89
* 1 13507
+ 13512 5
= 446 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 13511 13518
imp 13519 89
imp 13505 13520
imp 13490 13521
imp 774 13281
imp 5448 13523
all 13524
spec 13525 6 2276
spec 13522 58 13526
= 4503 6
imp 13528 89
all 13529
imp 13530 89
imp 2280 13531
spec 175 6 2276
spec 13532 597 13533
mp 973 13534 2276
mp 13486 13527 13535
= 740 798
imp 13537 89
all 13538
imp 13539 89
* 380 590
s 13541
= 7 13542
imp 13543 89
all 13544
imp 13545 89
* 1 13542
+ 13547 5
= 597 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13546 13553
imp 13554 89
= 12319 13492
imp 13556 89
all 13557
imp 13558 89
+ 13497 11779
= 597 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13559 13565
imp 13566 89
imp 13555 13567
imp 13540 13568
* 281 597
s 13570
= 280 13571
imp 13572 89
all 13573
imp 13574 89
* 1 13571
+ 13576 278
= 765 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13575 13582
imp 13583 89
imp 774 13584
imp 902 13585
all 13586
spec 13587 5 2276
spec 13569 1 13588
mp 973 13589 2276
all 13525
imp 1917 808
all 13592
all 13593
= 740 1047
imp 13595 89
all 13596
imp 13597 89
imp 699 13555
imp 13598 13599
imp 13594 13600
* 168 798
s 13602
= 7 13603
imp 13604 89
all 13605
imp 13606 89
* 1 13603
+ 13608 5
= 898 13609
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 13607 13614
imp 13615 89
imp 13616 774
imp 1583 13617
all 13618
all 13619
imp 13281 774
imp 5448 13621
imp 13620 13622
all 13623
* 168 898
s 13625
= 7 13626
imp 13627 89
all 13628
imp 13629 89
* 1 13626
+ 13631 5
= 1039 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13630 13637
imp 13638 89
imp 13639 807
imp 589 13640
all 13641
all 13642
imp 606 807
imp 815 13644
imp 13643 13645
all 13646
all 13647
* 168 1039
s 13649
= 7 13650
imp 13651 89
all 13652
imp 13653 89
* 1 13650
+ 13655 5
= 1160 13656
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 13654 13661
imp 13662 89
= 898 599
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
imp 596 13668
imp 13669 89
imp 13663 13670
imp 589 13671
all 13672
all 13673
= 765 718
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 716 13679
imp 13680 89
imp 13681 13616
imp 815 13682
imp 13674 13683
all 13684
all 13685
all 13686
* 168 1160
s 13688
= 7 13689
imp 13690 89
all 13691
imp 13692 89
* 1 13689
+ 13694 5
= 1123 13695
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 13693 13700
imp 13701 89
imp 13702 606
imp 589 13703
all 13704
all 13705
imp 822 13639
imp 815 13707
imp 13706 13708
all 13709
all 13710
all 13711
all 13712
= 1152 800
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 797 13718
imp 13719 89
imp 13720 606
imp 589 13721
all 13722
all 13723
= 1160 599
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 596 13729
imp 13730 89
imp 822 13731
imp 815 13732
imp 13724 13733
all 13734
all 13735
all 13736
all 13737
all 13738
spec 831 446 2276
spec 13739 127 13740
spec 13713 112 13741
spec 13687 17 13742
spec 13648 942 13743
spec 13624 5 13744
spec 13601 1 13745
mp 13591 13746 2276
mp 11991 13747 2276
mp 277 13748 2276
mp 13281 13590 13749
mp 13482 13536 13750
intro 13751
= 25 765
imp 13753 89
all 13754
imp 13755 89
imp 3966 89
imp 13757 2280
imp 121 13758
spec 210 5 2276
spec 13759 597 13760
= 740 6
imp 13762 89
all 13763
imp 13764 89
imp 13765 121
spec 349 5 2276
spec 13766 597 13767
mp 11991 13768 2276
mp 13756 13761 13769
mp 13467 13770 2276
mp 973 13752 13771
mp 296 2276 13772
intro 13773
* 6 17
s 13775
+ 13776 1
s 6
* 13778 127
s 13779
= 13777 13780
imp 13781 89
all 13782
imp 13783 89
* 1 13780
+ 13785 13775
= 446 13786
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 13784 13791
imp 13792 89
subst 2960 5 597 2276 3333
+ 1049 1
* 1921 127
s 13796
= 13795 13797
imp 13798 89
all 13799
imp 13800 89
* 1 13797
+ 13802 1048
= 446 13803
imp 13804 89
all 13805
imp 13806 89
imp 13807 89
imp 13801 13808
imp 13809 89
= 7 7859
imp 13811 89
all 13812
imp 13813 89
* 1 7859
+ 13815 5
= 127 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13814 13821
imp 13822 89
= 1101 7859
imp 13824 89
all 13825
imp 13826 89
+ 13815 597
= 127 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 13827 13833
imp 13834 89
= 2564 7886
imp 13836 89
all 13837
imp 13838 89
* 1 7886
+ 13840 765
= 446 13841
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 13839 13846
imp 13847 89
= 7 7886
imp 13849 89
all 13850
imp 13851 89
+ 13840 5
= 446 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13852 13858
imp 13859 89
imp 13860 11590
imp 13848 13861
= 169 7913
imp 13863 89
all 13864
imp 13865 89
* 1 7913
+ 13867 17
= 590 13868
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
imp 13866 13873
imp 13874 89
= 7 7913
imp 13876 89
all 13877
imp 13878 89
+ 13867 5
= 590 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
imp 13887 104
imp 13875 13888
all 13889
= 169 13542
imp 13891 89
all 13892
imp 13893 89
+ 13547 17
= 597 13895
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 13894 13900
imp 13901 89
imp 13555 104
imp 13902 13903
all 13904
all 13905
= 765 540
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 538 13911
imp 13912 89
= 765 692
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 691 13918
imp 13919 89
imp 13920 104
imp 13913 13921
all 13922
all 13923
all 13924
spec 705 112 2276
spec 13925 17 13926
spec 13906 597 13927
spec 13890 590 13928
spec 13862 1 13929
* 907 446
s 13931
= 1101 13932
imp 13933 89
all 13934
imp 13935 89
* 1 13932
+ 13937 597
= 590 13938
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 13936 13943
imp 13944 89
= 2564 907
imp 13946 89
all 13947
imp 13948 89
= 2706 1047
imp 13950 89
all 13951
imp 13952 89
* 1047 590
s 13954
= 7 13955
imp 13956 89
all 13957
imp 13958 89
* 1 13955
+ 13960 5
= 597 13961
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
imp 13959 13966
imp 13967 89
imp 13968 13860
imp 13953 13969
spec 13525 597 2276
spec 13970 590 13971
spec 92 942 2276
mp 13949 13972 13973
mp 13945 13974 2276
mp 13835 13930 13975
= 169 503
imp 13977 89
all 13978
imp 13979 89
* 1 503
+ 13981 17
= 446 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13980 13987
imp 13988 89
subst 13989 5 597 2276 2276
mp 13823 13976 13990
subst 13810 590 1 13991 2276
subst 13793 597 5 13794 13992
mp 296 2276 13993
intro 13994
mp 13467 13774 13995
intro 13996
dne 13997
intro 13998
intro 13999
gen 14000
gen 14001
mp 11994 2276 14002
mp 13256 14003 2276
intro 14004
mp 13259 13465 14005
intro 14006
mp 13262 13423 14007
intro 14008
mp 13421 13422 14009
intro 14010
intro 14011
mp 13285 2276 2276
intro 14013
intro 14014
mp 13287 2276 14015
intro 14016
dne 14017
mp 13285 14012 14018
intro 14019
mp 13256 2276 2276
intro 14021
intro 14022
mp 13287 2276 14023
intro 14024
dne 14025
mp 13256 14020 14026
intro 14027
mp 13288 14028 2276
mp 13387 2276 14029
intro 14030
gen 14031
mp 13290 2276 14032
intro 14033
dne 14034
mp 13360 2276 14035
intro 14036
gen 14037
mp 13293 13333 14038
intro 14039
dne 14040
intro 14041
mp 754 2276 2276
intro 14043
intro 14044
mp 837 2276 14045
intro 14046
dne 14047
mp 754 14042 14048
intro 14049
mp 835 2276 2276
intro 14051
intro 14052
mp 837 2276 14053
intro 14054
dne 14055
mp 835 14050 14056
intro 14057
mp 838 2276 2276
intro 14059
intro 14060
mp 840 2276 14061
intro 14062
dne 14063
mp 838 14058 14064
intro 14065
mp 840 2276 12602
intro 14067
dne 14068
mp 258 14066 14069
intro 14070
mp 841 14071 2276
mp 13268 2276 14072
intro 14073
gen 14074
mp 843 2276 14075
intro 14076
dne 14077
mp 13241 2276 14078
intro 14079
gen 14080
mp 846 2276 14081
intro 14082
dne 14083
intro 14084
gen 14085
gen 14086
mp 889 13214 14087
intro 14088
* 380 597
s 14090
= 7 14091
imp 14092 89
all 14093
imp 14094 89
* 1 14091
+ 14096 5
= 765 14097
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14095 14102
imp 14103 89
imp 14104 89
all 14105
imp 807 89
all 14107
imp 14108 89
= 898 270
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 268 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
all 14119
spec 417 590 2276
spec 14120 446 14121
spec 14109 5 14122
= 169 14091
imp 14124 89
all 14125
imp 14126 89
+ 14096 17
= 765 14128
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 14127 14133
imp 14134 89
* 636 765
s 14136
= 7 14137
imp 14138 89
all 14139
imp 14140 89
* 1 14137
+ 14142 5
= 798 14143
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
imp 14141 14148
imp 14149 89
* 636 590
s 14151
= 169 14152
imp 14153 89
all 14154
imp 14155 89
* 1 14152
+ 14157 17
= 597 14158
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 14156 14163
imp 14164 89
= 7 14152
imp 14166 89
all 14167
imp 14168 89
+ 14157 5
= 597 14170
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 14169 14175
imp 14176 89
imp 14177 104
imp 14165 14178
* 638 597
s 14180
= 169 14181
imp 14182 89
all 14183
imp 14184 89
* 1 14181
+ 14186 17
= 765 14187
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
imp 14185 14192
imp 14193 89
= 7 14181
imp 14195 89
all 14196
imp 14197 89
+ 14186 5
= 765 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14198 14204
imp 14205 89
imp 14206 104
imp 14194 14207
all 14208
* 380 765
s 14210
= 169 14211
imp 14212 89
all 14213
imp 14214 89
* 1 14211
+ 14216 17
= 798 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14215 14222
imp 14223 89
= 7 14211
imp 14225 89
all 14226
imp 14227 89
+ 14216 5
= 798 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14228 14234
imp 14235 89
imp 14236 104
imp 14224 14237
all 14238
all 14239
= 898 540
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 538 14245
imp 14246 89
= 898 692
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 691 14252
imp 14253 89
imp 14254 104
imp 14247 14255
all 14256
all 14257
all 14258
spec 705 446 2276
spec 14259 127 14260
spec 14240 17 14261
spec 14209 1 14262
spec 14179 5 14263
imp 14150 14177
imp 1577 14265
imp 758 13617
all 14267
spec 14268 17 2276
spec 14266 1 14269
mp 1911 14270 2276
mp 14104 14271 2276
mp 12318 14264 14272
mp 12490 14273 2276
subst 14150 1 5 14274 2276
mp 14135 2276 14275
intro 14276
gen 14277
mp 14106 14123 14278
intro 14279
dne 14280
intro 14281
intro 14282
intro 14283
gen 14284
gen 14285
gen 14286
gen 14287
gen 14288
gen 14289
gen 14290
mp 832 14089 14291
intro 14292
imp 445 365
imp 326 14294
all 14295
+ 446 17
+ 14297 1
= 14298 5
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 14296 14303
imp 14304 89
imp 14305 89
imp 326 14306
imp 14307 89
imp 14308 89
all 14309
+ 1771 1
= 14311 5
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 368 14316
imp 14317 89
imp 14318 89
imp 326 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
spec 378 113 2276
spec 14324 5 14325
imp 807 277
imp 1372 14327
all 14328
all 14329
imp 14330 89
imp 1425 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 774 725
imp 758 14340
all 14341
all 14342
imp 14343 89
all 14344
imp 4119 365
imp 326 14346
all 14347
= 1108 5
imp 14349 89
all 14350
imp 14351 89
imp 807 725
imp 1372 14353
all 14354
all 14355
imp 14356 89
all 14357
imp 14358 89
imp 14352 14359
imp 14348 14360
imp 326 14361
imp 13616 725
imp 589 14363
all 14364
all 14365
imp 14366 89
all 14367
imp 14368 89
imp 13014 14369
imp 368 14370
imp 326 14371
all 14372
= 1039 599
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
imp 596 14378
imp 14379 89
imp 14380 725
imp 589 14381
all 14382
all 14383
imp 14384 89
all 14385
imp 14386 89
imp 12364 14387
imp 368 14388
imp 326 14389
all 14390
all 14391
spec 738 127 2276
spec 14392 112 14393
spec 14373 17 14394
spec 14362 1 14395
mp 326 14396 2276
mp 14296 14397 2276
= 2172 14297
imp 14399 89
all 14400
imp 14401 89
= 1108 1771
imp 14403 89
all 14404
imp 14405 89
imp 14315 14352
imp 14406 14407
= 2570 17
imp 14409 89
all 14410
imp 14411 89
imp 108 13014
imp 14412 14413
all 14414
spec 125 127 2276
spec 14415 9170 14416
spec 14408 1 14417
= 9170 9170
spec 14400 5 2276
refl 9170
law 14421
mp 14419 14420 14422
intro 14423
mp 14402 14418 14424
mp 14302 14425 2276
mp 2841 14398 14426
imp 13616 277
imp 973 14428
all 14429
all 14430
imp 14431 89
imp 4440 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
all 14438
imp 14439 89
= 637 13172
imp 14441 89
all 14442
imp 14443 89
* 1 13172
+ 14445 127
= 5 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
= 127 13274
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 13272 14458
imp 14459 89
= 112 13274
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
imp 13272 14465
imp 14466 89
imp 14460 14467
imp 1372 14468
all 14469
all 14470
imp 14471 89
imp 14453 14472
imp 14473 89
imp 14474 89
all 14475
imp 4119 494
imp 326 14477
all 14478
= 8 590
imp 14480 89
all 14481
imp 14482 89
imp 14483 575
imp 326 14484
all 14485
* 848 127
s 14487
= 169 14488
imp 14489 89
all 14490
imp 14491 89
* 1 14488
+ 14493 17
= 5 14494
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 14492 14499
imp 14500 89
= 446 599
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 596 14506
imp 14507 89
imp 14508 613
imp 973 14509
all 14510
all 14511
imp 14512 89
imp 14501 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 361 14518
imp 14486 14519
imp 571 14520
imp 361 450
imp 326 14522
all 14523
= 5 12483
imp 14525 89
all 14526
imp 14527 89
imp 14528 89
imp 12482 14529
imp 14530 89
= 590 767
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 764 14536
imp 14537 89
= 112 767
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
imp 764 14543
imp 14544 89
imp 14538 14545
imp 589 14546
all 14547
all 14548
imp 14549 89
imp 14531 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 445 14555
imp 14524 14556
imp 441 14557
all 14558
spec 629 1 2276
spec 628 5 14560
spec 14559 112 14561
spec 14521 17 14562
mp 322 14563 2276
mp 14479 14564 2276
= 14311 17
imp 14566 89
all 14567
imp 14568 89
= 113 1771
imp 14570 89
all 14571
imp 14572 89
= 128 5695
imp 14574 89
all 14575
imp 14576 89
+ 5695 1
= 14578 5
imp 14579 89
all 14580
imp 14581 89
imp 14582 710
imp 14577 14583
spec 2844 14297 2846
spec 14584 5 14585
+ 17 446
= 14587 14297
spec 14571 446 2276
+ 1 112
= 113 14590
spec 15 17 2276
spec 14591 446 14592
mp 14588 14589 14593
intro 14594
mp 14573 14586 14595
mp 14569 14596 2276
mp 117 14565 14597
= 2166 944
imp 14599 89
all 14600
imp 14601 89
+ 949 590
= 17 14603
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
imp 14602 14608
imp 14609 89
imp 13639 277
imp 938 14611
all 14612
all 14613
imp 14614 89
imp 14610 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
spec 14621 1 2276
imp 807 14467
imp 1372 14625
all 14626
all 14627
imp 14628 89
imp 14453 14629
imp 14630 89
spec 14435 17 2276
mp 14453 2276 2276
= 446 13548
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
imp 13546 14638
imp 14639 89
= 127 13548
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
imp 13546 14645
imp 14646 89
imp 14640 14647
imp 5310 14648
= 446 767
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 764 14654
imp 14655 89
imp 14538 14656
imp 938 14657
all 14658
spec 14659 5 2276
spec 14649 1 14660
mp 1372 14661 2276
* 380 798
s 14663
= 7 14664
imp 14665 89
all 14666
imp 14667 89
* 1 14664
+ 14669 5
= 898 14670
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 14668 14675
imp 14676 89
imp 14677 14640
imp 5310 14678
imp 13639 14538
imp 938 14680
all 14681
spec 14682 5 2276
spec 14679 1 14683
mp 1372 14684 2276
mp 807 14685 2276
mp 14460 14662 14686
intro 14687
intro 14688
gen 14689
gen 14690
mp 14628 14633 14691
intro 14692
mp 14631 14632 14693
intro 14694
mp 14437 14624 14695
intro 14696
intro 14697
mp 14471 2276 2276
intro 14699
intro 14700
mp 14473 2276 14701
intro 14702
dne 14703
mp 14471 14698 14704
intro 14705
intro 14633
intro 14707
mp 14473 2276 14708
intro 14709
dne 14710
mp 14453 14706 14711
intro 14712
mp 14474 14713 2276
mp 14623 2276 14714
intro 14715
gen 14716
mp 14476 14598 14717
intro 14718
dne 14719
mp 14440 2276 14720
intro 14721
gen 14722
mp 14345 14427 14723
intro 14724
dne 14725
intro 14726
mp 14302 2276 2276
intro 14728
intro 14729
mp 14304 2276 14730
intro 14731
dne 14732
mp 14302 14727 14733
intro 14734
mp 14296 2276 2276
intro 14736
intro 14737
mp 14304 2276 14738
intro 14739
dne 14740
mp 14296 14735 14741
intro 14742
mp 14305 2276 2276
intro 14744
intro 14745
mp 14307 2276 14746
intro 14747
dne 14748
mp 14305 14743 14749
intro 14750
mp 326 2276 2276
intro 14752
intro 14753
mp 14307 2276 14754
intro 14755
dne 14756
mp 326 14751 14757
intro 14758
mp 14308 14759 2276
mp 14339 2276 14760
intro 14761
gen 14762
mp 14310 14326 14763
intro 14764
dne 14765
gen 14766
gen 14767
gen 14768
gen 14769
mp 791 14293 14770
intro 14771
= 169 127
imp 14773 89
all 14774
imp 14775 89
imp 774 14467
imp 14776 14777
all 14778
all 14779
imp 14780 89
all 14781
imp 14782 89
imp 361 14783
all 14784
spec 14784 5 2276
spec 92 5 2276
mp 6543 14786 14787
intro 14788
= 169 636
imp 14790 89
all 14791
imp 14792 89
imp 14793 14777
all 14794
all 14795
imp 14796 89
all 14797
imp 14798 89
imp 501 14799
imp 14784 14800
all 14801
imp 262 726
all 14803
all 14804
imp 14805 89
all 14806
imp 14807 89
imp 12760 14808
ind 14784
= 0 270
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 268 14815
imp 14816 89
imp 13281 14817
imp 262 14818
all 14819
all 14820
spec 14806 0 2276
imp 97 2280
imp 12793 14823
spec 12369 0 12370
spec 14824 5 14825
mp 262 14826 2276
spec 97 5 2276
mp 12760 14827 14828
mp 6538 13136 14829
intro 14830
dne 14831
intro 14832
intro 14833
gen 14834
gen 14835
mp 14821 14822 14836
intro 14837
intro 14838
mp 14809 14810 14839
mp 361 2276 2276
= 169 638
imp 14842 89
all 14843
imp 14844 89
imp 807 613
imp 14845 14846
all 14847
all 14848
imp 14849 89
all 14850
imp 14851 89
imp 13555 89
all 14853
imp 774 89
all 14855
imp 14856 89
= 798 270
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 268 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
all 14867
spec 417 446 2276
spec 14868 127 14869
spec 14857 5 14870
imp 13616 14545
imp 852 14872
all 14873
all 14874
imp 14875 89
all 14876
imp 14877 89
* 636 446
s 14879
= 169 14880
imp 14881 89
all 14882
imp 14883 89
* 1 14880
+ 14885 17
= 5 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 14884 14891
imp 14892 89
imp 14656 14545
imp 758 14894
all 14895
all 14896
imp 14897 89
imp 14893 14898
imp 14899 89
imp 14900 89
all 14901
= 59 590
imp 14903 89
all 14904
imp 14905 89
imp 4119 14906
imp 326 14907
all 14908
* 638 590
s 14910
= 169 14911
imp 14912 89
all 14913
imp 14914 89
* 1 14911
+ 14916 17
= 5 14917
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 14915 14922
imp 14923 89
= 590 800
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
imp 797 14929
imp 14930 89
= 112 800
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
imp 797 14936
imp 14937 89
imp 14931 14938
imp 1372 14939
all 14940
all 14941
imp 14942 89
imp 14924 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 4119 14948
imp 14909 14949
imp 3358 14950
= 313 590
imp 14952 89
all 14953
imp 14954 89
= 59 597
imp 14956 89
all 14957
imp 14958 89
imp 361 14959
imp 326 14960
all 14961
= 5 14128
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 14127 14967
imp 14968 89
= 597 13609
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 13607 14974
imp 14975 89
= 112 13609
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 13607 14981
imp 14982 89
imp 14976 14983
imp 589 14984
all 14985
all 14986
imp 14987 89
imp 14969 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 14483 14993
imp 14962 14994
imp 14955 14995
all 14996
= 765 599
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 596 15002
imp 15003 89
imp 15004 613
imp 589 15005
all 15006
all 15007
imp 15008 89
imp 585 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 361 15014
imp 578 15015
imp 571 15016
all 15017
all 15018
spec 629 5 2276
spec 15019 112 15020
spec 14997 17 15021
spec 14951 1 15022
mp 441 15023 2276
= 8 597
imp 15025 89
all 15026
imp 15027 89
imp 15028 14906
imp 326 15029
spec 15030 1 2276
mp 326 15031 2276
imp 2841 108
imp 2418 15033
spec 125 1 2276
spec 124 112 15035
spec 15034 446 15036
mp 445 15037 2276
mp 2293 15038 2276
mp 14483 15032 15039
intro 15040
intro 15041
gen 15042
mp 453 15024 15043
= 2570 127
imp 15045 89
all 15046
imp 15047 89
imp 12364 108
imp 13756 15049
spec 124 590 15035
spec 15050 112 15051
* 636 597
s 15053
= 7 15054
imp 15055 89
all 15056
imp 15057 89
* 1 15054
+ 15059 5
= 765 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15058 15065
imp 15066 89
= 8 765
imp 15068 89
all 15069
imp 15070 89
imp 15067 15071
= 8 798
imp 15073 89
all 15074
imp 15075 89
imp 807 15076
all 15077
= 8 898
imp 15079 89
all 15080
imp 15081 89
imp 14116 15082
all 15083
all 15084
spec 634 590 2276
spec 15085 446 15086
spec 15078 17 15087
spec 15072 1 15088
mp 13555 15089 2276
mp 15028 15052 15090
mp 15048 15091 2276
mp 445 15044 15092
imp 13639 14938
imp 7665 15094
all 15095
all 15096
imp 15097 89
all 15098
imp 15099 89
spec 15098 1 2276
= 5 446
imp 15102 89
= 740 597
imp 15104 89
all 15105
imp 15106 89
= 590 14229
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 14228 15112
imp 15113 89
= 127 14229
imp 15115 89
all 15116
imp 15117 89
imp 15118 89
imp 14228 15119
imp 15120 89
imp 15114 15121
imp 15107 15122
= 446 13609
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 13607 15128
imp 15129 89
imp 14976 15130
imp 973 15131
all 15132
spec 15133 5 2276
spec 15123 1 15134
mp 758 15135 2276
* 380 898
s 15137
= 7 15138
imp 15139 89
all 15140
imp 15141 89
* 1 15138
+ 15143 5
= 1039 15144
imp 15145 89
all 15146
imp 15147 89
imp 15148 89
imp 15142 15149
imp 15150 89
imp 15151 15114
imp 15107 15152
imp 13663 14976
imp 973 15154
all 15155
spec 15156 5 2276
spec 15153 1 15157
mp 758 15158 2276
mp 13616 15159 2276
mp 14656 15136 15160
intro 15161
spec 13759 446 13760
spec 13766 446 13767
mp 852 15164 2276
mp 2476 15163 15165
mp 15103 15166 2276
mp 758 15162 15167
mp 14545 2276 15168
intro 15169
* 6 765
s 15171
= 169 15172
imp 15173 89
all 15174
imp 15175 89
* 1 15172
+ 15177 17
= 127 15178
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
imp 15176 15183
imp 15184 89
subst 2960 5 446 2276 3333
* 848 798
s 15187
= 7 15188
imp 15189 89
all 15190
imp 15191 89
* 1 15188
+ 15193 5
= 898 15194
imp 15195 89
all 15196
imp 15197 89
imp 15198 89
imp 15192 15199
imp 15200 89
* 942 765
s 15202
= 7 15203
imp 15204 89
all 15205
imp 15206 89
* 1 15203
+ 15208 5
= 127 15209
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15207 15214
imp 15215 89
= 637 15188
imp 15217 89
all 15218
imp 15219 89
+ 15193 127
= 898 15221
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 15220 15226
imp 15227 89
* 942 898
s 15229
= 906 15230
imp 15231 89
all 15232
imp 15233 89
* 1 15230
+ 15235 446
= 1039 15236
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 15234 15241
imp 15242 89
= 7 15230
imp 15244 89
all 15245
imp 15246 89
+ 15235 5
= 1039 15248
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 15247 15253
imp 15254 89
imp 15255 6862
imp 15243 15256
* 907 1039
s 15258
= 169 15259
imp 15260 89
all 15261
imp 15262 89
* 1 15259
+ 15264 17
= 1160 15265
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15263 15270
imp 15271 89
= 7 15259
imp 15273 89
all 15274
imp 15275 89
+ 15264 5
= 1160 15277
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 15276 15282
imp 15283 89
imp 15284 104
imp 15272 15285
all 15286
* 380 1160
s 15288
= 169 15289
imp 15290 89
all 15291
imp 15292 89
* 1 15289
+ 15294 17
= 1123 15295
imp 15296 89
all 15297
imp 15298 89
imp 15299 89
imp 15293 15300
imp 15301 89
= 7 15289
imp 15303 89
all 15304
imp 15305 89
+ 15294 5
= 1123 15307
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 15306 15312
imp 15313 89
imp 15314 104
imp 15302 15315
all 15316
all 15317
= 1152 540
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 538 15323
imp 15324 89
= 1152 692
imp 15326 89
all 15327
imp 15328 89
imp 15329 89
imp 691 15330
imp 15331 89
imp 15332 104
imp 15325 15333
all 15334
all 15335
all 15336
spec 705 798 2276
spec 15337 765 15338
spec 15318 446 15339
spec 15287 112 15340
spec 15257 1 15341
mp 15228 15342 2276
mp 15201 15343 2276
subst 15216 112 1 15344 2276
intro 15345
* 6 898
s 15347
= 169 15348
imp 15349 89
all 15350
imp 15351 89
* 1 15348
+ 15353 17
= 1039 15354
imp 15355 89
all 15356
imp 15357 89
imp 15358 89
imp 15352 15359
imp 15360 89
subst 11630 446 5 15186 11691
subst 15361 5 446 15362 2276
mp 15201 15346 15363
subst 15185 446 5 15186 15364
mp 14545 2276 15365
intro 15366
mp 15103 15170 15367
intro 15368
dne 15369
intro 15370
intro 15371
gen 15372
gen 15373
mp 14875 15101 15374
intro 15375
intro 15376
mp 14897 2276 2276
intro 15378
intro 15379
mp 14899 2276 15380
intro 15381
dne 15382
mp 14897 15377 15383
intro 15384
mp 14893 2276 2276
intro 15386
intro 15387
mp 14899 2276 15388
intro 15389
dne 15390
mp 14893 15385 15391
intro 15392
mp 14900 15393 2276
mp 15100 2276 15394
intro 15395
gen 15396
mp 14902 15093 15397
intro 15398
dne 15399
mp 14878 2276 15400
intro 15401
gen 15402
mp 14854 14871 15403
intro 15404
dne 15405
mp 14852 2276 15406
intro 15407
gen 15408
mp 14782 14841 15409
intro 15410
dne 15411
intro 15412
= 25 168
imp 15414 89
all 15415
imp 15416 89
imp 186 108
imp 15417 15418
spec 124 193 15035
spec 15419 17 15420
spec 102 1 2276
mp 102 15421 15422
mp 501 15423 2276
mp 361 15413 15424
intro 15425
intro 15426
gen 15427
mp 14802 14840 15428
mp 14785 14789 15429
intro 15430
intro 15431
intro 15432
gen 15433
gen 15434
gen 15435
gen 15436
mp 739 14772 15437
intro 15438
+ 548 5
= 15440 446
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
imp 691 15445
imp 15446 89
+ 548 17
= 15448 446
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
imp 538 15453
imp 15454 89
= 740 14880
imp 15456 89
all 15457
imp 15458 89
* 14880 1
+ 15460 112
= 15461 590
imp 15462 89
all 15463
imp 15464 89
imp 15465 89
imp 15459 15466
imp 15467 89
= 7 14880
imp 15469 89
all 15470
imp 15471 89
+ 15460 5
= 15473 590
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15472 15478
imp 15479 89
imp 15480 3966
imp 15468 15481
* 14911 1
+ 15483 17
= 15484 597
imp 15485 89
all 15486
imp 15487 89
imp 15488 89
imp 14915 15489
imp 15490 89
= 7 14911
imp 15492 89
all 15493
imp 15494 89
+ 15483 5
= 15496 597
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 15495 15501
imp 15502 89
imp 15503 104
imp 15491 15504
all 15505
= 662 765
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 661 15511
imp 15512 89
= 386 765
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 384 15518
imp 15519 89
imp 15520 104
imp 15513 15521
all 15522
all 15523
spec 681 127 2276
spec 15524 263 15525
spec 15506 5 15526
spec 15482 1 15527
+ 14885 5
= 590 15529
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
imp 15472 15534
imp 15535 89
imp 15536 15480
* 592 1
+ 15538 5
= 15539 597
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 596 15544
imp 15545 89
imp 606 15546
all 15547
= 765 270
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
imp 268 15553
imp 15554 89
= 400 765
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 268 15560
imp 15561 89
imp 15555 15562
all 15563
all 15564
spec 686 127 2276
spec 15565 112 15566
spec 15548 17 15567
spec 15537 5 15568
mp 547 15569 2276
mp 15455 15528 15570
spec 15537 1 15568
mp 699 15572 2276
mp 15447 15571 15573
intro 15574
intro 15575
gen 15576
gen 15577
gen 15578
gen 15579
gen 15580
mp 706 15439 15581
intro 15582
mp 268 2276 2276
intro 15584
intro 15585
mp 276 2276 15586
intro 15587
dne 15588
mp 268 2276 15589
mp 274 2276 2276
intro 15591
intro 15592
mp 276 2276 15593
intro 15594
dne 15595
spec 15450 1 2276
* 506 5
+ 15598 17
= 15599 1
subst 3409 127 270 2276 3411
= 15599 42
= 548 539
spec 66 264 2276
spec 15603 1 15604
refl 400
law 15606
subst 15602 399 269 15605 15607
subst 15600 270 127 15601 15608
mp 401 15597 15609
intro 15610
mp 15452 2276 15611
intro 15612
gen 15613
mp 273 15596 15614
intro 15615
dne 15616
mp 404 15590 15617
intro 15618
intro 15619
gen 15620
gen 15621
gen 15622
gen 15623
mp 687 15583 15624
intro 15625
imp 648 89
all 15627
+ 643 17
= 644 15629
= 11808 14590
imp 15631 6809
spec 11816 17 11817
spec 15632 643 15633
+ 9013 127
= 15635 1
+ 7853 112
+ 9013 112
= 15637 15638
imp 361 3966
imp 121 15640
spec 214 5 2276
spec 15641 1 15642
= 740 638
imp 15644 89
all 15645
imp 15646 89
+ 1376 112
= 15648 590
+ 7853 127
= 15650 590
imp 15651 204
imp 15649 15652
imp 5073 15653
+ 977 127
= 15655 597
+ 9409 446
= 15657 597
imp 15658 204
imp 15656 15659
imp 5207 15660
all 15661
= 2166 907
imp 15663 89
all 15664
imp 15665 89
+ 943 446
= 15667 765
+ 9253 17
= 15669 765
imp 15670 204
imp 15668 15671
imp 15666 15672
all 15673
all 15674
+ 908 112
= 15676 798
* 907 1
+ 15678 17
= 15679 798
imp 15680 204
imp 15677 15681
imp 6016 15682
all 15683
all 15684
all 15685
= 644 898
= 647 898
imp 15688 204
imp 15687 15689
imp 642 15690
all 15691
all 15692
all 15693
all 15694
spec 656 446 2276
spec 15695 127 15696
spec 15686 17 15697
spec 15675 112 15698
spec 15662 1 15699
spec 15654 5 15700
mp 15647 15701 2276
mp 648 15702 2276
mp 645 15703 2276
mp 108 15643 15704
= 15635 590
= 15637 590
imp 15707 361
imp 15706 15708
imp 5693 15709
+ 977 446
= 15711 597
+ 9409 127
= 15713 597
imp 15714 204
imp 15712 15715
imp 5823 15716
all 15717
+ 943 590
= 15719 765
imp 15720 15671
imp 5922 15721
all 15722
all 15723
spec 15686 112 15697
spec 15724 17 15725
spec 15718 5 15726
spec 15710 1 15727
mp 642 15728 2276
mp 645 15729 2276
mp 648 15730 2276
mp 204 15705 15731
subst 2960 5 1 15732 3333
subst 2341 1 5 15733 2343
refl 15629
law 15735
subst 15639 5 1 15734 15736
= 1 15648
refl 647
law 15739
subst 15738 647 446 2276 15740
subst 11679 647 15629 15737 15741
subst 15636 446 15629 15742 2276
mp 15630 15634 15743
mp 5548 2276 15744
intro 15745
gen 15746
mp 15628 2276 15747
intro 15748
dne 15749
mp 37 2276 15750
intro 15751
gen 15752
mp 665 2276 15753
intro 15754
dne 15755
intro 15756
mp 673 2276 2276
intro 15758
intro 15759
mp 675 2276 15760
intro 15761
dne 15762
mp 673 15757 15763
intro 15764
mp 384 2276 2276
intro 15766
intro 15767
mp 675 2276 15768
intro 15769
dne 15770
mp 384 15765 15771
intro 15772
mp 676 15773 2276
intro 15774
mp 666 2276 2276
intro 15776
intro 15777
mp 668 2276 15778
intro 15779
dne 15780
mp 666 15775 15781
intro 15782
mp 661 2276 2276
intro 15784
intro 15785
mp 668 2276 15786
intro 15787
dne 15788
mp 661 15783 15789
intro 15790
mp 669 15791 2276
intro 15792
intro 15793
gen 15794
gen 15795
gen 15796
gen 15797
mp 682 15626 15798
intro 15799
s 15635
+ 15801 1
= 15802 15635
imp 15803 89
all 15804
imp 15805 89
spec 181 644 2276
+ 15648 1
= 15808 15635
imp 15809 89
all 15810
imp 15811 89
= 15802 15648
imp 15813 89
all 15814
imp 15815 89
+ 9016 446
s 15817
+ 15818 1
+ 9012 127
= 15819 15820
imp 15821 89
all 15822
imp 15823 89
+ 15820 1
= 15825 5
imp 15826 89
all 15827
imp 15828 89
= 15819 5
imp 15830 89
all 15831
imp 15832 89
imp 15829 15833
imp 15824 15834
* 942 127
+ 15836 590
s 15837
+ 15838 1
= 15839 17
imp 15840 89
all 15841
imp 15842 89
= 15839 5
imp 15844 89
all 15845
imp 15846 89
imp 108 15847
imp 15843 15848
all 15849
s 644
spec 125 15851 2276
spec 15850 647 15852
spec 15835 644 15853
+ 9013 638
+ 15855 1
= 15856 15648
imp 15857 89
all 15858
imp 15859 89
= 15802 15855
imp 15861 89
all 15862
imp 15863 89
+ 9016 848
= 15819 15865
imp 15866 89
all 15867
imp 15868 89
+ 15865 1
= 15870 5
imp 15871 89
all 15872
imp 15873 89
imp 15874 15833
imp 15869 15875
+ 643 636
spec 15850 15877 15852
spec 15876 647 15878
+ 9013 636
+ 15880 1
= 15881 15855
imp 15882 89
all 15883
imp 15884 89
= 15802 15880
imp 15886 89
all 15887
imp 15888 89
+ 9016 638
= 15819 15890
imp 15891 89
all 15892
imp 15893 89
+ 15890 1
= 15895 5
imp 15896 89
all 15897
imp 15898 89
imp 15899 15833
imp 15894 15900
+ 643 380
spec 15850 15902 15852
spec 15901 15877 15903
= 15851 15902
= 15801 1
imp 15906 15833
spec 110 15851 2276
spec 15907 15902 15908
= 1 15880
addS 643 112
law 15911
refl 15902
law 15913
subst 15910 15902 15851 15912 15914
mp 15905 15909 15915
mp 15889 15904 15916
+ 9013 1
= 15918 9013
imp 15919 89
all 15920
imp 15921 89
+ 9016 1
= 15923 9016
imp 15924 89
all 15925
imp 15926 89
+ 9016 5
= 15895 15928
imp 15929 89
all 15930
imp 15931 89
imp 4114 15932
imp 15927 15933
+ 15836 1
= 15935 15836
imp 15936 89
all 15937
imp 15938 89
+ 15836 17
+ 15940 1
+ 15836 5
= 15941 15942
imp 15943 89
all 15944
imp 15945 89
imp 108 15946
imp 15939 15947
all 15948
+ 13931 1
= 15950 112
imp 15951 89
all 15952
imp 15953 89
+ 13931 17
+ 15955 1
= 15956 135
imp 15957 89
all 15958
imp 15959 89
imp 108 15960
imp 15954 15961
all 15962
all 15963
spec 144 643 2276
spec 15964 643 15965
spec 15949 380 15966
spec 15934 636 15967
spec 92 643 2276
mp 15922 15968 15969
mp 642 15970 2276
mp 15885 15917 15971
mp 15864 15879 15972
+ 1376 1
= 15974 15648
imp 15975 89
all 15976
imp 15977 89
= 15856 1376
imp 15979 89
all 15980
imp 15981 89
= 15870 9012
imp 15983 89
all 15984
imp 15985 89
+ 9012 1
= 15987 5
imp 15988 89
all 15989
imp 15990 89
imp 15991 15874
imp 15986 15992
+ 15836 942
+ 15994 1
= 15995 17
imp 15996 89
all 15997
imp 15998 89
= 15995 5
imp 16000 89
all 16001
imp 16002 89
imp 108 16003
imp 15999 16004
all 16005
spec 125 15877 2276
spec 16006 646 16007
spec 15993 647 16008
* 638 168
+ 16010 1
= 16011 1376
imp 16012 89
all 16013
imp 16014 89
= 15856 16010
imp 16016 89
all 16017
imp 16018 89
* 848 380
= 15870 16020
imp 16021 89
all 16022
imp 16023 89
+ 16020 1
= 16025 5
imp 16026 89
all 16027
imp 16028 89
imp 16029 15874
imp 16024 16030
* 636 6
spec 16006 16032 16007
spec 16031 646 16033
= 15877 16032
= 15855 1
imp 16036 15874
spec 110 15877 2276
spec 16037 16032 16038
= 1 16010
mulS 636 5
law 16041
refl 16032
law 16043
subst 16040 16032 15877 16042 16044
mp 16035 16039 16045
mp 16019 16034 16046
= 16025 977
imp 16048 89
all 16049
imp 16050 89
imp 2280 16051
imp 12527 16052
= 1101 942
imp 16054 89
all 16055
imp 16056 89
+ 7856 1
= 16058 943
imp 16059 89
all 16060
imp 16061 89
imp 108 16062
imp 16057 16063
all 16064
* 907 17
+ 16066 1
= 16067 148
imp 16068 89
all 16069
imp 16070 89
imp 108 16071
imp 5274 16072
all 16073
all 16074
spec 157 636 2276
spec 16075 636 16076
spec 16065 6 16077
spec 16053 1 16078
mp 12523 16079 12561
mp 186 16080 2276
mp 16015 16047 16081
mp 15982 16009 16082
= 647 647
spec 15976 17 2276
mp 16084 16085 15740
intro 16086
mp 15978 16083 16087
mp 15860 15973 16088
mp 15816 15854 16089
= 647 644
= 15648 1
imp 16092 15829
spec 110 647 2276
spec 16093 644 16094
= 1 15635
refl 644
law 16097
subst 16096 644 446 2276 16098
subst 16092 446 644 16099 2276
mp 16091 16095 16100
mp 15812 16090 16101
mp 15806 15807 16102
intro 16103
imp 204 89
spec 236 1 2276
spec 235 5 16106
mp 16105 16107 2276
mp 186 16104 16108
intro 16109
dne 16110
intro 16111
intro 16112
intro 16113
gen 16114
gen 16115
gen 16116
gen 16117
gen 16118
gen 16119
mp 657 15800 16120
intro 16121
+ 5 269
= 16123 127
spec 2416 269 2276
* 5 506
+ 17 16126
= 16127 1
= 25 42
spec 15 5 2276
spec 16129 269 16130
subst 16128 270 127 15601 16131
mp 16124 16125 16132
intro 16133
mp 2418 2276 16134
intro 16135
gen 16136
mp 273 15596 16137
intro 16138
dne 16139
intro 16140
gen 16141
gen 16142
gen 16143
gen 16144
mp 635 16122 16145
intro 16146
* 6 446
s 16148
* 16149 1
* 14880 17
s 16151
= 16150 16152
imp 16153 89
all 16154
imp 16155 89
imp 6347 16156
all 16157
imp 16158 89
all 16159
imp 204 450
imp 326 16161
all 16162
* 6 590
s 16164
* 16165 1
* 13542 17
s 16167
= 16166 16168
imp 16169 89
all 16170
imp 16171 89
imp 501 16172
all 16173
imp 16174 89
all 16175
imp 16176 89
imp 16163 16177
imp 441 16178
spec 520 17 2276
spec 16179 5 16180
mp 571 16181 2276
mp 578 16182 2276
+ 14885 112
= 5 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 15459 16189
imp 16190 89
imp 774 14545
imp 758 16192
all 16193
all 16194
imp 16195 89
imp 16191 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
s 15598
* 505 446
+ 16203 17
* 16202 16204
+ 446 16205
= 16206 540
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 538 16211
imp 16212 89
* 14911 112
s 16214
* 14910 597
+ 16216 127
* 16215 16217
+ 597 16218
= 16219 599
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
imp 596 16224
imp 16225 89
imp 606 16226
imp 589 16227
all 16228
all 16229
imp 16230 89
imp 16213 16231
imp 16232 89
s 399
* 263 127
+ 16235 5
* 16234 16236
+ 127 16237
spec 16199 16238 2276
= 25 505
imp 16240 89
all 16241
imp 16242 89
imp 121 13765
spec 175 5 2276
spec 16244 263 16245
= 128 505
imp 16247 89
all 16248
imp 16249 89
imp 2841 121
imp 4989 16251
= 128 17
imp 16253 89
all 16254
imp 16255 89
imp 108 710
imp 16256 16257
all 16258
spec 125 5 2276
spec 16259 112 16260
spec 16252 263 16261
mp 4741 16262 2276
= 2827 505
imp 16264 89
all 16265
imp 16266 89
= 2172 2883
imp 16268 89
all 16269
imp 16270 89
imp 2892 2841
imp 16271 16272
= 1108 17
imp 16274 89
all 16275
imp 16276 89
imp 108 14352
imp 16277 16278
all 16279
spec 125 112 2276
spec 16280 2812 16281
spec 16273 263 16282
= 112 2812
imp 6862 2841
spec 110 112 2276
spec 16285 2812 16286
= 1 2822
spec 56 112 2276
refl 2812
law 16290
subst 16288 2812 112 16289 16291
mp 16284 16287 16292
mp 2826 16283 16293
= 2884 643
imp 16295 89
all 16296
imp 16297 89
imp 2841 16298
imp 7715 16299
= 313 638
imp 16301 89
all 16302
imp 16303 89
= 2910 1376
imp 16305 89
all 16306
imp 16307 89
imp 108 16308
imp 16304 16309
all 16310
spec 2918 168 2919
spec 16311 112 16312
spec 16300 112 16313
mp 7711 16314 7724
spec 92 112 2276
mp 6180 16315 16316
mp 16267 16294 16317
mp 16250 16263 16318
mp 16243 16246 16319
mp 538 2276 16320
* 1 16236
+ 16322 127
* 16323 264
+ 16324 5
= 16238 16325
spec 16208 16323 2276
s 548
* 16328 16204
+ 446 16329
* 1 16204
+ 16331 446
* 16332 506
+ 16333 17
= 16330 16334
s 15460
* 14879 590
+ 16337 5
* 16336 16338
+ 590 16339
* 1 16338
+ 16341 590
* 16342 14880
+ 16343 5
= 16340 16344
all 16345
s 15483
* 14910 17
+ 16348 5
* 16347 16349
+ 17 16350
* 1 16349
+ 16352 17
* 16353 14911
+ 16354 5
= 16351 16355
all 16356
all 16357
spec 533 263 2276
spec 16358 127 16359
spec 16346 5 16360
spec 16335 1 16361
mp 16326 16327 16362
intro 16363
mp 16210 16321 16364
intro 16365
mp 16213 2276 16366
= 15538 16218
imp 16368 89
all 16369
imp 16370 89
* 14091 1
= 16372 5
imp 16373 89
all 16374
imp 16375 89
+ 765 5
= 16377 14128
imp 16378 89
all 16379
imp 16380 89
imp 16381 89
imp 14127 16382
imp 16383 89
imp 16376 16384
imp 14135 16385
+ 16337 112
* 16152 16387
= 169 14137
imp 16389 89
all 16390
imp 16391 89
+ 14142 17
= 798 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16392 16398
imp 16399 89
* 14137 1
= 16401 5
imp 16402 89
all 16403
imp 16404 89
+ 798 5
= 16406 16393
imp 16407 89
all 16408
imp 16409 89
imp 16410 89
imp 16392 16411
imp 16412 89
imp 16405 16413
imp 16400 16414
all 16415
= 169 14664
imp 16417 89
all 16418
imp 16419 89
+ 14669 17
= 898 16421
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
imp 16420 16426
imp 16427 89
* 14664 1
= 16429 5
imp 16430 89
all 16431
imp 16432 89
+ 898 5
= 16434 16421
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
imp 16420 16439
imp 16440 89
imp 16433 16441
imp 16428 16442
all 16443
all 16444
= 1039 540
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 538 16450
imp 16451 89
+ 1039 5
= 16453 540
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 538 16458
imp 16459 89
imp 552 16460
imp 16452 16461
all 16462
all 16463
all 16464
spec 566 590 2276
spec 16465 446 16466
spec 16445 5 16467
spec 16416 1 16468
spec 16386 16388 16469
mp 606 16470 2276
= 15538 16215
imp 16472 89
all 16473
imp 16474 89
* 848 597
s 16476
* 16477 127
s 16478
= 16372 16479
imp 16480 89
all 16481
imp 16482 89
* 16479 5
= 16372 16484
imp 16485 89
all 16486
imp 16487 89
imp 16483 16488
= 16401 17
imp 16490 89
all 16491
imp 16492 89
= 16401 69
imp 16494 89
all 16495
imp 16496 89
imp 16493 16497
all 16498
spec 346 16149 2276
spec 16499 16152 16500
spec 16489 16387 16501
= 7 590
imp 16503 89
all 16504
imp 16505 89
* 6 597
s 16507
* 16508 1
= 16509 16479
imp 16510 89
all 16511
imp 16512 89
imp 16506 16513
spec 16514 5 2276
mp 589 16515 2276
mp 16475 16502 16516
mp 16371 16471 16517
intro 16518
intro 16519
gen 16520
gen 16521
mp 16230 16367 16522
intro 16523
mp 16233 16239 16524
intro 16525
mp 16201 2276 16526
intro 16527
gen 16528
mp 16160 16183 16529
intro 16530
dne 16531
intro 16532
intro 16533
intro 16534
gen 16535
gen 16536
gen 16537
gen 16538
mp 630 16147 16539
intro 16540
mp 538 2276 2276
intro 16542
intro 16543
mp 546 2276 16544
intro 16545
dne 16546
mp 538 2276 16547
mp 544 2276 2276
intro 16549
intro 16550
mp 546 2276 16551
intro 16552
dne 16553
+ 590 17
= 16555 16184
imp 16556 89
all 16557
imp 16558 89
= 15460 17
imp 16560 89
all 16561
+ 14916 127
= 1467 16563
imp 16564 89
all 16565
imp 16566 89
* 8 14880
+ 16568 112
= 16555 16569
spec 16565 8 2276
* 18 14911
+ 16572 127
= 14590 16573
* 5 14880
+ 16575 112
subst 11517 590 16576 2276 11626
* 17 14911
+ 16578 127
+ 16579 1
= 16580 16573
* 14911 5
= 1 16582
refl 15460
law 16584
subst 16583 15460 17 2276 16585
subst 3402 17 15460 16586 3404
+ 16579 16582
= 16588 1
* 1 9677
+ 6887 112
+ 9678 16591
+ 5 16592
+ 10204 16593
+ 16590 16594
+ 1 16595
= 1 16573
= 16573 1
+ 9678 6887
+ 5 16599
+ 10204 16600
+ 16590 16601
+ 1 16602
+ 16603 112
+ 9698 6889
+ 17 16605
+ 7540 16606
+ 10908 16607
+ 5 16608
+ 16609 127
= 16610 1
+ 16602 112
+ 1 16612
+ 16608 127
+ 5 16614
= 16615 8
= 16614 1
+ 16601 112
+ 16590 16618
+ 16607 127
+ 10908 16620
+ 10908 1
= 16621 16622
= 16620 1
+ 16600 112
+ 10204 16625
+ 16606 127
+ 7540 16627
+ 7540 1
= 16628 16629
= 16627 1
+ 16599 112
+ 5 16632
+ 16605 127
+ 17 16634
= 16635 25
+ 16605 1
+ 6889 1
+ 9698 16638
= 16637 16639
+ 9834 5
+ 16641 1
+ 9834 8
= 16642 16643
all 16644
spec 23 9678 2276
spec 16645 6887 16646
spec 16640 112 16647
refl 16633
law 16649
subst 16636 16632 16592 16648 16650
+ 16606 1
+ 17 16637
= 16652 16653
+ 112 8
= 159 16655
all 16656
spec 23 5 2276
spec 16657 16599 16658
spec 16654 112 16659
subst 16631 16633 16593 16651 16660
refl 16626
law 16662
subst 16630 16625 16593 16661 16663
+ 16607 1
+ 7540 16652
= 16665 16666
+ 7542 5
+ 16668 1
+ 7542 8
= 16669 16670
all 16671
spec 23 10204 2276
spec 16672 16600 16673
spec 16667 112 16674
subst 16624 16626 16594 16664 16675
refl 16619
law 16677
subst 16623 16618 16594 16676 16678
+ 16608 1
+ 10908 16665
= 16680 16681
+ 10915 5
+ 16683 1
+ 10915 8
= 16684 16685
all 16686
spec 23 16590 2276
spec 16687 16601 16688
spec 16682 112 16689
subst 16617 16619 16595 16679 16690
refl 16613
law 16692
subst 16616 16612 16595 16691 16693
+ 16609 1
+ 5 16680
= 16695 16696
spec 23 1 2276
spec 22 16602 16698
spec 16697 112 16699
subst 16611 16613 16596 16694 16700
= 16573 11808
= 16572 1
+ 9677 446
+ 51 16704
* 13 16705
+ 5 17
+ 9669 590
+ 51 16708
* 16707 16709
= 16710 1
+ 16590 10204
+ 1 16712
+ 16713 16600
+ 10908 7540
+ 5 16715
+ 16716 16606
= 16717 1
+ 16712 16600
+ 1 16719
+ 16715 16606
+ 5 16721
= 16722 8
+ 16715 1
+ 10908 16629
= 16724 16725
spec 16687 10204 16688
spec 16726 16600 16727
refl 16720
law 16729
subst 16723 16719 16602 16728 16730
+ 16716 1
+ 5 16724
= 16732 16733
spec 22 16712 16698
spec 16734 16600 16735
subst 16718 16720 16603 16731 16736
* 1 16705
* 5 16705
+ 16738 16739
* 5 16709
* 17 16709
+ 16741 16742
= 16743 1
+ 16713 16739
+ 16716 16742
= 16746 16732
= 16742 1
* 5 16704
+ 6787 16749
* 17 51
* 17 16708
+ 16751 16752
= 16753 1
+ 5 16749
+ 17 16752
= 16756 25
+ 9669 1
* 17 16758
+ 9698 70
= 16759 16760
spec 10856 9677 10857
spec 16761 446 16762
refl 16755
law 16764
subst 16757 16749 16599 16763 16765
+ 1 16752
= 16753 16767
spec 53 5 2276
refl 16750
law 16770
subst 16768 6787 5 16769 16771
subst 16754 16755 16600 16766 16772
* 17 313
+ 16751 70
= 16774 16775
spec 10856 51 10857
spec 16776 16704 16777
subst 16748 16750 16600 16773 16778
refl 16745
law 16780
subst 16747 16739 16600 16779 16781
+ 1 16742
= 16743 16783
= 16741 1
* 1 16704
+ 52 16786
* 5 16708
+ 6787 16788
= 16789 1
+ 1 16786
+ 5 16788
= 16792 8
* 5 16758
+ 10908 59
= 16794 16795
spec 74 1 2276
spec 73 9677 16797
spec 16796 446 16798
refl 16791
law 16800
subst 16793 16786 16712 16799 16801
+ 1 16788
= 16789 16803
refl 16787
law 16805
subst 16804 52 1 6790 16806
subst 16790 16791 16713 16802 16807
* 5 313
+ 6787 59
= 16809 16810
spec 73 51 16797
spec 16811 16704 16812
subst 16785 16787 16713 16808 16813
refl 16740
law 16815
subst 16784 16738 16713 16814 16816
subst 16744 16745 16714 16782 16817
* 16707 1
+ 59 70
= 16819 16820
spec 80 1 2276
spec 79 5 16822
spec 16821 16705 16823
subst 16711 16740 16714 16818 16824
subst 16711 16714 16603 16737 16825
* 13 14880
* 16707 14911
= 16828 16819
= 14911 1
+ 16704 51
+ 16708 51
= 16832 1
+ 9677 8811
+ 9669 313
+ 51 16758
= 16835 16836
+ 9700 8
+ 9700 1
+ 5 16839
= 16838 16840
all 16841
spec 34 9677 2276
spec 16842 51 16843
spec 16837 446 16844
+ 9677 8840
+ 9669 8706
= 16847 16758
refl 16846
law 16849
subst 16848 8840 8811 8843 16850
+ 16708 1
+ 9669 1108
= 16852 16853
+ 9700 5
+ 16855 1
= 16856 16838
all 16857
spec 23 9677 2276
spec 16858 446 16859
spec 16854 51 16860
subst 16833 16846 16834 16851 16861
subst 16833 16834 16705 16845 16862
s 16704
= 1 16832
+ 16704 0
s 16866
+ 16708 0
s 16868
= 16869 193
add0 16704
law 16871
refl 16867
law 16873
subst 16870 16866 16704 16872 16874
addS 16704 0
law 16876
subst 16833 16867 16864 16875 16877
refl 16831
law 16879
subst 16865 16831 16864 16878 16880
= 14911 193
= 14910 1
+ 51 127
* 16884 446
* 8811 590
= 16886 1
+ 446 9677
spec 8841 9677 8842
+ 2883 9677
* 51 590
+ 16891 9669
+ 1 9669
= 16892 16893
spec 56 446 2276
refl 16890
law 16896
subst 16894 2883 446 16895 16897
= 10863 10865
spec 9099 127 9100
spec 16899 446 16900
subst 16887 16890 16888 16898 16901
subst 16887 16888 16704 16889 16902
= 14910 6880
= 638 1
+ 127 51
spec 11317 51 11318
= 1 8840
= 8840 1
s 6614
= 8847 193
add0 127
law 16912
refl 16910
law 16914
subst 16911 6614 127 16913 16915
addS 127 0
law 16917
subst 16909 16910 636 16916 16918
refl 16906
law 16920
subst 16908 16906 636 16919 16921
subst 16905 16906 16884 16907 16922
refl 14879
law 16924
subst 16904 636 16884 16923 16925
subst 16883 16885 16704 16903 16926
refl 14880
law 16928
subst 16882 14879 16704 16927 16929
subst 16830 16864 16831 16881 16930
subst 16830 16831 16705 16863 16931
refl 16827
law 16933
subst 16829 14880 16705 16932 16934
= 16572 14916
spec 16129 1 16130
refl 16568
law 16938
subst 16936 8 13 16937 16939
subst 16703 16827 16706 16935 16940
subst 16703 16706 16603 16826 16941
refl 16569
law 16943
subst 16702 16568 16603 16942 16944
subst 16598 16604 16596 16701 16945
subst 16597 16569 16596 16946 16944
+ 16593 16713
+ 6889 127
+ 9698 16949
+ 17 16950
+ 16951 16716
= 16952 1
+ 10204 16592
+ 16590 16954
+ 1 16955
+ 5 16956
+ 7540 16950
+ 10908 16958
+ 5 16959
+ 17 16960
= 16961 1
+ 5 16955
+ 1 16963
+ 17 16959
+ 5 16965
= 16966 8
= 16965 1
+ 5 16954
+ 16590 16969
+ 17 16958
+ 10908 16971
= 16972 16622
+ 17 16629
+ 7540 25
= 16974 16975
+ 5 113
= 16655 16977
all 16978
spec 34 5 2276
spec 16979 10204 16980
spec 16976 16592 16981
refl 16970
law 16983
subst 16973 16969 16594 16982 16984
+ 17 16622
+ 10908 25
= 16986 16987
spec 16979 16590 16980
spec 16988 16954 16989
subst 16968 16970 16595 16985 16990
refl 16964
law 16992
subst 16967 16963 16595 16991 16993
spec 16979 1 16980
spec 32 16955 16995
subst 16962 16964 16596 16994 16996
+ 16592 16713
+ 5 16998
+ 16950 16716
+ 17 17000
= 17001 25
= 17000 1
+ 10204 16591
+ 16590 17004
+ 1 17005
+ 9678 17006
+ 7540 16949
+ 10908 17008
+ 5 17009
+ 9698 17010
= 17011 1
+ 9678 17005
+ 1 17013
+ 9698 17009
+ 5 17015
= 17016 8
= 17015 1
+ 9678 17004
+ 16590 17019
+ 9698 17008
+ 10908 17021
= 17022 16622
+ 9698 16629
+ 9698 1
+ 7540 17025
= 17024 17026
+ 9834 1
+ 5 17028
= 16643 17029
all 17030
spec 34 9678 2276
spec 17031 10204 17032
spec 17027 16591 17033
refl 17020
law 17035
subst 17023 17019 16954 17034 17036
+ 9698 16622
+ 10908 17025
= 17038 17039
spec 17031 16590 17032
spec 17040 17004 17041
subst 17018 17020 16955 17037 17042
refl 17014
law 17044
subst 17017 17013 16955 17043 17045
+ 9698 8
+ 5 17025
= 17047 17048
spec 17031 1 17032
spec 17049 17005 17050
subst 17012 17014 16956 17046 17051
+ 16591 16713
+ 9678 17053
+ 16949 16716
+ 9698 17055
= 17056 17025
= 17055 1
+ 10204 112
+ 16590 17059
+ 1 17060
+ 6887 17061
+ 7540 127
+ 10908 17063
+ 5 17064
+ 6889 17065
= 17066 1
+ 6887 17060
+ 1 17068
+ 6889 17064
+ 5 17070
= 17071 8
= 17070 1
+ 6887 17059
+ 16590 17074
+ 6889 17063
+ 10908 17076
= 17077 16622
+ 6889 16629
+ 7540 16638
= 17079 17080
+ 9128 8
+ 5 9144
= 17082 17083
all 17084
spec 34 6887 2276
spec 17085 10204 17086
spec 17081 112 17087
refl 17075
law 17089
subst 17078 17074 17004 17088 17090
+ 6889 16622
+ 10908 16638
= 17092 17093
spec 17085 16590 17086
spec 17094 17059 17095
subst 17073 17075 17005 17091 17096
refl 17069
law 17098
subst 17072 17068 17005 17097 17099
+ 6889 8
+ 5 16638
= 17101 17102
spec 17085 1 17086
spec 17103 17060 17104
subst 17067 17069 17006 17100 17105
+ 112 16713
+ 6887 17107
+ 127 16716
+ 6889 17109
= 17110 16638
= 17109 1
+ 112 16712
+ 1 17113
+ 127 16715
+ 5 17115
= 17116 8
= 17115 1
+ 112 10204
+ 16590 17119
+ 127 7540
+ 10908 17121
= 17122 16622
= 128 11808
spec 15 112 2276
spec 17124 10204 17125
refl 17120
law 17127
subst 17123 17119 17059 17126 17128
+ 127 16622
+ 10908 128
= 17130 17131
+ 446 8
+ 5 2172
= 17133 17134
all 17135
spec 34 112 2276
spec 17136 16590 17137
spec 17132 10204 17138
subst 17118 17120 17060 17129 17139
refl 17114
law 17141
subst 17117 17113 17060 17140 17142
+ 5 128
= 9172 17144
spec 17136 1 17137
spec 17145 16712 17146
subst 17112 17114 17061 17143 17147
refl 17108
law 17149
subst 17111 17107 17061 17148 17150
+ 16949 1
+ 6889 128
= 17152 17153
+ 9128 5
+ 17155 1
= 17156 17082
all 17157
spec 23 6887 2276
spec 17158 112 17159
spec 17154 16713 17160
subst 17058 17108 17062 17151 17161
subst 17058 17062 17006 17106 17162
refl 17054
law 17164
subst 17057 17053 17006 17163 17165
+ 16950 1
+ 9698 17152
= 17167 17168
spec 16645 16591 16646
spec 17169 16713 17170
subst 17003 17054 17007 17166 17171
subst 17003 17007 16956 17052 17172
refl 16999
law 17174
subst 17002 16998 16956 17173 17175
+ 16951 1
+ 17 17167
= 17177 17178
spec 16657 16592 16658
spec 17179 16713 17180
subst 16953 16999 16957 17176 17181
subst 16953 16957 16596 16997 17182
+ 16593 15460
+ 16951 16582
= 17185 17177
= 16582 1
* 16705 1
* 16709 5
= 17189 1
* 16704 1
+ 55 17191
* 16708 5
+ 244 17193
= 17194 1
+ 1 17191
+ 5 17193
= 17197 8
= 17193 1
* 9677 1
+ 17200 10212
* 9669 5
+ 17202 7548
= 17203 1
+ 16590 10212
+ 10908 7548
= 17206 16622
refl 17205
law 17208
subst 17207 10212 10204 10217 17209
= 17203 10872
= 17202 1
* 127 10204
* 446 7540
= 17214 1
* 10253 446
* 6887 1
* 5 10212
= 17217 17218
spec 85 127 10209
spec 17219 446 17220
* 4201 446
* 6900 590
= 17223 6880
= 10212 10204
spec 66 127 2276
spec 17225 1 17226
refl 17222
law 17228
subst 17224 4201 10253 17227 17229
= 1 17223
spec 10587 1 10588
spec 10160 446 17232
subst 17231 17222 17213 17233 17229
subst 17215 17222 17216 17230 17234
subst 17215 17216 16590 17221 17235
* 127 10212
* 446 7548
= 17238 10212
refl 17237
law 17240
subst 17239 10212 10204 10217 17241
spec 11082 1 11083
subst 17212 17237 17213 17242 17243
subst 17212 17213 16590 17236 17244
refl 17201
law 17246
subst 17211 17200 16590 17245 17247
subst 17204 17205 16712 17210 17248
* 16708 1
+ 11080 6854
= 17250 17251
* 16855 1
+ 11106 59
= 17253 17254
all 17255
spec 80 9677 2276
spec 17256 446 17257
spec 17252 1 17258
subst 17199 17201 16712 17249 17259
refl 17196
law 17261
subst 17198 17191 16712 17260 17262
+ 1 17193
= 17194 17264
refl 17192
law 17266
subst 17265 55 1 10874 17267
subst 17195 17196 16713 17263 17268
* 16709 1
+ 55 17250
= 17270 17271
spec 9099 16704 9100
spec 17272 1 17273
subst 17190 17192 16713 17269 17274
= 16582 64
subst 17276 14880 16705 16932 16585
subst 17187 17188 16713 17275 17277
refl 17184
law 17279
subst 17186 15460 16713 17278 17280
+ 1 16582
= 16588 17282
= 16579 1
= 16579 11808
= 16578 1
= 16578 70
refl 16575
law 17288
subst 17287 14880 16705 16932 17289
subst 17286 16739 16600 16779 17290
refl 16576
law 17292
subst 17285 16575 16600 17291 17293
subst 17284 16625 16593 16661 17294
+ 16576 15460
refl 17296
law 17297
subst 17283 16576 16593 17295 17298
subst 16589 17184 16948 17281 17299
subst 16589 16948 16596 17183 17300
subst 16589 16596 16569 16947 17301
subst 16581 15460 17 16587 17302
subst 16574 16576 590 16577 17303
mp 16570 16571 17304
intro 17305
mp 16567 2276 17306
intro 17307
gen 17308
mp 16562 2276 17309
intro 17310
dne 17311
mp 16559 2276 17312
intro 17313
gen 17314
mp 543 16554 17315
intro 17316
dne 17317
mp 557 16548 17318
intro 17319
intro 17320
intro 17321
gen 17322
gen 17323
gen 17324
gen 17325
gen 17326
mp 567 16541 17327
intro 17328
+ 4164 17
* 741 17330
+ 112 17331
= 17332 1
* 1 6872
* 112 112
* 17 17335
* 1 17336
+ 17 6872
+ 5 17338
+ 17337 17339
+ 17334 17340
+ 9665 17341
+ 64 17342
* 5 17330
+ 17344 112
* 17345 636
+ 17346 17
= 1 17347
= 17347 1
+ 17337 17338
+ 17334 17350
+ 9665 17351
+ 64 17352
+ 17353 5
* 112 127
* 5 17355
* 127 127
* 112 17357
* 5 17358
+ 112 17355
+ 17359 17360
+ 17356 17361
+ 9710 17362
+ 6870 17363
+ 17364 17
= 17365 1
+ 17352 5
+ 64 17367
+ 17363 17
+ 6870 17369
= 17370 10428
= 17369 1
+ 17351 5
+ 9665 17373
+ 17362 17
+ 9710 17375
= 17376 9739
= 17375 1
+ 17350 5
+ 17334 17379
+ 17361 17
+ 17356 17381
+ 17356 1
= 17382 17383
= 17381 1
+ 17338 5
+ 17337 17386
+ 17360 17
+ 17359 17388
+ 17359 1
= 17389 17390
= 17388 1
+ 5 6872
+ 17 17393
+ 112 25
+ 17 113
= 17395 17396
all 17145
spec 34 17 2276
spec 17398 5 17399
spec 17397 6872 17400
+ 17 10406
+ 17355 17
+ 112 17403
= 17404 113
+ 17355 1
+ 1 17355
= 17406 17407
spec 15 6872 2276
spec 17408 5 17409
refl 17402
law 17411
subst 17405 10406 17393 17410 17412
+ 17360 1
+ 112 17406
= 17414 17415
spec 9174 6872 9175
spec 17416 5 17417
subst 17392 17402 17394 17413 17418
subst 17392 17394 17339 17401 17419
refl 17387
law 17421
subst 17391 17386 17339 17420 17422
+ 17361 1
+ 17359 17414
= 17424 17425
* 446 446
* 127 17427
* 17 17428
+ 17429 5
+ 17430 1
+ 17429 8
= 17431 17432
all 17433
spec 23 17337 2276
spec 17434 17338 17435
spec 17426 5 17436
subst 17385 17387 17340 17423 17437
refl 17380
law 17439
subst 17384 17379 17340 17438 17440
+ 17362 1
+ 17356 17424
= 17442 17443
* 17 9677
+ 17445 5
+ 17446 1
+ 17445 8
= 17447 17448
all 17449
spec 23 17334 2276
spec 17450 17350 17451
spec 17444 5 17452
subst 17378 17380 17341 17441 17453
refl 17374
law 17455
subst 17377 17373 17341 17454 17456
+ 17363 1
+ 9710 17442
= 17458 17459
spec 10115 17351 10116
spec 17460 5 17461
subst 17372 17374 17342 17457 17462
refl 17368
law 17464
subst 17371 17367 17342 17463 17465
+ 17364 1
+ 6870 17458
= 17467 17468
spec 11337 17352 11338
spec 17469 5 17470
subst 17366 17368 17343 17466 17471
= 17347 42
= 17346 1
+ 17334 17
+ 64 17475
+ 51 112
* 17476 17477
+ 17356 112
+ 6870 17479
* 17480 16884
= 17481 1
+ 64 9665
+ 17483 17351
+ 6870 9710
+ 17485 1
+ 6870 9739
= 17486 17487
spec 11337 9665 11338
spec 17488 17351 17489
* 64 17477
* 17475 17477
+ 17491 17492
* 6870 16884
* 17479 16884
+ 17494 17495
= 17496 1
+ 17483 17492
+ 17485 17495
= 17499 17486
= 17495 1
+ 17334 17337
+ 17502 17338
+ 17356 17359
+ 17504 1
+ 17356 17390
= 17505 17506
spec 17450 17337 17451
spec 17507 17338 17508
* 17334 17477
* 17 17477
+ 17510 17511
* 17356 16884
* 112 16884
+ 17513 17514
= 17515 1
+ 17502 17511
+ 17504 17514
= 17518 17505
= 17514 1
+ 16751 6872
* 112 51
+ 17522 17355
= 17523 17407
spec 53 17 2276
refl 17521
law 17526
subst 17524 16751 17 17525 17527
* 112 313
+ 17522 335
= 17529 17530
* 127 8
* 127 5
+ 17533 4201
= 17532 17534
all 17535
spec 74 17 2276
spec 17536 51 17537
spec 17531 112 17538
subst 17520 17521 17338 17528 17539
refl 17517
law 17541
subst 17519 17511 17338 17540 17542
+ 1 17514
= 17515 17544
= 17513 1
* 17334 51
* 17334 112
+ 17547 17548
* 17356 51
* 17356 127
+ 17550 17551
= 17552 1
+ 17334 17548
+ 17356 17551
= 17555 17383
= 17551 1
* 6872 112
* 1 17558
* 17355 127
* 5 17560
= 17561 59
* 17355 1
* 112 4201
= 17563 17564
* 17533 1
* 127 59
= 17566 17567
all 17568
spec 86 17 2276
spec 17569 112 17570
spec 17565 112 17571
refl 17559
law 17573
subst 17562 17558 17336 17572 17574
* 17356 1
* 5 17563
= 17576 17577
spec 85 6872 10209
spec 17578 112 17579
subst 17557 17559 17337 17575 17580
refl 17554
law 17582
subst 17556 17548 17337 17581 17583
+ 1 17551
= 17552 17585
spec 53 17334 2276
refl 17549
law 17588
subst 17586 17547 17334 17587 17589
subst 17553 17554 17502 17584 17590
* 17356 313
+ 17550 17576
= 17592 17593
* 17445 8
* 17445 5
* 17445 1
+ 17596 17597
= 17595 17598
all 17599
spec 74 17334 2276
spec 17600 51 17601
spec 17594 112 17602
subst 17546 17549 17502 17591 17603
refl 17512
law 17605
subst 17545 17510 17502 17604 17606
subst 17516 17517 17503 17543 17607
* 17479 1
+ 17576 335
= 17609 17610
* 17446 1
+ 17597 59
= 17612 17613
all 17614
spec 80 17334 2276
spec 17615 17 17616
spec 17611 17477 17617
subst 17501 17512 17503 17608 17618
subst 17501 17503 17351 17509 17619
refl 17498
law 17621
subst 17500 17492 17351 17620 17622
+ 1 17495
= 17496 17624
= 17494 1
* 64 51
+ 17627 10353
* 6870 51
+ 17629 10356
= 17630 1
+ 64 10353
+ 6870 10356
= 17633 10428
refl 17632
law 17635
subst 17634 10353 9665 10398 17636
+ 1 10356
= 17630 17638
spec 53 64 2276
refl 17628
law 17641
subst 17639 17627 64 17640 17642
subst 17631 17632 17483 17637 17643
* 6870 313
+ 17629 10394
= 17645 17646
spec 11297 51 11298
spec 17647 112 17648
subst 17626 17628 17483 17644 17649
refl 17493
law 17651
subst 17625 17491 17483 17650 17652
subst 17497 17498 17484 17623 17653
* 17480 1
+ 10394 17609
= 17655 17656
spec 10410 17475 10411
spec 17657 17477 17658
subst 17482 17493 17484 17654 17659
subst 17482 17484 17353 17490 17660
* 17476 380
* 17480 636
= 17663 17655
= 636 1
+ 112 51
spec 17124 51 17125
= 1 16906
= 16906 1
s 6581
= 16910 193
add0 112
law 17672
refl 17670
law 17674
subst 17671 6581 112 17673 17675
addS 112 0
law 17677
subst 17669 17670 380 17676 17678
refl 17666
law 17680
subst 17668 17666 380 17679 17681
subst 17665 17666 17477 17667 17682
refl 17662
law 17684
subst 17664 380 17477 17683 17685
* 1 636
= 17346 17687
= 17345 1
+ 64 17334
+ 17690 17
+ 6870 17356
+ 17692 1
+ 6870 17383
= 17693 17694
spec 11337 17334 11338
spec 17695 17 17696
= 17345 14590
= 17344 1
* 1 17393
* 5 25
+ 6870 59
= 17701 17702
spec 73 5 16797
spec 17703 6872 17704
= 17344 59
= 17330 1
= 17330 42
= 4201 10253
spec 66 112 2276
spec 17709 17 17710
refl 523
law 17712
subst 17708 430 6872 17711 17713
subst 17707 10406 17393 17410 17714
refl 526
law 17716
subst 17706 523 17393 17715 17717
subst 17699 17700 17690 17705 17718
refl 527
law 17720
subst 17698 526 17690 17719 17721
subst 17689 17691 17476 17697 17722
refl 528
law 17724
subst 17688 527 17476 17723 17725
subst 17474 17662 17478 17686 17726
subst 17474 17478 17353 17661 17727
refl 529
law 17729
subst 17473 528 17353 17728 17730
subst 17349 17354 17343 17472 17731
subst 17348 529 17343 17732 17730
+ 17337 17393
+ 17334 17734
+ 9665 17735
+ 64 17736
+ 17 17737
+ 17 17355
+ 17359 17739
+ 17356 17740
+ 9710 17741
+ 6870 17742
+ 112 17743
= 17744 1
+ 17 17736
+ 64 17746
+ 112 17742
+ 6870 17748
= 17749 10428
= 17748 1
+ 17 17735
+ 9665 17752
+ 112 17741
+ 9710 17754
= 17755 9739
= 17754 1
+ 17 17734
+ 17334 17758
+ 112 17740
+ 17356 17760
= 17761 17383
= 17760 1
+ 17337 17394
+ 112 17739
+ 17359 17765
= 17766 17390
refl 17764
law 17768
subst 17767 17394 17339 17401 17769
+ 112 17390
+ 17359 113
= 17771 17772
spec 17398 17337 17399
spec 17773 17393 17774
subst 17763 17764 17340 17770 17775
refl 17759
law 17777
subst 17762 17758 17340 17776 17778
+ 112 17383
+ 17356 113
= 17780 17781
spec 17398 17334 17399
spec 17782 17734 17783
subst 17757 17759 17341 17779 17784
refl 17753
law 17786
subst 17756 17752 17341 17785 17787
+ 112 9739
+ 9710 113
= 17789 17790
spec 17398 9665 17399
spec 17791 17735 17792
subst 17751 17753 17342 17788 17793
refl 17747
law 17795
subst 17750 17746 17342 17794 17796
+ 112 10428
+ 6870 113
= 17798 17799
spec 17398 64 17399
spec 17800 17736 17801
subst 17745 17747 17343 17797 17802
= 17332 113
= 17331 1
+ 1 6904
+ 51 17806
* 17807 17393
+ 5 9675
+ 51 17809
* 17810 17739
= 17811 1
+ 9665 17502
+ 64 17813
+ 17393 17814
+ 9710 17504
+ 6870 17816
+ 17739 17817
= 17818 1
+ 17337 6872
+ 17334 17820
+ 9665 17821
+ 64 17822
+ 5 17823
+ 17359 17355
+ 17356 17825
+ 9710 17826
+ 6870 17827
+ 17 17828
= 17829 1
+ 5 17822
+ 64 17831
+ 17 17827
+ 6870 17833
= 17834 10428
= 17833 1
+ 5 17821
+ 9665 17837
+ 17 17826
+ 9710 17839
= 17840 9739
= 17839 1
+ 5 17820
+ 17334 17843
+ 17 17825
+ 17356 17845
= 17846 17383
+ 17 17390
+ 17359 25
= 17848 17849
spec 16979 17337 16980
spec 17850 6872 17851
refl 17844
law 17853
subst 17847 17843 17734 17852 17854
+ 17 17383
+ 17356 25
= 17856 17857
spec 16979 17334 16980
spec 17858 17820 17859
subst 17842 17844 17735 17855 17860
refl 17838
law 17862
subst 17841 17837 17735 17861 17863
+ 17 9739
+ 9710 25
= 17865 17866
spec 16979 9665 16980
spec 17867 17821 17868
subst 17836 17838 17736 17864 17869
refl 17832
law 17871
subst 17835 17831 17736 17870 17872
+ 17 10428
+ 6870 25
= 17874 17875
spec 16979 64 16980
spec 17876 17822 17877
subst 17830 17832 17737 17873 17878
+ 6872 17814
+ 5 17880
+ 17355 17817
+ 17 17882
= 17883 25
= 17882 1
+ 6872 17813
+ 64 17886
+ 17355 17816
+ 6870 17888
= 17889 10428
= 17888 1
+ 6872 17502
+ 9665 17892
+ 17355 17504
+ 9710 17894
= 17895 9739
= 17894 1
+ 6872 17337
+ 17334 17898
+ 17355 17359
+ 17356 17900
= 17901 17383
spec 17408 17337 17409
refl 17899
law 17904
subst 17902 17898 17820 17903 17905
+ 17355 17383
+ 17356 17406
= 17907 17908
+ 9677 8
+ 9677 1
+ 5 17911
= 17910 17912
all 17913
spec 34 6872 2276
spec 17914 17334 17915
spec 17909 17337 17916
subst 17897 17899 17821 17906 17917
refl 17893
law 17919
subst 17896 17892 17821 17918 17920
+ 17355 9739
+ 9710 17406
= 17922 17923
spec 17914 9665 17915
spec 17924 17502 17925
subst 17891 17893 17822 17921 17926
refl 17887
law 17928
subst 17890 17886 17822 17927 17929
+ 17355 10428
+ 6870 17406
= 17931 17932
spec 17914 64 17915
spec 17933 17813 17934
subst 17885 17887 17823 17930 17935
refl 17881
law 17937
subst 17884 17880 17823 17936 17938
+ 17739 1
+ 17 17406
= 17940 17941
spec 16657 6872 16658
spec 17942 17814 17943
subst 17819 17881 17824 17939 17944
subst 17819 17824 17737 17879 17945
* 51 17393
* 17806 17393
+ 17947 17948
* 51 17739
* 17809 17739
+ 17950 17951
= 17952 1
+ 17393 17948
+ 17739 17951
= 17955 17940
= 17951 1
+ 9665 17337
+ 17690 17958
+ 9710 17359
+ 17692 17960
= 17961 1
+ 17334 17958
+ 64 17963
+ 17356 17960
+ 6870 17965
= 17966 10428
+ 17356 9739
+ 9710 17383
= 17968 17969
+ 17445 1
+ 5 17971
= 17448 17972
all 17973
spec 34 17334 2276
spec 17974 9665 17975
spec 17970 17337 17976
refl 17964
law 17978
subst 17967 17963 17813 17977 17979
spec 17695 17958 17696
subst 17962 17964 17814 17980 17981
* 6904 17393
+ 17700 17983
* 5 17739
* 9675 17739
+ 17985 17986
= 17987 1
+ 17690 17983
+ 17692 17986
= 17990 17693
= 17986 1
* 6904 5
* 6904 6872
+ 17993 17994
* 9675 17
* 9675 17355
+ 17996 17997
= 17998 1
+ 9665 17994
+ 9710 17997
= 18001 9739
= 17997 1
* 112 6872
* 1 18004
* 127 17355
* 5 18006
= 18007 59
= 18006 1
* 430 112
* 4164 127
= 18011 10253
refl 18010
law 18013
subst 18012 430 6872 17711 18014
= 1 18011
* 4164 1
* 127 335
= 18017 18018
spec 10161 17 10162
spec 18019 112 18020
subst 18016 18010 18004 18021 18014
subst 18009 18010 17558 18015 18022
subst 18009 17558 17336 17572 18023
refl 18005
law 18025
subst 18008 18004 17336 18024 18026
* 9675 1
* 5 4201
= 18028 18029
spec 85 112 10209
spec 18030 6872 18031
subst 18003 18005 17337 18027 18032
refl 18000
law 18034
subst 18002 17994 17337 18033 18035
+ 1 17997
= 17998 18037
= 17996 1
* 1 148
* 5 146
= 18041 59
spec 17709 5 17710
refl 18040
law 18044
subst 18042 148 2861 18043 18045
spec 18030 5 18031
subst 18039 18040 9665 18046 18047
refl 17995
law 18049
subst 18038 17993 9665 18048 18050
subst 17999 18000 17958 18036 18051
* 9675 25
+ 17996 18028
= 18053 18054
* 6865 8
* 6865 5
* 6865 1
+ 18057 18058
= 18056 18059
all 18060
spec 74 6904 2276
spec 18061 5 18062
spec 18055 6872 18063
subst 17992 17995 17958 18052 18064
refl 17989
law 18066
subst 17991 17983 17958 18065 18067
+ 1 17986
= 17987 18069
refl 17984
law 18071
subst 18070 17700 17690 17705 18072
subst 17988 17989 17959 18068 18073
* 17809 1
+ 59 18028
= 18075 18076
spec 79 6904 16822
spec 18077 17393 18078
subst 17957 17984 17959 18074 18079
subst 17957 17959 17814 17982 18080
refl 17954
law 18082
subst 17956 17948 17814 18081 18083
+ 1 17951
= 17952 18085
= 17950 1
* 51 6872
+ 244 18088
* 51 17355
+ 2845 18090
= 18091 1
+ 5 18088
+ 17 18090
= 18094 25
spec 56 6872 2276
refl 18093
law 18097
subst 18095 18088 6872 18096 18098
+ 1 18090
= 18091 18100
refl 18089
law 18102
subst 18101 244 5 10493 18103
subst 18092 18093 17393 18099 18104
* 51 25
+ 2845 55
= 18106 18107
spec 10330 5 10331
spec 18108 6872 18109
subst 18087 18089 17393 18105 18110
refl 17949
law 18112
subst 18086 17947 17393 18111 18113
subst 17953 17954 17815 18084 18114
* 17810 1
+ 55 18075
= 18116 18117
spec 9099 17806 9100
spec 18118 17393 18119
subst 17812 17949 17815 18115 18120
subst 17812 17815 17737 17946 18121
* 17807 523
* 17810 17330
= 18124 18116
refl 18123
law 18126
subst 18125 523 17393 17715 18127
* 1 17330
= 17331 18129
= 741 1
+ 17806 51
+ 17809 51
= 18133 1
+ 51 6904
+ 1 18135
+ 5 313
= 18137 8738
spec 34 1 2276
spec 33 51 18139
spec 18138 6904 18140
+ 6904 51
+ 1 18142
+ 9675 51
+ 5 18144
= 18145 8
+ 9675 1
+ 1 9675
= 18147 18148
spec 15 6904 2276
spec 18149 51 18150
refl 18143
law 18152
subst 18146 18142 18135 18151 18153
+ 17809 1
+ 5 18147
= 18155 18156
spec 22 6904 16698
spec 18157 51 18158
subst 18134 18143 18136 18154 18159
subst 18134 18136 17807 18141 18160
s 17806
= 1 18133
+ 17806 0
s 18164
+ 17809 0
s 18166
= 18167 193
add0 17806
law 18169
refl 18165
law 18171
subst 18168 18164 17806 18170 18172
addS 17806 0
law 18174
subst 18134 18165 18162 18173 18175
refl 18132
law 18177
subst 18163 18132 18162 18176 18178
= 741 193
= 643 1
* 17477 1
* 16884 5
= 18183 1
+ 55 335
+ 244 17533
= 18186 1
+ 1 335
+ 5 17533
= 18189 8
spec 17709 1 17710
refl 18188
law 18192
subst 18190 335 6904 18191 18193
+ 1 17533
= 18186 18195
refl 18185
law 18197
subst 18196 55 1 10874 18198
subst 18187 18188 17806 18194 18199
* 16884 1
+ 55 4201
= 18201 18202
spec 9099 112 9100
spec 18203 1 18204
subst 18184 18185 17806 18200 18205
= 643 64
refl 385
law 18208
subst 18207 380 17477 17683 18209
subst 18181 18182 17806 18206 18210
refl 522
law 18212
subst 18180 385 17806 18211 18213
subst 18131 18162 18132 18179 18214
subst 18131 18132 17807 18161 18215
refl 524
law 18217
subst 18130 522 17807 18216 18218
subst 17805 18123 17808 18128 18219
subst 17805 17808 17737 18122 18220
refl 525
law 18222
subst 17804 524 17737 18221 18223
subst 17333 17738 17343 17803 18224
subst 17333 17343 529 17733 18225
gen 18226
gen 18227
gen 18228
gen 18229
mp 534 17329 18230
intro 18231
imp 501 16156
all 18233
imp 18234 89
all 18235
imp 18236 89
imp 204 18237
all 18238
spec 18238 1 2276
spec 92 1 2276
mp 92 18240 18241
intro 18242
imp 384 16156
all 18244
imp 18245 89
all 18246
imp 18247 89
imp 234 18248
imp 18238 18249
all 18250
imp 1234 512
all 18252
imp 18253 89
all 18254
imp 18255 89
imp 97 18256
ind 18238
* 6 112
s 18259
* 18260 1
* 264 0
s 18262
= 18261 18263
imp 18264 89
all 18265
imp 18266 89
imp 1234 18267
all 18268
spec 18254 0 2276
spec 181 1 2276
imp 97 186
imp 262 18272
all 13138
spec 125 193 2276
spec 18274 0 18275
spec 18273 1 18276
mp 1234 18277 2276
mp 97 18278 4652
mp 180 18271 18279
intro 18280
dne 18281
intro 18282
gen 18283
mp 18269 18270 18284
intro 18285
intro 18286
mp 18257 18258 18287
spec 15419 5 15420
mp 102 18289 15422
mp 234 18290 2276
mp 204 2276 18291
* 14911 17
s 18293
= 16166 18294
imp 18295 89
all 18296
imp 18297 89
imp 6388 18298
all 18299
imp 18300 89
all 18301
imp 18302 89
* 462 5
= 18304 16336
imp 18305 89
all 18306
imp 18307 89
imp 18308 89
all 18309
* 592 5
= 18311 16347
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
imp 6347 18318
imp 6180 18319
imp 14909 18320
imp 3358 18321
imp 14483 14959
imp 326 18323
all 18324
* 760 5
s 16372
= 18326 18327
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 234 18334
imp 2418 18335
imp 18325 18336
imp 14955 18337
all 18338
= 313 597
imp 18340 89
all 18341
imp 18342 89
= 59 765
imp 18344 89
all 18345
imp 18346 89
imp 445 18347
imp 326 18348
all 18349
* 793 5
* 14211 1
s 18352
= 18351 18353
imp 18354 89
all 18355
imp 18356 89
imp 18357 89
all 18358
imp 18359 89
imp 234 18360
imp 457 18361
imp 18350 18362
imp 18343 18363
all 18364
all 18365
spec 478 112 2276
spec 18366 17 18367
spec 18339 17 18368
spec 18322 5 18369
mp 441 18370 2276
mp 453 18371 2276
mp 2903 18372 2952
mp 815 18373 2276
= 7 638
imp 18375 89
all 18376
imp 18377 89
* 16477 17
s 18379
= 16509 18380
imp 18381 89
all 18382
imp 18383 89
imp 18378 18384
all 18385
imp 18386 89
all 18387
imp 18388 89
= 7 848
imp 18390 89
all 18391
imp 18392 89
* 15172 1
* 15203 17
s 18395
= 18394 18396
imp 18397 89
all 18398
imp 18399 89
imp 18393 18400
all 18401
imp 18402 89
all 18403
imp 18404 89
* 127 18380
+ 18406 17
* 16477 18407
s 18408
= 16509 18409
imp 18410 89
all 18411
imp 18412 89
imp 18378 18413
all 18414
* 17 16336
+ 18416 1
spec 18403 18417 2276
* 793 1
= 18419 5
imp 18420 89
all 18421
imp 18422 89
s 16582
* 16215 18424
* 112 18424
+ 18426 5
* 14911 18427
s 18428
= 1 18409
* 16477 1
s 18431
* 127 18432
+ 18433 1
* 16477 18434
s 18435
* 16479 18432
= 18436 18437
* 15203 1
s 18439
* 5 18440
+ 18441 1
* 15203 18442
s 18443
* 15203 5
s 18445
* 18446 18440
= 18444 18447
all 18448
spec 489 14911 2276
spec 18449 112 18450
spec 18438 5 18451
refl 18429
law 18453
subst 18430 18429 18425 18452 18454
imp 4977 89
* 16479 18380
= 16509 18457
imp 18458 89
all 18459
imp 18460 89
* 15203 446
s 18462
= 18419 18463
imp 18464 89
all 18465
imp 18466 89
* 18463 5
= 18419 18468
imp 18469 89
all 18470
imp 18471 89
imp 18467 18472
= 16429 17
imp 18474 89
all 18475
imp 18476 89
= 16429 69
imp 18478 89
all 18479
imp 18480 89
imp 18477 18481
all 18482
* 193 590
s 18484
spec 346 18485 2276
spec 18483 16215 18486
spec 18473 18424 18487
= 7 446
imp 18489 89
all 18490
imp 18491 89
= 18394 18463
imp 18493 89
all 18494
imp 18495 89
imp 16506 18496
spec 18497 1 2276
spec 210 1 2276
spec 209 127 18499
spec 349 1 2276
spec 348 127 18501
mp 18378 18502 2276
mp 4119 18500 18503
mp 18456 18504 2276
mp 18492 18498 18505
mp 16513 18488 18506
mp 18461 2276 18507
intro 18508
* 15203 112
s 18510
* 18463 18511
= 18394 18512
imp 18513 89
all 18514
imp 18515 89
subst 2341 1 127 2276 2343
* 848 765
s 18518
* 18519 1
= 18520 5
imp 18521 89
all 18522
imp 18523 89
* 18424 16215
= 1 18457
* 16479 1
* 1 16479
= 18527 18528
spec 66 16215 2276
spec 18529 18424 18530
refl 18425
law 18532
subst 18526 18425 18525 18531 18533
* 14181 1
= 18535 18380
imp 18536 89
all 18537
imp 18538 89
= 18520 18511
imp 18540 89
all 18541
imp 18542 89
* 18511 5
= 18520 18544
imp 18545 89
all 18546
imp 18547 89
imp 18543 18548
* 942 798
s 18550
* 18551 1
= 18552 17
imp 18553 89
all 18554
imp 18555 89
= 18552 69
imp 18557 89
all 18558
imp 18559 89
imp 18556 18560
all 18561
spec 346 14152 2276
spec 18562 18424 18563
spec 18549 16215 18564
* 14152 17
= 18566 18424
spec 18537 17 2276
mp 18567 18568 2276
intro 18569
mp 18539 18565 18570
subst 18524 18525 18425 18534 18571
subst 18516 127 1 18517 18572
mp 18461 2276 18573
intro 18574
mp 18456 18509 18575
intro 18576
dne 18577
subst 18423 18425 18429 18455 18578
intro 18579
gen 18580
mp 18415 18418 18581
intro 18582
mp 18405 2276 18583
intro 18584
gen 18585
mp 18307 2276 18586
intro 18587
dne 18588
mp 18389 2276 18589
intro 18590
gen 18591
mp 18310 18374 18592
intro 18593
dne 18594
mp 18303 2276 18595
intro 18596
gen 18597
mp 18236 18292 18598
intro 18599
dne 18600
intro 18601
intro 18602
gen 18603
mp 18251 18288 18604
mp 18239 18243 18605
intro 18606
intro 18607
gen 18608
gen 18609
mp 521 18232 18610
intro 18611
s 148
* 17 18613
+ 18614 5
* 112 18615
s 18616
= 18617 1
* 17 17
* 5 18619
* 1 18620
+ 2896 6870
+ 18621 18622
+ 51 18623
s 430
* 18625 18613
= 1 18626
= 18626 1
+ 51 6870
+ 51 2896
* 18629 18630
+ 51 6872
+ 51 2861
* 18632 18633
= 18634 1
+ 18621 6870
+ 18630 18636
* 5 17336
+ 18638 6872
+ 18633 18639
= 18640 1
+ 2896 18636
+ 51 18642
+ 2861 18639
+ 51 18644
= 18645 313
+ 18638 1
+ 2861 18647
+ 18638 2862
= 18648 18649
+ 2871 8
+ 5 2876
= 18651 18652
all 18653
spec 34 2896 2276
spec 18654 18621 18655
spec 18650 6870 18656
refl 18643
law 18658
subst 18646 18642 18623 18657 18659
+ 18633 1
+ 51 2862
= 18661 18662
spec 8740 2896 8741
spec 18663 18636 18664
subst 18641 18643 18624 18660 18665
* 51 18630
* 6870 18630
+ 18667 18668
* 51 18633
* 6872 18633
+ 18670 18671
= 18672 1
+ 18630 18668
+ 18633 18671
= 18675 18661
= 18671 1
+ 6870 18621
+ 6872 1
+ 1 6872
= 18679 18680
spec 15 6870 2276
spec 18681 18621 18682
* 6870 2896
+ 17629 18684
* 6872 51
* 6872 2861
+ 18686 18687
= 18688 1
+ 6870 18684
+ 6872 18687
= 18691 18679
= 18687 1
* 1 18619
* 5 18694
* 5 17335
* 17 18696
= 18697 1
* 64 18619
spec 10396 18619 10397
* 59 18619
* 69 17335
* 1 17335
= 18702 18703
refl 18701
law 18705
subst 18704 59 64 3422 18706
= 1 18702
spec 84 18619 10443
subst 18708 18701 18695 18709 18706
subst 18698 18701 18699 18707 18710
subst 18698 18699 18621 18700 18711
* 17 2896
* 5 18713
* 112 2861
* 17 18715
= 18716 70
= 18715 1
* 2896 17
* 2861 1
* 5 335
= 18720 18721
spec 85 17 10209
spec 18722 17 18723
* 70 17
* 148 112
= 18726 6904
spec 6927 1 6928
refl 18725
law 18729
subst 18727 70 2896 18728 18730
= 1 18726
spec 17569 1 17570
spec 6895 17 18733
subst 18732 18725 18713 18734 18730
subst 18718 18725 18719 18731 18735
subst 18718 18719 18694 18724 18736
refl 18714
law 18738
subst 18717 18713 18694 18737 18739
spec 6938 2896 6939
subst 18693 18714 18695 18740 18741
subst 18693 18695 18621 18712 18742
refl 18690
law 18744
subst 18692 18684 18621 18743 18745
+ 1 18687
= 18688 18747
spec 53 6870 2276
refl 18685
law 18750
subst 18748 17629 6870 18749 18751
subst 18689 18690 18678 18746 18752
* 6872 313
+ 18686 6936
= 18754 18755
* 17355 8
* 17355 5
+ 18758 17563
= 18757 18759
all 18760
spec 74 6870 2276
spec 18761 51 18762
spec 18756 2896 18763
subst 18677 18685 18678 18753 18764
subst 18677 18678 18636 18683 18765
refl 18674
law 18767
subst 18676 18668 18636 18766 18768
+ 1 18671
= 18672 18770
= 18670 1
* 51 51
* 51 2896
+ 18773 18774
* 51 2861
+ 18773 18776
= 18777 1
+ 51 18774
+ 51 18776
= 18780 313
spec 56 2896 2276
refl 18779
law 18783
subst 18781 18774 2896 18782 18784
+ 1 18776
= 18777 18786
spec 56 51 2276
refl 18775
law 18789
subst 18787 18773 51 18788 18790
subst 18778 18779 18630 18785 18791
* 51 313
+ 18773 55
= 18793 18794
spec 10330 51 10331
spec 18795 2896 18796
subst 18772 18775 18630 18792 18797
refl 18669
law 18799
subst 18771 18667 18630 18798 18800
subst 18673 18674 18637 18769 18801
* 18632 1
+ 55 6936
= 18803 18804
spec 9099 6870 9100
spec 18805 18630 18806
subst 18635 18669 18637 18802 18807
subst 18635 18637 18624 18666 18808
* 18629 480
* 18632 18613
= 18811 18803
= 18613 1
+ 2896 51
+ 1 2861
= 2862 18815
spec 15 2896 2276
spec 18816 51 18817
s 2896
+ 2861 51
= 1 18820
= 18820 1
+ 2896 0
s 18823
+ 2861 0
s 18825
= 18826 193
add0 2896
law 18828
refl 18824
law 18830
subst 18827 18823 2896 18829 18831
addS 2896 0
law 18833
subst 18822 18824 18819 18832 18834
refl 18814
law 18836
subst 18821 18814 18819 18835 18837
= 18613 193
refl 480
law 18840
subst 18839 70 2896 18728 18841
subst 18813 18819 18814 18838 18842
subst 18813 18814 18630 18818 18843
refl 18810
law 18845
subst 18812 480 18630 18844 18846
* 1 18613
= 18626 18848
= 18625 1
+ 6870 51
spec 18681 51 18682
s 6870
+ 6872 51
= 1 18854
= 18854 1
+ 6870 0
s 18857
+ 6872 0
s 18859
= 18860 193
add0 6870
law 18862
refl 18858
law 18864
subst 18861 18857 6870 18863 18865
addS 6870 0
law 18867
subst 18856 18858 18853 18866 18868
refl 18851
law 18870
subst 18855 18851 18853 18869 18871
= 18625 193
refl 485
law 18874
subst 18873 69 6870 6929 18875
subst 18850 18853 18851 18872 18876
subst 18850 18851 18629 18852 18877
refl 486
law 18879
subst 18849 485 18629 18878 18880
subst 18628 18810 18631 18847 18881
subst 18628 18631 18624 18809 18882
subst 18627 486 18624 18883 18880
+ 18623 51
+ 2861 6872
+ 18638 18886
+ 18887 51
= 18888 1
+ 51 18622
+ 18621 18890
+ 18638 313
+ 51 18647
= 18892 18893
* 17 17358
+ 18895 8
+ 18895 1
+ 5 18897
= 18896 18898
all 18899
spec 34 18621 2276
spec 18900 51 18901
spec 18894 18622 18902
+ 18622 51
+ 18621 18904
+ 18886 51
+ 18638 18906
= 18907 18647
= 18906 1
+ 2896 18629
+ 2861 313
= 18911 18662
spec 18654 51 18655
spec 18912 6870 18913
+ 2896 18851
+ 2861 18854
= 18916 2862
refl 18915
law 18918
subst 18917 18851 18629 18852 18919
+ 18886 1
+ 2861 18679
= 18921 18922
+ 2871 5
+ 18924 1
= 18925 18651
all 18926
spec 23 2896 2276
spec 18927 6870 18928
spec 18923 51 18929
subst 18909 18915 18910 18920 18930
subst 18909 18910 18890 18914 18931
refl 18905
law 18933
subst 18908 18904 18890 18932 18934
+ 18887 1
+ 18638 18921
= 18936 18937
+ 18895 5
+ 18939 1
= 18940 18896
all 18941
spec 23 18621 2276
spec 18942 18622 18943
spec 18938 51 18944
subst 18889 18905 18891 18935 18945
subst 18889 18891 18624 18903 18946
s 18623
= 1 18888
+ 18623 0
s 18950
+ 18887 0
s 18952
= 18953 193
add0 18623
law 18955
refl 18951
law 18957
subst 18954 18950 18623 18956 18958
addS 18623 0
law 18960
subst 18889 18951 18948 18959 18961
refl 18885
law 18963
subst 18949 18885 18948 18962 18964
= 18617 193
= 18616 1
* 1 6870
+ 18968 5
+ 1 18969
* 17 18970
* 5 6872
+ 18972 17
+ 5 18973
* 112 18974
= 18975 1
* 17 18969
+ 70 18977
* 112 18973
+ 148 18979
= 18980 1
+ 2896 18977
+ 2861 18979
= 18983 2862
= 18979 1
* 17 18968
+ 18986 69
* 112 18972
+ 18988 430
= 18989 1
+ 18621 69
+ 18638 430
= 18992 18647
refl 18991
law 18994
subst 18993 69 6870 6929 18995
+ 1 430
= 18989 18997
= 18988 1
* 17 6870
* 1 19000
* 5 18004
= 19002 59
= 18004 1
* 6870 17
spec 6938 17 6939
* 69 17
= 18010 6904
refl 19007
law 19009
subst 19008 69 6870 6929 19010
= 1 18010
* 430 1
* 112 70
= 19013 19014
spec 17569 5 17570
spec 19015 17 19016
subst 19012 19007 19000 19017 19010
subst 19004 19007 19005 19011 19018
subst 19004 19005 18620 19006 19019
refl 19001
law 19021
subst 19003 19000 18620 19020 19022
* 2896 6870
spec 18722 6870 18723
* 70 6870
* 148 6872
= 19027 17334
refl 19026
law 19029
subst 19028 70 2896 18728 19030
= 1 19027
spec 6895 6870 18733
subst 19032 19026 18986 19033 19030
subst 18999 19026 19024 19031 19034
subst 18999 19024 19001 19025 19035
subst 18999 19001 18621 19023 19036
refl 18987
law 19038
subst 18998 18986 18621 19037 19039
subst 18990 18991 18636 18996 19040
+ 18972 1
* 112 19042
+ 18988 335
= 19043 19044
spec 17536 18968 17537
spec 19045 5 19046
subst 18985 18987 18636 19041 19047
refl 18982
law 19049
subst 18984 18977 18636 19048 19050
+ 1 18979
= 18980 19052
refl 18978
law 19054
subst 19053 70 2896 18728 19055
subst 18981 18982 18642 19051 19056
spec 17536 1 17537
spec 10855 18969 19058
subst 18976 18978 18642 19057 19059
subst 18976 18642 18623 18657 19060
= 18616 335
= 18615 1
+ 18969 1
+ 18973 5
= 19065 1
+ 18968 13
+ 18972 8
+ 5 19042
= 19068 19069
* 17 17355
+ 19071 8
+ 19071 1
+ 5 19073
= 19072 19074
all 19075
spec 34 18968 2276
spec 19076 1 19077
spec 19070 5 19078
+ 18968 8
+ 18972 18
= 19081 19042
refl 19080
law 19083
subst 19082 8 13 16937 19084
+ 18973 1
+ 18972 25
= 19086 19087
+ 19071 5
+ 19089 1
= 19090 19072
all 19091
spec 23 18968 2276
spec 19092 5 19093
spec 19088 1 19094
subst 19066 19080 19067 19085 19095
subst 19066 19067 18970 19079 19096
= 18615 13
= 18614 1
* 5 18630
* 17 18633
= 19101 1
+ 5 18968
spec 16129 18968 16130
* 5 2896
+ 6787 19105
* 17 2861
+ 16751 19107
= 19108 1
+ 5 19105
+ 17 19107
= 19111 25
= 19107 1
* 64 17
spec 10396 17 10397
* 59 17
* 69 112
= 19117 6904
refl 19116
law 19119
subst 19118 59 64 3422 19120
= 1 19117
spec 84 17 10443
subst 19122 19116 19105 19123 19120
subst 19113 19116 19114 19121 19124
subst 19113 19114 18968 19115 19125
refl 19110
law 19127
subst 19112 19105 18968 19126 19128
+ 1 19107
= 19108 19130
refl 19106
law 19132
subst 19131 6787 5 16769 19133
subst 19109 19110 19103 19129 19134
spec 16776 2896 16777
subst 19102 19106 19103 19135 19136
subst 19102 19103 18969 19104 19137
= 18614 70
refl 481
law 19140
subst 19139 480 18630 18844 19141
subst 19099 19100 18969 19138 19142
refl 482
law 19144
subst 19098 481 18969 19143 19145
subst 19063 19064 18970 19097 19146
refl 483
law 19148
subst 19062 482 18970 19147 19149
subst 18967 18971 18623 19061 19150
refl 484
law 19152
subst 18966 483 18623 19151 19153
subst 18618 18948 18885 18965 19154
subst 18618 18885 18624 18947 19155
subst 18618 18624 486 18884 19156
gen 19157
gen 19158
gen 19159
mp 490 18612 19160
intro 19161
* 13542 5
* 14152 1
s 19164
= 19163 19165
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
all 19170
imp 19171 89
= 58 446
imp 19173 89
all 19174
spec 14908 193 2276
spec 317 1 2276
mp 317 19176 19177
imp 710 186
imp 14776 19179
spec 18274 17 18275
spec 19180 112 19181
+ 193 5
= 19183 17
spec 499 5 2276
+ 6 17
= 19186 1
+ 51 13
+ 168 5
= 1 19189
= 19189 1
+ 51 17
+ 19192 5
= 19193 1
+ 51 18
= 19195 313
refl 8738
law 19197
subst 19196 8 13 16937 19198
+ 19192 1
+ 51 25
= 19200 19201
spec 8740 5 8741
spec 19202 1 19203
subst 19194 8738 19188 19199 19204
= 19189 13
= 168 1
+ 5 51
spec 16129 51 16130
+ 17 51
= 1 19210
= 19210 1
s 6571
s 6573
= 19214 193
refl 19213
law 19216
subst 19215 6571 5 6782 19217
addS 5 0
law 19219
subst 19212 19213 6 19218 19220
refl 19208
law 19222
subst 19211 19208 6 19221 19223
subst 19207 19208 8736 19209 19224
refl 7
law 19226
subst 19206 6 8736 19225 19227
subst 19191 8737 19188 19205 19228
subst 19190 7 19188 19229 19227
+ 313 5
spec 8740 1 8741
spec 8739 5 19232
= 19186 42
= 6 1
+ 1 51
spec 15 1 2276
spec 14 51 19237
= 1 19208
= 19208 1
+ 1 0
s 19241
= 19213 193
add0 1
law 19244
refl 19242
law 19246
subst 19243 19241 1 19245 19247
addS 1 0
law 19249
subst 19240 19242 193 19248 19250
refl 19236
law 19252
subst 19239 19236 193 19251 19253
subst 19235 19236 313 19238 19254
refl 19183
law 19256
subst 19234 193 313 19255 19257
subst 19187 19231 19188 19233 19258
subst 19187 19188 7 19230 19259
subst 19187 7 17 2276 19260
mp 19184 19185 19261
intro 19262
mp 501 19182 19263
mp 1770 19264 2276
mp 6347 19178 19265
* 15054 5
s 18535
= 19267 19268
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
* 13542 1
* 13541 13541
* 13541 19277
s 19278
= 19276 19279
imp 19280 89
all 19281
= 313 13541
imp 19283 89
all 19284
imp 19285 89
spec 428 458 2276
spec 7721 446 7722
mp 7711 19288 7724
mp 14955 19289 2276
mp 19286 19287 19290
* 638 765
s 19292
* 19293 5
s 18520
= 19294 19295
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
* 636 17
* 636 15053
* 19303 19304
+ 19305 5
* 15054 19306
= 19307 19268
imp 19308 89
all 19309
imp 19310 89
* 380 13541
* 11779 19312
+ 19313 1
spec 19300 19314 2276
* 13542 19314
* 14152 19313
s 19317
= 19316 19318
spec 19309 19313 2276
= 19307 1
* 13542 19313
+ 19322 19276
* 15054 19305
+ 19324 19267
= 19325 1
+ 19322 19279
* 15053 15053
* 15053 19328
s 19329
+ 19324 19330
= 19331 1
* 591 19313
s 19333
+ 19322 19334
* 14090 19305
s 19336
+ 19324 19337
= 19338 1
+ 13542 591
* 19340 19313
s 19341
+ 15054 14090
* 19343 19305
s 19344
* 1 19305
s 19346
= 19345 19347
= 1 14181
= 14181 1
+ 380 168
* 19351 590
s 19352
+ 636 380
* 19354 597
s 19355
= 19356 1
+ 13541 591
s 19358
= 1 19343
+ 15054 1
+ 15053 1
s 19362
= 19361 19363
spec 11 13541 2276
spec 19364 591 19365
refl 19340
law 19367
subst 19360 19340 19359 19366 19368
= 19356 193
* 19354 1
+ 646 385
= 19371 19372
+ 638 5
* 19374 1
+ 7853 59
= 19375 19376
all 19377
spec 80 380 2276
spec 19378 168 19379
spec 19373 590 19380
refl 19353
law 19382
subst 19370 19352 19358 19381 19383
subst 19357 19359 19340 19369 19384
s 7520
= 14181 19386
s 1455
= 1 19354
addS 380 17
law 19390
refl 19351
law 19392
subst 19389 19351 19388 19391 19393
= 638 193
+ 636 112
= 1 19396
refl 1455
law 19398
subst 19397 1455 127 2276 19399
refl 636
law 19401
subst 19395 127 1455 19400 19402
subst 16905 19388 19351 19394 19403
refl 14152
law 19405
subst 19387 636 19351 19404 19406
subst 19350 19353 19340 19385 19407
subst 19349 14152 19340 19408 19406
refl 19342
law 19410
subst 19348 19340 14152 19409 19411
+ 19322 19333
s 19413
+ 19324 19336
s 19415
= 19416 193
= 1 19344
* 19343 1
* 15054 1
* 14090 1
+ 19420 19421
= 19419 19422
+ 19293 5
* 19424 1
* 19293 1
+ 19426 59
= 19425 19427
all 19428
spec 80 13542 2276
spec 19429 591 19430
spec 19423 19313 19431
refl 19341
law 19433
subst 19418 19341 19413 19432 19434
refl 19414
law 19436
subst 19417 19413 19341 19435 19437
addS 19322 19333
law 19439
subst 19339 19414 19342 19438 19440
subst 19339 19342 19318 19412 19441
+ 19324 193
= 19331 19443
= 1 19336
= 19336 1
* 168 11779
* 590 19312
* 19447 19448
* 597 19304
* 1 19450
= 19451 19329
* 380 19303
= 1 19453
= 19453 1
* 380 278
* 636 13307
= 19457 646
refl 19456
law 19459
subst 19458 278 590 2276 19460
+ 18972 2861
+ 6870 19462
+ 5 19463
= 1 19457
= 19457 1
+ 5 6870
* 17477 19467
* 16884 17338
= 19469 1
+ 19467 19462
+ 17338 1
+ 17 18679
= 19472 19473
spec 16657 6870 16658
spec 19474 19462 19475
* 51 19467
* 112 19467
+ 19477 19478
* 51 17338
* 127 17338
+ 19480 19481
= 19482 1
+ 19467 19478
+ 17338 19481
= 19485 19472
= 19481 1
+ 2861 18972
+ 1 2871
= 2876 19489
spec 15 2861 2276
spec 19490 18972 19491
* 112 6870
+ 148 19493
* 127 6872
+ 146 19495
= 19496 1
+ 2861 19493
+ 2871 19495
= 19499 2876
= 19495 1
* 5 430
* 17 4164
= 19503 70
refl 19502
law 19505
subst 19504 430 6872 17711 19506
* 2861 17
* 2871 1
* 17 4201
= 19509 19510
spec 6896 112 6897
spec 19511 17 19512
* 148 17
* 146 112
= 19515 6904
refl 19514
law 19517
subst 19516 148 2861 18043 19518
= 1 19515
* 146 1
* 127 70
= 19521 19522
spec 10161 5 10162
spec 19523 17 19524
subst 19520 19514 19493 19525 19518
subst 19501 19514 19508 19519 19526
subst 19501 19508 19502 19513 19527
subst 19501 19502 18972 19507 19528
refl 19498
law 19530
subst 19500 19493 18972 19529 19531
+ 1 19495
= 19496 19533
refl 19494
law 19535
subst 19534 148 2861 18043 19536
subst 19497 19498 19488 19532 19537
* 127 25
+ 146 4201
= 19539 19540
* 446 8
+ 6900 10212
= 19542 19543
all 19544
spec 74 112 2276
spec 19545 5 19546
spec 19541 6870 19547
subst 19487 19494 19488 19538 19548
subst 19487 19488 19462 19492 19549
refl 19484
law 19551
subst 19486 19478 19462 19550 19552
+ 1 19481
= 19482 19554
= 19480 1
* 51 6870
+ 244 19557
+ 2845 18088
= 19559 1
+ 5 19557
+ 17 18088
= 19562 25
spec 56 6870 2276
refl 19561
law 19565
subst 19563 19557 6870 19564 19566
+ 1 18088
= 19559 19568
refl 19558
law 19570
subst 19569 244 5 10493 19571
subst 19560 19561 19467 19567 19572
spec 18108 6870 18109
subst 19556 19558 19467 19573 19574
refl 19479
law 19576
subst 19555 19477 19467 19575 19577
subst 19483 19484 19471 19553 19578
spec 18203 19467 18204
subst 19470 19479 19471 19579 19580
subst 19470 19471 19464 19476 19581
* 17477 278
* 16884 13307
= 19584 18201
= 13307 1
* 19192 5
* 17477 17
= 19588 1
+ 244 69
+ 2845 430
= 19591 1
+ 5 69
+ 17 430
= 19594 25
refl 19593
law 19596
subst 19595 69 6870 6929 19597
= 19591 18997
refl 19590
law 19600
subst 19599 244 5 10493 19601
subst 19592 19593 19467 19598 19602
= 18182 18185
spec 9099 17 9100
spec 19604 5 19605
subst 19589 19590 19467 19603 19606
= 13307 2896
= 380 1
spec 14591 51 14592
= 1 17666
= 17666 1
= 17670 193
add0 17
law 19614
refl 19214
law 19616
subst 19613 6573 17 19615 19617
addS 17 0
law 19619
subst 19612 19214 168 19618 19620
refl 19210
law 19622
subst 19611 19210 168 19621 19623
subst 19609 19210 19192 19610 19624
refl 278
law 19626
subst 19608 168 19192 19625 19627
subst 19586 19587 19467 19607 19628
refl 19583
law 19630
subst 19585 278 19467 19629 19631
* 1 13307
= 19457 19633
subst 19634 380 17477 17683 19460
subst 19466 19583 19468 19632 19635
subst 19466 19468 19464 19582 19636
subst 19465 19456 19464 19637 19460
+ 5 2861
* 19192 19639
+ 17 2871
* 17477 19641
= 19642 1
+ 6870 18972
+ 19639 19644
+ 6872 19071
+ 19641 19646
= 19647 1
+ 2861 19644
+ 5 19649
+ 2871 19646
+ 17 19651
= 19652 25
= 19651 1
+ 6870 19488
+ 2871 19071
+ 6872 19656
= 19657 18679
refl 19655
law 19659
subst 19658 19488 19462 19492 19660
+ 2871 18679
+ 6872 2876
= 19662 19663
+ 9666 8
+ 9666 1
+ 5 19666
= 19665 19667
all 19668
spec 34 2861 2276
spec 19669 6870 19670
spec 19664 18972 19671
subst 19654 19655 19463 19661 19672
refl 19650
law 19674
subst 19653 19649 19463 19673 19675
+ 19641 1
+ 17 2876
= 19677 19678
spec 16657 2861 16658
spec 19679 19644 19680
subst 19648 19650 19464 19676 19681
* 51 19639
* 17 19639
+ 19683 19684
* 51 19641
* 112 19641
+ 19686 19687
= 19688 1
+ 19639 19684
+ 19641 19687
= 19691 19677
= 19687 1
+ 69 19107
* 112 2871
+ 430 19695
= 19696 1
+ 6870 19107
+ 6872 19695
= 19699 18679
= 19695 1
* 6870 112
spec 6938 112 6939
* 430 127
= 19704 10253
refl 19117
law 19706
subst 19705 69 6870 6929 19707
= 1 19704
spec 19015 112 19016
subst 19709 19117 19107 19710 19707
subst 19701 19117 19702 19708 19711
subst 19701 19702 18972 19703 19712
refl 19698
law 19714
subst 19700 19107 18972 19713 19715
+ 1 19695
= 19696 19717
refl 19694
law 19719
subst 19718 69 6870 6929 19720
subst 19697 19698 19644 19716 19721
* 112 25
+ 430 335
= 19723 19724
spec 17536 5 17537
spec 19725 2861 19726
subst 19693 19694 19644 19722 19727
refl 19690
law 19729
subst 19692 19684 19644 19728 19730
+ 1 19687
= 19688 19732
= 19686 1
+ 244 18776
* 51 2871
+ 2845 19736
= 19737 1
+ 5 18776
+ 17 19736
= 19740 25
spec 56 2861 2276
refl 19739
law 19743
subst 19741 18776 2861 19742 19744
+ 1 19736
= 19737 19746
refl 19735
law 19748
subst 19747 244 5 10493 19749
subst 19738 19739 19639 19745 19750
spec 18108 2861 18109
subst 19734 19735 19639 19751 19752
refl 19685
law 19754
subst 19733 19683 19639 19753 19755
subst 19689 19690 19645 19731 19756
spec 19604 19639 19605
subst 19643 19685 19645 19757 19758
subst 19643 19645 19464 19682 19759
* 19192 11779
* 17477 19303
= 19762 18182
= 19303 1
* 17477 5
* 16884 17
= 19766 1
+ 244 148
+ 2845 146
= 19769 1
+ 5 148
+ 17 146
= 19772 25
refl 19771
law 19774
subst 19773 148 2861 18043 19775
+ 1 146
= 19769 19777
refl 19768
law 19779
subst 19778 244 5 10493 19780
subst 19770 19771 19639 19776 19781
spec 18203 5 18204
subst 19767 19768 19639 19782 19783
= 19303 2896
refl 11779
law 19786
subst 19785 380 17477 17683 19787
subst 19764 19765 19639 19784 19788
refl 19761
law 19790
subst 19763 11779 19639 19789 19791
* 1 19303
= 19453 19793
refl 19447
law 19795
subst 19794 168 19192 19625 19796
subst 19455 19761 19640 19792 19797
subst 19455 19640 19464 19760 19798
subst 19455 19464 19456 19638 19799
subst 19455 19456 13541 19461 19800
subst 19454 19447 13541 19801 19796
* 15053 1
= 19803 19329
= 1 19450
= 19450 1
* 590 380
* 19807 13541
* 597 636
* 19809 15053
* 1 15053
= 19810 19811
spec 7534 380 7535
refl 19808
law 19814
subst 19812 19807 13541 19813 19815
= 1 19810
* 19809 1
* 597 646
= 19818 19819
spec 7565 380 7566
spec 19820 13541 19821
subst 19817 19808 19448 19822 19815
subst 19806 19808 19277 19816 19823
refl 19448
law 19825
subst 19805 19448 19277 19824 19826
refl 19278
law 19828
subst 19804 19277 19448 19827 19829
subst 19452 13541 19447 19802 19830
* 19303 1
* 14090 19832
* 19453 6853
= 19833 19834
* 14136 59
* 643 10708
= 19836 19837
all 19838
* 9013 59
* 1376 70
= 19840 19841
all 19842
all 19843
spec 436 168 2276
spec 19844 590 19845
spec 19839 11779 19846
spec 19835 19312 19847
subst 19446 19449 19278 19831 19848
refl 19333
law 19850
subst 19445 19333 19278 19849 19851
refl 19327
law 19853
subst 19444 19278 19333 19852 19854
subst 19332 19335 19318 19442 19855
+ 19324 1
= 19325 19857
refl 19323
law 19859
subst 19858 19276 19279 2276 19860
subst 19326 19327 19318 19856 19861
+ 19305 1
* 15054 19863
+ 19324 19420
= 19864 19865
* 19293 8
+ 19294 19426
= 19867 19868
all 19869
spec 74 13542 2276
spec 19870 19313 19871
spec 19866 1 19872
subst 19321 19323 19318 19862 19873
mp 19319 19320 19874
intro 19875
mp 19311 19315 19876
intro 19877
mp 19302 2276 19878
intro 19879
gen 19880
mp 19282 19291 19881
intro 19882
dne 19883
mp 19275 2276 19884
intro 19885
gen 19886
mp 19175 19266 19887
intro 19888
dne 19889
mp 19172 2276 19890
intro 19891
gen 19892
mp 233 2276 19893
intro 19894
dne 19895
intro 19896
intro 19897
intro 19898
intro 19899
gen 19900
gen 19901
gen 19902
gen 19903
mp 479 19162 19904
intro 19905
* 4164 69
= 19907 1
* 112 83
* 112 69
* 127 19910
= 19911 1
* 112 10395
* 146 148
= 1 19914
spec 19523 70 19524
refl 432
law 19917
subst 19915 432 19913 19916 19918
= 19911 4201
= 19910 1
* 17 148
= 1 19922
= 19922 1
= 19922 70
refl 10395
law 19926
subst 19925 70 2896 18728 19927
subst 19924 19105 18968 19126 19928
subst 19923 10395 18968 19929 19927
* 17 64
= 19493 1
* 1 69
= 19502 59
refl 19933
law 19935
subst 19934 69 6870 6929 19936
* 2896 5
spec 18722 5 18723
* 70 5
= 19514 2896
refl 19940
law 19942
subst 19941 70 2896 18728 19943
= 1 19514
spec 6895 5 18733
subst 19945 19940 19931 19946 19943
subst 19932 19940 19938 19944 19947
subst 19932 19938 19933 19939 19948
subst 19932 19933 18968 19937 19949
= 19910 335
refl 83
law 19952
subst 19951 59 64 3422 19953
subst 19921 19931 18968 19950 19954
subst 19921 18968 10395 19930 19955
refl 19909
law 19957
subst 19920 83 10395 19956 19958
subst 19912 19913 432 19919 19959
spec 18019 59 18020
subst 19908 19909 432 19960 19961
gen 19962
gen 19963
gen 19964
gen 19965
mp 437 19906 19966
intro 19967
spec 419 1 2276
mp 326 19969 2276
* 17 18619
s 19971
= 1403 19972
imp 19973 89
all 19974
imp 19975 89
s 59
* 6 19977
= 19978 423
spec 19974 19977 2276
s 64
* 193 19981
* 1 1
* 1 19983
s 19984
= 19982 19985
subst 2960 5 193 2276 3333
* 6 5
s 19988
* 13778 19989
= 19990 1
+ 19983 19984
+ 19983 19992
+ 19983 19993
+ 1 19994
+ 1 19995
+ 1 19996
+ 51 19997
+ 51 19998
* 193 193
* 193 20000
s 20001
* 6 6
* 6 20003
s 20004
= 1 20005
= 20005 1
+ 19998 51
+ 421 422
+ 421 20009
+ 421 20010
+ 5 20011
+ 5 20012
+ 5 20013
+ 51 20014
+ 20015 51
= 20016 1
+ 19997 51
+ 51 20018
+ 20014 51
+ 51 20020
= 20021 313
= 20020 1
+ 51 19996
+ 1 20024
spec 18138 19996 18140
+ 19996 51
+ 1 20027
+ 20013 51
+ 5 20029
= 20030 8
= 20029 1
+ 51 19995
+ 1 20033
spec 18138 19995 18140
+ 19995 51
+ 1 20036
+ 20012 51
+ 5 20038
= 20039 8
= 20038 1
+ 51 19994
+ 1 20042
spec 18138 19994 18140
+ 19994 51
+ 1 20045
+ 20011 51
+ 5 20047
= 20048 8
= 20047 1
+ 51 19993
+ 19983 20051
+ 421 313
+ 421 1
+ 51 20054
= 20053 20055
+ 18619 8
+ 18619 1
+ 5 20058
= 20057 20059
all 20060
spec 34 19983 2276
spec 20061 51 20062
spec 20056 19993 20063
+ 19993 51
+ 19983 20065
+ 20010 51
+ 421 20067
= 20068 20054
= 20067 1
+ 51 19992
+ 19983 20071
spec 20056 19992 20063
+ 19992 51
+ 19983 20074
+ 20009 51
+ 421 20076
= 20077 20054
= 20076 1
+ 51 19984
+ 19983 20080
spec 20056 19984 20063
+ 19984 51
+ 19983 20083
+ 422 51
+ 421 20085
= 20086 20054
+ 422 1
+ 1 422
= 20088 20089
spec 15 19984 2276
spec 20090 51 20091
refl 20084
law 20093
subst 20087 20083 20080 20092 20094
+ 20009 1
+ 421 20088
= 20096 20097
+ 18619 5
+ 20099 1
= 20100 20057
all 20101
spec 23 19983 2276
spec 20102 19984 20103
spec 20098 51 20104
subst 20079 20084 20081 20095 20105
subst 20079 20081 20071 20082 20106
refl 20075
law 20108
subst 20078 20074 20071 20107 20109
+ 20010 1
+ 421 20096
= 20111 20112
spec 20102 19992 20103
spec 20113 51 20114
subst 20070 20075 20072 20110 20115
subst 20070 20072 20051 20073 20116
refl 20066
law 20118
subst 20069 20065 20051 20117 20119
+ 20011 1
+ 421 20111
= 20121 20122
spec 20102 19993 20103
spec 20123 51 20124
subst 20050 20066 20052 20120 20125
subst 20050 20052 20042 20064 20126
refl 20046
law 20128
subst 20049 20045 20042 20127 20129
+ 20012 1
+ 5 20121
= 20131 20132
spec 22 19994 16698
spec 20133 51 20134
subst 20041 20046 20043 20130 20135
subst 20041 20043 20033 20044 20136
refl 20037
law 20138
subst 20040 20036 20033 20137 20139
+ 20013 1
+ 5 20131
= 20141 20142
spec 22 19995 16698
spec 20143 51 20144
subst 20032 20037 20034 20140 20145
subst 20032 20034 20024 20035 20146
refl 20028
law 20148
subst 20031 20027 20024 20147 20149
+ 20014 1
+ 5 20141
= 20151 20152
spec 22 19996 16698
spec 20153 51 20154
subst 20023 20028 20025 20150 20155
subst 20023 20025 19998 20026 20156
refl 20019
law 20158
subst 20022 20018 19998 20157 20159
+ 20015 1
+ 51 20151
= 20161 20162
spec 8740 19997 8741
spec 20163 51 20164
subst 20017 20019 19999 20160 20165
s 19998
= 1 20016
+ 19998 0
s 20169
+ 20015 0
s 20171
= 20172 193
add0 19998
law 20174
refl 20170
law 20176
subst 20173 20169 19998 20175 20177
addS 19998 0
law 20179
subst 20017 20170 20167 20178 20180
refl 20008
law 20182
subst 20168 20008 20167 20181 20183
= 20005 193
= 20004 1
+ 1 19983
+ 1 20187
+ 51 20188
* 313 20189
+ 5 421
+ 5 20191
+ 51 20192
* 8736 20193
= 20194 1
+ 1 19993
+ 20189 20196
+ 5 20010
+ 20193 20198
= 20199 1
+ 20188 20196
+ 51 20201
+ 20192 20198
+ 51 20203
= 20204 313
= 20203 1
+ 20187 20196
+ 1 20207
+ 20191 20198
+ 5 20209
= 20210 8
= 20209 1
+ 19983 20196
+ 1 20213
+ 421 20198
+ 5 20215
= 20216 8
+ 421 8
+ 5 20054
= 20218 20219
spec 20061 1 20062
spec 20220 19993 20221
refl 20214
law 20223
subst 20217 20213 19995 20222 20224
+ 20191 1
= 20226 20219
spec 22 19983 16698
spec 20227 20196 20228
subst 20212 20214 19996 20225 20229
refl 20208
law 20231
subst 20211 20207 19996 20230 20232
+ 20192 1
+ 5 20226
= 20234 20235
spec 22 20187 16698
spec 20236 20196 20237
subst 20206 20208 19997 20233 20238
refl 20202
law 20240
subst 20205 20201 19997 20239 20241
+ 20193 1
+ 51 20234
= 20243 20244
spec 8740 20188 8741
spec 20245 20196 20246
subst 20200 20202 19998 20242 20247
* 51 20189
* 1 20189
+ 20249 20250
* 51 20193
* 5 20193
+ 20252 20253
= 20254 1
+ 20189 20250
+ 20193 20253
= 20257 20243
= 20253 1
* 1 20188
+ 52 20260
* 5 20192
+ 6787 20262
= 20263 1
+ 1 20260
+ 5 20262
= 20266 8
= 20262 1
* 1 20187
+ 19983 20269
* 5 20191
+ 421 20271
= 20272 20054
* 5 8
+ 421 59
= 20274 20275
spec 73 1 16797
spec 20276 19983 20277
refl 20270
law 20279
subst 20273 20269 19992 20278 20280
spec 20276 20187 20277
subst 20268 20270 19993 20281 20282
refl 20265
law 20284
subst 20267 20260 19993 20283 20285
+ 1 20262
= 20263 20287
refl 20261
law 20289
subst 20288 52 1 6790 20290
subst 20264 20265 20196 20286 20291
spec 16811 20188 16812
subst 20259 20261 20196 20292 20293
refl 20256
law 20295
subst 20258 20250 20196 20294 20296
+ 1 20253
= 20254 20298
= 20252 1
* 51 20188
+ 18773 20301
* 51 20192
+ 18773 20303
= 20304 1
+ 51 20301
+ 51 20303
= 20307 313
= 20303 1
* 51 20187
+ 55 20310
* 51 20191
+ 244 20312
= 20313 1
+ 1 20310
+ 5 20312
= 20316 8
= 20312 1
* 51 19983
+ 55 20319
* 51 421
+ 244 20321
= 20322 1
+ 1 20319
+ 5 20321
= 20325 8
spec 56 19983 2276
refl 20324
law 20328
subst 20326 20319 19983 20327 20329
+ 1 20321
= 20322 20331
refl 20320
law 20333
subst 20332 55 1 10874 20334
subst 20323 20324 20187 20330 20335
spec 10330 1 10331
spec 10329 19983 20337
subst 20318 20320 20187 20336 20338
refl 20315
law 20340
subst 20317 20310 20187 20339 20341
+ 1 20312
= 20313 20343
refl 20311
law 20345
subst 20344 55 1 10874 20346
subst 20314 20315 20188 20342 20347
spec 10329 20187 20337
subst 20309 20311 20188 20348 20349
refl 20306
law 20351
subst 20308 20301 20188 20350 20352
+ 1 20303
= 20304 20354
refl 20302
law 20356
subst 20355 18773 51 18788 20357
subst 20305 20306 20189 20353 20358
spec 18795 20188 18796
subst 20300 20302 20189 20359 20360
refl 20251
law 20362
subst 20299 20249 20189 20361 20363
subst 20255 20256 20197 20297 20364
spec 9099 1 9100
spec 9098 20189 20366
subst 20195 20251 20197 20365 20367
subst 20195 20197 19998 20248 20368
* 313 20000
* 8736 20003
= 20371 9096
= 20003 1
* 313 313
* 8736 8736
= 20375 1
+ 313 20187
spec 8739 20187 19232
* 1 313
+ 18793 20379
* 51 8736
* 5 8736
+ 20381 20382
= 20383 1
+ 313 20379
+ 8736 20382
= 20386 8737
= 20382 1
+ 52 19983
+ 6787 421
+ 1 421
= 20390 20391
refl 20389
law 20393
subst 20392 52 1 6790 20394
spec 16811 1 16812
subst 20388 20389 20187 20395 20396
refl 20385
law 20398
subst 20387 20379 20187 20397 20399
+ 1 20382
= 20383 20401
= 20381 1
+ 18773 244
= 20404 1
+ 51 55
+ 51 244
= 20407 313
refl 20406
law 20409
subst 20408 55 1 10874 20410
+ 1 244
= 20404 20412
refl 18794
law 20414
subst 20413 18773 51 18788 20415
subst 20405 20406 313 20411 20416
spec 18795 1 18796
subst 20403 18794 313 20417 20418
refl 20380
law 20420
subst 20402 18793 313 20419 20421
subst 20384 20385 20377 20400 20422
spec 9098 313 20366
subst 20376 20380 20377 20423 20424
subst 20376 20377 20189 20378 20425
* 313 193
* 8736 6
= 20428 9096
refl 20427
law 20430
subst 20429 193 313 19255 20431
* 1 6
= 20003 20433
refl 20000
law 20435
subst 20434 193 313 19255 20436
subst 20373 20427 20374 20432 20437
subst 20373 20374 20189 20426 20438
refl 20370
law 20440
subst 20372 20000 20189 20439 20441
* 1 20003
= 20004 20443
refl 20001
law 20445
subst 20444 193 313 19255 20446
subst 20186 20370 20190 20442 20447
subst 20186 20190 19998 20369 20448
refl 20002
law 20450
subst 20185 20001 19998 20449 20451
subst 20007 20167 20008 20184 20452
subst 20007 20008 19999 20166 20453
subst 20006 20002 19999 20454 20451
+ 51 313
+ 51 20187
* 20456 20457
+ 51 8736
+ 51 20191
* 20459 20460
= 20461 1
+ 1 20196
+ 51 20463
+ 20457 20464
+ 5 20198
+ 51 20466
+ 20460 20467
= 20468 1
+ 20187 20464
+ 51 20470
+ 20191 20467
+ 51 20472
= 20473 313
= 20472 1
+ 19983 20464
+ 1 20476
+ 421 20467
+ 5 20478
= 20479 8
= 20478 1
+ 19983 20463
+ 51 20482
+ 421 20466
+ 51 20484
= 20485 313
= 20484 1
spec 20220 20196 20221
subst 20487 20214 19996 20225 20488
refl 20483
law 20490
subst 20486 20482 19996 20489 20491
spec 20056 20463 20063
subst 20481 20483 20024 20492 20493
refl 20477
law 20495
subst 20480 20476 20024 20494 20496
spec 20227 20464 20228
subst 20475 20477 20025 20497 20498
subst 20475 20025 19998 20026 20499
refl 20471
law 20501
subst 20474 20470 19998 20500 20502
+ 20460 1
+ 51 20226
= 20504 20505
spec 8740 20187 8741
spec 20506 20464 20507
subst 20469 20471 19999 20503 20508
* 51 20457
* 313 20457
+ 20510 20511
* 51 20460
* 8736 20460
+ 20513 20514
= 20515 1
+ 20457 20511
+ 20460 20514
= 20518 20504
= 20514 1
+ 1 19992
+ 20457 20521
+ 5 20009
+ 20460 20523
= 20524 1
+ 20187 20521
+ 51 20526
+ 20191 20523
+ 51 20528
= 20529 313
= 20528 1
+ 19983 20521
+ 1 20532
+ 421 20523
+ 5 20534
= 20535 8
spec 20220 19992 20221
refl 20533
law 20538
subst 20536 20532 20196 20537 20539
spec 20227 20521 20228
subst 20531 20533 20463 20540 20541
refl 20527
law 20543
subst 20530 20526 20463 20542 20544
spec 20506 20521 20507
subst 20525 20527 20464 20545 20546
* 1 20457
+ 20510 20548
* 5 20460
+ 20513 20550
= 20551 1
+ 20457 20548
+ 20460 20550
= 20554 20504
= 20550 1
+ 52 20269
+ 6787 20271
= 20558 1
+ 1 20269
+ 5 20271
= 20561 8
refl 20560
law 20563
subst 20562 20269 19992 20278 20564
+ 1 20271
= 20558 20566
refl 20557
law 20568
subst 20567 52 1 6790 20569
subst 20559 20560 20521 20565 20570
spec 16811 20187 16812
subst 20556 20557 20521 20571 20572
refl 20553
law 20574
subst 20555 20548 20521 20573 20575
+ 1 20550
= 20551 20577
= 20513 1
+ 18773 20310
+ 18773 20312
= 20581 1
+ 51 20310
+ 51 20312
= 20584 313
refl 20583
law 20586
subst 20585 20310 20187 20339 20587
= 20581 20343
refl 20580
law 20590
subst 20589 18773 51 18788 20591
subst 20582 20583 20457 20588 20592
spec 18795 20187 18796
subst 20579 20580 20457 20593 20594
refl 20549
law 20596
subst 20578 20510 20457 20595 20597
subst 20552 20553 20522 20576 20598
spec 9098 20457 20366
subst 20520 20549 20522 20599 20600
subst 20520 20522 20464 20547 20601
refl 20517
law 20603
subst 20519 20511 20464 20602 20604
+ 1 20514
= 20515 20606
refl 20512
law 20608
subst 20607 20510 20457 20595 20609
subst 20516 20517 20465 20605 20610
* 20459 1
+ 55 9096
= 20612 20613
spec 9099 313 9100
spec 20614 20457 20615
subst 20462 20512 20465 20611 20616
subst 20462 20465 19999 20509 20617
* 193 1
s 20619
* 20456 20620
* 20459 19989
= 20622 20612
= 19989 1
+ 20187 51
+ 20191 51
= 20626 1
+ 51 19983
+ 1 20628
spec 18138 19983 18140
+ 19983 51
+ 1 20631
+ 421 51
+ 5 20633
= 20634 8
= 20054 20391
spec 15 19983 2276
spec 20636 51 20637
refl 20632
law 20639
subst 20635 20631 20628 20638 20640
spec 20227 51 20228
subst 20627 20632 20629 20641 20642
subst 20627 20629 20457 20630 20643
s 20187
= 1 20626
+ 20187 0
s 20647
+ 20191 0
s 20649
= 20650 193
add0 20187
law 20652
refl 20648
law 20654
subst 20651 20647 20187 20653 20655
addS 20187 0
law 20657
subst 20627 20648 20645 20656 20658
refl 20625
law 20660
subst 20646 20625 20645 20659 20661
= 19989 193
= 19988 1
* 313 1
* 8736 5
= 20666 1
+ 55 19983
+ 244 421
= 20669 20391
refl 20668
law 20671
subst 20670 55 1 10874 20672
spec 9098 1 20366
subst 20667 20668 20187 20673 20674
= 19988 64
refl 20619
law 20677
subst 20676 193 313 19255 20678
subst 20664 20665 20187 20675 20679
refl 20620
law 20681
subst 20663 20619 20187 20680 20682
subst 20624 20645 20625 20662 20683
subst 20624 20625 20457 20644 20684
refl 20621
law 20686
subst 20623 20620 20457 20685 20687
* 1 19989
= 19990 20689
s 193
= 13778 1
+ 313 51
+ 8736 51
= 20694 1
+ 51 19236
+ 51 19208
= 20697 313
refl 20696
law 20699
subst 20698 19236 313 19238 20700
spec 8739 51 19232
subst 20695 20696 20456 20701 20702
s 313
= 1 20694
+ 313 0
s 20706
+ 8736 0
s 20708
= 20709 193
add0 313
law 20711
refl 20707
law 20713
subst 20710 20706 313 20712 20714
addS 313 0
law 20716
subst 20695 20707 20704 20715 20717
refl 20693
law 20719
subst 20705 20693 20704 20718 20720
= 13778 193
refl 20691
law 20723
subst 20722 193 313 19255 20724
subst 20692 20704 20693 20721 20725
subst 20692 20693 20456 20703 20726
* 20691 20620
refl 20728
law 20729
subst 20690 20691 20456 20727 20730
subst 19991 20621 20458 20688 20731
subst 19991 20458 19999 20618 20732
subst 19991 19999 20002 20455 20733
subst 19986 193 5 19987 20734
mp 19979 19980 20735
intro 20736
mp 19976 2276 20737
intro 20738
gen 20739
mp 196 19970 20740
intro 20741
dne 20742
intro 20743
gen 20744
mp 429 19968 20745
intro 20746
mp 326 2336 2276
mp 2332 20748 2344
intro 20749
mp 192 4697 20750
intro 20751
gen 20752
mp 420 20747 20753
intro 20754
imp 407 89
all 20756
= 15440 17
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
imp 691 20762
imp 20763 89
imp 20764 89
all 20765
imp 20766 89
* 193 5
spec 397 20768 2276
spec 20767 17 20769
imp 699 89
all 20771
imp 20772 89
spec 20771 1 2276
imp 15447 699
* 459 1
+ 20776 5
= 20777 590
imp 20778 89
all 20779
imp 20780 89
imp 20781 89
imp 13272 20782
imp 20783 89
imp 20784 13281
all 20785
= 400 597
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
imp 268 20791
imp 20792 89
= 597 270
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
imp 268 20798
imp 20799 89
imp 20793 20800
all 20801
all 20802
spec 411 112 2276
spec 20803 17 20804
spec 20786 5 20805
spec 20775 1 20806
mp 407 20807 2276
mp 277 20774 20808
intro 20809
mp 20773 2276 20810
intro 20811
gen 20812
mp 20757 20770 20813
intro 20814
dne 20815
gen 20816
gen 20817
gen 20818
mp 418 20755 20819
intro 20820
mp 406 2276 15586
intro 20822
dne 20823
mp 268 2276 20824
mp 404 2276 2276
intro 20826
intro 20827
mp 406 2276 20828
intro 20829
dne 20830
spec 542 1 2276
= 1 15599
subst 20833 400 127 2276 15607
subst 4163 400 270 15608 20834
mp 271 20832 20835
intro 20836
mp 544 2276 20837
intro 20838
gen 20839
mp 403 20831 20840
intro 20841
dne 20842
mp 274 20825 20843
intro 20844
intro 20845
gen 20846
gen 20847
gen 20848
gen 20849
mp 412 20821 20850
intro 20851
= 386 168
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
imp 384 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
imp 396 20862
all 20863
= 7 168
imp 20865 89
all 20866
imp 20867 89
+ 1403 5
= 20869 0
imp 20870 89
all 20871
imp 20872 89
imp 20873 89
imp 20868 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
ind 396
+ 58 0
= 20881 0
imp 20882 89
all 20883
imp 20884 89
imp 20885 89
imp 317 20886
imp 20887 89
spec 20877 0 2276
mp 317 2276 19177
* 193 0
+ 20891 0
= 20892 0
spec 20883 0 2276
* 6 0
+ 20895 0
= 20896 1
mul0 193
law 20898
add0 20891
law 20900
subst 20897 20891 0 20899 20901
mp 20893 20894 20902
intro 20903
mp 20885 20890 20904
intro 20905
mp 20888 20889 20906
intro 20907
mp 20879 20880 20908
+ 646 5
= 20910 380
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
imp 6388 20915
imp 20916 89
imp 20917 89
all 20918
imp 20919 89
mp 390 2276 2276
intro 20921
intro 20922
mp 392 2276 20923
intro 20924
dne 20925
+ 7853 5
= 20927 636
imp 20928 89
all 20929
imp 20930 89
imp 20931 89
imp 18378 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
= 6 380
imp 20938 89
= 5434 636
imp 20940 89
all 20941
imp 20942 89
+ 646 168
= 20944 380
imp 20945 89
all 20946
imp 20947 89
imp 20948 89
imp 20943 20949
imp 20950 89
spec 20935 6 2276
imp 19207 89
imp 20953 5504
imp 2280 20954
spec 210 6 2276
spec 20955 380 20956
mp 14793 20957 2276
mp 20939 20958 2276
mp 20943 2276 20959
+ 385 6
= 20961 168
spec 20946 1 2276
+ 643 168
= 20964 1
s 386
s 15629
= 20967 193
refl 20966
law 20969
subst 20968 386 17 2276 20970
addS 385 5
law 20972
subst 20965 20966 168 20971 20973
mp 20962 20963 20974
intro 20975
mp 20948 20960 20976
intro 20977
mp 20951 20952 20978
intro 20979
mp 20937 2276 20980
intro 20981
+ 646 0
= 20983 380
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
imp 7715 20988
imp 20989 89
spec 20935 0 2276
spec 317 112 2276
mp 7715 2276 20992
* 380 193
+ 20994 0
= 20995 168
spec 20985 193 2276
+ 16032 0
= 20998 1
+ 385 380
= 15877 1
+ 64 1
+ 64 168
= 21002 21003
= 1 636
= 1 168
refl 6
law 21007
subst 21006 6 380 2276 21008
refl 380
law 21010
subst 21005 380 6 21009 21011
+ 58 6
refl 21013
law 21014
subst 21004 6 380 21012 21015
subst 21001 20961 168 20974 21016
mulS 380 1
law 21018
add0 20994
law 21020
subst 20999 20994 21000 21019 21021
subst 20999 21000 168 21017 21022
mp 20996 20997 21023
intro 21024
mp 20987 20993 21025
intro 21026
mp 20990 20991 21027
intro 21028
mp 20937 2276 21029
intro 21030
mp 20939 20982 21031
intro 21032
dne 21033
mp 20937 2276 21034
intro 21035
gen 21036
mp 389 20926 21037
intro 21038
dne 21039
intro 21040
mp 392 2276 15768
intro 21042
dne 21043
mp 384 21041 21044
mp 20920 2276 21045
intro 21046
gen 21047
mp 395 2276 21048
intro 21049
dne 21050
intro 21051
gen 21052
mp 20864 20909 21053
gen 21054
mp 398 20852 21055
intro 21056
imp 5509 365
imp 326 21058
all 21059
imp 21060 369
imp 21061 89
imp 21062 89
imp 326 21063
imp 21064 89
imp 21065 89
all 21066
imp 21067 89
imp 377 21068
all 21069
imp 4624 365
imp 326 21071
all 21072
imp 21073 200
imp 21074 89
imp 21075 89
imp 326 21076
imp 21077 89
imp 21078 89
all 21079
imp 21080 89
ind 377
= 59 168
imp 21083 89
all 21084
imp 21085 89
imp 4624 21086
imp 326 21087
all 21088
imp 102 89
imp 21089 21090
imp 21091 89
imp 21092 89
imp 317 21093
imp 21094 89
spec 21079 193 2276
= 313 0
imp 21097 89
all 21098
imp 21099 89
spec 181 0 2276
spec 2466 0 2469
mp 326 21102 2276
mp 4624 21103 2276
mp 21100 21101 21104
intro 21105
dne 21106
intro 21107
intro 21108
gen 21109
mp 21089 2276 21110
mp 102 21111 15422
intro 21112
mp 21092 20890 21113
intro 21114
mp 21095 21096 21115
intro 21116
mp 21081 21082 21117
= 8 636
imp 21119 89
all 21120
imp 21121 89
imp 21122 365
imp 326 21123
all 21124
imp 710 89
imp 21125 21126
imp 21127 89
imp 21128 89
imp 326 21129
imp 21130 89
imp 21131 89
all 21132
imp 21133 89
* 5 168
= 313 21135
imp 21136 89
all 21137
imp 21138 89
* 17 380
= 59 21140
imp 21141 89
all 21142
imp 21143 89
imp 5509 21144
imp 326 21145
all 21146
= 113 21135
imp 21148 89
all 21149
imp 21150 89
imp 21151 89
imp 21147 21152
imp 21153 89
imp 21154 89
imp 21139 21155
imp 21156 89
spec 21132 20433 2276
= 313 168
imp 21159 89
all 21160
imp 21161 89
spec 333 1 2276
spec 332 6 21163
mp 326 21164 2276
spec 317 5 2276
mp 21162 21165 21166
mp 21139 2276 21167
imp 21006 89
= 70 112
imp 21170 89
all 21171
imp 21172 89
= 70 148
imp 21174 89
all 21175
imp 21176 89
imp 21173 21177
spec 346 1 2276
spec 345 5 21179
spec 21178 168 21180
imp 445 494
imp 326 21182
spec 21183 1 2276
mp 326 21184 2276
spec 348 17 18501
spec 209 168 18499
mp 5509 21187 2276
mp 21169 21188 2276
mp 384 21186 21189
mp 361 21185 21190
mp 365 21181 21191
mp 21144 2276 21192
intro 21193
= 64 21135
spec 21142 5 2276
= 2896 21140
subst 2341 1 168 2276 2343
* 1 380
= 385 21199
spec 66 168 2276
spec 21200 5 21201
subst 21197 168 1 21198 21202
mp 21195 21196 21203
intro 21204
mp 21144 2276 21205
intro 21206
mp 21169 21194 21207
intro 21208
dne 21209
intro 21210
intro 21211
gen 21212
mp 21147 2276 21213
= 8 21135
imp 21215 89
all 21216
imp 21217 89
spec 2844 1 2846
spec 16258 20433 21219
mp 121 21220 2276
spec 356 1 2276
spec 355 6 21222
mp 21162 21223 21166
mp 21218 21221 21224
mp 21151 21214 21225
intro 21226
mp 21154 21168 21227
intro 21228
mp 21157 21158 21229
intro 21230
intro 21231
mp 121 2276 2276
intro 21233
intro 21234
mp 370 2276 21235
intro 21236
dne 21237
mp 121 21232 21238
intro 21239
mp 368 2276 2276
intro 21241
intro 21242
mp 370 2276 21243
intro 21244
dne 21245
mp 368 21240 21246
intro 21247
mp 371 2276 2276
intro 21249
intro 21250
mp 373 2276 21251
intro 21252
dne 21253
mp 371 21248 21254
intro 21255
mp 373 2276 14754
intro 21257
dne 21258
mp 326 21256 21259
intro 21260
mp 374 21261 2276
mp 21134 2276 21262
intro 21263
gen 21264
mp 376 2276 21265
intro 21266
dne 21267
intro 21268
gen 21269
mp 21070 21118 21270
gen 21271
mp 379 21057 21272
intro 21273
+ 16751 1
= 21275 69
imp 21276 89
all 21277
imp 21278 89
= 25 16751
imp 21280 89
all 21281
imp 21282 89
= 113 17522
imp 21284 89
all 21285
imp 21286 89
+ 17522 1
= 21288 5
imp 21289 89
all 21290
imp 21291 89
imp 21292 121
imp 21287 21293
spec 16259 6787 16260
spec 21294 59 21295
= 5 6787
imp 3966 121
spec 110 5 2276
spec 21298 6787 21299
= 1 16751
refl 6787
law 21302
subst 21301 6787 5 16769 21303
mp 21297 21300 21304
mp 21283 21296 21305
= 21288 148
imp 21307 89
all 21308
imp 21309 89
imp 326 21310
imp 2903 21311
= 147 17533
imp 21313 89
all 21314
imp 21315 89
imp 108 21316
imp 6180 21317
all 21318
= 2172 112
imp 21320 89
all 21321
imp 21322 89
+ 6875 1
= 21324 148
imp 21325 89
all 21326
imp 21327 89
imp 108 21328
imp 21323 21329
all 21330
all 21331
spec 157 5 2276
spec 21332 5 21333
spec 21319 51 21334
spec 21312 1 21335
mp 6543 21336 14787
mp 326 21337 2276
mp 21279 21306 21338
intro 21339
gen 21340
gen 21341
mp 357 21274 21342
intro 21343
+ 19210 1
= 21345 19208
imp 21346 89
all 21347
imp 21348 89
= 9171 18
imp 21350 89
all 21351
imp 21352 89
imp 21353 16256
all 21354
spec 166 5 2276
spec 21355 1 21356
spec 164 51 21357
= 169 19208
imp 21359 89
all 21360
imp 21361 89
= 21345 168
imp 21363 89
all 21364
imp 21365 89
+ 17666 1
= 21367 380
imp 21368 89
all 21369
imp 21370 89
= 21367 5
imp 21372 89
all 21373
imp 21374 89
imp 2280 21375
imp 21371 21376
+ 16906 1
= 21378 17
imp 21379 89
all 21380
imp 21381 89
= 21378 5
imp 21383 89
all 21384
imp 21385 89
imp 108 21386
imp 21382 21387
all 21388
spec 125 19208 2276
spec 21389 6 21390
spec 21377 19236 21391
= 19208 6
imp 19212 21375
spec 110 19208 2276
spec 21394 6 21395
subst 21006 6 8736 19225 21008
subst 19212 8736 6 21397 19209
mp 21393 21396 21398
mp 21366 21392 21399
= 7 19208
imp 21401 89
all 21402
imp 21403 89
= 740 168
imp 21405 89
all 21406
imp 21407 89
imp 186 2280
imp 21408 21409
spec 12369 193 12370
spec 21410 19236 21411
mp 173 21412 2276
= 193 19236
imp 19235 186
spec 110 193 2276
spec 21415 19236 21416
subst 19239 19236 313 19238 19253
subst 19235 313 19236 21418 19255
mp 21414 21417 21419
mp 21404 21413 21420
mp 21362 21400 21421
mp 21349 21358 21422
intro 21423
gen 21424
gen 21425
mp 350 21344 21426
intro 21427
= 4201 430
imp 21429 89
all 21430
imp 21431 89
* 112 64
= 21433 69
spec 21430 64 2276
* 127 6870
= 21436 1
* 335 5
* 17533 17
= 21439 2896
refl 21438
law 21441
subst 21440 335 17 2276 21442
= 1 21439
spec 10161 1 10162
spec 17568 5 21445
subst 21444 21438 21433 21446 21442
subst 21437 21438 69 21443 21447
mp 21434 21435 21448
intro 21449
mp 21432 2276 21450
intro 21451
gen 21452
mp 338 2276 21453
intro 21454
dne 21455
intro 21456
gen 21457
gen 21458
gen 21459
mp 347 21428 21460
intro 21461
+ 18773 1
= 21463 69
imp 21464 89
all 21465
imp 21466 89
= 313 18773
imp 21468 89
all 21469
imp 21470 89
= 21463 5
imp 21472 89
all 21473
imp 21474 89
imp 21475 326
imp 21471 21476
spec 2467 18773 2468
spec 21477 59 21478
= 51 18773
= 51 1
imp 21481 326
spec 110 51 2276
spec 21482 18773 21483
= 1 18773
refl 18773
law 21486
subst 21485 18773 51 18788 21487
mp 21480 21484 21488
mp 21471 21479 21489
= 21463 148
imp 21491 89
all 21492
imp 21493 89
imp 326 21494
imp 571 21495
= 2910 17533
imp 21497 89
all 21498
imp 21499 89
imp 108 21500
imp 441 21501
all 21502
spec 2918 5 2919
spec 21503 51 21504
spec 21496 1 21505
mp 322 21506 2276
mp 326 21507 2276
mp 21467 21490 21508
intro 21509
intro 21510
gen 21511
gen 21512
mp 334 21462 21513
intro 21514
imp 97 317
spec 175 0 2276
spec 21516 1 21517
mp 97 21518 4652
gen 21519
mp 318 21515 21520
intro 21521
= 51 251
imp 21523 89
all 21524
imp 21525 89
imp 21526 89
imp 249 21527
imp 21528 89
= 51 270
imp 21530 89
all 21531
imp 21532 89
imp 21533 89
imp 268 21534
imp 21535 89
= 51 289
imp 21537 89
all 21538
imp 21539 89
imp 21540 89
imp 287 21541
imp 21542 89
imp 21536 21543
imp 262 21544
all 21545
all 21546
imp 21529 89
imp 21547 21548
imp 21549 89
imp 21550 89
imp 21529 21551
imp 21552 89
imp 21553 89
all 21554
imp 21555 89
spec 310 51 2276
s 18773
= 243 21558
imp 21559 89
all 21560
imp 21561 89
* 1 21558
+ 21563 51
= 51 21564
imp 21565 89
all 21566
imp 21567 89
imp 21568 89
imp 21562 21569
imp 21570 89
* 168 51
s 21572
= 7 21573
imp 21574 89
all 21575
imp 21576 89
* 1 21573
+ 21578 5
= 51 21579
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
imp 21577 21584
imp 21585 89
* 281 51
s 21587
= 280 21588
imp 21589 89
all 21590
imp 21591 89
* 1 21588
+ 21593 278
= 51 21594
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
imp 21592 21599
imp 21600 89
imp 21586 21601
imp 262 21602
all 21603
all 21604
imp 21571 89
imp 21605 21606
imp 21607 89
imp 21608 89
imp 21571 21609
imp 21610 89
spec 21554 51 2276
+ 242 0
= 21613 21558
spec 21560 0 2276
= 21613 1
+ 51 51
= 1 21558
= 21558 1
= 1 21617
= 21617 1
+ 51 0
s 21622
= 21623 193
refl 21623
law 21625
subst 21624 21622 51 6396 21626
addS 51 0
law 21628
subst 21621 21623 242 21627 21629
refl 21617
law 21631
subst 21620 21617 242 21630 21632
= 21558 193
refl 21558
law 21635
subst 21634 18773 51 18788 21636
subst 21619 242 21617 21633 21637
subst 21618 21558 21617 21638 21636
+ 21617 0
add0 21617
law 21641
= 21613 19241
refl 21613
law 21644
subst 21643 242 21617 21633 21645
subst 21616 21640 21617 21642 21646
subst 21616 21617 21558 21639 21647
mp 21614 21615 21648
intro 21649
mp 21562 2276 21650
* 0 21558
+ 21652 51
= 51 21653
spec 21566 0 2276
= 1 21653
= 21653 1
+ 0 51
spec 3 51 2276
= 21653 19236
= 21652 1
* 0 21617
spec 49 21617 2276
= 21652 48
refl 21652
law 21665
subst 21664 21558 21617 21638 21666
subst 21661 21662 0 21663 21667
refl 21653
law 21669
subst 21660 21652 0 21668 21670
subst 21657 21658 51 21659 21671
subst 21656 21653 51 21672 21670
mp 21654 21655 21673
intro 21674
mp 21568 21651 21675
intro 21676
mp 21571 2276 21677
mp 21605 2276 14836
mp 21571 21679 21677
intro 21680
mp 21608 21678 21681
intro 21682
mp 21611 21612 21683
intro 21684
mp 21556 21557 21685
intro 21686
mp 312 21522 21687
intro 21688
mp 186 2276 16108
intro 21690
dne 21691
intro 21692
gen 21693
gen 21694
mp 241 21689 21695
intro 21696
imp 2341 89
spec 209 5 18499
imp 369 361
spec 206 5 2276
spec 21700 1 21701
mp 200 21702 2276
mp 204 21699 21703
spec 21298 1 21299
subst 2341 1 5 2276 2343
mp 104 21705 21706
mp 108 2276 21707
intro 21708
mp 21698 21704 21709
intro 21710
gen 21711
gen 21712
mp 237 21697 21713
intro 21714
imp 117 89
= 221 220
* 112 193
= 220 21718
imp 21719 5550
imp 1770 21720
= 21718 221
= 112 5
imp 21722 21723
imp 16256 21724
all 21725
spec 226 5 2276
spec 21726 17 21727
spec 21721 1 21728
imp 21126 445
spec 206 17 2276
spec 21730 5 21731
mp 21716 21732 2276
mp 457 21729 21733
* 112 6
= 1 21735
refl 220
law 21737
subst 21736 220 221 2276 21738
mp 21717 21734 21739
subst 2960 5 17 21740 3333
mp 37 2276 21741
intro 21742
= 21718 220
imp 21744 5548
imp 132 21745
* 127 193
= 21747 221
= 127 5
imp 21748 21749
imp 2837 21750
all 21751
spec 226 17 2276
spec 21752 5 21753
spec 21746 1 21754
mp 117 21755 2276
mp 222 21756 2276
mp 37 2276 21757
intro 21758
mp 21716 21743 21759
intro 21760
dne 21761
intro 21762
gen 21763
gen 21764
gen 21765
mp 230 21715 21766
intro 21767
= 20433 0
= 127 128
= 1 6614
refl 6581
law 21772
subst 21771 6581 112 17673 21773
subst 21770 0 1 2344 21774
subst 6862 113 17 2276 21775
intro 21776
= 21002 0
= 10428 0
imp 21779 191
spec 218 64 2276
spec 21780 1 21781
+ 6870 5
= 21783 1
= 1 21135
mulS 1 5
law 21786
refl 20433
law 21788
subst 21785 20433 21002 21787 21789
subst 21784 20433 0 2276 21790
mp 21778 21782 21791
mp 191 21777 21792
intro 21793
+ 21735 20433
+ 21735 0
= 21795 21796
+ 1 21135
= 21798 19241
= 21135 0
imp 21799 21800
+ 1 21140
= 21802 13
= 21140 5
imp 21803 21804
all 21805
spec 46 20433 2276
spec 21806 0 21807
spec 21801 21735 21808
* 127 168
+ 21810 21135
= 21811 1
* 113 6
* 9170 168
= 21814 1
* 17 6
* 112 168
= 21817 1
+ 21810 0
= 1 21819
add0 21735
law 21821
refl 21796
law 21823
subst 21820 21796 21735 21822 21824
= 1 21810
refl 21735
law 21827
subst 21826 21735 21816 2276 21828
subst 21818 21735 21796 21825 21829
* 1 168
= 21814 21831
refl 21813
law 21833
subst 21832 113 17 2276 21834
subst 21815 21816 21796 21830 21835
+ 2861 112
+ 64 21837
+ 1 21838
= 1 21814
* 14590 8736
+ 5 127
* 21842 19192
= 21843 1
+ 1 64
+ 21845 21837
+ 19467 1
+ 5 10428
= 21847 21848
spec 22 64 16698
spec 21849 21837 21850
* 1 8736
* 112 8736
+ 21852 21853
* 5 19192
* 127 19192
+ 21855 21856
= 21857 1
+ 21845 21853
+ 19467 21856
= 21860 21847
= 21856 1
+ 112 2861
spec 17124 2861 17125
+ 17522 148
* 127 51
+ 21866 146
= 21867 1
+ 112 148
+ 127 146
= 21870 128
refl 21869
law 21872
subst 21871 148 2861 18043 21873
= 21867 19777
spec 53 112 2276
refl 21865
law 21877
subst 21875 17522 112 21876 21878
subst 21868 21869 21863 21874 21879
* 127 313
+ 21866 4201
= 21881 21882
spec 19545 51 19546
spec 21883 5 21884
subst 21862 21865 21863 21880 21885
subst 21862 21863 21837 21864 21886
refl 21859
law 21888
subst 21861 21853 21837 21887 21889
+ 1 21856
= 21857 21891
= 21855 1
+ 52 64
+ 6787 6870
+ 1 6870
= 21895 21896
refl 21894
law 21898
subst 21897 52 1 6790 21899
spec 16811 5 16812
subst 21893 21894 21845 21900 21901
refl 21854
law 21903
subst 21892 21852 21845 21902 21904
subst 21858 21859 21846 21890 21905
* 21842 1
+ 59 4201
= 21907 21908
spec 79 112 16822
spec 21909 8736 21910
subst 21844 21854 21846 21906 21911
subst 21844 21846 21839 21851 21912
* 14590 6
* 21842 168
= 21915 21907
refl 21914
law 21917
subst 21916 6 8736 19225 21918
spec 17124 1 17125
subst 21832 113 14590 21920 21834
subst 21815 21914 21841 21919 21921
subst 21815 21841 21839 21913 21922
subst 21840 21813 21839 21923 21834
+ 21837 21845
+ 2871 127
+ 21926 19467
= 21927 1
+ 64 112
+ 1 21929
+ 2861 21930
+ 6870 127
+ 5 21932
+ 2871 21933
= 21934 1
+ 2861 21929
+ 1 21936
+ 2871 21932
+ 5 21938
= 21939 8
+ 2871 10428
+ 6870 2876
= 21941 21942
spec 19669 64 19670
spec 21943 112 21944
refl 21937
law 21946
subst 21940 21936 21838 21945 21947
spec 19669 1 19670
spec 18653 21929 21949
subst 21935 21937 21839 21948 21950
+ 112 21845
+ 2861 21952
+ 127 19467
+ 2871 21954
= 21955 2876
= 21954 1
+ 112 64
+ 1 21958
+ 127 6870
+ 5 21960
= 21961 8
spec 17124 64 17125
refl 21959
law 21964
subst 21962 21958 21929 21963 21965
spec 17145 64 17146
subst 21957 21959 21930 21966 21967
refl 21953
law 21969
subst 21956 21952 21930 21968 21970
+ 21926 1
+ 2871 128
= 21972 21973
+ 9666 5
+ 21975 1
= 21976 19665
all 21977
spec 23 2861 2276
spec 21978 112 21979
spec 21974 21845 21980
subst 21928 21953 21931 21971 21981
subst 21928 21931 21839 21951 21982
+ 21837 20433
+ 21926 21135
= 21985 21972
= 21135 1
= 21135 59
subst 21988 6 8736 19225 21789
subst 21987 21852 21845 21902 21989
refl 21984
law 21991
subst 21986 20433 21845 21990 21992
= 21811 21798
= 21810 1
= 21810 4201
subst 21996 6 8736 19225 21828
subst 21995 21853 21837 21887 21997
refl 21795
law 21999
subst 21994 21735 21837 21998 22000
subst 21812 21984 21925 21993 22001
subst 21812 21925 21839 21983 22002
subst 21812 21839 21813 21924 22003
subst 21812 21813 21796 21836 22004
mp 21797 21809 22005
mp 21769 21794 22006
mp 5548 2276 22007
intro 22008
gen 22009
mp 116 2276 22010
intro 22011
dne 22012
intro 22013
intro 22014
gen 22015
gen 22016
gen 22017
mp 227 21768 22018
intro 22019
+ 5 193
= 22021 0
= 193 0
imp 22022 22023
imp 217 22024
all 22025
= 19241 0
imp 22027 894
ind 217
mp 22028 22029 13134
= 9 0
nz 8
law 22032
s 18
= 22034 1
+ 17 6
= 1 22036
addS 5 1
law 22038
refl 22021
law 22040
subst 22037 22021 9 22039 22041
subst 22035 22021 0 2276 22042
mp 22031 22033 22043
intro 22044
dne 22045
intro 22046
intro 22047
gen 22048
mp 22026 22030 22049
gen 22050
mp 219 22020 22051
intro 22052
spec 13759 1 13760
mp 108 22054 2276
mp 187 22055 2276
mp 186 13140 22056
mp 204 22057 2276
mp 6538 13136 22058
intro 22059
dne 22060
intro 22061
intro 22062
gen 22063
gen 22064
mp 215 22053 22065
intro 22066
spec 1763 1 2276
= 5621 1
= 1 133
refl 135
law 22071
subst 22070 135 17 2276 22072
subst 3402 17 135 22073 3404
= 5621 128
+ 51 14590
+ 112 193
+ 127 6
= 1 22078
= 22078 1
+ 112 313
+ 127 8736
= 22082 1
+ 51 113
+ 51 9170
= 22085 313
refl 22084
law 22087
subst 22086 113 14590 21920 22088
+ 127 313
+ 51 128
= 22090 22091
spec 17136 51 17137
spec 22092 1 22093
subst 22083 22084 22076 22089 22094
= 22078 128
refl 22077
law 22097
subst 22096 193 313 19255 22098
subst 22080 22081 22076 22095 22099
subst 22079 22077 22076 22100 22098
+ 17477 1
+ 16884 5
= 22103 1
+ 16884 1
= 22105 22091
spec 8740 112 8741
spec 22106 1 22107
subst 22104 22084 22076 22089 22108
= 5621 13
refl 740
law 22111
subst 22110 380 17477 17683 22112
subst 22069 22102 22076 22109 22113
subst 22069 22076 22077 22101 22114
subst 22075 193 5 19987 22115
subst 22069 135 17 22074 22116
mp 1728 22068 22117
intro 22118
mp 1765 2276 22119
intro 22120
gen 22121
mp 196 4698 22122
intro 22123
dne 22124
mp 1731 2276 22125
intro 22126
= 112 113
= 1 6581
refl 6573
law 22130
subst 22129 6573 17 19615 22131
subst 22128 0 1 2344 22132
subst 2850 25 5 2276 22133
mp 37 2276 22134
intro 22135
dne 22136
mp 1731 2276 22137
intro 22138
mp 192 22127 22139
intro 22140
dne 22141
mp 1731 2276 22142
intro 22143
gen 22144
mp 107 2276 22145
intro 22146
dne 22147
intro 22148
intro 22149
gen 22150
gen 22151
mp 211 22067 22152
intro 22153
imp 238 5443
all 22155
imp 206 22156
all 22157
imp 97 89
imp 22159 4624
all 22160
ind 206
mp 97 2276 4652
intro 22163
dne 22164
intro 22165
gen 22166
mp 22161 22162 22167
spec 175 1 2276
spec 174 17 22169
spec 21730 1 2276
= 637 6
imp 22172 89
all 22173
imp 22174 89
imp 710 22175
spec 175 17 2276
spec 22176 1 22177
mp 121 22178 2276
subst 5556 193 5 19987 22179
mp 1731 2276 22180
intro 22181
mp 369 22171 22182
mp 361 22170 22183
subst 21122 193 5 19987 22184
mp 4512 2276 22185
intro 22186
gen 22187
mp 196 4698 22188
intro 22189
dne 22190
mp 5443 2276 22191
intro 22192
spec 97 6 2276
subst 5509 0 1 2344 22194
mp 5443 2276 22195
intro 22196
mp 192 22193 22197
intro 22198
dne 22199
intro 22200
gen 22201
intro 22202
gen 22203
mp 22158 22168 22204
mp 207 22154 22205
intro 22206
imp 22023 89
= 6 193
imp 22209 89
all 22210
imp 22211 89
imp 22208 22212
imp 198 22213
all 22214
imp 894 89
= 0 193
imp 22217 89
all 22218
imp 22219 89
imp 22216 22220
ind 198
mp 894 2276 3927
intro 22223
dne 22224
intro 22225
mp 22221 22222 22226
= 193 193
spec 22210 1 2276
refl 193
law 22230
mp 22228 22229 22231
intro 22232
intro 22233
intro 22234
gen 22235
mp 22215 22227 22236
mp 199 22207 22237
intro 22238
spec 110 1 2276
spec 109 5 22240
subst 2960 5 1 2276 3333
mp 2341 22241 22242
mp 204 13141 22243
mp 6538 13136 22244
intro 22245
intro 22246
gen 22247
gen 22248
mp 190 22239 22249
intro 22250
nz 1
law 22252
= 22021 6571
+ 1 6
= 22255 19241
= 6 0
imp 22256 22257
+ 1 168
= 22259 13
= 168 5
imp 22260 22261
all 22262
spec 46 193 2276
spec 22263 0 22264
spec 22258 5 22265
= 22036 1
= 1 6573
refl 6571
law 22269
subst 22268 6571 5 6782 22270
subst 19191 5 6571 22271 2276
+ 17 8736
= 22273 1
+ 17 313
= 22275 19201
spec 16979 51 16980
spec 22276 1 22277
subst 22274 8738 19188 19199 22278
= 22036 25
subst 22280 193 313 19255 22041
subst 22267 18137 19188 22279 22281
subst 22267 19188 7 19230 22282
subst 22267 7 6571 22272 22283
mp 22254 22266 22284
mp 22023 22253 22285
mp 89 2276 22286
intro 22287
gen 22288
mp 179 2276 22289
intro 22290
dne 22291
intro 22292
gen 22293
mp 182 22251 22294
intro 22295
spec 21406 1 2276
+ 380 5
= 22298 193
= 1 135
refl 25
law 22301
subst 22300 25 5 2276 22302
subst 2960 5 25 22303 3333
= 22298 1
+ 51 42
s 25
s 135
= 1 22308
= 22308 1
+ 42 51
+ 5 112
+ 22312 51
= 22313 1
+ 1 19192
spec 18138 17 18140
+ 1 19210
+ 5 17666
= 22318 8
refl 22317
law 22320
subst 22319 19210 19192 19610 22321
+ 22312 1
= 22323 16977
spec 22 17 16698
spec 22324 51 22325
subst 22314 22317 22315 22322 22326
subst 22314 22315 22306 22316 22327
s 42
= 1 22313
+ 42 0
s 22331
+ 22312 0
s 22333
= 22334 193
add0 42
law 22336
refl 22332
law 22338
subst 22335 22331 42 22337 22339
addS 42 0
law 22341
subst 22314 22332 22329 22340 22342
refl 22311
law 22344
subst 22330 22311 22329 22343 22345
= 22308 193
spec 14591 1 14592
refl 22307
law 22349
subst 22347 25 42 22348 22350
subst 22310 22329 22311 22346 22351
subst 22310 22311 22306 22328 22352
subst 22309 22307 22306 22353 22350
+ 17477 5
= 22355 1
+ 51 135
= 22357 313
refl 19201
law 22359
subst 22358 25 42 22348 22360
= 22102 22084
spec 8740 17 8741
spec 22362 1 22363
subst 22356 19201 22306 22361 22364
= 22298 13
refl 169
law 22367
subst 22366 168 19192 19625 22368
subst 22305 19200 22306 22365 22369
subst 22305 22306 22307 22354 22370
subst 22299 25 5 22304 22371
mp 170 22297 22372
intro 22373
mp 21408 2276 22374
intro 22375
gen 22376
mp 107 2276 22377
intro 22378
dne 22379
intro 22380
gen 22381
gen 22382
mp 176 22296 22383
intro 22384
spec 130 1 2276
+ 113 5
= 22387 18
= 9171 113
= 9170 112
imp 22389 22390
= 14298 8
= 14297 5
imp 22392 22393
all 22394
spec 40 113 2276
spec 22395 17 22396
spec 22391 5 22397
+ 9170 17
= 22399 1
+ 1 22312
+ 133 5
= 1 22402
= 22402 1
+ 17 127
+ 22405 5
= 22406 1
+ 5 14590
spec 32 112 16995
+ 17 9170
= 22410 25
refl 16977
law 22412
subst 22411 113 14590 21920 22413
+ 22405 1
+ 17 128
= 22415 22416
spec 16657 112 16658
spec 22417 1 22418
subst 22407 16977 22408 22414 22419
subst 22407 22408 22401 22409 22420
= 22402 13
spec 17124 5 17125
refl 159
law 22424
subst 22422 135 22312 22423 22425
subst 22404 22323 22401 22421 22426
subst 22403 159 22401 22427 22425
+ 14590 5
+ 21842 17
= 22430 1
+ 1 135
+ 5 133
= 22433 8
refl 22432
law 22435
subst 22434 135 22312 22423 22436
+ 21842 1
= 22438 17144
spec 22 112 16698
spec 22439 5 22440
subst 22431 22432 22401 22437 22441
= 22399 42
refl 22387
law 22444
subst 22443 113 14590 21920 22445
subst 22400 22429 22401 22442 22446
subst 22400 22401 159 22428 22447
subst 22400 159 18 2276 22448
mp 22388 22398 22449
mp 114 22386 22450
intro 22451
mp 132 2276 22452
intro 22453
gen 22454
mp 162 2276 22455
intro 22456
dne 22457
intro 22458
gen 22459
gen 22460
gen 22461
mp 167 22385 22462
intro 22463
+ 10165 1
= 22465 146
imp 22466 89
all 22467
imp 22468 89
+ 10167 1
= 22470 10165
imp 22471 89
all 22472
imp 22473 89
+ 2861 4201
+ 10165 22475
= 22476 146
spec 22472 22475 2276
+ 2871 64
+ 10167 22479
= 22480 6904
= 1 16555
refl 553
law 22483
subst 22482 553 127 2276 22484
subst 3409 127 553 22485 3411
* 16555 5
+ 2871 22487
+ 10167 22488
* 16555 1
= 22489 22490
= 1 9170
refl 113
law 22493
subst 22492 113 17 2276 22494
subst 3402 17 113 22495 3404
= 22489 1
+ 2861 9666
+ 10204 22498
+ 64 22499
* 553 113
* 16555 9170
= 1 22502
= 22502 1
+ 5 446
* 22505 14590
+ 17 590
* 22507 21842
= 22508 1
+ 64 2861
+ 10204 9666
+ 22510 22511
+ 6870 2871
+ 7540 9683
+ 22513 22514
= 22515 1
+ 2861 22511
+ 64 22517
+ 2871 22514
+ 6870 22519
= 22520 10428
+ 2871 16629
+ 7540 2876
= 22522 22523
spec 19669 10204 19670
spec 22524 9666 22525
refl 22518
law 22527
subst 22521 22517 22499 22526 22528
+ 22513 1
= 22530 21942
spec 11337 2861 11338
spec 22531 22511 22532
subst 22516 22518 22500 22529 22533
* 5 14590
* 446 14590
+ 22535 22536
* 17 21842
* 590 21842
+ 22538 22539
= 22540 1
+ 22510 22536
+ 22513 22539
= 22543 22530
= 22539 1
+ 10212 10165
+ 7548 10167
= 22547 1
+ 10204 10165
+ 7540 10167
= 22550 16629
refl 22549
law 22552
subst 22551 10165 9666 10170 22553
+ 1 10167
= 22547 22555
refl 22546
law 22557
subst 22556 10212 10204 10217 22558
subst 22548 22549 22511 22554 22559
* 590 8
+ 7548 6854
= 22561 22562
spec 10292 1 10293
spec 22563 112 22564
subst 22545 22546 22511 22560 22565
refl 22542
law 22567
subst 22544 22536 22511 22566 22568
+ 1 22539
= 22540 22570
= 22538 1
+ 59 2861
+ 69 2871
= 22574 19489
refl 22573
law 22576
subst 22575 59 64 3422 22577
spec 72 112 10858
subst 22572 22573 22510 22578 22579
refl 22537
law 22581
subst 22571 22535 22510 22580 22582
subst 22541 22542 22512 22569 22583
* 22507 1
+ 70 6854
= 22585 22586
spec 10472 446 10473
spec 22587 14590 22588
subst 22509 22537 22512 22584 22589
subst 22509 22512 22500 22534 22590
* 22505 113
* 22507 9170
= 22593 22585
refl 22592
law 22595
subst 22594 113 14590 21920 22596
* 1 9170
= 22502 22598
spec 8841 5 8842
refl 22501
law 22601
subst 22599 553 22505 22600 22602
subst 22504 22592 22506 22597 22603
subst 22504 22506 22500 22591 22604
subst 22503 22501 22500 22605 22602
+ 10204 2861
+ 64 22607
+ 9666 22608
+ 7540 2871
+ 6870 22610
+ 9683 22611
= 22612 1
+ 9666 22607
+ 64 22614
+ 9683 22610
+ 6870 22616
= 22617 10428
= 22616 1
+ 9666 2861
+ 10204 22620
+ 9683 2871
+ 7540 22622
= 22623 16629
+ 9683 1
+ 1 9683
= 22625 22626
spec 15 9666 2276
spec 22627 2861 22628
refl 22621
law 22630
subst 22624 22620 22498 22629 22631
+ 9683 16629
+ 7540 22625
= 22633 22634
+ 9704 8
+ 9704 1
+ 5 22637
= 22636 22638
all 22639
spec 34 9666 2276
spec 22640 10204 22641
spec 22635 2861 22642
subst 22619 22621 22499 22632 22643
refl 22615
law 22645
subst 22618 22614 22499 22644 22646
+ 9683 10428
+ 6870 22625
= 22648 22649
spec 22640 64 22641
spec 22650 22607 22651
subst 22613 22615 22500 22647 22652
* 553 1
+ 2861 22654
+ 9666 22655
+ 9683 22488
= 22657 22625
= 22488 1
+ 64 10204
+ 2861 22660
+ 6870 7540
+ 2871 22662
= 22663 1
+ 2861 10204
+ 64 22665
+ 2871 7540
+ 6870 22667
= 22668 10428
spec 19490 10204 19491
refl 22666
law 22671
subst 22669 22665 22607 22670 22672
spec 21943 10204 21944
subst 22664 22666 22608 22673 22674
= 22488 2876
= 22487 1
* 22505 1
* 22507 5
= 22679 1
+ 59 10212
+ 69 7548
= 22682 1
+ 64 10212
+ 6870 7548
= 22685 10428
refl 22684
law 22687
subst 22686 10212 10204 10217 22688
= 22682 10872
refl 22681
law 22691
subst 22690 59 64 3422 22692
subst 22683 22684 22660 22689 22693
spec 22587 1 22588
subst 22680 22681 22660 22694 22695
= 22487 64
refl 22654
law 22698
subst 22697 553 22505 22600 22699
subst 22677 22678 22660 22696 22700
refl 22655
law 22702
subst 22676 22654 22660 22701 22703
subst 22659 22661 22608 22675 22704
refl 22656
law 22706
subst 22658 22655 22608 22705 22707
+ 1 22488
= 22489 22709
+ 10165 22655
refl 22711
law 22712
subst 22710 10165 9666 10170 22713
subst 22497 22656 22609 22708 22714
subst 22497 22609 22500 22653 22715
subst 22497 22500 22501 22606 22716
subst 22491 113 17 22496 22717
subst 22481 553 127 22486 22718
mp 22477 22478 22719
intro 22720
mp 22474 2276 22721
intro 22722
gen 22723
mp 116 2276 22724
intro 22725
dne 22726
mp 22469 2276 22727
intro 22728
gen 22729
mp 131 2276 22730
intro 22731
dne 22732
intro 22733
intro 22734
gen 22735
gen 22736
gen 22737
gen 22738
mp 158 22464 22739
intro 22740
+ 1037 1
= 22742 133
imp 22743 89
all 22744
imp 22745 89
+ 3462 1
= 22747 1037
imp 22748 89
all 22749
imp 22750 89
+ 1037 8
= 22752 133
spec 22749 8 2276
+ 3462 18
= 22755 14590
+ 16555 1
= 22755 22757
= 22755 1
+ 112 446
+ 5 22760
+ 1 22761
+ 553 113
+ 16555 9170
= 1 22764
= 22764 1
+ 22505 14590
+ 22507 21842
= 22768 1
+ 1 22760
+ 5 22770
spec 32 22760 16995
+ 446 14590
+ 5 22773
+ 590 21842
+ 17 22775
= 22776 25
= 22775 1
+ 1 1037
+ 5 3462
= 22780 8
spec 8841 112 8842
refl 22779
law 22783
subst 22781 1037 22760 22782 22784
+ 590 8
+ 5 1108
= 22786 22787
spec 8702 1 8703
spec 22788 112 22789
subst 22778 22779 22770 22785 22790
refl 22774
law 22792
subst 22777 22773 22770 22791 22793
+ 22507 1
+ 17 1108
= 22795 22796
spec 16657 446 16658
spec 22797 14590 22798
subst 22769 22774 22771 22794 22799
subst 22769 22771 22762 22772 22800
+ 22505 113
+ 22507 9170
= 22803 22795
refl 22802
law 22805
subst 22804 113 14590 21920 22806
+ 1 9170
= 22764 22808
refl 22763
law 22810
subst 22809 553 22505 22600 22811
subst 22766 22802 22767 22807 22812
subst 22766 22767 22762 22801 22813
subst 22765 22763 22762 22814 22811
+ 22760 13
+ 127 590
+ 22817 16707
= 22818 1
+ 1 22505
+ 112 22820
+ 5 22507
+ 127 22822
= 22823 1
+ 112 22505
+ 1 22825
+ 127 22507
+ 5 22827
= 22828 8
+ 127 25
= 22830 22416
spec 17136 5 17137
spec 22831 446 22832
refl 22826
law 22834
subst 22829 22825 22761 22833 22835
spec 17145 22505 17146
subst 22824 22826 22762 22836 22837
+ 446 13
+ 112 22839
+ 590 16707
+ 127 22841
= 22842 128
= 22841 1
+ 1 553
+ 5 16555
= 22846 8
refl 22845
law 22848
subst 22847 553 22505 22600 22849
spec 22788 5 22789
subst 22844 22845 22820 22850 22851
refl 22840
law 22853
subst 22843 22839 22820 22852 22854
+ 22817 1
+ 127 1108
= 22856 22857
+ 553 1
= 22859 17133
all 22860
spec 23 112 2276
spec 22861 446 22862
spec 22858 13 22863
subst 22819 22840 22821 22855 22864
subst 22819 22821 22762 22838 22865
+ 22760 8
+ 22817 18
= 22868 22856
refl 22867
law 22870
subst 22869 8 13 16937 22871
+ 1 18
= 22755 22873
refl 22752
law 22875
subst 22874 1037 22760 22782 22876
subst 22759 22867 22816 22872 22877
subst 22759 22816 22762 22866 22878
subst 22759 22762 22763 22815 22879
subst 22758 113 17 22496 22880
subst 22756 553 127 22486 22881
mp 22753 22754 22882
intro 22883
mp 22751 2276 22884
intro 22885
gen 22886
mp 116 2276 22887
intro 22888
dne 22889
mp 22746 2276 22890
intro 22891
gen 22892
mp 131 2276 22893
intro 22894
dne 22895
intro 22896
intro 22897
gen 22898
gen 22899
gen 22900
gen 22901
mp 145 22741 22902
intro 22903
= 9172 17
spec 21321 8 2276
+ 446 18
= 22907 1
= 22907 13
= 1 14297
subst 22910 9170 112 2276 14422
subst 4977 112 9170 22911 4979
+ 1 21842
+ 14297 5
= 1 22914
= 22914 1
+ 14587 5
= 22917 1
+ 5 11808
spec 32 127 16995
+ 17 553
= 22921 25
spec 11317 1 11318
refl 17144
law 22924
subst 22922 128 11808 22923 22925
+ 14587 1
+ 17 2172
= 22927 22928
spec 16657 127 16658
spec 22929 1 22930
subst 22918 17144 22919 22926 22931
subst 22918 22919 22913 22920 22932
= 22914 13
spec 11317 5 11318
refl 9171
law 22936
subst 22934 9170 21842 22935 22937
subst 22916 22438 22913 22933 22938
subst 22915 9171 22913 22939 22937
+ 127 13
+ 446 16707
= 22942 1
+ 5 14297
= 22944 8
refl 22808
law 22946
subst 22945 9170 21842 22935 22947
all 22788
spec 34 127 2276
spec 22949 1 22950
spec 17135 5 22951
subst 22943 22808 22913 22948 22952
= 22907 2172
refl 9172
law 22955
subst 22954 8 13 16937 22956
subst 22908 22941 22913 22953 22957
subst 22908 22913 9171 22940 22958
subst 22909 9170 112 22912 22959
subst 22908 113 17 22496 22960
mp 22905 22906 22961
intro 22962
mp 21323 2276 22963
intro 22964
gen 22965
mp 116 2276 22966
intro 22967
dne 22968
mp 16256 2276 22969
intro 22970
gen 22971
mp 116 2276 22972
intro 22973
dne 22974
intro 22975
intro 22976
gen 22977
gen 22978
gen 22979
mp 126 22904 22980
intro 22981
= 6571 1
spec 106 0 2276
= 6573 1
subst 22985 5 1 2276 6782
mp 22983 22984 22986
intro 22987
intro 22988
gen 22989
gen 22990
mp 111 22982 22991
intro 22992
= 19236 193
spec 100 51 2276
= 1 6
subst 22996 193 313 19255 22231
subst 19240 313 193 22997 19238
mp 22994 22995 22998
intro 22999
gen 23000
mp 103 22993 23001
intro 23002
spec 95 1 2276
spec 3 1 2276
mp 3 23004 23005
intro 23006
gen 23007
mp 98 23003 23008
intro 23009
= 19241 1
spec 90 0 2276
mp 23011 23012 19245
intro 23013
gen 23014
mp 93 23010 23015
intro 23016
* 69 193
* 17 221
= 23018 23019
imp 84 23020
all 23021
* 5 3418
= 1004 23023
ind 84
* 5 0
* 17 0
= 23027 70
= 1 23026
refl 3418
law 23030
subst 23029 3418 0 3968 23031
refl 23026
law 23033
subst 23028 0 3418 23032 23034
= 1 23027
mul0 5
law 23037
subst 23036 23026 0 23038 23034
subst 2332 23026 23023 23035 23039
mul0 59
law 23041
subst 3414 0 23023 23040 23042
mp 23024 23025 23043
* 430 6
= 23045 1
+ 82 69
* 430 5
+ 23048 430
= 23049 1
+ 83 69
+ 19910 430
= 23052 1
+ 59 5
* 17 23054
+ 69 17
* 112 23056
= 23057 335
= 1 21816
mulS 5 1
law 23060
refl 221
law 23062
subst 23059 221 23054 23061 23063
refl 23055
law 23065
subst 23058 23054 221 23064 23066
= 1 23057
+ 69 1
* 112 23069
+ 19910 335
= 23070 23071
spec 17536 59 17537
spec 23072 5 23073
subst 23068 23055 23051 23074 23066
subst 23053 23055 23019 23067 23075
= 23049 18997
refl 23047
law 23078
subst 23077 82 83 2276 23079
subst 23050 23051 23019 23076 23080
mulS 69 1
law 23082
subst 23046 23047 23019 23081 23083
intro 23084
gen 23085
mp 23022 23044 23086
gen 23087
gen 23088
mp 87 23017 23089
intro 23090
* 7787 5
= 23092 1
* 1 18
* 5 7787
= 23095 1
+ 2896 64
+ 2861 6870
= 23098 1
+ 70 64
+ 148 6870
+ 148 1
= 23101 23102
spec 66 1 2276
spec 65 5 23104
refl 23100
law 23106
subst 23103 64 59 23105 23107
= 23098 21896
spec 65 17 23104
refl 23097
law 23111
subst 23109 2896 70 23110 23112
subst 23099 23100 77 23108 23113
* 5 113
+ 2861 59
= 23115 23116
spec 73 17 16797
spec 23117 5 23118
subst 23096 23097 77 23114 23119
* 7787 1
* 1 7787
= 23121 23122
spec 66 18 2276
spec 23123 1 23124
subst 23093 23094 77 23120 23125
gen 23126
gen 23127
gen 23128
mp 81 23091 23129
intro 23130
* 17 22021
+ 69 220
= 23132 23133
imp 72 23134
all 23135
* 5 19241
+ 59 23026
= 23137 23138
ind 72
* 17 6571
= 23141 1
= 69 1
+ 59 0
+ 69 0
= 23145 23069
refl 23144
law 23147
subst 23146 0 23026 23039 23148
= 1 23145
add0 59
law 23151
subst 23150 23144 59 23152 23148
subst 23143 23144 23138 23149 23153
= 23141 70
refl 23137
law 23156
subst 23155 19241 1 19245 23157
subst 23142 59 23138 23154 23158
mp 23139 23140 23159
* 112 22036
= 23161 1
* 17 9
* 112 22034
= 23164 1
+ 68 17
* 112 18
+ 23167 112
= 23168 1
+ 71 17
+ 430 148
+ 23171 112
= 23172 1
+ 70 17
+ 69 23174
+ 148 112
+ 430 23176
+ 430 1
= 23177 23178
mulS 17 1
law 23180
subst 21736 220 23174 23181 21738
refl 23175
law 23183
subst 23179 23174 220 23182 23184
+ 23171 1
+ 430 23102
= 23186 23187
+ 4164 5
+ 23189 1
+ 4164 8
= 23190 23191
all 23192
spec 23 69 2276
spec 23193 70 23194
spec 23188 17 23195
subst 23173 23175 23133 23185 23196
= 23168 14590
refl 23166
law 23199
subst 23198 68 71 2276 23200
subst 23169 23170 23133 23197 23201
mulS 17 8
law 23203
subst 23165 23166 23133 23202 23204
= 23161 335
refl 23132
law 23207
subst 23206 22021 9 22039 23208
subst 23162 23163 23133 23205 23209
intro 23210
gen 23211
mp 23136 23160 23212
gen 23213
gen 23214
mp 75 23131 23215
intro 23216
= 221 20768
imp 65 23218
all 23219
= 3418 48
ind 65
= 23026 1
* 0 5
= 1 23224
spec 49 1 2276
refl 48
law 23227
subst 23225 48 0 23226 23228
subst 23223 0 48 23229 3968
mp 23221 23222 23230
= 21816 1
= 23056 1
+ 64 5
= 1 13775
spec 62 1 2276
spec 61 5 23236
refl 20768
law 23238
subst 23235 20768 23234 23237 23239
= 23056 42
refl 23054
law 23242
subst 23241 59 64 2276 23243
subst 23233 23234 20768 23240 23244
subst 23232 23054 20768 23245 23061
intro 23246
gen 23247
mp 23220 23231 23248
gen 23249
mp 67 23217 23250
intro 23251
* 6 193
+ 221 193
= 23253 23254
imp 61 23255
all 23256
+ 3418 0
= 20891 23258
ind 61
= 20895 1
+ 23026 0
= 1 23262
add0 3418
law 23264
refl 23258
law 23266
subst 23263 23258 3418 23265 23267
subst 2332 3418 23258 23268 23032
subst 23261 0 23258 23269 20899
mp 23259 23260 23270
* 168 6
= 23272 1
+ 278 168
= 23274 1
+ 60 6
+ 69 5
+ 23277 168
= 23278 1
+ 60 5
s 23280
+ 23277 17
s 23282
= 23283 1
+ 23054 1
s 23285
+ 23056 5
s 23287
= 23288 1
+ 23054 193
+ 23056 6
= 23291 22255
refl 23290
law 23293
subst 23292 23054 221 23064 23294
= 1 23291
addS 23054 1
law 23297
subst 23296 23290 23286 23298 23294
subst 23289 23290 23254 23295 23299
= 23283 193
+ 23277 1
+ 23069 5
= 23302 23303
+ 523 1
+ 23178 5
= 23305 23306
all 23307
spec 29 59 2276
spec 23308 1 23309
spec 23304 5 23310
refl 23281
law 23312
subst 23301 23280 23285 23311 23313
subst 23284 23286 23254 23300 23314
addS 60 5
law 23316
subst 23279 23281 23254 23315 23317
= 23274 22259
subst 23319 58 60 2276 21015
subst 23275 23276 23254 23318 23320
mulS 6 1
law 23322
subst 23273 21013 23254 23321 23323
intro 23324
gen 23325
mp 23257 23271 23326
gen 23327
mp 63 23252 23328
intro 23329
* 51 193
= 23331 193
imp 56 23332
all 23333
* 51 0
= 23335 0
ind 56
mul0 51
law 23338
mp 23336 23337 23339
* 51 6
= 23341 1
+ 55 51
+ 244 51
= 23344 1
+ 55 0
s 23346
+ 244 0
s 23348
= 23349 1
s 55
= 245 193
refl 23351
law 23353
subst 23352 55 1 2276 23354
= 23349 193
add0 55
law 23357
refl 23347
law 23359
subst 23356 23346 55 23358 23360
subst 23350 23351 193 23355 23361
addS 55 0
law 23363
subst 23345 23347 193 23362 23364
mulS 51 1
law 23366
subst 23342 23343 193 23365 23367
intro 23368
gen 23369
mp 23334 23340 23370
mp 57 23330 23371
intro 23372
= 6787 1
+ 3418 1
+ 23026 5
= 23376 1
= 23376 13
refl 23375
law 23379
subst 23378 3418 0 3968 23380
subst 23377 2 1 23005 23381
mulS 1 0
law 23383
subst 23374 23375 1 23382 23384
gen 23385
mp 54 23373 23386
intro 23387
* 0 193
= 23389 0
imp 49 23390
all 23391
* 0 0
= 23393 0
ind 49
mul0 0
law 23396
mp 23394 23395 23397
* 0 6
= 23399 1
+ 48 0
+ 23224 0
= 23402 1
add0 48
law 23404
subst 23403 48 0 2276 23405
mulS 0 1
law 23407
subst 23400 23401 0 23406 23408
intro 23409
gen 23410
mp 23392 23398 23411
mp 50 23388 23412
intro 23413
= 113 25
imp 23415 5548
= 128 8
imp 23417 21749
all 23418
spec 40 17 2276
spec 23419 5 23420
spec 23416 1 23421
= 135 1
= 22312 1
spec 14 5 19237
subst 23424 13 8 23425 2276
subst 23423 42 8 23426 22348
mp 36 23422 23427
intro 23428
gen 23429
gen 23430
gen 23431
mp 47 23414 23432
intro 23433
+ 17 193
= 23435 22021
imp 23436 37
imp 38 23437
all 23438
= 6571 19241
imp 23440 104
ind 38
subst 22985 19241 1 19245 2276
subst 3966 6571 1 23443 22271
intro 23444
mp 23441 23442 23445
= 22307 9
inj 25 8
law 23448
+ 112 6
= 23450 1
subst 23451 22021 9 22039 2276
= 1 23450
addS 17 1
law 23454
refl 23435
law 23456
subst 23453 23435 22307 23455 23457
subst 22310 23435 9 23452 23458
mp 23447 23449 23459
mp 36 2276 23460
intro 23461
intro 23462
gen 23463
mp 23439 23446 23464
gen 23465
gen 23466
mp 41 23434 23467
intro 23468
+ 112 18
= 23470 1
+ 7787 5
= 23472 1
+ 16707 1
+ 17 112
+ 23475 1
= 23476 17396
spec 16657 17 16658
spec 23477 1 23478
= 23472 13
spec 14591 5 14592
refl 19
law 23482
subst 23480 18 16707 23481 23483
subst 23473 23474 31 23479 23484
= 1 23472
+ 7787 1
= 23487 17395
spec 9174 5 9175
spec 23488 1 23489
subst 23486 19 20 23490 23483
subst 23471 19 31 23485 23491
gen 23492
gen 23493
gen 23494
mp 35 23469 23495
intro 23496
+ 17 13
+ 135 17
= 1 23499
spec 9174 1 9175
spec 16656 5 23501
refl 26
law 23503
subst 23500 26 23498 23502 23504
= 23470 113
refl 20
law 23507
subst 23506 8 13 16937 23508
subst 23471 23498 26 23505 23509
subst 23473 20 26 23510 23490
gen 23511
gen 23512
gen 23513
mp 30 23497 23514
intro 23515
+ 18 193
+ 17 22021
= 23517 23518
imp 21 23519
all 23520
+ 8 0
+ 5 19241
= 23522 23523
ind 21
+ 18 0
= 23526 1
= 18 25
= 1 6571
refl 19241
law 23530
subst 23529 19241 1 19245 23531
subst 23528 1 19241 23532 6400
add0 8
law 23534
subst 23527 8 23523 23533 23535
mp 23524 23525 23536
+ 7787 6
= 23538 1
s 19
s 23472
= 23541 1
s 20
s 23470
= 23544 1
+ 17 9
+ 112 22034
= 23547 113
refl 23546
law 23549
subst 23548 9 22021 22042 23550
= 1 23547
addS 17 8
law 23553
subst 23552 23546 23543 23554 23550
subst 23545 23546 23518 23551 23555
= 23541 193
refl 23540
law 23558
subst 23557 19 20 2276 23559
subst 23542 23543 23518 23556 23560
addS 18 1
law 23562
subst 23539 23540 23518 23561 23563
intro 23564
gen 23565
mp 23521 23537 23566
gen 23567
gen 23568
mp 24 23516 23569
intro 23570
= 22021 19183
imp 14 23572
all 23573
= 19241 2
ind 14
= 1 12785
refl 2
law 23578
subst 23577 2 1 23005 23579
subst 22983 1 2 23580 19245
mp 23575 23576 23581
s 13
= 1 19186
spec 11 1 2276
spec 10 5 23585
subst 23584 19183 23583 23586 19257
= 22034 193
refl 9
law 23589
subst 23588 8 13 2276 23590
subst 22035 23583 19183 23587 23591
subst 22267 9 19183 23592 22039
intro 23593
gen 23594
mp 23574 23582 23595
gen 23596
mp 16 23571 23597
intro 23598
+ 6 193
s 22021
= 23600 23601
imp 10 23602
all 23603
+ 193 0
= 23605 19242
ind 10
+ 6 0
= 23608 1
subst 22209 1 19241 23532 22231
add0 193
law 23611
subst 23609 193 19242 23610 23612
mp 23606 23607 23613
+ 168 6
= 23615 1
s 7
s 19189
= 23618 1
s 9
s 22034
= 23621 193
refl 23620
law 23623
subst 23622 9 22021 22042 23624
= 23618 193
refl 23617
law 23627
subst 23626 7 9 2276 23628
subst 23619 23620 23601 23625 23629
addS 6 1
law 23631
subst 23616 23617 23601 23630 23632
intro 23633
gen 23634
mp 23604 23614 23635
gen 23636
mp 12 23599 23637
intro 23638
+ 0 193
= 23640 193
imp 3 23641
all 23642
+ 0 0
= 23644 0
ind 3
mp 23645 23646 6474
+ 0 6
= 23648 1
s 2
s 12785
= 23651 193
refl 23650
law 23653
subst 23652 2 1 2276 23654
addS 0 1
law 23656
subst 23649 23650 193 23655 23657
intro 23658
gen 23659
mp 23643 23647 23660
mp 4 23639 23661"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 9
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 9 result11
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4)))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))) → (∃ n2 : Nat, ((n1 + n2) = n0))) ∧ ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n2 = (n3 * n4)))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
