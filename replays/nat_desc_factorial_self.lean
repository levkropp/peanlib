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
v n9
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
v n7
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
= 105 103
imp 106 9
all 107
imp 108 9
= 3 0
imp 109 110
+ 103 3
= 112 103
imp 113 9
all 114
imp 115 9
v n8
+ 117 32
= 118 117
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
= 73 131
imp 157 9
all 158
imp 159 9
+ 136 39
= 13 161
imp 162 9
all 163
imp 164 9
imp 165 9
imp 160 166
imp 167 9
imp 168 9
imp 127 169
imp 170 9
imp 171 9
imp 22 172
imp 173 9
imp 174 9
all 175
imp 176 9
imp 177 9
all 178
imp 179 9
= 24 117
imp 181 9
all 182
imp 183 9
imp 184 68
all 185
all 186
s 32
+ 188 3
v n6
s 190
* 191 5
s 192
= 189 193
imp 194 9
all 195
imp 196 9
* 3 193
+ 198 32
= 13 199
imp 200 9
all 201
imp 202 9
imp 203 9
imp 197 204
imp 205 9
imp 206 9
imp 187 207
imp 208 9
imp 209 9
imp 22 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
* 5 3
* 219 39
= 220 13
imp 221 9
imp 218 222
imp 223 9
imp 224 9
imp 180 225
imp 226 9
imp 227 9
imp 156 228
imp 229 9
imp 230 9
imp 119 231
imp 232 9
imp 233 9
all 234
imp 235 9
imp 236 9
all 237
imp 238 9
imp 239 9
all 240
imp 241 9
imp 242 9
all 243
imp 244 9
imp 116 245
imp 246 9
imp 111 247
imp 248 9
= 32 219
imp 250 9
imp 249 251
imp 252 9
imp 253 9
imp 102 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 259 9
all 260
imp 261 9
= 24 74
imp 263 9
all 264
imp 265 9
imp 266 68
all 267
all 268
* 104 5
s 270
= 189 271
imp 272 9
all 273
imp 274 9
* 3 271
+ 276 32
= 13 277
imp 278 9
all 279
imp 280 9
imp 281 9
imp 275 282
imp 283 9
imp 284 9
imp 269 285
imp 286 9
imp 287 9
imp 22 288
imp 289 9
imp 290 9
all 291
imp 292 9
imp 293 9
all 294
imp 295 9
= 5 3
imp 296 297
imp 262 298
all 299
all 300
all 301"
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
imp 1251 1176
imp 1146 1599
imp 1249 1600
imp 1214 1601
imp 1178 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
= 51 0
imp 180 1611
+ 127 112
= 1613 127
= 169 935
imp 1615 89
all 1616
imp 1617 89
imp 1618 396
all 1619
all 1620
* 1022 5
s 1622
= 1046 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 240
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1621 1637
imp 1638 89
imp 1639 89
imp 372 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
= 239 1623
imp 1649 89
all 1650
imp 1651 89
+ 1628 127
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1652 1658
imp 1659 89
imp 1660 89
imp 1621 1661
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
* 59 51
= 1673 17
imp 1674 89
imp 1146 1675
imp 1676 89
imp 1677 89
imp 1672 1678
imp 1679 89
imp 1680 89
imp 1648 1681
imp 1682 89
imp 1683 89
imp 1614 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 92 1698
imp 1699 89
imp 1612 1700
imp 1701 89
all 1702
= 17 1
hyp
spec 53 1 1705
= 400 112
imp 1707 89
all 1708
imp 1709 89
imp 1710 1611
= 113 112
imp 1712 89
all 1713
imp 1714 89
= 1312 457
imp 1372 1678
imp 1717 89
imp 1718 89
imp 1214 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1715 1736
imp 1737 89
imp 1711 1738
imp 1739 89
= 1046 240
imp 1741 89
all 1742
imp 1743 89
imp 1744 191
+ 240 1
= 1746 240
imp 1747 89
all 1748
imp 1749 89
+ 902 112
= 1751 902
= 239 1516
imp 1753 89
all 1754
imp 1755 89
+ 1521 127
= 17 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 1764 89
imp 1513 1765
imp 1766 89
imp 1767 89
imp 372 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 1272
imp 1777 89
imp 1778 89
imp 1541 1779
imp 1780 89
imp 1781 89
imp 1752 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1750 1796
imp 1797 89
imp 1745 1798
imp 1799 89
= 112 59
imp 1801 89
imp 1800 1802
imp 1803 89
imp 1804 89
imp 1672 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
+ 458 1
= 1814 457
imp 1815 89
all 1816
imp 1817 89
imp 1818 191
= 1030 457
imp 1820 89
all 1821
imp 1822 89
= 1035 935
= 1046 1087
imp 1825 89
all 1826
imp 1827 89
+ 1092 240
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1828 1834
imp 1835 89
imp 1836 89
imp 1083 1837
imp 1838 89
imp 1839 89
imp 372 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 1437
imp 1849 89
imp 1850 89
imp 1824 1851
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
imp 1823 1865
imp 1866 89
imp 1819 1867
imp 1868 89
imp 1869 1460
imp 1870 89
imp 1871 89
imp 1249 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
= 239 127
imp 1881 89
all 1882
imp 1883 89
imp 1884 191
= 128 127
imp 1886 89
all 1887
imp 1888 89
= 1505 494
imp 1348 1568
imp 1891 89
imp 1892 89
imp 1890 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1889 1907
imp 1908 89
imp 1885 1909
imp 1910 89
imp 1911 1590
imp 1495 1912
imp 1880 1913
= 1023 494
imp 1915 89
all 1916
imp 1917 89
imp 1918 191
+ 494 1
= 1920 494
imp 1921 89
all 1922
imp 1923 89
+ 1036 112
= 1925 1036
= 239 1050
imp 1927 89
all 1928
imp 1929 89
+ 1055 127
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 1045 1939
imp 1940 89
imp 1941 89
imp 372 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 1272
imp 1951 89
imp 1952 89
imp 1075 1953
imp 1954 89
imp 1955 89
imp 1926 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1924 1970
imp 1971 89
imp 1919 1972
imp 1973 89
= 240 59
imp 1975 89
imp 1974 1976
imp 1977 89
imp 1978 89
imp 1372 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1800 1801
imp 1672 1988
imp 1987 1989
all 1990
+ 1222 1
= 1992 902
imp 1993 89
all 1994
imp 1995 89
imp 1996 191
+ 902 1
= 1998 902
imp 1999 89
all 2000
imp 2001 89
+ 1179 112
= 2003 1179
v n16
= 169 2005
imp 2006 89
all 2007
imp 2008 89
imp 2009 396
all 2010
all 2011
s 1076
* 2013 5
s 2014
= 1046 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 240
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2012 2029
imp 2030 89
imp 2031 89
imp 372 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
= 239 2015
imp 2041 89
all 2042
imp 2043 89
+ 2020 127
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 2012 2053
imp 2054 89
imp 2055 89
imp 372 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 1272
imp 2065 89
imp 2066 89
imp 2040 2067
imp 2068 89
imp 2069 89
imp 2004 2070
imp 2071 89
imp 2072 89
all 2073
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
imp 2002 2084
imp 2085 89
imp 1997 2086
imp 2087 89
imp 2088 1460
imp 2089 89
imp 2090 89
imp 1565 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 1869 1590
imp 1249 2100
imp 2099 2101
all 2102
all 2103
+ 1187 1
= 2105 457
imp 2106 89
all 2107
imp 2108 89
imp 2109 191
= 1030 935
imp 2111 89
all 2112
imp 2113 89
= 1035 1084
v n17
= 169 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 396
all 2121
all 2122
s 1038
* 2124 5
s 2125
= 1046 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 240
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
imp 2139 89
imp 2123 2140
imp 2141 89
imp 2142 89
imp 372 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 1437
imp 2152 89
imp 2153 89
imp 2115 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2114 2168
imp 2169 89
imp 2110 2170
imp 2171 89
imp 2172 1460
imp 2173 89
imp 2174 89
imp 1249 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
= 1023 127
imp 2184 89
all 2185
imp 2186 89
imp 2187 191
= 128 494
imp 2189 89
all 2190
imp 2191 89
= 1505 1036
imp 1075 1568
imp 2194 89
imp 2195 89
imp 2193 2196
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
imp 2207 89
all 2208
imp 2209 89
imp 2192 2210
imp 2211 89
imp 2188 2212
imp 2213 89
imp 2214 1590
imp 1495 2215
imp 2183 2216
all 2217
all 2218
all 2219
spec 1597 17 1705
spec 2220 17 2221
spec 2104 5 2222
spec 1991 1 2223
spec 1914 51 2224
mp 1813 2225 1705
mp 528 2226 1705
spec 1702 17 1705
mp 1740 2227 2228
subst 1704 52 1 1706 2229
intro 2230
intro 2231
gen 2232
gen 2233
gen 2234
intro 2235
spec 1017 1 1705
= 169 17
imp 2238 89
all 2239
imp 2240 89
imp 2241 1611
= 25 17
imp 2243 89
all 2244
imp 2245 89
= 1177 240
= 1046 1224
imp 2248 89
all 2249
imp 2250 89
+ 1229 240
= 17 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 2259 89
imp 1221 2260
imp 2261 89
imp 2262 89
imp 372 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 1249 1678
imp 2272 89
imp 2273 89
imp 2271 2274
imp 2275 89
imp 2276 89
imp 2247 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2246 2291
imp 2292 89
imp 2242 2293
imp 2294 89
* 52 51
= 2296 1
+ 5 0
= 2298 5
+ 17 0
= 2300 17
= 1673 5
imp 2302 1740
imp 424 2303
imp 563 2304
imp 563 2305
imp 2301 2306
+ 112 0
= 2308 112
= 1046 1121
imp 2310 89
all 2311
imp 2312 89
+ 1126 240
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2313 2319
imp 2320 89
imp 2321 89
imp 1119 2322
imp 2323 89
imp 2324 89
imp 372 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 1884 1611
imp 1565 1678
imp 2335 89
imp 2336 89
imp 1348 2337
imp 2338 89
imp 2339 89
imp 1890 2340
imp 2341 89
imp 2342 89
all 2343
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
imp 1889 2354
imp 2355 89
imp 2334 2356
imp 2357 89
imp 1674 2358
imp 424 2359
imp 1495 2360
imp 2333 2361
imp 2309 2362
all 2363
+ 127 0
= 2365 127
imp 1744 1611
imp 1776 1678
imp 2368 89
imp 2369 89
imp 1541 2370
imp 2371 89
imp 2372 89
imp 1752 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 1750 2387
imp 2388 89
imp 2367 2389
imp 2390 89
imp 1674 2391
imp 424 2392
imp 1672 2393
imp 1648 2394
imp 2366 2395
all 2396
all 2397
imp 1818 1611
imp 1112 1678
imp 2400 89
imp 2401 89
imp 1848 2402
imp 2403 89
imp 2404 89
imp 1824 2405
imp 2406 89
imp 2407 89
all 2408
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
imp 1823 2419
imp 2420 89
imp 2399 2421
imp 2422 89
imp 1674 2423
imp 1146 2424
imp 1249 2425
imp 2271 2426
imp 2247 2427
all 2428
all 2429
all 2430
imp 1918 1028
imp 1950 1152
imp 2433 89
imp 2434 89
imp 1075 2435
imp 2436 89
imp 2437 89
imp 1926 2438
imp 2439 89
imp 2440 89
all 2441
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
imp 1924 2452
imp 2453 89
imp 2432 2454
imp 2455 89
imp 1251 2456
imp 1146 2457
imp 1372 2458
imp 1214 2459
imp 1716 2460
all 2461
all 2462
all 2463
all 2464
= 1177 494
= 1992 457
imp 2467 89
all 2468
imp 2469 89
imp 2470 1028
= 1030 902
imp 2472 89
all 2473
imp 2474 89
= 1035 1179
imp 2040 1155
imp 2477 89
imp 2478 89
imp 2476 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2475 2493
imp 2494 89
imp 2471 2495
imp 2496 89
imp 1251 2497
imp 1146 2498
imp 1249 2499
imp 1348 2500
imp 2466 2501
all 2502
all 2503
all 2504
all 2505
all 2506
spec 1609 5 1705
spec 2507 5 2508
spec 2465 51 2509
spec 2431 0 2510
spec 2398 1 2511
spec 2364 1 2512
spec 2307 51 2513
add0 5
law 2515
mp 2299 2514 2516
mp 984 2517 1705
mp 984 2518 1705
mp 584 2519 1705
* 5 51
* 2521 51
= 2522 1
= 2522 52
refl 2296
law 2525
subst 2524 52 1 1706 2526
subst 2523 52 1 1706 2527
mp 2297 2520 2528
mp 2295 1705 2529
intro 2530
gen 2531
mp 1016 2237 2532
intro 2533
dne 2534
gen 2535
mp 1703 2236 2536
intro 2537
spec 181 457 1705
= 1992 494
imp 2540 89
all 2541
imp 2542 89
= 1920 5
imp 2544 89
all 2545
imp 2546 89
= 1992 5
imp 2548 89
all 2549
imp 2550 89
imp 2547 2551
imp 2543 2552
= 2105 17
imp 2554 89
all 2555
imp 2556 89
= 2105 5
imp 2558 89
all 2559
imp 2560 89
imp 108 2561
imp 2557 2562
all 2563
spec 125 458 1705
spec 2564 240 2565
spec 2553 457 2566
mp 1027 2567 1705
spec 1032 112 1705
mp 1178 2569 1705
intro 2570
mp 1034 2568 2571
mp 1918 2539 2572
intro 2573
dne 2574
intro 2575
mp 1029 1705 2576
+ 902 457
= 2578 935
= 400 1189
imp 2580 89
all 2581
imp 2582 89
+ 1194 112
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 1186 2592
imp 2593 89
imp 2594 89
imp 372 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
* 59 494
= 2604 17
imp 2605 89
imp 2603 2606
imp 2607 89
imp 2608 89
imp 1776 2609
imp 2610 89
imp 2611 89
imp 1848 2612
imp 2613 89
imp 2614 89
imp 2579 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
spec 1170 112 1705
+ 494 240
= 2628 902
= 1023 1516
imp 2630 89
all 2631
imp 2632 89
+ 1521 494
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2633 2639
imp 2640 89
imp 2641 89
imp 1513 2642
imp 2643 89
imp 2644 89
imp 372 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
= 400 1224
imp 2654 89
all 2655
imp 2656 89
+ 1229 112
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2657 2663
imp 2664 89
imp 2665 89
imp 1221 2666
imp 2667 89
imp 2668 89
imp 372 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
* 59 457
= 2678 127
imp 2679 89
imp 2677 2680
imp 2681 89
imp 2682 89
imp 1565 2683
imp 2684 89
imp 2685 89
imp 2653 2686
imp 2687 89
imp 2688 89
imp 2629 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
spec 2624 17 1705
+ 457 127
= 2699 494
= 1814 1323
imp 2701 89
all 2702
imp 2703 89
+ 1328 457
= 17 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 89
imp 1320 2713
imp 2714 89
imp 2715 89
imp 372 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
= 400 1623
imp 2725 89
all 2726
imp 2727 89
+ 1628 112
= 17 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2728 2734
imp 2735 89
imp 2736 89
imp 1621 2737
imp 2738 89
imp 2739 89
imp 372 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
* 70 240
= 2749 112
imp 2750 89
imp 2748 2751
imp 2752 89
imp 2753 89
imp 1214 2754
imp 2755 89
imp 2756 89
imp 2724 2757
imp 2758 89
imp 2759 89
imp 2700 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
spec 2695 5 1705
spec 2763 1 1705
mp 1178 1705 1705
mp 1214 1705 1705
mp 1249 1705 1705
mp 1146 1705 1705
mp 1251 2771 1705
intro 2772
mp 1271 2770 2773
intro 2774
mp 1274 2769 2775
intro 2776
mp 1277 2768 2777
intro 2778
mp 1280 2767 2779
intro 2780
mp 2765 2766 2781
intro 2782
mp 2697 2698 2783
intro 2784
mp 2626 2627 2785
intro 2786
intro 2787
mp 1173 2577 2788
intro 2789
intro 2790
intro 2791
intro 2792
intro 2793
intro 2794
gen 2795
gen 2796
gen 2797
gen 2798
gen 2799
gen 2800
gen 2801
mp 1610 2538 2802
intro 2803
= 112 69
= 127 657
= 240 1
* 127 112
= 64 2808
= 1 17
= 1814 1224
imp 2811 89
all 2812
imp 2813 89
+ 1229 457
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2814 2820
imp 2821 89
imp 2822 89
imp 1221 2823
imp 2824 89
imp 2825 89
imp 372 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2603 1704
imp 1214 2835
= 400 1323
imp 2837 89
all 2838
imp 2839 89
+ 1328 112
= 17 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2840 2846
imp 2847 89
imp 2848 89
imp 1320 2849
imp 2850 89
imp 2851 89
imp 372 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 104
imp 1565 2861
all 2862
spec 567 240 1705
spec 2863 5 2864
spec 2836 112 2865
mp 1249 2866 1705
mp 2834 2867 1705
refl 5
law 2869
subst 2810 5 112 2868 2870
* 127 1
= 2872 2808
= 1 5
= 17 0
imp 1027 2875
= 2678 17
imp 2877 89
imp 1146 2878
imp 2879 89
imp 2880 89
imp 1112 2881
imp 2882 89
imp 2883 89
imp 1075 2884
imp 2885 89
imp 2886 89
imp 1037 2887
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
imp 2898 89
all 2899
imp 2900 89
imp 1034 2901
imp 2902 89
imp 2876 2903
imp 2904 89
imp 2543 1306
= 1920 902
imp 2907 89
all 2908
imp 2909 89
= 1925 1179
imp 1950 1378
imp 2912 89
imp 2913 89
imp 2040 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2910 2931
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2543 191
imp 2040 1953
imp 2937 89
imp 2938 89
imp 2911 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2910 2953
imp 2954 89
imp 2936 2955
imp 2956 89
imp 2957 104
imp 2935 2958
= 2105 902
imp 2960 89
all 2961
imp 2962 89
imp 2963 1306
= 1998 935
imp 2965 89
all 2966
imp 2967 89
= 2003 1084
imp 2064 1378
imp 2970 89
imp 2971 89
imp 2151 2972
imp 2973 89
imp 2974 89
imp 2969 2975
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
imp 2986 89
all 2987
imp 2988 89
imp 2968 2989
imp 2990 89
imp 2964 2991
imp 2992 89
imp 2963 191
imp 2151 2067
imp 2995 89
imp 2996 89
imp 2969 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2968 3011
imp 3012 89
imp 2994 3013
imp 3014 89
imp 3015 104
imp 2993 3016
all 3017
+ 1321 1
= 3019 112
imp 3020 89
all 3021
imp 3022 89
imp 3023 1306
= 113 1036
imp 3025 89
all 3026
imp 3027 89
= 1312 1047
v n18
= 169 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 396
all 3035
all 3036
s 2005
* 3038 5
s 3039
= 1046 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 240
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
imp 3053 89
imp 3037 3054
imp 3055 89
imp 3056 89
imp 372 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 1381
imp 3066 89
imp 3067 89
imp 3029 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3028 3082
imp 3083 89
imp 3024 3084
imp 3085 89
imp 3023 191
imp 3065 1406
imp 3088 89
imp 3089 89
imp 3029 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3028 3104
imp 3105 89
imp 3087 3106
imp 3107 89
imp 3108 104
imp 3086 3109
all 3110
all 3111
spec 1432 457 1705
spec 3112 240 3113
spec 3018 1 3114
spec 2959 17 3115
mp 1458 3116 1705
mp 2905 3117 1705
refl 1
law 3119
subst 2874 1 17 3118 3120
refl 657
law 3122
subst 2873 17 1 3121 3123
subst 2809 112 5 2871 3124
subst 2807 59 657 3125 1705
intro 3126
mp 1459 1705 1705
intro 3128
intro 3129
mp 1461 1705 3130
intro 3131
dne 3132
mp 1459 3127 3133
intro 3134
mp 1458 1705 1705
intro 3136
intro 3137
mp 1461 1705 3138
intro 3139
dne 3140
mp 1458 3135 3141
intro 3142
mp 1462 1705 1705
intro 3144
intro 3145
mp 1464 1705 3146
intro 3147
dne 3148
mp 1462 3143 3149
intro 3150
intro 2770
intro 3152
mp 1464 1705 3153
intro 3154
dne 3155
mp 1249 3151 3156
intro 3157
mp 1465 3158 1705
mp 2806 1705 3159
intro 3160
gen 3161
mp 1467 1705 3162
intro 3163
dne 3164
mp 2805 1705 3165
intro 3166
gen 3167
mp 1470 1705 3168
intro 3169
dne 3170
intro 3171
intro 3172
intro 3173
gen 3174
gen 3175
gen 3176
gen 3177
gen 3178
mp 1598 2804 3179
intro 3180
imp 1305 89
= 1046 5
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
= 8 240
imp 3188 89
all 3189
imp 3190 89
imp 3187 3191
spec 571 112 1705
spec 3192 17 3193
mp 3182 3194 1705
imp 2677 89
all 3196
spec 1017 127 1705
= 112 17
= 127 112
imp 1146 89
all 3201
spec 1017 17 1705
= 240 127
= 69 193
imp 3205 89
all 3206
= 59 0
imp 3208 89
spec 198 59 1705
= 0 59
= 0 1
imp 3212 89
imp 592 3213
spec 189 0 1705
spec 3214 59 3215
= 428 148
imp 3217 89
all 3218
imp 3219 89
imp 592 3220
imp 782 3221
spec 599 5 1705
spec 3222 1 3223
imp 2860 592
spec 1020 457 1705
spec 3225 5 3226
mp 1372 3227 1705
mp 588 3224 3228
imp 2748 592
spec 1020 112 1705
spec 3230 1 3231
mp 1146 3232 1705
mp 592 3229 3233
mp 596 3216 3234
= 1 69
refl 59
law 3237
subst 3236 59 0 1705 3238
mp 3211 3235 3239
intro 3240
mp 3209 3210 3241
= 457 240
* 457 193
* 240 193
= 3244 3245
* 494 193
= 3247 3244
= 494 457
imp 3248 3249
* 902 193
= 3251 221
= 902 5
imp 3252 3253
all 3254
spec 229 457 1705
spec 3255 240 3256
spec 3250 1 3257
* 494 1
* 457 1
= 3259 3260
* 494 657
= 3262 1
* 69 457
* 240 69
* 657 494
= 3266 1
= 127 1
* 69 240
* 657 457
= 3270 1
* 17 240
* 5 3272
* 457 657
= 1 3274
= 3274 1
* 5 17
* 240 3277
* 17 112
* 457 3279
= 3280 1
* 240 17
* 5 3282
* 457 112
* 17 3284
= 3285 70
* 1 457
= 3260 3287
spec 66 240 1705
spec 3288 17 3289
refl 3283
law 3291
subst 3286 3282 3272 3290 3292
* 5 240
* 3294 17
* 17 457
* 3296 1
* 17 3260
= 3297 3298
* 148 1
* 112 59
= 3300 3301
all 3302
spec 86 5 1705
spec 3303 240 3304
spec 3299 17 3305
* 240 5
* 3307 17
* 457 17
* 3309 112
* 1 112
= 3310 3311
spec 3288 5 3289
refl 3308
law 3314
subst 3312 3307 3294 3313 3315
= 1 3310
* 3309 1
* 457 70
= 3318 3319
* 494 5
* 3321 1
* 494 59
= 3322 3323
all 3324
spec 86 240 1705
spec 3325 5 3326
spec 3320 17 3327
subst 3317 3308 3278 3328 3315
subst 3281 3308 3295 3316 3329
subst 3281 3295 3283 3306 3330
subst 3281 3283 3273 3293 3331
= 3274 3260
= 601 3311
spec 66 17 1705
spec 3334 5 3335
refl 3265
law 3337
subst 3333 69 3277 3336 3338
subst 3276 3278 3273 3332 3339
subst 3275 3265 3273 3340 3338
* 3277 240
* 3279 1
* 17 601
= 3343 3344
spec 3303 17 3304
spec 3345 240 3346
= 3270 3287
refl 3269
law 3349
subst 3348 69 3277 3336 3350
subst 3271 3342 3273 3347 3351
subst 3271 3273 3265 3341 3352
= 1 3270
= 1814 1516
imp 3355 89
all 3356
imp 3357 89
+ 1521 457
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3358 3364
imp 3365 89
imp 3366 89
imp 1513 3367
imp 3368 89
imp 3369 89
imp 372 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
+ 494 127
= 3379 902
= 240 0
imp 2963 3381
* 59 935
= 3383 17
imp 3384 89
imp 1146 3385
imp 3386 89
imp 3387 89
imp 2064 3388
imp 3389 89
imp 3390 89
imp 2151 3391
imp 3392 89
imp 3393 89
imp 2969 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 2968 3408
imp 3409 89
imp 3382 3410
imp 3411 89
= 3019 935
imp 3413 89
all 3414
imp 3415 89
= 457 0
imp 3416 3417
+ 935 1
= 3419 1036
imp 3420 89
all 3421
imp 3422 89
+ 1084 112
= 3424 1047
= 239 2126
imp 3426 89
all 3427
imp 3428 89
+ 2131 127
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
imp 3437 89
imp 2123 3438
imp 3439 89
imp 3440 89
imp 372 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
* 59 1036
= 3450 17
imp 3451 89
imp 1146 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 3065 3458
imp 3459 89
imp 3460 89
imp 3425 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3423 3475
imp 3476 89
imp 3418 3477
imp 3478 89
+ 902 240
= 3480 935
= 1023 1087
imp 3482 89
all 3483
imp 3484 89
+ 1092 494
= 17 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3485 3491
imp 3492 89
imp 3493 89
imp 1083 3494
imp 3495 89
imp 3496 89
imp 372 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
* 601 457
= 3506 127
imp 2677 3507
imp 3378 3508
imp 3505 3509
imp 3481 3510
imp 3479 3511
+ 1514 1
= 3513 1036
imp 3514 89
all 3515
imp 3516 89
= 494 0
imp 3517 3518
+ 1036 1
= 3520 1179
imp 3521 89
all 3522
imp 3523 89
+ 1047 112
= 3525 1076
v n19
= 169 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 396
all 3532
all 3533
s 2116
* 3535 5
s 3536
= 1046 3537
imp 3538 89
all 3539
imp 3540 89
* 1 3537
+ 3542 240
= 17 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3541 3548
imp 3549 89
imp 3550 89
imp 3534 3551
imp 3552 89
imp 3553 89
imp 372 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
= 239 3040
imp 3563 89
all 3564
imp 3565 89
+ 3045 127
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3566 3572
imp 3573 89
imp 3574 89
imp 3037 3575
imp 3576 89
imp 3577 89
imp 372 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
* 59 1179
= 3587 17
imp 3588 89
imp 1146 3589
imp 3590 89
imp 3591 89
imp 3586 3592
imp 3593 89
imp 3594 89
imp 3562 3595
imp 3596 89
imp 3597 89
imp 3526 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
imp 3524 3612
imp 3613 89
imp 3519 3614
imp 3615 89
+ 935 457
= 3617 1036
= 1992 1050
imp 3619 89
all 3620
imp 3621 89
+ 1055 902
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 1045 3631
imp 3632 89
imp 3633 89
imp 372 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
= 2604 240
imp 2603 3643
imp 1112 3644
imp 3642 3645
imp 3618 3646
imp 3616 3647
all 3648
+ 1085 1
= 3650 1179
imp 3651 89
all 3652
imp 3653 89
= 902 0
imp 3654 3655
+ 1179 1
= 3657 1084
imp 3658 89
all 3659
imp 3660 89
+ 1076 112
= 3662 1038
v n20
= 169 3664
imp 3665 89
all 3666
imp 3667 89
imp 3668 396
all 3669
all 3670
s 3030
* 3672 5
s 3673
= 1046 3674
imp 3675 89
all 3676
imp 3677 89
* 1 3674
+ 3679 240
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3678 3685
imp 3686 89
imp 3687 89
imp 3671 3688
imp 3689 89
imp 3690 89
imp 372 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 239 3537
imp 3700 89
all 3701
imp 3702 89
+ 3542 127
= 17 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3703 3709
imp 3710 89
imp 3711 89
imp 3534 3712
imp 3713 89
imp 3714 89
imp 372 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
* 59 1084
= 3724 17
imp 3725 89
imp 1146 3726
imp 3727 89
imp 3728 89
imp 3723 3729
imp 3730 89
imp 3731 89
imp 3699 3732
imp 3733 89
imp 3734 89
imp 3663 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3661 3749
imp 3750 89
imp 3656 3751
imp 3752 89
+ 1036 494
= 3754 1179
imp 2860 1148
imp 1950 3756
imp 2040 3757
imp 3755 3758
imp 3753 3759
all 3760
all 3761
+ 1048 1
= 3763 1084
imp 3764 89
all 3765
imp 3766 89
= 935 0
imp 3767 3768
+ 1084 1
= 3770 1047
imp 3771 89
all 3772
imp 3773 89
+ 1038 112
= 3775 2005
v n21
= 169 3777
imp 3778 89
all 3779
imp 3780 89
imp 3781 396
all 3782
all 3783
s 3527
* 3785 5
s 3786
= 1046 3787
imp 3788 89
all 3789
imp 3790 89
* 1 3787
+ 3792 240
= 17 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3791 3798
imp 3799 89
imp 3800 89
imp 3784 3801
imp 3802 89
imp 3803 89
imp 372 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
= 239 3674
imp 3813 89
all 3814
imp 3815 89
+ 3679 127
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 3824 89
imp 3671 3825
imp 3826 89
imp 3827 89
imp 372 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
* 59 1047
= 3837 17
imp 3838 89
imp 1146 3839
imp 3840 89
imp 3841 89
imp 3836 3842
imp 3843 89
imp 3844 89
imp 3812 3845
imp 3846 89
imp 3847 89
imp 3776 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3774 3862
imp 3863 89
imp 3769 3864
imp 3865 89
imp 1146 3384
imp 2064 3867
imp 2151 3868
imp 2969 3869
imp 3866 3870
all 3871
all 3872
all 3873
+ 2013 1
= 3875 1047
imp 3876 89
all 3877
imp 3878 89
imp 3879 1028
+ 1047 1
= 3881 1076
imp 3882 89
all 3883
imp 3884 89
+ 2005 112
= 3886 2116
v n22
= 169 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 396
all 3893
all 3894
s 3664
* 3896 5
s 3897
= 1046 3898
imp 3899 89
all 3900
imp 3901 89
* 1 3898
+ 3903 240
= 17 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
imp 3911 89
imp 3895 3912
imp 3913 89
imp 3914 89
imp 372 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
= 239 3787
imp 3924 89
all 3925
imp 3926 89
+ 3792 127
= 17 3928
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
imp 3927 3933
imp 3934 89
imp 3935 89
imp 3784 3936
imp 3937 89
imp 3938 89
imp 372 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 1152
imp 3948 89
imp 3949 89
imp 3923 3950
imp 3951 89
imp 3952 89
imp 3887 3953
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
imp 3964 89
all 3965
imp 3966 89
imp 3885 3967
imp 3968 89
imp 3880 3969
imp 3970 89
imp 3449 1252
imp 3065 3972
imp 3425 3973
imp 3971 3974
all 3975
all 3976
all 3977
all 3978
+ 2124 1
= 3980 457
imp 3981 89
all 3982
imp 3983 89
imp 3984 1028
= 1030 1038
imp 3986 89
all 3987
imp 3988 89
= 1035 3030
v n23
= 169 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 396
all 3996
all 3997
s 3777
* 3999 5
s 4000
= 1046 4001
imp 4002 89
all 4003
imp 4004 89
* 1 4001
+ 4006 240
= 17 4007
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
imp 4005 4012
imp 4013 89
imp 4014 89
imp 3998 4015
imp 4016 89
imp 4017 89
imp 372 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 1155
imp 4027 89
imp 4028 89
imp 3990 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 3989 4043
imp 4044 89
imp 3985 4045
imp 4046 89
= 1177 1076
imp 3562 1253
imp 4048 4049
imp 4047 4050
all 4051
all 4052
all 4053
all 4054
all 4055
spec 1262 902 1705
spec 4056 494 4057
spec 3979 240 4058
spec 3874 127 4059
spec 3762 112 4060
spec 3649 17 4061
spec 3512 5 4062
mp 3412 4063 1705
mp 3380 4064 1705
mp 3378 4065 1705
mp 1348 4066 1705
mp 1672 4067 1705
subst 3354 3269 112 4068 3350
subst 3268 3269 3265 3353 4069
imp 2963 3417
imp 2064 3455
imp 4072 89
imp 4073 89
imp 2151 4074
imp 4075 89
imp 4076 89
imp 2969 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 2968 4091
imp 4092 89
imp 4071 4093
imp 4094 89
imp 3416 3518
imp 3449 3592
imp 4097 89
imp 4098 89
imp 3065 4099
imp 4100 89
imp 4101 89
imp 3425 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 3423 4116
imp 4117 89
imp 4096 4118
imp 4119 89
* 601 494
= 4121 127
imp 2677 4122
imp 3378 4123
imp 3505 4124
imp 3481 4125
imp 4120 4126
imp 3517 3655
imp 3586 3729
imp 4129 89
imp 4130 89
imp 3562 4131
imp 4132 89
imp 4133 89
imp 3526 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 3524 4148
imp 4149 89
imp 4128 4150
imp 4151 89
= 1147 240
imp 2603 4153
imp 1112 4154
imp 3642 4155
imp 3618 4156
imp 4152 4157
all 4158
imp 3654 3768
imp 3723 3842
imp 4161 89
imp 4162 89
imp 3699 4163
imp 4164 89
imp 4165 89
imp 3663 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 3661 4180
imp 4181 89
imp 4160 4182
imp 4183 89
imp 2860 3384
imp 1950 4185
imp 2040 4186
imp 3755 4187
imp 4184 4188
all 4189
all 4190
= 1036 0
imp 3767 4192
* 59 1076
= 4194 17
imp 4195 89
imp 1146 4196
imp 4197 89
imp 4198 89
imp 3836 4199
imp 4200 89
imp 4201 89
imp 3812 4202
imp 4203 89
imp 4204 89
imp 3776 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 3774 4219
imp 4220 89
imp 4193 4221
imp 4222 89
imp 1146 3451
imp 2064 4224
imp 2151 4225
imp 2969 4226
imp 4223 4227
all 4228
all 4229
all 4230
spec 3979 457 4058
spec 4231 127 4232
spec 4191 112 4233
spec 4159 17 4234
spec 4127 5 4235
mp 4095 4236 1705
mp 3380 4237 1705
mp 3378 4238 1705
mp 1348 4239 1705
mp 1672 4240 1705
subst 3267 112 3265 4070 4241
* 5 3296
= 1 3266
* 3277 457
spec 3345 457 3346
* 1 494
= 3266 4247
refl 3264
law 4249
subst 4248 69 3277 3336 4250
subst 3267 4245 4243 4246 4251
subst 4244 3264 4243 4252 4250
* 457 3277
* 494 3279
= 4255 1
* 5 3309
* 494 112
* 17 4258
= 4259 70
= 3259 4247
spec 66 457 1705
spec 4261 17 4262
refl 4257
law 4264
subst 4260 3309 3296 4263 4265
* 5 457
* 4267 17
* 17 494
* 4269 1
* 17 3259
= 4270 4271
spec 3303 457 3304
spec 4272 17 4273
* 457 5
* 4275 17
* 494 17
* 4277 112
= 4278 3311
spec 4261 5 4262
refl 4276
law 4281
subst 4279 4275 4267 4280 4282
= 1 4278
* 4277 1
* 494 70
= 4285 4286
* 902 5
* 4288 1
* 902 59
= 4289 4290
all 4291
spec 86 457 1705
spec 4292 5 4293
spec 4287 17 4294
subst 4284 4276 4254 4295 4282
subst 4256 4276 4268 4283 4296
subst 4256 4268 4257 4274 4297
subst 4256 4257 4243 4266 4298
= 3262 3259
* 457 69
refl 4301
law 4302
subst 4300 69 3277 3336 4303
subst 3263 4254 4243 4299 4304
subst 3263 4243 3264 4253 4305
subst 3263 3264 3265 4242 4306
subst 3261 69 193 1705 4307
mp 3246 3258 4308
mp 3243 1705 4309
intro 4310
gen 4311
mp 3207 3242 4312
intro 4313
dne 4314
mp 3204 1705 4315
intro 4316
gen 4317
mp 3202 3203 4318
intro 4319
dne 4320
mp 3200 1705 4321
intro 4322
gen 4323
mp 3197 3198 4324
intro 4325
dne 4326
mp 3199 1705 4327
intro 4328
gen 4329
mp 3197 3198 4330
intro 4331
dne 4332
mp 37 1705 4333
intro 4334
gen 4335
mp 1310 3195 4336
intro 4337
dne 4338
mp 104 1705 4339
intro 4340
imp 1589 191
imp 1499 4342
= 1814 17
imp 4344 89
all 4345
imp 4346 89
imp 4347 191
= 25 457
imp 4349 89
all 4350
imp 4351 89
= 1177 935
imp 1848 1275
imp 4354 89
imp 4355 89
imp 4353 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4352 4370
imp 4371 89
imp 4348 4372
imp 4373 89
imp 4374 191
imp 4347 4375
all 4376
spec 1300 112 1705
spec 4377 17 4378
spec 4343 1 4379
mp 1305 4380 1705
mp 1427 4381 1705
subst 2874 1 0 4382 3120
spec 4343 5 4379
mp 1305 4384 1705
mp 1402 4385 1705
subst 1704 0 1 4383 4386
mp 104 1705 4387
intro 4388
mp 3182 4341 4389
intro 4390
dne 4391
intro 4392
intro 4393
gen 4394
gen 4395
gen 4396
gen 4397
mp 1433 3181 4398
intro 4399
mp 1268 1705 1705
intro 4401
intro 4402
mp 1295 1705 4403
intro 4404
dne 4405
mp 1267 4406 1705
intro 4407
intro 4408
gen 4409
gen 4410
gen 4411
mp 1301 4400 4412
intro 4413
mp 1173 1705 1705
intro 4415
intro 4416
mp 1175 1705 4417
intro 4418
dne 4419
mp 1034 4420 2571
= 3269 112
= 3270 127
* 2808 494
= 4424 240
* 240 127
* 4426 902
= 4427 457
* 457 240
* 4429 935
= 4430 1
= 1 494
= 2105 1050
imp 4433 89
all 4434
imp 4435 89
+ 1055 935
= 17 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 89
imp 1045 4445
imp 4446 89
imp 4447 89
imp 372 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
= 3019 2015
imp 4457 89
all 4458
imp 4459 89
+ 2020 1036
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
imp 4468 89
imp 2012 4469
imp 4470 89
imp 4471 89
imp 372 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
= 400 2015
imp 4481 89
all 4482
imp 4483 89
+ 2020 112
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 2012 4493
imp 4494 89
imp 4495 89
imp 372 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
= 494 1
imp 4504 4505
imp 4480 4506
= 400 2126
imp 4508 89
all 4509
imp 4510 89
+ 2131 112
= 17 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 89
imp 2123 4520
imp 4521 89
imp 4522 89
imp 372 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 104
imp 3449 4532
all 4533
spec 567 1036 1705
spec 4534 457 4535
spec 4507 17 4536
mp 4456 4537 1705
mp 1075 4538 1705
refl 457
law 4540
subst 4432 457 17 4539 4541
* 1 240
* 4543 935
= 4544 112
= 1 457
= 1992 1087
imp 4547 89
all 4548
imp 4549 89
+ 1092 902
= 17 4551
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
imp 4550 4556
imp 4557 89
imp 4558 89
imp 1083 4559
imp 4560 89
imp 4561 89
imp 372 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
= 400 1050
imp 4571 89
all 4572
imp 4573 89
+ 1055 112
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4574 4580
imp 4581 89
imp 4582 89
imp 1045 4583
imp 4584 89
imp 4585 89
imp 372 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 457 1
imp 4594 4595
imp 4456 4596
imp 4504 104
imp 2064 4598
all 4599
spec 567 935 1705
spec 4600 240 4601
spec 4597 5 4602
mp 4570 4603 1705
mp 1112 4604 1705
refl 240
law 4606
subst 4546 240 5 4605 4607
* 70 935
= 4609 112
= 1 240
= 1023 1323
imp 4612 89
all 4613
imp 4614 89
+ 1328 494
= 17 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4615 4621
imp 4622 89
imp 4623 89
imp 1320 4624
imp 4625 89
imp 4626 89
imp 372 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
= 1992 1516
imp 4636 89
all 4637
imp 4638 89
+ 1521 902
= 17 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4639 4645
imp 4646 89
imp 4647 89
imp 1513 4648
imp 4649 89
imp 4650 89
imp 372 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
= 400 1516
imp 4660 89
all 4661
imp 4662 89
+ 1521 112
= 17 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
imp 4663 4669
imp 4670 89
imp 4671 89
imp 1513 4672
imp 4673 89
imp 4674 89
imp 372 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 2807
imp 4659 4684
= 400 1087
imp 4686 89
all 4687
imp 4688 89
+ 1092 112
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 4697 89
imp 1083 4698
imp 4699 89
imp 4700 89
imp 372 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 104
imp 1112 4710
all 4711
spec 567 494 1705
spec 4712 127 4713
spec 4685 1 4714
mp 4635 4715 1705
imp 800 396
all 4717
all 4718
* 261 5
s 4720
= 239 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 127
= 17 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 4734 89
imp 4719 4735
imp 4736 89
imp 4737 89
imp 372 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
+ 935 494
= 1035 4747
+ 1 127
+ 1 902
= 4749 4750
= 127 902
imp 4751 4752
+ 1 240
= 4754 13
= 240 5
imp 4755 4756
all 4757
spec 46 112 1705
spec 4758 494 4759
spec 4753 935 4760
+ 1036 127
= 4762 1
+ 1036 902
= 1 4764
refl 4747
law 4766
subst 4765 4747 1036 1705 4767
subst 4763 1036 4747 4768 1705
mp 4748 4761 4769
subst 4746 112 494 4770 1705
mp 2860 4716 4771
refl 127
law 4773
subst 4611 127 1 4772 4774
subst 4610 1 127 4775 1705
subst 4545 5 240 4608 4776
subst 4431 17 457 4542 4777
intro 4778
mp 1148 1705 1705
intro 4780
intro 4781
mp 1150 1705 4782
intro 4783
dne 4784
mp 1148 4779 4785
intro 4786
intro 2771
intro 4788
mp 1150 1705 4789
intro 4790
dne 4791
mp 1146 4787 4792
intro 4793
mp 1151 1705 1705
intro 4795
intro 4796
mp 1153 1705 4797
intro 4798
dne 4799
mp 1151 4794 4800
intro 4801
mp 1112 1705 1705
intro 4803
intro 4804
mp 1153 1705 4805
intro 4806
dne 4807
mp 1112 4802 4808
intro 4809
mp 1154 1705 1705
intro 4811
intro 4812
mp 1156 1705 4813
intro 4814
dne 4815
mp 1154 4810 4816
intro 4817
mp 1075 1705 1705
intro 4819
intro 4820
mp 1156 1705 4821
intro 4822
dne 4823
mp 1075 4818 4824
intro 4825
mp 1157 1705 1705
intro 4827
intro 4828
mp 1159 1705 4829
intro 4830
dne 4831
mp 1157 4826 4832
intro 4833
mp 1037 1705 1705
intro 4835
intro 4836
mp 1159 1705 4837
intro 4838
dne 4839
mp 1037 4834 4840
intro 4841
mp 1160 4842 1705
mp 4428 1705 4843
intro 4844
gen 4845
mp 1162 1705 4846
intro 4847
dne 4848
mp 4425 1705 4849
intro 4850
gen 4851
mp 1165 1705 4852
intro 4853
dne 4854
mp 4423 1705 4855
intro 4856
gen 4857
mp 1168 1705 4858
intro 4859
dne 4860
mp 4422 1705 4861
intro 4862
gen 4863
mp 1171 4421 4864
intro 4865
dne 4866
intro 4867
intro 4868
intro 4869
intro 4870
intro 4871
gen 4872
gen 4873
gen 4874
gen 4875
gen 4876
gen 4877
gen 4878
mp 1263 4414 4879
intro 4880
imp 493 592
all 4882
imp 1020 4883
all 4884
imp 424 592
all 4886
ind 1020
spec 426 1 1705
mp 424 4889 1705
subst 2874 1 51 4890 3120
spec 432 0 1705
subst 592 51 1 4891 4892
intro 4893
gen 4894
mp 4887 4888 4895
= 169 1022
imp 4897 89
all 4898
imp 4899 89
imp 4900 396
all 4901
all 4902
s 241
* 4904 5
s 4905
= 400 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 112
= 17 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 89
imp 4903 4920
imp 4921 89
imp 4922 89
imp 372 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
= 5 266
imp 4932 89
imp 1146 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4931 4938
spec 538 5 1705
spec 4939 1 4940
mp 493 4941 1705
subst 2810 5 529 1705 2870
= 428 261
imp 4944 89
all 4945
imp 4946 89
= 428 238
imp 4948 89
all 4949
imp 4950 89
= 428 246
imp 4952 89
all 4953
imp 4954 89
imp 592 4955
imp 4951 4956
spec 599 168 1705
spec 4957 1 4958
spec 432 17 1705
mp 4947 4959 4960
imp 1146 592
spec 4962 1 1705
mp 528 4963 1705
mp 592 4961 4964
subst 592 529 5 4943 4965
intro 4966
mp 530 1705 1705
intro 4968
intro 4969
mp 532 1705 4970
intro 4971
dne 4972
mp 530 4967 4973
intro 4974
mp 528 1705 1705
intro 4976
intro 4977
mp 532 1705 4978
intro 4979
dne 4980
mp 528 4975 4981
intro 4982
mp 533 4983 1705
mp 588 1705 4984
intro 4985
gen 4986
mp 535 4942 4987
intro 4988
dne 4989
intro 4990
gen 4991
intro 4992
gen 4993
mp 4885 4896 4994
mp 1021 4881 4995
intro 4996
imp 493 89
all 4998
imp 4999 89
imp 1017 5000
all 5001
imp 424 89
all 5003
imp 5004 89
ind 1017
spec 5003 51 1705
mp 584 5007 1705
intro 5008
mp 5005 5006 5009
imp 4931 89
all 5011
imp 5012 89
spec 5011 58 1705
* 241 112
s 5015
+ 5016 1
= 5017 4906
imp 5018 89
all 5019
imp 5020 89
+ 4911 5015
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 4903 5030
imp 5031 89
imp 5032 89
imp 372 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 528 5041
spec 1013 5 1705
spec 5042 1 5043
mp 984 5044 1705
mp 1011 5014 5045
intro 5046
mp 5013 1705 5047
intro 5048
gen 5049
mp 1016 1705 5050
intro 5051
dne 5052
intro 5053
gen 5054
mp 5002 5010 5055
mp 1018 4997 5056
intro 5057
* 241 127
s 5059
+ 5060 1
= 5061 4906
imp 5062 89
all 5063
imp 5064 89
+ 4911 5059
= 17 5066
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
imp 5065 5071
imp 5072 89
imp 5073 89
imp 4903 5074
imp 5075 89
imp 5076 89
imp 372 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
= 169 1222
imp 5086 89
all 5087
imp 5088 89
imp 5089 396
all 5090
all 5091
* 458 240
s 5093
+ 5094 1
s 458
* 5096 5
s 5097
= 5095 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 5093
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5111 89
imp 5092 5112
imp 5113 89
imp 5114 89
imp 372 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
= 7 685
imp 5124 89
all 5125
imp 5126 89
* 1 685
+ 5128 5
= 457 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5127 5134
imp 5135 89
imp 5136 307
imp 5089 5137
all 5138
all 5139
imp 5140 89
imp 5111 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
s 1022
* 5149 5
s 5150
= 400 5151
imp 5152 89
all 5153
imp 5154 89
* 1 5151
+ 5156 112
= 17 5157
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
imp 5155 5162
imp 5163 89
= 169 1187
imp 5165 89
all 5166
imp 5167 89
imp 815 307
imp 5168 5169
all 5170
all 5171
imp 5172 89
imp 5164 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
* 261 17
= 935 904
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 901 5187
imp 5188 89
imp 5189 307
imp 895 5190
all 5191
all 5192
imp 5193 89
imp 891 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
all 5202
all 5203
spec 927 5 1705
spec 5204 1 5205
spec 925 261 5206
spec 5181 5182 5207
imp 5168 396
all 5209
all 5210
* 1022 457
s 5212
+ 5213 1
= 5214 5151
imp 5215 89
all 5216
imp 5217 89
+ 5156 5212
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 89
imp 5211 5227
imp 5228 89
imp 5229 89
imp 372 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
= 169 1321
imp 5239 89
all 5240
imp 5241 89
imp 5242 396
all 5243
all 5244
* 1222 494
s 5246
+ 5247 1
s 1222
* 5249 5
s 5250
= 5248 5251
imp 5252 89
all 5253
imp 5254 89
* 1 5251
+ 5256 5246
= 17 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 5255 5262
imp 5263 89
imp 5264 89
imp 5245 5265
imp 5266 89
imp 5267 89
imp 372 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
= 112 365
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 363 5281
imp 5282 89
= 240 300
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 298 5288
imp 5289 89
= 240 388
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 386 5295
imp 5296 89
imp 5290 5297
imp 5168 5298
all 5299
all 5300
= 112 5219
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5218 5306
imp 5307 89
imp 5308 89
imp 5301 5309
imp 5310 89
imp 5311 89
imp 5283 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
spec 5274 5 1705
spec 5315 1 1705
* 51 112
s 5320
= 357 5321
imp 5322 89
all 5323
imp 5324 89
* 1 5321
+ 5326 51
= 127 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5325 5332
imp 5333 89
= 428 458
imp 5335 89
all 5336
imp 5337 89
= 428 1022
imp 5339 89
all 5340
imp 5341 89
* 51 127
s 5343
= 7 5344
imp 5345 89
all 5346
imp 5347 89
* 1 5344
+ 5349 5
= 240 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5348 5355
imp 5356 89
* 51 17
s 5358
= 7 5359
imp 5360 89
all 5361
imp 5362 89
* 1 5359
+ 5364 5
= 112 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5363 5370
imp 5371 89
imp 5357 5372
imp 5342 5373
spec 5139 0 1705
spec 5374 51 5375
spec 432 240 1705
mp 5338 5376 5377
mp 5334 5378 1705
mp 372 1705 5379
= 5 494
imp 5381 89
* 380 240
s 5383
= 379 5384
imp 5385 89
all 5386
imp 5387 89
* 1 5384
+ 5389 377
= 457 5390
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 5388 5395
imp 5396 89
+ 380 1
= 5398 1222
imp 5399 89
all 5400
imp 5401 89
s 261
+ 5403 1
= 5404 1187
imp 5405 89
all 5406
imp 5407 89
* 5403 457
s 5409
= 7 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 5
= 494 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
* 5403 127
s 5424
= 7 5425
imp 5426 89
all 5427
imp 5428 89
* 1 5425
+ 5430 5
= 240 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5429 5436
imp 5437 89
imp 5423 5438
imp 5408 5439
imp 911 5136
imp 5242 5441
all 5442
spec 5443 6 1705
spec 5440 58 5444
= 400 5
imp 5446 89
all 5447
imp 5448 89
= 5404 6
imp 5450 89
all 5451
imp 5452 89
imp 5449 5453
spec 175 6 1705
spec 5454 494 5455
mp 1116 5456 1705
mp 5402 5445 5457
= 400 935
imp 5459 89
all 5460
imp 5461 89
* 261 457
s 5463
= 7 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 5
= 494 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
+ 4721 1
= 5478 5410
imp 5479 89
all 5480
imp 5481 89
+ 5415 4720
= 494 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5477 5490
imp 5462 5491
* 380 494
s 5493
= 379 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 377
= 902 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
imp 911 5507
imp 1218 5508
all 5509
spec 5510 5 1705
spec 5492 1 5511
mp 1116 5512 1705
all 5443
= 169 1514
imp 5515 89
all 5516
imp 5517 89
imp 5518 945
all 5519
all 5520
= 400 1187
imp 5522 89
all 5523
imp 5524 89
imp 348 5477
imp 5525 5526
imp 5521 5527
= 169 1085
imp 5529 89
all 5530
imp 5531 89
* 168 935
s 5533
= 7 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 5
= 1036 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5547 911
imp 5532 5548
all 5549
all 5550
imp 5136 911
imp 5242 5552
imp 5551 5553
all 5554
* 168 1036
s 5556
= 7 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 5
= 1179 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
imp 5570 944
imp 800 5571
all 5572
all 5573
imp 815 944
imp 952 5575
imp 5574 5576
all 5577
all 5578
* 168 1179
s 5580
= 7 5581
imp 5582 89
all 5583
imp 5584 89
* 1 5581
+ 5586 5
= 1084 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5585 5592
imp 5593 89
= 1036 808
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 806 5599
imp 5600 89
imp 5594 5601
imp 800 5602
all 5603
all 5604
= 902 856
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 854 5610
imp 5611 89
imp 5612 5547
imp 952 5613
imp 5605 5614
all 5615
all 5616
all 5617
* 168 1084
s 5619
= 7 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 5
= 1047 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
imp 5633 815
imp 800 5634
all 5635
all 5636
imp 959 5570
imp 952 5638
imp 5637 5639
all 5640
all 5641
all 5642
all 5643
= 1076 937
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 934 5649
imp 5650 89
imp 5651 815
imp 800 5652
all 5653
all 5654
= 1084 808
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 806 5660
imp 5661 89
imp 959 5662
imp 952 5663
imp 5655 5664
all 5665
all 5666
all 5667
all 5668
all 5669
spec 968 240 1705
spec 5670 127 5671
spec 5644 112 5672
spec 5618 17 5673
spec 5579 1022 5674
spec 5555 5 5675
spec 5528 1 5676
mp 5514 5677 1705
mp 5089 5678 1705
mp 307 5679 1705
mp 5136 5513 5680
mp 5397 5458 5681
intro 5682
= 25 902
imp 5684 89
all 5685
imp 5686 89
imp 1704 89
imp 5688 5449
imp 121 5689
spec 210 5 1705
spec 5690 494 5691
= 400 6
imp 5693 89
all 5694
imp 5695 89
imp 5696 121
spec 615 5 1705
spec 5697 494 5698
mp 5089 5699 1705
mp 5687 5692 5700
mp 5382 5701 1705
mp 1116 5683 5702
mp 395 1705 5703
intro 5704
* 6 17
s 5706
+ 5707 1
s 6
* 5709 127
s 5710
= 5708 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 5706
= 240 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
subst 2810 5 494 1705 2870
+ 1189 1
s 1187
* 5727 127
s 5728
= 5726 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 1188
= 240 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
* 1222 112
s 5743
= 7 5744
imp 5745 89
all 5746
imp 5747 89
* 1 5744
+ 5749 5
= 127 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5748 5755
imp 5756 89
= 1023 5744
imp 5758 89
all 5759
imp 5760 89
+ 5749 494
= 127 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5761 5767
imp 5768 89
* 1187 127
s 5770
= 1992 5771
imp 5772 89
all 5773
imp 5774 89
* 1 5771
+ 5776 902
= 240 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5775 5782
imp 5783 89
= 7 5771
imp 5785 89
all 5786
imp 5787 89
+ 5776 5
= 240 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 4505
imp 5784 5797
* 1321 240
s 5799
= 169 5800
imp 5801 89
all 5802
imp 5803 89
* 1 5800
+ 5805 17
= 457 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5804 5811
imp 5812 89
= 7 5800
imp 5814 89
all 5815
imp 5816 89
+ 5805 5
= 457 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5817 5823
imp 5824 89
imp 5825 104
imp 5813 5826
all 5827
= 169 5464
imp 5829 89
all 5830
imp 5831 89
+ 5469 17
= 494 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5832 5838
imp 5839 89
imp 5477 104
imp 5840 5841
all 5842
all 5843
= 902 329
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
imp 327 5849
imp 5850 89
= 902 341
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 340 5856
imp 5857 89
imp 5858 104
imp 5851 5859
all 5860
all 5861
all 5862
spec 354 112 1705
spec 5863 17 5864
spec 5844 494 5865
spec 5828 457 5866
spec 5798 1 5867
* 1222 240
s 5869
= 1023 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 494
= 457 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
= 1992 1222
imp 5884 89
all 5885
imp 5886 89
= 2105 1187
imp 5888 89
all 5889
imp 5890 89
* 1187 457
s 5892
= 7 5893
imp 5894 89
all 5895
imp 5896 89
* 1 5893
+ 5898 5
= 494 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5897 5904
imp 5905 89
imp 5906 5796
imp 5891 5907
spec 5443 494 1705
spec 5908 457 5909
spec 92 1022 1705
mp 5887 5910 5911
mp 5883 5912 1705
mp 5769 5868 5913
= 169 729
imp 5915 89
all 5916
imp 5917 89
* 1 729
+ 5919 17
= 240 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5918 5925
imp 5926 89
subst 5927 5 494 1705 1705
mp 5757 5914 5928
subst 5742 457 1 5929 1705
subst 5724 494 5 5725 5930
mp 395 1705 5931
intro 5932
mp 5382 5705 5933
intro 5934
dne 5935
intro 5936
intro 5937
gen 5938
gen 5939
mp 5092 1705 5940
mp 5111 5941 1705
intro 5942
mp 5114 5380 5943
intro 5944
mp 5117 5319 5945
intro 5946
mp 5317 5318 5947
intro 5948
intro 5949
mp 5140 1705 1705
intro 5951
intro 5952
mp 5142 1705 5953
intro 5954
dne 5955
mp 5140 5950 5956
intro 5957
mp 5111 1705 1705
intro 5959
intro 5960
mp 5142 1705 5961
intro 5962
dne 5963
mp 5111 5958 5964
intro 5965
mp 5143 5966 1705
mp 5276 1705 5967
intro 5968
gen 5969
mp 5145 1705 5970
intro 5971
dne 5972
mp 5238 1705 5973
intro 5974
gen 5975
mp 5148 5208 5976
intro 5977
dne 5978
intro 5979
mp 891 1705 1705
intro 5981
intro 5982
mp 974 1705 5983
intro 5984
dne 5985
mp 891 5980 5986
intro 5987
mp 972 1705 1705
intro 5989
intro 5990
mp 974 1705 5991
intro 5992
dne 5993
mp 972 5988 5994
intro 5995
mp 975 1705 1705
intro 5997
intro 5998
mp 977 1705 5999
intro 6000
dne 6001
mp 975 5996 6002
intro 6003
mp 372 1705 1705
intro 6005
intro 6006
mp 977 1705 6007
intro 6008
dne 6009
mp 372 6004 6010
intro 6011
mp 978 6012 1705
mp 5123 1705 6013
intro 6014
gen 6015
mp 980 1705 6016
intro 6017
dne 6018
mp 5085 1705 6019
intro 6020
gen 6021
mp 983 1705 6022
intro 6023
dne 6024
intro 6025
gen 6026
gen 6027
mp 1014 5058 6028
intro 6029
* 261 494
s 6031
= 7 6032
imp 6033 89
all 6034
imp 6035 89
* 1 6032
+ 6037 5
= 902 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6036 6043
imp 6044 89
imp 6045 89
all 6046
imp 944 89
all 6048
imp 6049 89
= 1036 300
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 298 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
all 6060
spec 455 457 1705
spec 6061 240 6062
spec 6050 5 6063
= 169 6032
imp 6065 89
all 6066
imp 6067 89
+ 6037 17
= 902 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6068 6074
imp 6075 89
* 238 902
s 6077
= 7 6078
imp 6079 89
all 6080
imp 6081 89
* 1 6078
+ 6083 5
= 935 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6082 6089
imp 6090 89
= 169 688
imp 6092 89
all 6093
imp 6094 89
* 1 688
+ 6096 17
= 457 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
= 7 688
imp 6105 89
all 6106
imp 6107 89
+ 6096 5
= 457 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
* 238 457
s 6117
= 169 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 17
= 494 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
= 7 6118
imp 6132 89
all 6133
imp 6134 89
+ 6123 5
= 494 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6135 6141
imp 6142 89
imp 6143 104
imp 6131 6144
* 241 494
s 6146
= 169 6147
imp 6148 89
all 6149
imp 6150 89
* 1 6147
+ 6152 17
= 902 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6151 6158
imp 6159 89
= 7 6147
imp 6161 89
all 6162
imp 6163 89
+ 6152 5
= 902 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 104
imp 6160 6173
all 6174
* 261 902
s 6176
= 169 6177
imp 6178 89
all 6179
imp 6180 89
* 1 6177
+ 6182 17
= 935 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6181 6188
imp 6189 89
= 7 6177
imp 6191 89
all 6192
imp 6193 89
+ 6182 5
= 935 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6194 6200
imp 6201 89
imp 6202 104
imp 6190 6203
all 6204
all 6205
= 1036 329
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 327 6211
imp 6212 89
= 1036 341
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 340 6218
imp 6219 89
imp 6220 104
imp 6213 6221
all 6222
all 6223
all 6224
spec 354 240 1705
spec 6225 127 6226
spec 6206 17 6227
spec 6175 1 6228
spec 6145 5 6229
= 400 127
imp 6231 89
all 6232
imp 6233 89
= 239 240
imp 6235 89
all 6236
imp 6237 89
imp 6091 6143
imp 6238 6239
imp 895 5548
all 6241
spec 6242 17 1705
spec 6240 1 6243
mp 6234 6244 1705
mp 6045 6245 1705
mp 6116 6230 6246
mp 6104 6247 1705
subst 6091 1 5 6248 1705
mp 6076 1705 6249
intro 6250
gen 6251
mp 6047 6064 6252
intro 6253
dne 6254
intro 6255
intro 6256
intro 6257
gen 6258
gen 6259
gen 6260
gen 6261
gen 6262
gen 6263
gen 6264
mp 969 6030 6265
intro 6266
imp 672 631
imp 592 6268
all 6269
+ 240 17
+ 6271 1
= 6272 5
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6270 6277
imp 6278 89
imp 6279 89
imp 592 6280
imp 6281 89
imp 6282 89
all 6283
+ 1312 1
= 6285 5
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 634 6290
imp 6291 89
imp 6292 89
imp 592 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
spec 644 113 1705
spec 6298 5 6299
imp 944 307
imp 498 6301
all 6302
all 6303
imp 6304 89
imp 551 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 911 863
imp 895 6314
all 6315
all 6316
imp 6317 89
all 6318
= 1746 5
imp 6320 89
all 6321
imp 6322 89
imp 3191 631
imp 592 6324
all 6325
= 1030 5
imp 6327 89
all 6328
imp 6329 89
imp 944 863
imp 498 6331
all 6332
all 6333
imp 6334 89
all 6335
imp 6336 89
imp 6330 6337
imp 6326 6338
imp 592 6339
imp 5547 863
imp 800 6341
all 6342
all 6343
imp 6344 89
all 6345
imp 6346 89
imp 2547 6347
imp 634 6348
imp 592 6349
all 6350
= 1998 5
imp 6352 89
all 6353
imp 6354 89
= 1179 808
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 806 6360
imp 6361 89
imp 6362 863
imp 800 6363
all 6364
all 6365
imp 6366 89
all 6367
imp 6368 89
imp 6355 6369
imp 634 6370
imp 592 6371
all 6372
all 6373
spec 876 127 1705
spec 6374 112 6375
spec 6351 17 6376
spec 6340 1 6377
mp 592 6378 1705
mp 6270 6379 1705
= 1746 6271
imp 6381 89
all 6382
imp 6383 89
= 1030 1312
imp 6385 89
all 6386
imp 6387 89
imp 6289 6330
imp 6388 6389
= 1920 17
imp 6391 89
all 6392
imp 6393 89
imp 108 2547
imp 6394 6395
all 6396
+ 127 5
spec 125 127 1705
spec 6397 6398 6399
spec 6390 1 6400
= 6398 6398
spec 6382 5 1705
refl 6398
law 6404
mp 6402 6403 6405
intro 6406
mp 6384 6401 6407
mp 6276 6408 1705
mp 6323 6380 6409
imp 5547 307
imp 1116 6411
all 6412
all 6413
imp 6414 89
imp 2321 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
= 239 5016
imp 6424 89
all 6425
imp 6426 89
* 1 5016
+ 6428 127
= 5 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
= 127 5129
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 5127 6441
imp 6442 89
= 112 5129
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 5127 6448
imp 6449 89
imp 6443 6450
imp 498 6451
all 6452
all 6453
imp 6454 89
imp 6436 6455
imp 6456 89
imp 6457 89
all 6458
imp 3191 720
imp 592 6460
all 6461
= 8 457
imp 6463 89
all 6464
imp 6465 89
imp 6466 786
imp 592 6467
all 6468
* 458 127
s 6470
= 169 6471
imp 6472 89
all 6473
imp 6474 89
* 1 6471
+ 6476 17
= 5 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6475 6482
imp 6483 89
= 240 808
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 806 6489
imp 6490 89
imp 6491 822
imp 1116 6492
all 6493
all 6494
imp 6495 89
imp 6484 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 627 6501
imp 6469 6502
imp 782 6503
imp 627 676
imp 592 6505
all 6506
= 5 6097
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6095 6512
imp 6513 89
= 457 904
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 901 6519
imp 6520 89
= 112 904
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 901 6526
imp 6527 89
imp 6521 6528
imp 800 6529
all 6530
all 6531
imp 6532 89
imp 6514 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 672 6538
imp 6507 6539
imp 668 6540
all 6541
spec 838 1 1705
spec 837 5 6543
spec 6542 112 6544
spec 6504 17 6545
mp 588 6546 1705
mp 6462 6547 1705
= 6285 17
imp 6549 89
all 6550
imp 6551 89
= 113 1312
imp 6553 89
all 6554
imp 6555 89
= 128 3379
imp 6557 89
all 6558
imp 6559 89
+ 3379 1
= 6561 5
imp 6562 89
all 6563
imp 6564 89
imp 6565 848
imp 6560 6566
= 1746 17
imp 6568 89
all 6569
imp 6570 89
imp 108 6323
imp 6571 6572
all 6573
spec 125 17 1705
spec 6574 6271 6575
spec 6567 5 6576
+ 17 240
= 6578 6271
spec 6554 240 1705
+ 1 112
= 113 6581
spec 15 17 1705
spec 6582 240 6583
mp 6579 6580 6584
intro 6585
mp 6556 6577 6586
mp 6552 6587 1705
mp 117 6548 6588
= 1814 1623
imp 6590 89
all 6591
imp 6592 89
+ 1628 457
= 17 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6593 6599
imp 6600 89
imp 5570 307
imp 1618 6602
all 6603
all 6604
imp 6605 89
imp 6601 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
spec 6612 1 1705
imp 944 6450
imp 498 6616
all 6617
all 6618
imp 6619 89
imp 6436 6620
imp 6621 89
spec 6418 17 1705
mp 6436 1705 1705
= 400 902
imp 6625 89
all 6626
imp 6627 89
= 240 5470
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 5468 6633
imp 6634 89
= 127 5470
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 5468 6640
imp 6641 89
imp 6635 6642
imp 6628 6643
= 240 904
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 901 6649
imp 6650 89
imp 6521 6651
imp 1618 6652
all 6653
spec 6654 5 1705
spec 6644 1 6655
mp 498 6656 1705
* 261 935
s 6658
= 7 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 5
= 1036 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
imp 6672 6635
imp 6628 6673
imp 5570 6521
imp 1618 6675
all 6676
spec 6677 5 1705
spec 6674 1 6678
mp 498 6679 1705
mp 944 6680 1705
mp 6443 6657 6681
intro 6682
intro 6683
gen 6684
gen 6685
mp 6619 6624 6686
intro 6687
mp 6622 6623 6688
intro 6689
mp 6420 6615 6690
intro 6691
intro 6692
mp 6454 1705 1705
intro 6694
intro 6695
mp 6456 1705 6696
intro 6697
dne 6698
mp 6454 6693 6699
intro 6700
intro 6624
intro 6702
mp 6456 1705 6703
intro 6704
dne 6705
mp 6436 6701 6706
intro 6707
mp 6457 6708 1705
mp 6614 1705 6709
intro 6710
gen 6711
mp 6459 6589 6712
intro 6713
dne 6714
mp 6423 1705 6715
intro 6716
gen 6717
mp 6319 6410 6718
intro 6719
dne 6720
intro 6721
mp 6276 1705 1705
intro 6723
intro 6724
mp 6278 1705 6725
intro 6726
dne 6727
mp 6276 6722 6728
intro 6729
mp 6270 1705 1705
intro 6731
intro 6732
mp 6278 1705 6733
intro 6734
dne 6735
mp 6270 6730 6736
intro 6737
mp 6279 1705 1705
intro 6739
intro 6740
mp 6281 1705 6741
intro 6742
dne 6743
mp 6279 6738 6744
intro 6745
mp 592 1705 1705
intro 6747
intro 6748
mp 6281 1705 6749
intro 6750
dne 6751
mp 592 6746 6752
intro 6753
mp 6282 6754 1705
mp 6313 1705 6755
intro 6756
gen 6757
mp 6284 6300 6758
intro 6759
dne 6760
gen 6761
gen 6762
gen 6763
gen 6764
mp 928 6267 6765
intro 6766
= 169 127
imp 6768 89
all 6769
imp 6770 89
imp 911 6450
imp 6771 6772
all 6773
all 6774
imp 6775 89
all 6776
imp 6777 89
imp 627 6778
all 6779
spec 6779 5 1705
spec 92 5 1705
mp 2246 6781 6782
intro 6783
= 169 238
imp 6785 89
all 6786
imp 6787 89
imp 6788 6772
all 6789
all 6790
imp 6791 89
all 6792
imp 6793 89
imp 727 6794
imp 6779 6795
all 6796
= 2 17
imp 6798 89
all 6799
imp 6800 89
imp 376 864
all 6802
all 6803
imp 6804 89
all 6805
imp 6806 89
imp 6801 6807
ind 6779
= 0 300
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 298 6814
imp 6815 89
imp 5136 6816
imp 376 6817
all 6818
all 6819
spec 6805 0 1705
spec 181 5 1705
= 400 0
imp 6823 89
all 6824
imp 6825 89
imp 97 5449
imp 6826 6827
= 239 17
imp 6829 89
all 6830
imp 6831 89
= 239 5
imp 6833 89
all 6834
imp 6835 89
imp 108 6836
imp 6832 6837
all 6838
spec 125 6 1705
spec 6839 0 6840
spec 6828 5 6841
mp 376 6842 1705
spec 97 5 1705
mp 6801 6843 6844
mp 2241 6822 6845
intro 6846
dne 6847
intro 6848
intro 6849
gen 6850
gen 6851
mp 6820 6821 6852
intro 6853
intro 6854
mp 6808 6809 6855
mp 627 1705 1705
= 169 241
imp 6858 89
all 6859
imp 6860 89
imp 944 822
imp 6861 6862
all 6863
all 6864
imp 6865 89
all 6866
imp 6867 89
imp 5477 89
all 6869
imp 911 89
all 6871
imp 6872 89
= 935 300
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 298 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
all 6883
spec 455 240 1705
spec 6884 127 6885
spec 6873 5 6886
imp 5547 6528
imp 462 6888
all 6889
all 6890
imp 6891 89
all 6892
imp 6893 89
* 238 240
s 6895
= 169 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 17
= 5 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
imp 6651 6528
imp 895 6910
all 6911
all 6912
imp 6913 89
imp 6909 6914
imp 6915 89
imp 6916 89
all 6917
= 428 240
imp 6919 89
all 6920
imp 6921 89
= 59 457
imp 6923 89
all 6924
imp 6925 89
imp 3191 6926
imp 592 6927
all 6928
* 241 457
s 6930
= 169 6931
imp 6932 89
all 6933
imp 6934 89
* 1 6931
+ 6936 17
= 5 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6935 6942
imp 6943 89
= 457 937
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 934 6949
imp 6950 89
= 112 937
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 934 6956
imp 6957 89
imp 6951 6958
imp 498 6959
all 6960
all 6961
imp 6962 89
imp 6944 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 3191 6968
imp 6929 6969
imp 6922 6970
= 428 457
imp 6972 89
all 6973
imp 6974 89
= 59 494
imp 6976 89
all 6977
imp 6978 89
imp 627 6979
imp 592 6980
all 6981
= 5 6069
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6068 6987
imp 6988 89
= 494 5540
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 5538 6994
imp 6995 89
= 112 5540
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 5538 7001
imp 7002 89
imp 6996 7003
imp 800 7004
all 7005
all 7006
imp 7007 89
imp 6989 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 6466 7013
imp 6982 7014
imp 6975 7015
all 7016
= 902 808
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
imp 806 7022
imp 7023 89
imp 7024 822
imp 800 7025
all 7026
all 7027
imp 7028 89
imp 796 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 627 7034
imp 789 7035
imp 782 7036
all 7037
all 7038
spec 838 5 1705
spec 7039 112 7040
spec 7017 17 7041
spec 6971 1 7042
mp 668 7043 1705
= 8 494
imp 7045 89
all 7046
imp 7047 89
imp 7048 6926
imp 592 7049
spec 7050 1 1705
mp 592 7051 1705
= 128 457
imp 7053 89
all 7054
imp 7055 89
= 25 240
imp 7057 89
all 7058
imp 7059 89
imp 6323 108
imp 7060 7061
spec 125 1 1705
spec 124 112 7063
spec 7062 240 7064
mp 672 7065 1705
mp 7056 7066 1705
mp 6466 7052 7067
intro 7068
intro 7069
gen 7070
mp 679 7044 7071
= 1920 127
imp 7073 89
all 7074
imp 7075 89
imp 6355 108
imp 5687 7077
spec 124 457 7063
spec 7078 112 7079
* 238 494
s 7081
= 7 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 5
= 902 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
= 8 902
imp 7096 89
all 7097
imp 7098 89
imp 7095 7099
= 8 935
imp 7101 89
all 7102
imp 7103 89
imp 944 7104
all 7105
= 8 1036
imp 7107 89
all 7108
imp 7109 89
imp 6057 7110
all 7111
all 7112
spec 843 457 1705
spec 7113 240 7114
spec 7106 17 7115
spec 7100 1 7116
mp 5477 7117 1705
mp 7048 7080 7118
mp 7076 7119 1705
mp 672 7072 7120
imp 5570 6958
imp 4900 7122
all 7123
all 7124
imp 7125 89
all 7126
imp 7127 89
spec 7126 1 1705
= 5 240
imp 7130 89
= 400 494
imp 7132 89
all 7133
imp 7134 89
= 457 6195
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 6194 7140
imp 7141 89
= 127 6195
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 6194 7147
imp 7148 89
imp 7142 7149
imp 7135 7150
= 240 5540
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 5538 7156
imp 7157 89
imp 6996 7158
imp 1116 7159
all 7160
spec 7161 5 1705
spec 7151 1 7162
mp 895 7163 1705
* 261 1036
s 7165
= 7 7166
imp 7167 89
all 7168
imp 7169 89
* 1 7166
+ 7171 5
= 1179 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
imp 7170 7177
imp 7178 89
imp 7179 7142
imp 7135 7180
imp 5594 6996
imp 1116 7182
all 7183
spec 7184 5 1705
spec 7181 1 7185
mp 895 7186 1705
mp 5547 7187 1705
mp 6651 7164 7188
intro 7189
spec 5690 240 5691
spec 5697 240 5698
mp 462 7192 1705
mp 4352 7191 7193
mp 7131 7194 1705
mp 895 7190 7195
mp 6528 1705 7196
intro 7197
* 6 902
s 7199
= 169 7200
imp 7201 89
all 7202
imp 7203 89
* 1 7200
+ 7205 17
= 127 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7204 7211
imp 7212 89
subst 2810 5 240 1705 2870
* 458 935
s 7215
= 7 7216
imp 7217 89
all 7218
imp 7219 89
* 1 7216
+ 7221 5
= 1036 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7220 7227
imp 7228 89
* 1022 902
s 7230
= 7 7231
imp 7232 89
all 7233
imp 7234 89
* 1 7231
+ 7236 5
= 127 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7235 7242
imp 7243 89
= 239 7216
imp 7245 89
all 7246
imp 7247 89
+ 7221 127
= 1036 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7248 7254
imp 7255 89
* 1022 1036
s 7257
= 1046 7258
imp 7259 89
all 7260
imp 7261 89
* 1 7258
+ 7263 240
= 1179 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7262 7269
imp 7270 89
= 7 7258
imp 7272 89
all 7273
imp 7274 89
+ 7263 5
= 1179 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7275 7281
imp 7282 89
imp 7283 3268
imp 7271 7284
* 1222 1179
s 7286
= 169 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 17
= 1084 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
= 7 7287
imp 7301 89
all 7302
imp 7303 89
+ 7292 5
= 1084 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7304 7310
imp 7311 89
imp 7312 104
imp 7300 7313
all 7314
* 261 1084
s 7316
= 169 7317
imp 7318 89
all 7319
imp 7320 89
* 1 7317
+ 7322 17
= 1047 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7321 7328
imp 7329 89
= 7 7317
imp 7331 89
all 7332
imp 7333 89
+ 7322 5
= 1047 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7334 7340
imp 7341 89
imp 7342 104
imp 7330 7343
all 7344
all 7345
= 1076 329
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 327 7351
imp 7352 89
= 1076 341
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 340 7358
imp 7359 89
imp 7360 104
imp 7353 7361
all 7362
all 7363
all 7364
spec 354 935 1705
spec 7365 902 7366
spec 7346 240 7367
spec 7315 112 7368
spec 7285 1 7369
mp 7256 7370 1705
mp 7229 7371 1705
subst 7244 112 1 7372 1705
intro 7373
* 6 1036
s 7375
= 169 7376
imp 7377 89
all 7378
imp 7379 89
* 1 7376
+ 7381 17
= 1179 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 7380 7387
imp 7388 89
subst 4546 240 5 7214 4607
subst 7389 5 240 7390 1705
mp 7229 7374 7391
subst 7213 240 5 7214 7392
mp 6528 1705 7393
intro 7394
mp 7131 7198 7395
intro 7396
dne 7397
intro 7398
intro 7399
gen 7400
gen 7401
mp 6891 7129 7402
intro 7403
intro 7404
mp 6913 1705 1705
intro 7406
intro 7407
mp 6915 1705 7408
intro 7409
dne 7410
mp 6913 7405 7411
intro 7412
mp 6909 1705 1705
intro 7414
intro 7415
mp 6915 1705 7416
intro 7417
dne 7418
mp 6909 7413 7419
intro 7420
mp 6916 7421 1705
mp 7128 1705 7422
intro 7423
gen 7424
mp 6918 7121 7425
intro 7426
dne 7427
mp 6894 1705 7428
intro 7429
gen 7430
mp 6870 6887 7431
intro 7432
dne 7433
mp 6868 1705 7434
intro 7435
gen 7436
mp 6777 6857 7437
intro 7438
dne 7439
intro 7440
= 25 168
imp 7442 89
all 7443
imp 7444 89
imp 186 108
imp 7445 7446
spec 124 193 7063
spec 7447 17 7448
spec 102 1 1705
mp 102 7449 7450
mp 727 7451 1705
mp 627 7441 7452
intro 7453
intro 7454
gen 7455
mp 6797 6856 7456
mp 6780 6784 7457
intro 7458
intro 7459
intro 7460
gen 7461
gen 7462
gen 7463
gen 7464
mp 877 6767 7465
intro 7466
mp 304 1705 1705
intro 7468
intro 7469
mp 306 1705 7470
intro 7471
dne 7472
+ 5 299
= 7474 127
spec 7058 299 1705
* 5 323
+ 17 7477
= 7478 1
subst 4611 127 300 1705 4774
= 25 42
spec 15 5 1705
spec 7481 299 7482
subst 7479 300 127 7480 7483
mp 7475 7476 7484
intro 7485
mp 7060 1705 7486
intro 7487
gen 7488
mp 303 7473 7489
intro 7490
dne 7491
intro 7492
gen 7493
gen 7494
gen 7495
gen 7496
mp 844 7467 7497
intro 7498
= 7 127
imp 7500 89
all 7501
imp 7502 89
* 6 240
s 7504
* 7505 1
* 6896 17
s 7507
= 7506 7508
imp 7509 89
all 7510
imp 7511 89
imp 7503 7512
all 7513
imp 7514 89
all 7515
imp 204 676
imp 592 7517
all 7518
* 6 457
s 7520
* 7521 1
* 5464 17
s 7523
= 7522 7524
imp 7525 89
all 7526
imp 7527 89
imp 727 7528
all 7529
imp 7530 89
all 7531
imp 7532 89
imp 7519 7533
imp 668 7534
spec 744 17 1705
spec 7535 5 7536
mp 782 7537 1705
mp 789 7538 1705
= 400 6896
imp 7540 89
all 7541
imp 7542 89
+ 6901 112
= 5 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7543 7549
imp 7550 89
imp 911 6528
imp 895 7552
all 7553
all 7554
imp 7555 89
imp 7551 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
* 323 5
s 7562
* 322 240
+ 7564 17
* 7563 7565
+ 240 7566
= 7567 329
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 327 7572
imp 7573 89
* 6931 112
s 7575
* 6930 494
+ 7577 127
* 7576 7578
+ 494 7579
= 7580 808
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 806 7585
imp 7586 89
imp 815 7587
imp 800 7588
all 7589
all 7590
imp 7591 89
imp 7574 7592
imp 7593 89
s 308
* 293 127
+ 7596 5
* 7595 7597
+ 127 7598
spec 7559 7599 1705
= 25 322
imp 7601 89
all 7602
imp 7603 89
imp 121 5696
spec 175 5 1705
spec 7605 293 7606
= 128 322
imp 7608 89
all 7609
imp 7610 89
= 25 127
imp 7612 89
all 7613
imp 7614 89
= 113 240
imp 7616 89
all 7617
imp 7618 89
imp 6323 121
imp 7619 7620
= 128 17
imp 7622 89
all 7623
imp 7624 89
imp 108 848
imp 7625 7626
all 7627
spec 125 5 1705
spec 7628 112 7629
spec 7621 293 7630
mp 7615 7631 1705
+ 5343 1
= 7633 322
imp 7634 89
all 7635
imp 7636 89
= 128 5343
imp 7638 89
all 7639
imp 7640 89
* 51 240
= 1746 7642
imp 7643 89
all 7644
imp 7645 89
+ 7642 1
= 7647 5
imp 7648 89
all 7649
imp 7650 89
imp 7651 6323
imp 7646 7652
= 1030 17
imp 7654 89
all 7655
imp 7656 89
imp 108 6330
imp 7657 7658
all 7659
spec 125 112 1705
spec 7660 5320 7661
spec 7653 293 7662
= 112 5320
imp 3268 6323
spec 110 112 1705
spec 7665 5320 7666
= 1 5343
spec 56 112 1705
refl 5320
law 7670
subst 7668 5320 112 7669 7671
mp 7664 7667 7672
mp 7641 7663 7673
= 7647 246
imp 7675 89
all 7676
imp 7677 89
imp 6323 7678
imp 4951 7679
= 428 241
imp 7681 89
all 7682
imp 7683 89
+ 5358 1
= 7685 502
imp 7686 89
all 7687
imp 7688 89
imp 108 7689
imp 7684 7690
all 7691
= 7685 148
imp 7693 89
all 7694
imp 7695 89
imp 108 7696
imp 782 7697
all 7698
all 7699
spec 157 51 1705
spec 7700 168 7701
spec 7692 112 7702
spec 7680 112 7703
mp 4947 7704 4960
spec 92 112 1705
mp 1889 7705 7706
mp 7637 7674 7707
mp 7611 7632 7708
mp 7604 7607 7709
mp 327 1705 7710
* 1 7597
+ 7712 127
* 7713 294
+ 7714 5
= 7599 7715
spec 7569 7713 1705
s 759
* 7718 7565
+ 240 7719
* 1 7565
+ 7721 240
* 7722 323
+ 7723 17
= 7720 7724
* 6896 1
s 7726
* 6895 457
+ 7728 5
* 7727 7729
+ 457 7730
* 1 7729
+ 7732 457
* 7733 6896
+ 7734 5
= 7731 7735
all 7736
* 6931 1
s 7738
* 6930 17
+ 7740 5
* 7739 7741
+ 17 7742
* 1 7741
+ 7744 17
* 7745 6931
+ 7746 5
= 7743 7747
all 7748
all 7749
spec 757 293 1705
spec 7750 127 7751
spec 7737 5 7752
spec 7725 1 7753
mp 7716 7717 7754
intro 7755
mp 7571 7711 7756
intro 7757
mp 7574 1705 7758
* 802 1
= 7760 7579
imp 7761 89
all 7762
imp 7763 89
* 6032 1
= 7765 5
imp 7766 89
all 7767
imp 7768 89
+ 902 5
= 7770 6069
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 6068 7775
imp 7776 89
imp 7769 7777
imp 6076 7778
+ 7728 112
* 7508 7780
= 169 6078
imp 7782 89
all 7783
imp 7784 89
+ 6083 17
= 935 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
* 6078 1
= 7794 5
imp 7795 89
all 7796
imp 7797 89
+ 935 5
= 7799 7786
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
imp 7785 7804
imp 7805 89
imp 7798 7806
imp 7793 7807
all 7808
= 169 6659
imp 7810 89
all 7811
imp 7812 89
+ 6664 17
= 1036 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
* 6659 1
= 7822 5
imp 7823 89
all 7824
imp 7825 89
+ 1036 5
= 7827 7814
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7813 7832
imp 7833 89
imp 7826 7834
imp 7821 7835
all 7836
all 7837
= 1179 329
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 327 7843
imp 7844 89
+ 1179 5
= 7846 329
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 327 7851
imp 7852 89
imp 763 7853
imp 7845 7854
all 7855
all 7856
all 7857
spec 777 457 1705
spec 7858 240 7859
spec 7838 5 7860
spec 7809 1 7861
spec 7779 7781 7862
mp 815 7863 1705
= 7760 7576
imp 7865 89
all 7866
imp 7867 89
* 458 494
s 7869
* 7870 127
s 7871
= 7765 7872
imp 7873 89
all 7874
imp 7875 89
* 7872 5
= 7765 7877
imp 7878 89
all 7879
imp 7880 89
imp 7876 7881
= 7794 17
imp 7883 89
all 7884
imp 7885 89
= 7794 69
imp 7887 89
all 7888
imp 7889 89
imp 7886 7890
all 7891
spec 612 7505 1705
spec 7892 7508 7893
spec 7882 7780 7894
= 7 457
imp 7896 89
all 7897
imp 7898 89
* 6 494
s 7900
* 7901 1
= 7902 7872
imp 7903 89
all 7904
imp 7905 89
imp 7899 7906
spec 7907 5 1705
mp 800 7908 1705
mp 7868 7895 7909
mp 7764 7864 7910
intro 7911
intro 7912
gen 7913
gen 7914
mp 7591 7759 7915
intro 7916
mp 7594 7600 7917
intro 7918
mp 7561 1705 7919
intro 7920
gen 7921
mp 7516 7539 7922
intro 7923
dne 7924
intro 7925
intro 7926
intro 7927
gen 7928
gen 7929
gen 7930
gen 7931
mp 839 7499 7932
intro 7933
mp 327 1705 1705
intro 7935
intro 7936
mp 335 1705 7937
intro 7938
dne 7939
mp 327 1705 7940
mp 333 1705 1705
intro 7942
intro 7943
mp 335 1705 7944
intro 7945
dne 7946
+ 457 17
= 7948 7544
imp 7949 89
all 7950
imp 7951 89
= 7726 17
imp 7953 89
all 7954
+ 6936 127
= 1505 7956
imp 7957 89
all 7958
imp 7959 89
* 8 6896
+ 7961 112
= 7948 7962
spec 7958 8 1705
* 18 6931
+ 7965 127
= 6581 7966
* 5 6896
+ 7968 112
subst 4432 457 7969 1705 4541
* 17 6931
+ 7971 127
+ 7972 1
= 7973 7966
= 1 112
* 6931 5
= 1 7976
refl 7726
law 7978
subst 7977 7726 17 1705 7979
refl 17
law 7981
subst 7975 17 7726 7980 7982
+ 7972 7976
= 7984 1
* 127 240
* 1 7986
* 5 7986
+ 3294 112
+ 7988 7989
+ 5 7990
+ 4543 7991
+ 7987 7992
+ 1 7993
= 1 7966
= 7966 1
+ 7988 3294
+ 5 7997
+ 4543 7998
+ 7987 7999
+ 1 8000
+ 8001 112
* 240 457
* 5 8003
* 17 8003
+ 8005 3296
+ 17 8006
+ 4267 8007
+ 8004 8008
+ 5 8009
+ 8010 127
= 8011 1
+ 8000 112
+ 1 8013
+ 8009 127
+ 5 8015
= 8016 8
= 8015 1
+ 7999 112
+ 7987 8019
+ 8008 127
+ 8004 8021
+ 8004 1
= 8022 8023
= 8021 1
+ 7998 112
+ 4543 8026
+ 8007 127
+ 4267 8028
+ 4267 1
= 8029 8030
= 8028 1
+ 7997 112
+ 5 8033
+ 8006 127
+ 17 8035
= 8036 25
+ 8006 1
+ 3296 1
+ 8005 8039
= 8038 8040
* 457 494
* 112 8042
+ 8043 5
+ 8044 1
+ 8043 8
= 8045 8046
all 8047
spec 23 7988 1705
spec 8048 3294 8049
spec 8041 112 8050
refl 8034
law 8052
subst 8037 8033 7990 8051 8053
+ 8007 1
+ 17 8038
= 8055 8056
+ 112 8
= 159 8058
all 8059
spec 23 5 1705
spec 8060 7997 8061
spec 8057 112 8062
subst 8032 8034 7991 8054 8063
refl 8027
law 8065
subst 8031 8026 7991 8064 8066
+ 8008 1
+ 4267 8055
= 8068 8069
+ 4269 5
+ 8071 1
+ 4269 8
= 8072 8073
all 8074
spec 23 4543 1705
spec 8075 7998 8076
spec 8070 112 8077
subst 8025 8027 7992 8067 8078
refl 8020
law 8080
subst 8024 8019 7992 8079 8081
+ 8009 1
+ 8004 8068
= 8083 8084
* 17 8042
+ 8086 5
+ 8087 1
+ 8086 8
= 8088 8089
all 8090
spec 23 7987 1705
spec 8091 7999 8092
spec 8085 112 8093
subst 8018 8020 7993 8082 8094
refl 8014
law 8096
subst 8017 8013 7993 8095 8097
+ 8010 1
+ 5 8083
= 8099 8100
spec 23 1 1705
spec 22 8000 8102
spec 8101 112 8103
subst 8012 8014 7994 8098 8104
= 7966 4749
= 7965 1
+ 7986 240
+ 51 8108
* 13 8109
+ 5 17
+ 8003 457
+ 51 8112
* 8111 8113
= 8114 1
+ 7987 4543
+ 1 8116
+ 8117 7998
+ 8004 4267
+ 5 8119
+ 8120 8007
= 8121 1
+ 8116 7998
+ 1 8123
+ 8119 8007
+ 5 8125
= 8126 8
+ 8119 1
+ 8004 8030
= 8128 8129
spec 8091 4543 8092
spec 8130 7998 8131
refl 8124
law 8133
subst 8127 8123 8000 8132 8134
+ 8120 1
+ 5 8128
= 8136 8137
spec 22 8116 8102
spec 8138 7998 8139
subst 8122 8124 8001 8135 8140
* 1 8109
* 5 8109
+ 8142 8143
* 5 8113
* 17 8113
+ 8145 8146
= 8147 1
+ 8117 8143
+ 8120 8146
= 8150 8136
= 8146 1
* 5 8108
+ 2521 8153
* 17 51
* 17 8112
+ 8155 8156
= 8157 1
+ 5 8153
+ 17 8156
= 8160 25
+ 8003 1
* 17 8162
+ 8005 70
= 8163 8164
* 112 8
+ 148 601
= 8166 8167
all 8168
spec 74 5 1705
spec 8169 7986 8170
spec 8165 240 8171
refl 8159
law 8173
subst 8161 8153 7997 8172 8174
+ 1 8156
= 8157 8176
spec 53 5 1705
refl 8154
law 8179
subst 8177 2521 5 8178 8180
subst 8158 8159 7998 8175 8181
* 17 428
+ 8155 70
= 8183 8184
spec 8169 51 8170
spec 8185 8108 8186
subst 8152 8154 7998 8182 8187
refl 8149
law 8189
subst 8151 8143 7998 8188 8190
+ 1 8146
= 8147 8192
= 8145 1
* 1 8108
+ 52 8195
* 5 8112
+ 2521 8197
= 8198 1
+ 1 8195
+ 5 8197
= 8201 8
* 5 8162
+ 8004 59
= 8203 8204
spec 74 1 1705
spec 73 7986 8206
spec 8205 240 8207
refl 8200
law 8209
subst 8202 8195 8116 8208 8210
+ 1 8197
= 8198 8212
refl 8196
law 8214
subst 8213 52 1 1706 8215
subst 8199 8200 8117 8211 8216
* 5 428
+ 2521 59
= 8218 8219
spec 73 51 8206
spec 8220 8108 8221
subst 8194 8196 8117 8217 8222
refl 8144
law 8224
subst 8193 8142 8117 8223 8225
subst 8148 8149 8118 8191 8226
* 8111 1
+ 59 70
= 8228 8229
spec 80 1 1705
spec 79 5 8231
spec 8230 8109 8232
subst 8115 8144 8118 8227 8233
subst 8115 8118 8001 8141 8234
* 13 6896
* 8111 6931
= 8237 8228
= 6931 1
+ 8108 51
+ 8112 51
= 8241 1
+ 51 240
+ 7986 8243
+ 8003 428
+ 51 8162
= 8245 8246
+ 8042 8
+ 8042 1
+ 5 8249
= 8248 8250
all 8251
spec 34 7986 1705
spec 8252 51 8253
spec 8247 240 8254
+ 240 51
+ 7986 8256
+ 457 51
+ 8003 8258
= 8259 8162
+ 1 457
= 1030 8261
spec 15 240 1705
spec 8262 51 8263
refl 8257
law 8265
subst 8260 8256 8243 8264 8266
+ 8112 1
+ 8003 1030
= 8268 8269
+ 8042 5
+ 8271 1
= 8272 8248
all 8273
spec 23 7986 1705
spec 8274 240 8275
spec 8270 51 8276
subst 8242 8257 8244 8267 8277
subst 8242 8244 8109 8255 8278
s 8108
= 1 8241
+ 8108 0
s 8282
+ 8112 0
s 8284
= 8285 193
add0 8108
law 8287
refl 8283
law 8289
subst 8286 8282 8108 8288 8290
addS 8108 0
law 8292
subst 8242 8283 8280 8291 8293
refl 8240
law 8295
subst 8281 8240 8280 8294 8296
= 6931 193
= 6930 1
+ 51 127
* 8300 240
* 8243 457
= 8302 1
+ 240 7986
spec 8262 7986 8263
+ 7642 7986
* 51 457
+ 8307 8003
+ 1 8003
= 8308 8309
spec 56 240 1705
refl 8306
law 8312
subst 8310 7642 240 8311 8313
* 8243 1
* 240 1
+ 55 8316
= 8315 8317
+ 51 5
* 8319 1
+ 55 59
= 8320 8321
all 8322
spec 80 51 1705
spec 8323 127 8324
spec 8318 240 8325
subst 8303 8306 8304 8314 8326
subst 8303 8304 8108 8305 8327
= 6930 3287
= 241 1
+ 127 51
= 1746 4754
spec 15 127 1705
spec 8332 51 8333
= 1 8256
= 8256 1
s 2365
+ 240 0
s 8338
= 8339 193
add0 127
law 8341
refl 8337
law 8343
subst 8340 2365 127 8342 8344
addS 127 0
law 8346
subst 8336 8337 238 8345 8347
refl 8331
law 8349
subst 8335 8331 238 8348 8350
subst 8330 8331 8300 8334 8351
refl 6895
law 8353
subst 8329 238 8300 8352 8354
subst 8299 8301 8108 8328 8355
refl 6896
law 8357
subst 8298 6895 8108 8356 8358
subst 8239 8280 8240 8297 8359
subst 8239 8240 8109 8279 8360
refl 8236
law 8362
subst 8238 6896 8109 8361 8363
= 7965 6936
spec 7481 1 7482
refl 7961
law 8367
subst 8365 8 13 8366 8368
subst 8107 8236 8110 8364 8369
subst 8107 8110 8001 8235 8370
refl 7962
law 8372
subst 8106 7961 8001 8371 8373
subst 7996 8002 7994 8105 8374
subst 7995 7962 7994 8375 8373
+ 7991 8117
+ 3296 127
+ 8005 8378
+ 17 8379
+ 8380 8120
= 8381 1
+ 4543 7990
+ 7987 8383
+ 1 8384
+ 5 8385
+ 4267 8379
+ 8004 8387
+ 5 8388
+ 17 8389
= 8390 1
+ 5 8384
+ 1 8392
+ 17 8388
+ 5 8394
= 8395 8
= 8394 1
+ 5 8383
+ 7987 8398
+ 17 8387
+ 8004 8400
= 8401 8023
+ 17 8030
+ 4267 25
= 8403 8404
+ 5 113
= 8058 8406
all 8407
spec 34 5 1705
spec 8408 4543 8409
spec 8405 7990 8410
refl 8399
law 8412
subst 8402 8398 7992 8411 8413
+ 17 8023
+ 8004 25
= 8415 8416
spec 8408 7987 8409
spec 8417 8383 8418
subst 8397 8399 7993 8414 8419
refl 8393
law 8421
subst 8396 8392 7993 8420 8422
spec 8408 1 8409
spec 32 8384 8424
subst 8391 8393 7994 8423 8425
+ 7990 8117
+ 5 8427
+ 8379 8120
+ 17 8429
= 8430 25
= 8429 1
+ 4543 7989
+ 7987 8433
+ 1 8434
+ 7988 8435
+ 4267 8378
+ 8004 8437
+ 5 8438
+ 8005 8439
= 8440 1
+ 7988 8434
+ 1 8442
+ 8005 8438
+ 5 8444
= 8445 8
= 8444 1
+ 7988 8433
+ 7987 8448
+ 8005 8437
+ 8004 8450
= 8451 8023
+ 8005 8030
+ 8005 1
+ 4267 8454
= 8453 8455
+ 8043 1
+ 5 8457
= 8046 8458
all 8459
spec 34 7988 1705
spec 8460 4543 8461
spec 8456 7989 8462
refl 8449
law 8464
subst 8452 8448 8383 8463 8465
+ 8005 8023
+ 8004 8454
= 8467 8468
spec 8460 7987 8461
spec 8469 8433 8470
subst 8447 8449 8384 8466 8471
refl 8443
law 8473
subst 8446 8442 8384 8472 8474
+ 8005 8
+ 5 8454
= 8476 8477
spec 8460 1 8461
spec 8478 8434 8479
subst 8441 8443 8385 8475 8480
+ 7989 8117
+ 7988 8482
+ 8378 8120
+ 8005 8484
= 8485 8454
= 8484 1
+ 4543 112
+ 7987 8488
+ 1 8489
+ 3294 8490
+ 4267 127
+ 8004 8492
+ 5 8493
+ 3296 8494
= 8495 1
+ 3294 8489
+ 1 8497
+ 3296 8493
+ 5 8499
= 8500 8
= 8499 1
+ 3294 8488
+ 7987 8503
+ 3296 8492
+ 8004 8505
= 8506 8023
+ 3296 8030
+ 4267 8039
= 8508 8509
* 112 494
+ 8511 8
+ 8511 1
+ 5 8513
= 8512 8514
all 8515
spec 34 3294 1705
spec 8516 4543 8517
spec 8510 112 8518
refl 8504
law 8520
subst 8507 8503 8433 8519 8521
+ 3296 8023
+ 8004 8039
= 8523 8524
spec 8516 7987 8517
spec 8525 8488 8526
subst 8502 8504 8434 8522 8527
refl 8498
law 8529
subst 8501 8497 8434 8528 8530
+ 3296 8
+ 5 8039
= 8532 8533
spec 8516 1 8517
spec 8534 8489 8535
subst 8496 8498 8435 8531 8536
+ 112 8117
+ 3294 8538
+ 127 8120
+ 3296 8540
= 8541 8039
= 8540 1
+ 112 8116
+ 1 8544
+ 127 8119
+ 5 8546
= 8547 8
= 8546 1
+ 112 4543
+ 7987 8550
+ 127 4267
+ 8004 8552
= 8553 8023
= 128 4749
spec 15 112 1705
spec 8555 4543 8556
refl 8551
law 8558
subst 8554 8550 8488 8557 8559
+ 127 8023
+ 8004 128
= 8561 8562
+ 240 8
+ 5 1746
= 8564 8565
all 8566
spec 34 112 1705
spec 8567 7987 8568
spec 8563 4543 8569
subst 8549 8551 8489 8560 8570
refl 8545
law 8572
subst 8548 8544 8489 8571 8573
+ 127 8
+ 5 128
= 8575 8576
spec 8567 1 8568
spec 8577 8116 8578
subst 8543 8545 8490 8574 8579
refl 8539
law 8581
subst 8542 8538 8490 8580 8582
+ 8378 1
+ 3296 128
= 8584 8585
+ 8511 5
+ 8587 1
= 8588 8512
all 8589
spec 23 3294 1705
spec 8590 112 8591
spec 8586 8117 8592
subst 8487 8539 8491 8583 8593
subst 8487 8491 8435 8537 8594
refl 8483
law 8596
subst 8486 8482 8435 8595 8597
+ 8379 1
+ 8005 8584
= 8599 8600
spec 8048 7989 8049
spec 8601 8117 8602
subst 8432 8483 8436 8598 8603
subst 8432 8436 8385 8481 8604
refl 8428
law 8606
subst 8431 8427 8385 8605 8607
+ 8380 1
+ 17 8599
= 8609 8610
spec 8060 7990 8061
spec 8611 8117 8612
subst 8382 8428 8386 8608 8613
subst 8382 8386 7994 8426 8614
+ 7991 7726
+ 8380 7976
= 8617 8609
= 7976 1
* 8109 1
* 8113 5
= 8621 1
* 8108 1
+ 55 8623
* 8112 5
+ 358 8625
= 8626 1
+ 1 8623
+ 5 8625
= 8629 8
= 8625 1
* 7986 1
+ 8632 8316
* 8003 5
+ 8634 4275
= 8635 1
+ 7987 8316
+ 8004 4275
= 8638 8023
spec 3288 1 3289
refl 8637
law 8641
subst 8639 8316 4543 8640 8642
+ 1 4275
= 8635 8644
= 8634 1
* 127 4543
* 240 4267
= 8648 1
* 1 127
* 8650 240
* 3294 1
* 5 8316
= 8652 8653
spec 86 1 1705
spec 85 127 8655
spec 8654 240 8656
* 2872 240
* 3307 457
= 8659 3287
= 8316 4543
spec 66 127 1705
spec 8661 1 8662
refl 8658
law 8664
subst 8660 2872 8650 8663 8665
= 1 8659
* 3307 1
* 240 59
= 8668 8669
* 4275 1
* 457 59
= 8671 8672
all 8673
spec 86 127 1705
spec 8674 1 8675
spec 8670 240 8676
subst 8667 8658 8647 8677 8665
subst 8649 8658 8651 8666 8678
subst 8649 8651 7987 8657 8679
* 127 8316
* 240 4275
= 8682 8316
refl 8681
law 8684
subst 8683 8316 4543 8640 8685
* 8003 1
* 240 3260
= 8687 8688
spec 8674 240 8675
spec 8689 1 8690
subst 8646 8681 8647 8686 8691
subst 8646 8647 7987 8680 8692
refl 8633
law 8694
subst 8645 8632 7987 8693 8695
subst 8636 8637 8116 8643 8696
* 8112 1
+ 8687 3260
= 8698 8699
* 8271 1
* 8042 1
+ 8702 59
= 8701 8703
all 8704
spec 80 7986 1705
spec 8705 240 8706
spec 8700 1 8707
subst 8631 8633 8116 8697 8708
refl 8628
law 8710
subst 8630 8623 8116 8709 8711
+ 1 8625
= 8626 8713
spec 56 1 1705
refl 8624
law 8716
subst 8714 55 1 8715 8717
subst 8627 8628 8117 8712 8718
* 8113 1
+ 55 8698
= 8720 8721
spec 8323 8108 8324
spec 8722 1 8723
subst 8622 8624 8117 8719 8724
= 7976 64
subst 8726 6896 8109 8361 7979
subst 8619 8620 8117 8725 8727
refl 8616
law 8729
subst 8618 7726 8117 8728 8730
+ 1 7976
= 7984 8732
= 7972 1
= 7972 4749
= 7971 1
= 7971 70
refl 7968
law 8738
subst 8737 6896 8109 8361 8739
subst 8736 8143 7998 8188 8740
refl 7969
law 8742
subst 8735 7968 7998 8741 8743
subst 8734 8026 7991 8064 8744
+ 7969 7726
refl 8746
law 8747
subst 8733 7969 7991 8745 8748
subst 7985 8616 8377 8731 8749
subst 7985 8377 7994 8615 8750
subst 7985 7994 7962 8376 8751
subst 7974 7726 17 7983 8752
subst 7967 7969 457 7970 8753
mp 7963 7964 8754
intro 8755
mp 7960 1705 8756
intro 8757
gen 8758
mp 7955 1705 8759
intro 8760
dne 8761
mp 7952 1705 8762
intro 8763
gen 8764
mp 332 7947 8765
intro 8766
dne 8767
mp 768 7941 8768
intro 8769
intro 8770
intro 8771
gen 8772
gen 8773
gen 8774
gen 8775
gen 8776
mp 778 7934 8777
intro 8778
+ 2808 17
* 878 8780
+ 112 8781
= 8782 1
* 5 112
* 1 8784
* 1 3279
* 112 112
* 17 8787
* 1 8788
+ 17 3279
+ 5 8790
+ 8789 8791
+ 8786 8792
+ 8785 8793
+ 64 8794
* 5 8780
+ 8796 112
* 8797 238
+ 8798 17
= 1 8799
= 8799 1
+ 8789 8790
+ 8786 8802
+ 8785 8803
+ 64 8804
+ 8805 5
* 17 127
* 5 8807
* 112 127
* 5 8809
* 127 127
* 112 8811
* 5 8812
+ 112 8809
+ 8813 8814
+ 8810 8815
+ 8808 8816
+ 3277 8817
+ 8818 17
= 8819 1
+ 8804 5
+ 64 8821
+ 8817 17
+ 3277 8823
+ 3277 1
= 8824 8825
= 8823 1
+ 8803 5
+ 8785 8828
+ 8816 17
+ 8808 8830
+ 8808 1
= 8831 8832
= 8830 1
+ 8802 5
+ 8786 8835
+ 8815 17
+ 8810 8837
+ 8810 1
= 8838 8839
= 8837 1
+ 8790 5
+ 8789 8842
+ 8814 17
+ 8813 8844
+ 8813 1
= 8845 8846
= 8844 1
+ 5 3279
+ 17 8849
+ 112 25
+ 17 113
= 8851 8852
all 8577
spec 34 17 1705
spec 8854 5 8855
spec 8853 3279 8856
+ 3279 5
+ 17 8858
+ 8809 17
+ 112 8860
= 8861 113
+ 8809 1
+ 1 8809
= 8863 8864
spec 15 3279 1705
spec 8865 5 8866
refl 8859
law 8868
subst 8862 8858 8849 8867 8869
+ 8814 1
+ 112 8863
= 8871 8872
+ 6398 1
= 8874 8575
all 8875
spec 23 17 1705
spec 8876 3279 8877
spec 8873 5 8878
subst 8848 8859 8850 8870 8879
subst 8848 8850 8791 8857 8880
refl 8843
law 8882
subst 8847 8842 8791 8881 8883
+ 8815 1
+ 8813 8871
= 8885 8886
* 240 240
* 127 8888
* 17 8889
+ 8890 5
+ 8891 1
+ 8890 8
= 8892 8893
all 8894
spec 23 8789 1705
spec 8895 8790 8896
spec 8887 5 8897
subst 8841 8843 8792 8884 8898
refl 8836
law 8900
subst 8840 8835 8792 8899 8901
+ 8816 1
+ 8810 8885
= 8903 8904
* 17 7986
+ 8906 5
+ 8907 1
+ 8906 8
= 8908 8909
all 8910
spec 23 8786 1705
spec 8911 8802 8912
spec 8905 5 8913
subst 8834 8836 8793 8902 8914
refl 8829
law 8916
subst 8833 8828 8793 8915 8917
+ 8817 1
+ 8808 8903
= 8919 8920
* 112 240
* 17 8922
+ 8923 5
+ 8924 1
+ 8923 8
= 8925 8926
all 8927
spec 23 8785 1705
spec 8928 8803 8929
spec 8921 5 8930
subst 8827 8829 8794 8918 8931
refl 8822
law 8933
subst 8826 8821 8794 8932 8934
+ 8818 1
+ 3277 8919
= 8936 8937
+ 8858 1
+ 3279 8
= 8939 8940
all 8941
spec 23 64 1705
spec 8942 8804 8943
spec 8938 5 8944
subst 8820 8822 8795 8935 8945
= 8799 42
= 8798 1
+ 8786 17
+ 64 8949
+ 51 112
* 8950 8951
+ 8810 112
+ 3277 8953
* 8954 8300
= 8955 1
+ 64 8785
+ 8957 8803
+ 3277 8808
+ 8959 1
+ 3277 8832
= 8960 8961
spec 8942 8785 8943
spec 8962 8803 8963
* 64 8951
* 8949 8951
+ 8965 8966
* 3277 8300
* 8953 8300
+ 8968 8969
= 8970 1
+ 8957 8966
+ 8959 8969
= 8973 8960
= 8969 1
+ 8786 8789
+ 8976 8790
+ 8810 8813
+ 8978 1
+ 8810 8846
= 8979 8980
spec 8911 8789 8912
spec 8981 8790 8982
* 8786 8951
* 17 8951
+ 8984 8985
* 8810 8300
* 112 8300
+ 8987 8988
= 8989 1
+ 8976 8985
+ 8978 8988
= 8992 8979
= 8988 1
+ 8155 3279
* 112 51
+ 8996 8809
= 8997 8864
spec 53 17 1705
refl 8995
law 9000
subst 8998 8155 17 8999 9001
* 112 428
+ 8996 601
= 9003 9004
* 127 8
* 127 5
+ 9007 2872
= 9006 9008
all 9009
spec 74 17 1705
spec 9010 51 9011
spec 9005 112 9012
subst 8994 8995 8790 9002 9013
refl 8991
law 9015
subst 8993 8985 8790 9014 9016
+ 1 8988
= 8989 9018
= 8987 1
* 8786 51
* 8786 112
+ 9021 9022
* 8810 51
* 8810 127
+ 9024 9025
= 9026 1
+ 8786 9022
+ 8810 9025
= 9029 8839
= 9025 1
* 3279 112
* 1 9032
* 8809 127
* 5 9034
= 9035 59
* 8809 1
* 112 2872
= 9037 9038
* 9007 1
* 127 59
= 9040 9041
all 9042
spec 86 17 1705
spec 9043 112 9044
spec 9039 112 9045
refl 9033
law 9047
subst 9036 9032 8788 9046 9048
* 8810 1
* 5 9037
= 9050 9051
spec 85 3279 8655
spec 9052 112 9053
subst 9031 9033 8789 9049 9054
refl 9028
law 9056
subst 9030 9022 8789 9055 9057
+ 1 9025
= 9026 9059
spec 53 8786 1705
refl 9023
law 9062
subst 9060 9021 8786 9061 9063
subst 9027 9028 8976 9058 9064
* 8810 428
+ 9024 9050
= 9066 9067
* 8906 8
* 8906 5
* 8906 1
+ 9070 9071
= 9069 9072
all 9073
spec 74 8786 1705
spec 9074 51 9075
spec 9068 112 9076
subst 9020 9023 8976 9065 9077
refl 8986
law 9079
subst 9019 8984 8976 9078 9080
subst 8990 8991 8977 9017 9081
* 8953 1
+ 9050 601
= 9083 9084
* 8907 1
+ 9071 59
= 9086 9087
all 9088
spec 80 8786 1705
spec 9089 17 9090
spec 9085 8951 9091
subst 8975 8986 8977 9082 9092
subst 8975 8977 8803 8983 9093
refl 8972
law 9095
subst 8974 8966 8803 9094 9096
+ 1 8969
= 8970 9098
= 8968 1
* 64 51
* 64 112
+ 9101 9102
* 3277 51
* 3277 127
+ 9104 9105
= 9106 1
+ 64 9102
+ 3277 9105
= 9109 8825
* 3277 1
* 5 70
= 9111 9112
spec 85 5 8655
spec 9113 112 9114
refl 9108
law 9116
subst 9110 9102 8785 9115 9117
+ 1 9105
= 9106 9119
spec 53 64 1705
refl 9103
law 9122
subst 9120 9101 64 9121 9123
subst 9107 9108 8957 9118 9124
* 3277 428
+ 9104 9111
= 9126 9127
* 3279 8
* 3279 5
+ 9130 3343
= 9129 9131
all 9132
spec 74 64 1705
spec 9133 51 9134
spec 9128 112 9135
subst 9100 9103 8957 9125 9136
refl 8967
law 9138
subst 9099 8965 8957 9137 9139
subst 8971 8972 8958 9097 9140
* 8954 1
+ 9111 9083
= 9142 9143
* 8858 1
+ 3343 59
= 9145 9146
all 9147
spec 80 64 1705
spec 9148 8949 9149
spec 9144 8951 9150
subst 8956 8967 8958 9141 9151
subst 8956 8958 8805 8964 9152
* 8950 261
* 8954 238
= 9155 9142
= 238 1
+ 112 51
spec 8555 51 8556
= 1 8331
= 8331 1
s 2308
= 8337 193
add0 112
law 9164
refl 9162
law 9166
subst 9163 2308 112 9165 9167
addS 112 0
law 9169
subst 9161 9162 261 9168 9170
refl 9158
law 9172
subst 9160 9158 261 9171 9173
subst 9157 9158 8951 9159 9174
refl 9154
law 9176
subst 9156 261 8951 9175 9177
* 1 238
= 8798 9179
= 8797 1
+ 64 8786
+ 9182 17
+ 3277 8810
+ 9184 1
+ 3277 8839
= 9185 9186
spec 8942 8786 8943
spec 9187 17 9188
= 8797 6581
= 8796 1
* 1 8849
* 5 25
+ 3277 59
= 9193 9194
spec 73 5 8206
spec 9195 3279 9196
= 8796 59
= 8780 1
= 8780 42
= 2872 8650
spec 66 112 1705
spec 9201 17 9202
refl 747
law 9204
subst 9200 657 3279 9203 9205
subst 9199 8858 8849 8867 9206
refl 750
law 9208
subst 9198 747 8849 9207 9209
subst 9191 9192 9182 9197 9210
refl 751
law 9212
subst 9190 750 9182 9211 9213
subst 9181 9183 8950 9189 9214
refl 752
law 9216
subst 9180 751 8950 9215 9217
subst 8948 9154 8952 9178 9218
subst 8948 8952 8805 9153 9219
refl 753
law 9221
subst 8947 752 8805 9220 9222
subst 8801 8806 8795 8946 9223
subst 8800 753 8795 9224 9222
+ 8789 8849
+ 8786 9226
+ 8785 9227
+ 64 9228
+ 17 9229
+ 17 8809
+ 8813 9231
+ 8810 9232
+ 8808 9233
+ 3277 9234
+ 112 9235
= 9236 1
+ 17 9228
+ 64 9238
+ 112 9234
+ 3277 9240
= 9241 8825
= 9240 1
+ 17 9227
+ 8785 9244
+ 112 9233
+ 8808 9246
= 9247 8832
= 9246 1
+ 17 9226
+ 8786 9250
+ 112 9232
+ 8810 9252
= 9253 8839
= 9252 1
+ 8789 8850
+ 112 9231
+ 8813 9257
= 9258 8846
refl 9256
law 9260
subst 9259 8850 8791 8857 9261
+ 112 8846
+ 8813 113
= 9263 9264
spec 8854 8789 8855
spec 9265 8849 9266
subst 9255 9256 8792 9262 9267
refl 9251
law 9269
subst 9254 9250 8792 9268 9270
+ 112 8839
+ 8810 113
= 9272 9273
spec 8854 8786 8855
spec 9274 9226 9275
subst 9249 9251 8793 9271 9276
refl 9245
law 9278
subst 9248 9244 8793 9277 9279
+ 112 8832
+ 8808 113
= 9281 9282
spec 8854 8785 8855
spec 9283 9227 9284
subst 9243 9245 8794 9280 9285
refl 9239
law 9287
subst 9242 9238 8794 9286 9288
+ 112 8825
+ 3277 113
= 9290 9291
spec 8854 64 8855
spec 9292 9228 9293
subst 9237 9239 8795 9289 9294
= 8782 113
= 8781 1
+ 1 3311
+ 51 9298
* 9299 8849
* 5 127
+ 5 9301
+ 51 9302
* 9303 9231
= 9304 1
+ 8785 8976
+ 64 9306
+ 8849 9307
+ 8808 8978
+ 3277 9309
+ 9231 9310
= 9311 1
+ 8789 3279
+ 8786 9313
+ 8785 9314
+ 64 9315
+ 5 9316
+ 8813 8809
+ 8810 9318
+ 8808 9319
+ 3277 9320
+ 17 9321
= 9322 1
+ 5 9315
+ 64 9324
+ 17 9320
+ 3277 9326
= 9327 8825
= 9326 1
+ 5 9314
+ 8785 9330
+ 17 9319
+ 8808 9332
= 9333 8832
= 9332 1
+ 5 9313
+ 8786 9336
+ 17 9318
+ 8810 9338
= 9339 8839
+ 17 8846
+ 8813 25
= 9341 9342
spec 8408 8789 8409
spec 9343 3279 9344
refl 9337
law 9346
subst 9340 9336 9226 9345 9347
+ 17 8839
+ 8810 25
= 9349 9350
spec 8408 8786 8409
spec 9351 9313 9352
subst 9335 9337 9227 9348 9353
refl 9331
law 9355
subst 9334 9330 9227 9354 9356
+ 17 8832
+ 8808 25
= 9358 9359
spec 8408 8785 8409
spec 9360 9314 9361
subst 9329 9331 9228 9357 9362
refl 9325
law 9364
subst 9328 9324 9228 9363 9365
+ 17 8825
+ 3277 25
= 9367 9368
spec 8408 64 8409
spec 9369 9315 9370
subst 9323 9325 9229 9366 9371
+ 3279 9307
+ 5 9373
+ 8809 9310
+ 17 9375
= 9376 25
= 9375 1
+ 3279 9306
+ 64 9379
+ 8809 9309
+ 3277 9381
= 9382 8825
= 9381 1
+ 3279 8976
+ 8785 9385
+ 8809 8978
+ 8808 9387
= 9388 8832
= 9387 1
+ 3279 8789
+ 8786 9391
+ 8809 8813
+ 8810 9393
= 9394 8839
spec 8865 8789 8866
refl 9392
law 9397
subst 9395 9391 9313 9396 9398
+ 8809 8839
+ 8810 8863
= 9400 9401
+ 7986 8
+ 7986 1
+ 5 9404
= 9403 9405
all 9406
spec 34 3279 1705
spec 9407 8786 9408
spec 9402 8789 9409
subst 9390 9392 9314 9399 9410
refl 9386
law 9412
subst 9389 9385 9314 9411 9413
+ 8809 8832
+ 8808 8863
= 9415 9416
spec 9407 8785 9408
spec 9417 8976 9418
subst 9384 9386 9315 9414 9419
refl 9380
law 9421
subst 9383 9379 9315 9420 9422
+ 8809 8825
+ 3277 8863
= 9424 9425
spec 9407 64 9408
spec 9426 9306 9427
subst 9378 9380 9316 9423 9428
refl 9374
law 9430
subst 9377 9373 9316 9429 9431
+ 9231 1
+ 17 8863
= 9433 9434
spec 8060 3279 8061
spec 9435 9307 9436
subst 9312 9374 9317 9432 9437
subst 9312 9317 9229 9372 9438
* 51 8849
* 9298 8849
+ 9440 9441
* 51 9231
* 9302 9231
+ 9443 9444
= 9445 1
+ 8849 9441
+ 9231 9444
= 9448 9433
= 9444 1
+ 8785 8789
+ 9182 9451
+ 8808 8813
+ 9184 9453
= 9454 1
+ 8786 9451
+ 64 9456
+ 8810 9453
+ 3277 9458
= 9459 8825
+ 8810 8832
+ 8808 8839
= 9461 9462
+ 8906 1
+ 5 9464
= 8909 9465
all 9466
spec 34 8786 1705
spec 9467 8785 9468
spec 9463 8789 9469
refl 9457
law 9471
subst 9460 9456 9306 9470 9472
spec 9187 9451 9188
subst 9455 9457 9307 9473 9474
* 3311 8849
+ 9192 9476
* 5 9231
* 9301 9231
+ 9478 9479
= 9480 1
+ 9182 9476
+ 9184 9479
= 9483 9185
= 9479 1
* 3311 5
* 3311 3279
+ 9486 9487
* 9301 17
* 9301 8809
+ 9489 9490
= 9491 1
+ 8785 9487
+ 8808 9490
= 9494 8832
= 9490 1
* 112 3279
* 1 9497
* 127 8809
* 5 9499
= 9500 59
= 9499 1
* 657 112
* 2808 127
= 9504 8650
refl 9503
law 9506
subst 9505 657 3279 9203 9507
= 1 9504
* 2808 1
* 127 601
= 9510 9511
all 8670
spec 86 112 1705
spec 9513 17 9514
spec 9512 112 9515
subst 9509 9503 9497 9516 9507
subst 9502 9503 9032 9508 9517
subst 9502 9032 8788 9046 9518
refl 9498
law 9520
subst 9501 9497 8788 9519 9521
* 9301 1
* 5 2872
= 9523 9524
spec 85 112 8655
spec 9525 3279 9526
subst 9496 9498 8789 9522 9527
refl 9493
law 9529
subst 9495 9487 8789 9528 9530
+ 1 9490
= 9491 9532
= 9489 1
* 1 148
* 5 146
= 9536 59
spec 9201 5 9202
refl 9535
law 9539
subst 9537 148 8784 9538 9540
spec 9525 5 9526
subst 9534 9535 8785 9541 9542
refl 9488
law 9544
subst 9533 9486 8785 9543 9545
subst 9492 9493 9451 9531 9546
* 9301 25
+ 9489 9523
= 9548 9549
* 3272 8
* 3272 5
* 3272 1
+ 9552 9553
= 9551 9554
all 9555
spec 74 3311 1705
spec 9556 5 9557
spec 9550 3279 9558
subst 9485 9488 9451 9547 9559
refl 9482
law 9561
subst 9484 9476 9451 9560 9562
+ 1 9479
= 9480 9564
refl 9477
law 9566
subst 9565 9192 9182 9197 9567
subst 9481 9482 9452 9563 9568
* 9302 1
+ 59 9523
= 9570 9571
spec 79 3311 8231
spec 9572 8849 9573
subst 9450 9477 9452 9569 9574
subst 9450 9452 9307 9475 9575
refl 9447
law 9577
subst 9449 9441 9307 9576 9578
+ 1 9444
= 9445 9580
= 9443 1
* 51 3279
+ 358 9583
* 51 8809
+ 5358 9585
= 9586 1
+ 5 9583
+ 17 9585
= 9589 25
spec 56 3279 1705
refl 9588
law 9592
subst 9590 9583 3279 9591 9593
+ 1 9585
= 9586 9595
spec 56 5 1705
refl 9584
law 9598
subst 9596 358 5 9597 9599
subst 9587 9588 8849 9594 9600
* 51 25
+ 5358 55
= 9602 9603
* 51 8
+ 358 55
= 9605 9606
all 9607
spec 74 51 1705
spec 9608 5 9609
spec 9604 3279 9610
subst 9582 9584 8849 9601 9611
refl 9442
law 9613
subst 9581 9440 8849 9612 9614
subst 9446 9447 9308 9579 9615
* 9303 1
+ 55 9570
= 9617 9618
spec 8323 9298 8324
spec 9619 8849 9620
subst 9305 9442 9308 9616 9621
subst 9305 9308 9229 9439 9622
* 9299 747
* 9303 8780
= 9625 9617
refl 9624
law 9627
subst 9626 747 8849 9207 9628
* 1 8780
= 8781 9630
= 878 1
+ 9298 51
+ 9302 51
= 9634 1
+ 51 3311
+ 1 9636
+ 5 428
+ 51 8
= 9638 9639
spec 34 1 1705
spec 33 51 9641
spec 9640 3311 9642
+ 3311 51
+ 1 9644
+ 9301 51
+ 5 9646
= 9647 8
+ 9301 1
+ 1 9301
= 9649 9650
spec 15 3311 1705
spec 9651 51 9652
refl 9645
law 9654
subst 9648 9644 9636 9653 9655
+ 9302 1
+ 5 9649
= 9657 9658
spec 22 3311 8102
spec 9659 51 9660
subst 9635 9645 9637 9656 9661
subst 9635 9637 9299 9643 9662
s 9298
= 1 9634
+ 9298 0
s 9666
+ 9302 0
s 9668
= 9669 193
add0 9298
law 9671
refl 9667
law 9673
subst 9670 9666 9298 9672 9674
addS 9298 0
law 9676
subst 9635 9667 9664 9675 9677
refl 9633
law 9679
subst 9665 9633 9664 9678 9680
= 878 193
= 246 1
* 8951 1
* 8300 5
= 9685 1
+ 55 601
+ 358 9007
= 9688 1
+ 1 601
+ 5 9007
= 9691 8
spec 9201 1 9202
refl 9690
law 9694
subst 9692 601 3311 9693 9695
+ 1 9007
= 9688 9697
refl 9687
law 9699
subst 9698 55 1 8715 9700
subst 9689 9690 9298 9696 9701
* 8300 1
+ 55 2872
= 9703 9704
spec 8323 112 8324
spec 9705 1 9706
subst 9686 9687 9298 9702 9707
= 246 64
refl 266
law 9710
subst 9709 261 8951 9175 9711
subst 9683 9684 9298 9708 9712
refl 746
law 9714
subst 9682 266 9298 9713 9715
subst 9632 9664 9633 9681 9716
subst 9632 9633 9299 9663 9717
refl 748
law 9719
subst 9631 746 9299 9718 9720
subst 9297 9624 9300 9629 9721
subst 9297 9300 9229 9623 9722
refl 749
law 9724
subst 9296 748 9229 9723 9725
subst 8783 9230 8795 9295 9726
subst 8783 8795 753 9225 9727
gen 9728
gen 9729
gen 9730
gen 9731
mp 758 8779 9732
intro 9733
imp 727 7512
all 9735
imp 9736 89
all 9737
imp 9738 89
imp 204 9739
all 9740
spec 9740 1 1705
spec 92 1 1705
mp 92 9742 9743
intro 9744
imp 278 7512
all 9746
imp 9747 89
all 9748
imp 9749 89
imp 234 9750
imp 9740 9751
all 9752
= 7 0
imp 9754 89
all 9755
imp 9756 89
imp 9757 736
all 9758
imp 9759 89
all 9760
imp 9761 89
imp 97 9762
ind 9740
* 6 112
s 9765
* 9766 1
* 294 0
s 9768
= 9767 9769
imp 9770 89
all 9771
imp 9772 89
imp 9757 9773
all 9774
spec 9760 0 1705
spec 181 1 1705
imp 97 186
imp 376 9778
imp 108 5449
imp 1267 9780
all 9781
spec 125 193 1705
spec 9782 0 9783
spec 9779 1 9784
mp 9757 9785 1705
spec 97 1 1705
mp 97 9786 9787
mp 180 9777 9788
intro 9789
dne 9790
intro 9791
gen 9792
mp 9775 9776 9793
intro 9794
intro 9795
mp 9763 9764 9796
spec 7447 5 7448
mp 102 9798 7450
mp 234 9799 1705
mp 204 1705 9800
= 7 238
imp 9802 89
all 9803
imp 9804 89
* 6931 17
s 9806
= 7522 9807
imp 9808 89
all 9809
imp 9810 89
imp 9805 9811
all 9812
imp 9813 89
all 9814
imp 9815 89
* 688 5
= 9817 7727
imp 9818 89
all 9819
imp 9820 89
imp 9821 89
all 9822
* 802 5
= 9824 7739
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 7503 9831
imp 1889 9832
imp 6929 9833
imp 6922 9834
imp 6466 6979
imp 592 9836
all 9837
* 897 5
s 7765
= 9839 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 234 9847
imp 7060 9848
imp 9838 9849
imp 6975 9850
all 9851
= 428 494
imp 9853 89
all 9854
imp 9855 89
= 59 902
imp 9857 89
all 9858
imp 9859 89
imp 672 9860
imp 592 9861
all 9862
* 930 5
* 6177 1
s 9865
= 9864 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
imp 234 9873
imp 683 9874
imp 9863 9875
imp 9856 9876
all 9877
all 9878
spec 704 112 1705
spec 9879 17 9880
spec 9852 17 9881
spec 9835 5 9882
mp 668 9883 1705
mp 679 9884 1705
spec 92 17 1705
mp 1715 9885 9886
mp 952 9887 1705
= 7 241
imp 9889 89
all 9890
imp 9891 89
* 7870 17
s 9893
= 7902 9894
imp 9895 89
all 9896
imp 9897 89
imp 9892 9898
all 9899
imp 9900 89
all 9901
imp 9902 89
= 7 458
imp 9904 89
all 9905
imp 9906 89
* 7200 1
* 7231 17
s 9909
= 9908 9910
imp 9911 89
all 9912
imp 9913 89
imp 9907 9914
all 9915
imp 9916 89
all 9917
imp 9918 89
* 127 9894
+ 9920 17
* 7870 9921
s 9922
= 7902 9923
imp 9924 89
all 9925
imp 9926 89
imp 9892 9927
all 9928
* 17 7727
+ 9930 1
spec 9917 9931 1705
* 930 1
= 9933 5
imp 9934 89
all 9935
imp 9936 89
s 7976
* 7576 9938
* 112 9938
+ 9940 5
* 6931 9941
s 9942
= 1 9923
* 7870 1
s 9945
* 127 9946
+ 9947 1
* 7870 9948
s 9949
* 7872 9946
= 9950 9951
* 7231 1
s 9953
* 5 9954
+ 9955 1
* 7231 9956
s 9957
* 7231 5
s 9959
* 9960 9954
= 9958 9961
all 9962
spec 715 6931 1705
spec 9963 112 9964
spec 9952 5 9965
refl 9943
law 9967
subst 9944 9943 9939 9966 9968
= 1 127
imp 9970 89
* 7872 9894
= 7902 9972
imp 9973 89
all 9974
imp 9975 89
* 7231 240
s 9977
= 9933 9978
imp 9979 89
all 9980
imp 9981 89
* 9978 5
= 9933 9983
imp 9984 89
all 9985
imp 9986 89
imp 9982 9987
= 7822 17
imp 9989 89
all 9990
imp 9991 89
= 7822 69
imp 9993 89
all 9994
imp 9995 89
imp 9992 9996
all 9997
* 193 457
s 9999
spec 612 10000 1705
spec 9998 7576 10001
spec 9988 9938 10002
= 7 240
imp 10004 89
all 10005
imp 10006 89
= 9908 9978
imp 10008 89
all 10009
imp 10010 89
imp 7899 10011
spec 10012 1 1705
spec 210 1 1705
spec 209 127 10014
spec 615 1 1705
spec 614 127 10016
mp 9892 10017 1705
mp 3191 10015 10018
mp 9971 10019 1705
mp 10007 10013 10020
mp 7906 10003 10021
mp 9976 1705 10022
intro 10023
* 7231 112
s 10025
* 9978 10026
= 9908 10027
imp 10028 89
all 10029
imp 10030 89
subst 2874 1 127 1705 3120
* 458 902
s 10033
* 10034 1
= 10035 5
imp 10036 89
all 10037
imp 10038 89
* 9938 7576
= 1 9972
* 7872 1
* 1 7872
= 10042 10043
spec 66 7576 1705
spec 10044 9938 10045
refl 9939
law 10047
subst 10041 9939 10040 10046 10048
* 6147 1
= 10050 9894
imp 10051 89
all 10052
imp 10053 89
= 10035 10026
imp 10055 89
all 10056
imp 10057 89
* 10026 5
= 10035 10059
imp 10060 89
all 10061
imp 10062 89
imp 10058 10063
* 1022 935
s 10065
* 10066 1
= 10067 17
imp 10068 89
all 10069
imp 10070 89
= 10067 69
imp 10072 89
all 10073
imp 10074 89
imp 10071 10075
all 10076
spec 612 6118 1705
spec 10077 9938 10078
spec 10064 7576 10079
* 6118 17
= 10081 9938
spec 10052 17 1705
mp 10082 10083 1705
intro 10084
mp 10054 10080 10085
subst 10039 10040 9939 10049 10086
subst 10031 127 1 10032 10087
mp 9976 1705 10088
intro 10089
mp 9971 10024 10090
intro 10091
dne 10092
subst 9937 9939 9943 9969 10093
intro 10094
gen 10095
mp 9929 9932 10096
intro 10097
mp 9919 1705 10098
intro 10099
gen 10100
mp 9820 1705 10101
intro 10102
dne 10103
mp 9903 1705 10104
intro 10105
gen 10106
mp 9823 9888 10107
intro 10108
dne 10109
mp 9816 1705 10110
intro 10111
gen 10112
mp 9738 9801 10113
intro 10114
dne 10115
intro 10116
intro 10117
gen 10118
mp 9753 9797 10119
mp 9741 9745 10120
intro 10121
intro 10122
gen 10123
gen 10124
mp 745 9734 10125
intro 10126
s 148
* 17 10128
+ 10129 5
* 112 10130
s 10131
= 10132 1
* 17 17
* 5 10134
* 1 10135
* 1 17
+ 10137 3277
+ 10136 10138
+ 51 10139
s 657
* 10141 10128
= 1 10142
= 10142 1
+ 51 3277
+ 51 10137
* 10145 10146
+ 51 3279
+ 51 8784
* 10148 10149
= 10150 1
+ 10136 3277
+ 10146 10152
* 5 8788
+ 10154 3279
+ 10149 10155
= 10156 1
+ 10137 10152
+ 51 10158
+ 8784 10155
+ 51 10160
= 10161 428
+ 10154 1
+ 8784 10163
+ 8784 1
+ 10154 10165
= 10164 10166
+ 8807 8
+ 8807 1
+ 5 10169
= 10168 10170
all 10171
spec 34 10137 1705
spec 10172 10136 10173
spec 10167 3277 10174
refl 10159
law 10176
subst 10162 10158 10139 10175 10177
+ 10149 1
+ 51 10165
= 10179 10180
+ 8319 1
= 10182 9639
all 10183
spec 23 51 1705
spec 10184 10137 10185
spec 10181 10152 10186
subst 10157 10159 10140 10178 10187
* 51 10146
* 3277 10146
+ 10189 10190
* 51 10149
* 3279 10149
+ 10192 10193
= 10194 1
+ 10146 10190
+ 10149 10193
= 10197 10179
= 10193 1
+ 3277 10136
+ 3279 1
+ 1 3279
= 10201 10202
spec 15 3277 1705
spec 10203 10136 10204
* 3277 10137
+ 9104 10206
* 3279 51
* 3279 8784
+ 10208 10209
= 10210 1
+ 3277 10206
+ 3279 10209
= 10213 10201
= 10209 1
* 1 10134
* 5 10216
* 5 8787
* 17 10218
= 10219 1
* 64 10134
spec 9113 10134 9114
* 59 10134
* 69 8787
* 1 8787
= 10224 10225
= 70 10137
spec 66 5 1705
spec 10227 1 10228
refl 10223
law 10230
subst 10226 59 64 10229 10231
= 1 10224
spec 3303 1 3304
spec 84 10134 10234
subst 10233 10223 10217 10235 10231
subst 10220 10223 10221 10232 10236
subst 10220 10221 10136 10222 10237
* 17 10137
* 5 10239
* 112 8784
* 17 10241
= 10242 70
= 10241 1
* 10137 17
* 8784 1
* 5 601
= 10246 10247
spec 85 17 8655
spec 10248 17 10249
* 70 17
* 148 112
= 10252 3311
spec 3334 1 3335
refl 10251
law 10255
subst 10253 70 10137 10254 10256
= 1 10252
spec 9043 1 9044
spec 3302 17 10259
subst 10258 10251 10239 10260 10256
subst 10244 10251 10245 10257 10261
subst 10244 10245 10216 10250 10262
refl 10240
law 10264
subst 10243 10239 10216 10263 10265
spec 3345 10137 3346
subst 10215 10240 10217 10266 10267
subst 10215 10217 10136 10238 10268
refl 10212
law 10270
subst 10214 10206 10136 10269 10271
+ 1 10209
= 10210 10273
spec 53 3277 1705
refl 10207
law 10276
subst 10274 9104 3277 10275 10277
subst 10211 10212 10200 10272 10278
* 3279 428
+ 10208 3343
= 10280 10281
* 8809 8
* 8809 5
+ 10284 9037
= 10283 10285
all 10286
spec 74 3277 1705
spec 10287 51 10288
spec 10282 10137 10289
subst 10199 10207 10200 10279 10290
subst 10199 10200 10152 10205 10291
refl 10196
law 10293
subst 10198 10190 10152 10292 10294
+ 1 10193
= 10194 10296
= 10192 1
* 51 51
* 51 10137
+ 10299 10300
* 51 8784
+ 10299 10302
= 10303 1
+ 51 10300
+ 51 10302
= 10306 428
spec 56 10137 1705
refl 10305
law 10309
subst 10307 10300 10137 10308 10310
+ 1 10302
= 10303 10312
spec 56 51 1705
refl 10301
law 10315
subst 10313 10299 51 10314 10316
subst 10304 10305 10146 10311 10317
* 51 428
+ 10299 55
= 10319 10320
spec 9608 51 9609
spec 10321 10137 10322
subst 10298 10301 10146 10318 10323
refl 10191
law 10325
subst 10297 10189 10146 10324 10326
subst 10195 10196 10153 10295 10327
* 10148 1
+ 55 3343
= 10329 10330
spec 8323 3277 8324
spec 10331 10146 10332
subst 10151 10191 10153 10328 10333
subst 10151 10153 10140 10188 10334
* 10145 706
* 10148 10128
= 10337 10329
= 10128 1
+ 10137 51
+ 1 8784
= 10165 10341
spec 15 10137 1705
spec 10342 51 10343
s 10137
+ 8784 51
= 1 10346
= 10346 1
+ 10137 0
s 10349
+ 8784 0
s 10351
= 10352 193
add0 10137
law 10354
refl 10350
law 10356
subst 10353 10349 10137 10355 10357
addS 10137 0
law 10359
subst 10348 10350 10345 10358 10360
refl 10340
law 10362
subst 10347 10340 10345 10361 10363
= 10128 193
refl 706
law 10366
subst 10365 70 10137 10254 10367
subst 10339 10345 10340 10364 10368
subst 10339 10340 10146 10344 10369
refl 10336
law 10371
subst 10338 706 10146 10370 10372
* 1 10128
= 10142 10374
= 10141 1
+ 3277 51
spec 10203 51 10204
s 3277
+ 3279 51
= 1 10380
= 10380 1
+ 3277 0
s 10383
+ 3279 0
s 10385
= 10386 193
add0 3277
law 10388
refl 10384
law 10390
subst 10387 10383 3277 10389 10391
addS 3277 0
law 10393
subst 10382 10384 10379 10392 10394
refl 10377
law 10396
subst 10381 10377 10379 10395 10397
= 10141 193
refl 711
law 10400
subst 10399 69 3277 3336 10401
subst 10376 10379 10377 10398 10402
subst 10376 10377 10145 10378 10403
refl 712
law 10405
subst 10375 711 10145 10404 10406
subst 10144 10336 10147 10373 10407
subst 10144 10147 10140 10335 10408
subst 10143 712 10140 10409 10406
+ 10139 51
+ 8784 3279
+ 10154 10412
+ 10413 51
= 10414 1
+ 51 10138
+ 10136 10416
+ 10154 428
+ 51 10163
= 10418 10419
* 17 8812
+ 10421 8
+ 10421 1
+ 5 10423
= 10422 10424
all 10425
spec 34 10136 1705
spec 10426 51 10427
spec 10420 10138 10428
+ 10138 51
+ 10136 10430
+ 10412 51
+ 10154 10432
= 10433 10163
= 10432 1
+ 10137 10145
+ 8784 428
= 10437 10180
spec 10172 51 10173
spec 10438 3277 10439
+ 10137 10377
+ 8784 10380
= 10442 10165
refl 10441
law 10444
subst 10443 10377 10145 10378 10445
+ 10412 1
+ 8784 10201
= 10447 10448
+ 8807 5
+ 10450 1
= 10451 10168
all 10452
spec 23 10137 1705
spec 10453 3277 10454
spec 10449 51 10455
subst 10435 10441 10436 10446 10456
subst 10435 10436 10416 10440 10457
refl 10431
law 10459
subst 10434 10430 10416 10458 10460
+ 10413 1
+ 10154 10447
= 10462 10463
+ 10421 5
+ 10465 1
= 10466 10422
all 10467
spec 23 10136 1705
spec 10468 10138 10469
spec 10464 51 10470
subst 10415 10431 10417 10461 10471
subst 10415 10417 10140 10429 10472
s 10139
= 1 10414
+ 10139 0
s 10476
+ 10413 0
s 10478
= 10479 193
add0 10139
law 10481
refl 10477
law 10483
subst 10480 10476 10139 10482 10484
addS 10139 0
law 10486
subst 10415 10477 10474 10485 10487
refl 10411
law 10489
subst 10475 10411 10474 10488 10490
= 10132 193
= 10131 1
* 1 3277
+ 10494 5
+ 1 10495
* 17 10496
* 5 3279
+ 10498 17
+ 5 10499
* 112 10500
= 10501 1
* 17 10495
+ 70 10503
* 112 10499
+ 148 10505
= 10506 1
+ 10137 10503
+ 8784 10505
= 10509 10165
= 10505 1
* 17 10494
+ 10512 69
* 112 10498
+ 10514 657
= 10515 1
+ 10136 69
+ 10154 657
= 10518 10163
refl 10517
law 10520
subst 10519 69 3277 3336 10521
+ 1 657
= 10515 10523
= 10514 1
* 17 3277
* 1 10526
* 5 9497
= 10528 59
= 9497 1
* 3277 17
spec 3345 17 3346
* 69 17
= 9503 3311
refl 10533
law 10535
subst 10534 69 3277 3336 10536
= 1 9503
* 657 1
* 112 70
= 10539 10540
spec 9043 5 9044
spec 10541 17 10542
subst 10538 10533 10526 10543 10536
subst 10530 10533 10531 10537 10544
subst 10530 10531 10135 10532 10545
refl 10527
law 10547
subst 10529 10526 10135 10546 10548
* 10137 3277
spec 10248 3277 10249
* 70 3277
* 148 3279
= 10553 8786
refl 10552
law 10555
subst 10554 70 10137 10254 10556
= 1 10553
spec 3302 3277 10259
subst 10558 10552 10512 10559 10556
subst 10525 10552 10550 10557 10560
subst 10525 10550 10527 10551 10561
subst 10525 10527 10136 10549 10562
refl 10513
law 10564
subst 10524 10512 10136 10563 10565
subst 10516 10517 10152 10522 10566
+ 10498 1
* 112 10568
+ 10514 601
= 10569 10570
spec 9010 10494 9011
spec 10571 5 10572
subst 10511 10513 10152 10567 10573
refl 10508
law 10575
subst 10510 10503 10152 10574 10576
+ 1 10505
= 10506 10578
refl 10504
law 10580
subst 10579 70 10137 10254 10581
subst 10507 10508 10158 10577 10582
spec 9010 1 9011
spec 8168 10495 10584
subst 10502 10504 10158 10583 10585
subst 10502 10158 10139 10175 10586
= 10131 601
= 10130 1
+ 10495 1
+ 10499 5
= 10591 1
+ 10494 13
+ 10498 8
+ 5 10568
= 10594 10595
* 17 8809
+ 10597 8
+ 10597 1
+ 5 10599
= 10598 10600
all 10601
spec 34 10494 1705
spec 10602 1 10603
spec 10596 5 10604
+ 10494 8
+ 10498 18
= 10607 10568
refl 10606
law 10609
subst 10608 8 13 8366 10610
+ 10499 1
+ 10498 25
= 10612 10613
+ 10597 5
+ 10615 1
= 10616 10598
all 10617
spec 23 10494 1705
spec 10618 5 10619
spec 10614 1 10620
subst 10592 10606 10593 10611 10621
subst 10592 10593 10496 10605 10622
= 10130 13
= 10129 1
* 5 10146
* 17 10149
= 10627 1
+ 5 10494
spec 7481 10494 7482
* 5 10137
+ 2521 10631
* 17 8784
+ 8155 10633
= 10634 1
+ 5 10631
+ 17 10633
= 10637 25
= 10633 1
* 64 17
spec 9113 17 9114
* 59 17
* 69 112
= 10643 3311
refl 10642
law 10645
subst 10644 59 64 10229 10646
= 1 10643
spec 84 17 10234
subst 10648 10642 10631 10649 10646
subst 10639 10642 10640 10647 10650
subst 10639 10640 10494 10641 10651
refl 10636
law 10653
subst 10638 10631 10494 10652 10654
+ 1 10633
= 10634 10656
refl 10632
law 10658
subst 10657 2521 5 8178 10659
subst 10635 10636 10629 10655 10660
spec 8185 10137 8186
subst 10628 10632 10629 10661 10662
subst 10628 10629 10495 10630 10663
= 10129 70
refl 707
law 10666
subst 10665 706 10146 10370 10667
subst 10625 10626 10495 10664 10668
refl 708
law 10670
subst 10624 707 10495 10669 10671
subst 10589 10590 10496 10623 10672
refl 709
law 10674
subst 10588 708 10496 10673 10675
subst 10493 10497 10139 10587 10676
refl 710
law 10678
subst 10492 709 10139 10677 10679
subst 10133 10474 10411 10491 10680
subst 10133 10411 10140 10473 10681
subst 10133 10140 712 10410 10682
gen 10683
gen 10684
gen 10685
mp 716 10127 10686
intro 10687
* 5464 5
* 6118 1
s 10690
= 10689 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
= 58 240
imp 10699 89
all 10700
spec 6928 193 1705
spec 432 1 1705
mp 432 10702 10703
imp 848 186
imp 6771 10705
spec 9782 17 9783
spec 10706 112 10707
+ 193 5
= 10709 17
spec 725 5 1705
+ 6 17
= 10712 1
+ 51 13
+ 168 5
= 1 10715
= 10715 1
+ 51 17
+ 10718 5
= 10719 1
+ 51 18
= 10721 428
refl 9639
law 10723
subst 10722 8 13 8366 10724
+ 10718 1
+ 51 25
= 10726 10727
spec 10184 5 10185
spec 10728 1 10729
subst 10720 9639 10714 10725 10730
= 10715 13
= 168 1
+ 5 51
spec 7481 51 7482
+ 17 51
= 1 10736
= 10736 1
s 2298
s 2300
= 10740 193
refl 10739
law 10742
subst 10741 2298 5 2516 10743
addS 5 0
law 10745
subst 10738 10739 6 10744 10746
refl 10734
law 10748
subst 10737 10734 6 10747 10749
subst 10733 10734 8319 10735 10750
refl 7
law 10752
subst 10732 6 8319 10751 10753
subst 10717 10182 10714 10731 10754
subst 10716 7 10714 10755 10753
+ 428 5
spec 10184 1 10185
spec 10183 5 10758
= 10712 42
= 6 1
+ 1 51
spec 15 1 1705
spec 14 51 10763
= 1 10734
= 10734 1
+ 1 0
s 10767
= 10739 193
add0 1
law 10770
refl 10768
law 10772
subst 10769 10767 1 10771 10773
addS 1 0
law 10775
subst 10766 10768 193 10774 10776
refl 10762
law 10778
subst 10765 10762 193 10777 10779
subst 10761 10762 428 10764 10780
refl 10709
law 10782
subst 10760 193 428 10781 10783
subst 10713 10757 10714 10759 10784
subst 10713 10714 7 10756 10785
subst 10713 7 17 1705 10786
mp 10710 10711 10787
intro 10788
mp 727 10708 10789
mp 1311 10790 1705
mp 7503 10704 10791
* 7082 5
s 10050
= 10793 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
* 5464 1
* 5463 5463
* 5463 10803
s 10804
= 10802 10805
imp 10806 89
all 10807
= 428 5463
imp 10809 89
all 10810
imp 10811 89
spec 655 684 1705
spec 4957 240 4958
mp 4947 10814 4960
mp 6975 10815 1705
mp 10812 10813 10816
* 241 902
s 10818
* 10819 5
s 10035
= 10820 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
* 238 17
* 238 7081
* 10829 10830
+ 10831 5
* 7082 10832
= 10833 10794
imp 10834 89
all 10835
imp 10836 89
* 261 5463
* 4720 10838
+ 10839 1
spec 10826 10840 1705
* 5464 10840
* 6118 10839
s 10843
= 10842 10844
spec 10835 10839 1705
= 10833 1
* 5464 10839
+ 10848 10802
* 7082 10831
+ 10850 10793
= 10851 1
+ 10848 10805
* 7081 7081
* 7081 10854
s 10855
+ 10850 10856
= 10857 1
* 801 10839
s 10859
+ 10848 10860
* 6031 10831
s 10862
+ 10850 10863
= 10864 1
+ 5464 801
* 10866 10839
s 10867
+ 7082 6031
* 10869 10831
s 10870
* 1 10831
s 10872
= 10871 10873
= 1 6147
= 6147 1
+ 261 168
* 10877 457
s 10878
+ 238 261
* 10880 494
s 10881
= 10882 1
+ 5463 801
s 10884
= 1 10869
+ 7082 1
+ 7081 1
s 10888
= 10887 10889
spec 11 5463 1705
spec 10890 801 10891
refl 10866
law 10893
subst 10886 10866 10885 10892 10894
= 10882 193
* 10880 1
+ 249 266
= 10897 10898
+ 241 5
* 10900 1
* 241 1
+ 10902 59
= 10901 10903
all 10904
spec 80 261 1705
spec 10905 168 10906
spec 10899 457 10907
refl 10879
law 10909
subst 10896 10878 10884 10908 10910
subst 10883 10885 10866 10895 10911
s 4247
= 6147 10913
+ 261 17
s 10915
= 1 10880
addS 261 17
law 10918
refl 10877
law 10920
subst 10917 10877 10916 10919 10921
= 241 193
+ 238 112
= 1 10924
refl 10915
law 10926
subst 10925 10915 127 1705 10927
refl 238
law 10929
subst 10923 127 10915 10928 10930
subst 8330 10916 10877 10922 10931
refl 6118
law 10933
subst 10914 238 10877 10932 10934
subst 10876 10879 10866 10912 10935
subst 10875 6118 10866 10936 10934
refl 10868
law 10938
subst 10874 10866 6118 10937 10939
+ 10848 10859
s 10941
+ 10850 10862
s 10943
= 10944 193
= 1 10870
* 10869 1
* 7082 1
* 6031 1
+ 10948 10949
= 10947 10950
+ 10819 5
* 10952 1
* 10819 1
+ 10954 59
= 10953 10955
all 10956
spec 80 5464 1705
spec 10957 801 10958
spec 10951 10839 10959
refl 10867
law 10961
subst 10946 10867 10941 10960 10962
refl 10942
law 10964
subst 10945 10941 10867 10963 10965
addS 10848 10859
law 10967
subst 10865 10942 10868 10966 10968
subst 10865 10868 10844 10940 10969
+ 10850 193
= 10857 10971
= 1 10862
= 10862 1
* 168 4720
* 457 10838
* 10975 10976
* 494 10830
* 1 10978
= 10979 10855
* 261 10829
= 1 10981
= 10981 1
* 261 377
* 238 5182
= 10985 249
refl 10984
law 10987
subst 10986 377 457 1705 10988
+ 10498 8784
+ 3277 10990
+ 5 10991
= 1 10985
= 10985 1
+ 5 3277
* 8951 10995
* 8300 8790
= 10997 1
+ 10995 10990
+ 8790 1
+ 17 10201
= 11000 11001
spec 8060 3277 8061
spec 11002 10990 11003
* 51 10995
* 112 10995
+ 11005 11006
* 51 8790
* 127 8790
+ 11008 11009
= 11010 1
+ 10995 11006
+ 8790 11009
= 11013 11000
= 11009 1
+ 8784 10498
+ 1 8807
= 10169 11017
spec 15 8784 1705
spec 11018 10498 11019
* 112 3277
+ 148 11021
* 127 3279
+ 146 11023
= 11024 1
+ 8784 11021
+ 8807 11023
= 11027 10169
= 11023 1
* 5 657
* 17 2808
= 11031 70
refl 11030
law 11033
subst 11032 657 3279 9203 11034
* 8784 17
* 8807 1
* 17 2872
= 11037 11038
spec 3303 112 3304
spec 11039 17 11040
* 148 17
* 146 112
= 11043 3311
refl 11042
law 11045
subst 11044 148 8784 9538 11046
= 1 11043
* 146 1
* 127 70
= 11049 11050
spec 9513 5 9514
spec 11051 17 11052
subst 11048 11042 11021 11053 11046
subst 11029 11042 11036 11047 11054
subst 11029 11036 11030 11041 11055
subst 11029 11030 10498 11035 11056
refl 11026
law 11058
subst 11028 11021 10498 11057 11059
+ 1 11023
= 11024 11061
refl 11022
law 11063
subst 11062 148 8784 9538 11064
subst 11025 11026 11016 11060 11065
* 127 25
+ 146 2872
= 11067 11068
* 240 8
+ 3307 8316
= 11070 11071
all 11072
spec 74 112 1705
spec 11073 5 11074
spec 11069 3277 11075
subst 11015 11022 11016 11066 11076
subst 11015 11016 10990 11020 11077
refl 11012
law 11079
subst 11014 11006 10990 11078 11080
+ 1 11009
= 11010 11082
= 11008 1
* 51 3277
+ 358 11085
+ 5358 9583
= 11087 1
+ 5 11085
+ 17 9583
= 11090 25
spec 56 3277 1705
refl 11089
law 11093
subst 11091 11085 3277 11092 11094
+ 1 9583
= 11087 11096
refl 11086
law 11098
subst 11097 358 5 9597 11099
subst 11088 11089 10995 11095 11100
spec 9604 3277 9610
subst 11084 11086 10995 11101 11102
refl 11007
law 11104
subst 11083 11005 10995 11103 11105
subst 11011 11012 10999 11081 11106
spec 9705 10995 9706
subst 10998 11007 10999 11107 11108
subst 10998 10999 10992 11004 11109
* 8951 377
* 8300 5182
= 11112 9703
= 5182 1
* 10718 5
* 8951 17
= 11116 1
+ 358 69
+ 5358 657
= 11119 1
+ 5 69
+ 17 657
= 11122 25
refl 11121
law 11124
subst 11123 69 3277 3336 11125
= 11119 10523
refl 11118
law 11128
subst 11127 358 5 9597 11129
subst 11120 11121 10995 11126 11130
= 9684 9687
spec 8323 17 8324
spec 11132 5 11133
subst 11117 11118 10995 11131 11134
= 5182 10137
= 261 1
spec 6582 51 6583
= 1 9158
= 9158 1
= 9162 193
add0 17
law 11142
refl 10740
law 11144
subst 11141 2300 17 11143 11145
addS 17 0
law 11147
subst 11140 10740 168 11146 11148
refl 10736
law 11150
subst 11139 10736 168 11149 11151
subst 11137 10736 10718 11138 11152
refl 377
law 11154
subst 11136 168 10718 11153 11155
subst 11114 11115 10995 11135 11156
refl 11111
law 11158
subst 11113 377 10995 11157 11159
* 1 5182
= 10985 11161
subst 11162 261 8951 9175 10988
subst 10994 11111 10996 11160 11163
subst 10994 10996 10992 11110 11164
subst 10993 10984 10992 11165 10988
+ 5 8784
* 10718 11167
+ 17 8807
* 8951 11169
= 11170 1
+ 3277 10498
+ 11167 11172
+ 3279 10597
+ 11169 11174
= 11175 1
+ 8784 11172
+ 5 11177
+ 8807 11174
+ 17 11179
= 11180 25
= 11179 1
+ 3277 11016
+ 8807 10597
+ 3279 11184
= 11185 10201
refl 11183
law 11187
subst 11186 11016 10990 11020 11188
+ 8807 10201
+ 3279 10169
= 11190 11191
+ 8922 8
+ 8922 1
+ 5 11194
= 11193 11195
all 11196
spec 34 8784 1705
spec 11197 3277 11198
spec 11192 10498 11199
subst 11182 11183 10991 11189 11200
refl 11178
law 11202
subst 11181 11177 10991 11201 11203
+ 11169 1
+ 17 10169
= 11205 11206
spec 8060 8784 8061
spec 11207 11172 11208
subst 11176 11178 10992 11204 11209
* 51 11167
* 17 11167
+ 11211 11212
* 51 11169
* 112 11169
+ 11214 11215
= 11216 1
+ 11167 11212
+ 11169 11215
= 11219 11205
= 11215 1
+ 69 10633
* 112 8807
+ 657 11223
= 11224 1
+ 3277 10633
+ 3279 11223
= 11227 10201
= 11223 1
* 3277 112
spec 3345 112 3346
* 657 127
= 11232 8650
refl 10643
law 11234
subst 11233 69 3277 3336 11235
= 1 11232
spec 10541 112 10542
subst 11237 10643 10633 11238 11235
subst 11229 10643 11230 11236 11239
subst 11229 11230 10498 11231 11240
refl 11226
law 11242
subst 11228 10633 10498 11241 11243
+ 1 11223
= 11224 11245
refl 11222
law 11247
subst 11246 69 3277 3336 11248
subst 11225 11226 11172 11244 11249
* 112 25
+ 657 601
= 11251 11252
spec 9010 5 9011
spec 11253 8784 11254
subst 11221 11222 11172 11250 11255
refl 11218
law 11257
subst 11220 11212 11172 11256 11258
+ 1 11215
= 11216 11260
= 11214 1
+ 358 10302
* 51 8807
+ 5358 11264
= 11265 1
+ 5 10302
+ 17 11264
= 11268 25
spec 56 8784 1705
refl 11267
law 11271
subst 11269 10302 8784 11270 11272
+ 1 11264
= 11265 11274
refl 11263
law 11276
subst 11275 358 5 9597 11277
subst 11266 11267 11167 11273 11278
spec 9604 8784 9610
subst 11262 11263 11167 11279 11280
refl 11213
law 11282
subst 11261 11211 11167 11281 11283
subst 11217 11218 11173 11259 11284
spec 11132 11167 11133
subst 11171 11213 11173 11285 11286
subst 11171 11173 10992 11210 11287
* 10718 4720
* 8951 10829
= 11290 9684
= 10829 1
* 8951 5
* 8300 17
= 11294 1
+ 358 148
+ 5358 146
= 11297 1
+ 5 148
+ 17 146
= 11300 25
refl 11299
law 11302
subst 11301 148 8784 9538 11303
+ 1 146
= 11297 11305
refl 11296
law 11307
subst 11306 358 5 9597 11308
subst 11298 11299 11167 11304 11309
spec 9705 5 9706
subst 11295 11296 11167 11310 11311
= 10829 10137
refl 4720
law 11314
subst 11313 261 8951 9175 11315
subst 11292 11293 11167 11312 11316
refl 11289
law 11318
subst 11291 4720 11167 11317 11319
* 1 10829
= 10981 11321
refl 10975
law 11323
subst 11322 168 10718 11153 11324
subst 10983 11289 11168 11320 11325
subst 10983 11168 10992 11288 11326
subst 10983 10992 10984 11166 11327
subst 10983 10984 5463 10989 11328
subst 10982 10975 5463 11329 11324
* 7081 1
= 11331 10855
= 1 10978
= 10978 1
* 457 261
* 11335 5463
* 494 238
* 11337 7081
* 1 7081
= 11338 11339
spec 4261 261 4262
refl 11336
law 11342
subst 11340 11335 5463 11341 11343
= 1 11338
* 11337 1
* 494 249
= 11346 11347
spec 4292 261 4293
spec 11348 5463 11349
subst 11345 11336 10976 11350 11343
subst 11334 11336 10803 11344 11351
refl 10976
law 11353
subst 11333 10976 10803 11352 11354
refl 10804
law 11356
subst 11332 10803 10976 11355 11357
subst 10980 5463 10975 11330 11358
* 10829 1
* 6031 11360
* 10981 3259
= 11361 11362
* 6077 59
* 902 1
* 246 11365
= 11364 11366
all 11367
* 241 17
* 11369 59
* 502 70
= 11370 11371
all 11372
all 11373
spec 663 168 1705
spec 11374 457 11375
spec 11368 4720 11376
spec 11363 10838 11377
subst 10974 10977 10804 11359 11378
refl 10859
law 11380
subst 10973 10859 10804 11379 11381
refl 10853
law 11383
subst 10972 10804 10859 11382 11384
subst 10858 10861 10844 10970 11385
+ 10850 1
= 10851 11387
refl 10849
law 11389
subst 11388 10802 10805 1705 11390
subst 10852 10853 10844 11386 11391
+ 10831 1
* 7082 11393
+ 10850 10948
= 11394 11395
* 10819 8
+ 10820 10954
= 11397 11398
all 11399
spec 74 5464 1705
spec 11400 10839 11401
spec 11396 1 11402
subst 10847 10849 10844 11392 11403
mp 10845 10846 11404
intro 11405
mp 10837 10841 11406
intro 11407
mp 10828 1705 11408
intro 11409
gen 11410
mp 10808 10817 11411
intro 11412
dne 11413
mp 10801 1705 11414
intro 11415
gen 11416
mp 10701 10792 11417
intro 11418
dne 11419
mp 10698 1705 11420
intro 11421
gen 11422
mp 233 1705 11423
intro 11424
dne 11425
intro 11426
intro 11427
intro 11428
intro 11429
gen 11430
gen 11431
gen 11432
gen 11433
mp 705 10688 11434
intro 11435
* 2808 69
= 11437 1
* 112 83
* 112 69
* 127 11440
= 11441 1
* 112 9112
* 146 148
= 1 11444
spec 11051 70 11052
refl 659
law 11447
subst 11445 659 11443 11446 11448
= 11441 2872
= 11440 1
* 17 148
= 1 11452
= 11452 1
= 11452 70
refl 9112
law 11456
subst 11455 70 10137 10254 11457
subst 11454 10631 10494 10652 11458
subst 11453 9112 10494 11459 11457
* 17 64
= 11021 1
* 1 69
= 11030 59
refl 11463
law 11465
subst 11464 69 3277 3336 11466
* 10137 5
spec 10248 5 10249
* 70 5
= 11042 10137
refl 11470
law 11472
subst 11471 70 10137 10254 11473
= 1 11042
spec 3302 5 10259
subst 11475 11470 11461 11476 11473
subst 11462 11470 11468 11474 11477
subst 11462 11468 11463 11469 11478
subst 11462 11463 10494 11467 11479
= 11440 601
refl 83
law 11482
subst 11481 59 64 10229 11483
subst 11451 11461 10494 11480 11484
subst 11451 10494 9112 11460 11485
refl 11439
law 11487
subst 11450 83 9112 11486 11488
subst 11442 11443 659 11449 11489
spec 9512 59 9515
subst 11438 11439 659 11490 11491
gen 11492
gen 11493
gen 11494
gen 11495
mp 664 11436 11496
intro 11497
spec 646 1 1705
mp 592 11499 1705
* 17 10134
s 11501
= 529 11502
imp 11503 89
all 11504
imp 11505 89
s 59
* 6 11507
= 11508 650
spec 11504 11507 1705
s 64
* 193 11511
* 1 1
* 1 11513
s 11514
= 11512 11515
subst 2810 5 193 1705 2870
* 6 5
s 11518
* 5709 11519
= 11520 1
+ 11513 11514
+ 11513 11522
+ 11513 11523
+ 1 11524
+ 1 11525
+ 1 11526
+ 51 11527
+ 51 11528
* 193 193
* 193 11530
s 11531
* 6 6
* 6 11533
s 11534
= 1 11535
= 11535 1
+ 11528 51
+ 648 649
+ 648 11539
+ 648 11540
+ 5 11541
+ 5 11542
+ 5 11543
+ 51 11544
+ 11545 51
= 11546 1
+ 11527 51
+ 51 11548
+ 11544 51
+ 51 11550
= 11551 428
= 11550 1
+ 51 11526
+ 1 11554
spec 9640 11526 9642
+ 11526 51
+ 1 11557
+ 11543 51
+ 5 11559
= 11560 8
= 11559 1
+ 51 11525
+ 1 11563
spec 9640 11525 9642
+ 11525 51
+ 1 11566
+ 11542 51
+ 5 11568
= 11569 8
= 11568 1
+ 51 11524
+ 1 11572
spec 9640 11524 9642
+ 11524 51
+ 1 11575
+ 11541 51
+ 5 11577
= 11578 8
= 11577 1
+ 51 11523
+ 11513 11581
+ 648 428
+ 648 1
+ 51 11584
= 11583 11585
+ 10134 8
+ 10134 1
+ 5 11588
= 11587 11589
all 11590
spec 34 11513 1705
spec 11591 51 11592
spec 11586 11523 11593
+ 11523 51
+ 11513 11595
+ 11540 51
+ 648 11597
= 11598 11584
= 11597 1
+ 51 11522
+ 11513 11601
spec 11586 11522 11593
+ 11522 51
+ 11513 11604
+ 11539 51
+ 648 11606
= 11607 11584
= 11606 1
+ 51 11514
+ 11513 11610
spec 11586 11514 11593
+ 11514 51
+ 11513 11613
+ 649 51
+ 648 11615
= 11616 11584
+ 649 1
+ 1 649
= 11618 11619
spec 15 11514 1705
spec 11620 51 11621
refl 11614
law 11623
subst 11617 11613 11610 11622 11624
+ 11539 1
+ 648 11618
= 11626 11627
+ 10134 5
+ 11629 1
= 11630 11587
all 11631
spec 23 11513 1705
spec 11632 11514 11633
spec 11628 51 11634
subst 11609 11614 11611 11625 11635
subst 11609 11611 11601 11612 11636
refl 11605
law 11638
subst 11608 11604 11601 11637 11639
+ 11540 1
+ 648 11626
= 11641 11642
spec 11632 11522 11633
spec 11643 51 11644
subst 11600 11605 11602 11640 11645
subst 11600 11602 11581 11603 11646
refl 11596
law 11648
subst 11599 11595 11581 11647 11649
+ 11541 1
+ 648 11641
= 11651 11652
spec 11632 11523 11633
spec 11653 51 11654
subst 11580 11596 11582 11650 11655
subst 11580 11582 11572 11594 11656
refl 11576
law 11658
subst 11579 11575 11572 11657 11659
+ 11542 1
+ 5 11651
= 11661 11662
spec 22 11524 8102
spec 11663 51 11664
subst 11571 11576 11573 11660 11665
subst 11571 11573 11563 11574 11666
refl 11567
law 11668
subst 11570 11566 11563 11667 11669
+ 11543 1
+ 5 11661
= 11671 11672
spec 22 11525 8102
spec 11673 51 11674
subst 11562 11567 11564 11670 11675
subst 11562 11564 11554 11565 11676
refl 11558
law 11678
subst 11561 11557 11554 11677 11679
+ 11544 1
+ 5 11671
= 11681 11682
spec 22 11526 8102
spec 11683 51 11684
subst 11553 11558 11555 11680 11685
subst 11553 11555 11528 11556 11686
refl 11549
law 11688
subst 11552 11548 11528 11687 11689
+ 11545 1
+ 51 11681
= 11691 11692
spec 10184 11527 10185
spec 11693 51 11694
subst 11547 11549 11529 11690 11695
s 11528
= 1 11546
+ 11528 0
s 11699
+ 11545 0
s 11701
= 11702 193
add0 11528
law 11704
refl 11700
law 11706
subst 11703 11699 11528 11705 11707
addS 11528 0
law 11709
subst 11547 11700 11697 11708 11710
refl 11538
law 11712
subst 11698 11538 11697 11711 11713
= 11535 193
= 11534 1
+ 1 11513
+ 1 11717
+ 51 11718
* 428 11719
+ 5 648
+ 5 11721
+ 51 11722
* 8319 11723
= 11724 1
+ 1 11523
+ 11719 11726
+ 5 11540
+ 11723 11728
= 11729 1
+ 11718 11726
+ 51 11731
+ 11722 11728
+ 51 11733
= 11734 428
= 11733 1
+ 11717 11726
+ 1 11737
+ 11721 11728
+ 5 11739
= 11740 8
= 11739 1
+ 11513 11726
+ 1 11743
+ 648 11728
+ 5 11745
= 11746 8
+ 648 8
+ 5 11584
= 11748 11749
spec 11591 1 11592
spec 11750 11523 11751
refl 11744
law 11753
subst 11747 11743 11525 11752 11754
+ 11721 1
= 11756 11749
spec 22 11513 8102
spec 11757 11726 11758
subst 11742 11744 11526 11755 11759
refl 11738
law 11761
subst 11741 11737 11526 11760 11762
+ 11722 1
+ 5 11756
= 11764 11765
spec 22 11717 8102
spec 11766 11726 11767
subst 11736 11738 11527 11763 11768
refl 11732
law 11770
subst 11735 11731 11527 11769 11771
+ 11723 1
+ 51 11764
= 11773 11774
spec 10184 11718 10185
spec 11775 11726 11776
subst 11730 11732 11528 11772 11777
* 51 11719
* 1 11719
+ 11779 11780
* 51 11723
* 5 11723
+ 11782 11783
= 11784 1
+ 11719 11780
+ 11723 11783
= 11787 11773
= 11783 1
* 1 11718
+ 52 11790
* 5 11722
+ 2521 11792
= 11793 1
+ 1 11790
+ 5 11792
= 11796 8
= 11792 1
* 1 11717
+ 11513 11799
* 5 11721
+ 648 11801
= 11802 11584
* 5 8
+ 648 59
= 11804 11805
spec 73 1 8206
spec 11806 11513 11807
refl 11800
law 11809
subst 11803 11799 11522 11808 11810
spec 11806 11717 11807
subst 11798 11800 11523 11811 11812
refl 11795
law 11814
subst 11797 11790 11523 11813 11815
+ 1 11792
= 11793 11817
refl 11791
law 11819
subst 11818 52 1 1706 11820
subst 11794 11795 11726 11816 11821
spec 8220 11718 8221
subst 11789 11791 11726 11822 11823
refl 11786
law 11825
subst 11788 11780 11726 11824 11826
+ 1 11783
= 11784 11828
= 11782 1
* 51 11718
+ 10299 11831
* 51 11722
+ 10299 11833
= 11834 1
+ 51 11831
+ 51 11833
= 11837 428
= 11833 1
* 51 11717
+ 55 11840
* 51 11721
+ 358 11842
= 11843 1
+ 1 11840
+ 5 11842
= 11846 8
= 11842 1
* 51 11513
+ 55 11849
* 51 648
+ 358 11851
= 11852 1
+ 1 11849
+ 5 11851
= 11855 8
spec 56 11513 1705
refl 11854
law 11858
subst 11856 11849 11513 11857 11859
+ 1 11851
= 11852 11861
refl 11850
law 11863
subst 11862 55 1 8715 11864
subst 11853 11854 11717 11860 11865
spec 9608 1 9609
spec 9607 11513 11867
subst 11848 11850 11717 11866 11868
refl 11845
law 11870
subst 11847 11840 11717 11869 11871
+ 1 11842
= 11843 11873
refl 11841
law 11875
subst 11874 55 1 8715 11876
subst 11844 11845 11718 11872 11877
spec 9607 11717 11867
subst 11839 11841 11718 11878 11879
refl 11836
law 11881
subst 11838 11831 11718 11880 11882
+ 1 11833
= 11834 11884
refl 11832
law 11886
subst 11885 10299 51 10314 11887
subst 11835 11836 11719 11883 11888
spec 10321 11718 10322
subst 11830 11832 11719 11889 11890
refl 11781
law 11892
subst 11829 11779 11719 11891 11893
subst 11785 11786 11727 11827 11894
spec 8323 1 8324
spec 8322 11719 11896
subst 11725 11781 11727 11895 11897
subst 11725 11727 11528 11778 11898
* 428 11530
* 8319 11533
= 11901 8320
= 11533 1
* 428 428
* 8319 8319
= 11905 1
+ 428 11717
spec 10183 11717 10758
* 1 428
+ 10319 11909
* 51 8319
* 5 8319
+ 11911 11912
= 11913 1
+ 428 11909
+ 8319 11912
= 11916 10182
= 11912 1
+ 52 11513
+ 2521 648
+ 1 648
= 11920 11921
refl 11919
law 11923
subst 11922 52 1 1706 11924
spec 8220 1 8221
subst 11918 11919 11717 11925 11926
refl 11915
law 11928
subst 11917 11909 11717 11927 11929
+ 1 11912
= 11913 11931
= 11911 1
+ 10299 358
= 11934 1
+ 51 55
+ 51 358
= 11937 428
refl 11936
law 11939
subst 11938 55 1 8715 11940
+ 1 358
= 11934 11942
refl 10320
law 11944
subst 11943 10299 51 10314 11945
subst 11935 11936 428 11941 11946
spec 10321 1 10322
subst 11933 10320 428 11947 11948
refl 11910
law 11950
subst 11932 10319 428 11949 11951
subst 11914 11915 11907 11930 11952
spec 8322 428 11896
subst 11906 11910 11907 11953 11954
subst 11906 11907 11719 11908 11955
* 428 193
* 8319 6
= 11958 8320
refl 11957
law 11960
subst 11959 193 428 10781 11961
* 1 6
= 11533 11963
refl 11530
law 11965
subst 11964 193 428 10781 11966
subst 11903 11957 11904 11962 11967
subst 11903 11904 11719 11956 11968
refl 11900
law 11970
subst 11902 11530 11719 11969 11971
* 1 11533
= 11534 11973
refl 11531
law 11975
subst 11974 193 428 10781 11976
subst 11716 11900 11720 11972 11977
subst 11716 11720 11528 11899 11978
refl 11532
law 11980
subst 11715 11531 11528 11979 11981
subst 11537 11697 11538 11714 11982
subst 11537 11538 11529 11696 11983
subst 11536 11532 11529 11984 11981
+ 51 428
+ 51 11717
* 11986 11987
+ 51 8319
+ 51 11721
* 11989 11990
= 11991 1
+ 1 11726
+ 51 11993
+ 11987 11994
+ 5 11728
+ 51 11996
+ 11990 11997
= 11998 1
+ 11717 11994
+ 51 12000
+ 11721 11997
+ 51 12002
= 12003 428
= 12002 1
+ 11513 11994
+ 1 12006
+ 648 11997
+ 5 12008
= 12009 8
= 12008 1
+ 11513 11993
+ 51 12012
+ 648 11996
+ 51 12014
= 12015 428
= 12014 1
spec 11750 11726 11751
subst 12017 11744 11526 11755 12018
refl 12013
law 12020
subst 12016 12012 11526 12019 12021
spec 11586 11993 11593
subst 12011 12013 11554 12022 12023
refl 12007
law 12025
subst 12010 12006 11554 12024 12026
spec 11757 11994 11758
subst 12005 12007 11555 12027 12028
subst 12005 11555 11528 11556 12029
refl 12001
law 12031
subst 12004 12000 11528 12030 12032
+ 11990 1
+ 51 11756
= 12034 12035
spec 10184 11717 10185
spec 12036 11994 12037
subst 11999 12001 11529 12033 12038
* 51 11987
* 428 11987
+ 12040 12041
* 51 11990
* 8319 11990
+ 12043 12044
= 12045 1
+ 11987 12041
+ 11990 12044
= 12048 12034
= 12044 1
+ 1 11522
+ 11987 12051
+ 5 11539
+ 11990 12053
= 12054 1
+ 11717 12051
+ 51 12056
+ 11721 12053
+ 51 12058
= 12059 428
= 12058 1
+ 11513 12051
+ 1 12062
+ 648 12053
+ 5 12064
= 12065 8
spec 11750 11522 11751
refl 12063
law 12068
subst 12066 12062 11726 12067 12069
spec 11757 12051 11758
subst 12061 12063 11993 12070 12071
refl 12057
law 12073
subst 12060 12056 11993 12072 12074
spec 12036 12051 12037
subst 12055 12057 11994 12075 12076
* 1 11987
+ 12040 12078
* 5 11990
+ 12043 12080
= 12081 1
+ 11987 12078
+ 11990 12080
= 12084 12034
= 12080 1
+ 52 11799
+ 2521 11801
= 12088 1
+ 1 11799
+ 5 11801
= 12091 8
refl 12090
law 12093
subst 12092 11799 11522 11808 12094
+ 1 11801
= 12088 12096
refl 12087
law 12098
subst 12097 52 1 1706 12099
subst 12089 12090 12051 12095 12100
spec 8220 11717 8221
subst 12086 12087 12051 12101 12102
refl 12083
law 12104
subst 12085 12078 12051 12103 12105
+ 1 12080
= 12081 12107
= 12043 1
+ 10299 11840
+ 10299 11842
= 12111 1
+ 51 11840
+ 51 11842
= 12114 428
refl 12113
law 12116
subst 12115 11840 11717 11869 12117
= 12111 11873
refl 12110
law 12120
subst 12119 10299 51 10314 12121
subst 12112 12113 11987 12118 12122
spec 10321 11717 10322
subst 12109 12110 11987 12123 12124
refl 12079
law 12126
subst 12108 12040 11987 12125 12127
subst 12082 12083 12052 12106 12128
spec 8322 11987 11896
subst 12050 12079 12052 12129 12130
subst 12050 12052 11994 12077 12131
refl 12047
law 12133
subst 12049 12041 11994 12132 12134
+ 1 12044
= 12045 12136
refl 12042
law 12138
subst 12137 12040 11987 12125 12139
subst 12046 12047 11995 12135 12140
* 11989 1
+ 55 8320
= 12142 12143
spec 8323 428 8324
spec 12144 11987 12145
subst 11992 12042 11995 12141 12146
subst 11992 11995 11529 12039 12147
* 193 1
s 12149
* 11986 12150
* 11989 11519
= 12152 12142
= 11519 1
+ 11717 51
+ 11721 51
= 12156 1
+ 51 11513
+ 1 12158
spec 9640 11513 9642
+ 11513 51
+ 1 12161
+ 648 51
+ 5 12163
= 12164 8
= 11584 11921
spec 15 11513 1705
spec 12166 51 12167
refl 12162
law 12169
subst 12165 12161 12158 12168 12170
spec 11757 51 11758
subst 12157 12162 12159 12171 12172
subst 12157 12159 11987 12160 12173
s 11717
= 1 12156
+ 11717 0
s 12177
+ 11721 0
s 12179
= 12180 193
add0 11717
law 12182
refl 12178
law 12184
subst 12181 12177 11717 12183 12185
addS 11717 0
law 12187
subst 12157 12178 12175 12186 12188
refl 12155
law 12190
subst 12176 12155 12175 12189 12191
= 11519 193
= 11518 1
* 428 1
* 8319 5
= 12196 1
+ 55 11513
+ 358 648
= 12199 11921
refl 12198
law 12201
subst 12200 55 1 8715 12202
spec 8322 1 11896
subst 12197 12198 11717 12203 12204
= 11518 64
refl 12149
law 12207
subst 12206 193 428 10781 12208
subst 12194 12195 11717 12205 12209
refl 12150
law 12211
subst 12193 12149 11717 12210 12212
subst 12154 12175 12155 12192 12213
subst 12154 12155 11987 12174 12214
refl 12151
law 12216
subst 12153 12150 11987 12215 12217
* 1 11519
= 11520 12219
s 193
= 5709 1
+ 428 51
+ 8319 51
= 12224 1
+ 51 10762
+ 51 10734
= 12227 428
refl 12226
law 12229
subst 12228 10762 428 10764 12230
spec 10183 51 10758
subst 12225 12226 11986 12231 12232
s 428
= 1 12224
+ 428 0
s 12236
+ 8319 0
s 12238
= 12239 193
add0 428
law 12241
refl 12237
law 12243
subst 12240 12236 428 12242 12244
addS 428 0
law 12246
subst 12225 12237 12234 12245 12247
refl 12223
law 12249
subst 12235 12223 12234 12248 12250
= 5709 193
refl 12221
law 12253
subst 12252 193 428 10781 12254
subst 12222 12234 12223 12251 12255
subst 12222 12223 11986 12233 12256
* 12221 12150
refl 12258
law 12259
subst 12220 12221 11986 12257 12260
subst 11521 12151 11988 12218 12261
subst 11521 11988 11529 12148 12262
subst 11521 11529 11532 11985 12263
subst 11516 193 5 11517 12264
mp 11509 11510 12265
intro 12266
mp 11506 1705 12267
intro 12268
gen 12269
mp 196 11500 12270
intro 12271
dne 12272
intro 12273
gen 12274
mp 656 11498 12275
intro 12276
spec 198 1 1705
spec 3214 1 3215
mp 592 12279 1705
subst 2874 1 0 1705 3120
mp 3212 12280 12281
intro 12282
mp 192 12278 12283
intro 12284
gen 12285
mp 647 12277 12286
intro 12287
= 8 261
imp 12289 89
all 12290
imp 12291 89
imp 12292 631
imp 592 12293
all 12294
imp 12295 635
imp 12296 89
imp 12297 89
imp 592 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 643 12303
all 12304
imp 216 89
all 12306
imp 12307 89
imp 12308 631
imp 592 12309
all 12310
imp 12311 200
imp 12312 89
imp 12313 89
imp 592 12314
imp 12315 89
imp 12316 89
all 12317
imp 12318 89
ind 643
= 59 168
imp 12321 89
all 12322
imp 12323 89
imp 12308 12324
imp 592 12325
all 12326
imp 102 89
imp 12327 12328
imp 12329 89
imp 12330 89
imp 432 12331
imp 12332 89
spec 12317 193 1705
mp 432 1705 10703
= 428 0
imp 12336 89
all 12337
imp 12338 89
spec 181 0 1705
imp 108 592
imp 588 12341
all 12342
spec 125 51 1705
spec 12343 1 12344
spec 12342 0 12345
mp 592 12346 1705
mp 12308 12347 1705
mp 12339 12340 12348
intro 12349
dne 12350
intro 12351
intro 12352
gen 12353
mp 12327 1705 12354
mp 102 12355 7450
intro 12356
mp 12330 12335 12357
intro 12358
mp 12333 12334 12359
intro 12360
mp 12319 12320 12361
= 8 238
imp 12363 89
all 12364
imp 12365 89
imp 12366 631
imp 592 12367
all 12368
imp 848 89
imp 12369 12370
imp 12371 89
imp 12372 89
imp 592 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
* 5 168
= 428 12379
imp 12380 89
all 12381
imp 12382 89
* 17 261
= 59 12384
imp 12385 89
all 12386
imp 12387 89
imp 12292 12388
imp 592 12389
all 12390
= 113 12379
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12391 12396
imp 12397 89
imp 12398 89
imp 12383 12399
imp 12400 89
spec 12376 11963 1705
= 428 168
imp 12403 89
all 12404
imp 12405 89
spec 599 1 1705
spec 598 6 12407
mp 592 12408 1705
spec 432 5 1705
mp 12406 12409 12410
mp 12383 1705 12411
= 1 168
imp 12413 89
= 70 112
imp 12415 89
all 12416
imp 12417 89
= 70 148
imp 12419 89
all 12420
imp 12421 89
imp 12418 12422
spec 612 1 1705
spec 611 5 12424
spec 12423 168 12425
imp 672 720
imp 592 12427
spec 12428 1 1705
mp 592 12429 1705
spec 614 17 10016
spec 209 168 10014
mp 12292 12432 1705
mp 12414 12433 1705
mp 278 12431 12434
mp 627 12430 12435
mp 631 12426 12436
mp 12388 1705 12437
intro 12438
= 64 12379
spec 12386 5 1705
= 10137 12384
subst 2874 1 168 1705 3120
* 1 261
= 266 12444
spec 66 168 1705
spec 12445 5 12446
subst 12442 168 1 12443 12447
mp 12440 12441 12448
intro 12449
mp 12388 1705 12450
intro 12451
mp 12414 12439 12452
intro 12453
dne 12454
intro 12455
intro 12456
gen 12457
mp 12391 1705 12458
= 8 12379
imp 12460 89
all 12461
imp 12462 89
spec 6574 1 6575
spec 7627 11963 12464
mp 121 12465 1705
spec 622 1 1705
spec 621 6 12467
mp 12406 12468 12410
mp 12463 12466 12469
mp 12395 12459 12470
intro 12471
mp 12398 12412 12472
intro 12473
mp 12401 12402 12474
intro 12475
intro 12476
mp 121 1705 1705
intro 12478
intro 12479
mp 636 1705 12480
intro 12481
dne 12482
mp 121 12477 12483
intro 12484
mp 634 1705 1705
intro 12486
intro 12487
mp 636 1705 12488
intro 12489
dne 12490
mp 634 12485 12491
intro 12492
mp 637 1705 1705
intro 12494
intro 12495
mp 639 1705 12496
intro 12497
dne 12498
mp 637 12493 12499
intro 12500
mp 639 1705 6749
intro 12502
dne 12503
mp 592 12501 12504
intro 12505
mp 640 12506 1705
mp 12378 1705 12507
intro 12508
gen 12509
mp 642 1705 12510
intro 12511
dne 12512
intro 12513
gen 12514
mp 12305 12362 12515
gen 12516
mp 645 12288 12517
intro 12518
+ 8155 1
= 12520 69
imp 12521 89
all 12522
imp 12523 89
= 25 8155
imp 12525 89
all 12526
imp 12527 89
= 113 8996
imp 12529 89
all 12530
imp 12531 89
+ 8996 1
= 12533 5
imp 12534 89
all 12535
imp 12536 89
imp 12537 121
imp 12532 12538
spec 7628 2521 7629
spec 12539 59 12540
= 5 2521
imp 1704 121
spec 110 5 1705
spec 12543 2521 12544
= 1 8155
refl 2521
law 12547
subst 12546 2521 5 8178 12548
mp 12542 12545 12549
mp 12528 12541 12550
= 12533 148
imp 12552 89
all 12553
imp 12554 89
imp 592 12555
imp 1715 12556
= 147 9007
imp 12558 89
all 12559
imp 12560 89
imp 108 12561
imp 1889 12562
all 12563
= 1746 112
imp 12565 89
all 12566
imp 12567 89
+ 3282 1
= 12569 148
imp 12570 89
all 12571
imp 12572 89
imp 108 12573
imp 12568 12574
all 12575
all 12576
spec 157 5 1705
spec 12577 5 12578
spec 12564 51 12579
spec 12557 1 12580
mp 2246 12581 6782
mp 592 12582 1705
mp 12524 12551 12583
intro 12584
gen 12585
gen 12586
mp 623 12519 12587
intro 12588
+ 10736 1
= 12590 10734
imp 12591 89
all 12592
imp 12593 89
= 8874 18
imp 12595 89
all 12596
imp 12597 89
imp 12598 7625
all 12599
spec 166 5 1705
spec 12600 1 12601
spec 164 51 12602
= 169 10734
imp 12604 89
all 12605
imp 12606 89
= 12590 168
imp 12608 89
all 12609
imp 12610 89
+ 9158 1
= 12612 261
imp 12613 89
all 12614
imp 12615 89
= 12612 5
imp 12617 89
all 12618
imp 12619 89
imp 5449 12620
imp 12616 12621
+ 8331 1
= 12623 17
imp 12624 89
all 12625
imp 12626 89
= 12623 5
imp 12628 89
all 12629
imp 12630 89
imp 108 12631
imp 12627 12632
all 12633
spec 125 10734 1705
spec 12634 6 12635
spec 12622 10762 12636
= 10734 6
imp 10738 12620
spec 110 10734 1705
spec 12639 6 12640
refl 6
law 12642
subst 12413 6 8319 10751 12643
subst 10738 8319 6 12644 10735
mp 12638 12641 12645
mp 12611 12637 12646
= 7 10734
imp 12648 89
all 12649
imp 12650 89
= 400 168
imp 12652 89
all 12653
imp 12654 89
imp 186 5449
imp 12655 12656
spec 6839 193 6840
spec 12657 10762 12658
mp 173 12659 1705
= 193 10762
imp 10761 186
spec 110 193 1705
spec 12662 10762 12663
subst 10765 10762 428 10764 10779
subst 10761 428 10762 12665 10781
mp 12661 12664 12666
mp 12651 12660 12667
mp 12607 12647 12668
mp 12594 12603 12669
intro 12670
gen 12671
gen 12672
mp 616 12589 12673
intro 12674
= 2872 657
imp 12676 89
all 12677
imp 12678 89
* 112 64
= 12680 69
spec 12677 64 1705
* 127 3277
= 12683 1
* 601 5
* 9007 17
= 12686 10137
refl 12685
law 12688
subst 12687 601 17 1705 12689
= 1 12686
spec 9513 1 9514
spec 9042 5 12692
subst 12691 12685 12680 12693 12689
subst 12684 12685 69 12690 12694
mp 12681 12682 12695
intro 12696
mp 12679 1705 12697
intro 12698
gen 12699
mp 604 1705 12700
intro 12701
dne 12702
intro 12703
gen 12704
gen 12705
gen 12706
mp 613 12675 12707
intro 12708
+ 10299 1
= 12710 69
imp 12711 89
all 12712
imp 12713 89
= 428 10299
imp 12715 89
all 12716
imp 12717 89
= 12710 5
imp 12719 89
all 12720
imp 12721 89
imp 12722 592
imp 12718 12723
spec 12343 10299 12344
spec 12724 59 12725
= 51 10299
= 51 1
imp 12728 592
spec 110 51 1705
spec 12729 10299 12730
= 1 10299
refl 10299
law 12733
subst 12732 10299 51 10314 12734
mp 12727 12731 12735
mp 12718 12726 12736
= 12710 148
imp 12738 89
all 12739
imp 12740 89
imp 592 12741
imp 782 12742
= 7685 9007
imp 12744 89
all 12745
imp 12746 89
imp 108 12747
imp 668 12748
all 12749
spec 7700 5 7701
spec 12750 51 12751
spec 12743 1 12752
mp 588 12753 1705
mp 592 12754 1705
mp 12714 12737 12755
intro 12756
intro 12757
gen 12758
gen 12759
mp 600 12709 12760
intro 12761
= 51 365
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 363 12767
imp 12768 89
= 51 300
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 298 12774
imp 12775 89
= 51 388
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 386 12781
imp 12782 89
imp 12776 12783
imp 376 12784
all 12785
all 12786
imp 12769 89
imp 12787 12788
imp 12789 89
imp 12790 89
imp 12769 12791
imp 12792 89
imp 12793 89
all 12794
imp 12795 89
spec 582 51 1705
s 10299
= 357 12798
imp 12799 89
all 12800
imp 12801 89
* 1 12798
+ 12803 51
= 51 12804
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
imp 12802 12809
imp 12810 89
* 168 51
s 12812
= 7 12813
imp 12814 89
all 12815
imp 12816 89
* 1 12813
+ 12818 5
= 51 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12817 12824
imp 12825 89
* 380 51
s 12827
= 379 12828
imp 12829 89
all 12830
imp 12831 89
* 1 12828
+ 12833 377
= 51 12834
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 12832 12839
imp 12840 89
imp 12826 12841
imp 376 12842
all 12843
all 12844
imp 12811 89
imp 12845 12846
imp 12847 89
imp 12848 89
imp 12811 12849
imp 12850 89
spec 12794 51 1705
+ 356 0
= 12853 12798
spec 12800 0 1705
= 12853 1
+ 51 51
= 1 12798
= 12798 1
= 1 12857
= 12857 1
+ 51 0
s 12862
= 12863 193
add0 51
law 12865
refl 12863
law 12867
subst 12864 12862 51 12866 12868
addS 51 0
law 12870
subst 12861 12863 356 12869 12871
refl 12857
law 12873
subst 12860 12857 356 12872 12874
= 12798 193
refl 12798
law 12877
subst 12876 10299 51 10314 12878
subst 12859 356 12857 12875 12879
subst 12858 12798 12857 12880 12878
+ 12857 0
add0 12857
law 12883
= 12853 10767
refl 12853
law 12886
subst 12885 356 12857 12875 12887
subst 12856 12882 12857 12884 12888
subst 12856 12857 12798 12881 12889
mp 12854 12855 12890
intro 12891
mp 12802 1705 12892
* 0 12798
+ 12894 51
= 51 12895
spec 12806 0 1705
= 1 12895
= 12895 1
+ 0 51
spec 3 51 1705
= 12895 10762
= 12894 1
* 0 12857
spec 49 12857 1705
= 12894 48
refl 12894
law 12907
subst 12906 12798 12857 12880 12908
subst 12903 12904 0 12905 12909
refl 12895
law 12911
subst 12902 12894 0 12910 12912
subst 12899 12900 51 12901 12913
subst 12898 12895 51 12914 12912
mp 12896 12897 12915
intro 12916
mp 12808 12893 12917
intro 12918
mp 12811 1705 12919
mp 12845 1705 6852
mp 12811 12921 12919
intro 12922
mp 12848 12920 12923
intro 12924
mp 12851 12852 12925
intro 12926
mp 12796 12797 12927
intro 12928
mp 584 12762 12929
intro 12930
imp 204 89
spec 236 1 1705
spec 235 5 12933
mp 12932 12934 1705
mp 186 1705 12935
intro 12936
dne 12937
intro 12938
gen 12939
gen 12940
mp 572 12931 12941
intro 12942
= 239 4906
imp 12944 89
all 12945
imp 12946 89
+ 4911 127
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
imp 12955 89
imp 4903 12956
imp 12957 89
imp 12958 89
imp 372 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 4931 104
imp 12967 12968
all 12969
all 12970
imp 567 12971
all 12972
= 239 359
imp 12974 89
all 12975
imp 12976 89
+ 364 127
= 17 12978
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 12977 12983
imp 12984 89
imp 12985 89
imp 399 12986
imp 12987 89
imp 12988 89
imp 372 12989
imp 12990 89
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 424 104
imp 12997 12998
all 12999
all 13000
ind 567
spec 426 5 1705
mp 12997 13003 1705
subst 1704 51 1 4891 13004
intro 13005
intro 13006
gen 13007
gen 13008
mp 13001 13002 13009
= 17 266
imp 13011 89
imp 1146 13012
imp 13013 89
imp 13014 89
all 13015
= 400 5098
imp 13017 89
all 13018
imp 13019 89
+ 5103 112
= 17 13021
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 13020 13026
imp 13027 89
imp 13028 89
imp 5092 13029
imp 13030 89
imp 13031 89
imp 372 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
= 5 249
imp 13041 89
imp 2748 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13040 13047
spec 538 17 1705
spec 13048 5 13049
mp 12967 13050 1705
= 17 249
imp 13052 89
imp 2748 13053
imp 13054 89
imp 13055 89
all 13056
= 239 5098
imp 13058 89
all 13059
imp 13060 89
+ 5103 127
= 17 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13061 13067
imp 13068 89
imp 13069 89
imp 5092 13070
imp 13071 89
imp 13072 89
imp 372 13073
imp 13074 89
imp 13075 89
all 13076
imp 13077 89
imp 13078 89
all 13079
imp 13080 89
imp 5164 89
imp 5211 13082
imp 13083 89
imp 13084 89
imp 372 13085
imp 13086 89
imp 13087 89
all 13088
imp 13089 89
imp 13090 89
all 13091
imp 13092 89
= 5 10902
imp 13094 89
imp 2677 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
imp 13093 13100
spec 538 112 1705
spec 13101 5 13102
mp 13081 13103 1705
= 11369 1
mp 13052 1705 1705
intro 13106
intro 13107
mp 13054 1705 13108
intro 13109
dne 13110
subst 7975 17 249 13111 7982
= 11369 10902
imp 2677 1704
imp 2271 13114
imp 2603 104
imp 1372 13116
all 13117
spec 13118 5 1705
spec 13115 1 13119
= 112 246
imp 13121 89
imp 1672 13122
mp 1672 1705 1705
intro 13124
intro 13125
mp 13123 1705 13126
intro 13127
dne 13128
mp 1672 13120 13129
mp 2748 1705 1705
intro 13131
intro 13132
mp 13054 1705 13133
intro 13134
dne 13135
mp 2748 13130 13136
refl 246
law 13138
subst 13113 5 1 13137 13139
subst 13105 249 17 13112 13140
mp 13121 1705 1705
intro 13142
intro 13143
mp 13123 1705 13144
intro 13145
dne 13146
subst 3268 246 17 13141 13147
mp 3199 1705 13148
intro 13149
gen 13150
mp 13057 13104 13151
intro 13152
dne 13153
mp 37 1705 13154
intro 13155
gen 13156
mp 13016 13051 13157
intro 13158
dne 13159
intro 13160
intro 13161
gen 13162
gen 13163
intro 13164
gen 13165
mp 12973 13010 13166
mp 568 12943 13167
intro 13168
imp 13016 89
= 112 249
imp 13171 89
imp 2748 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
s 11369
= 7 13178
imp 13179 89
all 13180
imp 13181 89
* 1 13178
+ 13183 5
= 112 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 13182 13189
imp 13190 89
imp 13191 89
all 13192
imp 5290 89
all 13194
imp 13195 89
all 13196
spec 455 5 1705
spec 13197 1 13198
spec 453 112 13199
= 127 10902
imp 13201 89
imp 2677 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
spec 13205 1 1705
= 127 365
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 363 13213
imp 13214 89
= 457 300
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 298 13220
imp 13221 89
= 457 388
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 386 13227
imp 13228 89
imp 13222 13229
imp 1116 13230
all 13231
all 13232
= 169 1121
imp 13234 89
all 13235
imp 13236 89
+ 1126 17
= 127 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13237 13243
imp 13244 89
imp 13245 89
imp 13233 13246
imp 13247 89
imp 13248 89
imp 13215 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
spec 2746 17 1705
= 357 5359
imp 13256 89
all 13257
imp 13258 89
+ 5364 51
= 112 13260
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 13259 13265
imp 13266 89
* 380 127
s 13268
= 379 13269
imp 13270 89
all 13271
imp 13272 89
* 1 13269
+ 13274 377
= 240 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
imp 959 13282
imp 498 13283
all 13284
all 13285
imp 13286 13192
imp 13287 89
imp 13288 89
imp 13267 13289
imp 13290 89
spec 13252 5 1705
mp 13267 1705 1705
= 400 1222
imp 13294 89
all 13295
imp 13296 89
* 5403 240
s 13298
= 5478 13299
imp 13300 89
all 13301
imp 13302 89
* 1 13299
+ 13304 4720
= 457 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13303 13310
imp 13311 89
imp 6116 13312
imp 13297 13313
* 380 457
s 13315
= 379 13316
imp 13317 89
all 13318
imp 13319 89
* 1 13316
+ 13321 377
= 494 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13320 13327
imp 13328 89
imp 815 13329
imp 5168 13330
all 13331
spec 13332 5 1705
spec 13314 1 13333
= 1920 1022
imp 13335 89
all 13336
imp 13337 89
imp 6355 5449
imp 6628 13339
spec 6839 457 6840
spec 13340 458 13341
mp 498 13342 1705
spec 102 457 1705
mp 13338 13343 13344
mp 4900 13334 13345
mp 959 13346 1705
intro 13347
intro 13348
gen 13349
gen 13350
mp 13286 1705 13351
mp 13191 13352 1705
intro 13353
mp 13288 13293 13354
intro 13355
mp 13291 13292 13356
intro 13357
mp 13254 13255 13358
intro 13359
mp 2748 1705 13360
+ 503 1
* 4904 17
s 13363
= 13362 13364
imp 13365 89
all 13366
imp 13367 89
* 1 13364
+ 13369 502
= 112 13370
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 13368 13375
imp 13376 89
= 239 13364
imp 13378 89
all 13379
imp 13380 89
+ 13369 127
= 112 13382
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 13381 13387
imp 13388 89
* 5096 112
s 13390
= 1046 13391
imp 13392 89
all 13393
imp 13394 89
* 1 13391
+ 13396 240
= 127 13397
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 13395 13402
imp 13403 89
= 7 13391
imp 13405 89
all 13406
imp 13407 89
+ 13396 5
= 127 13409
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
imp 13408 13414
imp 13415 89
imp 13416 3268
imp 13404 13417
* 5149 127
s 13419
= 169 13420
imp 13421 89
all 13422
imp 13423 89
* 1 13420
+ 13425 17
= 240 13426
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 13424 13431
imp 13432 89
= 7 13420
imp 13434 89
all 13435
imp 13436 89
+ 13425 5
= 240 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13437 13443
imp 13444 89
imp 13445 104
imp 13433 13446
all 13447
imp 6116 104
imp 6104 13449
all 13450
all 13451
= 494 329
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 327 13457
imp 13458 89
= 494 341
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
imp 340 13464
imp 13465 89
imp 13466 104
imp 13459 13467
all 13468
all 13469
all 13470
spec 354 17 1705
spec 13471 5 13472
spec 13452 238 13473
spec 13448 112 13474
spec 13418 249 13475
mp 13389 13476 1705
= 1046 241
imp 13478 89
all 13479
imp 13480 89
= 1814 458
imp 13482 89
all 13483
imp 13484 89
* 458 112
s 13486
= 7 13487
imp 13488 89
all 13489
imp 13490 89
* 1 13487
+ 13492 5
= 127 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13491 13498
imp 13499 89
+ 1121 1
= 13501 13391
imp 13502 89
all 13503
imp 13504 89
+ 13396 1120
= 127 13506
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 13505 13511
imp 13512 89
imp 13500 13513
imp 13485 13514
imp 4900 13283
all 13516
spec 13517 127 1705
spec 13515 1 13518
spec 92 238 1705
mp 13481 13519 13520
mp 13191 13521 1705
mp 13377 13477 13522
mp 13171 13361 13523
intro 13524
mp 13174 13208 13525
intro 13526
mp 13207 1705 13527
intro 13528
gen 13529
mp 13193 13200 13530
intro 13531
dne 13532
intro 13533
mp 481 1705 1705
intro 13535
intro 13536
mp 483 1705 13537
intro 13538
dne 13539
mp 481 13534 13540
intro 13541
mp 465 1705 1705
intro 13543
intro 13544
mp 483 1705 13545
intro 13546
dne 13547
mp 465 13542 13548
intro 13549
mp 484 1705 1705
intro 13551
intro 13552
mp 486 1705 13553
intro 13554
dne 13555
mp 484 13550 13556
intro 13557
mp 486 1705 6007
intro 13559
dne 13560
mp 372 13558 13561
intro 13562
mp 487 13563 1705
mp 13177 1705 13564
intro 13565
gen 13566
mp 489 1705 13567
intro 13568
dne 13569
mp 13170 1705 13570
intro 13571
gen 13572
mp 492 1705 13573
intro 13574
dne 13575
intro 13576
gen 13577
gen 13578
mp 539 13169 13579
intro 13580
imp 316 89
all 13582
+ 759 5
= 13584 17
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 340 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
* 193 5
spec 444 13595 1705
spec 13594 17 13596
imp 348 89
all 13598
imp 13599 89
spec 13598 1 1705
= 13584 240
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
imp 340 13606
imp 13607 89
imp 13608 348
* 685 1
+ 13610 5
= 13611 457
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 5127 13616
imp 13617 89
imp 13618 5136
all 13619
= 309 494
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
imp 298 13625
imp 13626 89
= 494 300
imp 13628 89
all 13629
imp 13630 89
imp 13631 89
imp 298 13632
imp 13633 89
imp 13627 13634
all 13635
all 13636
spec 449 112 1705
spec 13637 17 13638
spec 13620 5 13639
spec 13609 1 13640
mp 316 13641 1705
mp 307 13601 13642
intro 13643
mp 13600 1705 13644
intro 13645
gen 13646
mp 13583 13597 13647
intro 13648
dne 13649
gen 13650
gen 13651
gen 13652
mp 456 13581 13653
intro 13654
mp 298 1705 1705
intro 13656
intro 13657
mp 315 1705 13658
intro 13659
dne 13660
mp 298 1705 13661
mp 313 1705 1705
intro 13663
intro 13664
mp 315 1705 13665
intro 13666
dne 13667
spec 331 1 1705
+ 7562 17
= 13670 42
= 759 328
spec 66 294 1705
spec 13672 1 13673
refl 309
law 13675
subst 13671 308 299 13674 13676
= 1 13670
subst 13678 309 127 1705 13676
subst 2807 309 300 13677 13679
mp 301 13669 13680
intro 13681
mp 333 1705 13682
intro 13683
gen 13684
mp 312 13668 13685
intro 13686
dne 13687
mp 304 13662 13688
intro 13689
intro 13690
gen 13691
gen 13692
gen 13693
gen 13694
mp 450 13655 13695
intro 13696
= 279 168
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 278 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 443 13707
all 13708
= 7 168
imp 13710 89
all 13711
imp 13712 89
+ 529 5
= 13714 0
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 13713 13719
imp 13720 89
imp 13721 89
all 13722
imp 13723 89
ind 443
+ 58 0
= 13726 0
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 432 13731
imp 13732 89
spec 13722 0 1705
* 193 0
+ 13735 0
= 13736 0
spec 13728 0 1705
* 6 0
+ 13739 0
= 13740 1
mul0 193
law 13742
add0 13735
law 13744
subst 13741 13735 0 13743 13745
mp 13737 13738 13746
intro 13747
mp 13730 12335 13748
intro 13749
mp 13733 13734 13750
intro 13751
mp 13724 13725 13752
+ 249 5
= 13754 261
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 9805 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
mp 437 1705 1705
intro 13765
intro 13766
mp 439 1705 13767
intro 13768
dne 13769
+ 10902 5
= 13771 238
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 9892 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
= 6 261
imp 13782 89
= 5398 238
imp 13784 89
all 13785
imp 13786 89
+ 249 168
= 13788 261
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
imp 13787 13793
imp 13794 89
spec 13779 6 1705
imp 10733 89
= 5404 5
imp 13798 89
all 13799
imp 13800 89
imp 13797 13801
imp 5449 13802
spec 210 6 1705
spec 13803 261 13804
mp 6788 13805 1705
mp 13783 13806 1705
mp 13787 1705 13807
+ 266 6
= 13809 168
spec 13790 1 1705
+ 246 168
= 13812 1
s 279
+ 246 17
s 13815
= 13816 193
refl 13814
law 13818
subst 13817 279 17 1705 13819
addS 266 5
law 13821
subst 13813 13814 168 13820 13822
mp 13810 13811 13823
intro 13824
mp 13792 13808 13825
intro 13826
mp 13795 13796 13827
intro 13828
mp 13781 1705 13829
intro 13830
+ 249 0
= 13832 261
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 4951 13837
imp 13838 89
spec 13779 0 1705
spec 432 112 1705
mp 4951 1705 13841
* 261 193
+ 13843 0
= 13844 168
spec 13834 193 1705
* 238 6
+ 13847 0
= 13848 1
+ 266 261
+ 246 238
= 13851 1
+ 64 1
+ 64 168
= 13853 13854
= 1 238
subst 12413 6 261 1705 12643
refl 261
law 13858
subst 13856 261 6 13857 13859
+ 58 6
refl 13861
law 13862
subst 13855 6 261 13860 13863
subst 13852 13809 168 13823 13864
mulS 261 1
law 13866
add0 13843
law 13868
subst 13849 13843 13850 13867 13869
subst 13849 13850 168 13865 13870
mp 13845 13846 13871
intro 13872
mp 13836 13842 13873
intro 13874
mp 13839 13840 13875
intro 13876
mp 13781 1705 13877
intro 13878
mp 13783 13831 13879
intro 13880
dne 13881
mp 13781 1705 13882
intro 13883
gen 13884
mp 436 13770 13885
intro 13886
dne 13887
intro 13888
mp 278 1705 1705
intro 13890
intro 13891
mp 439 1705 13892
intro 13893
dne 13894
mp 278 13889 13895
mp 13764 1705 13896
intro 13897
gen 13898
mp 442 1705 13899
intro 13900
dne 13901
intro 13902
gen 13903
mp 13709 13753 13904
gen 13905
mp 445 13697 13906
intro 13907
imp 97 432
spec 175 0 1705
spec 13909 1 13910
mp 97 13911 9787
gen 13912
mp 433 13908 13913
intro 13914
= 5 51
= 17 51
= 239 5359
imp 13918 89
all 13919
imp 13920 89
+ 5364 127
= 112 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13921 13927
imp 13928 89
= 112 1
imp 5372 13930
imp 13929 13931
= 169 5321
imp 13933 89
all 13934
imp 13935 89
+ 5326 17
= 127 13937
imp 13938 89
all 13939
imp 13940 89
imp 13941 89
imp 13936 13942
imp 13943 89
= 7 5321
imp 13945 89
all 13946
imp 13947 89
+ 5326 5
= 127 13949
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
imp 13948 13954
imp 13955 89
imp 13956 104
imp 13944 13957
all 13958
= 457 329
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 327 13964
imp 13965 89
= 457 341
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
imp 340 13971
imp 13972 89
imp 13973 104
imp 13966 13974
all 13975
all 13976
all 13977
spec 354 5 1705
spec 13978 1 13979
spec 352 0 13980
spec 13959 17 13981
spec 13932 51 13982
mp 412 13983 1705
mp 372 13984 1705
intro 13985
mp 412 1705 1705
intro 13987
intro 13988
mp 414 1705 13989
intro 13990
dne 13991
mp 412 13986 13992
intro 13993
mp 399 1705 1705
intro 13995
intro 13996
mp 414 1705 13997
intro 13998
dne 13999
mp 399 13994 14000
intro 14001
mp 415 1705 1705
intro 14003
intro 14004
mp 417 1705 14005
intro 14006
dne 14007
mp 415 14002 14008
intro 14009
mp 417 1705 6007
intro 14011
dne 14012
mp 372 14010 14013
intro 14014
mp 418 14015 1705
mp 13917 1705 14016
intro 14017
gen 14018
mp 420 1705 14019
intro 14020
dne 14021
mp 13916 1705 14022
intro 14023
gen 14024
mp 423 1705 14025
intro 14026
dne 14027
intro 14028
gen 14029
mp 427 13915 14030
intro 14031
+ 759 17
= 14033 240
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 327 14038
imp 14039 89
+ 7726 112
= 14041 457
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 7543 14046
imp 14047 89
= 7 6896
imp 14049 89
all 14050
imp 14051 89
+ 7726 5
= 14053 457
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 14052 14058
imp 14059 89
imp 14060 1704
imp 14048 14061
+ 7738 17
= 14063 494
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 6935 14068
imp 14069 89
= 7 6931
imp 14071 89
all 14072
imp 14073 89
+ 7738 5
= 14075 494
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14074 14080
imp 14081 89
imp 14082 104
imp 14070 14083
all 14084
= 267 902
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 265 14090
imp 14091 89
= 279 902
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 278 14097
imp 14098 89
imp 14099 104
imp 14092 14100
all 14101
all 14102
spec 291 127 1705
spec 14103 293 14104
spec 14085 5 14105
spec 14062 1 14106
+ 6901 5
= 457 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14052 14113
imp 14114 89
imp 14115 14060
+ 7760 5
= 14117 494
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 806 14122
imp 14123 89
imp 815 14124
all 14125
= 902 300
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 298 14131
imp 14132 89
= 309 902
imp 14134 89
all 14135
imp 14136 89
imp 14137 89
imp 298 14138
imp 14139 89
imp 14133 14140
all 14141
all 14142
spec 320 127 1705
spec 14143 112 14144
spec 14126 17 14145
spec 14116 5 14146
mp 336 14147 1705
mp 14040 14107 14148
spec 14116 1 14146
mp 348 14150 1705
mp 13608 14149 14151
intro 14152
intro 14153
gen 14154
gen 14155
gen 14156
gen 14157
gen 14158
mp 355 14032 14159
intro 14160
mp 306 1705 13658
intro 14162
dne 14163
mp 298 1705 14164
spec 14035 1 1705
= 13670 1
subst 14167 300 127 7480 13677
mp 310 14166 14168
intro 14169
mp 14037 1705 14170
intro 14171
gen 14172
mp 303 7473 14173
intro 14174
dne 14175
mp 313 14165 14176
intro 14177
intro 14178
gen 14179
gen 14180
gen 14181
gen 14182
mp 321 14161 14183
intro 14184
imp 251 89
all 14186
= 247 13815
= 4749 6581
imp 14189 3200
spec 4758 17 4759
spec 14190 246 14191
+ 11369 127
= 14193 1
+ 10902 112
+ 11369 112
= 14195 14196
imp 627 1704
imp 121 14198
spec 214 5 1705
spec 14199 1 14200
= 400 241
imp 14202 89
all 14203
imp 14204 89
= 239 458
imp 14206 89
all 14207
imp 14208 89
+ 502 112
= 14210 457
+ 10902 127
= 14212 457
imp 14213 204
imp 14211 14214
imp 14209 14215
= 1046 1022
imp 14217 89
all 14218
imp 14219 89
+ 1120 127
= 14221 494
* 458 1
+ 14223 240
= 14224 494
imp 14225 204
imp 14222 14226
imp 14220 14227
all 14228
= 1814 1222
imp 14230 89
all 14231
imp 14232 89
+ 1622 240
= 14234 902
* 1022 1
+ 14236 17
= 14237 902
imp 14238 204
imp 14235 14239
imp 14233 14240
all 14241
all 14242
= 239 1187
imp 14244 89
all 14245
imp 14246 89
+ 1223 112
= 14248 935
* 1222 1
+ 14250 17
= 14251 935
imp 14252 204
imp 14249 14253
imp 14247 14254
all 14255
all 14256
all 14257
= 247 1036
= 250 1036
imp 14260 204
imp 14259 14261
imp 245 14262
all 14263
all 14264
all 14265
all 14266
spec 259 240 1705
spec 14267 127 14268
spec 14258 17 14269
spec 14243 112 14270
spec 14229 1 14271
spec 14216 5 14272
mp 14205 14273 1705
mp 251 14274 1705
mp 248 14275 1705
mp 108 14201 14276
= 1046 458
imp 14278 89
all 14279
imp 14280 89
= 14193 457
= 14195 457
imp 14283 627
imp 14282 14284
imp 14281 14285
= 1814 1022
imp 14287 89
all 14288
imp 14289 89
+ 1120 240
= 14291 494
+ 14223 127
= 14293 494
imp 14294 204
imp 14292 14295
imp 14290 14296
all 14297
= 1023 1222
imp 14299 89
all 14300
imp 14301 89
+ 1622 457
= 14303 902
imp 14304 14239
imp 14302 14305
all 14306
all 14307
spec 14258 112 14269
spec 14308 17 14309
spec 14298 5 14310
spec 14286 1 14311
mp 245 14312 1705
mp 248 14313 1705
mp 251 14314 1705
mp 204 14277 14315
subst 2810 5 1 14316 2870
subst 2874 1 5 14317 3120
refl 13815
law 14319
subst 14197 5 1 14318 14320
= 1 14210
refl 250
law 14323
subst 14322 250 240 1705 14324
subst 4595 250 13815 14321 14325
subst 14194 240 13815 14326 1705
mp 14188 14192 14327
mp 3199 1705 14328
intro 14329
gen 14330
mp 14187 1705 14331
intro 14332
dne 14333
mp 37 1705 14334
intro 14335
gen 14336
mp 270 1705 14337
intro 14338
dne 14339
intro 14340
mp 283 1705 1705
intro 14342
intro 14343
mp 285 1705 14344
intro 14345
dne 14346
mp 283 14341 14347
intro 14348
mp 285 1705 13892
intro 14350
dne 14351
mp 278 14349 14352
intro 14353
mp 286 14354 1705
intro 14355
mp 271 1705 1705
intro 14357
intro 14358
mp 273 1705 14359
intro 14360
dne 14361
mp 271 14356 14362
intro 14363
mp 265 1705 1705
intro 14365
intro 14366
mp 273 1705 14367
intro 14368
dne 14369
mp 265 14364 14370
intro 14371
mp 274 14372 1705
intro 14373
intro 14374
gen 14375
gen 14376
gen 14377
gen 14378
mp 292 14185 14379
intro 14380
s 14193
+ 14382 1
= 14383 14193
imp 14384 89
all 14385
imp 14386 89
spec 181 247 1705
+ 14210 1
= 14389 14193
imp 14390 89
all 14391
imp 14392 89
= 14383 14210
imp 14394 89
all 14395
imp 14396 89
+ 13486 240
s 14398
+ 14399 1
* 458 17
+ 14401 127
= 14400 14402
imp 14403 89
all 14404
imp 14405 89
+ 14402 1
= 14407 5
imp 14408 89
all 14409
imp 14410 89
= 14400 5
imp 14412 89
all 14413
imp 14414 89
imp 14411 14415
imp 14406 14416
* 1022 127
+ 14418 457
s 14419
+ 14420 1
= 14421 17
imp 14422 89
all 14423
imp 14424 89
= 14421 5
imp 14426 89
all 14427
imp 14428 89
imp 108 14429
imp 14425 14430
all 14431
s 247
spec 125 14433 1705
spec 14432 250 14434
spec 14417 247 14435
+ 11369 241
+ 14437 1
= 14438 14210
imp 14439 89
all 14440
imp 14441 89
= 14383 14437
imp 14443 89
all 14444
imp 14445 89
+ 13486 458
= 14400 14447
imp 14448 89
all 14449
imp 14450 89
+ 14447 1
= 14452 5
imp 14453 89
all 14454
imp 14455 89
imp 14456 14415
imp 14451 14457
spec 14432 13851 14434
spec 14458 250 14459
+ 11369 238
+ 14461 1
= 14462 14437
imp 14463 89
all 14464
imp 14465 89
= 14383 14461
imp 14467 89
all 14468
imp 14469 89
+ 13486 241
= 14400 14471
imp 14472 89
all 14473
imp 14474 89
+ 14471 1
= 14476 5
imp 14477 89
all 14478
imp 14479 89
imp 14480 14415
imp 14475 14481
+ 246 261
spec 14432 14483 14434
spec 14482 13851 14484
= 14433 14483
= 14382 1
imp 14487 14415
spec 110 14433 1705
spec 14488 14483 14489
= 1 14461
addS 246 112
law 14492
refl 14483
law 14494
subst 14491 14483 14433 14493 14495
mp 14486 14490 14496
mp 14470 14485 14497
+ 11369 1
= 14499 11369
imp 14500 89
all 14501
imp 14502 89
+ 13486 1
= 14504 13486
imp 14505 89
all 14506
imp 14507 89
+ 13486 5
= 14476 14509
imp 14510 89
all 14511
imp 14512 89
imp 3186 14513
imp 14508 14514
+ 14418 1
= 14516 14418
imp 14517 89
all 14518
imp 14519 89
+ 14418 17
+ 14521 1
+ 14418 5
= 14522 14523
imp 14524 89
all 14525
imp 14526 89
imp 108 14527
imp 14520 14528
all 14529
+ 5869 1
= 14531 112
imp 14532 89
all 14533
imp 14534 89
+ 5869 17
+ 14536 1
= 14537 135
imp 14538 89
all 14539
imp 14540 89
imp 108 14541
imp 14535 14542
all 14543
all 14544
spec 144 246 1705
spec 14545 246 14546
spec 14530 261 14547
spec 14515 238 14548
spec 92 246 1705
mp 14503 14549 14550
mp 245 14551 1705
mp 14466 14498 14552
mp 14446 14460 14553
+ 502 1
= 14555 14210
imp 14556 89
all 14557
imp 14558 89
= 14438 502
imp 14560 89
all 14561
imp 14562 89
= 14452 14401
imp 14564 89
all 14565
imp 14566 89
+ 14401 1
= 14568 5
imp 14569 89
all 14570
imp 14571 89
imp 14572 14456
imp 14567 14573
+ 14418 1022
+ 14575 1
= 14576 17
imp 14577 89
all 14578
imp 14579 89
= 14576 5
imp 14581 89
all 14582
imp 14583 89
imp 108 14584
imp 14580 14585
all 14586
spec 125 13851 1705
spec 14587 249 14588
spec 14574 250 14589
* 241 168
+ 14591 1
= 14592 502
imp 14593 89
all 14594
imp 14595 89
= 14438 14591
imp 14597 89
all 14598
imp 14599 89
* 458 261
= 14452 14601
imp 14602 89
all 14603
imp 14604 89
+ 14601 1
= 14606 5
imp 14607 89
all 14608
imp 14609 89
imp 14610 14456
imp 14605 14611
spec 14587 13847 14588
spec 14612 249 14613
= 13851 13847
= 14437 1
imp 14616 14456
spec 110 13851 1705
spec 14617 13847 14618
= 1 14591
mulS 238 5
law 14621
refl 13847
law 14623
subst 14620 13847 13851 14622 14624
mp 14615 14619 14625
mp 14600 14614 14626
= 14606 1120
imp 14628 89
all 14629
imp 14630 89
imp 5449 14631
imp 13485 14632
= 1023 1022
imp 14634 89
all 14635
imp 14636 89
* 1022 17
+ 14638 1
= 14639 1622
imp 14640 89
all 14641
imp 14642 89
imp 108 14643
imp 14637 14644
all 14645
= 1992 112
imp 14647 89
all 14648
imp 14649 89
* 1222 17
+ 14651 1
= 14652 148
imp 14653 89
all 14654
imp 14655 89
imp 108 14656
imp 14650 14657
all 14658
all 14659
spec 157 238 1705
spec 14660 238 14661
spec 14646 6 14662
spec 14633 1 14663
mp 13481 14664 13520
mp 186 14665 1705
mp 14596 14627 14666
mp 14563 14590 14667
= 250 250
spec 14557 17 1705
mp 14669 14670 14324
intro 14671
mp 14559 14668 14672
mp 14442 14554 14673
mp 14397 14436 14674
= 250 247
= 14210 1
imp 14677 14411
spec 110 250 1705
spec 14678 247 14679
= 1 14193
refl 247
law 14682
subst 14681 247 240 1705 14683
subst 14677 240 247 14684 1705
mp 14676 14680 14685
mp 14393 14675 14686
mp 14387 14388 14687
intro 14688
mp 186 14689 12935
intro 14690
dne 14691
intro 14692
intro 14693
intro 14694
gen 14695
gen 14696
gen 14697
gen 14698
gen 14699
gen 14700
mp 260 14381 14701
intro 14702
imp 2874 89
spec 209 5 10014
imp 635 627
spec 206 5 1705
spec 14706 1 14707
mp 200 14708 1705
mp 204 14705 14709
spec 12543 1 12544
subst 2874 1 5 1705 3120
mp 104 14711 14712
mp 108 1705 14713
intro 14714
mp 14704 14710 14715
intro 14716
gen 14717
gen 14718
mp 237 14703 14719
intro 14720
imp 117 89
= 221 220
* 112 193
= 220 14724
= 17 112
imp 14725 14726
imp 1311 14727
= 14724 221
= 112 5
imp 14729 14730
imp 7625 14731
all 14732
spec 226 5 1705
spec 14733 17 14734
spec 14728 1 14735
imp 12370 672
spec 206 17 1705
spec 14737 5 14738
mp 14722 14739 1705
mp 683 14736 14740
* 112 6
= 1 14742
refl 220
law 14744
subst 14743 220 221 1705 14745
mp 14723 14741 14746
subst 2810 5 17 14747 2870
mp 37 1705 14748
intro 14749
= 14724 220
imp 14751 3199
imp 132 14752
* 127 193
= 14754 221
= 127 5
imp 14755 14756
imp 6571 14757
all 14758
spec 226 17 1705
spec 14759 5 14760
spec 14753 1 14761
mp 117 14762 1705
mp 222 14763 1705
mp 37 1705 14764
intro 14765
mp 14722 14750 14766
intro 14767
dne 14768
intro 14769
gen 14770
gen 14771
gen 14772
mp 230 14721 14773
intro 14774
= 11963 0
= 127 128
= 1 2365
refl 2308
law 14779
subst 14778 2308 112 9165 14780
subst 14777 0 1 12281 14781
subst 3268 113 17 1705 14782
intro 14783
= 13853 0
= 8825 0
imp 14786 191
spec 218 64 1705
spec 14787 1 14788
+ 3277 5
= 14790 1
= 1 12379
mulS 1 5
law 14793
refl 11963
law 14795
subst 14792 11963 13853 14794 14796
subst 14791 11963 0 1705 14797
mp 14785 14789 14798
mp 191 14784 14799
intro 14800
+ 14742 11963
+ 14742 0
= 14802 14803
+ 1 12379
= 14805 10767
= 12379 0
imp 14806 14807
+ 1 12384
= 14809 13
= 12384 5
imp 14810 14811
all 14812
spec 46 11963 1705
spec 14813 0 14814
spec 14808 14742 14815
* 127 168
+ 14817 12379
= 14818 1
* 113 6
* 6398 168
= 14821 1
* 17 6
* 112 168
= 14824 1
+ 14817 0
= 1 14826
add0 14742
law 14828
refl 14803
law 14830
subst 14827 14803 14742 14829 14831
= 1 14817
refl 14742
law 14834
subst 14833 14742 14823 1705 14835
subst 14825 14742 14803 14832 14836
* 1 168
= 14821 14838
refl 14820
law 14840
subst 14839 113 17 1705 14841
subst 14822 14823 14803 14837 14842
+ 8784 112
+ 64 14844
+ 1 14845
= 1 14821
* 6581 8319
+ 5 127
* 14849 10718
= 14850 1
+ 1 64
+ 14852 14844
+ 10995 1
+ 5 8825
= 14854 14855
spec 22 64 8102
spec 14856 14844 14857
* 1 8319
* 112 8319
+ 14859 14860
* 5 10718
* 127 10718
+ 14862 14863
= 14864 1
+ 14852 14860
+ 10995 14863
= 14867 14854
= 14863 1
+ 112 8784
spec 8555 8784 8556
+ 8996 148
* 127 51
+ 14873 146
= 14874 1
+ 112 148
+ 127 146
= 14877 128
refl 14876
law 14879
subst 14878 148 8784 9538 14880
= 14874 11305
spec 53 112 1705
refl 14872
law 14884
subst 14882 8996 112 14883 14885
subst 14875 14876 14870 14881 14886
* 127 428
+ 14873 2872
= 14888 14889
spec 11073 51 11074
spec 14890 5 14891
subst 14869 14872 14870 14887 14892
subst 14869 14870 14844 14871 14893
refl 14866
law 14895
subst 14868 14860 14844 14894 14896
+ 1 14863
= 14864 14898
= 14862 1
+ 52 64
+ 2521 3277
+ 1 3277
= 14902 14903
refl 14901
law 14905
subst 14904 52 1 1706 14906
spec 8220 5 8221
subst 14900 14901 14852 14907 14908
refl 14861
law 14910
subst 14899 14859 14852 14909 14911
subst 14865 14866 14853 14897 14912
* 14849 1
+ 59 2872
= 14914 14915
spec 79 112 8231
spec 14916 8319 14917
subst 14851 14861 14853 14913 14918
subst 14851 14853 14846 14858 14919
* 6581 6
* 14849 168
= 14922 14914
refl 14921
law 14924
subst 14923 6 8319 10751 14925
spec 8555 1 8556
subst 14839 113 6581 14927 14841
subst 14822 14921 14848 14926 14928
subst 14822 14848 14846 14920 14929
subst 14847 14820 14846 14930 14841
+ 14844 14852
+ 8807 127
+ 14933 10995
= 14934 1
+ 64 112
+ 1 14936
+ 8784 14937
+ 3277 127
+ 5 14939
+ 8807 14940
= 14941 1
+ 8784 14936
+ 1 14943
+ 8807 14939
+ 5 14945
= 14946 8
+ 8807 8825
+ 3277 10169
= 14948 14949
spec 11197 64 11198
spec 14950 112 14951
refl 14944
law 14953
subst 14947 14943 14845 14952 14954
spec 11197 1 11198
spec 10171 14936 14956
subst 14942 14944 14846 14955 14957
+ 112 14852
+ 8784 14959
+ 127 10995
+ 8807 14961
= 14962 10169
= 14961 1
+ 112 64
+ 1 14965
+ 127 3277
+ 5 14967
= 14968 8
spec 8555 64 8556
refl 14966
law 14971
subst 14969 14965 14936 14970 14972
spec 8577 64 8578
subst 14964 14966 14937 14973 14974
refl 14960
law 14976
subst 14963 14959 14937 14975 14977
+ 14933 1
+ 8807 128
= 14979 14980
+ 8922 5
+ 14982 1
= 14983 11193
all 14984
spec 23 8784 1705
spec 14985 112 14986
spec 14981 14852 14987
subst 14935 14960 14938 14978 14988
subst 14935 14938 14846 14958 14989
+ 14844 11963
+ 14933 12379
= 14992 14979
= 12379 1
= 12379 59
subst 14995 6 8319 10751 14796
subst 14994 14859 14852 14909 14996
refl 14991
law 14998
subst 14993 11963 14852 14997 14999
= 14818 14805
= 14817 1
= 14817 2872
subst 15003 6 8319 10751 14835
subst 15002 14860 14844 14894 15004
refl 14802
law 15006
subst 15001 14742 14844 15005 15007
subst 14819 14991 14932 15000 15008
subst 14819 14932 14846 14990 15009
subst 14819 14846 14820 14931 15010
subst 14819 14820 14803 14843 15011
mp 14804 14816 15012
mp 14776 14801 15013
mp 3199 1705 15014
intro 15015
gen 15016
mp 116 1705 15017
intro 15018
dne 15019
intro 15020
intro 15021
gen 15022
gen 15023
gen 15024
mp 227 14775 15025
intro 15026
+ 5 193
= 15028 0
= 193 0
imp 15029 15030
imp 217 15031
all 15032
= 10767 0
= 0 0
imp 15034 15035
ind 217
refl 0
law 15038
intro 15039
mp 15036 15037 15040
= 9 0
nz 8
law 15043
s 18
= 15045 1
+ 17 6
= 1 15047
addS 5 1
law 15049
refl 15028
law 15051
subst 15048 15028 9 15050 15052
subst 15046 15028 0 1705 15053
mp 15042 15044 15054
intro 15055
dne 15056
intro 15057
intro 15058
gen 15059
mp 15033 15041 15060
gen 15061
mp 219 15027 15062
intro 15063
spec 6839 1 6840
spec 9781 5 15065
spec 5690 1 5691
mp 108 15067 1705
mp 187 15068 1705
mp 186 15066 15069
mp 204 15070 1705
mp 2241 6822 15071
intro 15072
dne 15073
intro 15074
intro 15075
gen 15076
gen 15077
mp 215 15064 15078
intro 15079
mp 192 12278 1705
spec 1303 1 1705
+ 238 5
= 15083 1
= 1 133
refl 135
law 15086
subst 15085 135 17 1705 15087
subst 7975 17 135 15088 7982
= 15083 128
+ 51 6581
+ 112 193
+ 127 6
= 1 15093
= 15093 1
+ 112 428
+ 127 8319
= 15097 1
+ 51 113
+ 51 6398
= 15100 428
refl 15099
law 15102
subst 15101 113 6581 14927 15103
+ 127 428
+ 51 128
= 15105 15106
spec 8567 51 8568
spec 15107 1 15108
subst 15098 15099 15091 15104 15109
= 15093 128
refl 15092
law 15112
subst 15111 193 428 10781 15113
subst 15095 15096 15091 15110 15114
subst 15094 15092 15091 15115 15113
+ 8951 1
+ 8300 5
= 15118 1
+ 8300 1
= 15120 15106
spec 10184 112 10185
spec 15121 1 15122
subst 15119 15099 15091 15104 15123
= 15083 13
refl 400
law 15126
subst 15125 261 8951 9175 15127
subst 15084 15117 15091 15124 15128
subst 15084 15091 15092 15116 15129
subst 15090 193 5 11517 15130
subst 15084 135 17 15089 15131
mp 1264 15082 15132
intro 15133
mp 1305 1705 15134
intro 15135
gen 15136
mp 196 15081 15137
intro 15138
dne 15139
mp 1267 1705 15140
intro 15141
= 112 113
= 1 2308
refl 2300
law 15145
subst 15144 2300 17 11143 15146
subst 15143 0 1 12281 15147
subst 13930 25 5 1705 15148
mp 37 1705 15149
intro 15150
dne 15151
mp 1267 1705 15152
intro 15153
mp 192 15142 15154
intro 15155
dne 15156
mp 1267 1705 15157
intro 15158
gen 15159
mp 107 1705 15160
intro 15161
dne 15162
intro 15163
intro 15164
gen 15165
gen 15166
mp 211 15080 15167
intro 15168
= 8 168
imp 15170 89
all 15171
imp 15172 89
imp 569 15173
all 15174
imp 206 15175
all 15176
imp 97 89
imp 15178 12308
all 15179
ind 206
mp 97 1705 9787
intro 15182
dne 15183
intro 15184
gen 15185
mp 15180 15181 15186
= 25 261
imp 15188 89
all 15189
imp 15190 89
spec 175 1 1705
spec 174 17 15192
spec 14737 1 1705
= 239 6
imp 15195 89
all 15196
imp 15197 89
imp 848 15198
spec 175 17 1705
spec 15199 1 15200
mp 121 15201 1705
subst 6836 193 5 11517 15202
mp 1267 1705 15203
intro 15204
mp 635 15194 15205
mp 627 15193 15206
subst 12366 193 5 11517 15207
mp 15191 1705 15208
intro 15209
gen 15210
mp 196 15081 15211
intro 15212
dne 15213
mp 15173 1705 15214
intro 15215
spec 97 6 1705
subst 12292 0 1 12281 15217
mp 15173 1705 15218
intro 15219
mp 192 15216 15220
intro 15221
dne 15222
intro 15223
gen 15224
intro 15225
gen 15226
mp 15177 15187 15227
mp 207 15169 15228
intro 15229
imp 15030 89
= 6 193
imp 15232 89
all 15233
imp 15234 89
imp 15231 15235
imp 198 15236
all 15237
imp 15035 89
= 0 193
imp 15240 89
all 15241
imp 15242 89
imp 15239 15243
ind 198
mp 15035 1705 15039
intro 15246
dne 15247
intro 15248
mp 15244 15245 15249
= 193 193
spec 15233 1 1705
refl 193
law 15253
mp 15251 15252 15254
intro 15255
intro 15256
intro 15257
gen 15258
mp 15238 15250 15259
mp 199 15230 15260
intro 15261
mp 186 15066 1705
spec 110 1 1705
spec 109 5 15264
subst 2810 5 1 1705 2870
mp 2874 15265 15266
mp 204 15263 15267
mp 2241 6822 15268
intro 15269
intro 15270
gen 15271
gen 15272
mp 190 15262 15273
intro 15274
nz 1
law 15276
= 15028 2298
+ 1 6
= 15279 10767
= 6 0
imp 15280 15281
+ 1 168
= 15283 13
= 168 5
imp 15284 15285
all 15286
spec 46 193 1705
spec 15287 0 15288
spec 15282 5 15289
= 15047 1
= 1 2300
refl 2298
law 15293
subst 15292 2298 5 2516 15294
subst 10717 5 2298 15295 1705
+ 17 8319
= 15297 1
+ 17 428
= 15299 10727
spec 8408 51 8409
spec 15300 1 15301
subst 15298 9639 10714 10725 15302
= 15047 25
subst 15304 193 428 10781 15052
subst 15291 9638 10714 15303 15305
subst 15291 10714 7 10756 15306
subst 15291 7 2298 15296 15307
mp 15278 15290 15308
mp 15030 15277 15309
mp 89 1705 15310
intro 15311
gen 15312
mp 179 1705 15313
intro 15314
dne 15315
intro 15316
gen 15317
mp 182 15275 15318
intro 15319
spec 12653 1 1705
+ 261 5
= 15322 193
= 1 135
refl 25
law 15325
subst 15324 25 5 1705 15326
subst 2810 5 25 15327 2870
= 15322 1
+ 51 42
s 25
s 135
= 1 15332
= 15332 1
+ 42 51
+ 5 112
+ 15336 51
= 15337 1
+ 1 10718
spec 9640 17 9642
+ 1 10736
+ 5 9158
= 15342 8
refl 15341
law 15344
subst 15343 10736 10718 11138 15345
+ 15336 1
= 15347 8406
spec 22 17 8102
spec 15348 51 15349
subst 15338 15341 15339 15346 15350
subst 15338 15339 15330 15340 15351
s 42
= 1 15337
+ 42 0
s 15355
+ 15336 0
s 15357
= 15358 193
add0 42
law 15360
refl 15356
law 15362
subst 15359 15355 42 15361 15363
addS 42 0
law 15365
subst 15338 15356 15353 15364 15366
refl 15335
law 15368
subst 15354 15335 15353 15367 15369
= 15332 193
spec 6582 1 6583
refl 15331
law 15373
subst 15371 25 42 15372 15374
subst 15334 15353 15335 15370 15375
subst 15334 15335 15330 15352 15376
subst 15333 15331 15330 15377 15374
+ 8951 5
= 15379 1
+ 51 135
= 15381 428
refl 10727
law 15383
subst 15382 25 42 15372 15384
= 15117 15099
spec 10184 17 10185
spec 15386 1 15387
subst 15380 10727 15330 15385 15388
= 15322 13
refl 169
law 15391
subst 15390 168 10718 11153 15392
subst 15329 10726 15330 15389 15393
subst 15329 15330 15331 15378 15394
subst 15323 25 5 15328 15395
mp 170 15321 15396
intro 15397
mp 12655 1705 15398
intro 15399
gen 15400
mp 107 1705 15401
intro 15402
dne 15403
intro 15404
gen 15405
gen 15406
mp 176 15320 15407
intro 15408
spec 130 1 1705
+ 113 5
= 15411 18
= 8874 113
= 6398 112
imp 15413 15414
= 6272 8
= 6271 5
imp 15416 15417
all 15418
spec 40 113 1705
spec 15419 17 15420
spec 15415 5 15421
+ 6398 17
= 15423 1
+ 1 15336
+ 133 5
= 1 15426
= 15426 1
+ 17 127
+ 15429 5
= 15430 1
+ 5 6581
spec 32 112 8424
+ 17 6398
= 15434 25
refl 8406
law 15436
subst 15435 113 6581 14927 15437
+ 15429 1
+ 17 128
= 15439 15440
spec 8060 112 8061
spec 15441 1 15442
subst 15431 8406 15432 15438 15443
subst 15431 15432 15425 15433 15444
= 15426 13
spec 8555 5 8556
refl 159
law 15448
subst 15446 135 15336 15447 15449
subst 15428 15347 15425 15445 15450
subst 15427 159 15425 15451 15449
+ 6581 5
+ 14849 17
= 15454 1
+ 1 135
+ 5 133
= 15457 8
refl 15456
law 15459
subst 15458 135 15336 15447 15460
+ 14849 1
= 15462 8576
spec 22 112 8102
spec 15463 5 15464
subst 15455 15456 15425 15461 15465
= 15423 42
refl 15411
law 15468
subst 15467 113 6581 14927 15469
subst 15424 15453 15425 15466 15470
subst 15424 15425 159 15452 15471
subst 15424 159 18 1705 15472
mp 15412 15422 15473
mp 114 15410 15474
intro 15475
mp 132 1705 15476
intro 15477
gen 15478
mp 162 1705 15479
intro 15480
dne 15481
intro 15482
gen 15483
gen 15484
gen 15485
mp 167 15409 15486
intro 15487
* 240 112
+ 15489 1
= 15490 146
imp 15491 89
all 15492
imp 15493 89
* 457 127
+ 15495 1
= 15496 15489
imp 15497 89
all 15498
imp 15499 89
+ 8784 2872
+ 15489 15501
= 15502 146
spec 15498 15501 1705
+ 8807 64
+ 15495 15505
= 15506 3311
= 1 7948
refl 764
law 15509
subst 15508 764 127 1705 15510
subst 4611 127 764 15511 4774
* 7948 5
+ 8807 15513
+ 15495 15514
* 7948 1
= 15515 15516
= 1 6398
refl 113
law 15519
subst 15518 113 17 1705 15520
subst 7975 17 113 15521 7982
= 15515 1
+ 8784 8922
+ 4543 15524
+ 64 15525
* 764 113
* 7948 6398
= 1 15528
= 15528 1
+ 5 240
* 15531 6581
+ 17 457
* 15533 14849
= 15534 1
+ 64 8784
+ 4543 8922
+ 15536 15537
+ 3277 8807
* 127 457
+ 4267 15540
+ 15539 15541
= 15542 1
+ 8784 15537
+ 64 15544
+ 8807 15541
+ 3277 15546
= 15547 8825
+ 8807 8030
+ 4267 10169
= 15549 15550
spec 11197 4543 11198
spec 15551 8922 15552
refl 15545
law 15554
subst 15548 15544 15525 15553 15555
+ 15539 1
= 15557 14949
spec 8942 8784 8943
spec 15558 15537 15559
subst 15543 15545 15526 15556 15560
* 5 6581
* 240 6581
+ 15562 15563
* 17 14849
* 457 14849
+ 15565 15566
= 15567 1
+ 15536 15563
+ 15539 15566
= 15570 15557
= 15566 1
+ 8316 15489
+ 4275 15495
= 15574 1
+ 4543 15489
+ 4267 15495
= 15577 8030
spec 3288 112 3289
refl 15576
law 15580
subst 15578 15489 8922 15579 15581
+ 1 15495
= 15574 15583
refl 15573
law 15585
subst 15584 8316 4543 8640 15586
subst 15575 15576 15537 15582 15587
* 457 8
+ 4275 3260
= 15589 15590
* 494 8
+ 3321 3259
= 15592 15593
all 15594
spec 74 240 1705
spec 15595 1 15596
spec 15591 112 15597
subst 15572 15573 15537 15588 15598
refl 15569
law 15600
subst 15571 15563 15537 15599 15601
+ 1 15566
= 15567 15603
= 15565 1
+ 59 8784
+ 69 8807
= 15607 11017
refl 15606
law 15609
subst 15608 59 64 10229 15610
spec 8169 1 8170
spec 72 112 15612
subst 15605 15606 15536 15611 15613
refl 15564
law 15615
subst 15604 15562 15536 15614 15616
subst 15568 15569 15538 15602 15617
* 15533 1
+ 70 3260
= 15619 15620
* 135 1
+ 601 59
= 15622 15623
all 15624
spec 80 5 1705
spec 15625 240 15626
spec 15621 6581 15627
subst 15535 15564 15538 15618 15628
subst 15535 15538 15526 15561 15629
* 15531 113
* 15533 6398
= 15632 15619
refl 15631
law 15634
subst 15633 113 6581 14927 15635
* 1 6398
= 15528 15637
spec 8262 5 8263
refl 15527
law 15640
subst 15638 764 15531 15639 15641
subst 15530 15631 15532 15636 15642
subst 15530 15532 15526 15630 15643
subst 15529 15527 15526 15644 15641
+ 4543 8784
+ 64 15646
+ 8922 15647
+ 4267 8807
+ 3277 15649
+ 15540 15650
= 15651 1
+ 8922 15646
+ 64 15653
+ 15540 15649
+ 3277 15655
= 15656 8825
= 15655 1
+ 8922 8784
+ 4543 15659
+ 15540 8807
+ 4267 15661
= 15662 8030
+ 15540 1
+ 1 15540
= 15664 15665
spec 15 8922 1705
spec 15666 8784 15667
refl 15660
law 15669
subst 15663 15659 15524 15668 15670
+ 15540 8030
+ 4267 15664
= 15672 15673
* 240 494
+ 15675 8
+ 15675 1
+ 5 15677
= 15676 15678
all 15679
spec 34 8922 1705
spec 15680 4543 15681
spec 15674 8784 15682
subst 15658 15660 15525 15671 15683
refl 15654
law 15685
subst 15657 15653 15525 15684 15686
+ 15540 8825
+ 3277 15664
= 15688 15689
spec 15680 64 15681
spec 15690 15646 15691
subst 15652 15654 15526 15687 15692
* 764 1
+ 8784 15694
+ 8922 15695
+ 15540 15514
= 15697 15664
= 15514 1
+ 64 4543
+ 8784 15700
+ 3277 4267
+ 8807 15702
= 15703 1
+ 8784 4543
+ 64 15705
+ 8807 4267
+ 3277 15707
= 15708 8825
spec 11018 4543 11019
refl 15706
law 15711
subst 15709 15705 15646 15710 15712
spec 14950 4543 14951
subst 15704 15706 15647 15713 15714
= 15514 10169
= 15513 1
* 15531 1
* 15533 5
= 15719 1
+ 59 8316
+ 69 4275
= 15722 1
+ 64 8316
+ 3277 4275
= 15725 8825
refl 15724
law 15727
subst 15726 8316 4543 8640 15728
= 15722 8644
refl 15721
law 15731
subst 15730 59 64 10229 15732
subst 15723 15724 15700 15729 15733
spec 15621 1 15627
subst 15720 15721 15700 15734 15735
= 15513 64
refl 15694
law 15738
subst 15737 764 15531 15639 15739
subst 15717 15718 15700 15736 15740
refl 15695
law 15742
subst 15716 15694 15700 15741 15743
subst 15699 15701 15647 15715 15744
refl 15696
law 15746
subst 15698 15695 15647 15745 15747
+ 1 15514
= 15515 15749
+ 15489 15695
refl 15751
law 15752
subst 15750 15489 8922 15579 15753
subst 15523 15696 15648 15748 15754
subst 15523 15648 15526 15693 15755
subst 15523 15526 15527 15645 15756
subst 15517 113 17 15522 15757
subst 15507 764 127 15512 15758
mp 15503 15504 15759
intro 15760
mp 15500 1705 15761
intro 15762
gen 15763
mp 116 1705 15764
intro 15765
dne 15766
mp 15494 1705 15767
intro 15768
gen 15769
mp 131 1705 15770
intro 15771
dne 15772
intro 15773
intro 15774
gen 15775
gen 15776
gen 15777
gen 15778
mp 158 15488 15779
intro 15780
+ 1177 1
= 15782 133
imp 15783 89
all 15784
imp 15785 89
+ 2699 1
= 15787 1177
imp 15788 89
all 15789
imp 15790 89
+ 1177 8
= 15792 133
spec 15789 8 1705
+ 2699 18
= 15795 6581
+ 7948 1
= 15795 15797
= 15795 1
+ 112 240
+ 5 15800
+ 1 15801
+ 764 113
+ 7948 6398
= 1 15804
= 15804 1
+ 15531 6581
+ 15533 14849
= 15808 1
+ 1 15800
+ 5 15810
spec 32 15800 8424
+ 240 6581
+ 5 15813
+ 457 14849
+ 17 15815
= 15816 25
= 15815 1
+ 1 1177
+ 5 2699
= 15820 8
spec 8262 112 8263
refl 15819
law 15823
subst 15821 1177 15800 15822 15824
+ 457 8
+ 5 1030
= 15826 15827
+ 494 8
+ 5 1920
= 15829 15830
all 15831
spec 34 240 1705
spec 15832 1 15833
spec 15828 112 15834
subst 15818 15819 15810 15825 15835
refl 15814
law 15837
subst 15817 15813 15810 15836 15838
+ 15533 1
+ 17 1030
= 15840 15841
spec 8060 240 8061
spec 15842 6581 15843
subst 15809 15814 15811 15839 15844
subst 15809 15811 15802 15812 15845
+ 15531 113
+ 15533 6398
= 15848 15840
refl 15847
law 15850
subst 15849 113 6581 14927 15851
+ 1 6398
= 15804 15853
refl 15803
law 15855
subst 15854 764 15531 15639 15856
subst 15806 15847 15807 15852 15857
subst 15806 15807 15802 15846 15858
subst 15805 15803 15802 15859 15856
+ 15800 13
+ 127 457
+ 15862 8111
= 15863 1
+ 1 15531
+ 112 15865
+ 5 15533
+ 127 15867
= 15868 1
+ 112 15531
+ 1 15870
+ 127 15533
+ 5 15872
= 15873 8
+ 127 25
= 15875 15440
spec 8567 5 8568
spec 15876 240 15877
refl 15871
law 15879
subst 15874 15870 15801 15878 15880
spec 8577 15531 8578
subst 15869 15871 15802 15881 15882
+ 240 13
+ 112 15884
+ 457 8111
+ 127 15886
= 15887 128
= 15886 1
+ 1 764
+ 5 7948
= 15891 8
refl 15890
law 15893
subst 15892 764 15531 15639 15894
spec 15828 5 15834
subst 15889 15890 15865 15895 15896
refl 15885
law 15898
subst 15888 15884 15865 15897 15899
+ 15862 1
+ 127 1030
= 15901 15902
+ 764 1
= 15904 8564
all 15905
spec 23 112 1705
spec 15906 240 15907
spec 15903 13 15908
subst 15864 15885 15866 15900 15909
subst 15864 15866 15802 15883 15910
+ 15800 8
+ 15862 18
= 15913 15901
refl 15912
law 15915
subst 15914 8 13 8366 15916
+ 1 18
= 15795 15918
refl 15792
law 15920
subst 15919 1177 15800 15822 15921
subst 15799 15912 15861 15917 15922
subst 15799 15861 15802 15911 15923
subst 15799 15802 15803 15860 15924
subst 15798 113 17 15522 15925
subst 15796 764 127 15512 15926
mp 15793 15794 15927
intro 15928
mp 15791 1705 15929
intro 15930
gen 15931
mp 116 1705 15932
intro 15933
dne 15934
mp 15786 1705 15935
intro 15936
gen 15937
mp 131 1705 15938
intro 15939
dne 15940
intro 15941
intro 15942
gen 15943
gen 15944
gen 15945
gen 15946
mp 145 15781 15947
intro 15948
= 8575 17
spec 12566 8 1705
+ 240 18
= 15952 1
= 15952 13
= 1 6271
subst 15955 6398 112 1705 6405
refl 112
law 15957
subst 9970 112 6398 15956 15958
+ 1 14849
+ 6271 5
= 1 15961
= 15961 1
+ 6578 5
= 15964 1
+ 5 4749
spec 32 127 8424
+ 17 764
= 15968 25
spec 8332 1 8333
refl 8576
law 15971
subst 15969 128 4749 15970 15972
+ 6578 1
+ 17 1746
= 15974 15975
spec 8060 127 8061
spec 15976 1 15977
subst 15965 8576 15966 15973 15978
subst 15965 15966 15960 15967 15979
= 15961 13
spec 8332 5 8333
refl 8874
law 15983
subst 15981 6398 14849 15982 15984
subst 15963 15462 15960 15980 15985
subst 15962 8874 15960 15986 15984
+ 127 13
+ 240 8111
= 15989 1
+ 5 6271
= 15991 8
refl 15853
law 15993
subst 15992 6398 14849 15982 15994
all 15828
spec 34 127 1705
spec 15996 1 15997
spec 8566 5 15998
subst 15990 15853 15960 15995 15999
= 15952 1746
refl 8575
law 16002
subst 16001 8 13 8366 16003
subst 15953 15988 15960 16000 16004
subst 15953 15960 8874 15987 16005
subst 15954 6398 112 15959 16006
subst 15953 113 17 15522 16007
mp 15950 15951 16008
intro 16009
mp 12568 1705 16010
intro 16011
gen 16012
mp 116 1705 16013
intro 16014
dne 16015
mp 7625 1705 16016
intro 16017
gen 16018
mp 116 1705 16019
intro 16020
dne 16021
intro 16022
intro 16023
gen 16024
gen 16025
gen 16026
mp 126 15949 16027
intro 16028
= 2298 1
spec 106 0 1705
= 2300 1
subst 16032 5 1 1705 2516
mp 16030 16031 16033
intro 16034
intro 16035
gen 16036
gen 16037
mp 111 16029 16038
intro 16039
= 10762 193
spec 100 51 1705
= 1 6
subst 16043 193 428 10781 15254
subst 10766 428 193 16044 10764
mp 16041 16042 16045
intro 16046
gen 16047
mp 103 16040 16048
intro 16049
spec 95 1 1705
spec 3 1 1705
mp 3 16051 16052
intro 16053
gen 16054
mp 98 16050 16055
intro 16056
= 10767 1
spec 90 0 1705
mp 16058 16059 10771
intro 16060
gen 16061
mp 93 16057 16062
intro 16063
* 69 193
* 17 221
= 16065 16066
imp 84 16067
all 16068
* 59 0
* 1 0
* 5 16071
= 16070 16072
ind 84
* 69 0
= 16075 1
* 5 0
* 17 0
= 16078 70
= 1 16077
mul0 1
law 16081
refl 16071
law 16083
subst 16080 16071 0 16082 16084
refl 16077
law 16086
subst 16079 0 16071 16085 16087
= 1 16078
mul0 5
law 16090
subst 16089 16077 0 16091 16087
subst 3212 16077 16072 16088 16092
mul0 59
law 16094
subst 16076 0 16072 16093 16095
mp 16073 16074 16096
* 657 6
= 16098 1
+ 82 69
* 657 5
+ 16101 657
= 16102 1
+ 83 69
+ 11440 657
= 16105 1
+ 59 5
* 17 16107
+ 69 17
* 112 16109
= 16110 601
= 1 14823
mulS 5 1
law 16113
refl 221
law 16115
subst 16112 221 16107 16114 16116
refl 16108
law 16118
subst 16111 16107 221 16117 16119
= 1 16110
+ 69 1
* 112 16122
+ 11440 601
= 16123 16124
spec 9010 59 9011
spec 16125 5 16126
subst 16121 16108 16104 16127 16119
subst 16106 16108 16066 16120 16128
= 16102 10523
refl 16100
law 16131
subst 16130 82 83 1705 16132
subst 16103 16104 16066 16129 16133
mulS 69 1
law 16135
subst 16099 16100 16066 16134 16136
intro 16137
gen 16138
mp 16069 16097 16139
gen 16140
gen 16141
mp 87 16064 16142
intro 16143
+ 112 17
* 16145 5
= 16146 1
* 1 18
* 5 16145
= 16149 1
+ 10137 64
+ 8784 3277
= 16152 1
+ 70 64
+ 148 3277
+ 148 1
= 16155 16156
spec 66 1 1705
spec 65 5 16158
refl 16154
law 16160
subst 16157 64 59 16159 16161
= 16152 14903
spec 65 17 16158
refl 16151
law 16165
subst 16163 10137 70 16164 16166
subst 16153 16154 77 16162 16167
* 5 113
+ 8784 59
= 16169 16170
spec 73 17 8206
spec 16171 5 16172
subst 16150 16151 77 16168 16173
* 16145 1
* 1 16145
= 16175 16176
spec 66 18 1705
spec 16177 1 16178
subst 16147 16148 77 16174 16179
gen 16180
gen 16181
gen 16182
mp 81 16144 16183
intro 16184
* 17 15028
+ 69 220
= 16186 16187
imp 72 16188
all 16189
* 5 10767
+ 59 16077
= 16191 16192
ind 72
* 17 2298
= 16195 1
= 69 1
+ 59 0
+ 69 0
= 16199 16122
refl 16198
law 16201
subst 16200 0 16077 16092 16202
= 1 16199
add0 59
law 16205
subst 16204 16198 59 16206 16202
subst 16197 16198 16192 16203 16207
= 16195 70
refl 16191
law 16210
subst 16209 10767 1 10771 16211
subst 16196 59 16192 16208 16212
mp 16193 16194 16213
* 112 15047
= 16215 1
* 17 9
* 112 15045
= 16218 1
+ 68 17
* 112 18
+ 16221 112
= 16222 1
+ 71 17
+ 657 148
+ 16225 112
= 16226 1
+ 70 17
+ 69 16228
+ 148 112
+ 657 16230
+ 657 1
= 16231 16232
mulS 17 1
law 16234
subst 14743 220 16228 16235 14745
refl 16229
law 16237
subst 16233 16228 220 16236 16238
+ 16225 1
+ 657 16156
= 16240 16241
+ 2808 5
+ 16243 1
+ 2808 8
= 16244 16245
all 16246
spec 23 69 1705
spec 16247 70 16248
spec 16242 17 16249
subst 16227 16229 16187 16239 16250
= 16222 6581
refl 16220
law 16253
subst 16252 68 71 1705 16254
subst 16223 16224 16187 16251 16255
mulS 17 8
law 16257
subst 16219 16220 16187 16256 16258
= 16215 601
refl 16186
law 16261
subst 16260 15028 9 15050 16262
subst 16216 16217 16187 16259 16263
intro 16264
gen 16265
mp 16190 16214 16266
gen 16267
gen 16268
mp 75 16185 16269
intro 16270
= 221 13595
imp 65 16272
all 16273
= 16071 48
ind 65
= 16077 1
* 0 5
= 1 16278
spec 49 1 1705
refl 48
law 16281
subst 16279 48 0 16280 16282
subst 16277 0 48 16283 16082
mp 16275 16276 16284
= 14823 1
= 16109 1
+ 64 5
= 1 5706
spec 62 1 1705
spec 61 5 16290
refl 13595
law 16292
subst 16289 13595 16288 16291 16293
= 16109 42
refl 16107
law 16296
subst 16295 59 64 1705 16297
subst 16287 16288 13595 16294 16298
subst 16286 16107 13595 16299 16114
intro 16300
gen 16301
mp 16274 16285 16302
gen 16303
mp 67 16271 16304
intro 16305
* 6 193
+ 221 193
= 16307 16308
imp 61 16309
all 16310
+ 16071 0
= 13735 16312
ind 61
= 13739 1
+ 16077 0
= 1 16316
add0 16071
law 16318
refl 16312
law 16320
subst 16317 16312 16071 16319 16321
subst 3212 16071 16312 16322 16085
subst 16315 0 16312 16323 13743
mp 16313 16314 16324
* 168 6
= 16326 1
+ 377 168
= 16328 1
+ 60 6
+ 69 5
+ 16331 168
= 16332 1
+ 60 5
s 16334
+ 16331 17
s 16336
= 16337 1
+ 16107 1
s 16339
+ 16109 5
s 16341
= 16342 1
+ 16107 193
+ 16109 6
= 16345 15279
refl 16344
law 16347
subst 16346 16107 221 16117 16348
= 1 16345
addS 16107 1
law 16351
subst 16350 16344 16340 16352 16348
subst 16343 16344 16308 16349 16353
= 16337 193
+ 16331 1
+ 16122 5
= 16356 16357
+ 747 1
+ 16232 5
= 16359 16360
all 16361
spec 29 59 1705
spec 16362 1 16363
spec 16358 5 16364
refl 16335
law 16366
subst 16355 16334 16339 16365 16367
subst 16338 16340 16308 16354 16368
addS 60 5
law 16370
subst 16333 16335 16308 16369 16371
= 16328 15283
subst 16373 58 60 1705 13863
subst 16329 16330 16308 16372 16374
mulS 6 1
law 16376
subst 16327 13861 16308 16375 16377
intro 16378
gen 16379
mp 16311 16325 16380
gen 16381
mp 63 16306 16382
intro 16383
* 51 193
= 16385 193
imp 56 16386
all 16387
* 51 0
= 16389 0
ind 56
mul0 51
law 16392
mp 16390 16391 16393
* 51 6
= 16395 1
+ 55 51
+ 358 51
= 16398 1
+ 55 0
s 16400
+ 358 0
s 16402
= 16403 1
s 55
= 359 193
refl 16405
law 16407
subst 16406 55 1 1705 16408
= 16403 193
add0 55
law 16411
refl 16401
law 16413
subst 16410 16400 55 16412 16414
subst 16404 16405 193 16409 16415
addS 55 0
law 16417
subst 16399 16401 193 16416 16418
mulS 51 1
law 16420
subst 16396 16397 193 16419 16421
intro 16422
gen 16423
mp 16388 16394 16424
mp 57 16384 16425
intro 16426
= 2521 1
+ 16071 1
+ 16077 5
= 16430 1
= 16430 13
refl 16429
law 16433
subst 16432 16071 0 16082 16434
subst 16431 2 1 16052 16435
mulS 1 0
law 16437
subst 16428 16429 1 16436 16438
gen 16439
mp 54 16427 16440
intro 16441
* 0 193
= 16443 0
imp 49 16444
all 16445
* 0 0
= 16447 0
ind 49
mul0 0
law 16450
mp 16448 16449 16451
* 0 6
= 16453 1
+ 48 0
+ 16278 0
= 16456 1
add0 48
law 16458
subst 16457 48 0 1705 16459
mulS 0 1
law 16461
subst 16454 16455 0 16460 16462
intro 16463
gen 16464
mp 16446 16452 16465
mp 50 16442 16466
intro 16467
= 113 25
imp 16469 3199
= 128 8
imp 16471 14756
all 16472
spec 40 17 1705
spec 16473 5 16474
spec 16470 1 16475
= 135 1
= 15336 1
spec 14 5 10763
subst 16478 13 8 16479 1705
subst 16477 42 8 16480 15372
mp 36 16476 16481
intro 16482
gen 16483
gen 16484
gen 16485
mp 47 16468 16486
intro 16487
+ 17 193
= 16489 15028
imp 16490 37
imp 38 16491
all 16492
= 2298 10767
imp 16494 104
ind 38
subst 16032 10767 1 10771 1705
subst 1704 2298 1 16497 15295
intro 16498
mp 16495 16496 16499
= 15331 9
inj 25 8
law 16502
+ 112 6
= 16504 1
subst 16505 15028 9 15050 1705
= 1 16504
addS 17 1
law 16508
refl 16489
law 16510
subst 16507 16489 15331 16509 16511
subst 15334 16489 9 16506 16512
mp 16501 16503 16513
mp 36 1705 16514
intro 16515
intro 16516
gen 16517
mp 16493 16500 16518
gen 16519
gen 16520
mp 41 16488 16521
intro 16522
+ 112 18
= 16524 1
+ 16145 5
= 16526 1
+ 8111 1
+ 17 112
+ 16529 1
= 16530 8852
spec 8060 17 8061
spec 16531 1 16532
= 16526 13
spec 6582 5 6583
refl 19
law 16536
subst 16534 18 8111 16535 16537
subst 16527 16528 31 16533 16538
= 1 16526
+ 16145 1
= 16541 8851
spec 8876 5 8877
spec 16542 1 16543
subst 16540 19 20 16544 16537
subst 16525 19 31 16539 16545
gen 16546
gen 16547
gen 16548
mp 35 16523 16549
intro 16550
+ 17 13
+ 135 17
= 1 16553
spec 8876 1 8877
spec 8059 5 16555
refl 26
law 16557
subst 16554 26 16552 16556 16558
= 16524 113
refl 20
law 16561
subst 16560 8 13 8366 16562
subst 16525 16552 26 16559 16563
subst 16527 20 26 16564 16544
gen 16565
gen 16566
gen 16567
mp 30 16551 16568
intro 16569
+ 18 193
+ 17 15028
= 16571 16572
imp 21 16573
all 16574
+ 8 0
+ 5 10767
= 16576 16577
ind 21
+ 18 0
= 16580 1
= 18 25
= 1 2298
refl 10767
law 16584
subst 16583 10767 1 10771 16585
refl 8
law 16587
subst 16582 1 10767 16586 16588
add0 8
law 16590
subst 16581 8 16577 16589 16591
mp 16578 16579 16592
+ 16145 6
= 16594 1
s 19
s 16526
= 16597 1
s 20
s 16524
= 16600 1
+ 17 9
+ 112 15045
= 16603 113
refl 16602
law 16605
subst 16604 9 15028 15053 16606
= 1 16603
addS 17 8
law 16609
subst 16608 16602 16599 16610 16606
subst 16601 16602 16572 16607 16611
= 16597 193
refl 16596
law 16614
subst 16613 19 20 1705 16615
subst 16598 16599 16572 16612 16616
addS 18 1
law 16618
subst 16595 16596 16572 16617 16619
intro 16620
gen 16621
mp 16575 16593 16622
gen 16623
gen 16624
mp 24 16570 16625
intro 16626
= 15028 10709
imp 14 16628
all 16629
= 10767 2
ind 14
+ 0 5
= 1 16633
refl 2
law 16635
subst 16634 2 1 16052 16636
subst 16030 1 2 16637 10771
mp 16631 16632 16638
s 13
= 1 10712
spec 11 1 1705
spec 10 5 16642
subst 16641 10709 16640 16643 10783
= 15045 193
refl 9
law 16646
subst 16645 8 13 1705 16647
subst 15046 16640 10709 16644 16648
subst 15291 9 10709 16649 15050
intro 16650
gen 16651
mp 16630 16639 16652
gen 16653
mp 16 16627 16654
intro 16655
+ 6 193
s 15028
= 16657 16658
imp 10 16659
all 16660
+ 193 0
= 16662 10768
ind 10
+ 6 0
= 16665 1
subst 15232 1 10767 16586 15254
add0 193
law 16668
subst 16666 193 10768 16667 16669
mp 16663 16664 16670
+ 168 6
= 16672 1
s 7
s 10715
= 16675 1
s 9
s 15045
= 16678 193
refl 16677
law 16680
subst 16679 9 15028 15053 16681
= 16675 193
refl 16674
law 16684
subst 16683 7 9 1705 16685
subst 16676 16677 16658 16682 16686
addS 6 1
law 16688
subst 16673 16674 16658 16687 16689
intro 16690
gen 16691
mp 16661 16671 16692
gen 16693
mp 12 16656 16694
intro 16695
+ 0 193
= 16697 193
imp 3 16698
all 16699
+ 0 0
= 16701 0
ind 3
add0 0
law 16704
mp 16702 16703 16705
+ 0 6
= 16707 1
s 2
s 16633
= 16710 193
refl 16709
law 16712
subst 16711 2 1 1705 16713
addS 0 1
law 16715
subst 16708 16709 193 16714 16716
intro 16717
gen 16718
mp 16700 16706 16719
mp 4 16696 16720"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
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
    (link Peanis.Theory.pa target part8.rest 6 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n0) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n0 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n0 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n3)))))))) ∧ ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n0)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n0 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) ∧ (n1 = (n3 * n4)))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (n1 = n2)))))) :=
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
