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
+ 25 1
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
* 23 5
s 50
+ 51 3
s 23
* 53 33
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 40 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 49 68
imp 30 69
all 70
all 71
s 40
+ 73 3
v n8
+ 75 1
s 76
* 77 5
s 78
= 74 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 40
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
v n7
s 105
+ 106 3
v n6
+ 108 1
= 107 109
imp 110 9
all 111
imp 112 9
= 3 0
imp 113 114
+ 109 3
= 116 105
imp 117 9
all 118
imp 119 9
v n9
+ 121 1
+ 122 33
= 123 25
v n15
= 24 125
imp 126 9
all 127
imp 128 9
imp 129 69
all 130
all 131
v n5
s 133
+ 134 3
v n13
s 136
* 137 5
s 138
= 135 139
imp 140 9
all 141
imp 142 9
* 3 139
+ 144 133
= 13 145
imp 146 9
all 147
imp 148 9
imp 149 9
imp 143 150
imp 151 9
imp 152 9
imp 132 153
imp 154 9
imp 155 9
imp 22 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
v n14
+ 165 1
= 24 166
imp 167 9
all 168
imp 169 9
imp 170 69
all 171
all 172
v n12
+ 174 1
s 175
* 176 5
s 177
= 74 178
imp 179 9
all 180
imp 181 9
* 3 178
+ 183 40
= 13 184
imp 185 9
all 186
imp 187 9
imp 188 9
imp 182 189
imp 190 9
imp 191 9
imp 173 192
imp 193 9
imp 194 9
imp 22 195
imp 196 9
imp 197 9
all 198
imp 199 9
imp 200 9
all 201
imp 202 9
= 24 75
imp 204 9
all 205
imp 206 9
imp 207 69
all 208
all 209
s 33
+ 211 3
s 108
* 213 5
s 214
= 212 215
imp 216 9
all 217
imp 218 9
* 3 215
+ 220 33
= 13 221
imp 222 9
all 223
imp 224 9
imp 225 9
imp 219 226
imp 227 9
imp 228 9
imp 210 229
imp 230 9
imp 231 9
imp 22 232
imp 233 9
imp 234 9
all 235
imp 236 9
imp 237 9
all 238
imp 239 9
* 5 3
* 241 40
= 242 13
imp 243 9
imp 240 244
imp 245 9
imp 246 9
imp 203 247
imp 248 9
imp 249 9
imp 164 250
imp 251 9
imp 252 9
imp 124 253
imp 254 9
imp 255 9
all 256
imp 257 9
imp 258 9
all 259
imp 260 9
imp 261 9
all 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 120 267
imp 268 9
imp 115 269
imp 270 9
= 40 241
imp 272 9
imp 271 273
imp 274 9
imp 275 9
imp 104 276
imp 277 9
imp 278 9
all 279
imp 280 9
imp 281 9
all 282
imp 283 9
+ 40 3
= 285 133
imp 286 9
all 287
imp 288 9
+ 33 5
= 290 40
imp 289 291
+ 133 3
= 293 40
imp 294 9
all 295
imp 296 9
= 5 0
imp 297 298
imp 299 9
imp 292 300
imp 301 9
= 24 25
imp 303 9
all 304
imp 305 9
imp 306 69
all 307
all 308
s 75
* 310 5
s 311
= 74 312
imp 313 9
all 314
imp 315 9
* 3 312
+ 317 40
= 13 318
imp 319 9
all 320
imp 321 9
imp 322 9
imp 316 323
imp 324 9
imp 325 9
imp 309 326
imp 327 9
imp 328 9
imp 22 329
imp 330 9
imp 331 9
all 332
imp 333 9
imp 334 9
all 335
imp 336 9
= 107 108
imp 338 9
all 339
imp 340 9
imp 341 114
+ 108 3
= 343 105
imp 344 9
all 345
imp 346 9
+ 121 33
= 348 25
= 24 165
imp 350 9
all 351
imp 352 9
imp 353 69
all 354
all 355
s 174
* 357 5
s 358
= 74 359
imp 360 9
all 361
imp 362 9
* 3 359
+ 364 40
= 13 365
imp 366 9
all 367
imp 368 9
imp 369 9
imp 363 370
imp 371 9
imp 372 9
imp 356 373
imp 374 9
imp 375 9
imp 22 376
imp 377 9
imp 378 9
all 379
imp 380 9
imp 381 9
all 382
imp 383 9
imp 384 247
imp 385 9
imp 386 9
imp 164 387
imp 388 9
imp 389 9
imp 349 390
imp 391 9
imp 392 9
all 393
imp 394 9
imp 395 9
all 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
imp 347 404
imp 405 9
imp 342 406
imp 407 9
= 13 241
imp 409 9
imp 408 410
imp 411 9
imp 412 9
imp 337 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
imp 421 409
imp 302 422
imp 284 423
all 424
all 425
all 426
all 427
all 428"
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
imp 1977 191
imp 2007 1951
imp 2140 89
imp 2141 89
imp 1983 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 1982 2156
imp 2157 89
imp 2139 2158
imp 2159 89
* 369 5
* 1 168
= 2161 2162
imp 2160 2163
imp 1844 2164
all 2165
all 2166
all 2167
all 2168
= 17 0
imp 1460 2170
* 59 583
= 2172 17
imp 2173 89
imp 999 2174
imp 2175 89
imp 2176 89
imp 1538 2177
imp 2178 89
imp 2179 89
imp 1503 2180
imp 2181 89
imp 2182 89
imp 1468 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 1466 2197
imp 2198 89
imp 2171 2199
imp 2200 89
imp 1572 1461
imp 1614 1544
imp 2203 89
imp 2204 89
imp 1503 2205
imp 2206 89
imp 2207 89
imp 1579 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 1577 2222
imp 2223 89
imp 2202 2224
imp 2225 89
imp 1466 1767
+ 435 1
= 2228 127
imp 2229 89
all 2230
imp 2231 89
imp 2232 191
imp 2233 89
imp 2227 2234
imp 2235 89
* 5 369
= 2237 70
imp 2236 2238
imp 2226 2239
imp 2201 2240
all 2241
all 2242
all 2243
all 2244
all 2245
= 736 940
imp 2247 89
all 2248
imp 2249 89
+ 945 112
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2250 2256
imp 2257 89
imp 2258 89
imp 937 2259
imp 2260 89
imp 2261 89
imp 247 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
hyp
spec 888 112 2273
= 112 69
imp 2067 89
all 2276
+ 903 1
= 2278 17
imp 2279 89
all 2280
imp 2281 89
imp 2282 191
= 25 761
imp 2284 89
all 2285
imp 2286 89
= 1033 1035
v n16
= 169 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 286
all 2294
all 2295
s 1148
* 2297 5
s 2298
= 902 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 435
= 17 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
imp 2312 89
imp 2296 2313
imp 2314 89
imp 2315 89
imp 247 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2324 1735
imp 2325 89
imp 2326 89
imp 2288 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2287 2341
imp 2342 89
imp 2283 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
spec 2041 435 2273
spec 2348 127 2349
= 127 419
+ 590 51
= 2278 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 191
+ 2352 1
= 2358 761
imp 2359 89
all 2360
imp 2361 89
+ 894 51
+ 2363 112
= 2364 1035
+ 1111 51
= 169 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 286
all 2371
all 2372
+ 1119 51
s 2374
* 2375 5
s 2376
= 633 2377
imp 2378 89
all 2379
imp 2380 89
* 1 2377
+ 2382 127
= 17 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2381 2388
imp 2389 89
imp 2390 89
imp 2373 2391
imp 2392 89
imp 2393 89
imp 247 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 1618
imp 2403 89
imp 2404 89
imp 2324 2405
imp 2406 89
imp 2407 89
imp 2365 2408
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
imp 2362 2422
imp 2423 89
imp 2357 2424
imp 2425 89
imp 2426 89
all 2427
+ 1043 1
= 2429 17
imp 2430 89
all 2431
imp 2432 89
imp 2433 191
= 25 794
imp 2435 89
all 2436
imp 2437 89
= 1033 1156
v n17
= 169 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 286
all 2445
all 2446
s 1111
* 2448 5
s 2449
= 902 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 435
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 2463 89
imp 2447 2464
imp 2465 89
imp 2466 89
imp 247 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 1735
imp 2476 89
imp 2477 89
imp 2439 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2438 2492
imp 2493 89
imp 2434 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
+ 435 51
spec 2041 583 2273
spec 2499 2500 2501
* 127 112
= 435 2503
= 583 1
* 844 17
* 2506 1
* 938 112
* 2508 5
= 2509 1
* 1 844
* 17 2511
* 5 938
* 112 2513
= 2514 1
* 5 127
* 17 2516
* 435 127
= 1 2518
* 435 1
* 17 435
* 112 2521
= 2520 2522
= 1 127
= 2278 590
imp 2525 89
all 2526
imp 2527 89
imp 2528 1461
+ 590 1
= 2530 761
imp 2531 89
all 2532
imp 2533 89
+ 894 112
= 2535 1035
= 633 1122
imp 2537 89
all 2538
imp 2539 89
+ 1127 127
= 17 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2540 2546
imp 2547 89
imp 2548 89
imp 1118 2549
imp 2550 89
imp 2551 89
imp 247 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 1544
imp 2561 89
imp 2562 89
imp 2324 2563
imp 2564 89
imp 2565 89
imp 2536 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2534 2580
imp 2581 89
imp 2529 2582
imp 2583 89
= 633 1478
imp 2585 89
all 2586
imp 2587 89
+ 1483 127
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2588 2594
imp 2595 89
imp 2596 89
imp 1475 2597
imp 2598 89
imp 2599 89
imp 247 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
+ 1511 1
= 2609 794
imp 2610 89
all 2611
imp 2612 89
imp 2613 191
+ 794 1
= 2615 894
imp 2616 89
all 2617
imp 2618 89
+ 1156 112
= 2620 1119
v n18
= 169 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 286
all 2627
all 2628
s 2289
* 2630 5
s 2631
= 902 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 435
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
imp 247 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
= 633 2450
imp 2658 89
all 2659
imp 2660 89
+ 2455 127
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2661 2667
imp 2668 89
imp 2669 89
imp 2447 2670
imp 2671 89
imp 2672 89
imp 247 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 1618
imp 2682 89
imp 2683 89
imp 2657 2684
imp 2685 89
imp 2686 89
imp 2621 2687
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
imp 2619 2701
imp 2702 89
imp 2614 2703
imp 2704 89
= 435 59
imp 2706 89
imp 2705 2707
imp 2708 89
imp 2709 89
imp 2608 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
+ 1476 1
= 2719 894
imp 2720 89
all 2721
imp 2722 89
imp 2723 191
+ 894 1
= 2725 1035
imp 2726 89
all 2727
imp 2728 89
+ 1119 112
= 2730 1148
v n19
= 169 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 286
all 2737
all 2738
s 2440
* 2740 5
s 2741
= 902 2742
imp 2743 89
all 2744
imp 2745 89
* 1 2742
+ 2747 435
= 17 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
imp 2755 89
imp 2739 2756
imp 2757 89
imp 2758 89
imp 247 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
= 633 2632
imp 2768 89
all 2769
imp 2770 89
+ 2637 127
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2779 89
imp 2629 2780
imp 2781 89
imp 2782 89
imp 247 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 1618
imp 2792 89
imp 2793 89
imp 2767 2794
imp 2795 89
imp 2796 89
imp 2731 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2729 2811
imp 2812 89
imp 2724 2813
imp 2814 89
= 583 59
imp 2816 89
imp 2815 2817
imp 2818 89
imp 2819 89
imp 1184 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
+ 844 1
= 2829 1513
imp 2830 89
all 2831
imp 2832 89
+ 1518 583
= 17 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
imp 2833 2839
imp 2840 89
imp 2841 89
imp 1510 2842
imp 2843 89
imp 2844 89
imp 247 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
= 2429 761
imp 2854 89
all 2855
imp 2856 89
imp 2857 191
+ 761 1
= 2859 794
imp 2860 89
all 2861
imp 2862 89
+ 1035 112
= 2864 1156
= 633 2299
imp 2866 89
all 2867
imp 2868 89
+ 2304 127
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2869 2875
imp 2876 89
imp 2877 89
imp 2296 2878
imp 2879 89
imp 2880 89
imp 247 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 1618
imp 2890 89
imp 2891 89
imp 2475 2892
imp 2893 89
imp 2894 89
imp 2865 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2863 2909
imp 2910 89
imp 2858 2911
imp 2912 89
= 127 324
imp 2913 2914
imp 2853 2915
imp 2828 2916
+ 1157 1
= 2918 1035
imp 2919 89
all 2920
imp 2921 89
imp 2922 191
+ 1035 1
= 2924 1156
imp 2925 89
all 2926
imp 2927 89
+ 1148 112
= 2929 1111
v n20
= 169 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 286
all 2936
all 2937
s 2622
* 2939 5
s 2940
= 902 2941
imp 2942 89
all 2943
imp 2944 89
* 1 2941
+ 2946 435
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2945 2952
imp 2953 89
imp 2954 89
imp 2938 2955
imp 2956 89
imp 2957 89
imp 247 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 633 2742
imp 2967 89
all 2968
imp 2969 89
+ 2747 127
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 2978 89
imp 2739 2979
imp 2980 89
imp 2981 89
imp 247 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 1618
imp 2991 89
imp 2992 89
imp 2966 2993
imp 2994 89
imp 2995 89
imp 2930 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2928 3010
imp 3011 89
imp 2923 3012
imp 3013 89
= 590 59
imp 3015 89
imp 3014 3016
imp 3017 89
imp 3018 89
imp 2560 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 2705 2706
imp 2608 3028
imp 3027 3029
all 3030
+ 1120 1
= 3032 1156
imp 3033 89
all 3034
imp 3035 89
imp 3036 191
+ 1156 1
= 3038 1119
imp 3039 89
all 3040
imp 3041 89
+ 1111 112
= 3043 2289
v n21
= 169 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 286
all 3050
all 3051
s 2732
* 3053 5
s 3054
= 902 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 435
= 17 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
imp 3068 89
imp 3052 3069
imp 3070 89
imp 3071 89
imp 247 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
= 633 2941
imp 3081 89
all 3082
imp 3083 89
+ 2946 127
= 17 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 3092 89
imp 2938 3093
imp 3094 89
imp 3095 89
imp 247 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 1618
imp 3105 89
imp 3106 89
imp 3080 3107
imp 3108 89
imp 3109 89
imp 3044 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3042 3124
imp 3125 89
imp 3037 3126
imp 3127 89
imp 3128 2069
imp 3129 89
imp 3130 89
imp 2889 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 2815 2130
imp 1184 3140
imp 3139 3141
all 3142
all 3143
+ 2297 1
= 3145 583
imp 3146 89
all 3147
imp 3148 89
imp 3149 191
= 1104 1148
imp 3151 89
all 3152
imp 3153 89
= 1109 2440
v n22
= 169 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 286
all 3161
all 3162
s 2931
* 3164 5
s 3165
= 902 3166
imp 3167 89
all 3168
imp 3169 89
* 1 3166
+ 3171 435
= 17 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3170 3177
imp 3178 89
imp 3179 89
imp 3163 3180
imp 3181 89
imp 3182 89
imp 247 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 2046
imp 3192 89
imp 3193 89
imp 3155 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3154 3208
imp 3209 89
imp 3150 3210
imp 3211 89
imp 3212 2069
imp 3213 89
imp 3214 89
imp 1094 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
= 2918 127
imp 3224 89
all 3225
imp 3226 89
imp 3227 191
= 128 1156
imp 3229 89
all 3230
imp 3231 89
= 1467 1111
imp 2966 2108
imp 3234 89
imp 3235 89
imp 3233 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3232 3250
imp 3251 89
imp 3228 3252
imp 3253 89
imp 3254 2130
imp 2104 3255
imp 3223 3256
all 3257
all 3258
all 3259
spec 2137 590 2273
spec 3260 583 3261
spec 3144 112 3262
spec 3031 17 3263
spec 2917 5 3264
mp 2718 3265 2273
mp 1070 3266 2273
mp 2584 3267 2273
refl 112
law 3269
subst 2524 112 69 3268 3270
* 435 419
= 3272 1
* 17 127
* 5 3274
= 1 2522
= 2522 1
* 5 17
* 3278 127
* 17 112
* 3280 1
* 17 324
= 3281 3282
* 148 1
* 112 59
= 3284 3285
all 3286
spec 86 5 2273
spec 3287 17 3288
spec 3283 127 3289
* 69 127
* 419 435
* 1 435
= 3292 3293
* 1 112
= 324 3295
spec 66 17 2273
spec 3296 5 3297
refl 3291
law 3299
subst 3294 69 3278 3298 3300
= 1 3292
* 419 1
* 112 70
= 3303 3304
* 127 5
* 3306 1
* 127 59
= 3307 3308
all 3309
spec 86 17 2273
spec 3310 5 3311
spec 3305 127 3312
subst 3302 3291 2517 3313 3300
subst 3277 3291 3279 3301 3314
subst 3277 3279 3275 3290 3315
refl 2517
law 3317
subst 3276 2517 3275 3316 3318
* 127 3278
* 435 3280
= 3321 1
* 5 146
* 435 112
* 17 3324
= 3325 70
= 2520 3293
spec 66 127 2273
spec 3327 17 3328
refl 3323
law 3330
subst 3326 146 3274 3329 3331
* 2516 17
* 2521 1
* 17 2520
= 3334 3335
spec 3287 127 3288
spec 3336 17 3337
* 3306 17
* 435 17
* 3340 112
= 3341 3295
spec 3327 5 3328
refl 3339
law 3344
subst 3342 3306 2516 3343 3345
= 1 3341
* 3340 1
* 435 70
= 3348 3349
* 583 5
* 3351 1
* 583 59
= 3352 3353
all 3354
spec 86 127 2273
spec 3355 5 3356
spec 3350 17 3357
subst 3347 3339 3320 3358 3345
subst 3322 3339 3333 3346 3359
subst 3322 3333 3323 3338 3360
subst 3322 3323 3275 3332 3361
= 3272 2520
* 127 69
refl 3364
law 3365
subst 3363 69 3278 3298 3366
subst 3273 3320 3275 3362 3367
subst 3273 3275 2517 3319 3368
subst 2523 69 112 3271 3369
refl 2503
law 3371
subst 2519 2503 2517 3370 3372
= 2514 324
+ 583 127
= 3375 590
imp 2534 3376
= 2859 590
imp 3378 89
all 3379
imp 3380 89
imp 3381 1102
imp 3382 89
imp 3377 3383
imp 3384 89
= 2278 938
imp 3386 89
all 3387
imp 3388 89
imp 3389 191
= 1097 761
imp 3391 89
all 3392
imp 3393 89
+ 1511 112
= 3395 1035
= 169 2448
imp 3397 89
all 3398
imp 3399 89
imp 3400 286
all 3401
all 3402
s 1120
* 3404 5
s 3405
= 633 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 127
= 17 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
imp 3419 89
imp 3403 3420
imp 3421 89
imp 3422 89
imp 247 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 1618
imp 3432 89
imp 3433 89
imp 2324 3434
imp 3435 89
imp 3436 89
imp 3396 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3394 3451
imp 3452 89
imp 3390 3453
imp 3454 89
imp 2857 2170
imp 2889 2177
imp 3457 89
imp 3458 89
imp 2475 3459
imp 3460 89
imp 3461 89
imp 2865 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 2863 3476
imp 3477 89
imp 3456 3478
imp 3479 89
= 2429 903
imp 3481 89
all 3482
imp 3483 89
imp 3484 1461
= 2278 794
imp 3486 89
all 3487
imp 3488 89
+ 1476 112
= 3490 1156
= 169 2630
imp 3492 89
all 3493
imp 3494 89
imp 3495 286
all 3496
all 3497
s 2297
* 3499 5
s 3500
= 633 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 127
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3514 89
imp 3498 3515
imp 3516 89
imp 3517 89
imp 247 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 1544
imp 3527 89
imp 3528 89
imp 2475 3529
imp 3530 89
imp 3531 89
imp 3491 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3489 3546
imp 3547 89
imp 3485 3548
imp 3549 89
imp 2863 2531
= 2615 761
imp 3552 89
all 3553
imp 3554 89
imp 3555 191
imp 3556 89
imp 3551 3557
imp 3558 89
= 2513 70
imp 3559 3560
imp 3550 3561
imp 3480 3562
= 112 0
imp 2613 3564
* 59 590
= 3566 17
imp 3567 89
imp 999 3568
imp 3569 89
imp 3570 89
imp 2681 3571
imp 3572 89
imp 3573 89
imp 2657 3574
imp 3575 89
imp 3576 89
imp 2621 3577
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
imp 3588 89
all 3589
imp 3590 89
imp 2619 3591
imp 3592 89
imp 3565 3593
imp 3594 89
= 2609 1043
imp 3596 89
all 3597
imp 3598 89
imp 3599 1461
= 2429 894
imp 3601 89
all 3602
imp 3603 89
+ 1157 112
= 3605 1119
= 169 2740
imp 3607 89
all 3608
imp 3609 89
imp 3610 286
all 3611
all 3612
s 2448
* 3614 5
s 3615
= 633 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 127
= 17 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
imp 3629 89
imp 3613 3630
imp 3631 89
imp 3632 89
imp 247 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 1544
imp 3642 89
imp 3643 89
imp 2657 3644
imp 3645 89
imp 3646 89
imp 3606 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3604 3661
imp 3662 89
imp 3600 3663
imp 3664 89
imp 2619 2860
= 2725 794
imp 3667 89
all 3668
imp 3669 89
imp 3670 191
imp 3671 89
imp 3666 3672
imp 3673 89
* 5 903
= 3675 324
imp 3674 3676
imp 3665 3677
imp 3595 3678
all 3679
imp 2723 2170
imp 2791 2177
imp 3682 89
imp 3683 89
imp 2767 3684
imp 3685 89
imp 3686 89
imp 2731 3687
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
imp 3698 89
all 3699
imp 3700 89
imp 2729 3701
imp 3702 89
imp 3681 3703
imp 3704 89
= 2719 1511
imp 3706 89
all 3707
imp 3708 89
imp 3709 1461
= 2609 1035
imp 3711 89
all 3712
imp 3713 89
+ 1120 112
= 3715 1148
= 169 2939
imp 3717 89
all 3718
imp 3719 89
imp 3720 286
all 3721
all 3722
s 2630
* 3724 5
s 3725
= 633 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 127
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
imp 3739 89
imp 3723 3740
imp 3741 89
imp 3742 89
imp 247 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 1544
imp 3752 89
imp 3753 89
imp 2767 3754
imp 3755 89
imp 3756 89
imp 3716 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3714 3771
imp 3772 89
imp 3710 3773
imp 3774 89
imp 2729 2616
= 2924 894
imp 3777 89
all 3778
imp 3779 89
imp 3780 191
imp 3781 89
imp 3776 3782
imp 3783 89
* 5 1043
= 3785 70
imp 3784 3786
imp 3775 3787
imp 3705 3788
all 3789
all 3790
imp 3227 2170
imp 2966 2180
imp 3793 89
imp 3794 89
imp 3233 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3232 3809
imp 3810 89
imp 3792 3811
imp 3812 89
= 2918 632
imp 3814 89
all 3815
imp 3816 89
imp 3817 1461
= 633 1156
imp 3819 89
all 3820
imp 3821 89
= 1578 1111
imp 2966 2205
imp 3824 89
imp 3825 89
imp 3823 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3822 3840
imp 3841 89
imp 3818 3842
imp 3843 89
= 113 1035
imp 3232 3845
= 3038 127
imp 3847 89
all 3848
imp 3849 89
imp 3850 191
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3854 2238
imp 3844 3855
imp 3813 3856
all 3857
all 3858
all 3859
spec 2245 590 2273
spec 3860 583 3861
spec 3791 5 3862
spec 3680 1 3863
spec 3563 127 3864
mp 2584 3865 2273
= 2429 5
imp 3867 89
all 3868
imp 3869 89
imp 3870 1461
= 8 794
imp 3872 89
all 3873
imp 3874 89
= 892 1156
imp 965 1544
imp 3877 89
imp 3878 89
imp 2475 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3875 3896
imp 3897 89
imp 3871 3898
imp 3899 89
+ 583 51
= 2352 1
+ 51 583
= 1 938
= 938 1
+ 1 590
= 2530 3906
spec 15 583 2273
spec 3907 51 3908
= 1 2352
+ 583 0
s 3911
+ 590 0
s 3913
= 3914 193
add0 583
law 3916
refl 3912
law 3918
subst 3915 3911 583 3917 3919
addS 583 0
law 3921
subst 3902 3912 844 3920 3922
refl 3901
law 3924
subst 3910 3901 844 3923 3925
subst 3905 3901 3903 3909 3926
refl 844
law 3928
subst 3904 844 3903 3927 3929
subst 3902 3903 844 3930 3909
subst 3900 3901 844 3931 2273
mp 3455 3866 3932
mp 3385 3933 2273
refl 2512
law 3935
subst 3374 2511 2516 3934 3936
subst 2515 2517 2503 3373 3937
* 1 17
* 17 583
* 1 3940
+ 3939 3941
= 1 2514
* 1 583
+ 1 3944
* 17 3945
* 5 590
+ 5 3947
* 112 3948
= 3949 1
* 17 3944
+ 70 3951
* 112 3947
+ 148 3953
= 3954 1
+ 3939 3951
* 5 112
+ 3957 3953
+ 3957 1
= 3958 3959
= 3953 1
* 3939 583
* 3957 1
* 5 324
= 3963 3964
spec 86 1 2273
spec 85 17 3966
spec 3965 583 3967
* 70 583
* 148 590
* 1 590
= 3970 3971
spec 3296 1 3297
refl 3969
law 3974
subst 3972 70 3939 3973 3975
= 1 3970
spec 3310 1 3311
spec 3286 583 3978
subst 3977 3969 3951 3979 3975
subst 3961 3969 3962 3976 3980
subst 3961 3962 3941 3968 3981
refl 3956
law 3983
subst 3960 3951 3941 3982 3984
+ 1 3953
= 3954 3986
refl 3952
law 3988
subst 3987 70 3939 3973 3989
subst 3955 3956 3942 3985 3990
* 112 8
+ 148 324
= 3992 3993
* 127 8
* 127 1
+ 3306 3996
= 3995 3997
all 3998
spec 74 17 2273
spec 3999 1 4000
spec 3994 3944 4001
subst 3950 3952 3942 3991 4002
= 2513 1
* 1 3903
+ 51 590
* 5 4006
= 4007 1
+ 52 3944
* 5 51
+ 4010 3947
+ 1 3947
= 4011 4012
spec 53 1 2273
refl 4009
law 4015
subst 4013 52 1 4014 4016
* 5 302
+ 4010 59
= 4018 4019
spec 74 1 2273
spec 73 51 4021
spec 4020 583 4022
subst 4008 4009 3945 4017 4023
= 2513 59
refl 2511
law 4026
subst 4025 844 3903 3927 4027
subst 4004 4005 3945 4024 4028
subst 3374 2511 3945 4029 3936
subst 2515 3946 3942 4003 4030
subst 3943 2512 3942 4031 3936
+ 17 3940
* 4033 1
* 112 590
+ 112 4035
* 4036 5
= 4037 1
* 3940 1
+ 70 4039
* 4035 5
+ 148 4041
= 4042 1
+ 3939 4039
+ 3957 4041
= 4045 3959
= 4041 1
* 583 1
* 17 4048
* 590 5
* 112 4050
= 4051 324
* 590 1
= 4053 3971
spec 66 583 2273
spec 4054 1 4055
refl 4049
law 4057
subst 4052 4048 3944 4056 4058
* 4035 1
* 112 4053
= 4060 4061
spec 3310 583 3311
spec 4062 1 4063
subst 4047 4049 3951 4059 4064
subst 4047 3951 3941 3982 4065
refl 4044
law 4067
subst 4046 4039 3941 4066 4068
+ 1 4041
= 4042 4070
refl 4040
law 4072
subst 4071 70 3939 3973 4073
subst 4043 4044 3942 4069 4074
* 4036 1
+ 324 4060
= 4076 4077
+ 127 5
* 4079 1
+ 3996 59
= 4080 4081
all 4082
spec 80 17 2273
spec 4083 3940 4084
spec 4078 1 4085
subst 4038 4040 3942 4075 4086
= 2509 64
= 2508 1
* 3903 17
* 4006 112
= 4091 1
* 51 17
* 583 17
+ 4093 4094
* 51 112
* 590 112
+ 4096 4097
= 4098 1
+ 17 4094
+ 112 4097
= 4101 113
spec 4054 17 4055
refl 4100
law 4104
subst 4102 4094 3940 4103 4105
+ 1 4097
= 4098 4107
spec 56 17 2273
refl 4095
law 4110
subst 4108 4093 17 4109 4111
subst 4099 4100 4033 4106 4112
* 4006 1
+ 55 4053
= 4114 4115
+ 51 5
* 4117 1
+ 55 59
= 4118 4119
all 4120
spec 80 51 2273
spec 4121 583 4122
spec 4116 17 4123
subst 4092 4095 4033 4113 4124
= 2508 3295
refl 2506
law 4127
subst 4126 844 3903 3927 4128
subst 4089 4090 4033 4125 4129
refl 2507
law 4131
subst 4088 2506 4033 4130 4132
subst 2510 4034 3942 4087 4133
subst 2510 3942 2512 4032 4134
subst 2510 2512 2503 3938 4135
+ 1035 51
= 169 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 286
all 4142
all 4143
* 1043 435
s 4145
+ 4146 1
+ 794 51
s 4148
* 4149 5
s 4150
= 4147 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 4145
= 17 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
imp 4164 89
imp 4144 4165
imp 4166 89
imp 4167 89
imp 247 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
= 169 2374
imp 4177 89
all 4178
imp 4179 89
imp 4180 286
all 4181
all 4182
s 4137
* 4184 5
s 4185
= 633 4186
imp 4187 89
all 4188
imp 4189 89
* 1 4186
+ 4191 127
= 17 4192
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 4190 4197
imp 4198 89
imp 4199 89
imp 4183 4200
imp 4201 89
imp 4202 89
imp 247 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
= 2609 4148
imp 4212 89
all 4213
imp 4214 89
imp 4215 191
+ 4148 1
= 4217 894
imp 4218 89
all 4219
imp 4220 89
+ 1156 51
+ 4222 112
= 4223 1119
+ 2440 51
= 169 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 286
all 4230
all 4231
s 2366
* 4233 5
s 4234
= 633 4235
imp 4236 89
all 4237
imp 4238 89
* 1 4235
+ 4240 127
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4239 4246
imp 4247 89
imp 4248 89
imp 4232 4249
imp 4250 89
imp 4251 89
imp 247 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 1618
imp 4261 89
imp 4262 89
imp 2657 4263
imp 4264 89
imp 4265 89
imp 4224 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4221 4280
imp 4281 89
imp 4216 4282
imp 4283 89
imp 4284 3016
imp 4285 89
imp 4286 89
imp 4211 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
+ 1148 51
= 169 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 286
all 4301
all 4302
s 4222
* 4304 5
s 4305
= 633 4306
imp 4307 89
all 4308
imp 4309 89
* 1 4306
+ 4311 127
= 17 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
imp 4310 4317
imp 4318 89
imp 4319 89
imp 4303 4320
imp 4321 89
imp 4322 89
imp 247 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
= 2719 2363
imp 4332 89
all 4333
imp 4334 89
imp 4335 191
+ 2363 1
= 4337 1035
imp 4338 89
all 4339
imp 4340 89
+ 2374 112
= 4342 1148
+ 2622 51
= 169 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 286
all 4349
all 4350
+ 2289 51
s 4352
* 4353 5
s 4354
= 633 4355
imp 4356 89
all 4357
imp 4358 89
* 1 4355
+ 4360 127
= 17 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 4359 4366
imp 4367 89
imp 4368 89
imp 4351 4369
imp 4370 89
imp 4371 89
imp 247 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 1618
imp 4381 89
imp 4382 89
imp 2767 4383
imp 4384 89
imp 4385 89
imp 4343 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4341 4400
imp 4401 89
imp 4336 4402
imp 4403 89
= 761 59
imp 4405 89
imp 4404 4406
imp 4407 89
imp 4408 89
imp 4331 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
= 169 4222
imp 4418 89
all 4419
imp 4420 89
imp 4421 286
all 4422
all 4423
* 1511 583
s 4425
+ 4426 1
s 2363
* 4428 5
s 4429
= 4427 4430
imp 4431 89
all 4432
imp 4433 89
* 1 4430
+ 4435 4425
= 17 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4434 4441
imp 4442 89
imp 4443 89
imp 4424 4444
imp 4445 89
imp 4446 89
imp 247 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
+ 761 51
= 2429 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 191
+ 4456 1
= 4462 794
imp 4463 89
all 4464
imp 4465 89
+ 4137 112
= 4467 1156
= 169 4352
imp 4469 89
all 4470
imp 4471 89
imp 4472 286
all 4473
all 4474
s 4296
* 4476 5
s 4477
= 633 4478
imp 4479 89
all 4480
imp 4481 89
* 1 4478
+ 4483 127
= 17 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4482 4489
imp 4490 89
imp 4491 89
imp 4475 4492
imp 4493 89
imp 4494 89
imp 247 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 1618
imp 4504 89
imp 4505 89
imp 2475 4506
imp 4507 89
imp 4508 89
imp 4468 4509
imp 4510 89
imp 4511 89
all 4512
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
imp 4466 4523
imp 4524 89
imp 4461 4525
imp 4526 89
* 2508 1
= 583 4528
imp 4527 4529
imp 4455 4530
imp 4417 4531
= 2918 4137
imp 4533 89
all 4534
imp 4535 89
imp 4536 191
+ 4137 1
= 4538 1156
imp 4539 89
all 4540
imp 4541 89
+ 4296 112
= 4543 1111
+ 2732 51
= 169 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 286
all 4550
all 4551
s 4225
* 4553 5
s 4554
= 633 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 127
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4552 4569
imp 4570 89
imp 4571 89
imp 247 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 1618
imp 4581 89
imp 4582 89
imp 2966 4583
imp 4584 89
imp 4585 89
imp 4544 4586
imp 4587 89
imp 4588 89
all 4589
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
imp 4542 4600
imp 4601 89
imp 4537 4602
imp 4603 89
= 794 59
imp 4605 89
imp 4604 4606
imp 4607 89
imp 4608 89
imp 2402 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4284 3015
imp 4211 4618
imp 4617 4619
all 4620
= 3032 4222
imp 4622 89
all 4623
imp 4624 89
imp 4625 191
+ 4222 1
= 4627 1119
imp 4628 89
all 4629
imp 4630 89
+ 2366 112
= 4632 2289
+ 2931 51
= 169 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 286
all 4639
all 4640
s 4344
* 4642 5
s 4643
= 633 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 127
= 17 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
imp 4657 89
imp 4641 4658
imp 4659 89
imp 4660 89
imp 247 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 1618
imp 4670 89
imp 4671 89
imp 3080 4672
imp 4673 89
imp 4674 89
imp 4633 4675
imp 4676 89
imp 4677 89
all 4678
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
imp 4631 4689
imp 4690 89
imp 4626 4691
imp 4692 89
imp 4693 2069
imp 4694 89
imp 4695 89
imp 4503 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4404 2130
imp 4331 4705
imp 4704 4706
all 4707
all 4708
spec 3260 3901 3261
spec 4709 435 4710
spec 4621 2506 4711
spec 4532 1 4712
mp 4295 4713 2273
imp 582 286
all 4715
all 4716
s 2161
= 4427 4718
imp 4719 89
all 4720
imp 4721 89
* 1 4718
+ 4723 4425
= 17 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4722 4729
imp 4730 89
imp 4731 89
imp 4717 4732
imp 4733 89
imp 4734 89
imp 247 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
subst 3910 3901 3903 3909 3925
subst 3905 3903 3901 4744 3927
= 736 1513
imp 4746 89
all 4747
imp 4748 89
+ 1518 112
= 17 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 89
imp 1510 4758
imp 4759 89
imp 4760 89
imp 247 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
* 1511 112
s 4770
+ 4771 1
= 4772 1589
imp 4773 89
all 4774
imp 4775 89
+ 1594 4770
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
imp 1586 4785
imp 4786 89
imp 4787 89
imp 247 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4769 4796
spec 884 583 2273
spec 4797 17 4798
mp 1070 4799 2273
subst 4743 844 3901 4745 4800
mp 4176 4714 4801
mp 2426 4802 2273
subst 2505 2507 2503 4136 4803
mp 2504 2273 4804
intro 4805
gen 4806
mp 2428 2502 4807
intro 4808
dne 4809
mp 2351 2273 4810
intro 4811
gen 4812
mp 2277 2350 4813
intro 4814
dne 4815
mp 2275 2273 4816
intro 4817
gen 4818
mp 2272 2274 4819
intro 4820
dne 4821
intro 4822
intro 4823
intro 4824
gen 4825
gen 4826
gen 4827
gen 4828
gen 4829
intro 4830
imp 1460 89
* 17 369
+ 2237 4833
+ 70 4833
= 4834 4835
* 17 632
+ 4837 1
+ 148 1
= 4838 4839
= 4837 148
imp 4840 4841
* 112 634
+ 4843 1
= 4844 8
= 4843 5
imp 4845 4846
all 4847
spec 40 2237 2273
spec 4848 70 4849
spec 4842 4833 4850
* 112 632
+ 4837 4852
= 4853 1
* 18 369
+ 112 17
* 4856 632
= 4857 1
* 632 17
* 193 112
+ 148 4852
= 4860 4861
= 1 435
= 1 4079
mp 2227 2273 2273
intro 4865
intro 4866
mp 2235 2273 4867
intro 4868
dne 4869
= 2829 5
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
= 8 583
imp 4876 89
all 4877
imp 4878 89
imp 4875 4879
spec 1316 127 2273
spec 4880 112 4881
mp 4832 4882 2273
mp 1466 4870 4883
refl 113
law 4885
subst 4864 113 127 4884 4886
refl 127
law 4888
subst 4863 127 113 4887 4889
s 4079
* 4891 112
= 4892 1
+ 17 3280
+ 3939 4894
= 1 4861
= 4861 1
+ 3939 4833
+ 3957 4852
= 4899 3959
= 4852 1
+ 51 112
* 17 4902
+ 51 127
* 112 4904
= 4905 1
* 17 51
+ 4907 3280
* 112 51
* 112 127
+ 4909 4910
+ 1 4910
= 4911 4912
spec 53 17 2273
refl 4908
law 4915
subst 4913 4907 17 4914 4916
* 112 302
+ 4909 324
= 4918 4919
spec 3999 51 4000
spec 4920 112 4921
subst 4906 4908 4894 4917 4922
= 4852 324
= 632 1
+ 112 51
+ 1 127
= 128 4927
spec 15 112 2273
spec 4928 51 4929
+ 127 51
= 1 4931
= 4931 1
+ 112 0
s 4934
+ 127 0
s 4936
= 4937 193
add0 112
law 4939
refl 4935
law 4941
subst 4938 4934 112 4940 4942
addS 112 0
law 4944
subst 4933 4935 369 4943 4945
refl 4926
law 4947
subst 4932 4926 369 4946 4948
subst 4925 4926 4902 4930 4949
refl 4833
law 4951
subst 4924 369 4902 4950 4952
subst 4901 4903 4894 4923 4953
refl 4898
law 4955
subst 4900 4833 4894 4954 4956
+ 1 4852
= 4861 4958
refl 4835
law 4960
subst 4959 70 3939 3973 4961
subst 4897 4898 4895 4957 4962
subst 4896 4835 4895 4963 4961
+ 1 112
+ 51 4965
* 4966 17
+ 5 127
+ 51 4968
* 4969 112
= 4970 1
+ 3939 3280
+ 17 4972
+ 112 3959
+ 3957 113
= 4974 4975
+ 127 8
+ 5 128
= 4977 4978
all 4979
spec 34 17 2273
spec 4980 3939 4981
spec 4976 3280 4982
* 4965 17
+ 4093 4984
* 4968 112
+ 4096 4986
= 4987 1
+ 17 4984
+ 112 4986
= 4990 113
= 4986 1
+ 3939 419
+ 3957 2503
= 4994 3959
* 1 127
= 3996 4996
spec 66 112 2273
spec 4997 17 4998
refl 4993
law 5000
subst 4995 419 3280 4999 5001
* 4968 1
+ 59 3996
= 5003 5004
spec 80 1 2273
spec 79 112 5006
spec 5005 17 5007
subst 4992 4993 4972 5002 5008
refl 4989
law 5010
subst 4991 4984 4972 5009 5011
+ 1 4986
= 4987 5013
refl 4985
law 5015
subst 5014 4093 17 4109 5016
subst 4988 4989 4973 5012 5017
* 4969 1
+ 55 5003
= 5019 5020
spec 4121 4965 4122
spec 5021 17 5022
subst 4971 4985 4973 5018 5023
subst 4971 4973 4895 4983 5024
= 4892 3295
s 113
= 4891 1
+ 4965 51
+ 4968 51
= 5030 1
+ 1 4902
+ 5 302
+ 51 8
= 5033 5034
spec 34 1 2273
spec 33 51 5036
spec 5035 112 5037
+ 1 4926
+ 5 4931
= 5040 8
refl 5039
law 5042
subst 5041 4926 4902 4930 5043
+ 4968 1
= 5045 4978
spec 23 1 2273
spec 22 112 5047
spec 5046 51 5048
subst 5031 5039 5032 5044 5049
subst 5031 5032 4966 5038 5050
s 4965
= 1 5030
+ 4965 0
s 5054
+ 4968 0
s 5056
= 5057 193
add0 4965
law 5059
refl 5055
law 5061
subst 5058 5054 4965 5060 5062
addS 4965 0
law 5064
subst 5031 5055 5052 5063 5065
refl 5029
law 5067
subst 5053 5029 5052 5066 5068
= 4891 193
spec 4928 1 4929
refl 5027
law 5072
subst 5070 113 4965 5071 5073
subst 5028 5052 5029 5069 5074
subst 5028 5029 4966 5051 5075
* 5027 17
refl 5077
law 5078
subst 5026 5027 4966 5076 5079
subst 4893 4967 4895 5025 5080
subst 4893 4895 4835 4964 5081
subst 4862 113 127 4890 5082
* 634 112
= 1 5084
= 18 0
imp 1648 5086
+ 583 435
* 59 5088
= 5089 17
imp 5090 89
imp 999 5091
imp 5092 89
imp 5093 89
imp 1614 5094
imp 5095 89
imp 5096 89
imp 1685 5097
imp 5098 89
imp 5099 89
imp 1650 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 638 5114
imp 5115 89
imp 5087 5116
imp 5117 89
= 2829 435
imp 5119 89
all 5120
imp 5121 89
imp 5122 3564
= 2228 583
imp 5124 89
all 5125
imp 5126 89
+ 761 112
= 5128 794
= 902 1159
imp 5130 89
all 5131
imp 5132 89
+ 1164 435
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
imp 1155 5142
imp 5143 89
imp 5144 89
imp 247 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 2608 3571
imp 5154 89
imp 5155 89
imp 5153 5156
imp 5157 89
imp 5158 89
imp 5129 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5127 5173
imp 5174 89
imp 5123 5175
imp 5176 89
s 844
+ 5178 1
= 5179 634
imp 5180 89
all 5181
imp 5182 89
imp 5183 191
= 902 844
imp 5185 89
all 5186
imp 5187 89
+ 903 112
= 5189 1043
= 169 2297
imp 5191 89
all 5192
imp 5193 89
imp 5194 286
all 5195
all 5196
s 1157
* 5198 5
s 5199
= 902 5200
imp 5201 89
all 5202
imp 5203 89
* 1 5200
+ 5205 435
= 17 5206
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
imp 5204 5211
imp 5212 89
imp 5213 89
imp 5197 5214
imp 5215 89
imp 5216 89
imp 247 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
= 633 1660
imp 5226 89
all 5227
imp 5228 89
+ 1665 127
= 17 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5229 5235
imp 5236 89
imp 5237 89
imp 1657 5238
imp 5239 89
imp 5240 89
imp 247 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 1618
imp 5250 89
imp 5251 89
imp 5225 5252
imp 5253 89
imp 5254 89
imp 5190 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5188 5269
imp 5270 89
imp 5184 5271
imp 5272 89
* 1 632
= 5084 5274
imp 5273 5275
imp 5177 5276
imp 1101 1461
imp 1184 1544
imp 5279 89
imp 5280 89
imp 1147 5281
imp 5282 89
imp 5283 89
imp 1110 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 1108 5298
imp 5299 89
imp 5278 5300
imp 5301 89
s 938
+ 5303 1
= 5304 844
imp 5305 89
all 5306
imp 5307 89
imp 5308 191
= 2829 938
imp 5310 89
all 5311
imp 5312 89
+ 1043 112
= 5314 1511
= 902 3406
imp 5316 89
all 5317
imp 5318 89
+ 3411 435
= 17 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 5327 89
imp 3403 5328
imp 5329 89
imp 5330 89
imp 247 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
= 633 5200
imp 5340 89
all 5341
imp 5342 89
+ 5205 127
= 17 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5343 5349
imp 5350 89
imp 5351 89
imp 5197 5352
imp 5353 89
imp 5354 89
imp 247 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 1618
imp 5364 89
imp 5365 89
imp 5339 5366
imp 5367 89
imp 5368 89
imp 5315 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5313 5383
imp 5384 89
imp 5309 5385
imp 5386 89
* 1 634
= 973 5388
imp 5387 5389
imp 5302 5390
all 5391
= 2278 112
imp 5393 89
all 5394
imp 5395 89
imp 5396 1461
= 113 761
imp 5398 89
all 5399
imp 5400 89
= 1771 1035
imp 2324 1823
imp 5403 89
imp 5404 89
imp 5402 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5401 5419
imp 5420 89
imp 5397 5421
imp 5422 89
s 903
+ 5424 1
= 5425 369
imp 5426 89
all 5427
imp 5428 89
imp 5429 191
= 736 903
imp 5431 89
all 5432
imp 5433 89
= 1912 1476
= 902 3501
imp 5436 89
all 5437
imp 5438 89
+ 3506 435
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 89
imp 3498 5448
imp 5449 89
imp 5450 89
imp 247 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 1951
imp 5460 89
imp 5461 89
imp 5435 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5434 5476
imp 5477 89
imp 5430 5478
imp 5479 89
= 939 2162
imp 5480 5481
imp 5423 5482
all 5483
all 5484
spec 2168 127 2273
spec 5485 112 5486
spec 5392 17 5487
spec 5277 18 5488
mp 2201 5489 2273
= 2829 634
imp 5491 89
all 5492
imp 5493 89
imp 5494 191
= 902 583
imp 5496 89
all 5497
imp 5498 89
= 5189 794
imp 5153 5252
imp 5501 89
imp 5502 89
imp 5500 5503
imp 5504 89
imp 5505 89
all 5506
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
imp 5499 5517
imp 5518 89
imp 5495 5519
imp 5520 89
= 113 0
imp 5183 5522
+ 590 127
* 59 5524
= 5525 17
imp 5526 89
imp 999 5527
imp 5528 89
imp 5529 89
imp 5249 5530
imp 5531 89
imp 5532 89
imp 5225 5533
imp 5534 89
imp 5535 89
imp 5190 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5188 5550
imp 5551 89
imp 5523 5552
imp 5553 89
imp 5521 5554
imp 5177 5555
= 1097 844
imp 5557 89
all 5558
imp 5559 89
imp 5560 191
= 2829 590
imp 5562 89
all 5563
imp 5564 89
= 5314 894
imp 1147 5366
imp 5567 89
imp 5568 89
imp 5566 5569
imp 5570 89
imp 5571 89
all 5572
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
imp 5565 5583
imp 5584 89
imp 5561 5585
imp 5586 89
imp 5308 216
imp 5363 1692
imp 5589 89
imp 5590 89
imp 5339 5591
imp 5592 89
imp 5593 89
imp 5315 5594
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
imp 5605 89
all 5606
imp 5607 89
imp 5313 5608
imp 5609 89
imp 5588 5610
imp 5611 89
imp 5587 5612
imp 5302 5613
all 5614
= 2278 369
imp 5616 89
all 5617
imp 5618 89
imp 5619 191
= 736 761
imp 5621 89
all 5622
imp 5623 89
= 1912 1035
imp 2324 1951
imp 5626 89
imp 5627 89
imp 5625 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5624 5642
imp 5643 89
imp 5620 5644
imp 5645 89
imp 5429 216
imp 5459 2010
imp 5648 89
imp 5649 89
imp 5435 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5434 5664
imp 5665 89
imp 5647 5666
imp 5667 89
imp 5646 5668
imp 5423 5669
all 5670
all 5671
spec 2036 127 2273
spec 5672 112 5673
spec 5615 17 5674
spec 5556 5 5675
mp 2201 5676 2273
mp 2226 5677 2273
mp 5118 5490 5678
refl 4859
law 5680
subst 5085 4859 4855 5679 5681
subst 4858 4859 4835 5083 5682
+ 3957 4894
+ 5 5684
= 1 4857
+ 5 17
* 5687 4902
+ 17 112
* 5689 4904
= 5690 1
+ 5 3957
+ 5692 4894
+ 17 3274
+ 5694 1
+ 3274 1
+ 17 5696
= 5695 5697
+ 112 8
= 159 5699
all 5700
spec 23 5 2273
spec 5701 3957 5702
spec 5698 4894 5703
* 5 4902
+ 5705 4903
* 17 4904
+ 5707 4905
= 5708 1
+ 5692 4903
+ 5694 4905
= 5711 5695
refl 5710
law 5713
subst 5712 4903 4894 4923 5714
+ 1 4905
= 5708 5716
= 5707 1
+ 4010 3957
+ 4907 3274
+ 1 3274
= 5720 5721
spec 53 5 2273
refl 5719
law 5724
subst 5722 4010 5 5723 5725
* 17 302
+ 4907 70
= 5727 5728
all 3994
spec 74 5 2273
spec 5730 51 5731
spec 5729 112 5732
subst 5718 5719 5692 5726 5733
refl 5706
law 5735
subst 5717 5705 5692 5734 5736
subst 5709 5710 5693 5715 5737
* 5689 1
+ 70 324
= 5739 5740
* 135 1
+ 324 59
= 5742 5743
all 5744
spec 80 5 2273
spec 5745 17 5746
spec 5741 4902 5747
subst 5691 5706 5693 5738 5748
subst 5691 5693 5685 5704 5749
* 5687 369
* 5689 632
= 5752 5739
refl 5751
law 5754
subst 5753 369 4902 4950 5755
= 4857 5274
= 113 4965
spec 15 17 2273
spec 5758 5 5759
refl 4855
law 5761
subst 5757 18 5687 5760 5762
subst 4858 5751 5688 5756 5763
subst 4858 5688 5685 5750 5764
subst 5686 4855 5685 5765 5762
+ 5692 4833
+ 5694 4852
= 5768 5695
refl 5767
law 5770
subst 5769 4833 4894 4954 5771
= 4853 4958
= 4837 1
= 4837 70
refl 2237
law 5776
subst 5775 369 4902 4950 5777
subst 5774 5705 5692 5734 5778
refl 4834
law 5780
subst 5773 2237 5692 5779 5781
subst 4854 5767 5693 5772 5782
subst 4854 5693 5685 5704 5783
subst 4854 5685 4855 5766 5784
subst 4854 4855 4835 5683 5785
mp 4836 4851 5786
mp 2238 2273 5787
intro 5788
= 4837 64
= 1 112
imp 5122 191
imp 2608 1618
imp 5793 89
imp 5794 89
imp 5153 5795
imp 5796 89
imp 5797 89
imp 5129 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5127 5812
imp 5813 89
imp 5792 5814
imp 5815 89
imp 5816 191
imp 5122 5817
= 1097 17
imp 5819 89
all 5820
imp 5821 89
imp 5822 191
= 25 590
imp 5824 89
all 5825
imp 5826 89
= 1033 894
imp 1147 1735
imp 5829 89
imp 5830 89
imp 5828 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 5827 5845
imp 5846 89
imp 5823 5847
imp 5848 89
imp 5849 191
imp 5822 5850
all 5851
spec 1760 127 2273
spec 5852 112 5853
spec 5818 17 5854
mp 1460 5855 2273
mp 2201 5856 2273
refl 17
law 5858
subst 5791 17 0 5857 5859
* 0 5
= 5274 5861
= 1 17
imp 5521 191
imp 5494 5864
spec 5852 369 5853
spec 5865 5 5866
= 128 632
imp 5868 89
all 5869
imp 5870 89
= 2228 5
imp 5872 89
all 5873
imp 5874 89
imp 5875 4874
imp 5122 5876
= 1097 5
imp 5878 89
all 5879
imp 5880 89
imp 108 5881
imp 5822 5882
all 5883
spec 125 632 2273
spec 5884 112 5885
spec 5877 369 5886
mp 1460 5887 2273
spec 102 112 2273
mp 5871 5888 5889
mp 1572 5867 5890
mp 2226 5891 2273
refl 5
law 5893
subst 5863 5 0 5892 5894
* 0 632
= 5896 1
= 1 5861
spec 49 1 2273
refl 48
law 5900
subst 5898 48 0 5899 5901
* 0 4902
spec 49 4902 2273
= 5896 48
* 0 369
refl 5906
law 5907
subst 5905 369 4902 4950 5908
subst 5897 5903 0 5904 5909
subst 5897 0 48 5902 5910
subst 5862 0 5 5895 5911
subst 5790 0 17 5860 5912
mp 2238 2273 5913
intro 5914
mp 4832 5789 5915
intro 5916
dne 5917
intro 5918
intro 5919
intro 5920
gen 5921
gen 5922
gen 5923
gen 5924
gen 5925
mp 2246 4831 5926
intro 5927
imp 1765 89
= 902 5
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
= 8 435
imp 5935 89
all 5936
imp 5937 89
imp 5934 5938
spec 1316 112 2273
spec 5939 17 5940
mp 5929 5941 2273
= 4859 2237
= 736 905
imp 5944 89
all 5945
imp 5946 89
+ 910 112
= 17 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5947 5953
imp 5954 89
imp 5955 89
imp 901 5956
imp 5957 89
imp 5958 89
imp 247 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
spec 888 127 2273
= 5084 4837
* 844 127
= 5972 4843
imp 999 89
all 5974
spec 888 17 2273
* 938 435
* 127 844
= 5977 5978
= 69 193
imp 5980 89
all 5981
= 59 0
imp 5983 89
spec 198 59 2273
= 0 59
= 0 1
imp 5987 89
imp 315 5988
spec 189 0 2273
spec 5989 59 5990
= 302 148
imp 5992 89
all 5993
imp 5994 89
imp 315 5995
imp 564 5996
spec 322 5 2273
spec 5997 1 5998
imp 4769 315
spec 1726 583 2273
spec 6000 5 6001
mp 1820 6002 2273
mp 311 5999 6003
imp 2270 315
spec 1726 112 2273
spec 6005 1 6006
mp 999 6007 2273
mp 315 6004 6008
mp 319 5991 6009
= 1 69
refl 59
law 6012
subst 6011 59 0 2273 6013
mp 5986 6010 6014
intro 6015
mp 5984 5985 6016
* 903 583
* 435 938
= 6018 6019
* 6018 193
* 6019 193
= 6021 6022
* 1043 590
* 6024 193
* 583 903
* 6026 193
= 6025 6027
= 6024 6026
imp 6028 6029
* 1511 761
* 6031 193
= 6032 221
= 6031 5
imp 6033 6034
all 6035
spec 229 6018 2273
spec 6036 6019 6037
spec 6030 1 6038
* 6024 1
* 6026 1
= 6040 6041
* 6024 419
= 6043 1
* 69 583
* 903 6045
* 6019 69
* 419 590
* 1043 6048
= 6049 1
* 903 112
* 1043 127
= 6052 1
* 938 17
* 6054 5
* 6055 435
* 6051 17
* 6057 583
= 6058 1
* 5 2521
* 435 590
* 17 6061
* 5 6062
+ 6060 6063
* 6026 419
= 1 6065
= 6065 1
+ 435 6061
* 6068 3278
* 583 761
+ 583 6070
* 6071 3280
= 6072 1
* 435 3278
* 6061 3278
+ 6074 6075
* 583 3280
* 6070 3280
+ 6077 6078
= 6079 1
+ 6060 6075
* 112 583
* 17 6082
+ 6083 6078
+ 6083 1
= 6084 6085
= 6078 1
* 17 590
* 5 6088
* 435 6089
* 112 761
* 17 6091
* 583 6092
= 6093 1
* 435 6088
* 5 6095
* 583 6091
* 17 6097
= 6098 70
= 6097 1
* 2521 590
* 6082 1
* 112 4048
= 6102 6103
spec 3310 435 3311
spec 6104 590 6105
* 3340 590
* 583 112
* 6108 761
* 1 761
= 6109 6110
= 4048 3944
spec 66 435 2273
spec 6112 17 6113
refl 6107
law 6115
subst 6111 3340 2521 6114 6116
= 1 6109
* 6108 1
* 583 324
= 6119 6120
* 4050 1
* 590 59
= 6122 6123
all 6124
spec 86 435 2273
spec 6125 17 6126
spec 6121 590 6127
subst 6118 6107 6095 6128 6116
subst 6100 6107 6101 6117 6129
subst 6100 6101 6062 6106 6130
refl 6096
law 6132
subst 6099 6095 6062 6131 6133
* 5 435
* 6135 6088
= 4039 4049
spec 3287 435 3288
spec 6137 6088 6138
* 435 5
* 6140 6088
* 4094 6091
* 1 6091
= 6142 6143
spec 6112 5 6113
refl 6141
law 6146
subst 6144 6140 6135 6145 6147
= 1 6142
* 4094 1
* 583 70
= 6150 6151
spec 6125 5 6126
spec 6152 6088 6153
subst 6149 6141 6090 6154 6147
subst 6094 6141 6136 6148 6155
subst 6094 6136 6096 6139 6156
subst 6094 6096 6063 6134 6157
* 590 3278
* 435 6159
* 761 3280
* 583 6161
= 6162 4048
= 6161 1
* 590 17
* 5 6165
* 761 112
* 17 6167
= 6168 70
* 761 1
= 6170 6110
spec 66 590 2273
spec 6171 17 6172
refl 6166
law 6174
subst 6169 6165 6088 6173 6175
* 3947 17
* 17 761
* 6178 1
* 17 6170
= 6179 6180
spec 3287 590 3288
spec 6181 17 6182
* 4050 17
* 761 17
* 6185 112
= 6186 3295
spec 6171 5 6172
refl 6184
law 6189
subst 6187 4050 3947 6188 6190
= 1 6186
* 6185 1
* 761 70
= 6193 6194
* 794 5
* 6196 1
* 794 59
= 6197 6198
all 6199
spec 86 590 2273
spec 6200 5 6201
spec 6195 17 6202
subst 6192 6184 6159 6203 6190
subst 6164 6184 6177 6191 6204
subst 6164 6177 6166 6183 6205
subst 6164 6166 6089 6176 6206
refl 6160
law 6208
subst 6163 6159 6089 6207 6209
* 6070 1
* 583 6170
= 6211 6212
spec 6125 590 6126
spec 6213 3278 6214
subst 6087 6160 6090 6210 6215
subst 6087 6090 6063 6158 6216
refl 6081
law 6218
subst 6086 6075 6063 6217 6219
+ 1 6078
= 6079 6221
= 6077 1
* 5 3340
* 17 6108
= 6225 70
refl 6224
law 6227
subst 6226 3340 2521 6114 6228
* 6135 17
spec 6137 17 6138
* 6140 17
* 4094 112
= 6233 3295
refl 6232
law 6235
subst 6234 6140 6135 6145 6236
= 1 6233
spec 6152 17 6153
subst 6238 6232 6074 6239 6236
subst 6223 6232 6230 6237 6240
subst 6223 6230 6224 6231 6241
subst 6223 6224 6060 6229 6242
refl 6076
law 6244
subst 6222 6074 6060 6243 6245
subst 6080 6081 6064 6220 6246
* 6071 1
+ 4048 6211
= 6248 6249
+ 590 5
* 6251 1
+ 4053 59
= 6252 6253
all 6254
spec 80 435 2273
spec 6255 6061 6256
spec 6250 3278 6257
subst 6073 6076 6064 6247 6258
* 6068 69
* 6071 419
= 6261 6248
refl 6260
law 6263
subst 6262 69 3278 3298 6264
* 1 419
= 6065 6266
= 6026 1
* 435 4006
+ 51 761
* 583 6270
= 6271 1
* 435 51
+ 6273 6061
* 583 51
+ 6275 6070
+ 1 6070
= 6276 6277
spec 53 435 2273
refl 6274
law 6280
subst 6278 6273 435 6279 6281
* 583 302
+ 6275 4048
= 6283 6284
* 590 8
+ 4050 4053
= 6286 6287
all 6288
spec 74 435 2273
spec 6289 51 6290
spec 6285 590 6291
subst 6272 6274 6068 6282 6292
= 6026 4048
= 903 1
+ 1 761
= 2859 6296
spec 15 590 2273
spec 6297 51 6298
= 1 4456
= 4456 1
+ 761 0
s 6302
= 6303 193
add0 590
law 6305
refl 3914
law 6307
subst 6304 3913 590 6306 6308
addS 590 0
law 6310
subst 6301 3914 938 6309 6311
refl 2352
law 6313
subst 6300 2352 938 6312 6314
subst 6295 2352 4006 6299 6315
refl 6019
law 6317
subst 6294 938 4006 6316 6318
subst 6268 6269 6068 6293 6319
refl 6047
law 6321
subst 6267 6019 6068 6320 6322
subst 6067 6260 6069 6265 6323
subst 6067 6069 6064 6259 6324
subst 6066 6047 6064 6325 6322
+ 3278 6089
* 6327 435
+ 3280 6092
* 6329 583
= 6330 1
* 3278 435
* 6089 435
+ 6332 6333
* 3280 583
* 6092 583
+ 6335 6336
= 6337 1
+ 6060 6333
+ 6083 6336
= 6340 6085
= 6336 1
* 6088 435
* 5 6343
* 6091 583
* 17 6345
= 6346 70
= 6345 1
* 590 435
* 17 6349
* 761 583
* 112 6351
= 6352 324
spec 6171 435 6172
refl 6350
law 6355
subst 6353 6349 6061 6354 6356
* 6091 1
* 112 6170
= 6358 6359
spec 3310 590 3311
spec 6360 435 6361
subst 6348 6350 6062 6357 6362
refl 6344
law 6364
subst 6347 6343 6062 6363 6365
* 6092 1
* 17 6358
= 6367 6368
spec 3287 6088 3288
spec 6369 435 6370
subst 6342 6344 6063 6366 6371
refl 6339
law 6373
subst 6341 6333 6063 6372 6374
+ 1 6336
= 6337 6376
spec 3283 435 3289
refl 6334
law 6379
subst 6377 6332 6060 6378 6380
subst 6338 6339 6064 6375 6381
* 6329 1
+ 3281 6367
= 6383 6384
+ 4910 5
* 6386 1
* 4910 1
+ 6388 59
= 6387 6389
all 6390
spec 80 3278 2273
spec 6391 6089 6392
spec 6385 435 6393
subst 6331 6334 6064 6382 6394
= 6058 3944
= 6057 1
+ 17 6088
* 6398 5
+ 112 6091
* 6400 17
= 6401 1
* 6088 5
+ 69 6403
* 6091 17
+ 419 6405
= 6406 1
+ 3278 6403
+ 3280 6405
+ 3280 1
= 6409 6410
= 6405 1
* 17 3947
* 112 6178
= 6414 1
* 3278 590
spec 3283 590 3289
* 69 590
* 419 761
= 6419 6110
refl 6418
law 6421
subst 6420 69 3278 3298 6422
= 1 6419
spec 3305 590 3312
subst 6424 6418 6413 6425 6422
subst 6415 6418 6416 6423 6426
subst 6415 6416 6089 6417 6427
* 17 4050
* 112 6185
= 6430 324
refl 6429
law 6432
subst 6431 4050 3947 6188 6433
spec 6360 5 6361
subst 6412 6429 6413 6434 6435
subst 6412 6413 6089 6428 6436
refl 6408
law 6438
subst 6411 6403 6089 6437 6439
+ 1 6405
= 6406 6441
refl 6404
law 6443
subst 6442 69 3278 3298 6444
subst 6407 6408 6327 6440 6445
* 6400 1
+ 324 6358
= 6447 6448
spec 4083 6088 4084
spec 6449 5 6450
subst 6402 6404 6327 6446 6451
= 6057 3939
= 6051 1
* 4006 17
* 6270 112
= 6456 1
+ 4093 6165
+ 4096 6167
= 6459 1
+ 17 6165
+ 112 6167
= 6462 113
refl 6461
law 6464
subst 6463 6165 6088 6173 6465
+ 1 6167
= 6459 6467
refl 6458
law 6469
subst 6468 4093 17 4109 6470
subst 6460 6461 6398 6466 6471
* 6270 1
+ 55 6170
= 6473 6474
spec 4121 590 4122
spec 6475 17 6476
subst 6457 6458 6398 6472 6477
= 6051 3295
refl 6054
law 6480
subst 6479 938 4006 6316 6481
subst 6454 6455 6398 6478 6482
refl 6055
law 6484
subst 6453 6054 6398 6483 6485
subst 6397 6399 6327 6452 6486
refl 6056
law 6488
subst 6396 6055 6327 6487 6489
subst 6059 6328 6064 6395 6490
subst 6059 6064 6047 6326 6491
= 1 6058
* 1511 435
s 6494
+ 6495 1
= 6496 1589
imp 6497 89
all 6498
imp 6499 89
+ 1594 6494
= 17 6501
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 6500 6506
imp 6507 89
imp 6508 89
imp 1586 6509
imp 6510 89
imp 6511 89
imp 247 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
* 1476 583
s 6521
+ 6522 1
= 6523 1660
imp 6524 89
all 6525
imp 6526 89
+ 1665 6521
= 17 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6535 89
imp 1657 6536
imp 6537 89
imp 6538 89
imp 247 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
+ 938 127
= 6548 903
+ 1921 1
= 6550 903
imp 6551 89
all 6552
imp 6553 89
= 435 0
imp 6554 6555
= 2278 1043
imp 6557 89
all 6558
imp 6559 89
= 3490 1157
= 902 3616
imp 6562 89
all 6563
imp 6564 89
+ 3621 435
= 17 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6565 6571
imp 6572 89
imp 6573 89
imp 3613 6574
imp 6575 89
imp 6576 89
imp 247 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
* 59 794
= 6586 17
imp 6587 89
imp 999 6588
imp 6589 89
imp 6590 89
imp 3526 6591
imp 6592 89
imp 6593 89
imp 6585 6594
imp 6595 89
imp 6596 89
imp 6561 6597
imp 6598 89
imp 6599 89
all 6600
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
imp 6560 6611
imp 6612 89
imp 6556 6613
imp 6614 89
+ 1587 1
= 6616 1043
imp 6617 89
all 6618
imp 6619 89
= 583 0
imp 6620 6621
= 2429 1511
imp 6623 89
all 6624
imp 6625 89
= 3605 1120
= 902 3726
imp 6628 89
all 6629
imp 6630 89
+ 3731 435
= 17 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6631 6637
imp 6638 89
imp 6639 89
imp 3723 6640
imp 6641 89
imp 6642 89
imp 247 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
* 59 894
= 6652 17
imp 6653 89
imp 999 6654
imp 6655 89
imp 6656 89
imp 3641 6657
imp 6658 89
imp 6659 89
imp 6651 6660
imp 6661 89
imp 6662 89
imp 6627 6663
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
imp 6626 6677
imp 6678 89
imp 6622 6679
imp 6680 89
+ 903 435
= 6682 1043
* 1157 590
s 6684
+ 6685 1
= 6686 5200
imp 6687 89
all 6688
imp 6689 89
+ 5205 6684
= 17 6691
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 6690 6696
imp 6697 89
imp 6698 89
imp 5197 6699
imp 6700 89
imp 6701 89
imp 247 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
* 6051 1
* 6711 583
= 6712 6052
imp 5967 6713
imp 6547 6714
imp 6710 6715
imp 6683 6716
imp 6681 6717
+ 1658 1
= 6719 1511
imp 6720 89
all 6721
imp 6722 89
= 590 0
imp 6723 6724
= 2609 1476
imp 6726 89
all 6727
imp 6728 89
= 3715 2297
= 169 3053
imp 6731 89
all 6732
imp 6733 89
imp 6734 286
all 6735
all 6736
s 2740
* 6738 5
s 6739
= 902 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 435
= 17 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
imp 6753 89
imp 6737 6754
imp 6755 89
imp 6756 89
imp 247 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
* 59 1035
= 6766 17
imp 6767 89
imp 999 6768
imp 6769 89
imp 6770 89
imp 3751 6771
imp 6772 89
imp 6773 89
imp 6765 6774
imp 6775 89
imp 6776 89
imp 6730 6777
imp 6778 89
imp 6779 89
all 6780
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
imp 6729 6791
imp 6792 89
imp 6725 6793
imp 6794 89
+ 1043 583
= 6796 1511
* 1120 761
s 6798
+ 6799 1
= 6800 3406
imp 6801 89
all 6802
imp 6803 89
+ 3411 6798
= 17 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6804 6810
imp 6811 89
imp 6812 89
imp 3403 6813
imp 6814 89
imp 6815 89
imp 247 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
= 736 1045
imp 6825 89
all 6826
imp 6827 89
+ 1050 112
= 17 6829
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 6828 6834
imp 6835 89
imp 6836 89
imp 1042 6837
imp 6838 89
imp 6839 89
imp 247 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
= 3566 6494
imp 6848 6849
imp 5363 6850
imp 6824 6851
imp 6797 6852
imp 6795 6853
all 6854
+ 5198 1
= 6856 1476
imp 6857 89
all 6858
imp 6859 89
= 761 0
imp 6860 6861
= 2719 1157
imp 6863 89
all 6864
imp 6865 89
+ 2297 112
= 6867 2448
= 169 3164
imp 6869 89
all 6870
imp 6871 89
imp 6872 286
all 6873
all 6874
s 2939
* 6876 5
s 6877
= 902 6878
imp 6879 89
all 6880
imp 6881 89
* 1 6878
+ 6883 435
= 17 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 6882 6889
imp 6890 89
imp 6891 89
imp 6875 6892
imp 6893 89
imp 6894 89
imp 247 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
= 633 6740
imp 6904 89
all 6905
imp 6906 89
+ 6745 127
= 17 6908
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
imp 6907 6913
imp 6914 89
imp 6915 89
imp 6737 6916
imp 6917 89
imp 6918 89
imp 247 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
* 59 1156
= 6928 17
imp 6929 89
imp 999 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
imp 6935 89
imp 6903 6936
imp 6937 89
imp 6938 89
imp 6868 6939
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
imp 6866 6953
imp 6954 89
imp 6862 6955
imp 6956 89
+ 1511 590
= 6958 1476
imp 4769 1186
imp 3431 6960
imp 5459 6961
imp 6959 6962
imp 6957 6963
all 6964
all 6965
+ 3404 1
= 6967 1157
imp 6968 89
all 6969
imp 6970 89
= 794 0
imp 6971 6972
= 2918 1120
imp 6974 89
all 6975
imp 6976 89
+ 2448 112
= 6978 2630
s 3045
= 169 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 286
all 6985
all 6986
s 3053
* 6988 5
s 6989
= 902 6990
imp 6991 89
all 6992
imp 6993 89
* 1 6990
+ 6995 435
= 17 6996
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 6994 7001
imp 7002 89
imp 7003 89
imp 6987 7004
imp 7005 89
imp 7006 89
imp 247 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
= 633 6878
imp 7016 89
all 7017
imp 7018 89
+ 6883 127
= 17 7020
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 7019 7025
imp 7026 89
imp 7027 89
imp 6875 7028
imp 7029 89
imp 7030 89
imp 247 7031
imp 7032 89
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
* 59 1119
= 7040 17
imp 7041 89
imp 999 7042
imp 7043 89
imp 7044 89
imp 7039 7045
imp 7046 89
imp 7047 89
imp 7015 7048
imp 7049 89
imp 7050 89
imp 6979 7051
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
imp 7062 89
all 7063
imp 7064 89
imp 6977 7065
imp 7066 89
imp 6973 7067
imp 7068 89
imp 999 6587
imp 3526 7070
imp 6585 7071
imp 6561 7072
imp 7069 7073
all 7074
all 7075
all 7076
+ 3499 1
= 7078 1120
imp 7079 89
all 7080
imp 7081 89
imp 7082 1102
= 3032 2297
imp 7084 89
all 7085
imp 7086 89
+ 2630 112
= 7088 2740
s 3156
= 169 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 286
all 7095
all 7096
s 3164
* 7098 5
s 7099
= 902 7100
imp 7101 89
all 7102
imp 7103 89
* 1 7100
+ 7105 435
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7104 7111
imp 7112 89
imp 7113 89
imp 7097 7114
imp 7115 89
imp 7116 89
imp 247 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
= 633 6990
imp 7126 89
all 7127
imp 7128 89
+ 6995 127
= 17 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7129 7135
imp 7136 89
imp 7137 89
imp 6987 7138
imp 7139 89
imp 7140 89
imp 247 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 1190
imp 7150 89
imp 7151 89
imp 7125 7152
imp 7153 89
imp 7154 89
imp 7089 7155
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
imp 7166 89
all 7167
imp 7168 89
imp 7087 7169
imp 7170 89
imp 7083 7171
imp 7172 89
imp 3641 1443
imp 6651 7174
imp 6627 7175
imp 7173 7176
all 7177
all 7178
all 7179
all 7180
+ 3614 1
= 7182 583
imp 7183 89
all 7184
imp 7185 89
imp 7186 1102
= 1104 2448
imp 7188 89
all 7189
imp 7190 89
= 1109 2939
v n23
s 7193
= 169 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 286
all 7199
all 7200
s 6980
* 7202 5
s 7203
= 902 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 435
= 17 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
imp 7217 89
imp 7201 7218
imp 7219 89
imp 7220 89
imp 247 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 1193
imp 7230 89
imp 7231 89
imp 7192 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7191 7246
imp 7247 89
imp 7187 7248
imp 7249 89
= 1033 2297
imp 6765 1444
imp 7251 7252
imp 7250 7253
all 7254
all 7255
all 7256
all 7257
all 7258
spec 1453 903 2273
spec 7259 938 7260
spec 7181 435 7261
spec 7077 127 7262
spec 6966 6051 7263
spec 6855 6054 7264
spec 6718 5 7265
mp 6615 7266 2273
= 6682 1
s 5524
+ 761 435
s 7270
= 7271 193
refl 7269
law 7273
subst 7272 5524 761 2273 7274
+ 127 590
+ 51 7276
= 1 7271
= 7271 1
+ 7276 51
+ 435 761
+ 7281 51
= 7282 1
+ 127 4006
+ 435 302
+ 51 2228
= 7285 7286
+ 583 8
+ 5 1104
= 7288 7289
all 7290
spec 34 127 2273
spec 7291 51 7292
spec 7287 590 7293
+ 127 2352
+ 435 4456
= 7296 2228
refl 7295
law 7298
subst 7297 2352 4006 6299 7299
+ 7281 1
+ 435 2859
= 7301 7302
+ 583 5
+ 7304 1
= 7305 7288
all 7306
spec 23 127 2273
spec 7307 590 7308
spec 7303 51 7309
subst 7283 7295 7284 7300 7310
subst 7283 7284 7277 7294 7311
s 7276
= 1 7282
+ 7276 0
s 7315
+ 7281 0
s 7317
= 7318 193
add0 7276
law 7320
refl 7316
law 7322
subst 7319 7315 7276 7321 7323
addS 7276 0
law 7325
subst 7283 7316 7313 7324 7326
refl 7280
law 7328
subst 7314 7280 7313 7327 7329
spec 6297 127 6298
subst 7272 5524 7276 7331 7274
subst 7279 7313 7280 7330 7332
subst 7279 7280 7277 7312 7333
subst 7278 7269 7277 7334 7274
+ 4006 127
+ 6270 435
= 7337 1
+ 51 5524
+ 51 7270
= 7340 302
refl 7339
law 7342
subst 7341 5524 7276 7331 7343
+ 6270 1
+ 51 2859
= 7345 7346
+ 4117 1
= 7348 5034
all 7349
spec 23 51 2273
spec 7350 590 7351
spec 7347 127 7352
subst 7338 7339 7277 7344 7353
+ 1 435
= 6682 7355
refl 6548
law 7357
subst 7356 938 4006 6316 7358
subst 7268 7336 7277 7354 7359
subst 7268 7277 7269 7335 7360
subst 7268 7269 903 7275 7361
mp 6549 7267 7362
= 2829 1478
imp 7364 89
all 7365
imp 7366 89
+ 1483 583
= 17 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7367 7373
imp 7374 89
imp 7375 89
imp 1475 7376
imp 7377 89
imp 7378 89
imp 247 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
= 736 1159
imp 7388 89
all 7389
imp 7390 89
+ 1164 112
= 17 7392
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 7391 7397
imp 7398 89
imp 7399 89
imp 1155 7400
imp 7401 89
imp 7402 89
imp 247 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
* 1157 112
s 7412
+ 7413 1
= 7414 5200
imp 7415 89
all 7416
imp 7417 89
+ 5205 7412
= 17 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7418 7424
imp 7425 89
imp 7426 89
imp 5197 7427
imp 7428 89
imp 7429 89
imp 247 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7411 7438
spec 884 761 2273
spec 7439 112 7440
mp 7387 7441 2273
mp 6547 7363 7442
= 736 1478
imp 7444 89
all 7445
imp 7446 89
+ 1483 112
= 17 7448
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7447 7453
imp 7454 89
imp 7455 89
imp 1475 7456
imp 7457 89
imp 7458 89
imp 247 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
* 1476 112
s 7468
+ 7469 1
= 7470 1660
imp 7471 89
all 7472
imp 7473 89
+ 1665 7468
= 17 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7474 7480
imp 7481 89
imp 7482 89
imp 1657 7483
imp 7484 89
imp 7485 89
imp 247 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7467 7494
spec 884 590 2273
spec 7495 17 7496
mp 1796 7497 2273
mp 6520 7443 7498
mp 965 7499 2273
subst 6493 6056 6051 7500 6489
subst 6053 6056 6047 6492 7501
* 1043 1
= 6049 7503
= 5524 761
imp 2857 6621
imp 2889 6657
imp 7507 89
imp 7508 89
imp 2475 7509
imp 7510 89
imp 7511 89
imp 2865 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 2863 7526
imp 7527 89
imp 7506 7528
imp 7529 89
imp 2613 6724
imp 2681 6771
imp 7532 89
imp 7533 89
imp 2657 7534
imp 7535 89
imp 7536 89
imp 2621 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 2619 7551
imp 7552 89
imp 7531 7553
imp 7554 89
= 7270 794
= 1097 1159
imp 7557 89
all 7558
imp 7559 89
+ 1164 590
= 17 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7560 7566
imp 7567 89
imp 7568 89
imp 1155 7569
imp 7570 89
imp 7571 89
imp 247 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
* 324 590
= 7581 127
imp 5967 7582
imp 7387 7583
imp 7580 7584
imp 7556 7585
imp 7555 7586
imp 2723 6861
imp 2791 6933
imp 7589 89
imp 7590 89
imp 2767 7591
imp 7592 89
imp 7593 89
imp 2731 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 2729 7608
imp 7609 89
imp 7588 7610
imp 7611 89
+ 794 583
= 7613 894
= 2278 1122
imp 7615 89
all 7616
imp 7617 89
+ 1127 761
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 89
imp 1118 7627
imp 7628 89
imp 7629 89
imp 247 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
= 1185 435
imp 6848 7639
imp 1184 7640
imp 7638 7641
imp 7614 7642
imp 7612 7643
all 7644
imp 2922 6972
imp 2990 7045
imp 7647 89
imp 7648 89
imp 2966 7649
imp 7650 89
imp 7651 89
imp 2930 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 2928 7666
imp 7667 89
imp 7646 7668
imp 7669 89
+ 894 590
= 7671 1035
imp 4769 6587
imp 2560 7673
imp 2324 7674
imp 7672 7675
imp 7670 7676
all 7677
all 7678
= 894 0
imp 3036 7680
* 59 1148
= 7682 17
imp 7683 89
imp 999 7684
imp 7685 89
imp 7686 89
imp 3104 7687
imp 7688 89
imp 7689 89
imp 3080 7690
imp 7691 89
imp 7692 89
imp 3044 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
imp 3042 7707
imp 7708 89
imp 7681 7709
imp 7710 89
imp 999 6653
imp 2889 7712
imp 2475 7713
imp 2865 7714
imp 7711 7715
all 7716
all 7717
all 7718
= 3145 1119
imp 7720 89
all 7721
imp 7722 89
imp 7723 1102
+ 1119 1
= 7725 1148
imp 7726 89
all 7727
imp 7728 89
+ 2289 112
= 7730 2440
= 633 3055
imp 7732 89
all 7733
imp 7734 89
+ 3060 127
= 17 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7735 7741
imp 7742 89
imp 7743 89
imp 3052 7744
imp 7745 89
imp 7746 89
imp 247 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 1190
imp 7756 89
imp 7757 89
imp 3191 7758
imp 7759 89
imp 7760 89
imp 7731 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7729 7775
imp 7776 89
imp 7724 7777
imp 7778 89
imp 2681 1443
imp 2657 7780
imp 2621 7781
imp 7779 7782
all 7783
all 7784
all 7785
all 7786
+ 2448 1
= 7788 583
imp 7789 89
all 7790
imp 7791 89
imp 7792 1102
= 1104 1111
imp 7794 89
all 7795
imp 7796 89
= 1109 2622
= 169 7193
imp 7799 89
all 7800
imp 7801 89
imp 7802 286
all 7803
all 7804
* 6980 5
s 7806
= 902 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 435
= 17 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
imp 7820 89
imp 7805 7821
imp 7822 89
imp 7823 89
imp 247 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
all 7830
imp 7831 89
imp 7832 1193
imp 7833 89
imp 7834 89
imp 7798 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
all 7847
imp 7848 89
imp 7797 7849
imp 7850 89
imp 7793 7851
imp 7852 89
= 1033 1148
imp 2767 1444
imp 7854 7855
imp 7853 7856
all 7857
all 7858
all 7859
all 7860
all 7861
spec 1453 761 2273
spec 7862 590 7863
spec 7787 583 7864
spec 7719 127 7865
spec 7679 112 7866
spec 7645 17 7867
spec 7587 5 7868
mp 7530 7869 2273
mp 7505 7870 2273
mp 7387 7871 2273
mp 1796 7872 2273
mp 965 7873 2273
refl 6046
law 7875
subst 7504 6045 112 7874 7876
subst 6050 6051 6047 7502 7877
* 5 3940
* 17 6070
* 5 7880
+ 7879 7881
= 1 6049
* 6270 7879
+ 51 794
* 17 4035
* 7885 7886
= 7887 1
* 51 7879
* 761 7879
+ 7889 7890
* 51 7886
* 794 7886
+ 7892 7893
= 7894 1
+ 7879 7890
+ 7886 7893
+ 7886 1
= 7897 7898
= 7893 1
* 761 3940
* 5 7901
* 794 4035
* 17 7903
= 7904 70
= 7903 1
* 17 6351
* 794 590
* 112 7908
= 7909 324
* 794 1
* 1 794
= 7911 7912
spec 66 761 2273
spec 7913 583 7914
refl 7907
law 7916
subst 7910 6351 6070 7915 7917
* 6178 583
* 112 794
* 7920 1
* 112 7911
= 7921 7922
spec 3310 761 3311
spec 7923 583 7924
* 6185 583
* 794 112
* 7927 590
= 7928 3971
spec 7913 17 7914
refl 7926
law 7931
subst 7929 6185 6178 7930 7932
= 1 7928
* 7927 1
* 794 324
= 7935 7936
* 894 5
* 7938 1
* 894 59
= 7939 7940
all 7941
spec 86 761 2273
spec 7942 17 7943
spec 7937 583 7944
subst 7934 7926 7901 7945 7932
subst 7906 7926 7919 7933 7946
subst 7906 7919 7907 7925 7947
subst 7906 7907 7880 7918 7948
refl 7902
law 7950
subst 7905 7901 7880 7949 7951
* 5 761
* 7953 3940
* 17 794
* 7955 1
* 17 7911
= 7956 7957
spec 3287 761 3288
spec 7958 3940 7959
* 761 5
* 7961 3940
* 794 17
* 7963 4035
* 1 4035
= 7964 7965
spec 7913 5 7914
refl 7962
law 7968
subst 7966 7961 7953 7967 7969
= 1 7964
* 7963 1
* 794 70
= 7972 7973
spec 7942 5 7943
spec 7974 3940 7975
subst 7971 7962 7890 7976 7969
subst 7900 7962 7954 7970 7977
subst 7900 7954 7902 7960 7978
subst 7900 7902 7881 7952 7979
refl 7896
law 7981
subst 7899 7890 7881 7980 7982
+ 1 7893
= 7894 7984
spec 56 7879 2273
refl 7891
law 7987
subst 7985 7889 7879 7986 7988
subst 7895 7896 7882 7983 7989
* 7885 1
+ 55 7911
= 7991 7992
spec 4121 761 4122
spec 7993 7879 7994
subst 7888 7891 7882 7990 7995
* 6270 6045
* 7885 6048
= 7998 7991
= 6048 1
* 3278 583
spec 3283 583 3289
= 6048 3971
refl 6045
law 8004
subst 8003 69 3278 3298 8005
subst 8000 8001 7879 8002 8006
refl 7997
law 8008
subst 7999 6045 7879 8007 8009
* 1 6048
= 6049 8011
= 1043 1
+ 1 794
= 2615 8014
spec 15 761 2273
spec 8015 51 8016
= 1 4148
= 4148 1
+ 794 0
s 8020
= 8021 193
add0 761
law 8023
refl 6303
law 8025
subst 8022 6302 761 8024 8026
addS 761 0
law 8028
subst 8019 6303 903 8027 8029
refl 4456
law 8031
subst 8018 4456 903 8030 8032
subst 8013 4456 6270 8017 8033
subst 8012 903 6270 8034 7876
subst 6050 7997 7884 8010 8035
subst 6050 7884 7882 7996 8036
subst 7883 6046 7882 8037 7876
* 6071 3278
* 590 794
+ 590 8040
* 8041 3280
= 8042 1
* 583 3278
* 6070 3278
+ 8044 8045
* 590 3280
* 8040 3280
+ 8047 8048
= 8049 1
+ 7879 8045
+ 7886 8048
= 8052 7898
= 8048 1
* 5 6178
* 583 8055
* 17 7920
* 590 8057
= 8058 1
* 583 6178
* 5 8060
* 590 7920
* 17 8062
= 8063 70
= 8062 1
* 3940 761
spec 4062 761 4063
* 4094 761
* 4097 794
= 8069 7912
refl 8068
law 8071
subst 8070 4094 3940 4103 8072
= 1 8069
* 4097 1
* 590 324
= 8075 8076
* 7961 1
* 761 59
= 8078 8079
all 8080
spec 86 583 2273
spec 8081 17 8082
spec 8077 761 8083
subst 8074 8068 8060 8084 8072
subst 8065 8068 8066 8073 8085
subst 8065 8066 7880 8067 8086
refl 8061
law 8088
subst 8064 8060 7880 8087 8089
* 5 583
* 8091 6178
* 6088 1
* 17 4053
= 8093 8094
spec 3287 583 3288
spec 8095 6178 8096
* 3351 6178
* 6165 7920
* 1 7920
= 8099 8100
spec 4054 5 4055
refl 8098
law 8103
subst 8101 3351 8091 8102 8104
= 1 8099
* 6165 1
* 590 70
= 8107 8108
spec 8081 5 8082
spec 8109 6178 8110
subst 8106 8098 8056 8111 8104
subst 8059 8098 8092 8105 8112
subst 8059 8092 8061 8097 8113
subst 8059 8061 7881 8090 8114
* 761 3278
* 583 8116
* 794 3280
* 590 8118
= 8119 4053
= 8118 1
* 5 6185
* 17 7927
= 8123 70
refl 8122
law 8125
subst 8124 6185 6178 7930 8126
* 7953 17
spec 7958 17 7959
* 7961 17
* 7963 112
= 8131 3295
refl 8130
law 8133
subst 8132 7961 7953 7967 8134
= 1 8131
spec 7974 17 7975
subst 8136 8130 8116 8137 8134
subst 8121 8130 8128 8135 8138
subst 8121 8128 8122 8129 8139
subst 8121 8122 8055 8127 8140
refl 8117
law 8142
subst 8120 8116 8055 8141 8143
* 8040 1
* 590 7911
= 8145 8146
spec 8081 761 8082
spec 8147 3278 8148
subst 8054 8117 8056 8144 8149
subst 8054 8056 7881 8115 8150
refl 8051
law 8152
subst 8053 8045 7881 8151 8153
+ 1 8048
= 8049 8155
= 8047 1
* 5 4094
* 17 4097
= 8159 70
refl 8158
law 8161
subst 8160 4094 3940 4103 8162
* 8091 17
spec 8095 17 8096
* 3351 17
* 6165 112
= 8167 3295
refl 8166
law 8169
subst 8168 3351 8091 8102 8170
= 1 8167
spec 8109 17 8110
subst 8172 8166 8044 8173 8170
subst 8157 8166 8164 8171 8174
subst 8157 8164 8158 8165 8175
subst 8157 8158 7879 8163 8176
refl 8046
law 8178
subst 8156 8044 7879 8177 8179
subst 8050 8051 7882 8154 8180
* 8041 1
+ 4053 8145
= 8182 8183
+ 761 5
* 8185 1
+ 6170 59
= 8186 8187
all 8188
spec 80 583 2273
spec 8189 6070 8190
spec 8184 3278 8191
subst 8043 8046 7882 8181 8192
* 6071 69
* 8041 419
= 8195 8182
refl 8194
law 8197
subst 8196 69 3278 3298 8198
= 6043 6266
= 6024 1
* 6270 583
* 7885 590
= 8203 1
* 51 583
+ 8205 6351
* 51 590
+ 8207 7908
= 8208 1
+ 583 6351
+ 590 7908
= 8211 2530
refl 8210
law 8213
subst 8212 6351 6070 7915 8214
+ 1 7908
= 8208 8216
spec 56 583 2273
refl 8206
law 8219
subst 8217 8205 583 8218 8220
subst 8209 8210 6071 8215 8221
spec 7993 583 7994
subst 8204 8206 6071 8222 8223
= 6024 3971
refl 6018
law 8226
subst 8225 903 6270 8034 8227
subst 8201 8202 6071 8224 8228
* 6018 69
refl 8230
law 8231
subst 8200 6018 6071 8229 8232
subst 6044 8194 8039 8199 8233
subst 6044 8039 7882 8193 8234
subst 6044 7882 6046 8038 8235
subst 6044 6046 6047 7878 8236
subst 6042 69 193 2273 8237
mp 6023 6039 8238
mp 6020 2273 8239
intro 8240
gen 8241
mp 5982 6017 8242
intro 8243
dne 8244
mp 5979 2273 8245
intro 8246
gen 8247
mp 5975 5976 8248
intro 8249
dne 8250
mp 5973 2273 8251
intro 8252
gen 8253
mp 5969 5970 8254
intro 8255
dne 8256
mp 5971 2273 8257
intro 8258
gen 8259
mp 5969 5970 8260
intro 8261
dne 8262
mp 5943 2273 8263
intro 8264
gen 8265
mp 1769 5942 8266
intro 8267
dne 8268
mp 2163 2273 8269
intro 8270
= 642 2237
imp 2129 191
imp 1460 8273
= 2829 17
imp 8275 89
all 8276
imp 8277 89
imp 8278 191
= 25 583
imp 8280 89
all 8281
imp 8282 89
= 1033 794
imp 5153 1735
imp 8285 89
imp 8286 89
imp 8284 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
imp 8283 8301
imp 8302 89
imp 8279 8303
imp 8304 89
imp 8305 191
imp 8278 8306
all 8307
spec 1760 112 2273
spec 8308 17 8309
spec 8274 5 8310
mp 1765 8311 2273
mp 1844 8312 2273
subst 5863 5 0 8313 5894
* 632 0
* 1 369
= 8315 8316
= 1 5
imp 1648 191
imp 1685 1621
imp 8320 89
imp 8321 89
imp 1650 8322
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
imp 638 8336
imp 8337 89
imp 8319 8338
imp 8339 89
imp 8340 191
imp 1648 8341
= 5179 17
imp 8343 89
all 8344
imp 8345 89
imp 8346 191
= 25 844
imp 8348 89
all 8349
imp 8350 89
= 1033 1043
imp 5225 1735
imp 8353 89
imp 8354 89
imp 8352 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
imp 8351 8369
imp 8370 89
imp 8347 8371
imp 8372 89
imp 8373 191
imp 8346 8374
all 8375
spec 1760 369 2273
spec 8376 168 8377
spec 8342 1 8378
= 1644 6
imp 8380 89
all 8381
imp 8382 89
imp 5933 8383
spec 175 369 2273
spec 8384 17 8385
mp 1765 8386 2273
mp 1977 8379 8387
mp 2160 8388 2273
refl 1
law 8390
subst 8318 1 0 8389 8391
= 8315 1
* 0 168
= 1 5906
= 5906 1
+ 51 17
* 0 8397
spec 49 8397 2273
= 5906 48
= 369 1
+ 17 51
spec 5758 51 5759
= 1 4926
= 4926 1
+ 17 0
s 8406
= 4935 193
add0 17
law 8409
refl 8407
law 8411
subst 8408 8406 17 8410 8412
addS 17 0
law 8414
subst 8405 8407 168 8413 8415
refl 8402
law 8417
subst 8404 8402 168 8416 8418
subst 8401 8402 8397 8403 8419
refl 8394
law 8421
subst 8400 168 8397 8420 8422
subst 8396 8398 0 8399 8423
subst 8395 8394 0 8424 8422
* 4902 0
mul0 4902
law 8427
* 1 0
= 8315 8429
* 369 0
refl 8431
law 8432
subst 8430 369 4902 4950 8433
subst 8393 8426 0 8428 8434
subst 8393 0 8394 8425 8435
subst 8317 0 1 8392 8436
subst 8272 0 5 8314 8437
mp 2163 2273 8438
intro 8439
mp 5929 8271 8440
intro 8441
dne 8442
intro 8443
intro 8444
gen 8445
gen 8446
gen 8447
gen 8448
mp 2169 5928 8449
intro 8450
= 435 1
= 64 2503
= 2829 905
imp 8454 89
all 8455
imp 8456 89
+ 910 583
= 17 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8457 8463
imp 8464 89
imp 8465 89
imp 901 8466
imp 8467 89
imp 8468 89
imp 247 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
= 17 1
imp 6848 8478
imp 1070 8479
imp 4769 104
imp 1538 8481
all 8482
spec 1441 435 2273
spec 8483 5 8484
spec 8480 112 8485
mp 1094 8486 2273
mp 8477 8487 2273
subst 5863 5 112 8488 5894
= 3996 2503
imp 1101 2170
imp 1184 2177
imp 8492 89
imp 8493 89
imp 1147 8494
imp 8495 89
imp 8496 89
imp 1110 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
all 8509
imp 8510 89
imp 1108 8511
imp 8512 89
imp 8491 8513
imp 8514 89
imp 2528 191
imp 2560 1618
imp 8517 89
imp 8518 89
imp 2324 8519
imp 8520 89
imp 8521 89
imp 2536 8522
imp 8523 89
imp 8524 89
all 8525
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
imp 2534 8536
imp 8537 89
imp 8516 8538
imp 8539 89
imp 8540 104
imp 2584 8541
imp 2857 1461
imp 2889 1544
imp 8544 89
imp 8545 89
imp 2475 8546
imp 8547 89
imp 8548 89
imp 2865 8549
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
imp 2863 8563
imp 8564 89
imp 8543 8565
imp 8566 89
imp 2913 104
imp 8567 8568
all 8569
= 2609 112
imp 8571 89
all 8572
imp 8573 89
imp 8574 1461
= 113 894
imp 8576 89
all 8577
imp 8578 89
= 1771 1119
imp 2657 1823
imp 8581 89
imp 8582 89
imp 8580 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 8579 8597
imp 8598 89
imp 8575 8599
imp 8600 89
imp 8574 191
imp 2657 1848
imp 8603 89
imp 8604 89
imp 8580 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8579 8619
imp 8620 89
imp 8602 8621
imp 8622 89
imp 8623 104
imp 8601 8624
all 8625
all 8626
spec 1874 583 2273
spec 8627 435 8628
spec 8570 1 8629
spec 8542 17 8630
mp 2067 8631 2273
mp 8515 8632 2273
subst 8318 1 17 8633 8391
refl 419
law 8635
subst 8490 17 1 8634 8636
subst 8453 112 5 8489 8637
subst 8452 59 419 8638 2273
intro 8639
mp 2068 2273 2273
intro 8641
intro 8642
mp 2070 2273 8643
intro 8644
dne 8645
mp 2068 8640 8646
intro 8647
mp 2067 2273 2273
intro 8649
intro 8650
mp 2070 2273 8651
intro 8652
dne 8653
mp 2067 8648 8654
intro 8655
mp 2071 2273 2273
intro 8657
intro 8658
mp 2073 2273 8659
intro 8660
dne 8661
mp 2071 8656 8662
intro 8663
mp 1094 2273 2273
intro 8665
intro 8666
mp 2073 2273 8667
intro 8668
dne 8669
mp 1094 8664 8670
intro 8671
mp 2074 8672 2273
mp 2351 2273 8673
intro 8674
gen 8675
mp 2076 2273 8676
intro 8677
dne 8678
mp 2275 2273 8679
intro 8680
gen 8681
mp 2079 2273 8682
intro 8683
dne 8684
intro 8685
intro 8686
intro 8687
gen 8688
gen 8689
gen 8690
gen 8691
gen 8692
mp 2138 8451 8693
intro 8694
s 369
+ 8696 1
= 8697 17
imp 8698 89
all 8699
imp 8700 89
imp 8701 191
= 25 369
imp 8703 89
all 8704
imp 8705 89
= 1033 844
= 902 1923
imp 8708 89
all 8709
imp 8710 89
+ 1928 435
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 89
imp 1920 8720
imp 8721 89
imp 8722 89
imp 247 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 1735
imp 8732 89
imp 8733 89
imp 8707 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8706 8748
imp 8749 89
imp 8702 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
all 8755
imp 2041 8756
all 8757
imp 311 191
= 25 0
imp 8760 89
all 8761
imp 8762 89
= 1033 0
= 902 234
imp 8765 89
all 8766
imp 8767 89
+ 239 435
= 17 8769
imp 8770 89
all 8771
imp 8772 89
imp 8773 89
imp 8768 8774
imp 8775 89
imp 8776 89
imp 289 8777
imp 8778 89
imp 8779 89
imp 247 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 1735
imp 8789 89
imp 8790 89
imp 8764 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 8763 8805
imp 8806 89
imp 8759 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
all 8812
ind 2041
imp 315 890
imp 216 89
all 8816
imp 8817 89
= 892 0
imp 8788 1008
imp 8820 89
imp 8821 89
imp 8819 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8818 8836
imp 8837 89
imp 8815 8838
imp 8839 89
spec 8810 0 2273
imp 315 8840
spec 1031 0 2273
spec 8842 1 8843
imp 5988 315
imp 97 8845
spec 210 0 2273
spec 8846 1 8847
spec 97 1 2273
mp 97 8848 8849
refl 0
law 8851
subst 191 0 1 2273 8852
mp 191 2273 8853
intro 8854
mp 5988 8850 8855
mp 315 8844 8856
mp 8840 8841 8857
intro 8858
mp 8812 2273 8859
intro 8860
imp 315 1231
imp 8788 1880
imp 8863 89
imp 8864 89
imp 8819 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8818 8879
imp 8880 89
imp 8862 8881
imp 8882 89
spec 8810 51 2273
subst 8318 1 0 2273 8391
spec 1312 0 2273
subst 8883 0 1 8885 8886
mp 8883 8884 8887
intro 8888
mp 8812 2273 8889
intro 8890
mp 192 8861 8891
intro 8892
dne 8893
gen 8894
mp 8813 8814 8895
spec 198 1 2273
mp 192 8897 2273
= 1973 112
imp 8899 89
all 8900
imp 8901 89
imp 8902 191
= 113 632
imp 8904 89
all 8905
imp 8906 89
= 1771 938
imp 2007 1848
imp 8909 89
imp 8910 89
imp 8908 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8907 8925
imp 8926 89
imp 8903 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
= 633 17
imp 8933 89
all 8934
imp 8935 89
imp 8936 191
= 25 127
imp 8938 89
all 8939
imp 8940 89
= 1033 590
imp 1796 1735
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
imp 8941 8959
imp 8960 89
imp 8937 8961
imp 8962 89
imp 8963 89
all 8964
= 902 17
imp 8966 89
all 8967
imp 8968 89
imp 8969 191
= 25 435
imp 8971 89
all 8972
imp 8973 89
= 1033 761
imp 1503 1735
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
imp 8996 89
all 8997
imp 8998 89
spec 8999 1 2273
= 1644 127
imp 9001 89
all 9002
imp 9003 89
imp 9004 191
= 128 634
imp 9006 89
all 9007
imp 9008 89
= 1467 903
imp 1685 2108
imp 9011 89
imp 9012 89
imp 9010 9013
imp 9014 89
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9009 9027
imp 9028 89
imp 9005 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
= 902 369
imp 9035 89
all 9036
imp 9037 89
imp 9038 191
= 736 435
imp 9040 89
all 9041
imp 9042 89
= 1912 761
imp 1503 1951
imp 9045 89
imp 9046 89
imp 9044 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9043 9061
imp 9062 89
imp 9039 9063
imp 9064 89
imp 9065 89
all 9066
imp 8305 89
all 9068
imp 9069 89
spec 9070 6 2273
= 5179 435
imp 9072 89
all 9073
imp 9074 89
imp 9075 191
= 2228 844
imp 9077 89
all 9078
imp 9079 89
= 5128 1043
imp 5225 5795
imp 9082 89
imp 9083 89
imp 9081 9084
imp 9085 89
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9080 9098
imp 9099 89
imp 9076 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 9004 216
imp 1538 1692
imp 9107 89
imp 9108 89
imp 1685 9109
imp 9110 89
imp 9111 89
imp 9010 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9009 9126
imp 9127 89
imp 9106 9128
imp 9129 89
spec 9103 8 2273
= 5179 5
imp 9132 89
all 9133
imp 9134 89
imp 9135 5086
= 8 844
imp 9137 89
all 9138
imp 9139 89
= 892 1043
imp 965 5094
imp 9142 89
imp 9143 89
imp 5225 9144
imp 9145 89
imp 9146 89
imp 9141 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9140 9161
imp 9162 89
imp 9136 9163
imp 9164 89
subst 2524 112 168 2273 3270
= 902 112
imp 9167 89
all 9168
imp 9169 89
imp 9170 1461
= 113 435
imp 9172 89
all 9173
imp 9174 89
= 1771 761
imp 1503 1823
imp 9177 89
imp 9178 89
imp 9176 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9175 9193
imp 9194 89
imp 9171 9195
imp 9196 89
= 2829 127
imp 9198 89
all 9199
imp 9200 89
imp 9201 2170
= 128 583
imp 9203 89
all 9204
imp 9205 89
= 1467 794
imp 5153 2180
imp 9208 89
imp 9209 89
imp 9207 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9206 9224
imp 9225 89
imp 9202 9226
imp 9227 89
= 2829 632
imp 9229 89
all 9230
imp 9231 89
imp 9232 191
= 633 583
imp 9234 89
all 9235
imp 9236 89
= 1578 794
imp 5153 1621
imp 9239 89
imp 9240 89
imp 9238 9241
imp 9242 89
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9237 9255
imp 9256 89
imp 9233 9257
imp 9258 89
= 5179 632
imp 9260 89
all 9261
imp 9262 89
imp 9263 8760
= 633 844
imp 9265 89
all 9266
imp 9267 89
= 1578 1043
* 59 3375
= 9270 17
imp 9271 89
imp 999 9272
imp 9273 89
imp 9274 89
imp 1614 9275
imp 9276 89
imp 9277 89
imp 5225 9278
imp 9279 89
imp 9280 89
imp 9269 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9268 9295
imp 9296 89
imp 9264 9297
imp 9298 89
imp 9259 9299
imp 9228 9300
= 1097 435
imp 9302 89
all 9303
imp 9304 89
imp 9305 1461
= 2228 590
imp 9307 89
all 9308
imp 9309 89
= 5128 894
imp 2608 1544
imp 9312 89
imp 9313 89
imp 1147 9314
imp 9315 89
imp 9316 89
imp 9311 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
all 9329
imp 9330 89
imp 9310 9331
imp 9332 89
imp 9306 9333
imp 9334 89
= 1097 634
imp 9336 89
all 9337
imp 9338 89
imp 9339 191
= 902 590
imp 9341 89
all 9342
imp 9343 89
= 5189 894
imp 1147 5252
imp 9346 89
imp 9347 89
imp 9345 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9344 9362
imp 9363 89
imp 9340 9364
imp 9365 89
= 5304 634
imp 9367 89
all 9368
imp 9369 89
imp 9370 216
= 902 938
imp 9372 89
all 9373
imp 9374 89
= 5189 1511
imp 5249 1692
imp 9377 89
imp 9378 89
imp 5339 9379
imp 9380 89
imp 9381 89
imp 9376 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9375 9396
imp 9397 89
imp 9371 9398
imp 9399 89
imp 9366 9400
imp 9335 9401
all 9402
spec 5672 17 5673
spec 9403 5 9404
spec 9301 1 9405
mp 9197 9406 2273
mp 9065 9407 2273
subst 9165 168 112 9166 9408
mp 9130 9131 9409
intro 9410
mp 9105 2273 9411
intro 9412
gen 9413
mp 9067 9071 9414
intro 9415
dne 9416
mp 9034 2273 9417
intro 9418
gen 9419
mp 8965 9000 9420
intro 9421
dne 9422
mp 8932 2273 9423
intro 9424
gen 9425
mp 196 8898 9426
intro 9427
dne 9428
mp 8755 2273 9429
intro 9430
+ 270 1
= 9432 5
imp 9433 89
all 9434
imp 9435 89
imp 9436 1231
= 8 168
imp 9438 89
all 9439
imp 9440 89
= 892 634
= 169 1511
imp 9443 89
all 9444
imp 9445 89
imp 9446 286
all 9447
all 9448
* 5424 5
s 9450
= 902 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 435
= 17 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
imp 9464 89
imp 9449 9465
imp 9466 89
imp 9467 89
imp 247 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 9473 89
all 9474
imp 9475 89
imp 9476 1880
imp 9477 89
imp 9478 89
imp 9442 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
imp 9441 9493
imp 9494 89
imp 9437 9495
imp 9496 89
spec 8753 51 2273
= 8697 5
imp 9499 89
all 9500
imp 9501 89
imp 9502 1231
= 8 369
imp 9504 89
all 9505
imp 9506 89
= 892 844
imp 8731 1880
imp 9509 89
imp 9510 89
imp 9508 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9507 9525
imp 9526 89
imp 9503 9527
imp 9528 89
spec 1312 6 2273
subst 9529 0 1 8885 9530
mp 9497 9498 9531
intro 9532
mp 8755 2273 9533
intro 9534
mp 192 9431 9535
intro 9536
dne 9537
gen 9538
intro 9539
gen 9540
mp 8758 8896 9541
mp 2042 8695 9542
intro 9543
= 112 17
imp 9545 89
= 17 112
imp 9547 89
= 112 1
imp 9549 89
= 633 5
imp 9551 89
all 9552
imp 9553 89
imp 9550 9554
imp 706 9555
spec 210 17 2273
spec 9556 112 9557
mp 1770 9558 5942
subst 5791 17 112 2273 5859
mp 9545 2273 9560
intro 9561
mp 9548 9559 9562
+ 632 5
= 9564 435
imp 9565 5556
+ 634 17
= 9567 583
imp 9568 5614
all 9569
+ 844 17
= 9571 590
= 5425 938
imp 9573 89
all 9574
imp 9575 89
imp 9576 216
= 1097 903
imp 9578 89
all 9579
imp 9580 89
= 3395 1476
imp 3431 1692
imp 9583 89
imp 9584 89
imp 5459 9585
imp 9586 89
imp 9587 89
imp 9582 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9581 9602
imp 9603 89
imp 9577 9604
imp 9605 89
imp 3455 9606
imp 2584 9607
imp 9572 9608
all 9609
all 9610
= 1455 761
= 2429 127
imp 9613 89
all 9614
imp 9615 89
imp 9616 1461
= 128 794
imp 9618 89
all 9619
imp 9620 89
= 1467 1156
imp 2475 1547
imp 9623 89
imp 9624 89
imp 9622 9625
imp 9626 89
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9621 9639
imp 9640 89
imp 9617 9641
imp 9642 89
= 2429 632
imp 9644 89
all 9645
imp 9646 89
imp 9647 191
= 633 794
imp 9649 89
all 9650
imp 9651 89
= 1578 1156
imp 2475 1621
imp 9654 89
imp 9655 89
imp 9653 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9652 9670
imp 9671 89
imp 9648 9672
imp 9673 89
= 6550 632
imp 9675 89
all 9676
imp 9677 89
imp 9678 216
= 633 1043
imp 9680 89
all 9681
imp 9682 89
= 1578 1157
imp 6585 1695
imp 9685 89
imp 9686 89
imp 9684 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9683 9701
imp 9702 89
imp 9679 9703
imp 9704 89
imp 9674 9705
imp 9643 9706
imp 9612 9707
all 9708
all 9709
all 9710
spec 1723 127 2273
spec 9711 112 9712
spec 9611 1 9713
spec 9570 17 9714
spec 9566 5 9715
mp 1908 9716 2273
mp 2201 9717 2273
mp 2226 9718 2273
mp 5118 2273 9719
intro 9720
gen 9721
mp 1910 9563 9722
intro 9723
dne 9724
mp 2031 2273 9725
intro 9726
= 1 18
= 13 51
= 736 112
imp 9730 89
all 9731
imp 9732 89
imp 9733 1231
= 113 112
imp 9735 89
all 9736
imp 9737 89
= 1771 583
imp 1820 1288
imp 9740 89
imp 9741 89
imp 1070 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9738 9759
imp 9760 89
imp 9734 9761
imp 9762 89
imp 9733 1461
imp 1070 1823
imp 9765 89
imp 9766 89
imp 9739 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9738 9781
imp 9782 89
imp 9764 9783
imp 9784 89
= 633 127
imp 9786 89
all 9787
imp 9788 89
imp 9789 2170
= 128 127
imp 9791 89
all 9792
imp 9793 89
= 1467 590
imp 1796 2180
imp 9796 89
imp 9797 89
imp 9795 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9794 9812
imp 9813 89
imp 9790 9814
imp 9815 89
imp 9789 191
imp 1796 2108
imp 9818 89
imp 9819 89
imp 9795 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9794 9834
imp 9835 89
imp 9817 9836
imp 9837 89
imp 9838 8478
imp 9816 9839
= 902 435
imp 9841 89
all 9842
imp 9843 89
imp 9844 1461
= 2228 435
imp 9846 89
all 9847
imp 9848 89
= 5128 761
imp 1503 9314
imp 9851 89
imp 9852 89
imp 9850 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 9849 9867
imp 9868 89
imp 9845 9869
imp 9870 89
imp 9844 191
imp 1503 5795
imp 9873 89
imp 9874 89
imp 9850 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9849 9889
imp 9890 89
imp 9872 9891
imp 9892 89
imp 9893 104
imp 9871 9894
all 9895
= 2829 112
imp 9897 89
all 9898
imp 9899 89
imp 9900 1461
= 113 583
imp 9902 89
all 9903
imp 9904 89
= 1771 794
imp 5153 1823
imp 9907 89
imp 9908 89
imp 9906 9909
imp 9910 89
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9905 9923
imp 9924 89
imp 9901 9925
imp 9926 89
imp 9900 191
imp 5153 1848
imp 9929 89
imp 9930 89
imp 9906 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
all 9943
imp 9944 89
imp 9905 9945
imp 9946 89
imp 9928 9947
imp 9948 89
imp 9949 104
imp 9927 9950
all 9951
all 9952
spec 1874 17 2273
spec 9953 17 9954
spec 9896 5 9955
spec 9840 51 9956
= 7 127
imp 9958 89
all 9959
imp 9960 89
imp 9961 2170
= 1467 127
imp 1258 2180
imp 9964 89
imp 9965 89
imp 9963 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 706 9980
imp 9981 89
imp 9962 9982
imp 9983 89
subst 9984 112 17 2273 2273
mp 9785 9957 9985
spec 1901 17 2273
mp 9763 9986 9987
subst 5863 5 51 9988 5894
= 302 51
imp 1642 191
imp 1572 9991
spec 8308 168 8309
spec 9992 1 9993
= 7 632
imp 9995 89
all 9996
imp 9997 89
subst 2524 112 17 2273 3270
spec 92 168 2273
subst 9998 17 112 9999 10000
mp 1906 9994 10001
mp 1972 10002 2273
subst 8318 1 0 10003 8391
add0 51
law 10005
subst 9990 0 1 10004 10006
subst 9729 51 5 9989 10007
refl 8
law 10009
subst 9728 8 51 10008 10010
imp 9998 1231
= 1578 127
imp 1614 1288
imp 10014 89
imp 10015 89
imp 1258 10016
imp 10017 89
imp 10018 89
imp 10013 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 9554 10033
imp 10034 89
imp 10012 10035
imp 10036 89
= 369 193
refl 168
law 10039
subst 10038 17 112 9999 10040
spec 1901 168 2273
subst 10037 168 369 10041 10042
subst 8340 51 8 10011 10043
mp 2031 2273 10044
intro 10045
mp 9546 9727 10046
intro 10047
dne 10048
mp 2031 2273 10049
intro 10050
= 13 0
= 2 0
= 113 369
imp 10054 89
all 10055
imp 10056 89
imp 706 5933
imp 1460 10058
imp 108 4874
imp 8278 10060
all 10061
spec 125 369 2273
spec 10062 17 10063
spec 10059 168 10064
mp 1765 10065 2273
spec 102 17 2273
mp 10057 10066 10067
mp 1906 9994 10068
mp 1972 10069 2273
subst 8318 1 0 10070 8391
add0 0
law 10072
subst 10053 0 1 10071 10073
subst 10052 0 5 8314 10074
subst 9728 8 0 10075 10010
= 1644 5
imp 10077 89
all 10078
imp 10079 89
imp 10080 890
= 8 634
imp 10082 89
all 10083
imp 10084 89
= 892 903
imp 1685 1008
imp 10087 89
imp 10088 89
imp 10086 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10085 10103
imp 10104 89
imp 10081 10105
imp 10106 89
imp 10080 10107
spec 1031 369 2273
spec 10108 168 10109
mp 1977 10110 8387
subst 8340 0 8 10076 10111
mp 2031 2273 10112
intro 10113
mp 5929 10051 10114
intro 10115
dne 10116
intro 10117
intro 10118
gen 10119
gen 10120
gen 10121
gen 10122
mp 2037 9544 10123
intro 10124
spec 888 1 2273
= 169 17
imp 10127 89
all 10128
imp 10129 89
imp 10130 1231
= 25 17
imp 10132 89
all 10133
imp 10134 89
= 1033 435
imp 1094 1288
imp 10137 89
imp 10138 89
imp 930 10139
imp 10140 89
imp 10141 89
imp 10136 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
imp 10135 10156
imp 10157 89
imp 10131 10158
imp 10159 89
* 52 51
= 10161 1
+ 5 0
= 10163 5
= 8406 17
= 1283 5
imp 10166 9763
imp 1341 10167
imp 1437 10168
imp 1437 10169
imp 10165 10170
= 4934 112
= 902 974
imp 10173 89
all 10174
imp 10175 89
+ 979 435
= 17 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10176 10182
imp 10183 89
imp 10184 89
imp 972 10185
imp 10186 89
imp 10187 89
imp 247 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 9789 1231
imp 1538 1288
imp 10198 89
imp 10199 89
imp 1796 10200
imp 10201 89
imp 10202 89
imp 9795 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 9794 10217
imp 10218 89
imp 10197 10219
imp 10220 89
imp 1284 10221
imp 1341 10222
imp 2104 10223
imp 10196 10224
imp 10172 10225
all 10226
= 4936 127
imp 9844 1231
imp 2608 1288
imp 10230 89
imp 10231 89
imp 1503 10232
imp 10233 89
imp 10234 89
imp 9850 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 9849 10249
imp 10250 89
imp 10229 10251
imp 10252 89
imp 1284 10253
imp 1341 10254
imp 965 10255
imp 1258 10256
imp 10228 10257
all 10258
all 10259
= 2829 583
imp 10261 89
all 10262
imp 10263 89
imp 10264 1231
= 1104 583
imp 10266 89
all 10267
imp 10268 89
= 1109 794
imp 1184 1288
imp 10271 89
imp 10272 89
imp 5153 10273
imp 10274 89
imp 10275 89
imp 10270 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10269 10290
imp 10291 89
imp 10265 10292
imp 10293 89
imp 1284 10294
imp 999 10295
imp 1094 10296
imp 930 10297
imp 10136 10298
all 10299
all 10300
all 10301
= 1097 590
imp 10303 89
all 10304
imp 10305 89
imp 10306 1102
= 2530 590
imp 10308 89
all 10309
imp 10310 89
= 2535 894
imp 2560 1190
imp 10313 89
imp 10314 89
imp 1147 10315
imp 10316 89
imp 10317 89
imp 10312 10318
imp 10319 89
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10311 10332
imp 10333 89
imp 10307 10334
imp 10335 89
imp 1096 10336
imp 999 10337
imp 1820 10338
imp 1070 10339
imp 9739 10340
all 10341
all 10342
all 10343
all 10344
= 2278 583
imp 10346 89
all 10347
imp 10348 89
imp 10349 1102
= 1104 761
imp 10351 89
all 10352
imp 10353 89
= 1109 1035
imp 2324 1193
imp 10356 89
imp 10357 89
imp 10355 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10354 10372
imp 10373 89
imp 10350 10374
imp 10375 89
imp 1096 10376
imp 999 10377
imp 1094 10378
imp 1796 10379
imp 8942 10380
all 10381
all 10382
all 10383
all 10384
all 10385
spec 1225 5 2273
spec 10386 5 10387
spec 10345 51 10388
spec 10302 0 10389
spec 10260 1 10390
spec 10227 1 10391
spec 10171 51 10392
add0 5
law 10394
mp 10164 10393 10395
mp 843 10396 2273
mp 843 10397 2273
mp 301 10398 2273
* 4010 51
= 10400 1
= 10400 52
refl 10161
law 10403
subst 10402 52 1 4014 10404
subst 10401 52 1 4014 10405
mp 10162 10399 10406
mp 10160 2273 10407
intro 10408
gen 10409
mp 887 10126 10410
intro 10411
dne 10412
gen 10413
mp 1902 10125 10414
intro 10415
= 127 112
= 435 127
= 583 435
* 583 193
* 435 193
= 10420 10421
* 590 193
= 10423 10420
= 590 583
imp 10424 10425
* 761 193
= 10427 221
= 761 5
imp 10428 10429
all 10430
spec 229 583 2273
spec 10431 435 10432
spec 10426 1 10433
= 4053 4048
* 590 419
= 10436 1
* 435 69
= 127 1
* 69 435
* 419 583
= 10441 1
* 583 419
= 1 10443
= 10443 1
= 10443 4048
refl 10438
law 10447
subst 10446 69 3278 3298 10448
subst 10445 6074 6060 6243 10449
subst 10444 10438 6060 10450 10448
= 10441 3944
refl 10440
law 10453
subst 10452 69 3278 3298 10454
subst 10442 6332 6060 6378 10455
subst 10442 6060 10438 10451 10456
= 1 10441
imp 2857 6555
imp 2889 6591
imp 10460 89
imp 10461 89
imp 2475 10462
imp 10463 89
imp 10464 89
imp 2865 10465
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
imp 10476 89
all 10477
imp 10478 89
imp 2863 10479
imp 10480 89
imp 10459 10481
imp 10482 89
imp 2613 6621
imp 2681 6657
imp 10485 89
imp 10486 89
imp 2657 10487
imp 10488 89
imp 10489 89
imp 2621 10490
imp 10491 89
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 2619 10504
imp 10505 89
imp 10484 10506
imp 10507 89
* 324 583
= 10509 127
imp 5967 10510
imp 7387 10511
imp 7580 10512
imp 7556 10513
imp 10508 10514
imp 2723 6724
imp 2791 6771
imp 10517 89
imp 10518 89
imp 2767 10519
imp 10520 89
imp 10521 89
imp 2731 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
all 10534
imp 10535 89
imp 2729 10536
imp 10537 89
imp 10516 10538
imp 10539 89
= 3566 435
imp 6848 10541
imp 1184 10542
imp 7638 10543
imp 7614 10544
imp 10540 10545
all 10546
imp 2922 6861
imp 2990 6933
imp 10549 89
imp 10550 89
imp 2966 10551
imp 10552 89
imp 10553 89
imp 2930 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
imp 2928 10568
imp 10569 89
imp 10548 10570
imp 10571 89
imp 2560 6960
imp 2324 10573
imp 7672 10574
imp 10572 10575
all 10576
all 10577
imp 3036 6972
imp 3104 7045
imp 10580 89
imp 10581 89
imp 3080 10582
imp 10583 89
imp 10584 89
imp 3044 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 3042 10599
imp 10600 89
imp 10579 10601
imp 10602 89
imp 2889 7070
imp 2475 10604
imp 2865 10605
imp 10603 10606
all 10607
all 10608
all 10609
spec 7787 435 7864
spec 10610 127 10611
spec 10578 112 10612
spec 10547 17 10613
spec 10515 5 10614
mp 10483 10615 2273
mp 7505 10616 2273
mp 7387 10617 2273
mp 1796 10618 2273
mp 965 10619 2273
subst 10458 10440 112 10620 10454
subst 10439 10440 10438 10457 10621
subst 8000 112 10438 10622 7874
= 1 6048
subst 10624 6045 7879 8007 8005
= 10436 4053
* 583 69
refl 10627
law 10628
subst 10626 69 3278 3298 10629
subst 10437 8044 7879 8177 10630
subst 10437 7879 6045 10625 10631
subst 10437 6045 10438 10623 10632
subst 10435 69 193 2273 10633
mp 10422 10434 10634
mp 10419 2273 10635
intro 10636
gen 10637
mp 5982 6017 10638
intro 10639
dne 10640
mp 10418 2273 10641
intro 10642
gen 10643
mp 5975 5976 10644
intro 10645
dne 10646
mp 10417 2273 10647
intro 10648
gen 10649
mp 5969 5970 10650
intro 10651
dne 10652
mp 9545 2273 10653
intro 10654
gen 10655
mp 5969 5970 10656
intro 10657
dne 10658
mp 37 2273 10659
intro 10660
gen 10661
mp 1769 5942 10662
intro 10663
dne 10664
mp 104 2273 10665
intro 10666
spec 8274 1 8310
mp 1765 10668 2273
mp 1869 10669 2273
subst 8318 1 0 10670 8391
subst 8478 0 1 10671 8313
mp 104 2273 10672
intro 10673
mp 5929 10667 10674
intro 10675
dne 10676
intro 10677
intro 10678
gen 10679
gen 10680
gen 10681
gen 10682
mp 1875 10416 10683
intro 10684
mp 1732 2273 2273
intro 10686
intro 10687
mp 1755 2273 10688
intro 10689
dne 10690
mp 1731 10691 2273
intro 10692
intro 10693
gen 10694
gen 10695
gen 10696
mp 1761 10685 10697
intro 10698
imp 1368 315
all 10700
imp 1726 10701
all 10702
imp 1341 315
all 10704
ind 1726
spec 1343 1 2273
mp 1341 10707 2273
subst 8318 1 51 10708 8391
spec 306 0 2273
subst 315 51 1 10709 10710
intro 10711
gen 10712
mp 10705 10706 10713
= 169 938
imp 10715 89
all 10716
imp 10717 89
imp 10718 286
all 10719
all 10720
* 1643 5
s 10722
= 736 10723
imp 10724 89
all 10725
imp 10726 89
* 1 10723
+ 10728 112
= 17 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10727 10734
imp 10735 89
imp 10736 89
imp 10721 10737
imp 10738 89
imp 10739 89
imp 247 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
= 5 374
imp 10749 89
imp 999 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10748 10755
spec 1412 5 2273
spec 10756 1 10757
mp 1368 10758 2273
subst 5863 5 1403 2273 5894
= 302 369
imp 10761 89
all 10762
imp 10763 89
= 302 632
imp 10765 89
all 10766
imp 10767 89
= 302 639
imp 10769 89
all 10770
imp 10771 89
imp 315 10772
imp 10768 10773
spec 322 168 2273
spec 10774 1 10775
spec 306 17 2273
mp 10764 10776 10777
imp 999 315
spec 10779 1 2273
mp 1402 10780 2273
mp 315 10778 10781
subst 315 1403 5 10760 10782
intro 10783
mp 1404 2273 2273
intro 10785
intro 10786
mp 1406 2273 10787
intro 10788
dne 10789
mp 1404 10784 10790
intro 10791
mp 1402 2273 2273
intro 10793
intro 10794
mp 1406 2273 10795
intro 10796
dne 10797
mp 1402 10792 10798
intro 10799
mp 1407 10800 2273
mp 311 2273 10801
intro 10802
gen 10803
mp 1409 10759 10804
intro 10805
dne 10806
intro 10807
gen 10808
intro 10809
gen 10810
mp 10703 10714 10811
mp 1727 10699 10812
intro 10813
imp 5183 5086
imp 5249 5094
imp 10816 89
imp 10817 89
imp 5225 10818
imp 10819 89
imp 10820 89
imp 5190 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 5188 10835
imp 10836 89
imp 10815 10837
imp 10838 89
= 4856 0
imp 5308 10840
+ 590 583
* 59 10842
= 10843 17
imp 10844 89
imp 999 10845
imp 10846 89
imp 10847 89
imp 5363 10848
imp 10849 89
imp 10850 89
imp 5339 10851
imp 10852 89
imp 10853 89
imp 5315 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 5313 10868
imp 10869 89
imp 10841 10870
imp 10871 89
imp 9576 8819
+ 761 590
* 59 10874
= 10875 17
imp 10876 89
imp 999 10877
imp 10878 89
imp 10879 89
imp 3431 10880
imp 10881 89
imp 10882 89
imp 5459 10883
imp 10884 89
imp 10885 89
imp 9582 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 9581 10900
imp 10901 89
imp 10873 10902
imp 10903 89
* 634 1
* 973 10905
* 10906 892
= 10907 6054
s 6051
+ 10909 1
= 10910 9451
imp 10911 89
all 10912
imp 10913 89
+ 9456 6051
= 17 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10914 10920
imp 10921 89
imp 10922 89
imp 9449 10923
imp 10924 89
imp 10925 89
imp 247 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
s 6052
+ 10935 1
= 10936 1923
imp 10937 89
all 10938
imp 10939 89
+ 1928 6052
= 17 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10940 10946
imp 10947 89
imp 10948 89
imp 1920 10949
imp 10950 89
imp 10951 89
imp 247 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
all 10958
imp 10959 89
+ 844 634
= 10961 938
+ 938 844
= 10963 903
= 736 1923
imp 10965 89
all 10966
imp 10967 89
+ 1928 112
= 17 10969
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 89
imp 1920 10977
imp 10978 89
imp 10979 89
imp 247 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
* 6054 1
* 10989 1686
= 10990 6051
= 1686 0
imp 6554 10992
+ 794 761
* 59 10994
= 10995 17
imp 10996 89
imp 999 10997
imp 10998 89
imp 10999 89
imp 3526 11000
imp 11001 89
imp 11002 89
imp 6585 11003
imp 11004 89
imp 11005 89
imp 6561 11006
imp 11007 89
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 6560 11020
imp 11021 89
imp 10993 11022
imp 11023 89
imp 10991 11024
imp 10988 11025
imp 6520 11026
imp 6547 11027
imp 10964 11028
+ 903 938
= 11030 1043
= 736 1589
imp 11032 89
all 11033
imp 11034 89
+ 1594 112
= 17 11036
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
imp 11035 11041
imp 11042 89
imp 11043 89
imp 1586 11044
imp 11045 89
imp 11046 89
imp 247 11047
imp 11048 89
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
all 11053
imp 11054 89
= 5089 6052
= 5088 0
imp 6620 11057
+ 894 794
* 59 11059
= 11060 17
imp 11061 89
imp 999 11062
imp 11063 89
imp 11064 89
imp 3641 11065
imp 11066 89
imp 11067 89
imp 6651 11068
imp 11069 89
imp 11070 89
imp 6627 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
imp 6626 11085
imp 11086 89
imp 11058 11087
imp 11088 89
imp 11056 11089
imp 11055 11090
imp 5249 11091
imp 6710 11092
imp 11031 11093
all 11094
+ 1043 903
= 11096 1511
= 736 1660
imp 11098 89
all 11099
imp 11100 89
+ 1665 112
= 17 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11101 11107
imp 11108 89
imp 11109 89
imp 1657 11110
imp 11111 89
imp 11112 89
imp 247 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
= 10842 0
imp 6723 11122
+ 1035 894
* 59 11124
= 11125 17
imp 11126 89
imp 999 11127
imp 11128 89
imp 11129 89
imp 3751 11130
imp 11131 89
imp 11132 89
imp 6765 11133
imp 11134 89
imp 11135 89
imp 6730 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 6729 11150
imp 11151 89
imp 11123 11152
imp 11153 89
imp 10844 11154
imp 11121 11155
imp 5363 11156
imp 5339 11157
imp 11097 11158
all 11159
all 11160
= 10874 0
imp 6860 11162
+ 1156 1035
* 59 11164
= 11165 17
imp 11166 89
imp 999 11167
imp 11168 89
imp 11169 89
imp 6927 11170
imp 11171 89
imp 11172 89
imp 6903 11173
imp 11174 89
imp 11175 89
imp 6868 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
all 11188
imp 11189 89
imp 6866 11190
imp 11191 89
imp 11163 11192
imp 11193 89
imp 10876 11194
imp 999 11195
imp 3431 11196
imp 5459 11197
imp 9582 11198
all 11199
all 11200
all 11201
imp 6971 1102
imp 7039 1190
imp 11204 89
imp 11205 89
imp 7015 11206
imp 11207 89
imp 11208 89
imp 6979 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
imp 6977 11223
imp 11224 89
imp 11203 11225
imp 11226 89
imp 1096 11227
imp 999 11228
imp 3526 11229
imp 6585 11230
imp 6561 11231
all 11232
all 11233
all 11234
all 11235
= 1033 1120
= 7078 583
imp 11238 89
all 11239
imp 11240 89
imp 11241 1102
= 1104 2297
imp 11243 89
all 11244
imp 11245 89
= 1109 2740
imp 7125 1193
imp 11248 89
imp 11249 89
imp 11247 11250
imp 11251 89
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11246 11264
imp 11265 89
imp 11242 11266
imp 11267 89
imp 1096 11268
imp 999 11269
imp 1094 11270
imp 6651 11271
imp 11237 11272
all 11273
all 11274
all 11275
all 11276
all 11277
spec 1225 938 2273
spec 11278 844 11279
spec 11236 892 11280
spec 11202 634 11281
spec 11161 6054 11282
spec 11095 973 11283
spec 11029 10905 11284
= 10963 1
+ 844 435
s 11287
+ 938 583
s 11289
= 11290 193
refl 11288
law 11292
subst 11291 11287 590 2273 11293
+ 435 583
+ 51 11295
+ 51 11296
= 1 11290
= 11290 1
+ 11296 51
+ 583 590
+ 51 11301
+ 11302 51
= 11303 1
+ 11295 51
+ 51 11305
+ 11301 51
+ 51 11307
= 11308 302
= 11307 1
+ 435 3903
+ 583 302
+ 51 1104
= 11312 11313
+ 590 8
+ 5 2530
= 11315 11316
all 11317
spec 34 435 2273
spec 11318 51 11319
spec 11314 583 11320
+ 435 3901
+ 583 2352
= 11323 1104
refl 11322
law 11325
subst 11324 3901 3903 3909 11326
+ 11301 1
+ 583 2530
= 11328 11329
+ 6251 1
= 11331 11315
all 11332
spec 23 435 2273
spec 11333 583 11334
spec 11330 51 11335
subst 11310 11322 11311 11327 11336
subst 11310 11311 11296 11321 11337
refl 11306
law 11339
subst 11309 11305 11296 11338 11340
+ 11302 1
+ 51 11328
= 11342 11343
spec 7350 11295 7351
spec 11344 51 11345
subst 11304 11306 11297 11341 11346
s 11296
= 1 11303
+ 11296 0
s 11350
+ 11302 0
s 11352
= 11353 193
add0 11296
law 11355
refl 11351
law 11357
subst 11354 11350 11296 11356 11358
addS 11296 0
law 11360
subst 11304 11351 11348 11359 11361
refl 11300
law 11363
subst 11349 11300 11348 11362 11364
= 11289 1
+ 3903 435
+ 4006 583
= 11368 1
+ 51 5088
+ 51 10842
= 11371 302
spec 3907 435 3908
refl 11370
law 11374
subst 11372 5088 11295 11373 11375
+ 4006 1
+ 51 2530
= 11377 11378
spec 7350 583 7351
spec 11379 435 11380
subst 11369 11370 11296 11376 11381
+ 1 583
= 11289 11383
refl 11287
law 11385
subst 11384 844 3903 3927 11386
subst 11366 11367 11296 11382 11387
subst 11291 11287 11296 11388 11293
subst 11299 11348 11300 11365 11389
subst 11299 11300 11297 11347 11390
subst 11298 11288 11297 11391 11293
+ 51 435
+ 3903 11393
+ 4006 3903
= 11395 1
+ 583 11393
+ 51 11397
+ 590 3903
+ 51 11399
= 11400 302
= 11399 1
+ 590 302
= 11403 11378
+ 761 8
+ 5 2859
= 11405 11406
all 11407
spec 34 583 2273
spec 11408 51 11409
spec 11404 435 11410
subst 11402 11370 11296 11376 11411
refl 11398
law 11413
subst 11401 11397 11296 11412 11414
spec 11379 11393 11380
subst 11396 11398 11297 11415 11416
+ 3903 634
+ 4006 844
= 11419 11377
= 844 1
= 1104 11383
spec 15 435 2273
spec 11422 51 11423
= 1 3901
= 3901 1
+ 435 0
s 11427
= 3912 193
add0 435
law 11430
refl 11428
law 11432
subst 11429 11427 435 11431 11433
addS 435 0
law 11435
subst 11426 11428 634 11434 11436
refl 2500
law 11438
subst 11425 2500 634 11437 11439
subst 11421 2500 11393 11424 11440
refl 11418
law 11442
subst 11420 634 11393 11441 11443
+ 1 844
= 10963 11445
refl 10961
law 11447
subst 11446 844 3903 3927 11448
subst 11286 11418 11394 11444 11449
subst 11286 11394 11297 11417 11450
subst 11286 11297 11288 11392 11451
subst 11286 11288 938 11294 11452
mp 10962 11285 11453
mp 6520 11454 7498
spec 4797 5 4798
mp 1820 11456 2273
mp 10960 11455 11457
* 1043 112
s 11459
+ 11460 1
= 11461 1923
imp 11462 89
all 11463
imp 11464 89
+ 1928 11459
= 17 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11465 11471
imp 11472 89
imp 11473 89
imp 1920 11474
imp 11475 89
imp 11476 89
imp 247 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 6848 11485
spec 884 435 2273
spec 11486 1 11487
mp 5967 11488 2273
mp 10934 11458 11489
* 6054 973
* 11491 1686
= 11492 1
* 5 10905
* 11494 127
* 844 11495
* 973 1
* 11497 112
* 634 11498
+ 11496 11499
* 17 973
* 11501 435
* 938 11502
* 6055 127
* 844 11504
+ 11503 11505
= 11506 1
* 634 17
+ 2506 11508
* 844 112
+ 2508 11510
= 11511 4860
= 1 761
= 1 11289
subst 11514 11287 590 2273 11386
refl 590
law 11516
subst 11513 590 11287 11515 11517
= 11511 1
+ 2521 3940
+ 17 11520
+ 17 11521
* 11288 17
* 11290 112
= 1 11524
= 11524 1
* 11297 17
+ 51 11302
* 11528 112
= 11529 1
* 11296 17
+ 4093 11531
* 11302 112
+ 4096 11533
= 11534 1
+ 17 11531
+ 112 11533
= 11537 113
= 11533 1
* 11295 17
+ 4093 11540
* 11301 112
+ 4096 11542
= 11543 1
+ 17 11540
+ 112 11542
= 11546 113
= 11542 1
+ 3340 4094
+ 6108 4097
= 11550 1
+ 2521 4094
+ 6082 4097
+ 6082 1
= 11553 11554
refl 11552
law 11556
subst 11555 4094 3940 4103 11557
= 11550 4107
refl 11549
law 11560
subst 11559 3340 2521 6114 11561
subst 11551 11552 11520 11558 11562
* 11301 1
+ 4048 4053
= 11564 11565
spec 6255 583 6256
spec 11566 17 11567
subst 11548 11549 11520 11563 11568
refl 11545
law 11570
subst 11547 11540 11520 11569 11571
+ 1 11542
= 11543 11573
refl 11541
law 11575
subst 11574 4093 17 4109 11576
subst 11544 11545 11521 11572 11577
* 11302 1
+ 55 11564
= 11579 11580
spec 4121 11295 4122
spec 11581 17 11582
subst 11539 11541 11521 11578 11583
refl 11536
law 11585
subst 11538 11531 11521 11584 11586
+ 1 11533
= 11534 11588
refl 11532
law 11590
subst 11589 4093 17 4109 11591
subst 11535 11536 11522 11587 11592
* 11528 1
+ 55 11579
= 11594 11595
spec 4121 11296 4122
spec 11596 17 11597
subst 11530 11532 11522 11593 11598
= 11524 3295
refl 11523
law 11601
subst 11600 11288 11297 11391 11602
subst 11526 11527 11522 11599 11603
subst 11525 11523 11522 11604 11602
+ 17 2521
+ 4033 11606
+ 112 6082
+ 4036 11608
= 11609 1
+ 3940 11606
+ 17 11611
+ 4035 11608
+ 112 11613
= 11614 113
= 11613 1
+ 3940 2521
+ 17 11617
+ 4035 6082
+ 112 11619
= 11620 113
+ 4035 1
+ 1 4035
= 11622 11623
spec 15 3940 2273
spec 11624 2521 11625
refl 11618
law 11627
subst 11621 11617 11520 11626 11628
+ 4035 113
+ 112 11622
= 11630 11631
* 127 761
+ 11633 8
+ 11633 1
+ 5 11635
= 11634 11636
all 11637
spec 34 3940 2273
spec 11638 17 11639
spec 11632 2521 11640
subst 11616 11618 11521 11629 11641
refl 11612
law 11643
subst 11615 11611 11521 11642 11644
+ 4036 1
= 11646 11631
+ 4079 1
= 11648 4977
all 11649
spec 23 17 2273
spec 11650 3940 11651
spec 11647 11606 11652
subst 11610 11612 11522 11645 11653
+ 4033 11508
+ 4036 11510
= 11656 11646
= 11510 1
* 11393 17
* 3903 112
= 11660 1
+ 4093 3340
+ 4096 6108
= 11663 1
+ 17 3340
+ 112 6108
= 11666 113
refl 11665
law 11668
subst 11667 3340 2521 6114 11669
+ 1 6108
= 11663 11671
refl 11662
law 11673
subst 11672 4093 17 4109 11674
subst 11664 11665 11606 11670 11675
* 3903 1
+ 55 4048
= 11677 11678
spec 4121 435 4122
spec 11679 17 11680
subst 11661 11662 11606 11676 11681
= 11510 3295
refl 11508
law 11684
subst 11683 634 11393 11441 11685
subst 11658 11659 11606 11682 11686
refl 11655
law 11688
subst 11657 11508 11606 11687 11689
+ 1 11510
= 11511 11691
refl 11509
law 11693
subst 11692 2506 4033 4130 11694
subst 11519 11655 11607 11690 11695
subst 11519 11607 11522 11654 11696
subst 11519 11522 11523 11605 11697
subst 11512 11287 590 11518 11698
* 938 1
+ 11700 11505
= 11701 11511
= 1 11502
+ 583 634
= 11704 590
imp 2528 1102
imp 2324 10315
imp 11707 89
imp 11708 89
imp 2536 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
imp 2534 11723
imp 11724 89
imp 11706 11725
imp 11726 89
+ 590 844
= 11728 761
* 70 435
= 11730 112
imp 10988 11731
imp 1796 11732
imp 7387 11733
imp 11729 11734
imp 10483 11735
+ 761 938
= 11737 794
= 2172 127
imp 11055 11739
imp 2608 11740
imp 7580 11741
imp 11738 11742
imp 10508 11743
all 11744
+ 794 903
= 11746 894
imp 11121 3567
imp 1184 11748
imp 1147 11749
imp 11747 11750
imp 10540 11751
all 11752
all 11753
imp 999 1186
imp 2560 11755
imp 2324 11756
imp 2536 11757
imp 10572 11758
all 11759
all 11760
all 11761
imp 3036 1102
imp 3104 1190
imp 11764 89
imp 11765 89
imp 3080 11766
imp 11767 89
imp 11768 89
imp 3044 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 3042 11783
imp 11784 89
imp 11763 11785
imp 11786 89
imp 2889 1443
imp 2475 11788
imp 2865 11789
imp 11787 11790
all 11791
all 11792
all 11793
all 11794
imp 3149 1102
imp 3191 1193
imp 11797 89
imp 11798 89
imp 3155 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 3154 11813
imp 11814 89
imp 11796 11815
imp 11816 89
= 1033 1119
imp 2657 1444
imp 11818 11819
imp 11817 11820
all 11821
all 11822
all 11823
all 11824
all 11825
spec 1453 590 2273
spec 11826 583 11827
spec 11795 127 11828
spec 11762 634 11829
spec 11754 17 11830
spec 11745 5 11831
spec 11736 10905 11832
mp 11727 11833 2273
= 11728 1
subst 11514 11287 11296 11388 11386
= 11728 2530
refl 11704
law 11838
subst 11837 634 11393 11441 11839
subst 11835 11397 11296 11412 11840
subst 11835 11296 11287 11836 11841
subst 11835 11287 590 2273 11842
mp 11705 11834 11843
mp 1796 11844 2273
mp 1820 11845 2273
mp 10934 11846 11489
refl 11495
law 11848
subst 11703 11495 17 11847 11849
* 844 1
+ 2508 11851
= 11852 11511
= 1 11504
= 11287 590
imp 3389 3564
imp 3431 3571
imp 11857 89
imp 11858 89
imp 2324 11859
imp 11860 89
imp 11861 89
imp 3396 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
imp 3394 11876
imp 11877 89
imp 11856 11878
imp 11879 89
imp 3484 1102
imp 3526 1190
imp 11882 89
imp 11883 89
imp 2475 11884
imp 11885 89
imp 11886 89
imp 3491 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 3489 11901
imp 11902 89
imp 11881 11903
imp 11904 89
= 11289 761
* 10989 127
= 11907 112
imp 6848 11908
imp 6520 11909
imp 7387 11910
imp 11906 11911
imp 11905 11912
imp 3599 6555
imp 3641 6591
imp 11915 89
imp 11916 89
imp 2657 11917
imp 11918 89
imp 11919 89
imp 3606 11920
imp 11921 89
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
all 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 3604 11934
imp 11935 89
imp 11914 11936
imp 11937 89
+ 903 590
= 11939 794
= 1539 127
imp 4769 11941
imp 5249 11942
imp 7580 11943
imp 11940 11944
imp 11938 11945
all 11946
imp 3709 6621
imp 3751 6657
imp 11949 89
imp 11950 89
imp 2767 11951
imp 11952 89
imp 11953 89
imp 3716 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
imp 11962 89
all 11963
imp 11964 89
imp 11965 89
all 11966
imp 11967 89
imp 3714 11968
imp 11969 89
imp 11948 11970
imp 11971 89
+ 1043 761
= 11973 894
imp 7467 2173
imp 5363 11975
imp 1147 11976
imp 11974 11977
imp 11972 11978
all 11979
all 11980
= 2918 1476
imp 11982 89
all 11983
imp 11984 89
imp 11985 6724
= 2719 1156
imp 11987 89
all 11988
imp 11989 89
= 6867 1111
imp 6927 6771
imp 11992 89
imp 11993 89
imp 2966 11994
imp 11995 89
imp 11996 89
imp 11991 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 11990 12011
imp 12012 89
imp 11986 12013
imp 12014 89
imp 999 3567
imp 3431 12016
imp 2324 12017
imp 3396 12018
imp 12015 12019
all 12020
all 12021
all 12022
= 3032 1157
imp 12024 89
all 12025
imp 12026 89
imp 12027 1102
= 2918 1119
imp 12029 89
all 12030
imp 12031 89
= 6978 2289
imp 3080 11206
imp 12034 89
imp 12035 89
imp 12033 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 12032 12050
imp 12051 89
imp 12028 12052
imp 12053 89
imp 3526 1443
imp 2475 12055
imp 3491 12056
imp 12054 12057
all 12058
all 12059
all 12060
all 12061
spec 11826 844 11827
spec 12062 112 12063
spec 12023 435 12064
spec 11981 17 12065
spec 11947 973 12066
spec 11913 1 12067
mp 11880 12068 2273
mp 11855 12069 2273
mp 1796 12070 2273
mp 10960 12071 11457
mp 5967 12072 2273
refl 11498
law 12074
subst 11854 11498 17 12073 12075
subst 11853 17 11498 12076 11694
subst 11702 17 11495 11850 12077
subst 11507 11509 6054 11699 12078
* 1 3957
* 112 435
* 5 12081
* 1 12082
* 435 583
* 112 12084
* 5 12085
* 1 12086
* 5 6082
* 1 12088
* 1 2516
* 127 435
* 5 12091
* 1 12092
* 127 12084
* 5 12094
* 1 12095
* 127 583
* 5 12097
* 1 12098
+ 12096 12099
+ 12093 12100
+ 12090 12101
+ 12089 12102
+ 12087 12103
+ 12083 12104
+ 12080 12105
= 1 11506
+ 12087 12089
+ 12083 12108
+ 12080 12109
+ 12102 12110
* 17 12084
* 5 12112
* 583 590
* 435 12114
* 17 12115
* 5 12116
+ 12117 6063
+ 12113 12118
+ 6060 12119
* 17 12097
* 5 12121
* 127 12114
* 17 12123
* 5 12124
* 127 590
* 17 12126
* 5 12127
+ 12125 12128
+ 12122 12129
+ 3275 12130
+ 12120 12131
= 12132 1
+ 12089 12101
+ 12087 12134
+ 12083 12135
+ 12080 12136
+ 12090 12137
+ 12128 12119
+ 12125 12139
+ 12122 12140
+ 3275 12141
+ 6060 12142
= 12143 1
+ 12090 12136
+ 12080 12145
+ 6060 12141
+ 3275 12147
+ 3275 1
= 12148 12149
= 12147 1
+ 12090 12135
+ 12083 12152
+ 6060 12140
+ 12122 12154
+ 12122 1
= 12155 12156
= 12154 1
+ 12090 12134
+ 12087 12159
+ 6060 12139
+ 12125 12161
+ 12125 1
= 12162 12163
+ 12128 1
+ 6060 12165
+ 6060 1
+ 12128 12167
= 12166 12168
+ 6083 8
+ 5 6085
= 12170 12171
all 12172
spec 34 12090 2273
spec 12173 12089 12174
spec 12169 12101 12175
refl 12160
law 12177
subst 12164 12159 12103 12176 12178
+ 6060 12163
+ 12125 12167
= 12180 12181
spec 12173 12087 12174
spec 12182 12134 12183
subst 12158 12160 12104 12179 12184
refl 12153
law 12186
subst 12157 12152 12104 12185 12187
+ 6060 12156
+ 12122 12167
= 12189 12190
spec 12173 12083 12174
spec 12191 12135 12192
subst 12151 12153 12105 12188 12193
refl 12146
law 12195
subst 12150 12145 12105 12194 12196
+ 6060 12149
+ 3275 12167
= 12198 12199
spec 12173 12080 12174
spec 12200 12136 12201
subst 12144 12146 12106 12197 12202
+ 12101 12110
+ 12090 12204
+ 12119 12131
+ 6060 12206
= 12207 12167
= 12206 1
+ 12089 12100
+ 12087 12210
+ 12083 12211
+ 12080 12212
+ 12093 12213
+ 12128 12118
+ 12125 12215
+ 12122 12216
+ 3275 12217
+ 12113 12218
= 12219 1
+ 12093 12212
+ 12080 12221
+ 12113 12217
+ 3275 12223
= 12224 12149
= 12223 1
+ 12093 12211
+ 12083 12227
+ 12113 12216
+ 12122 12229
= 12230 12156
= 12229 1
+ 12093 12210
+ 12087 12233
+ 12113 12215
+ 12125 12235
= 12236 12163
+ 12113 12165
+ 12113 1
+ 12128 12239
= 12238 12240
* 112 12114
* 17 12242
+ 12243 8
+ 12243 1
+ 5 12245
= 12244 12246
all 12247
spec 34 12093 2273
spec 12248 12089 12249
spec 12241 12100 12250
refl 12234
law 12252
subst 12237 12233 12134 12251 12253
+ 12113 12163
+ 12125 12239
= 12255 12256
spec 12248 12087 12249
spec 12257 12210 12258
subst 12232 12234 12135 12254 12259
refl 12228
law 12261
subst 12231 12227 12135 12260 12262
+ 12113 12156
+ 12122 12239
= 12264 12265
spec 12248 12083 12249
spec 12266 12211 12267
subst 12226 12228 12136 12263 12268
refl 12222
law 12270
subst 12225 12221 12136 12269 12271
+ 12113 12149
+ 3275 12239
= 12273 12274
spec 12248 12080 12249
spec 12275 12212 12276
subst 12220 12222 12137 12272 12277
+ 12100 12110
+ 12093 12279
+ 12118 12131
+ 12113 12281
= 12282 12239
= 12281 1
+ 12089 12099
+ 12087 12285
+ 12083 12286
+ 12080 12287
+ 12096 12288
+ 12128 6063
+ 12125 12290
+ 12122 12291
+ 3275 12292
+ 12117 12293
= 12294 1
+ 12096 12287
+ 12080 12296
+ 12117 12292
+ 3275 12298
= 12299 12149
= 12298 1
+ 12096 12286
+ 12083 12302
+ 12117 12291
+ 12122 12304
= 12305 12156
= 12304 1
+ 12096 12285
+ 12087 12308
+ 12117 12290
+ 12125 12310
= 12311 12163
+ 12117 12165
+ 12117 1
+ 12128 12314
= 12313 12315
* 590 761
* 583 12317
* 112 12318
* 17 12319
+ 12320 8
+ 12320 1
+ 5 12322
= 12321 12323
all 12324
spec 34 12096 2273
spec 12325 12089 12326
spec 12316 12099 12327
refl 12309
law 12329
subst 12312 12308 12210 12328 12330
+ 12117 12163
+ 12125 12314
= 12332 12333
spec 12325 12087 12326
spec 12334 12285 12335
subst 12307 12309 12211 12331 12336
refl 12303
law 12338
subst 12306 12302 12211 12337 12339
+ 12117 12156
+ 12122 12314
= 12341 12342
spec 12325 12083 12326
spec 12343 12286 12344
subst 12301 12303 12212 12340 12345
refl 12297
law 12347
subst 12300 12296 12212 12346 12348
+ 12117 12149
+ 3275 12314
= 12350 12351
spec 12325 12080 12326
spec 12352 12287 12353
subst 12295 12297 12213 12349 12354
+ 12099 12110
+ 12096 12356
+ 6063 12131
+ 12117 12358
= 12359 12314
= 12358 1
+ 12099 12109
+ 12080 12362
+ 6063 12130
+ 3275 12364
= 12365 12149
= 12364 1
+ 12099 12108
+ 12083 12368
+ 6063 12129
+ 12122 12370
= 12371 12156
= 12370 1
+ 12099 12089
+ 12087 12374
+ 6063 12128
+ 12125 12376
= 12377 12163
+ 6063 1
+ 1 6063
= 12379 12380
spec 15 12099 2273
spec 12381 12089 12382
refl 12375
law 12384
subst 12378 12374 12285 12383 12385
+ 6063 12163
+ 12125 12379
= 12387 12388
* 112 6070
* 17 12390
+ 12391 8
+ 12391 1
+ 5 12393
= 12392 12394
all 12395
spec 34 12099 2273
spec 12396 12087 12397
spec 12389 12089 12398
subst 12373 12375 12286 12386 12399
refl 12369
law 12401
subst 12372 12368 12286 12400 12402
+ 6063 12156
+ 12122 12379
= 12404 12405
spec 12396 12083 12397
spec 12406 12108 12407
subst 12367 12369 12287 12403 12408
refl 12363
law 12410
subst 12366 12362 12287 12409 12411
+ 6063 12149
+ 3275 12379
= 12413 12414
spec 12396 12080 12397
spec 12415 12109 12416
subst 12361 12363 12288 12412 12417
refl 12357
law 12419
subst 12360 12356 12288 12418 12420
+ 12118 1
+ 12117 12379
= 12422 12423
+ 12320 5
+ 12425 1
= 12426 12321
all 12427
spec 23 12096 2273
spec 12428 12099 12429
spec 12424 12110 12430
subst 12284 12357 12289 12421 12431
subst 12284 12289 12213 12355 12432
refl 12280
law 12434
subst 12283 12279 12213 12433 12435
+ 12119 1
+ 12113 12422
= 12437 12438
+ 12243 5
+ 12440 1
= 12441 12244
all 12442
spec 23 12093 2273
spec 12443 12100 12444
spec 12439 12110 12445
subst 12209 12280 12214 12436 12446
subst 12209 12214 12137 12278 12447
refl 12205
law 12449
subst 12208 12204 12137 12448 12450
+ 12120 1
+ 6060 12437
= 12452 12453
+ 6083 5
+ 12455 1
= 12456 12170
all 12457
spec 23 12090 2273
spec 12458 12101 12459
spec 12454 12110 12460
subst 12133 12205 12138 12451 12461
subst 12133 12138 12106 12203 12462
+ 12102 11499
+ 12120 11505
= 12465 12452
= 11505 1
+ 12080 12089
* 11393 12468
+ 3275 12128
* 3903 12470
= 12471 1
+ 12083 12087
+ 12468 12473
+ 12122 12125
+ 12470 12475
= 12476 1
+ 12089 12473
+ 12080 12478
+ 12128 12475
+ 3275 12480
= 12481 12149
= 12480 1
+ 12089 12087
+ 12083 12484
+ 12128 12125
+ 12122 12486
= 12487 12156
+ 1 12128
= 12165 12489
spec 15 12089 2273
spec 12490 12087 12491
refl 12485
law 12493
subst 12488 12484 12108 12492 12494
+ 12128 12156
+ 12122 12165
= 12496 12497
* 435 761
* 112 12499
* 17 12500
+ 12501 8
+ 12501 1
+ 5 12503
= 12502 12504
all 12505
spec 34 12089 2273
spec 12506 12083 12507
spec 12498 12087 12508
subst 12483 12485 12109 12495 12509
refl 12479
law 12511
subst 12482 12478 12109 12510 12512
+ 12470 1
+ 3275 12165
= 12514 12515
* 17 12081
+ 12517 5
+ 12518 1
+ 12517 8
= 12519 12520
all 12521
spec 23 12080 2273
spec 12522 12089 12523
spec 12516 12473 12524
subst 12477 12479 12110 12513 12525
* 51 12468
* 435 12468
+ 12527 12528
* 51 12470
* 583 12470
+ 12530 12531
= 12532 1
+ 12468 12528
+ 12470 12531
= 12535 12514
= 12531 1
* 435 12080
* 435 12089
+ 12538 12539
* 583 3275
* 583 12128
+ 12541 12542
= 12543 1
+ 12083 12539
+ 12122 12542
= 12546 12156
= 12542 1
* 435 12088
* 1 12549
* 583 12127
* 5 12551
= 12552 59
= 12551 1
* 435 6082
* 5 12555
* 583 12126
* 17 12557
= 12558 70
= 12557 1
* 12081 583
* 12097 1
* 127 4048
= 12562 12563
* 6140 1
* 435 59
= 12565 12566
all 12567
spec 86 112 2273
spec 12568 435 12569
spec 12564 583 12570
* 3324 583
* 583 127
* 12573 590
= 12574 3971
spec 6112 112 6113
refl 12572
law 12577
subst 12575 3324 12081 12576 12578
= 1 12574
* 12573 1
* 583 3996
= 12581 12582
spec 6125 112 6126
spec 12583 583 12584
subst 12580 12572 12555 12585 12578
subst 12560 12572 12561 12579 12586
subst 12560 12561 12085 12571 12587
refl 12556
law 12589
subst 12559 12555 12085 12588 12590
* 6135 6082
spec 6137 6082 6138
* 6140 6082
* 4094 12126
* 1 12126
= 12595 12596
refl 12594
law 12598
subst 12597 6140 6135 6145 12599
= 1 12595
spec 6152 6082 6153
subst 12601 12594 12549 12602 12599
subst 12554 12594 12592 12600 12603
subst 12554 12592 12556 12593 12604
subst 12554 12556 12086 12591 12605
refl 12550
law 12607
subst 12553 12549 12086 12606 12608
* 3293 12088
* 8091 1
* 5 4048
= 12611 12612
spec 85 435 3966
spec 12613 12088 12614
* 2520 12088
* 3351 12127
* 1 12127
= 12617 12618
spec 6112 1 6113
refl 12616
law 12621
subst 12619 2520 3293 12620 12622
= 1 12617
spec 6125 1 6126
spec 3354 12088 12625
subst 12624 12616 12539 12626 12622
subst 12548 12616 12610 12623 12627
subst 12548 12610 12550 12615 12628
subst 12548 12550 12087 12609 12629
refl 12545
law 12631
subst 12547 12539 12087 12630 12632
+ 1 12542
= 12543 12634
= 12541 1
* 435 3957
* 1 12637
* 583 3274
* 5 12639
= 12640 59
= 12639 1
* 5 3324
* 17 12573
= 12644 70
refl 12643
law 12646
subst 12645 3324 12081 12576 12647
* 6135 112
spec 6137 112 6138
* 6140 112
* 4094 127
= 12652 4996
refl 12651
law 12654
subst 12653 6140 6135 6145 12655
= 1 12652
spec 6152 112 6153
subst 12657 12651 12637 12658 12655
subst 12642 12651 12649 12656 12659
subst 12642 12649 12643 12650 12660
subst 12642 12643 12082 12648 12661
refl 12638
law 12663
subst 12641 12637 12082 12662 12664
* 3293 3957
spec 12613 3957 12614
* 2520 3957
* 3351 3274
* 1 3274
= 12669 12670
refl 12668
law 12672
subst 12671 2520 3293 12620 12673
= 1 12669
spec 3354 3957 12625
subst 12675 12668 12538 12676 12673
subst 12636 12668 12666 12674 12677
subst 12636 12666 12638 12667 12678
subst 12636 12638 12083 12665 12679
refl 12540
law 12681
subst 12635 12538 12083 12680 12682
subst 12544 12545 12473 12633 12683
* 583 12149
+ 12541 4048
= 12685 12686
spec 6289 12080 6290
spec 12687 12089 12688
subst 12537 12540 12473 12684 12689
refl 12534
law 12691
subst 12536 12528 12473 12690 12692
+ 1 12531
= 12532 12694
= 12530 1
* 51 12080
* 51 12089
+ 12697 12698
* 51 3275
* 51 12128
+ 12700 12701
= 12702 1
+ 12080 12698
+ 3275 12701
= 12705 12149
spec 56 12089 2273
refl 12704
law 12708
subst 12706 12698 12089 12707 12709
+ 1 12701
= 12702 12711
spec 56 12080 2273
refl 12699
law 12714
subst 12712 12697 12080 12713 12715
subst 12703 12704 12468 12710 12716
* 51 12149
+ 12700 55
= 12718 12719
* 51 8
+ 233 55
= 12721 12722
all 12723
spec 74 51 2273
spec 12724 12080 12725
spec 12720 12089 12726
subst 12696 12699 12468 12717 12727
refl 12529
law 12729
subst 12695 12527 12468 12728 12730
subst 12533 12534 12474 12693 12731
spec 11679 12468 11680
subst 12472 12529 12474 12732 12733
subst 12472 12474 12110 12526 12734
* 11393 11498
* 3903 11504
= 12737 11677
= 11504 1
* 1 8091
+ 64 12740
* 12741 112
* 6327 127
= 12743 1
* 64 112
* 12740 112
+ 12745 12746
* 6089 127
+ 3279 12748
= 12749 1
+ 12080 12746
+ 3275 12748
= 12752 12149
= 12748 1
* 8091 112
* 1 12755
* 6088 127
* 5 12757
= 12758 59
= 12757 1
* 5 6108
* 590 127
* 17 12762
= 12763 70
spec 4054 112 4055
refl 12761
law 12766
subst 12764 6108 6082 12765 12767
spec 8095 112 8096
subst 12760 12761 12088 12768 12769
refl 12756
law 12771
subst 12759 12755 12088 12770 12772
* 6089 1
* 5 8093
= 12774 12775
spec 85 8091 3966
spec 12776 112 12777
subst 12754 12756 12089 12773 12778
refl 12751
law 12780
subst 12753 12746 12089 12779 12781
+ 1 12748
= 12749 12783
* 3278 1
* 5 70
= 12785 12786
spec 85 5 3966
spec 12787 112 12788
refl 12747
law 12790
subst 12784 12745 12080 12789 12791
subst 12750 12751 12468 12782 12792
* 6327 1
+ 12785 12774
= 12794 12795
+ 3280 5
* 12797 1
+ 3281 59
= 12798 12799
all 12800
spec 80 64 2273
spec 12801 12740 12802
spec 12796 112 12803
subst 12744 12747 12468 12793 12804
= 11504 4996
= 6055 1
+ 5 8091
* 12808 1
= 6399 1
+ 59 12611
= 6404 1
+ 64 12611
+ 3278 1
= 6408 12814
= 6403 1
* 5 3944
= 6413 1
* 64 583
spec 12787 583 12788
= 6418 3971
= 70 3939
spec 66 5 2273
spec 12822 1 12823
refl 2172
law 12825
subst 12821 59 64 12824 12826
= 1 6418
spec 3287 1 3288
spec 84 583 12829
subst 12828 2172 12817 12830 12826
subst 12818 2172 12819 12827 12831
subst 12818 12819 12740 12820 12832
= 6429 70
refl 12612
law 12835
subst 12834 4048 3944 4056 12836
spec 8095 1 8096
subst 12816 12612 12817 12837 12838
subst 12816 12817 12740 12833 12839
refl 12813
law 12841
subst 12815 12611 12740 12840 12842
+ 1 6403
= 6404 12844
refl 12811
law 12846
subst 12845 59 64 12824 12847
subst 12812 12813 12741 12843 12848
* 6398 1
+ 70 8093
= 12850 12851
spec 5745 8091 5746
spec 12852 1 12853
subst 12810 12811 12741 12849 12854
= 6055 64
= 6054 1
* 3903 5
= 6455 1
+ 233 3351
= 6458 1
+ 5 3351
= 6461 25
refl 12862
law 12864
subst 12863 3351 8091 8102 12865
+ 1 6165
= 6458 12867
spec 56 5 2273
refl 12860
law 12870
subst 12868 233 5 12869 12871
subst 12861 12862 12808 12866 12872
spec 4116 5 4123
subst 12859 12860 12808 12873 12874
= 6054 3939
refl 973
law 12877
subst 12876 844 3903 3927 12878
subst 12857 12858 12808 12875 12879
refl 11497
law 12881
subst 12856 973 12808 12880 12882
subst 12807 12809 12741 12855 12883
subst 12806 11497 12741 12884 12075
subst 12739 12742 12468 12805 12885
refl 12736
law 12887
subst 12738 11498 12468 12886 12888
* 1 11504
= 11505 12890
refl 11499
law 12892
subst 12891 634 11393 11441 12893
subst 12467 12736 12469 12889 12894
subst 12467 12469 12110 12735 12895
refl 12464
law 12897
subst 12466 11499 12110 12896 12898
+ 1 11505
= 11506 12900
= 11503 1
+ 12090 12093
* 3903 12903
+ 6060 12113
* 4006 12905
= 12906 1
+ 12903 12100
+ 12905 1
+ 6060 12239
= 12909 12910
spec 12458 12093 12459
spec 12911 12100 12912
* 51 12903
* 583 12903
+ 12914 12915
* 51 12905
* 590 12905
+ 12917 12918
= 12919 1
+ 12903 12915
+ 12905 12918
= 12922 12909
= 12918 1
+ 12099 12096
spec 12381 12096 12382
* 583 12090
* 583 12093
+ 12927 12928
* 590 6060
* 590 12113
+ 12930 12931
= 12932 1
+ 12099 12928
+ 6063 12931
= 12935 12379
= 12931 1
* 583 12092
* 1 12938
* 590 12112
* 5 12940
= 12941 59
= 12940 1
* 583 12091
* 5 12944
* 590 12084
* 17 12946
= 12947 70
= 12946 1
* 583 435
* 127 12950
* 590 583
* 435 12952
= 12953 2520
spec 4054 435 4055
refl 12951
law 12956
subst 12954 12950 12084 12955 12957
* 12097 435
* 6061 1
* 435 4053
= 12960 12961
spec 3355 583 3356
spec 12962 435 12963
* 12573 435
* 6349 583
= 12966 3944
spec 4054 127 4055
refl 12965
law 12969
subst 12967 12573 12097 12968 12970
= 1 12966
* 6349 1
* 590 2520
= 12973 12974
spec 8081 127 8082
spec 12975 435 12976
subst 12972 12965 12944 12977 12970
subst 12949 12965 12959 12971 12978
subst 12949 12959 12951 12964 12979
subst 12949 12951 12094 12958 12980
refl 12945
law 12982
subst 12948 12944 12094 12981 12983
* 8091 12091
spec 8095 12091 8096
* 3351 12091
* 6165 12084
* 1 12084
= 12988 12989
refl 12987
law 12991
subst 12990 3351 8091 8102 12992
= 1 12988
spec 8109 12091 8110
subst 12994 12987 12938 12995 12992
subst 12943 12987 12985 12993 12996
subst 12943 12985 12945 12986 12997
subst 12943 12945 12095 12984 12998
refl 12939
law 13000
subst 12942 12938 12095 12999 13001
* 3944 12092
* 3947 1
* 5 4053
= 13004 13005
spec 85 583 3966
spec 13006 12092 13007
* 4048 12092
* 4050 12112
* 1 12112
= 13010 13011
refl 13009
law 13013
subst 13012 4048 3944 4056 13014
= 1 13010
spec 8081 1 8082
spec 6124 12092 13017
subst 13016 13009 12928 13018 13014
subst 12937 13009 13003 13015 13019
subst 12937 13003 12939 13008 13020
subst 12937 12939 12096 13002 13021
refl 12934
law 13023
subst 12936 12928 12096 13022 13024
+ 1 12931
= 12932 13026
= 12930 1
* 583 2516
* 1 13029
* 590 2521
* 5 13031
= 13032 59
= 13031 1
* 5 12573
= 6350 70
refl 13035
law 13037
subst 13036 12573 12097 12968 13038
* 8091 127
spec 8095 127 8096
* 3351 127
* 6165 435
= 13043 3293
refl 13042
law 13045
subst 13044 3351 8091 8102 13046
= 1 13043
spec 8109 127 8110
subst 13048 13042 13029 13049 13046
subst 13034 13042 13040 13047 13050
subst 13034 13040 13035 13041 13051
subst 13034 13035 12098 13039 13052
refl 13030
law 13054
subst 13033 13029 12098 13053 13055
* 3944 2516
spec 13006 2516 13007
* 4048 2516
* 4050 2521
* 1 2521
= 13060 13061
refl 13059
law 13063
subst 13062 4048 3944 4056 13064
= 1 13060
spec 6124 2516 13017
subst 13066 13059 12927 13067 13064
subst 13028 13059 13057 13065 13068
subst 13028 13057 13030 13058 13069
subst 13028 13030 12099 13056 13070
refl 12929
law 13072
subst 13027 12927 12099 13071 13073
subst 12933 12934 12925 13025 13074
* 590 12167
+ 12930 4053
= 13076 13077
* 761 8
+ 7961 6170
= 13079 13080
all 13081
spec 74 583 2273
spec 13082 12090 13083
spec 13078 12093 13084
subst 12924 12929 12925 13075 13085
subst 12924 12925 12100 12926 13086
refl 12921
law 13088
subst 12923 12915 12100 13087 13089
+ 1 12918
= 12919 13091
= 12917 1
* 51 12090
* 51 12093
+ 13094 13095
* 51 6060
* 51 12113
+ 13097 13098
= 13099 1
+ 12090 13095
+ 6060 13098
= 13102 12167
spec 56 12093 2273
refl 13101
law 13105
subst 13103 13095 12093 13104 13106
+ 1 13098
= 13099 13108
spec 56 12090 2273
refl 13096
law 13111
subst 13109 13094 12090 13110 13112
subst 13100 13101 12903 13107 13113
* 51 12167
+ 13097 55
= 13115 13116
spec 12724 12090 12725
spec 13117 12093 13118
subst 13093 13096 12903 13114 13119
refl 12916
law 13121
subst 13092 12914 12903 13120 13122
subst 12920 12921 12908 13090 13123
spec 4116 12903 4123
subst 12907 12916 12908 13124 13125
subst 12907 12908 12102 12913 13126
* 3903 11495
* 4006 11502
= 13129 4114
= 11502 1
* 1 6135
+ 64 13132
* 13133 127
+ 3278 7879
* 13135 435
= 13136 1
* 64 127
* 13132 127
+ 13138 13139
* 7879 435
+ 6332 13141
= 13142 1
+ 12090 13139
+ 6060 13141
= 13145 12167
= 13141 1
* 6135 127
* 1 13148
* 3940 435
* 5 13150
= 13151 59
= 13150 1
* 5 2518
* 17 12950
= 13155 70
spec 6112 127 6113
refl 13154
law 13158
subst 13156 2518 12091 13157 13159
spec 6137 127 6138
subst 13153 13154 12092 13160 13161
refl 13149
law 13163
subst 13152 13148 12092 13162 13164
* 7879 1
* 5 4039
= 13166 13167
spec 85 6135 3966
spec 13168 127 13169
subst 13147 13149 12093 13165 13170
refl 13144
law 13172
subst 13146 13139 12093 13171 13173
+ 1 13141
= 13142 13175
spec 12787 127 12788
refl 13140
law 13178
subst 13176 13138 12090 13177 13179
subst 13143 13144 12903 13174 13180
* 13135 1
+ 12785 13166
= 13182 13183
spec 12801 13132 12802
spec 13184 127 13185
subst 13137 13140 12903 13181 13186
= 11502 3293
= 11501 1
+ 1 3293
* 5 13190
* 17 12808
= 13192 1
* 5 3293
+ 59 13194
* 17 8091
+ 69 13196
= 13197 1
+ 64 13194
+ 3278 13196
= 13200 12814
= 13196 1
* 64 435
spec 12787 435 12788
= 6045 3944
refl 1539
law 13206
subst 13205 59 64 12824 13207
= 1 6045
spec 84 435 12829
subst 13209 1539 13194 13210 13207
subst 13202 1539 13203 13208 13211
subst 13202 13203 13132 13204 13212
refl 13199
law 13214
subst 13201 13194 13132 13213 13215
+ 1 13196
= 13197 13217
refl 13195
law 13219
subst 13218 59 64 12824 13220
subst 13198 13199 13133 13216 13221
spec 5730 1 5731
spec 72 3293 13223
subst 13193 13195 13133 13222 13224
= 11501 70
= 973 1
* 11393 1
= 12858 1
+ 55 2520
= 12860 1
+ 1 2520
= 12862 8
refl 13232
law 13234
subst 13233 2520 3293 12620 13235
+ 1 3351
= 12860 13237
spec 56 1 2273
refl 13230
law 13240
subst 13238 55 1 13239 13241
subst 13231 13232 13190 13236 13242
spec 11679 1 11680
subst 13229 13230 13190 13243 13244
= 973 64
refl 10905
law 13247
subst 13246 634 11393 11441 13248
subst 13227 13228 13190 13245 13249
refl 11494
law 13251
subst 13226 10905 13190 13250 13252
subst 13189 13191 13133 13225 13253
subst 13188 11494 13133 13254 11849
subst 13131 13134 12903 13187 13255
refl 13128
law 13257
subst 13130 11495 12903 13256 13258
* 1 11502
= 11503 13260
refl 11496
law 13262
subst 13261 844 3903 3927 13263
subst 12902 13128 12904 13259 13264
subst 12902 12904 12102 13127 13265
refl 11500
law 13267
subst 12901 11496 12102 13266 13268
subst 11507 12464 12111 12899 13269
subst 11507 12111 12106 12463 13270
subst 12107 11500 12106 13271 13268
* 5 12084
* 1 13273
+ 13274 12740
+ 13132 13275
+ 64 13276
+ 112 127
* 13277 13278
* 17 12114
* 5 13280
+ 13281 6089
+ 7879 13282
+ 3278 13283
+ 127 435
* 13284 13285
= 13286 1
+ 12080 12090
+ 13288 12136
+ 3275 6060
+ 13290 12141
= 13291 1
+ 13290 1
= 13293 12199
spec 12522 12090 12523
spec 13294 12136 13295
subst 13292 12146 12106 12197 13296
* 64 13278
* 13276 13278
+ 13298 13299
* 3278 13285
* 13283 13285
+ 13301 13302
= 13303 1
+ 13288 13299
+ 13290 13302
= 13306 13293
= 13302 1
+ 12083 12093
+ 13309 12211
+ 12122 12113
+ 13311 12216
= 13312 1
+ 13311 1
= 13314 12265
* 112 6061
* 17 13316
+ 13317 5
+ 13318 1
+ 13317 8
= 13319 13320
all 13321
spec 23 12083 2273
spec 13322 12093 13323
spec 13315 12211 13324
subst 13313 12228 12136 12263 13325
* 13132 13278
* 13275 13278
+ 13327 13328
* 7879 13285
* 13282 13285
+ 13330 13331
= 13332 1
+ 13309 13328
+ 13311 13331
= 13335 13314
= 13331 1
+ 12087 12096
+ 13338 12285
+ 12125 12117
+ 13340 12290
= 13341 1
+ 13340 1
= 13343 12333
* 435 12317
* 112 13345
* 17 13346
+ 13347 5
+ 13348 1
+ 13347 8
= 13349 13350
all 13351
spec 23 12087 2273
spec 13352 12096 13353
spec 13344 12285 13354
subst 13342 12309 12211 12331 13355
* 13274 13278
* 12740 13278
+ 13357 13358
* 13281 13285
* 6089 13285
+ 13360 13361
= 13362 1
+ 13338 13358
+ 13340 13361
= 13365 13343
= 13361 1
* 12740 127
+ 12746 13368
+ 12748 6333
= 13370 1
+ 12089 13368
+ 12128 6333
= 13373 12165
= 6333 1
* 1 13040
= 6344 59
= 6343 1
subst 13378 13035 12098 13039 13041
refl 13376
law 13380
subst 13377 13040 12098 13379 13381
spec 12776 127 12777
subst 13375 13376 12099 13382 13383
refl 13372
law 13385
subst 13374 13368 12099 13384 13386
+ 1 6333
= 13370 13388
refl 13369
law 13390
subst 13389 12746 12089 12779 13391
subst 13371 13372 12285 13387 13392
* 6089 128
+ 12748 12774
= 13394 13395
* 6092 8
* 6092 5
+ 13398 6367
= 13397 13399
all 13400
spec 74 12740 2273
spec 13401 112 13402
spec 13396 127 13403
subst 13367 13369 12285 13393 13404
refl 13364
law 13406
subst 13366 13358 12285 13405 13407
+ 1 13361
= 13362 13409
= 13360 1
* 13274 112
* 13274 127
+ 13412 13413
* 13281 127
* 13281 435
+ 13415 13416
= 13417 1
+ 12087 13413
+ 12125 13416
= 13420 12163
= 13416 1
* 13273 127
* 1 13423
* 13280 435
* 5 13425
= 13426 59
= 13425 1
* 12084 127
* 5 13429
* 12114 435
* 17 13431
= 13432 70
= 13431 1
* 435 12097
* 583 6061
= 13436 1
* 12091 583
* 12084 1
* 435 4048
= 13439 13440
spec 3355 435 3356
spec 13441 583 13442
* 2518 583
* 12950 590
= 13445 3971
refl 13444
law 13447
subst 13446 2518 12091 13157 13448
= 1 13445
* 12950 1
* 583 2520
= 13451 13452
spec 6125 127 6126
spec 13453 583 13454
subst 13450 13444 13435 13455 13448
subst 13437 13444 13438 13449 13456
subst 13437 13438 12094 13443 13457
* 435 12573
* 583 6349
= 13460 4048
refl 13459
law 13462
subst 13461 12573 12097 12968 13463
* 12114 1
* 583 4053
= 13465 13466
spec 6125 583 6126
spec 13467 127 13468
subst 13434 13459 13435 13464 13469
subst 13434 13435 12094 13458 13470
refl 13430
law 13472
subst 13433 13429 12094 13471 13473
* 13280 1
* 17 13465
= 13475 13476
spec 3287 12084 3288
spec 13477 127 13478
subst 13428 13430 12095 13474 13479
refl 13424
law 13481
subst 13427 13423 12095 13480 13482
* 13281 1
* 5 13475
= 13484 13485
spec 85 13273 3966
spec 13486 127 13487
subst 13422 13424 12096 13483 13488
refl 13419
law 13490
subst 13421 13413 12096 13489 13491
+ 1 13416
= 13417 13493
= 13415 1
* 13273 112
* 1 13496
* 13280 127
* 5 13498
= 13499 59
= 13498 1
* 12084 112
* 5 13502
* 12114 127
* 17 13504
= 13505 70
= 13504 1
* 435 6108
* 583 12762
= 13509 4048
refl 13508
law 13511
subst 13510 6108 6082 12765 13512
spec 13467 112 13468
subst 13507 13508 12555 13513 13514
subst 13507 12555 12085 12588 13515
refl 13503
law 13517
subst 13506 13502 12085 13516 13518
spec 13477 112 13478
subst 13501 13503 12086 13519 13520
refl 13497
law 13522
subst 13500 13496 12086 13521 13523
spec 13486 112 13487
subst 13495 13497 12087 13524 13525
refl 13414
law 13527
subst 13494 13412 12087 13526 13528
subst 13418 13419 13338 13492 13529
* 13281 128
+ 13415 13484
= 13531 13532
* 112 12317
* 17 13534
* 13535 8
* 13535 5
* 13535 1
+ 13537 13538
= 13536 13539
all 13540
spec 74 13274 2273
spec 13541 112 13542
spec 13533 127 13543
subst 13411 13414 13338 13530 13544
refl 13359
law 13546
subst 13410 13357 13338 13545 13547
subst 13363 13364 13339 13408 13548
* 13282 1
+ 13484 12774
= 13550 13551
+ 13535 5
* 13553 1
+ 13538 59
= 13554 13555
all 13556
spec 80 13274 2273
spec 13557 12740 13558
spec 13552 13278 13559
subst 13337 13359 13339 13549 13560
subst 13337 13339 12211 13356 13561
refl 13334
law 13563
subst 13336 13328 12211 13562 13564
+ 1 13331
= 13332 13566
= 13330 1
* 13132 112
+ 13569 13139
* 7879 127
+ 13571 13141
= 13572 1
+ 12083 13139
+ 12122 13141
= 13575 12156
refl 13574
law 13577
subst 13576 13139 12093 13171 13578
= 13572 13175
= 13571 1
* 1 12649
* 3940 127
* 5 13583
= 13584 59
= 13583 1
subst 13586 12643 12082 12648 12650
refl 13582
law 13588
subst 13585 12649 12082 13587 13589
spec 13168 112 13169
subst 13581 13582 12083 13590 13591
refl 13570
law 13593
subst 13580 13569 12083 13592 13594
subst 13573 13574 13309 13579 13595
* 7879 128
+ 13571 13166
= 13597 13598
* 7886 8
* 7886 5
* 7886 1
+ 13601 13602
= 13600 13603
all 13604
spec 74 13132 2273
spec 13605 112 13606
spec 13599 127 13607
subst 13568 13570 13309 13596 13608
refl 13329
law 13610
subst 13567 13327 13309 13609 13611
subst 13333 13334 13310 13565 13612
* 13283 1
+ 13166 13550
= 13614 13615
+ 7886 5
* 13617 1
+ 13602 59
= 13618 13619
all 13620
spec 80 13132 2273
spec 13621 13275 13622
spec 13616 13278 13623
subst 13308 13329 13310 13613 13624
subst 13308 13310 12136 13326 13625
refl 13305
law 13627
subst 13307 13299 12136 13626 13628
+ 1 13302
= 13303 13630
= 13301 1
+ 12745 13138
+ 3279 6332
= 13634 1
+ 12080 13138
+ 3275 6332
= 13637 12149
refl 13636
law 13639
subst 13638 13138 12090 13177 13640
+ 1 6332
= 13634 13642
refl 13633
law 13644
subst 13643 12745 12080 12789 13645
subst 13635 13636 13288 13641 13646
* 3278 128
+ 3279 12785
= 13648 13649
* 3280 8
* 3280 5
+ 13652 3281
= 13651 13653
all 13654
spec 74 64 2273
spec 13655 112 13656
spec 13650 127 13657
subst 13632 13633 13288 13647 13658
refl 13300
law 13660
subst 13631 13298 13288 13659 13661
subst 13304 13305 13289 13629 13662
* 13284 1
+ 12785 13614
= 13664 13665
spec 12801 13276 12802
spec 13666 13278 13667
subst 13287 13300 13289 13663 13668
subst 13287 13289 12106 13297 13669
* 13277 892
* 13284 1686
= 13672 13664
= 2228 7355
spec 15 127 2273
spec 13674 112 13675
refl 13671
law 13677
subst 13673 892 13278 13676 13678
* 1 1686
= 11492 13680
= 11491 1
* 12808 13190
* 6398 12808
= 13684 1
+ 13133 13275
+ 13135 1
+ 7879 1
+ 3278 13688
= 13687 13689
+ 12797 1
+ 3280 8
= 13691 13692
all 13693
spec 23 64 2273
spec 13694 13132 13695
spec 13690 13275 13696
* 8091 13190
+ 13191 13698
* 6088 12808
+ 13192 13700
= 13701 1
+ 13133 13698
+ 13135 13700
= 13704 13687
= 13700 1
+ 12740 13274
+ 6089 1
+ 1 6089
= 13708 13709
spec 15 12740 2273
spec 13710 13274 13711
* 8091 3293
+ 12611 13713
* 6088 8091
+ 6403 13715
= 13716 1
+ 12740 13713
+ 6089 13715
= 13719 13708
= 13715 1
* 5 12989
* 5 12114
* 17 13723
= 13724 1
* 64 12084
spec 12787 12084 12788
* 59 12084
* 69 12114
* 1 12114
= 13729 13730
refl 13728
law 13732
subst 13731 59 64 12824 13733
= 1 13729
spec 84 12084 12829
subst 13735 13728 13722 13736 13733
subst 13725 13728 13726 13734 13737
subst 13725 13726 13274 13727 13738
* 583 3293
* 5 13740
* 590 8091
* 17 13742
= 13743 70
= 13742 1
* 1 12950
* 5 12952
= 13747 59
refl 13746
law 13749
subst 13748 12950 12084 12955 13750
* 3944 435
spec 13006 435 13007
* 4048 435
* 4050 583
= 13755 3944
refl 13754
law 13757
subst 13756 4048 3944 4056 13758
= 1 13755
spec 6124 435 13017
subst 13760 13754 13740 13761 13758
subst 13745 13754 13752 13759 13762
subst 13745 13752 13746 13753 13763
subst 13745 13746 12989 13751 13764
refl 13741
law 13766
subst 13744 13740 12989 13765 13767
spec 8095 3293 8096
subst 13721 13741 13722 13768 13769
subst 13721 13722 13274 13739 13770
refl 13718
law 13772
subst 13720 13713 13274 13771 13773
+ 1 13715
= 13716 13775
refl 13714
law 13777
subst 13776 12611 12740 12840 13778
subst 13717 13718 13707 13774 13779
* 6088 8
+ 6403 8093
= 13781 13782
* 6091 8
* 6091 5
+ 13785 6358
= 13784 13786
all 13787
spec 74 8091 2273
spec 13788 1 13789
spec 13783 3293 13790
subst 13706 13714 13707 13780 13791
subst 13706 13707 13275 13712 13792
refl 13703
law 13794
subst 13705 13698 13275 13793 13795
+ 1 13700
= 13701 13797
refl 13699
law 13799
subst 13798 13191 13133 13225 13800
subst 13702 13703 13686 13796 13801
spec 12852 13190 12853
subst 13685 13699 13686 13802 13803
subst 13685 13686 13277 13697 13804
* 12808 10905
* 6398 973
= 13807 12850
refl 13806
law 13809
subst 13808 10905 13190 13250 13810
* 1 973
= 11491 13812
refl 10906
law 13814
subst 13813 973 12808 12880 13815
subst 13682 13806 13683 13811 13816
subst 13682 13683 13277 13805 13817
refl 10907
law 13819
subst 13681 10906 13277 13818 13820
subst 11493 13671 13279 13679 13821
subst 11493 13279 12106 13670 13822
subst 11493 12106 11500 13272 13823
subst 11493 11500 6054 12079 13824
mp 10908 11490 13825
mp 10904 2273 13826
intro 13827
gen 13828
mp 5969 5970 13829
intro 13830
dne 13831
mp 10872 2273 13832
intro 13833
gen 13834
mp 5969 5970 13835
intro 13836
dne 13837
mp 10839 2273 13838
intro 13839
gen 13840
mp 5969 5970 13841
intro 13842
dne 13843
intro 13844
intro 13845
intro 13846
gen 13847
gen 13848
gen 13849
gen 13850
gen 13851
mp 1724 10814 13852
intro 13853
mp 1211 2273 2273
intro 13855
intro 13856
mp 1213 2273 13857
intro 13858
dne 13859
spec 1106 112 2273
mp 1034 13861 2273
intro 13862
mp 1108 13860 13863
= 10440 112
= 10441 127
* 2503 590
= 13867 435
* 2518 761
= 13869 583
* 12950 794
= 13871 1
= 1 590
= 2429 1122
imp 13874 89
all 13875
imp 13876 89
+ 1127 794
= 17 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13877 13883
imp 13884 89
imp 13885 89
imp 1118 13886
imp 13887 89
imp 13888 89
imp 247 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
= 2609 2299
imp 13898 89
all 13899
imp 13900 89
+ 2304 894
= 17 13902
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 13901 13907
imp 13908 89
imp 13909 89
imp 2296 13910
imp 13911 89
imp 13912 89
imp 247 13913
imp 13914 89
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
= 736 2299
imp 13922 89
all 13923
imp 13924 89
+ 2304 112
= 17 13926
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
imp 13925 13931
imp 13932 89
imp 13933 89
imp 2296 13934
imp 13935 89
imp 13936 89
imp 247 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
= 590 1
imp 13945 13946
imp 13921 13947
= 736 2450
imp 13949 89
all 13950
imp 13951 89
+ 2455 112
= 17 13953
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
imp 13952 13958
imp 13959 89
imp 13960 89
imp 2447 13961
imp 13962 89
imp 13963 89
imp 247 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 13972 104
imp 2681 13973
all 13974
spec 1441 894 2273
spec 13975 583 13976
spec 13948 17 13977
mp 13897 13978 2273
mp 1147 13979 2273
refl 583
law 13981
subst 13873 583 17 13980 13982
* 3293 794
= 13984 112
= 1 583
= 2278 1159
imp 13987 89
all 13988
imp 13989 89
+ 1164 761
= 17 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13990 13996
imp 13997 89
imp 13998 89
imp 1155 13999
imp 14000 89
imp 14001 89
imp 247 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
= 736 1122
imp 14011 89
all 14012
imp 14013 89
+ 1127 112
= 17 14015
imp 14016 89
all 14017
imp 14018 89
imp 14019 89
imp 14014 14020
imp 14021 89
imp 14022 89
imp 1118 14023
imp 14024 89
imp 14025 89
imp 247 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 2505
imp 13897 14035
imp 13945 104
imp 2889 14037
all 14038
spec 1441 794 2273
spec 14039 435 14040
spec 14036 5 14041
mp 14010 14042 2273
mp 1184 14043 2273
refl 435
law 14045
subst 13986 435 5 14044 14046
* 70 794
= 14048 112
= 1097 1513
imp 14050 89
all 14051
imp 14052 89
+ 1518 590
= 17 14054
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 14053 14059
imp 14060 89
imp 14061 89
imp 1510 14062
imp 14063 89
imp 14064 89
imp 247 14065
imp 14066 89
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
all 14071
imp 14072 89
= 2278 1478
imp 14074 89
all 14075
imp 14076 89
+ 1483 761
= 17 14078
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
imp 14077 14083
imp 14084 89
imp 14085 89
imp 1475 14086
imp 14087 89
imp 14088 89
imp 247 14089
imp 14090 89
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
all 14095
imp 14096 89
imp 7467 8452
imp 14097 14098
imp 7411 104
imp 1184 14100
all 14101
spec 1441 590 2273
spec 14102 127 14103
spec 14099 1 14104
mp 14073 14105 2273
= 633 4718
imp 14107 89
all 14108
imp 14109 89
+ 4723 127
= 17 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14110 14116
imp 14117 89
imp 14118 89
imp 4717 14119
imp 14120 89
imp 14121 89
imp 247 14122
imp 14123 89
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
+ 794 590
= 1109 14131
= 4927 6296
= 127 761
imp 14133 14134
= 7355 13
= 435 5
imp 14136 14137
all 14138
spec 46 112 2273
spec 14139 590 14140
spec 14135 794 14141
+ 894 127
= 14143 1
+ 894 761
= 1 14145
refl 14131
law 14147
subst 14146 14131 894 2273 14148
subst 14144 894 14131 14149 2273
mp 14132 14142 14150
subst 14130 112 590 14151 2273
mp 4769 14106 14152
subst 4863 127 1 14153 4889
subst 14049 1 127 14154 2273
subst 13985 5 435 14047 14155
subst 13872 17 583 13983 14156
intro 14157
mp 1186 2273 2273
intro 14159
intro 14160
mp 1188 2273 14161
intro 14162
dne 14163
mp 1186 14158 14164
intro 14165
mp 999 2273 2273
intro 14167
intro 14168
mp 1188 2273 14169
intro 14170
dne 14171
mp 999 14166 14172
intro 14173
mp 1189 2273 2273
intro 14175
intro 14176
mp 1191 2273 14177
intro 14178
dne 14179
mp 1189 14174 14180
intro 14181
mp 1184 2273 2273
intro 14183
intro 14184
mp 1191 2273 14185
intro 14186
dne 14187
mp 1184 14182 14188
intro 14189
mp 1192 2273 2273
intro 14191
intro 14192
mp 1194 2273 14193
intro 14194
dne 14195
mp 1192 14190 14196
intro 14197
mp 1147 2273 2273
intro 14199
intro 14200
mp 1194 2273 14201
intro 14202
dne 14203
mp 1147 14198 14204
intro 14205
mp 1195 2273 2273
intro 14207
intro 14208
mp 1197 2273 14209
intro 14210
dne 14211
mp 1195 14206 14212
intro 14213
mp 1110 2273 2273
intro 14215
intro 14216
mp 1197 2273 14217
intro 14218
dne 14219
mp 1110 14214 14220
intro 14221
mp 1198 14222 2273
mp 13870 2273 14223
intro 14224
gen 14225
mp 1200 2273 14226
intro 14227
dne 14228
mp 13868 2273 14229
intro 14230
gen 14231
mp 1203 2273 14232
intro 14233
dne 14234
mp 13866 2273 14235
intro 14236
gen 14237
mp 1206 2273 14238
intro 14239
dne 14240
mp 13865 2273 14241
intro 14242
gen 14243
mp 1209 13864 14244
intro 14245
dne 14246
intro 14247
intro 14248
intro 14249
intro 14250
intro 14251
gen 14252
gen 14253
gen 14254
gen 14255
gen 14256
gen 14257
gen 14258
mp 1454 13854 14259
intro 14260
= 633 10723
imp 14262 89
all 14263
imp 14264 89
+ 10728 127
= 17 14266
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 14265 14271
imp 14272 89
imp 14273 89
imp 10721 14274
imp 14275 89
imp 14276 89
imp 247 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 10748 104
imp 14285 14286
all 14287
all 14288
imp 1441 14289
all 14290
imp 1341 104
imp 1282 14292
all 14293
all 14294
ind 1441
spec 1343 5 2273
mp 1282 14297 2273
subst 8478 51 1 10709 14298
intro 14299
intro 14300
gen 14301
gen 14302
mp 14295 14296 14303
= 17 374
imp 14305 89
imp 999 14306
imp 14307 89
imp 14308 89
all 14309
= 169 903
imp 14311 89
all 14312
imp 14313 89
imp 14314 286
all 14315
all 14316
* 5178 5
s 14318
= 736 14319
imp 14320 89
all 14321
imp 14322 89
* 1 14319
+ 14324 112
= 17 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 14323 14330
imp 14331 89
imp 14332 89
imp 14317 14333
imp 14334 89
imp 14335 89
imp 247 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
= 5 642
imp 14345 89
imp 2270 14346
imp 14347 89
imp 14348 89
all 14349
imp 14350 89
imp 14344 14351
spec 1412 17 2273
spec 14352 5 14353
mp 14285 14354 2273
= 17 642
imp 14356 89
imp 2270 14357
imp 14358 89
imp 14359 89
all 14360
= 633 14319
imp 14362 89
all 14363
imp 14364 89
+ 14324 127
= 17 14366
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 14365 14371
imp 14372 89
imp 14373 89
imp 14317 14374
imp 14375 89
imp 14376 89
imp 247 14377
imp 14378 89
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
= 169 1043
imp 14386 89
all 14387
imp 14388 89
imp 14389 286
all 14390
all 14391
* 5303 5
s 14393
= 736 14394
imp 14395 89
all 14396
imp 14397 89
* 1 14394
+ 14399 112
= 17 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 89
imp 14398 14405
imp 14406 89
imp 14407 89
imp 14392 14408
imp 14409 89
imp 14410 89
imp 247 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
= 5 10905
imp 14420 89
imp 5967 14421
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
imp 14419 14426
spec 1412 112 2273
spec 14427 5 14428
mp 14385 14429 2273
= 11508 1
mp 14356 2273 2273
intro 14432
intro 14433
mp 14358 2273 14434
intro 14435
dne 14436
subst 5791 17 642 14437 5859
= 11508 10905
imp 5967 8478
imp 930 14440
imp 6848 104
imp 1820 14442
all 14443
spec 14444 5 2273
spec 14441 1 14445
= 112 639
imp 14447 89
imp 965 14448
mp 965 2273 2273
intro 14450
intro 14451
mp 14449 2273 14452
intro 14453
dne 14454
mp 965 14446 14455
mp 2270 2273 2273
intro 14457
intro 14458
mp 14358 2273 14459
intro 14460
dne 14461
mp 2270 14456 14462
refl 639
law 14464
subst 14439 5 1 14463 14465
subst 14431 642 17 14438 14466
mp 14447 2273 2273
intro 14468
intro 14469
mp 14449 2273 14470
intro 14471
dne 14472
subst 10439 639 17 14467 14473
mp 9545 2273 14474
intro 14475
gen 14476
mp 14361 14430 14477
intro 14478
dne 14479
mp 37 2273 14480
intro 14481
gen 14482
mp 14310 14355 14483
intro 14484
dne 14485
intro 14486
intro 14487
gen 14488
gen 14489
intro 14490
gen 14491
mp 14291 14304 14492
mp 1442 14261 14493
intro 14494
imp 14310 89
= 112 642
imp 14497 89
imp 2270 14498
imp 14499 89
imp 14500 89
all 14501
imp 14502 89
s 11508
= 7 14504
imp 14505 89
all 14506
imp 14507 89
* 1 14504
+ 14509 5
= 112 14510
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
imp 14508 14515
imp 14516 89
imp 14517 89
all 14518
= 435 259
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 257 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
all 14529
spec 406 5 2273
spec 14530 1 14531
spec 404 112 14532
= 127 10905
imp 14534 89
imp 5967 14535
imp 14536 89
imp 14537 89
all 14538
imp 14539 89
spec 14538 1 2273
= 127 240
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 238 14546
imp 14547 89
= 583 259
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
imp 257 14553
imp 14554 89
= 583 278
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 276 14560
imp 14561 89
imp 14555 14562
imp 969 14563
all 14564
all 14565
= 169 974
imp 14567 89
all 14568
imp 14569 89
+ 979 17
= 127 14571
imp 14572 89
all 14573
imp 14574 89
imp 14575 89
imp 14570 14576
imp 14577 89
imp 14578 89
imp 14566 14579
imp 14580 89
imp 14581 89
imp 14548 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
spec 2268 17 2273
s 4093
= 232 14589
imp 14590 89
all 14591
imp 14592 89
* 1 14589
+ 14594 51
= 112 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14593 14600
imp 14601 89
* 270 127
s 14603
= 269 14604
imp 14605 89
all 14606
imp 14607 89
* 1 14604
+ 14609 267
= 435 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14608 14615
imp 14616 89
imp 818 14617
imp 1372 14618
all 14619
all 14620
imp 14621 14518
imp 14622 89
imp 14623 89
imp 14602 14624
imp 14625 89
spec 14585 5 2273
mp 14602 2273 2273
= 7 455
imp 14629 89
all 14630
imp 14631 89
* 1 455
+ 14633 5
= 583 14634
imp 14635 89
all 14636
imp 14637 89
imp 14638 89
imp 14632 14639
imp 14640 89
+ 4718 1
* 8696 435
s 14643
= 14642 14644
imp 14645 89
all 14646
imp 14647 89
* 1 14644
+ 14649 2161
= 583 14650
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
imp 14648 14655
imp 14656 89
imp 14641 14657
imp 5434 14658
* 270 583
s 14660
= 269 14661
imp 14662 89
all 14663
imp 14664 89
* 1 14661
+ 14666 267
= 590 14667
imp 14668 89
all 14669
imp 14670 89
imp 14671 89
imp 14665 14672
imp 14673 89
imp 599 14674
imp 14389 14675
all 14676
spec 14677 5 2273
spec 14659 1 14678
= 2530 938
imp 14680 89
all 14681
imp 14682 89
= 2859 5
imp 14684 89
all 14685
imp 14686 89
= 736 5
imp 14688 89
all 14689
imp 14690 89
imp 14687 14691
imp 5624 14692
imp 108 9554
imp 8936 14694
all 14695
spec 125 6 2273
spec 14696 583 14697
spec 14693 844 14698
mp 1372 14699 2273
spec 102 583 2273
mp 14683 14700 14701
mp 10718 14679 14702
mp 818 14703 2273
intro 14704
intro 14705
gen 14706
gen 14707
mp 14621 2273 14708
mp 14517 14709 2273
intro 14710
mp 14623 14628 14711
intro 14712
mp 14626 14627 14713
intro 14714
mp 14587 14588 14715
intro 14716
mp 2270 2273 14717
+ 1377 1
* 1643 17
s 14720
= 14719 14721
imp 14722 89
all 14723
imp 14724 89
* 1 14721
+ 14726 1376
= 112 14727
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 14725 14732
imp 14733 89
= 633 14721
imp 14735 89
all 14736
imp 14737 89
+ 14726 127
= 112 14739
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 14738 14744
imp 14745 89
* 5178 112
s 14747
= 902 14748
imp 14749 89
all 14750
imp 14751 89
* 1 14748
+ 14753 435
= 127 14754
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
imp 14752 14759
imp 14760 89
= 7 14748
imp 14762 89
all 14763
imp 14764 89
+ 14753 5
= 127 14766
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 14765 14771
imp 14772 89
imp 14773 10439
imp 14761 14774
* 5303 127
s 14776
= 169 14777
imp 14778 89
all 14779
imp 14780 89
* 1 14777
+ 14782 17
= 435 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14781 14788
imp 14789 89
= 7 14777
imp 14791 89
all 14792
imp 14793 89
+ 14782 5
= 435 14795
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
imp 14794 14800
imp 14801 89
imp 14802 104
imp 14790 14803
all 14804
= 169 455
imp 14806 89
all 14807
imp 14808 89
+ 14633 17
= 583 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14809 14815
imp 14816 89
imp 14641 104
imp 14817 14818
all 14819
all 14820
= 590 533
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
imp 531 14826
imp 14827 89
= 590 688
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 687 14833
imp 14834 89
imp 14835 104
imp 14828 14836
all 14837
all 14838
all 14839
spec 701 17 2273
spec 14840 5 14841
spec 14821 632 14842
spec 14805 112 14843
spec 14775 642 14844
mp 14746 14845 2273
= 902 634
imp 14847 89
all 14848
imp 14849 89
= 2829 844
imp 14851 89
all 14852
imp 14853 89
s 11510
= 7 14855
imp 14856 89
all 14857
imp 14858 89
* 1 14855
+ 14860 5
= 127 14861
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
imp 14859 14866
imp 14867 89
+ 974 1
= 14869 14748
imp 14870 89
all 14871
imp 14872 89
+ 14753 973
= 127 14874
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
imp 14873 14879
imp 14880 89
imp 14868 14881
imp 14854 14882
imp 10718 14618
all 14884
spec 14885 127 2273
spec 14883 1 14886
spec 92 632 2273
mp 14850 14887 14888
mp 14517 14889 2273
mp 14734 14846 14890
mp 14497 14718 14891
intro 14892
mp 14500 14541 14893
intro 14894
mp 14540 2273 14895
intro 14896
gen 14897
mp 14519 14533 14898
intro 14899
dne 14900
intro 14901
mp 1356 2273 2273
intro 14903
intro 14904
mp 1358 2273 14905
intro 14906
dne 14907
mp 1356 14902 14908
intro 14909
mp 851 2273 2273
intro 14911
intro 14912
mp 1358 2273 14913
intro 14914
dne 14915
mp 851 14910 14916
intro 14917
mp 1359 2273 2273
intro 14919
intro 14920
mp 1361 2273 14921
intro 14922
dne 14923
mp 1359 14918 14924
intro 14925
mp 247 2273 2273
intro 14927
intro 14928
mp 1361 2273 14929
intro 14930
dne 14931
mp 247 14926 14932
intro 14933
mp 1362 14934 2273
mp 14503 2273 14935
intro 14936
gen 14937
mp 1364 2273 14938
intro 14939
dne 14940
mp 14496 2273 14941
intro 14942
gen 14943
mp 1367 2273 14944
intro 14945
dne 14946
intro 14947
gen 14948
gen 14949
mp 1413 14495 14950
intro 14951
= 5 51
= 17 51
= 633 14589
imp 14955 89
all 14956
imp 14957 89
+ 14594 127
= 112 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
= 7 14589
imp 14967 89
all 14968
imp 14969 89
+ 14594 5
= 112 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14970 14976
imp 14977 89
imp 14978 9549
imp 14966 14979
s 4096
= 169 14981
imp 14982 89
all 14983
imp 14984 89
* 1 14981
+ 14986 17
= 127 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 14985 14992
imp 14993 89
= 7 14981
imp 14995 89
all 14996
imp 14997 89
+ 14986 5
= 127 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14998 15004
imp 15005 89
imp 15006 104
imp 14994 15007
all 15008
= 583 533
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 531 15014
imp 15015 89
= 583 688
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 687 15021
imp 15022 89
imp 15023 104
imp 15016 15024
all 15025
all 15026
all 15027
spec 701 5 2273
spec 15028 1 15029
spec 699 0 15030
spec 15009 17 15031
spec 14980 51 15032
mp 1329 15033 2273
mp 247 15034 2273
intro 15035
mp 1329 2273 2273
intro 15037
intro 15038
mp 1331 2273 15039
intro 15040
dne 15041
mp 1329 15036 15042
intro 15043
mp 289 2273 2273
intro 15045
intro 15046
mp 1331 2273 15047
intro 15048
dne 15049
mp 289 15044 15050
intro 15051
mp 1332 2273 2273
intro 15053
intro 15054
mp 1334 2273 15055
intro 15056
dne 15057
mp 1332 15052 15058
intro 15059
mp 1334 2273 14929
intro 15061
dne 15062
mp 247 15060 15063
intro 15064
mp 1335 15065 2273
mp 14954 2273 15066
intro 15067
gen 15068
mp 1337 2273 15069
intro 15070
dne 15071
mp 14953 2273 15072
intro 15073
gen 15074
mp 1340 2273 15075
intro 15076
dne 15077
intro 15078
gen 15079
mp 1344 14952 15080
intro 15081
imp 204 89
spec 630 1 2273
spec 629 5 15084
mp 15083 15085 2273
mp 186 2273 15086
intro 15087
dne 15088
intro 15089
gen 15090
gen 15091
mp 1317 15082 15092
intro 15093
imp 251 1231
= 2 17
imp 15096 89
all 15097
imp 15098 89
= 1233 435
imp 930 1291
imp 15101 89
imp 15102 89
imp 15100 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
all 15115
imp 15116 89
imp 15099 15117
imp 15118 89
imp 15095 15119
imp 15120 89
* 55 51
= 15122 1
+ 0 5
= 15124 5
+ 0 17
= 15126 17
= 15122 5
= 736 0
imp 15129 89
all 15130
imp 15131 89
imp 15132 1231
= 2 112
imp 15134 89
all 15135
imp 15136 89
= 1233 583
imp 1070 1291
imp 15139 89
imp 15140 89
imp 15138 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
imp 15137 15155
imp 15156 89
imp 15133 15157
imp 15158 89
imp 15128 15159
imp 1402 15160
imp 301 15161
imp 1437 15162
imp 15127 15163
= 1233 112
= 633 0
imp 15166 89
all 15167
imp 15168 89
imp 15169 1231
= 2 127
imp 15171 89
all 15172
imp 15173 89
= 1233 590
imp 1796 1291
imp 15176 89
imp 15177 89
imp 15175 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 15174 15192
imp 15193 89
imp 15170 15194
imp 15195 89
imp 1284 15196
imp 999 15197
imp 1282 15198
imp 10196 15199
imp 15165 15200
all 15201
+ 0 127
= 15203 127
= 902 0
imp 15205 89
all 15206
imp 15207 89
imp 15208 1231
= 2 435
imp 15210 89
all 15211
imp 15212 89
= 1233 761
imp 1503 1291
imp 15215 89
imp 15216 89
imp 15214 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
all 15229
imp 15230 89
imp 15213 15231
imp 15232 89
imp 15209 15233
imp 15234 89
imp 1284 15235
imp 2270 15236
imp 1282 15237
imp 1258 15238
imp 15204 15239
all 15240
all 15241
= 2829 0
imp 15243 89
all 15244
imp 15245 89
imp 15246 1231
= 2 583
imp 15248 89
all 15249
imp 15250 89
= 1233 794
imp 5153 1291
imp 15253 89
imp 15254 89
imp 15252 15255
imp 15256 89
imp 15257 89
all 15258
imp 15259 89
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
all 15267
imp 15268 89
imp 15251 15269
imp 15270 89
imp 15247 15271
imp 15272 89
imp 1284 15273
imp 999 15274
imp 1282 15275
imp 930 15276
imp 15100 15277
all 15278
all 15279
all 15280
= 1097 0
imp 15282 89
all 15283
imp 15284 89
imp 15285 1102
= 2 590
imp 15287 89
all 15288
imp 15289 89
= 1233 894
imp 1282 1190
imp 15292 89
imp 15293 89
imp 1147 15294
imp 15295 89
imp 15296 89
imp 15291 15297
imp 15298 89
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15290 15311
imp 15312 89
imp 15286 15313
imp 15314 89
imp 1096 15315
imp 999 15316
imp 1282 15317
imp 1070 15318
imp 15138 15319
all 15320
all 15321
all 15322
all 15323
spec 10386 0 10387
spec 15324 51 15325
spec 15281 5 15326
spec 15242 1 15327
spec 15202 51 15328
spec 15164 1 15329
spec 3 5 2273
mp 15125 15330 15331
mp 843 15332 2273
mp 301 15333 2273
mp 843 15334 2273
* 233 51
= 15336 1
= 15336 52
refl 15122
law 15339
subst 15338 55 1 13239 15340
subst 15337 52 1 4014 15341
mp 15123 15335 15342
mp 15121 2273 15343
intro 15344
gen 15345
mp 887 10126 15346
intro 15347
dne 15348
gen 15349
mp 1313 15094 15350
intro 15351
spec 181 583 2273
= 2530 5
imp 15354 89
all 15355
imp 15356 89
= 2278 5
imp 15358 89
all 15359
imp 15360 89
imp 15357 15361
imp 2528 15362
imp 108 3870
imp 2433 15364
all 15365
spec 125 844 2273
spec 15366 435 15367
spec 15363 583 15368
mp 1101 15369 2273
mp 1108 15370 13863
mp 10306 15353 15371
intro 15372
dne 15373
intro 15374
mp 1103 2273 15375
+ 761 583
= 15377 794
imp 6848 3568
imp 15379 89
imp 15380 89
imp 2608 15381
imp 15382 89
imp 15383 89
imp 5153 15384
imp 15385 89
imp 15386 89
imp 15378 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
spec 1208 112 2273
+ 590 435
= 15400 761
= 1097 1478
imp 15402 89
all 15403
imp 15404 89
+ 1483 590
= 17 15406
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
imp 15405 15411
imp 15412 89
imp 15413 89
imp 1475 15414
imp 15415 89
imp 15416 89
imp 247 15417
imp 15418 89
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
all 15423
imp 15424 89
imp 11739 89
imp 5967 15426
imp 15427 89
imp 15428 89
imp 1538 15429
imp 15430 89
imp 15431 89
imp 15425 15432
imp 15433 89
imp 15434 89
imp 15401 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
spec 15396 17 2273
imp 11731 89
imp 2270 15445
imp 15446 89
imp 15447 89
imp 1070 15448
imp 15449 89
imp 15450 89
imp 2853 15451
imp 15452 89
imp 15453 89
imp 3376 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
spec 15441 5 2273
spec 15457 1 2273
mp 1034 2273 2273
mp 1070 2273 2273
mp 1096 14167 2273
intro 15464
mp 1617 8665 15465
intro 15466
mp 1734 15463 15467
intro 15468
mp 1737 15462 15469
intro 15470
mp 1740 15461 15471
intro 15472
mp 15459 15460 15473
intro 15474
mp 15443 15444 15475
intro 15476
mp 15398 15399 15477
intro 15478
intro 15479
mp 1211 15376 15480
intro 15481
intro 15482
intro 15483
intro 15484
intro 15485
intro 15486
gen 15487
gen 15488
gen 15489
gen 15490
gen 15491
gen 15492
gen 15493
mp 1226 15352 15494
intro 15495
intro 8852
mp 891 2273 15497
spec 181 5 2273
imp 108 14691
imp 1731 15500
spec 14696 1 14697
spec 15501 5 15502
mp 186 15503 2273
mp 204 15504 2273
mp 10130 15499 15505
intro 15506
dne 15507
intro 15508
mp 1026 15498 15509
intro 15510
intro 15511
gen 15512
gen 15513
mp 1032 15496 15514
intro 15515
imp 1368 89
all 15517
imp 15518 89
imp 888 15519
all 15520
imp 1341 89
all 15522
imp 15523 89
ind 888
spec 15522 51 2273
mp 301 15526 2273
intro 15527
mp 15524 15525 15528
imp 10748 89
all 15530
imp 15531 89
spec 15530 58 2273
s 5084
+ 15534 1
= 15535 10723
imp 15536 89
all 15537
imp 15538 89
+ 10728 5084
= 17 15540
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 15539 15545
imp 15546 89
imp 15547 89
imp 10721 15548
imp 15549 89
imp 15550 89
imp 247 15551
imp 15552 89
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
all 15557
imp 15558 89
imp 1402 15559
spec 884 5 2273
spec 15560 1 15561
mp 843 15562 2273
mp 882 15533 15563
intro 15564
mp 15532 2273 15565
intro 15566
gen 15567
mp 887 2273 15568
intro 15569
dne 15570
intro 15571
gen 15572
mp 15521 15529 15573
mp 889 15516 15574
intro 15575
* 634 127
s 15577
+ 15578 1
= 15579 10723
imp 15580 89
all 15581
imp 15582 89
+ 10728 15577
= 17 15584
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
imp 15583 15589
imp 15590 89
imp 15591 89
imp 10721 15592
imp 15593 89
imp 15594 89
imp 247 15595
imp 15596 89
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
all 15601
imp 15602 89
* 844 435
s 15604
+ 15605 1
= 15606 14319
imp 15607 89
all 15608
imp 15609 89
+ 14324 15604
= 17 15611
imp 15612 89
all 15613
imp 15614 89
imp 15615 89
imp 15610 15616
imp 15617 89
imp 15618 89
imp 14317 15619
imp 15620 89
imp 15621 89
imp 247 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
all 15628
imp 15629 89
= 7 452
imp 15631 89
all 15632
imp 15633 89
* 1 452
+ 15635 5
= 583 15636
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
imp 15634 15641
imp 15642 89
imp 15643 266
imp 14314 15644
all 15645
all 15646
imp 15647 89
imp 15618 15648
imp 15649 89
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
all 15654
imp 599 266
imp 14389 15656
all 15657
all 15658
imp 15659 89
imp 14407 15660
imp 15661 89
imp 15662 89
all 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
* 369 17
= 794 763
imp 15670 89
all 15671
imp 15672 89
imp 15673 89
imp 760 15674
imp 15675 89
imp 15676 266
imp 754 15677
all 15678
all 15679
imp 15680 89
imp 750 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
all 15689
all 15690
spec 786 5 2273
spec 15691 1 15692
spec 784 369 15693
spec 15668 15669 15694
* 938 583
s 15696
+ 15697 1
= 15698 14394
imp 15699 89
all 15700
imp 15701 89
+ 14399 15696
= 17 15703
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
imp 15702 15708
imp 15709 89
imp 15710 89
imp 14392 15711
imp 15712 89
imp 15713 89
imp 247 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
* 903 590
s 15723
+ 15724 1
= 15725 9451
imp 15726 89
all 15727
imp 15728 89
+ 9456 15723
= 17 15730
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 15729 15735
imp 15736 89
imp 15737 89
imp 9449 15738
imp 15739 89
imp 15740 89
imp 247 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
= 112 240
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 238 15754
imp 15755 89
= 435 278
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 276 15761
imp 15762 89
imp 14526 15763
imp 14389 15764
all 15765
all 15766
= 112 15703
imp 15768 89
all 15769
imp 15770 89
imp 15771 89
imp 15702 15772
imp 15773 89
imp 15774 89
imp 15767 15775
imp 15776 89
imp 15777 89
imp 15756 15778
imp 15779 89
imp 15780 89
all 15781
imp 15782 89
spec 15747 5 2273
spec 15781 1 2273
= 232 14981
imp 15786 89
all 15787
imp 15788 89
+ 14986 51
= 127 15790
imp 15791 89
all 15792
imp 15793 89
imp 15794 89
imp 15789 15795
imp 15796 89
= 302 844
imp 15798 89
all 15799
imp 15800 89
= 302 938
imp 15802 89
all 15803
imp 15804 89
* 51 127
s 15806
= 7 15807
imp 15808 89
all 15809
imp 15810 89
* 1 15807
+ 15812 5
= 435 15813
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 15811 15818
imp 15819 89
imp 15820 14978
imp 15805 15821
spec 15646 0 2273
spec 15822 51 15823
spec 306 435 2273
mp 15801 15824 15825
mp 15797 15826 2273
mp 247 2273 15827
= 5 590
imp 15829 89
* 270 435
s 15831
= 269 15832
imp 15833 89
all 15834
imp 15835 89
* 1 15832
+ 15837 267
= 583 15838
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 15836 15843
imp 15844 89
= 9432 903
imp 15846 89
all 15847
imp 15848 89
= 8697 1043
imp 15850 89
all 15851
imp 15852 89
* 8696 583
s 15854
= 7 15855
imp 15856 89
all 15857
imp 15858 89
* 1 15855
+ 15860 5
= 590 15861
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15859 15866
imp 15867 89
* 8696 127
s 15869
= 7 15870
imp 15871 89
all 15872
imp 15873 89
* 1 15870
+ 15875 5
= 435 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15874 15881
imp 15882 89
imp 15868 15883
imp 15853 15884
imp 770 15643
imp 9446 15886
all 15887
spec 15888 6 2273
spec 15885 58 15889
= 8697 6
imp 15891 89
all 15892
imp 15893 89
imp 14691 15894
spec 175 6 2273
spec 15895 590 15896
mp 969 15897 2273
mp 15849 15890 15898
= 736 794
imp 15900 89
all 15901
imp 15902 89
* 369 583
s 15904
= 7 15905
imp 15906 89
all 15907
imp 15908 89
* 1 15905
+ 15910 5
= 590 15911
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 15909 15916
imp 15917 89
= 14642 15855
imp 15919 89
all 15920
imp 15921 89
+ 15860 2161
= 590 15923
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 15922 15928
imp 15929 89
imp 15918 15930
imp 15903 15931
* 270 590
s 15933
= 269 15934
imp 15935 89
all 15936
imp 15937 89
* 1 15934
+ 15939 267
= 761 15940
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 15938 15945
imp 15946 89
imp 770 15947
imp 898 15948
all 15949
spec 15950 5 2273
spec 15932 1 15951
mp 969 15952 2273
all 15888
imp 1917 804
all 15955
all 15956
= 736 1043
imp 15958 89
all 15959
imp 15960 89
imp 695 15918
imp 15961 15962
imp 15957 15963
* 168 794
s 15965
= 7 15966
imp 15967 89
all 15968
imp 15969 89
* 1 15966
+ 15971 5
= 894 15972
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
imp 15970 15977
imp 15978 89
imp 15979 770
imp 1583 15980
all 15981
all 15982
imp 15643 770
imp 9446 15984
imp 15983 15985
all 15986
* 168 894
s 15988
= 7 15989
imp 15990 89
all 15991
imp 15992 89
* 1 15989
+ 15994 5
= 1035 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15993 16000
imp 16001 89
imp 16002 803
imp 582 16003
all 16004
all 16005
imp 599 803
imp 811 16007
imp 16006 16008
all 16009
all 16010
* 168 1035
s 16012
= 7 16013
imp 16014 89
all 16015
imp 16016 89
* 1 16013
+ 16018 5
= 1156 16019
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 16017 16024
imp 16025 89
= 894 592
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
imp 589 16031
imp 16032 89
imp 16026 16033
imp 582 16034
all 16035
all 16036
= 761 714
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
imp 712 16042
imp 16043 89
imp 16044 15979
imp 811 16045
imp 16037 16046
all 16047
all 16048
all 16049
* 168 1156
s 16051
= 7 16052
imp 16053 89
all 16054
imp 16055 89
* 1 16052
+ 16057 5
= 1119 16058
imp 16059 89
all 16060
imp 16061 89
imp 16062 89
imp 16056 16063
imp 16064 89
imp 16065 599
imp 582 16066
all 16067
all 16068
imp 818 16002
imp 811 16070
imp 16069 16071
all 16072
all 16073
all 16074
all 16075
= 1148 796
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
imp 793 16081
imp 16082 89
imp 16083 599
imp 582 16084
all 16085
all 16086
= 1156 592
imp 16088 89
all 16089
imp 16090 89
imp 16091 89
imp 589 16092
imp 16093 89
imp 818 16094
imp 811 16095
imp 16087 16096
all 16097
all 16098
all 16099
all 16100
all 16101
spec 827 435 2273
spec 16102 127 16103
spec 16076 112 16104
spec 16050 17 16105
spec 16011 938 16106
spec 15987 5 16107
spec 15964 1 16108
mp 15954 16109 2273
mp 14314 16110 2273
mp 266 16111 2273
mp 15643 15953 16112
mp 15845 15899 16113
intro 16114
imp 8478 89
imp 16116 14691
imp 121 16117
spec 210 5 2273
spec 16118 590 16119
= 736 6
imp 16121 89
all 16122
imp 16123 89
imp 16124 121
spec 338 5 2273
spec 16125 590 16126
mp 14314 16127 2273
mp 2287 16120 16128
mp 15830 16129 2273
mp 969 16115 16130
mp 285 2273 16131
intro 16132
* 6 17
s 16134
+ 16135 1
s 6
* 16137 127
s 16138
= 16136 16139
imp 16140 89
all 16141
imp 16142 89
* 1 16139
+ 16144 16134
= 435 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16143 16150
imp 16151 89
subst 5863 5 590 2273 5894
+ 1045 1
* 1921 127
s 16155
= 16154 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 1044
= 435 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
= 7 10909
imp 16170 89
all 16171
imp 16172 89
* 1 10909
+ 16174 5
= 127 16175
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
imp 16173 16180
imp 16181 89
= 1097 10909
imp 16183 89
all 16184
imp 16185 89
+ 16174 590
= 127 16187
imp 16188 89
all 16189
imp 16190 89
imp 16191 89
imp 16186 16192
imp 16193 89
= 2278 10935
imp 16195 89
all 16196
imp 16197 89
* 1 10935
+ 16199 761
= 435 16200
imp 16201 89
all 16202
imp 16203 89
imp 16204 89
imp 16198 16205
imp 16206 89
= 7 10935
imp 16208 89
all 16209
imp 16210 89
+ 16199 5
= 435 16212
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 16211 16217
imp 16218 89
imp 16219 13946
imp 16207 16220
= 169 6495
imp 16222 89
all 16223
imp 16224 89
* 1 6495
+ 16226 17
= 583 16227
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
imp 16225 16232
imp 16233 89
= 7 6495
imp 16235 89
all 16236
imp 16237 89
+ 16226 5
= 583 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16238 16244
imp 16245 89
imp 16246 104
imp 16234 16247
all 16248
= 169 15905
imp 16250 89
all 16251
imp 16252 89
+ 15910 17
= 590 16254
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 16253 16259
imp 16260 89
imp 15918 104
imp 16261 16262
all 16263
all 16264
= 761 533
imp 16266 89
all 16267
imp 16268 89
imp 16269 89
imp 531 16270
imp 16271 89
= 761 688
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 687 16277
imp 16278 89
imp 16279 104
imp 16272 16280
all 16281
all 16282
all 16283
spec 701 112 2273
spec 16284 17 16285
spec 16265 590 16286
spec 16249 583 16287
spec 16221 1 16288
* 903 435
s 16290
= 1097 16291
imp 16292 89
all 16293
imp 16294 89
* 1 16291
+ 16296 590
= 583 16297
imp 16298 89
all 16299
imp 16300 89
imp 16301 89
imp 16295 16302
imp 16303 89
= 2278 903
imp 16305 89
all 16306
imp 16307 89
= 2429 1043
imp 16309 89
all 16310
imp 16311 89
* 1043 583
s 16313
= 7 16314
imp 16315 89
all 16316
imp 16317 89
* 1 16314
+ 16319 5
= 590 16320
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 16318 16325
imp 16326 89
imp 16327 16219
imp 16312 16328
spec 15888 590 2273
spec 16329 583 16330
spec 92 938 2273
mp 16308 16331 16332
mp 16304 16333 2273
mp 16194 16289 16334
= 169 496
imp 16336 89
all 16337
imp 16338 89
* 1 496
+ 16340 17
= 435 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 16339 16346
imp 16347 89
subst 16348 5 590 2273 2273
mp 16182 16335 16349
subst 16169 583 1 16350 2273
subst 16152 590 5 16153 16351
mp 285 2273 16352
intro 16353
mp 15830 16133 16354
intro 16355
dne 16356
intro 16357
intro 16358
gen 16359
gen 16360
mp 14317 2273 16361
mp 15618 16362 2273
intro 16363
mp 15621 15828 16364
intro 16365
mp 15624 15785 16366
intro 16367
mp 15783 15784 16368
intro 16369
intro 16370
mp 15647 2273 2273
intro 16372
intro 16373
mp 15649 2273 16374
intro 16375
dne 16376
mp 15647 16371 16377
intro 16378
mp 15618 2273 2273
intro 16380
intro 16381
mp 15649 2273 16382
intro 16383
dne 16384
mp 15618 16379 16385
intro 16386
mp 15650 16387 2273
mp 15749 2273 16388
intro 16389
gen 16390
mp 15652 2273 16391
intro 16392
dne 16393
mp 15722 2273 16394
intro 16395
gen 16396
mp 15655 15695 16397
intro 16398
dne 16399
intro 16400
mp 750 2273 2273
intro 16402
intro 16403
mp 833 2273 16404
intro 16405
dne 16406
mp 750 16401 16407
intro 16408
mp 831 2273 2273
intro 16410
intro 16411
mp 833 2273 16412
intro 16413
dne 16414
mp 831 16409 16415
intro 16416
mp 834 2273 2273
intro 16418
intro 16419
mp 836 2273 16420
intro 16421
dne 16422
mp 834 16417 16423
intro 16424
mp 836 2273 14929
intro 16426
dne 16427
mp 247 16425 16428
intro 16429
mp 837 16430 2273
mp 15630 2273 16431
intro 16432
gen 16433
mp 839 2273 16434
intro 16435
dne 16436
mp 15603 2273 16437
intro 16438
gen 16439
mp 842 2273 16440
intro 16441
dne 16442
intro 16443
gen 16444
gen 16445
mp 885 15576 16446
intro 16447
* 369 590
s 16449
= 7 16450
imp 16451 89
all 16452
imp 16453 89
* 1 16450
+ 16455 5
= 761 16456
imp 16457 89
all 16458
imp 16459 89
imp 16460 89
imp 16454 16461
imp 16462 89
imp 16463 89
all 16464
imp 803 89
all 16466
imp 16467 89
= 894 259
imp 16469 89
all 16470
imp 16471 89
imp 16472 89
imp 257 16473
imp 16474 89
imp 16475 89
all 16476
imp 16477 89
all 16478
spec 406 583 2273
spec 16479 435 16480
spec 16468 5 16481
= 169 16450
imp 16483 89
all 16484
imp 16485 89
+ 16455 17
= 761 16487
imp 16488 89
all 16489
imp 16490 89
imp 16491 89
imp 16486 16492
imp 16493 89
* 632 761
s 16495
= 7 16496
imp 16497 89
all 16498
imp 16499 89
* 1 16496
+ 16501 5
= 794 16502
imp 16503 89
all 16504
imp 16505 89
imp 16506 89
imp 16500 16507
imp 16508 89
* 632 583
s 16510
= 169 16511
imp 16512 89
all 16513
imp 16514 89
* 1 16511
+ 16516 17
= 590 16517
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
imp 16515 16522
imp 16523 89
= 7 16511
imp 16525 89
all 16526
imp 16527 89
+ 16516 5
= 590 16529
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 16528 16534
imp 16535 89
imp 16536 104
imp 16524 16537
* 634 590
s 16539
= 169 16540
imp 16541 89
all 16542
imp 16543 89
* 1 16540
+ 16545 17
= 761 16546
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
imp 16544 16551
imp 16552 89
= 7 16540
imp 16554 89
all 16555
imp 16556 89
+ 16545 5
= 761 16558
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
imp 16557 16563
imp 16564 89
imp 16565 104
imp 16553 16566
all 16567
* 369 761
s 16569
= 169 16570
imp 16571 89
all 16572
imp 16573 89
* 1 16570
+ 16575 17
= 794 16576
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16574 16581
imp 16582 89
= 7 16570
imp 16584 89
all 16585
imp 16586 89
+ 16575 5
= 794 16588
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 16587 16593
imp 16594 89
imp 16595 104
imp 16583 16596
all 16597
all 16598
= 894 533
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 531 16604
imp 16605 89
= 894 688
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 687 16611
imp 16612 89
imp 16613 104
imp 16606 16614
all 16615
all 16616
all 16617
spec 701 435 2273
spec 16618 127 16619
spec 16599 17 16620
spec 16568 1 16621
spec 16538 5 16622
imp 16509 16536
imp 1577 16624
imp 754 15980
all 16626
spec 16627 17 2273
spec 16625 1 16628
mp 1911 16629 2273
mp 16463 16630 2273
mp 14641 16623 16631
mp 14817 16632 2273
subst 16509 1 5 16633 2273
mp 16494 2273 16634
intro 16635
gen 16636
mp 16465 16482 16637
intro 16638
dne 16639
intro 16640
intro 16641
intro 16642
gen 16643
gen 16644
gen 16645
gen 16646
gen 16647
gen 16648
gen 16649
mp 828 16448 16650
intro 16651
imp 434 354
imp 315 16653
all 16654
+ 435 17
+ 16656 1
= 16657 5
imp 16658 89
all 16659
imp 16660 89
imp 16661 89
imp 16655 16662
imp 16663 89
imp 16664 89
imp 315 16665
imp 16666 89
imp 16667 89
all 16668
+ 1771 1
= 16670 5
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 357 16675
imp 16676 89
imp 16677 89
imp 315 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
spec 367 113 2273
spec 16683 5 16684
imp 803 266
imp 1372 16686
all 16687
all 16688
imp 16689 89
imp 1425 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
imp 770 721
imp 754 16699
all 16700
all 16701
imp 16702 89
all 16703
imp 5938 354
imp 315 16705
all 16706
= 1104 5
imp 16708 89
all 16709
imp 16710 89
imp 803 721
imp 1372 16712
all 16713
all 16714
imp 16715 89
all 16716
imp 16717 89
imp 16711 16718
imp 16707 16719
imp 315 16720
imp 15979 721
imp 582 16722
all 16723
all 16724
imp 16725 89
all 16726
imp 16727 89
imp 15357 16728
imp 357 16729
imp 315 16730
all 16731
= 1035 592
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 589 16737
imp 16738 89
imp 16739 721
imp 582 16740
all 16741
all 16742
imp 16743 89
all 16744
imp 16745 89
imp 14687 16746
imp 357 16747
imp 315 16748
all 16749
all 16750
spec 734 127 2273
spec 16751 112 16752
spec 16732 17 16753
spec 16721 1 16754
mp 315 16755 2273
mp 16655 16756 2273
= 2228 16656
imp 16758 89
all 16759
imp 16760 89
= 1104 1771
imp 16762 89
all 16763
imp 16764 89
imp 16674 16711
imp 16765 16766
= 2530 17
imp 16768 89
all 16769
imp 16770 89
imp 108 15357
imp 16771 16772
all 16773
spec 125 127 2273
spec 16774 4079 16775
spec 16767 1 16776
= 4079 4079
spec 16759 5 2273
refl 4079
law 16780
mp 16778 16779 16781
intro 16782
mp 16761 16777 16783
mp 16661 16784 2273
mp 5875 16757 16785
imp 15979 266
imp 969 16787
all 16788
all 16789
imp 16790 89
imp 10184 16791
imp 16792 89
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
= 633 15534
imp 16800 89
all 16801
imp 16802 89
* 1 15534
+ 16804 127
= 5 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16803 16810
imp 16811 89
= 127 15636
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 15634 16817
imp 16818 89
= 112 15636
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 15634 16824
imp 16825 89
imp 16819 16826
imp 1372 16827
all 16828
all 16829
imp 16830 89
imp 16812 16831
imp 16832 89
imp 16833 89
all 16834
imp 5938 487
imp 315 16836
all 16837
imp 4879 568
imp 315 16839
all 16840
s 5972
= 169 16842
imp 16843 89
all 16844
imp 16845 89
* 1 16842
+ 16847 17
= 5 16848
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 16846 16853
imp 16854 89
= 435 592
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 589 16860
imp 16861 89
imp 16862 606
imp 969 16863
all 16864
all 16865
imp 16866 89
imp 16855 16867
imp 16868 89
imp 16869 89
all 16870
imp 16871 89
imp 350 16872
imp 16841 16873
imp 564 16874
imp 350 439
imp 315 16876
all 16877
= 5 14810
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
imp 14809 16883
imp 16884 89
= 583 763
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
imp 760 16890
imp 16891 89
= 112 763
imp 16893 89
all 16894
imp 16895 89
imp 16896 89
imp 760 16897
imp 16898 89
imp 16892 16899
imp 582 16900
all 16901
all 16902
imp 16903 89
imp 16885 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
imp 434 16909
imp 16878 16910
imp 430 16911
all 16912
spec 622 1 2273
spec 621 5 16914
spec 16913 112 16915
spec 16875 17 16916
mp 311 16917 2273
mp 16838 16918 2273
= 16670 17
imp 16920 89
all 16921
imp 16922 89
= 113 1771
imp 16924 89
all 16925
imp 16926 89
= 128 5524
imp 16928 89
all 16929
imp 16930 89
+ 5524 1
= 16932 5
imp 16933 89
all 16934
imp 16935 89
imp 16936 706
imp 16931 16937
= 2228 17
imp 16939 89
all 16940
imp 16941 89
imp 108 5875
imp 16942 16943
all 16944
spec 125 17 2273
spec 16945 16656 16946
spec 16938 5 16947
+ 17 435
= 16949 16656
spec 16925 435 2273
spec 5758 435 5759
mp 16950 16951 16952
intro 16953
mp 16927 16948 16954
mp 16923 16955 2273
mp 117 16919 16956
= 2829 940
imp 16958 89
all 16959
imp 16960 89
+ 945 583
= 17 16962
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
imp 16961 16967
imp 16968 89
imp 16002 266
imp 934 16970
all 16971
all 16972
imp 16973 89
imp 16969 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
all 16980
imp 16981 89
spec 16980 1 2273
imp 803 16826
imp 1372 16984
all 16985
all 16986
imp 16987 89
imp 16812 16988
imp 16989 89
spec 16794 17 2273
mp 16812 2273 2273
= 435 15911
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
imp 15909 16997
imp 16998 89
= 127 15911
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 15909 17004
imp 17005 89
imp 16999 17006
imp 5624 17007
= 435 763
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
imp 760 17013
imp 17014 89
imp 16892 17015
imp 934 17016
all 17017
spec 17018 5 2273
spec 17008 1 17019
mp 1372 17020 2273
* 369 794
s 17022
= 7 17023
imp 17024 89
all 17025
imp 17026 89
* 1 17023
+ 17028 5
= 894 17029
imp 17030 89
all 17031
imp 17032 89
imp 17033 89
imp 17027 17034
imp 17035 89
imp 17036 16999
imp 5624 17037
imp 16002 16892
imp 934 17039
all 17040
spec 17041 5 2273
spec 17038 1 17042
mp 1372 17043 2273
mp 803 17044 2273
mp 16819 17021 17045
intro 17046
intro 17047
gen 17048
gen 17049
mp 16987 16992 17050
intro 17051
mp 16990 16991 17052
intro 17053
mp 16796 16983 17054
intro 17055
intro 17056
mp 16830 2273 2273
intro 17058
intro 17059
mp 16832 2273 17060
intro 17061
dne 17062
mp 16830 17057 17063
intro 17064
intro 16992
intro 17066
mp 16832 2273 17067
intro 17068
dne 17069
mp 16812 17065 17070
intro 17071
mp 16833 17072 2273
mp 16982 2273 17073
intro 17074
gen 17075
mp 16835 16957 17076
intro 17077
dne 17078
mp 16799 2273 17079
intro 17080
gen 17081
mp 16704 16786 17082
intro 17083
dne 17084
intro 17085
mp 16661 2273 2273
intro 17087
intro 17088
mp 16663 2273 17089
intro 17090
dne 17091
mp 16661 17086 17092
intro 17093
mp 16655 2273 2273
intro 17095
intro 17096
mp 16663 2273 17097
intro 17098
dne 17099
mp 16655 17094 17100
intro 17101
mp 16664 2273 2273
intro 17103
intro 17104
mp 16666 2273 17105
intro 17106
dne 17107
mp 16664 17102 17108
intro 17109
mp 315 2273 2273
intro 17111
intro 17112
mp 16666 2273 17113
intro 17114
dne 17115
mp 315 17110 17116
intro 17117
mp 16667 17118 2273
mp 16698 2273 17119
intro 17120
gen 17121
mp 16669 16685 17122
intro 17123
dne 17124
gen 17125
gen 17126
gen 17127
gen 17128
mp 787 16652 17129
intro 17130
= 169 127
imp 17132 89
all 17133
imp 17134 89
imp 770 16826
imp 17135 17136
all 17137
all 17138
imp 17139 89
all 17140
imp 17141 89
imp 350 17142
all 17143
spec 17143 5 2273
spec 92 5 2273
mp 10135 17145 17146
intro 17147
= 169 632
imp 17149 89
all 17150
imp 17151 89
imp 17152 17136
all 17153
all 17154
imp 17155 89
all 17156
imp 17157 89
imp 494 17158
imp 17143 17159
all 17160
imp 251 722
all 17162
all 17163
imp 17164 89
all 17165
imp 17166 89
imp 15099 17167
ind 17143
= 0 259
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 257 17174
imp 17175 89
imp 15643 17176
imp 251 17177
all 17178
all 17179
spec 17165 0 2273
imp 97 14691
imp 15132 17182
spec 14696 0 14697
spec 17183 5 17184
mp 251 17185 2273
spec 97 5 2273
mp 15099 17186 17187
mp 10130 15499 17188
intro 17189
dne 17190
intro 17191
intro 17192
gen 17193
gen 17194
mp 17180 17181 17195
intro 17196
intro 17197
mp 17168 17169 17198
mp 350 2273 2273
= 169 634
imp 17201 89
all 17202
imp 17203 89
imp 803 606
imp 17204 17205
all 17206
all 17207
imp 17208 89
all 17209
imp 17210 89
imp 15918 89
all 17212
imp 770 89
all 17214
imp 17215 89
= 794 259
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
imp 257 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
all 17226
spec 406 435 2273
spec 17227 127 17228
spec 17216 5 17229
imp 15979 16899
imp 848 17231
all 17232
all 17233
imp 17234 89
all 17235
imp 17236 89
* 632 435
s 17238
= 169 17239
imp 17240 89
all 17241
imp 17242 89
* 1 17239
+ 17244 17
= 5 17245
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 17243 17250
imp 17251 89
imp 17015 16899
imp 754 17253
all 17254
all 17255
imp 17256 89
imp 17252 17257
imp 17258 89
imp 17259 89
all 17260
= 302 435
imp 17262 89
all 17263
imp 17264 89
= 59 583
imp 17266 89
all 17267
imp 17268 89
imp 5938 17269
imp 315 17270
all 17271
* 634 583
s 17273
= 169 17274
imp 17275 89
all 17276
imp 17277 89
* 1 17274
+ 17279 17
= 5 17280
imp 17281 89
all 17282
imp 17283 89
imp 17284 89
imp 17278 17285
imp 17286 89
= 583 796
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
imp 793 17292
imp 17293 89
= 112 796
imp 17295 89
all 17296
imp 17297 89
imp 17298 89
imp 793 17299
imp 17300 89
imp 17294 17301
imp 1372 17302
all 17303
all 17304
imp 17305 89
imp 17287 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 5938 17311
imp 17272 17312
imp 17265 17313
= 302 583
imp 17315 89
all 17316
imp 17317 89
= 59 590
imp 17319 89
all 17320
imp 17321 89
imp 350 17322
imp 315 17323
all 17324
= 5 16487
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 16486 17330
imp 17331 89
= 590 15972
imp 17333 89
all 17334
imp 17335 89
imp 17336 89
imp 15970 17337
imp 17338 89
= 112 15972
imp 17340 89
all 17341
imp 17342 89
imp 17343 89
imp 15970 17344
imp 17345 89
imp 17339 17346
imp 582 17347
all 17348
all 17349
imp 17350 89
imp 17332 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 4879 17356
imp 17325 17357
imp 17318 17358
all 17359
= 761 592
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
imp 589 17365
imp 17366 89
imp 17367 606
imp 582 17368
all 17369
all 17370
imp 17371 89
imp 578 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 350 17377
imp 571 17378
imp 564 17379
all 17380
all 17381
spec 622 5 2273
spec 17382 112 17383
spec 17360 17 17384
spec 17314 1 17385
mp 430 17386 2273
= 8 590
imp 17388 89
all 17389
imp 17390 89
imp 17391 17269
imp 315 17392
spec 17393 1 2273
mp 315 17394 2273
imp 5875 108
imp 8974 17396
spec 125 1 2273
spec 124 112 17398
spec 17397 435 17399
mp 434 17400 2273
mp 9206 17401 2273
mp 4879 17395 17402
intro 17403
intro 17404
gen 17405
mp 442 17387 17406
= 2530 127
imp 17408 89
all 17409
imp 17410 89
imp 14687 108
imp 2287 17412
spec 124 583 17398
spec 17413 112 17414
* 632 590
s 17416
= 7 17417
imp 17418 89
all 17419
imp 17420 89
* 1 17417
+ 17422 5
= 761 17423
imp 17424 89
all 17425
imp 17426 89
imp 17427 89
imp 17421 17428
imp 17429 89
= 8 761
imp 17431 89
all 17432
imp 17433 89
imp 17430 17434
imp 803 3875
all 17436
= 8 894
imp 17438 89
all 17439
imp 17440 89
imp 16475 17441
all 17442
all 17443
spec 627 583 2273
spec 17444 435 17445
spec 17437 17 17446
spec 17435 1 17447
mp 15918 17448 2273
mp 17391 17415 17449
mp 17411 17450 2273
mp 434 17407 17451
imp 16002 17301
imp 10718 17453
all 17454
all 17455
imp 17456 89
all 17457
imp 17458 89
spec 17457 1 2273
= 5 435
imp 17461 89
= 736 590
imp 17463 89
all 17464
imp 17465 89
= 583 16588
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 16587 17471
imp 17472 89
= 127 16588
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 16587 17478
imp 17479 89
imp 17473 17480
imp 17466 17481
= 435 15972
imp 17483 89
all 17484
imp 17485 89
imp 17486 89
imp 15970 17487
imp 17488 89
imp 17339 17489
imp 969 17490
all 17491
spec 17492 5 2273
spec 17482 1 17493
mp 754 17494 2273
* 369 894
s 17496
= 7 17497
imp 17498 89
all 17499
imp 17500 89
* 1 17497
+ 17502 5
= 1035 17503
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
imp 17501 17508
imp 17509 89
imp 17510 17473
imp 17466 17511
imp 16026 17339
imp 969 17513
all 17514
spec 17515 5 2273
spec 17512 1 17516
mp 754 17517 2273
mp 15979 17518 2273
mp 17015 17495 17519
intro 17520
spec 16118 435 16119
spec 16125 435 16126
mp 848 17523 2273
mp 8283 17522 17524
mp 17462 17525 2273
mp 754 17521 17526
mp 16899 2273 17527
intro 17528
* 6 761
s 17530
= 169 17531
imp 17532 89
all 17533
imp 17534 89
* 1 17531
+ 17536 17
= 127 17537
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 17535 17542
imp 17543 89
subst 5863 5 435 2273 5894
* 844 794
s 17546
= 7 17547
imp 17548 89
all 17549
imp 17550 89
* 1 17547
+ 17552 5
= 894 17553
imp 17554 89
all 17555
imp 17556 89
imp 17557 89
imp 17551 17558
imp 17559 89
* 938 761
s 17561
= 7 17562
imp 17563 89
all 17564
imp 17565 89
* 1 17562
+ 17567 5
= 127 17568
imp 17569 89
all 17570
imp 17571 89
imp 17572 89
imp 17566 17573
imp 17574 89
= 633 17547
imp 17576 89
all 17577
imp 17578 89
+ 17552 127
= 894 17580
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 17579 17585
imp 17586 89
* 938 894
s 17588
= 902 17589
imp 17590 89
all 17591
imp 17592 89
* 1 17589
+ 17594 435
= 1035 17595
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
imp 17593 17600
imp 17601 89
= 7 17589
imp 17603 89
all 17604
imp 17605 89
+ 17594 5
= 1035 17607
imp 17608 89
all 17609
imp 17610 89
imp 17611 89
imp 17606 17612
imp 17613 89
imp 17614 10439
imp 17602 17615
* 903 1035
s 17617
= 169 17618
imp 17619 89
all 17620
imp 17621 89
* 1 17618
+ 17623 17
= 1156 17624
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17622 17629
imp 17630 89
= 7 17618
imp 17632 89
all 17633
imp 17634 89
+ 17623 5
= 1156 17636
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
imp 17635 17641
imp 17642 89
imp 17643 104
imp 17631 17644
all 17645
* 369 1156
s 17647
= 169 17648
imp 17649 89
all 17650
imp 17651 89
* 1 17648
+ 17653 17
= 1119 17654
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 17652 17659
imp 17660 89
= 7 17648
imp 17662 89
all 17663
imp 17664 89
+ 17653 5
= 1119 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
imp 17673 104
imp 17661 17674
all 17675
all 17676
= 1148 533
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 531 17682
imp 17683 89
= 1148 688
imp 17685 89
all 17686
imp 17687 89
imp 17688 89
imp 687 17689
imp 17690 89
imp 17691 104
imp 17684 17692
all 17693
all 17694
all 17695
spec 701 794 2273
spec 17696 761 17697
spec 17677 435 17698
spec 17646 112 17699
spec 17616 1 17700
mp 17587 17701 2273
mp 17560 17702 2273
subst 17575 112 1 17703 2273
intro 17704
* 6 894
s 17706
= 169 17707
imp 17708 89
all 17709
imp 17710 89
* 1 17707
+ 17712 17
= 1035 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17711 17718
imp 17719 89
subst 13986 435 5 17545 14046
subst 17720 5 435 17721 2273
mp 17560 17705 17722
subst 17544 435 5 17545 17723
mp 16899 2273 17724
intro 17725
mp 17462 17529 17726
intro 17727
dne 17728
intro 17729
intro 17730
gen 17731
gen 17732
mp 17234 17460 17733
intro 17734
intro 17735
mp 17256 2273 2273
intro 17737
intro 17738
mp 17258 2273 17739
intro 17740
dne 17741
mp 17256 17736 17742
intro 17743
mp 17252 2273 2273
intro 17745
intro 17746
mp 17258 2273 17747
intro 17748
dne 17749
mp 17252 17744 17750
intro 17751
mp 17259 17752 2273
mp 17459 2273 17753
intro 17754
gen 17755
mp 17261 17452 17756
intro 17757
dne 17758
mp 17237 2273 17759
intro 17760
gen 17761
mp 17213 17230 17762
intro 17763
dne 17764
mp 17211 2273 17765
intro 17766
gen 17767
mp 17141 17200 17768
intro 17769
dne 17770
intro 17771
= 25 168
imp 17773 89
all 17774
imp 17775 89
imp 186 108
imp 17776 17777
spec 124 193 17398
spec 17778 17 17779
spec 102 1 2273
mp 102 17780 17781
mp 494 17782 2273
mp 350 17772 17783
intro 17784
intro 17785
gen 17786
mp 17161 17199 17787
mp 17144 17148 17788
intro 17789
intro 17790
intro 17791
gen 17792
gen 17793
gen 17794
gen 17795
mp 735 17131 17796
intro 17797
+ 541 5
= 17799 435
imp 17800 89
all 17801
imp 17802 89
imp 17803 89
imp 687 17804
imp 17805 89
+ 541 17
= 17807 435
imp 17808 89
all 17809
imp 17810 89
imp 17811 89
imp 531 17812
imp 17813 89
= 736 17239
imp 17815 89
all 17816
imp 17817 89
* 17239 1
+ 17819 112
= 17820 583
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
imp 17818 17825
imp 17826 89
= 7 17239
imp 17828 89
all 17829
imp 17830 89
+ 17819 5
= 17832 583
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 17831 17837
imp 17838 89
imp 17839 8478
imp 17827 17840
* 17274 1
+ 17842 17
= 17843 590
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
imp 17278 17848
imp 17849 89
= 7 17274
imp 17851 89
all 17852
imp 17853 89
+ 17842 5
= 17855 590
imp 17856 89
all 17857
imp 17858 89
imp 17859 89
imp 17854 17860
imp 17861 89
imp 17862 104
imp 17850 17863
all 17864
= 658 761
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 657 17870
imp 17871 89
= 375 761
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
imp 373 17877
imp 17878 89
imp 17879 104
imp 17872 17880
all 17881
all 17882
spec 677 127 2273
spec 17883 252 17884
spec 17865 5 17885
spec 17841 1 17886
+ 17244 5
= 583 17888
imp 17889 89
all 17890
imp 17891 89
imp 17892 89
imp 17831 17893
imp 17894 89
imp 17895 17839
* 585 1
+ 17897 5
= 17898 590
imp 17899 89
all 17900
imp 17901 89
imp 17902 89
imp 589 17903
imp 17904 89
imp 599 17905
all 17906
= 761 259
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
imp 257 17912
imp 17913 89
= 389 761
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 257 17919
imp 17920 89
imp 17914 17921
all 17922
all 17923
spec 682 127 2273
spec 17924 112 17925
spec 17907 17 17926
spec 17896 5 17927
mp 540 17928 2273
mp 17814 17887 17929
spec 17896 1 17927
mp 695 17931 2273
mp 17806 17930 17932
intro 17933
intro 17934
gen 17935
gen 17936
gen 17937
gen 17938
gen 17939
mp 702 17798 17940
intro 17941
mp 257 2273 2273
intro 17943
intro 17944
mp 265 2273 17945
intro 17946
dne 17947
mp 257 2273 17948
mp 263 2273 2273
intro 17950
intro 17951
mp 265 2273 17952
intro 17953
dne 17954
spec 17809 1 2273
* 499 5
+ 17957 17
= 17958 1
subst 4863 127 259 2273 4889
= 17958 42
= 541 532
spec 66 253 2273
spec 17962 1 17963
refl 389
law 17965
subst 17961 388 258 17964 17966
subst 17959 259 127 17960 17967
mp 390 17956 17968
intro 17969
mp 17811 2273 17970
intro 17971
gen 17972
mp 262 17955 17973
intro 17974
dne 17975
mp 393 17949 17976
intro 17977
intro 17978
gen 17979
gen 17980
gen 17981
gen 17982
mp 683 17942 17983
intro 17984
imp 644 89
all 17986
+ 639 17
= 640 17988
= 4927 4965
imp 17990 10417
spec 14139 17 14140
spec 17991 639 17992
+ 11508 127
= 17994 1
+ 10905 112
+ 11508 112
= 17996 17997
imp 350 8478
imp 121 17999
spec 214 5 2273
spec 18000 1 18001
= 736 634
imp 18003 89
all 18004
imp 18005 89
+ 1376 112
= 18007 583
+ 10905 127
= 18009 583
imp 18010 204
imp 18008 18011
imp 9268 18012
+ 973 127
= 18014 590
+ 11851 435
= 18016 590
imp 18017 204
imp 18015 18018
imp 9375 18019
all 18020
= 2829 903
imp 18022 89
all 18023
imp 18024 89
+ 939 435
= 18026 761
+ 11700 17
= 18028 761
imp 18029 204
imp 18027 18030
imp 18025 18031
all 18032
all 18033
+ 904 112
= 18035 794
* 903 1
+ 18037 17
= 18038 794
imp 18039 204
imp 18036 18040
imp 9683 18041
all 18042
all 18043
all 18044
= 640 894
= 643 894
imp 18047 204
imp 18046 18048
imp 638 18049
all 18050
all 18051
all 18052
all 18053
spec 652 435 2273
spec 18054 127 18055
spec 18045 17 18056
spec 18034 112 18057
spec 18021 1 18058
spec 18013 5 18059
mp 18006 18060 2273
mp 644 18061 2273
mp 641 18062 2273
mp 108 18002 18063
= 17994 583
= 17996 583
imp 18066 350
imp 18065 18067
imp 5188 18068
+ 973 435
= 18070 590
+ 11851 127
= 18072 590
imp 18073 204
imp 18071 18074
imp 5313 18075
all 18076
+ 939 583
= 18078 761
imp 18079 18030
imp 9581 18080
all 18081
all 18082
spec 18045 112 18056
spec 18083 17 18084
spec 18077 5 18085
spec 18069 1 18086
mp 638 18087 2273
mp 641 18088 2273
mp 644 18089 2273
mp 204 18064 18090
subst 5863 5 1 18091 5894
subst 8318 1 5 18092 8391
refl 17988
law 18094
subst 17998 5 1 18093 18095
= 1 18007
refl 643
law 18098
subst 18097 643 435 2273 18099
subst 2505 643 17988 18096 18100
subst 17995 435 17988 18101 2273
mp 17989 17993 18102
mp 9545 2273 18103
intro 18104
gen 18105
mp 17987 2273 18106
intro 18107
dne 18108
mp 37 2273 18109
intro 18110
gen 18111
mp 661 2273 18112
intro 18113
dne 18114
intro 18115
mp 669 2273 2273
intro 18117
intro 18118
mp 671 2273 18119
intro 18120
dne 18121
mp 669 18116 18122
intro 18123
mp 373 2273 2273
intro 18125
intro 18126
mp 671 2273 18127
intro 18128
dne 18129
mp 373 18124 18130
intro 18131
mp 672 18132 2273
intro 18133
mp 662 2273 2273
intro 18135
intro 18136
mp 664 2273 18137
intro 18138
dne 18139
mp 662 18134 18140
intro 18141
mp 657 2273 2273
intro 18143
intro 18144
mp 664 2273 18145
intro 18146
dne 18147
mp 657 18142 18148
intro 18149
mp 665 18150 2273
intro 18151
intro 18152
gen 18153
gen 18154
gen 18155
gen 18156
mp 678 17985 18157
intro 18158
s 17994
+ 18160 1
= 18161 17994
imp 18162 89
all 18163
imp 18164 89
spec 181 640 2273
+ 18007 1
= 18167 17994
imp 18168 89
all 18169
imp 18170 89
= 18161 18007
imp 18172 89
all 18173
imp 18174 89
+ 11510 435
s 18176
+ 18177 1
+ 2506 127
= 18178 18179
imp 18180 89
all 18181
imp 18182 89
+ 18179 1
= 18184 5
imp 18185 89
all 18186
imp 18187 89
= 18178 5
imp 18189 89
all 18190
imp 18191 89
imp 18188 18192
imp 18183 18193
* 938 127
+ 18195 583
s 18196
+ 18197 1
= 18198 17
imp 18199 89
all 18200
imp 18201 89
= 18198 5
imp 18203 89
all 18204
imp 18205 89
imp 108 18206
imp 18202 18207
all 18208
s 640
spec 125 18210 2273
spec 18209 643 18211
spec 18194 640 18212
+ 11508 634
+ 18214 1
= 18215 18007
imp 18216 89
all 18217
imp 18218 89
= 18161 18214
imp 18220 89
all 18221
imp 18222 89
+ 11510 844
= 18178 18224
imp 18225 89
all 18226
imp 18227 89
+ 18224 1
= 18229 5
imp 18230 89
all 18231
imp 18232 89
imp 18233 18192
imp 18228 18234
+ 639 632
spec 18209 18236 18211
spec 18235 643 18237
+ 11508 632
+ 18239 1
= 18240 18214
imp 18241 89
all 18242
imp 18243 89
= 18161 18239
imp 18245 89
all 18246
imp 18247 89
+ 11510 634
= 18178 18249
imp 18250 89
all 18251
imp 18252 89
+ 18249 1
= 18254 5
imp 18255 89
all 18256
imp 18257 89
imp 18258 18192
imp 18253 18259
+ 639 369
spec 18209 18261 18211
spec 18260 18236 18262
= 18210 18261
= 18160 1
imp 18265 18192
spec 110 18210 2273
spec 18266 18261 18267
= 1 18239
addS 639 112
law 18270
refl 18261
law 18272
subst 18269 18261 18210 18271 18273
mp 18264 18268 18274
mp 18248 18263 18275
+ 11508 1
= 18277 11508
imp 18278 89
all 18279
imp 18280 89
+ 11510 1
= 18282 11510
imp 18283 89
all 18284
imp 18285 89
+ 11510 5
= 18254 18287
imp 18288 89
all 18289
imp 18290 89
imp 5933 18291
imp 18286 18292
+ 18195 1
= 18294 18195
imp 18295 89
all 18296
imp 18297 89
+ 18195 17
+ 18299 1
+ 18195 5
= 18300 18301
imp 18302 89
all 18303
imp 18304 89
imp 108 18305
imp 18298 18306
all 18307
+ 16290 1
= 18309 112
imp 18310 89
all 18311
imp 18312 89
+ 16290 17
+ 18314 1
= 18315 135
imp 18316 89
all 18317
imp 18318 89
imp 108 18319
imp 18313 18320
all 18321
all 18322
spec 144 639 2273
spec 18323 639 18324
spec 18308 369 18325
spec 18293 632 18326
spec 92 639 2273
mp 18281 18327 18328
mp 638 18329 2273
mp 18244 18276 18330
mp 18223 18238 18331
+ 1376 1
= 18333 18007
imp 18334 89
all 18335
imp 18336 89
= 18215 1376
imp 18338 89
all 18339
imp 18340 89
= 18229 2506
imp 18342 89
all 18343
imp 18344 89
+ 2506 1
= 18346 5
imp 18347 89
all 18348
imp 18349 89
imp 18350 18233
imp 18345 18351
+ 18195 938
+ 18353 1
= 18354 17
imp 18355 89
all 18356
imp 18357 89
= 18354 5
imp 18359 89
all 18360
imp 18361 89
imp 108 18362
imp 18358 18363
all 18364
spec 125 18236 2273
spec 18365 642 18366
spec 18352 643 18367
* 634 168
+ 18369 1
= 18370 1376
imp 18371 89
all 18372
imp 18373 89
= 18215 18369
imp 18375 89
all 18376
imp 18377 89
* 844 369
= 18229 18379
imp 18380 89
all 18381
imp 18382 89
+ 18379 1
= 18384 5
imp 18385 89
all 18386
imp 18387 89
imp 18388 18233
imp 18383 18389
* 632 6
spec 18365 18391 18366
spec 18390 642 18392
= 18236 18391
= 18214 1
imp 18395 18233
spec 110 18236 2273
spec 18396 18391 18397
= 1 18369
mulS 632 5
law 18400
refl 18391
law 18402
subst 18399 18391 18236 18401 18403
mp 18394 18398 18404
mp 18378 18393 18405
= 18384 973
imp 18407 89
all 18408
imp 18409 89
imp 14691 18410
imp 14854 18411
= 1097 938
imp 18413 89
all 18414
imp 18415 89
+ 6054 1
= 18417 939
imp 18418 89
all 18419
imp 18420 89
imp 108 18421
imp 18416 18422
all 18423
* 903 17
+ 18425 1
= 18426 148
imp 18427 89
all 18428
imp 18429 89
imp 108 18430
imp 5396 18431
all 18432
all 18433
spec 157 632 2273
spec 18434 632 18435
spec 18424 6 18436
spec 18412 1 18437
mp 14850 18438 14888
mp 186 18439 2273
mp 18374 18406 18440
mp 18341 18368 18441
= 643 643
spec 18335 17 2273
mp 18443 18444 18099
intro 18445
mp 18337 18442 18446
mp 18219 18332 18447
mp 18175 18213 18448
= 643 640
= 18007 1
imp 18451 18188
spec 110 643 2273
spec 18452 640 18453
= 1 17994
refl 640
law 18456
subst 18455 640 435 2273 18457
subst 18451 435 640 18458 2273
mp 18450 18454 18459
mp 18171 18449 18460
mp 18165 18166 18461
intro 18462
mp 186 18463 15086
intro 18464
dne 18465
intro 18466
intro 18467
intro 18468
gen 18469
gen 18470
gen 18471
gen 18472
gen 18473
gen 18474
mp 653 18159 18475
intro 18476
imp 8318 89
spec 210 1 2273
spec 209 5 18479
imp 358 350
spec 206 5 2273
spec 18481 1 18482
mp 200 18483 2273
mp 204 18480 18484
imp 8478 121
spec 110 5 2273
spec 18486 1 18487
subst 8318 1 5 2273 8391
mp 104 18488 18489
mp 108 2273 18490
intro 18491
mp 18478 18485 18492
intro 18493
gen 18494
gen 18495
mp 631 18477 18496
intro 18497
+ 5 258
= 18499 127
spec 8972 258 2273
* 5 499
+ 17 18502
= 18503 1
= 25 42
spec 15 5 2273
spec 18505 258 18506
subst 18504 259 127 17960 18507
mp 18500 18501 18508
intro 18509
mp 8974 2273 18510
intro 18511
gen 18512
mp 262 17955 18513
intro 18514
dne 18515
intro 18516
gen 18517
gen 18518
gen 18519
gen 18520
mp 628 18498 18521
intro 18522
* 6 435
s 18524
* 18525 1
* 17239 17
s 18527
= 18526 18528
imp 18529 89
all 18530
imp 18531 89
imp 9961 18532
all 18533
imp 18534 89
all 18535
imp 204 439
imp 315 18537
all 18538
* 6 583
s 18540
* 18541 1
* 15905 17
s 18543
= 18542 18544
imp 18545 89
all 18546
imp 18547 89
imp 494 18548
all 18549
imp 18550 89
all 18551
imp 18552 89
imp 18539 18553
imp 430 18554
spec 513 17 2273
spec 18555 5 18556
mp 564 18557 2273
mp 571 18558 2273
+ 17244 112
= 5 18560
imp 18561 89
all 18562
imp 18563 89
imp 18564 89
imp 17818 18565
imp 18566 89
imp 770 16899
imp 754 18568
all 18569
all 18570
imp 18571 89
imp 18567 18572
imp 18573 89
imp 18574 89
all 18575
imp 18576 89
s 17957
* 498 435
+ 18579 17
* 18578 18580
+ 435 18581
= 18582 533
imp 18583 89
all 18584
imp 18585 89
imp 18586 89
imp 531 18587
imp 18588 89
* 17274 112
s 18590
* 17273 590
+ 18592 127
* 18591 18593
+ 590 18594
= 18595 592
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
imp 589 18600
imp 18601 89
imp 599 18602
imp 582 18603
all 18604
all 18605
imp 18606 89
imp 18589 18607
imp 18608 89
s 388
* 252 127
+ 18611 5
* 18610 18612
+ 127 18613
spec 18575 18614 2273
= 25 498
imp 18616 89
all 18617
imp 18618 89
imp 121 16124
spec 175 5 2273
spec 18620 252 18621
= 128 498
imp 18623 89
all 18624
imp 18625 89
imp 5875 121
imp 9175 18627
= 128 17
imp 18629 89
all 18630
imp 18631 89
imp 108 706
imp 18632 18633
all 18634
spec 125 5 2273
spec 18635 112 18636
spec 18628 252 18637
mp 8941 18638 2273
+ 15806 1
= 18640 498
imp 18641 89
all 18642
imp 18643 89
= 128 15806
imp 18645 89
all 18646
imp 18647 89
* 51 435
= 2228 18649
imp 18650 89
all 18651
imp 18652 89
+ 18649 1
= 18654 5
imp 18655 89
all 18656
imp 18657 89
imp 18658 5875
imp 18653 18659
= 1104 17
imp 18661 89
all 18662
imp 18663 89
imp 108 16711
imp 18664 18665
all 18666
spec 125 112 2273
spec 18667 4096 18668
spec 18660 252 18669
= 112 4096
imp 10439 5875
spec 110 112 2273
spec 18672 4096 18673
= 1 15806
spec 56 112 2273
refl 4096
law 18677
subst 18675 4096 112 18676 18678
mp 18671 18674 18679
mp 18648 18670 18680
= 18654 639
imp 18682 89
all 18683
imp 18684 89
imp 5875 18685
imp 10768 18686
= 302 634
imp 18688 89
all 18689
imp 18690 89
+ 4093 1
= 18692 1376
imp 18693 89
all 18694
imp 18695 89
imp 108 18696
imp 18691 18697
all 18698
= 18692 148
imp 18700 89
all 18701
imp 18702 89
imp 108 18703
imp 564 18704
all 18705
all 18706
spec 157 51 2273
spec 18707 168 18708
spec 18699 112 18709
spec 18687 112 18710
mp 10764 18711 10777
spec 92 112 2273
mp 9794 18712 18713
mp 18644 18681 18714
mp 18626 18639 18715
mp 18619 18622 18716
mp 531 2273 18717
* 1 18612
+ 18719 127
* 18720 253
+ 18721 5
= 18614 18722
spec 18584 18720 2273
s 541
* 18725 18580
+ 435 18726
* 1 18580
+ 18728 435
* 18729 499
+ 18730 17
= 18727 18731
s 17819
* 17238 583
+ 18734 5
* 18733 18735
+ 583 18736
* 1 18735
+ 18738 583
* 18739 17239
+ 18740 5
= 18737 18741
all 18742
s 17842
* 17273 17
+ 18745 5
* 18744 18746
+ 17 18747
* 1 18746
+ 18749 17
* 18750 17274
+ 18751 5
= 18748 18752
all 18753
all 18754
spec 526 252 2273
spec 18755 127 18756
spec 18743 5 18757
spec 18732 1 18758
mp 18723 18724 18759
intro 18760
mp 18586 18718 18761
intro 18762
mp 18589 2273 18763
= 17897 18594
imp 18765 89
all 18766
imp 18767 89
* 16450 1
= 18769 5
imp 18770 89
all 18771
imp 18772 89
= 8185 16487
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
imp 16486 18778
imp 18779 89
imp 18773 18780
imp 16494 18781
+ 18734 112
* 18528 18783
= 169 16496
imp 18785 89
all 18786
imp 18787 89
+ 16501 17
= 794 18789
imp 18790 89
all 18791
imp 18792 89
imp 18793 89
imp 18788 18794
imp 18795 89
* 16496 1
= 18797 5
imp 18798 89
all 18799
imp 18800 89
+ 794 5
= 18802 18789
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
imp 18788 18807
imp 18808 89
imp 18801 18809
imp 18796 18810
all 18811
= 169 17023
imp 18813 89
all 18814
imp 18815 89
+ 17028 17
= 894 18817
imp 18818 89
all 18819
imp 18820 89
imp 18821 89
imp 18816 18822
imp 18823 89
* 17023 1
= 18825 5
imp 18826 89
all 18827
imp 18828 89
+ 894 5
= 18830 18817
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
imp 18816 18835
imp 18836 89
imp 18829 18837
imp 18824 18838
all 18839
all 18840
= 1035 533
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 531 18846
imp 18847 89
+ 1035 5
= 18849 533
imp 18850 89
all 18851
imp 18852 89
imp 18853 89
imp 531 18854
imp 18855 89
imp 545 18856
imp 18848 18857
all 18858
all 18859
all 18860
spec 559 583 2273
spec 18861 435 18862
spec 18841 5 18863
spec 18812 1 18864
spec 18782 18784 18865
mp 599 18866 2273
= 17897 18591
imp 18868 89
all 18869
imp 18870 89
* 844 590
s 18872
* 18873 127
s 18874
= 18769 18875
imp 18876 89
all 18877
imp 18878 89
* 18875 5
= 18769 18880
imp 18881 89
all 18882
imp 18883 89
imp 18879 18884
= 18797 17
imp 18886 89
all 18887
imp 18888 89
= 18797 69
imp 18890 89
all 18891
imp 18892 89
imp 18889 18893
all 18894
spec 335 18525 2273
spec 18895 18528 18896
spec 18885 18783 18897
= 7 583
imp 18899 89
all 18900
imp 18901 89
* 6 590
s 18903
* 18904 1
= 18905 18875
imp 18906 89
all 18907
imp 18908 89
imp 18902 18909
spec 18910 5 2273
mp 582 18911 2273
mp 18871 18898 18912
mp 18768 18867 18913
intro 18914
intro 18915
gen 18916
gen 18917
mp 18606 18764 18918
intro 18919
mp 18609 18615 18920
intro 18921
mp 18577 2273 18922
intro 18923
gen 18924
mp 18536 18559 18925
intro 18926
dne 18927
intro 18928
intro 18929
intro 18930
gen 18931
gen 18932
gen 18933
gen 18934
mp 623 18523 18935
intro 18936
mp 531 2273 2273
intro 18938
intro 18939
mp 539 2273 18940
intro 18941
dne 18942
mp 531 2273 18943
mp 537 2273 2273
intro 18945
intro 18946
mp 539 2273 18947
intro 18948
dne 18949
+ 583 17
= 18951 18560
imp 18952 89
all 18953
imp 18954 89
= 17819 17
imp 18956 89
all 18957
+ 17279 127
= 1467 18959
imp 18960 89
all 18961
imp 18962 89
* 8 17239
+ 18964 112
= 18951 18965
spec 18961 8 2273
* 18 17274
+ 18968 127
= 4965 18969
* 5 17239
+ 18971 112
subst 13873 583 18972 2273 13982
* 17 17274
+ 18974 127
+ 18975 1
= 18976 18969
* 17274 5
= 1 18978
refl 17819
law 18980
subst 18979 17819 17 2273 18981
subst 5791 17 17819 18982 5859
+ 18975 18978
= 18984 1
* 1 12091
+ 6135 112
+ 12092 18987
+ 5 18988
+ 3293 18989
+ 18986 18990
+ 1 18991
= 1 18969
= 18969 1
+ 12092 6135
+ 5 18995
+ 3293 18996
+ 18986 18997
+ 1 18998
+ 18999 112
+ 12112 3940
+ 17 19001
+ 8091 19002
+ 13273 19003
+ 5 19004
+ 19005 127
= 19006 1
+ 18998 112
+ 1 19008
+ 19004 127
+ 5 19010
= 19011 8
= 19010 1
+ 18997 112
+ 18986 19014
+ 19003 127
+ 13273 19016
+ 13273 1
= 19017 19018
= 19016 1
+ 18996 112
+ 3293 19021
+ 19002 127
+ 8091 19023
+ 8091 1
= 19024 19025
= 19023 1
+ 18995 112
+ 5 19028
+ 19001 127
+ 17 19030
= 19031 25
+ 19001 1
+ 3940 1
+ 12112 19034
= 19033 19035
+ 12242 5
+ 19037 1
+ 12242 8
= 19038 19039
all 19040
spec 23 12092 2273
spec 19041 6135 19042
spec 19036 112 19043
refl 19029
law 19045
subst 19032 19028 18988 19044 19046
+ 19002 1
+ 17 19033
= 19048 19049
spec 5701 18995 5702
spec 19050 112 19051
subst 19027 19029 18989 19047 19052
refl 19022
law 19054
subst 19026 19021 18989 19053 19055
+ 19003 1
+ 8091 19048
= 19057 19058
+ 6088 5
+ 19060 1
+ 6088 8
= 19061 19062
all 19063
spec 23 3293 2273
spec 19064 18996 19065
spec 19059 112 19066
subst 19020 19022 18990 19056 19067
refl 19015
law 19069
subst 19019 19014 18990 19068 19070
+ 19004 1
+ 13273 19057
= 19072 19073
+ 13280 5
+ 19075 1
+ 13280 8
= 19076 19077
all 19078
spec 23 18986 2273
spec 19079 18997 19080
spec 19074 112 19081
subst 19013 19015 18991 19071 19082
refl 19009
law 19084
subst 19012 19008 18991 19083 19085
+ 19005 1
+ 5 19072
= 19087 19088
spec 22 18998 5047
spec 19089 112 19090
subst 19007 19009 18992 19086 19091
= 18969 4927
= 18968 1
+ 12091 435
+ 51 19095
* 13 19096
+ 12084 583
+ 51 19098
* 5687 19099
= 19100 1
+ 18986 3293
+ 1 19102
+ 19103 18996
+ 13273 8091
+ 5 19105
+ 19106 19002
= 19107 1
+ 19102 18996
+ 1 19109
+ 19105 19002
+ 5 19111
= 19112 8
+ 19105 1
+ 13273 19025
= 19114 19115
spec 19079 3293 19080
spec 19116 18996 19117
refl 19110
law 19119
subst 19113 19109 18998 19118 19120
+ 19106 1
+ 5 19114
= 19122 19123
spec 22 19102 5047
spec 19124 18996 19125
subst 19108 19110 18999 19121 19126
* 1 19096
* 5 19096
+ 19128 19129
* 5 19099
* 17 19099
+ 19131 19132
= 19133 1
+ 19103 19129
+ 19106 19132
= 19136 19122
= 19132 1
* 5 19095
+ 4010 19139
* 17 19098
+ 4907 19141
= 19142 1
+ 5 19139
+ 17 19141
= 19145 25
+ 12084 1
* 17 19147
+ 12112 70
= 19148 19149
spec 5730 12091 5731
spec 19150 435 19151
refl 19144
law 19153
subst 19146 19139 18995 19152 19154
+ 1 19141
= 19142 19156
refl 19140
law 19158
subst 19157 4010 5 5723 19159
subst 19143 19144 18996 19155 19160
spec 5729 19095 5732
subst 19138 19140 18996 19161 19162
refl 19135
law 19164
subst 19137 19129 18996 19163 19165
+ 1 19132
= 19133 19167
= 19131 1
* 1 19095
+ 52 19170
* 5 19098
+ 4010 19172
= 19173 1
+ 1 19170
+ 5 19172
= 19176 8
* 5 19147
+ 13273 59
= 19178 19179
spec 73 12091 4021
spec 19180 435 19181
refl 19175
law 19183
subst 19177 19170 19102 19182 19184
+ 1 19172
= 19173 19186
refl 19171
law 19188
subst 19187 52 1 4014 19189
subst 19174 19175 19103 19185 19190
spec 4020 19095 4022
subst 19169 19171 19103 19191 19192
refl 19130
law 19194
subst 19168 19128 19103 19193 19195
subst 19134 19135 19104 19166 19196
* 5687 1
+ 59 70
= 19198 19199
spec 79 5 5006
spec 19200 19096 19201
subst 19101 19130 19104 19197 19202
subst 19101 19104 18999 19127 19203
* 13 17239
* 5687 17274
= 19206 19198
= 17274 1
+ 19095 51
+ 19098 51
= 19210 1
+ 12091 11393
+ 12084 302
+ 51 19147
= 19213 19214
+ 12114 8
+ 12114 1
+ 5 19217
= 19216 19218
all 19219
spec 34 12091 2273
spec 19220 51 19221
spec 19215 435 19222
+ 12091 2500
+ 12084 3901
= 19225 19147
refl 19224
law 19227
subst 19226 2500 11393 11424 19228
+ 19098 1
+ 12084 1104
= 19230 19231
+ 12114 5
+ 19233 1
= 19234 19216
all 19235
spec 23 12091 2273
spec 19236 435 19237
spec 19232 51 19238
subst 19211 19224 19212 19229 19239
subst 19211 19212 19096 19223 19240
s 19095
= 1 19210
+ 19095 0
s 19244
+ 19098 0
s 19246
= 19247 193
add0 19095
law 19249
refl 19245
law 19251
subst 19248 19244 19095 19250 19252
addS 19095 0
law 19254
subst 19211 19245 19242 19253 19255
refl 19209
law 19257
subst 19243 19209 19242 19256 19258
= 17274 193
= 17273 1
* 4904 435
* 11393 583
= 19263 1
+ 435 12091
spec 11422 12091 11423
+ 18649 12091
+ 8205 12084
+ 1 12084
= 19268 19269
spec 56 435 2273
refl 19267
law 19272
subst 19270 18649 435 19271 19273
= 13228 13230
spec 4121 127 4122
spec 19275 435 19276
subst 19264 19267 19265 19274 19277
subst 19264 19265 19095 19266 19278
= 17273 3944
= 634 1
spec 13674 51 13675
= 1 2500
= 2500 1
= 11428 193
add0 127
law 19286
refl 4937
law 19288
subst 19285 4936 127 19287 19289
addS 127 0
law 19291
subst 19284 4937 632 19290 19292
refl 4931
law 19294
subst 19283 4931 632 19293 19295
subst 19281 4931 4904 19282 19296
refl 17238
law 19298
subst 19280 632 4904 19297 19299
subst 19261 19262 19095 19279 19300
refl 17239
law 19302
subst 19260 17238 19095 19301 19303
subst 19208 19242 19209 19259 19304
subst 19208 19209 19096 19241 19305
refl 19205
law 19307
subst 19207 17239 19096 19306 19308
= 18968 17279
spec 18505 1 18506
refl 18964
law 19312
subst 19310 8 13 19311 19313
subst 19094 19205 19097 19309 19314
subst 19094 19097 18999 19204 19315
refl 18965
law 19317
subst 19093 18964 18999 19316 19318
subst 18994 19000 18992 19092 19319
subst 18993 18965 18992 19320 19318
+ 18989 19103
+ 3940 127
+ 12112 19323
+ 17 19324
+ 19325 19106
= 19326 1
+ 3293 18988
+ 18986 19328
+ 1 19329
+ 5 19330
+ 8091 19324
+ 13273 19332
+ 5 19333
+ 17 19334
= 19335 1
+ 5 19329
+ 1 19337
+ 17 19333
+ 5 19339
= 19340 8
= 19339 1
+ 5 19328
+ 18986 19343
+ 17 19332
+ 13273 19345
= 19346 19018
+ 17 19025
+ 8091 25
= 19348 19349
+ 5 113
= 5699 19351
all 19352
spec 34 5 2273
spec 19353 3293 19354
spec 19350 18988 19355
refl 19344
law 19357
subst 19347 19343 18990 19356 19358
+ 17 19018
+ 13273 25
= 19360 19361
spec 19353 18986 19354
spec 19362 19328 19363
subst 19342 19344 18991 19359 19364
refl 19338
law 19366
subst 19341 19337 18991 19365 19367
spec 19353 1 19354
spec 32 19329 19369
subst 19336 19338 18992 19368 19370
+ 18988 19103
+ 5 19372
+ 19324 19106
+ 17 19374
= 19375 25
= 19374 1
+ 3293 18987
+ 18986 19378
+ 1 19379
+ 12092 19380
+ 8091 19323
+ 13273 19382
+ 5 19383
+ 12112 19384
= 19385 1
+ 12092 19379
+ 1 19387
+ 12112 19383
+ 5 19389
= 19390 8
= 19389 1
+ 12092 19378
+ 18986 19393
+ 12112 19382
+ 13273 19395
= 19396 19018
+ 12112 19025
+ 12112 1
+ 8091 19399
= 19398 19400
+ 12242 1
+ 5 19402
= 19039 19403
all 19404
spec 34 12092 2273
spec 19405 3293 19406
spec 19401 18987 19407
refl 19394
law 19409
subst 19397 19393 19328 19408 19410
+ 12112 19018
+ 13273 19399
= 19412 19413
spec 19405 18986 19406
spec 19414 19378 19415
subst 19392 19394 19329 19411 19416
refl 19388
law 19418
subst 19391 19387 19329 19417 19419
+ 12112 8
+ 5 19399
= 19421 19422
spec 19405 1 19406
spec 19423 19379 19424
subst 19386 19388 19330 19420 19425
+ 18987 19103
+ 12092 19427
+ 19323 19106
+ 12112 19429
= 19430 19399
= 19429 1
+ 3293 112
+ 18986 19433
+ 1 19434
+ 6135 19435
+ 8091 127
+ 13273 19437
+ 5 19438
+ 3940 19439
= 19440 1
+ 6135 19434
+ 1 19442
+ 3940 19438
+ 5 19444
= 19445 8
= 19444 1
+ 6135 19433
+ 18986 19448
+ 3940 19437
+ 13273 19450
= 19451 19018
+ 3940 19025
+ 8091 19034
= 19453 19454
+ 4035 8
+ 5 11622
= 19456 19457
all 19458
spec 34 6135 2273
spec 19459 3293 19460
spec 19455 112 19461
refl 19449
law 19463
subst 19452 19448 19378 19462 19464
+ 3940 19018
+ 13273 19034
= 19466 19467
spec 19459 18986 19460
spec 19468 19433 19469
subst 19447 19449 19379 19465 19470
refl 19443
law 19472
subst 19446 19442 19379 19471 19473
+ 3940 8
+ 5 19034
= 19475 19476
spec 19459 1 19460
spec 19477 19434 19478
subst 19441 19443 19380 19474 19479
+ 112 19103
+ 6135 19481
+ 127 19106
+ 3940 19483
= 19484 19034
= 19483 1
+ 112 19102
+ 1 19487
+ 127 19105
+ 5 19489
= 19490 8
= 19489 1
+ 112 3293
+ 18986 19493
+ 127 8091
+ 13273 19495
= 19496 19018
spec 4928 3293 4929
refl 19494
law 19499
subst 19497 19493 19433 19498 19500
+ 127 19018
+ 13273 128
= 19502 19503
+ 435 8
+ 5 2228
= 19505 19506
all 19507
spec 34 112 2273
spec 19508 18986 19509
spec 19504 3293 19510
subst 19492 19494 19434 19501 19511
refl 19488
law 19513
subst 19491 19487 19434 19512 19514
spec 19508 1 19509
spec 4979 19102 19516
subst 19486 19488 19435 19515 19517
refl 19482
law 19519
subst 19485 19481 19435 19518 19520
+ 19323 1
+ 3940 128
= 19522 19523
+ 4035 5
+ 19525 1
= 19526 19456
all 19527
spec 23 6135 2273
spec 19528 112 19529
spec 19524 19103 19530
subst 19432 19482 19436 19521 19531
subst 19432 19436 19380 19480 19532
refl 19428
law 19534
subst 19431 19427 19380 19533 19535
+ 19324 1
+ 12112 19522
= 19537 19538
spec 19041 18987 19042
spec 19539 19103 19540
subst 19377 19428 19381 19536 19541
subst 19377 19381 19330 19426 19542
refl 19373
law 19544
subst 19376 19372 19330 19543 19545
+ 19325 1
+ 17 19537
= 19547 19548
spec 5701 18988 5702
spec 19549 19103 19550
subst 19327 19373 19331 19546 19551
subst 19327 19331 18992 19371 19552
+ 18989 17819
+ 19325 18978
= 19555 19547
= 18978 1
* 19096 1
* 19099 5
= 19559 1
* 19095 1
+ 55 19561
* 19098 5
+ 233 19563
= 19564 1
+ 1 19561
+ 5 19563
= 19567 8
= 19563 1
* 12091 1
+ 19570 2520
* 12084 5
+ 19572 3351
= 19573 1
+ 18986 2520
+ 13273 3351
= 19576 19018
refl 19575
law 19578
subst 19577 2520 3293 12620 19579
= 19573 13237
= 19572 1
* 127 3293
* 435 8091
= 19584 1
* 4996 435
* 6135 1
* 5 2520
= 19587 19588
spec 85 127 3966
spec 19589 435 19590
* 3996 435
* 6140 583
= 19593 3944
spec 3327 1 3328
refl 19592
law 19596
subst 19594 3996 4996 19595 19597
= 1 19593
spec 3355 1 3356
spec 12567 435 19600
subst 19599 19592 19583 19601 19597
subst 19585 19592 19586 19598 19602
subst 19585 19586 18986 19591 19603
* 127 2520
* 435 3351
= 19606 2520
refl 19605
law 19608
subst 19607 2520 3293 12620 19609
spec 13441 1 13442
subst 19582 19605 19583 19610 19611
subst 19582 19583 18986 19604 19612
refl 19571
law 19614
subst 19581 19570 18986 19613 19615
subst 19574 19575 19102 19580 19616
* 19098 1
+ 13439 4048
= 19618 19619
* 19233 1
+ 13465 59
= 19621 19622
all 19623
spec 80 12091 2273
spec 19624 435 19625
spec 19620 1 19626
subst 19569 19571 19102 19617 19627
refl 19566
law 19629
subst 19568 19561 19102 19628 19630
+ 1 19563
= 19564 19632
refl 19562
law 19634
subst 19633 55 1 13239 19635
subst 19565 19566 19103 19631 19636
* 19099 1
+ 55 19618
= 19638 19639
spec 4121 19095 4122
spec 19640 1 19641
subst 19560 19562 19103 19637 19642
= 18978 64
subst 19644 17239 19096 19306 18981
subst 19557 19558 19103 19643 19645
refl 19554
law 19647
subst 19556 17819 19103 19646 19648
+ 1 18978
= 18984 19650
= 18975 1
= 18975 4927
= 18974 1
= 18974 70
refl 18971
law 19656
subst 19655 17239 19096 19306 19657
subst 19654 19129 18996 19163 19658
refl 18972
law 19660
subst 19653 18971 18996 19659 19661
subst 19652 19021 18989 19053 19662
+ 18972 17819
refl 19664
law 19665
subst 19651 18972 18989 19663 19666
subst 18985 19554 19322 19649 19667
subst 18985 19322 18992 19553 19668
subst 18985 18992 18965 19321 19669
subst 18977 17819 17 18983 19670
subst 18970 18972 583 18973 19671
mp 18966 18967 19672
intro 19673
mp 18963 2273 19674
intro 19675
gen 19676
mp 18958 2273 19677
intro 19678
dne 19679
mp 18955 2273 19680
intro 19681
gen 19682
mp 536 18950 19683
intro 19684
dne 19685
mp 550 18944 19686
intro 19687
intro 19688
intro 19689
gen 19690
gen 19691
gen 19692
gen 19693
gen 19694
mp 560 18937 19695
intro 19696
+ 2503 17
* 737 19698
+ 112 19699
= 19700 1
* 1 3280
* 112 112
* 17 19703
* 1 19704
+ 5 4894
+ 19705 19706
+ 19702 19707
+ 12080 19708
+ 64 19709
* 5 19698
+ 19711 112
* 19712 632
+ 19713 17
= 1 19714
= 19714 1
+ 19705 4894
+ 19702 19717
+ 12080 19718
+ 64 19719
+ 19720 5
* 5 4910
* 127 127
* 112 19723
* 5 19724
+ 112 4910
+ 19725 19726
+ 19722 19727
+ 3275 19728
+ 3278 19729
+ 19730 17
= 19731 1
+ 19719 5
+ 64 19733
+ 19729 17
+ 3278 19735
= 19736 12814
= 19735 1
+ 19718 5
+ 12080 19739
+ 19728 17
+ 3275 19741
= 19742 12149
= 19741 1
+ 19717 5
+ 19702 19745
+ 19727 17
+ 19722 19747
+ 19722 1
= 19748 19749
= 19747 1
+ 4894 5
+ 19705 19752
+ 19726 17
+ 19725 19754
+ 19725 1
= 19755 19756
= 19754 1
+ 5 3280
+ 17 19759
+ 112 25
+ 17 113
= 19761 19762
spec 4980 5 4981
spec 19763 3280 19764
+ 17 12797
+ 4910 17
+ 112 19767
= 19768 113
+ 4910 1
= 19770 4912
spec 15 3280 2273
spec 19771 5 19772
refl 19766
law 19774
subst 19769 12797 19759 19773 19775
+ 19726 1
+ 112 19770
= 19777 19778
spec 11650 3280 11651
spec 19779 5 19780
subst 19758 19766 19760 19776 19781
subst 19758 19760 19706 19765 19782
refl 19753
law 19784
subst 19757 19752 19706 19783 19785
+ 19727 1
+ 19725 19777
= 19787 19788
* 435 435
* 127 19790
* 17 19791
+ 19792 5
+ 19793 1
+ 19792 8
= 19794 19795
all 19796
spec 23 19705 2273
spec 19797 4894 19798
spec 19789 5 19799
subst 19751 19753 19707 19786 19800
refl 19746
law 19802
subst 19750 19745 19707 19801 19803
+ 19728 1
+ 19722 19787
= 19805 19806
* 17 12091
+ 19808 5
+ 19809 1
+ 19808 8
= 19810 19811
all 19812
spec 23 19702 2273
spec 19813 19717 19814
spec 19807 5 19815
subst 19744 19746 19708 19804 19816
refl 19740
law 19818
subst 19743 19739 19708 19817 19819
+ 19729 1
+ 3275 19805
= 19821 19822
spec 12522 19718 12523
spec 19823 5 19824
subst 19738 19740 19709 19820 19825
refl 19734
law 19827
subst 19737 19733 19709 19826 19828
+ 19730 1
+ 3278 19821
= 19830 19831
spec 13694 19719 13695
spec 19832 5 19833
subst 19732 19734 19710 19829 19834
= 19714 42
= 19713 1
+ 19702 17
+ 64 19838
* 19839 4902
+ 19722 112
+ 3278 19841
* 19842 4904
= 19843 1
+ 64 12080
+ 19845 19718
+ 3278 3275
+ 19847 1
+ 3278 12149
= 19848 19849
spec 13694 12080 13695
spec 19850 19718 19851
* 64 4902
* 19838 4902
+ 19853 19854
* 3278 4904
* 19841 4904
+ 19856 19857
= 19858 1
+ 19845 19854
+ 19847 19857
= 19861 19848
= 19857 1
+ 19702 19705
+ 19864 4894
+ 19722 19725
+ 19866 1
+ 19722 19756
= 19867 19868
spec 19813 19705 19814
spec 19869 4894 19870
* 19702 4902
+ 19872 4903
* 19722 4904
+ 19874 4905
= 19875 1
+ 19864 4903
+ 19866 4905
= 19878 19867
refl 19877
law 19880
subst 19879 4903 4894 4923 19881
= 19875 5716
= 19874 1
* 19702 51
* 19702 112
+ 19885 19886
* 19722 51
* 19722 127
+ 19888 19889
= 19890 1
+ 19702 19886
+ 19722 19889
= 19893 19749
= 19889 1
* 3280 112
* 1 19896
* 4910 127
* 5 19898
= 19899 59
* 112 3996
= 6388 19901
spec 3310 112 3311
spec 19902 112 19903
refl 19897
law 19905
subst 19900 19896 19704 19904 19906
* 19722 1
* 5 6388
= 19908 19909
spec 85 3280 3966
spec 19910 112 19911
subst 19895 19897 19705 19907 19912
refl 19892
law 19914
subst 19894 19886 19705 19913 19915
+ 1 19889
= 19890 19917
spec 53 19702 2273
refl 19887
law 19920
subst 19918 19885 19702 19919 19921
subst 19891 19892 19864 19916 19922
* 19722 302
+ 19888 19908
= 19924 19925
* 19808 8
* 19808 5
* 19808 1
+ 19928 19929
= 19927 19930
all 19931
spec 74 19702 2273
spec 19932 51 19933
spec 19926 112 19934
subst 19884 19887 19864 19923 19935
refl 19873
law 19937
subst 19883 19872 19864 19936 19938
subst 19876 19877 19865 19882 19939
* 19841 1
+ 19908 324
= 19941 19942
* 19809 1
+ 19929 59
= 19944 19945
all 19946
spec 80 19702 2273
spec 19947 17 19948
spec 19943 4902 19949
subst 19863 19873 19865 19940 19950
subst 19863 19865 19718 19871 19951
refl 19860
law 19953
subst 19862 19854 19718 19952 19954
+ 1 19857
= 19858 19956
= 19856 1
* 64 51
+ 19959 12745
* 3278 51
+ 19961 3279
= 19962 1
+ 64 12745
+ 3278 3279
= 19965 12814
refl 19964
law 19967
subst 19966 12745 12080 12789 19968
+ 1 3279
= 19962 19970
spec 53 64 2273
refl 19960
law 19973
subst 19971 19959 64 19972 19974
subst 19963 19964 19845 19969 19975
* 3278 302
+ 19961 12785
= 19977 19978
spec 13655 51 13656
spec 19979 112 19980
subst 19958 19960 19845 19976 19981
refl 19855
law 19983
subst 19957 19853 19845 19982 19984
subst 19859 19860 19846 19955 19985
* 19842 1
+ 12785 19941
= 19987 19988
spec 12801 19838 12802
spec 19989 4902 19990
subst 19844 19855 19846 19986 19991
subst 19844 19846 19720 19852 19992
* 19839 369
* 19842 632
= 19995 19987
refl 19994
law 19997
subst 19996 369 4902 4950 19998
= 19713 5274
= 19712 1
+ 64 19702
+ 20002 17
+ 3278 19722
+ 20004 1
+ 3278 19749
= 20005 20006
spec 13694 19702 13695
spec 20007 17 20008
= 19712 4965
= 19711 1
* 1 19759
* 5 25
+ 3278 59
= 20013 20014
spec 73 5 4021
spec 20015 3280 20016
= 19711 59
= 19698 1
= 19698 42
refl 516
law 20021
subst 20020 419 3280 4999 20022
subst 20019 12797 19759 19773 20023
refl 519
law 20025
subst 20018 516 19759 20024 20026
subst 20011 20012 20002 20017 20027
refl 520
law 20029
subst 20010 519 20002 20028 20030
subst 20001 20003 19839 20009 20031
refl 521
law 20033
subst 20000 520 19839 20032 20034
subst 19837 19994 19840 19999 20035
subst 19837 19840 19720 19993 20036
refl 522
law 20038
subst 19836 521 19720 20037 20039
subst 19716 19721 19710 19835 20040
subst 19715 522 19710 20041 20039
+ 19705 19759
+ 19702 20043
+ 12080 20044
+ 64 20045
+ 17 20046
+ 17 4910
+ 19725 20048
+ 19722 20049
+ 3275 20050
+ 3278 20051
+ 112 20052
= 20053 1
+ 17 20045
+ 64 20055
+ 112 20051
+ 3278 20057
= 20058 12814
= 20057 1
+ 17 20044
+ 12080 20061
+ 112 20050
+ 3275 20063
= 20064 12149
= 20063 1
+ 17 20043
+ 19702 20067
+ 112 20049
+ 19722 20069
= 20070 19749
= 20069 1
+ 19705 19760
+ 112 20048
+ 19725 20074
= 20075 19756
refl 20073
law 20077
subst 20076 19760 19706 19765 20078
+ 112 19756
+ 19725 113
= 20080 20081
spec 4980 19705 4981
spec 20082 19759 20083
subst 20072 20073 19707 20079 20084
refl 20068
law 20086
subst 20071 20067 19707 20085 20087
+ 112 19749
+ 19722 113
= 20089 20090
spec 4980 19702 4981
spec 20091 20043 20092
subst 20066 20068 19708 20088 20093
refl 20062
law 20095
subst 20065 20061 19708 20094 20096
+ 112 12149
+ 3275 113
= 20098 20099
spec 4980 12080 4981
spec 20100 20044 20101
subst 20060 20062 19709 20097 20102
refl 20056
law 20104
subst 20059 20055 19709 20103 20105
+ 112 12814
+ 3278 113
= 20107 20108
spec 4980 64 4981
spec 20109 20045 20110
subst 20054 20056 19710 20106 20111
= 19700 113
= 19699 1
+ 1 3295
+ 51 20115
* 20116 19759
+ 5 2516
+ 51 20118
* 20119 20048
= 20120 1
+ 12080 19864
+ 64 20122
+ 19759 20123
+ 3275 19866
+ 3278 20125
+ 20048 20126
= 20127 1
+ 19705 3280
+ 19702 20129
+ 12080 20130
+ 64 20131
+ 5 20132
+ 19725 4910
+ 19722 20134
+ 3275 20135
+ 3278 20136
+ 17 20137
= 20138 1
+ 5 20131
+ 64 20140
+ 17 20136
+ 3278 20142
= 20143 12814
= 20142 1
+ 5 20130
+ 12080 20146
+ 17 20135
+ 3275 20148
= 20149 12149
= 20148 1
+ 5 20129
+ 19702 20152
+ 17 20134
+ 19722 20154
= 20155 19749
+ 17 19756
+ 19725 25
= 20157 20158
spec 19353 19705 19354
spec 20159 3280 20160
refl 20153
law 20162
subst 20156 20152 20043 20161 20163
+ 17 19749
+ 19722 25
= 20165 20166
spec 19353 19702 19354
spec 20167 20129 20168
subst 20151 20153 20044 20164 20169
refl 20147
law 20171
subst 20150 20146 20044 20170 20172
+ 17 12149
+ 3275 25
= 20174 20175
spec 19353 12080 19354
spec 20176 20130 20177
subst 20145 20147 20045 20173 20178
refl 20141
law 20180
subst 20144 20140 20045 20179 20181
+ 17 12814
+ 3278 25
= 20183 20184
spec 19353 64 19354
spec 20185 20131 20186
subst 20139 20141 20046 20182 20187
+ 3280 20123
+ 5 20189
+ 4910 20126
+ 17 20191
= 20192 25
= 20191 1
+ 3280 20122
+ 64 20195
+ 4910 20125
+ 3278 20197
= 20198 12814
= 20197 1
+ 3280 19864
+ 12080 20201
+ 4910 19866
+ 3275 20203
= 20204 12149
= 20203 1
+ 3280 19705
+ 19702 20207
+ 4910 19725
+ 19722 20209
= 20210 19749
spec 19771 19705 19772
refl 20208
law 20213
subst 20211 20207 20129 20212 20214
+ 4910 19749
+ 19722 19770
= 20216 20217
+ 12091 8
+ 12091 1
+ 5 20220
= 20219 20221
all 20222
spec 34 3280 2273
spec 20223 19702 20224
spec 20218 19705 20225
subst 20206 20208 20130 20215 20226
refl 20202
law 20228
subst 20205 20201 20130 20227 20229
+ 4910 12149
+ 3275 19770
= 20231 20232
spec 20223 12080 20224
spec 20233 19864 20234
subst 20200 20202 20131 20230 20235
refl 20196
law 20237
subst 20199 20195 20131 20236 20238
+ 4910 12814
+ 3278 19770
= 20240 20241
spec 20223 64 20224
spec 20242 20122 20243
subst 20194 20196 20132 20239 20244
refl 20190
law 20246
subst 20193 20189 20132 20245 20247
+ 20048 1
+ 17 19770
= 20249 20250
spec 5701 3280 5702
spec 20251 20123 20252
subst 20128 20190 20133 20248 20253
subst 20128 20133 20046 20188 20254
* 51 19759
* 20115 19759
+ 20256 20257
* 51 20048
* 20118 20048
+ 20259 20260
= 20261 1
+ 19759 20257
+ 20048 20260
= 20264 20249
= 20260 1
+ 12080 19705
+ 20002 20267
+ 3275 19725
+ 20004 20269
= 20270 1
+ 19702 20267
+ 64 20272
+ 19722 20269
+ 3278 20274
= 20275 12814
+ 19722 12149
+ 3275 19749
= 20277 20278
+ 19808 1
+ 5 20280
= 19811 20281
all 20282
spec 34 19702 2273
spec 20283 12080 20284
spec 20279 19705 20285
refl 20273
law 20287
subst 20276 20272 20122 20286 20288
spec 20007 20267 20008
subst 20271 20273 20123 20289 20290
* 3295 19759
+ 20012 20292
* 5 20048
* 2516 20048
+ 20294 20295
= 20296 1
+ 20002 20292
+ 20004 20295
= 20299 20005
= 20295 1
* 3295 5
* 3295 3280
+ 20302 20303
* 2516 4910
+ 3333 20305
= 20306 1
+ 12080 20303
+ 3275 20305
= 20309 12149
= 20305 1
* 112 3280
* 1 20312
* 127 4910
* 5 20314
= 20315 59
= 20314 1
* 419 112
* 2503 127
= 20319 4996
refl 20318
law 20321
subst 20320 419 3280 4999 20322
= 1 20319
* 2503 1
* 127 324
= 20325 20326
spec 12568 17 12569
spec 20327 112 20328
subst 20324 20318 20312 20329 20322
subst 20317 20318 19896 20323 20330
subst 20317 19896 19704 19904 20331
refl 20313
law 20333
subst 20316 20312 19704 20332 20334
* 2516 1
* 5 3996
= 20336 20337
spec 85 112 3966
spec 20338 3280 20339
subst 20311 20313 19705 20335 20340
refl 20308
law 20342
subst 20310 20303 19705 20341 20343
+ 1 20305
= 20306 20345
= 3333 1
* 1 148
= 3323 59
spec 4997 5 4998
refl 20348
law 20351
subst 20349 148 3957 20350 20352
spec 20338 5 20339
subst 20347 20348 12080 20353 20354
refl 20304
law 20356
subst 20346 20302 12080 20355 20357
subst 20307 20308 20267 20344 20358
* 2516 25
+ 3333 20336
= 20360 20361
* 2521 8
* 2521 5
+ 20364 3334
= 20363 20365
all 20366
spec 74 3295 2273
spec 20367 5 20368
spec 20362 3280 20369
subst 20301 20304 20267 20359 20370
refl 20298
law 20372
subst 20300 20292 20267 20371 20373
+ 1 20295
= 20296 20375
refl 20293
law 20377
subst 20376 20012 20002 20017 20378
subst 20297 20298 20268 20374 20379
* 20118 1
+ 59 20336
= 20381 20382
spec 79 3295 5006
spec 20383 19759 20384
subst 20266 20293 20268 20380 20385
subst 20266 20268 20123 20291 20386
refl 20263
law 20388
subst 20265 20257 20123 20387 20389
+ 1 20260
= 20261 20391
= 20259 1
* 51 3280
+ 233 20394
* 51 4910
+ 4093 20396
= 20397 1
+ 5 20394
+ 17 20396
= 20400 25
spec 56 3280 2273
refl 20399
law 20403
subst 20401 20394 3280 20402 20404
+ 1 20396
= 20397 20406
refl 20395
law 20408
subst 20407 233 5 12869 20409
subst 20398 20399 19759 20405 20410
* 51 25
+ 4093 55
= 20412 20413
spec 12724 5 12725
spec 20414 3280 20415
subst 20393 20395 19759 20411 20416
refl 20258
law 20418
subst 20392 20256 19759 20417 20419
subst 20262 20263 20124 20390 20420
* 20119 1
+ 55 20381
= 20422 20423
spec 4121 20115 4122
spec 20424 19759 20425
subst 20121 20258 20124 20421 20426
subst 20121 20124 20046 20255 20427
* 20116 516
* 20119 19698
= 20430 20422
refl 20429
law 20432
subst 20431 516 19759 20024 20433
* 1 19698
= 19699 20435
= 737 1
+ 20115 51
+ 20118 51
= 20439 1
+ 51 3295
+ 1 20441
spec 5035 3295 5037
+ 3295 51
+ 1 20444
+ 2516 51
+ 5 20446
= 20447 8
+ 2516 1
+ 1 2516
= 20449 20450
spec 15 3295 2273
spec 20451 51 20452
refl 20445
law 20454
subst 20448 20444 20441 20453 20455
+ 20118 1
+ 5 20449
= 20457 20458
spec 22 3295 5047
spec 20459 51 20460
subst 20440 20445 20442 20456 20461
subst 20440 20442 20116 20443 20462
s 20115
= 1 20439
+ 20115 0
s 20466
+ 20118 0
s 20468
= 20469 193
add0 20115
law 20471
refl 20467
law 20473
subst 20470 20466 20115 20472 20474
addS 20115 0
law 20476
subst 20440 20467 20464 20475 20477
refl 20438
law 20479
subst 20465 20438 20464 20478 20480
= 737 193
= 639 1
* 4902 1
* 4904 5
= 20485 1
+ 55 324
+ 233 3306
= 20488 1
+ 1 324
+ 5 3306
= 20491 8
spec 4997 1 4998
refl 20490
law 20494
subst 20492 324 3295 20493 20495
+ 1 3306
= 20488 20497
refl 20487
law 20499
subst 20498 55 1 13239 20500
subst 20489 20490 20115 20496 20501
* 4904 1
+ 55 3996
= 20503 20504
spec 4121 112 4122
spec 20505 1 20506
subst 20486 20487 20115 20502 20507
= 639 64
refl 374
law 20510
subst 20509 369 4902 4950 20511
subst 20483 20484 20115 20508 20512
refl 515
law 20514
subst 20482 374 20115 20513 20515
subst 20437 20464 20438 20481 20516
subst 20437 20438 20116 20463 20517
refl 517
law 20519
subst 20436 515 20116 20518 20520
subst 20114 20429 20117 20434 20521
subst 20114 20117 20046 20428 20522
refl 518
law 20524
subst 20113 517 20046 20523 20525
subst 19701 20047 19710 20112 20526
subst 19701 19710 522 20042 20527
gen 20528
gen 20529
gen 20530
gen 20531
mp 527 19697 20532
intro 20533
imp 494 18532
all 20535
imp 20536 89
all 20537
imp 20538 89
imp 204 20539
all 20540
spec 20540 1 2273
spec 92 1 2273
mp 92 20542 20543
intro 20544
imp 373 18532
all 20546
imp 20547 89
all 20548
imp 20549 89
imp 450 20550
imp 20540 20551
all 20552
imp 1230 505
all 20554
imp 20555 89
all 20556
imp 20557 89
imp 97 20558
ind 20540
* 6 112
s 20561
* 20562 1
* 253 0
s 20564
= 20563 20565
imp 20566 89
all 20567
imp 20568 89
imp 1230 20569
all 20570
spec 20556 0 2273
spec 181 1 2273
imp 97 186
imp 251 20574
all 15501
spec 125 193 2273
spec 20576 0 20577
spec 20575 1 20578
mp 1230 20579 2273
mp 97 20580 8849
mp 180 20573 20581
intro 20582
dne 20583
intro 20584
gen 20585
mp 20571 20572 20586
intro 20587
intro 20588
mp 20559 20560 20589
spec 17778 5 17779
mp 102 20591 17781
mp 450 20592 2273
mp 204 2273 20593
* 17274 17
s 20595
= 18542 20596
imp 20597 89
all 20598
imp 20599 89
imp 9998 20600
all 20601
imp 20602 89
all 20603
imp 20604 89
* 455 5
= 20606 18733
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
all 20611
* 585 5
= 20613 18744
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
all 20618
imp 20619 89
imp 9961 20620
imp 9794 20621
imp 17272 20622
imp 17265 20623
imp 4879 17322
imp 315 20625
all 20626
* 756 5
s 18769
= 20628 20629
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 450 20636
imp 8974 20637
imp 20627 20638
imp 17318 20639
all 20640
= 302 590
imp 20642 89
all 20643
imp 20644 89
= 59 761
imp 20646 89
all 20647
imp 20648 89
imp 434 20649
imp 315 20650
all 20651
* 789 5
* 16570 1
s 20654
= 20653 20655
imp 20656 89
all 20657
imp 20658 89
imp 20659 89
all 20660
imp 20661 89
imp 450 20662
imp 446 20663
imp 20652 20664
imp 20645 20665
all 20666
all 20667
spec 471 112 2273
spec 20668 17 20669
spec 20641 17 20670
spec 20624 5 20671
mp 430 20672 2273
mp 442 20673 2273
spec 92 17 2273
mp 9738 20674 20675
mp 811 20676 2273
= 7 634
imp 20678 89
all 20679
imp 20680 89
* 18873 17
s 20682
= 18905 20683
imp 20684 89
all 20685
imp 20686 89
imp 20681 20687
all 20688
imp 20689 89
all 20690
imp 20691 89
= 7 844
imp 20693 89
all 20694
imp 20695 89
* 17531 1
* 17562 17
s 20698
= 20697 20699
imp 20700 89
all 20701
imp 20702 89
imp 20696 20703
all 20704
imp 20705 89
all 20706
imp 20707 89
* 127 20683
+ 20709 17
* 18873 20710
s 20711
= 18905 20712
imp 20713 89
all 20714
imp 20715 89
imp 20681 20716
all 20717
* 17 18733
+ 20719 1
spec 20706 20720 2273
* 789 1
= 20722 5
imp 20723 89
all 20724
imp 20725 89
s 18978
* 18591 20727
* 112 20727
+ 20729 5
* 17274 20730
s 20731
= 1 20712
* 18873 1
s 20734
* 127 20735
+ 20736 1
* 18873 20737
s 20738
* 18875 20735
= 20739 20740
* 17562 1
s 20742
* 5 20743
+ 20744 1
* 17562 20745
s 20746
* 17562 5
s 20748
* 20749 20743
= 20747 20750
all 20751
spec 482 17274 2273
spec 20752 112 20753
spec 20741 5 20754
refl 20732
law 20756
subst 20733 20732 20728 20755 20757
imp 2524 89
* 18875 20683
= 18905 20760
imp 20761 89
all 20762
imp 20763 89
* 17562 435
s 20765
= 20722 20766
imp 20767 89
all 20768
imp 20769 89
* 20766 5
= 20722 20771
imp 20772 89
all 20773
imp 20774 89
imp 20770 20775
= 18825 17
imp 20777 89
all 20778
imp 20779 89
= 18825 69
imp 20781 89
all 20782
imp 20783 89
imp 20780 20784
all 20785
* 193 583
s 20787
spec 335 20788 2273
spec 20786 18591 20789
spec 20776 20727 20790
= 7 435
imp 20792 89
all 20793
imp 20794 89
= 20697 20766
imp 20796 89
all 20797
imp 20798 89
imp 18902 20799
spec 20800 1 2273
spec 209 127 18479
spec 338 1 2273
spec 337 127 20803
mp 20681 20804 2273
mp 5938 20802 20805
mp 20759 20806 2273
mp 20795 20801 20807
mp 18909 20791 20808
mp 20764 2273 20809
intro 20810
* 17562 112
s 20812
* 20766 20813
= 20697 20814
imp 20815 89
all 20816
imp 20817 89
subst 8318 1 127 2273 8391
* 844 761
s 20820
* 20821 1
= 20822 5
imp 20823 89
all 20824
imp 20825 89
* 20727 18591
= 1 20760
* 18875 1
* 1 18875
= 20829 20830
spec 66 18591 2273
spec 20831 20727 20832
refl 20728
law 20834
subst 20828 20728 20827 20833 20835
* 16540 1
= 20837 20683
imp 20838 89
all 20839
imp 20840 89
= 20822 20813
imp 20842 89
all 20843
imp 20844 89
* 20813 5
= 20822 20846
imp 20847 89
all 20848
imp 20849 89
imp 20845 20850
* 938 794
s 20852
* 20853 1
= 20854 17
imp 20855 89
all 20856
imp 20857 89
= 20854 69
imp 20859 89
all 20860
imp 20861 89
imp 20858 20862
all 20863
spec 335 16511 2273
spec 20864 20727 20865
spec 20851 18591 20866
* 16511 17
= 20868 20727
spec 20839 17 2273
mp 20869 20870 2273
intro 20871
mp 20841 20867 20872
subst 20826 20827 20728 20836 20873
subst 20818 127 1 20819 20874
mp 20764 2273 20875
intro 20876
mp 20759 20811 20877
intro 20878
dne 20879
subst 20726 20728 20732 20758 20880
intro 20881
gen 20882
mp 20718 20721 20883
intro 20884
mp 20708 2273 20885
intro 20886
gen 20887
mp 20609 2273 20888
intro 20889
dne 20890
mp 20692 2273 20891
intro 20892
gen 20893
mp 20612 20677 20894
intro 20895
dne 20896
mp 20605 2273 20897
intro 20898
gen 20899
mp 20538 20594 20900
intro 20901
dne 20902
intro 20903
intro 20904
gen 20905
mp 20553 20590 20906
mp 20541 20545 20907
intro 20908
intro 20909
gen 20910
gen 20911
mp 514 20534 20912
intro 20913
s 148
* 17 20915
+ 20916 5
* 112 20917
s 20918
= 20919 1
* 17 17
* 5 20921
* 1 20922
+ 3939 3278
+ 20923 20924
+ 51 20925
s 419
* 20927 20915
= 1 20928
= 20928 1
+ 51 3278
+ 51 3939
* 20931 20932
+ 51 3280
+ 51 3957
* 20934 20935
= 20936 1
+ 20923 3278
+ 20932 20938
* 5 19704
+ 20940 3280
+ 20935 20941
= 20942 1
+ 3939 20938
+ 51 20944
+ 3957 20941
+ 51 20946
= 20947 302
+ 20940 1
+ 3957 20949
+ 20940 3959
= 20950 20951
+ 3274 8
+ 5 5696
= 20953 20954
all 20955
spec 34 3939 2273
spec 20956 20923 20957
spec 20952 3278 20958
refl 20945
law 20960
subst 20948 20944 20925 20959 20961
+ 20935 1
+ 51 3959
= 20963 20964
spec 7350 3939 7351
spec 20965 20938 20966
subst 20943 20945 20926 20962 20967
* 51 20932
* 3278 20932
+ 20969 20970
* 51 20935
* 3280 20935
+ 20972 20973
= 20974 1
+ 20932 20970
+ 20935 20973
= 20977 20963
= 20973 1
+ 3278 20923
+ 1 3280
= 6410 20981
spec 15 3278 2273
spec 20982 20923 20983
* 3278 3939
+ 19961 20985
* 3280 51
* 3280 3957
+ 20987 20988
= 20989 1
+ 3278 20985
+ 3280 20988
= 20992 6410
= 20988 1
* 1 20921
* 5 20995
* 5 19703
* 17 20997
= 20998 1
* 64 20921
spec 12787 20921 12788
* 59 20921
* 69 19703
* 1 19703
= 21003 21004
refl 21002
law 21006
subst 21005 59 64 12824 21007
= 1 21003
spec 84 20921 12829
subst 21009 21002 20996 21010 21007
subst 20999 21002 21000 21008 21011
subst 20999 21000 20923 21001 21012
* 17 3939
* 5 21014
* 112 3957
* 17 21016
= 21017 70
= 21016 1
* 3939 17
spec 3965 17 3967
* 70 17
* 148 112
= 21023 3295
refl 21022
law 21025
subst 21024 70 3939 3973 21026
= 1 21023
spec 3286 17 3978
subst 21028 21022 21014 21029 21026
subst 21019 21022 21020 21027 21030
subst 21019 21020 20995 21021 21031
refl 21015
law 21033
subst 21018 21014 20995 21032 21034
spec 3283 3939 3289
subst 20994 21015 20996 21035 21036
subst 20994 20996 20923 21013 21037
refl 20991
law 21039
subst 20993 20985 20923 21038 21040
+ 1 20988
= 20989 21042
spec 53 3278 2273
refl 20986
law 21045
subst 21043 19961 3278 21044 21046
subst 20990 20991 20980 21041 21047
* 3280 302
+ 20987 3281
= 21049 21050
* 4910 8
* 4910 5
+ 21053 6388
= 21052 21054
all 21055
spec 74 3278 2273
spec 21056 51 21057
spec 21051 3939 21058
subst 20979 20986 20980 21048 21059
subst 20979 20980 20938 20984 21060
refl 20976
law 21062
subst 20978 20970 20938 21061 21063
+ 1 20973
= 20974 21065
= 20972 1
* 51 51
* 51 3939
+ 21068 21069
* 51 3957
+ 21068 21071
= 21072 1
+ 51 21069
+ 51 21071
= 21075 302
spec 56 3939 2273
refl 21074
law 21078
subst 21076 21069 3939 21077 21079
+ 1 21071
= 21072 21081
spec 56 51 2273
refl 21070
law 21084
subst 21082 21068 51 21083 21085
subst 21073 21074 20932 21080 21086
* 51 302
+ 21068 55
= 21088 21089
spec 12724 51 12725
spec 21090 3939 21091
subst 21067 21070 20932 21087 21092
refl 20971
law 21094
subst 21066 20969 20932 21093 21095
subst 20975 20976 20939 21064 21096
* 20934 1
+ 55 3281
= 21098 21099
spec 4121 3278 4122
spec 21100 20932 21101
subst 20937 20971 20939 21097 21102
subst 20937 20939 20926 20968 21103
* 20931 473
* 20934 20915
= 21106 21098
= 20915 1
+ 3939 51
+ 1 3957
= 3959 21110
spec 15 3939 2273
spec 21111 51 21112
s 3939
+ 3957 51
= 1 21115
= 21115 1
+ 3939 0
s 21118
+ 3957 0
s 21120
= 21121 193
add0 3939
law 21123
refl 21119
law 21125
subst 21122 21118 3939 21124 21126
addS 3939 0
law 21128
subst 21117 21119 21114 21127 21129
refl 21109
law 21131
subst 21116 21109 21114 21130 21132
= 20915 193
refl 473
law 21135
subst 21134 70 3939 3973 21136
subst 21108 21114 21109 21133 21137
subst 21108 21109 20932 21113 21138
refl 21105
law 21140
subst 21107 473 20932 21139 21141
* 1 20915
= 20928 21143
= 20927 1
+ 3278 51
spec 20982 51 20983
s 3278
+ 3280 51
= 1 21149
= 21149 1
+ 3278 0
s 21152
+ 3280 0
s 21154
= 21155 193
add0 3278
law 21157
refl 21153
law 21159
subst 21156 21152 3278 21158 21160
addS 3278 0
law 21162
subst 21151 21153 21148 21161 21163
refl 21146
law 21165
subst 21150 21146 21148 21164 21166
= 20927 193
refl 478
law 21169
subst 21168 69 3278 3298 21170
subst 21145 21148 21146 21167 21171
subst 21145 21146 20931 21147 21172
refl 479
law 21174
subst 21144 478 20931 21173 21175
subst 20930 21105 20933 21142 21176
subst 20930 20933 20926 21104 21177
subst 20929 479 20926 21178 21175
+ 20925 51
+ 3957 3280
+ 20940 21181
+ 21182 51
= 21183 1
+ 51 20924
+ 20923 21185
+ 20940 302
+ 51 20949
= 21187 21188
* 17 19724
+ 21190 8
+ 21190 1
+ 5 21192
= 21191 21193
all 21194
spec 34 20923 2273
spec 21195 51 21196
spec 21189 20924 21197
+ 20924 51
+ 20923 21199
+ 21181 51
+ 20940 21201
= 21202 20949
= 21201 1
+ 3939 20931
+ 3957 302
= 21206 20964
spec 20956 51 20957
spec 21207 3278 21208
+ 3939 21146
+ 3957 21149
= 21211 3959
refl 21210
law 21213
subst 21212 21146 20931 21147 21214
+ 21181 1
+ 3957 6410
= 21216 21217
+ 3274 5
+ 21219 1
= 21220 20953
all 21221
spec 23 3939 2273
spec 21222 3278 21223
spec 21218 51 21224
subst 21204 21210 21205 21215 21225
subst 21204 21205 21185 21209 21226
refl 21200
law 21228
subst 21203 21199 21185 21227 21229
+ 21182 1
+ 20940 21216
= 21231 21232
+ 21190 5
+ 21234 1
= 21235 21191
all 21236
spec 23 20923 2273
spec 21237 20924 21238
spec 21233 51 21239
subst 21184 21200 21186 21230 21240
subst 21184 21186 20926 21198 21241
s 20925
= 1 21183
+ 20925 0
s 21245
+ 21182 0
s 21247
= 21248 193
add0 20925
law 21250
refl 21246
law 21252
subst 21249 21245 20925 21251 21253
addS 20925 0
law 21255
subst 21184 21246 21243 21254 21256
refl 21180
law 21258
subst 21244 21180 21243 21257 21259
= 20919 193
= 20918 1
* 1 3278
+ 21263 5
+ 1 21264
* 17 21265
* 5 3280
+ 21267 17
+ 5 21268
* 112 21269
= 21270 1
* 17 21264
+ 70 21272
* 112 21268
+ 148 21274
= 21275 1
+ 3939 21272
+ 3957 21274
= 21278 3959
= 21274 1
* 17 21263
+ 21281 69
* 112 21267
+ 21283 419
= 21284 1
+ 20923 69
+ 20940 419
= 21287 20949
refl 21286
law 21289
subst 21288 69 3278 3298 21290
+ 1 419
= 21284 21292
= 21283 1
* 17 3278
* 1 21295
* 5 20312
= 21297 59
= 20312 1
* 3278 17
spec 3283 17 3289
* 69 17
= 20318 3295
refl 21302
law 21304
subst 21303 69 3278 3298 21305
= 1 20318
spec 3305 17 3312
subst 21307 21302 21295 21308 21305
subst 21299 21302 21300 21306 21309
subst 21299 21300 20922 21301 21310
refl 21296
law 21312
subst 21298 21295 20922 21311 21313
* 3939 3278
spec 3965 3278 3967
* 70 3278
* 148 3280
= 21318 19702
refl 21317
law 21320
subst 21319 70 3939 3973 21321
= 1 21318
spec 3286 3278 3978
subst 21323 21317 21281 21324 21321
subst 21294 21317 21315 21322 21325
subst 21294 21315 21296 21316 21326
subst 21294 21296 20923 21314 21327
refl 21282
law 21329
subst 21293 21281 20923 21328 21330
subst 21285 21286 20938 21291 21331
+ 21267 1
* 112 21333
+ 21283 324
= 21334 21335
spec 3999 21263 4000
spec 21336 5 21337
subst 21280 21282 20938 21332 21338
refl 21277
law 21340
subst 21279 21272 20938 21339 21341
+ 1 21274
= 21275 21343
refl 21273
law 21345
subst 21344 70 3939 3973 21346
subst 21276 21277 20944 21342 21347
spec 3994 21264 4001
subst 21271 21273 20944 21348 21349
subst 21271 20944 20925 20959 21350
= 20918 324
= 20917 1
+ 21264 1
+ 21268 5
= 21355 1
+ 21263 13
+ 21267 8
+ 5 21333
= 21358 21359
* 17 4910
+ 21361 8
+ 21361 1
+ 5 21363
= 21362 21364
all 21365
spec 34 21263 2273
spec 21366 1 21367
spec 21360 5 21368
+ 21263 8
+ 21267 18
= 21371 21333
refl 21370
law 21373
subst 21372 8 13 19311 21374
+ 21268 1
+ 21267 25
= 21376 21377
+ 21361 5
+ 21379 1
= 21380 21362
all 21381
spec 23 21263 2273
spec 21382 5 21383
spec 21378 1 21384
subst 21356 21370 21357 21375 21385
subst 21356 21357 21265 21369 21386
= 20917 13
= 20916 1
* 5 20932
* 17 20935
= 21391 1
+ 5 21263
spec 18505 21263 18506
* 5 3939
+ 4010 21395
* 17 3957
+ 4907 21397
= 21398 1
+ 5 21395
+ 17 21397
= 21401 25
= 21397 1
* 64 17
spec 12787 17 12788
* 59 17
* 69 112
= 21407 3295
refl 21406
law 21409
subst 21408 59 64 12824 21410
= 1 21407
spec 84 17 12829
subst 21412 21406 21395 21413 21410
subst 21403 21406 21404 21411 21414
subst 21403 21404 21263 21405 21415
refl 21400
law 21417
subst 21402 21395 21263 21416 21418
+ 1 21397
= 21398 21420
refl 21396
law 21422
subst 21421 4010 5 5723 21423
subst 21399 21400 21393 21419 21424
spec 5729 3939 5732
subst 21392 21396 21393 21425 21426
subst 21392 21393 21264 21394 21427
= 20916 70
refl 474
law 21430
subst 21429 473 20932 21139 21431
subst 21389 21390 21264 21428 21432
refl 475
law 21434
subst 21388 474 21264 21433 21435
subst 21353 21354 21265 21387 21436
refl 476
law 21438
subst 21352 475 21265 21437 21439
subst 21262 21266 20925 21351 21440
refl 477
law 21442
subst 21261 476 20925 21441 21443
subst 20920 21243 21180 21260 21444
subst 20920 21180 20926 21242 21445
subst 20920 20926 479 21179 21446
gen 21447
gen 21448
gen 21449
mp 483 20914 21450
intro 21451
* 15905 5
* 16511 1
s 21454
= 21453 21455
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
all 21460
imp 21461 89
= 58 435
imp 21463 89
all 21464
spec 17271 193 2273
spec 306 1 2273
mp 306 21466 21467
imp 706 186
imp 17135 21469
spec 20576 17 20577
spec 21470 112 21471
+ 193 5
= 21473 17
spec 492 5 2273
+ 6 17
= 21476 1
+ 51 13
+ 168 5
= 1 21479
= 21479 1
+ 8397 5
= 21482 1
+ 51 18
= 21484 302
refl 5034
law 21486
subst 21485 8 13 19311 21487
+ 8397 1
+ 51 25
= 21489 21490
spec 7350 5 7351
spec 21491 1 21492
subst 21483 5034 21478 21488 21493
= 21479 13
= 168 1
+ 5 51
spec 18505 51 18506
= 1 8402
= 8402 1
s 10163
= 8407 193
refl 21501
law 21503
subst 21502 10163 5 10395 21504
addS 5 0
law 21506
subst 21500 21501 6 21505 21507
refl 21497
law 21509
subst 21499 21497 6 21508 21510
subst 21496 21497 4117 21498 21511
refl 7
law 21513
subst 21495 6 4117 21512 21514
subst 21481 7348 21478 21494 21515
subst 21480 7 21478 21516 21514
+ 302 5
spec 7350 1 7351
spec 7349 5 21519
= 21476 42
= 6 1
+ 1 51
spec 15 1 2273
spec 14 51 21524
= 1 21497
= 21497 1
+ 1 0
s 21528
= 21501 193
add0 1
law 21531
refl 21529
law 21533
subst 21530 21528 1 21532 21534
addS 1 0
law 21536
subst 21527 21529 193 21535 21537
refl 21523
law 21539
subst 21526 21523 193 21538 21540
subst 21522 21523 302 21525 21541
refl 21473
law 21543
subst 21521 193 302 21542 21544
subst 21477 21518 21478 21520 21545
subst 21477 21478 7 21517 21546
subst 21477 7 17 2273 21547
mp 21474 21475 21548
intro 21549
mp 494 21472 21550
mp 1770 21551 2273
mp 9961 21468 21552
* 17417 5
s 20837
= 21554 21555
imp 21556 89
all 21557
imp 21558 89
imp 21559 89
all 21560
imp 21561 89
* 15905 1
* 15904 15904
* 15904 21564
s 21565
= 21563 21566
imp 21567 89
all 21568
= 302 15904
imp 21570 89
all 21571
imp 21572 89
spec 417 451 2273
spec 10774 435 10775
mp 10764 21575 10777
mp 17318 21576 2273
mp 21573 21574 21577
* 634 761
s 21579
* 21580 5
s 20822
= 21581 21582
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
all 21587
imp 21588 89
* 632 17416
* 4859 21590
+ 21591 5
* 17417 21592
= 21593 21555
imp 21594 89
all 21595
imp 21596 89
* 369 15904
* 2161 21598
+ 21599 1
spec 21587 21600 2273
* 15905 21600
* 16511 21599
s 21603
= 21602 21604
spec 21595 21599 2273
= 21593 1
* 15905 21599
+ 21608 21563
* 17417 21591
+ 21610 21554
= 21611 1
+ 21608 21566
* 17416 17416
* 17416 21614
s 21615
+ 21610 21616
= 21617 1
* 584 21599
s 21619
+ 21608 21620
* 16449 21591
s 21622
+ 21610 21623
= 21624 1
+ 15905 584
* 21626 21599
s 21627
+ 17417 16449
* 21629 21591
s 21630
* 1 21591
s 21632
= 21631 21633
= 1 16540
= 16540 1
+ 369 168
* 21637 583
s 21638
+ 632 369
* 21640 590
s 21641
= 21642 1
+ 15904 584
s 21644
= 1 21629
+ 17417 1
+ 17416 1
s 21648
= 21647 21649
spec 11 15904 2273
spec 21650 584 21651
refl 21626
law 21653
subst 21646 21626 21645 21652 21654
= 21642 193
* 21640 1
+ 642 374
= 21657 21658
+ 634 5
* 21660 1
+ 10905 59
= 21661 21662
all 21663
spec 80 369 2273
spec 21664 168 21665
spec 21659 583 21666
refl 21639
law 21668
subst 21656 21638 21644 21667 21669
subst 21643 21645 21626 21655 21670
s 3971
= 16540 21672
s 1455
= 1 21640
addS 369 17
law 21676
refl 21637
law 21678
subst 21675 21637 21674 21677 21679
= 634 193
+ 632 112
= 1 21682
refl 1455
law 21684
subst 21683 1455 127 2273 21685
refl 632
law 21687
subst 21681 127 1455 21686 21688
subst 19281 21674 21637 21680 21689
refl 16511
law 21691
subst 21673 632 21637 21690 21692
subst 21636 21639 21626 21671 21693
subst 21635 16511 21626 21694 21692
refl 21628
law 21696
subst 21634 21626 16511 21695 21697
+ 21608 21619
s 21699
+ 21610 21622
s 21701
= 21702 193
= 1 21630
* 21629 1
* 17417 1
* 16449 1
+ 21706 21707
= 21705 21708
+ 21580 5
* 21710 1
* 21580 1
+ 21712 59
= 21711 21713
all 21714
spec 80 15905 2273
spec 21715 584 21716
spec 21709 21599 21717
refl 21627
law 21719
subst 21704 21627 21699 21718 21720
refl 21700
law 21722
subst 21703 21699 21627 21721 21723
addS 21608 21619
law 21725
subst 21625 21700 21628 21724 21726
subst 21625 21628 21604 21698 21727
+ 21610 193
= 21617 21729
= 1 21622
= 21622 1
* 168 2161
* 583 21598
* 21733 21734
* 590 21590
* 1 21736
= 21737 21615
* 369 4859
= 1 21739
= 21739 1
* 369 267
* 632 15669
= 21743 642
refl 21742
law 21745
subst 21744 267 583 2273 21746
+ 21267 3957
+ 3278 21748
+ 5 21749
= 1 21743
= 21743 1
+ 5 3278
* 4902 21753
* 4904 4894
= 21755 1
+ 21753 21748
+ 4894 1
+ 17 6410
= 21758 21759
spec 5701 3278 5702
spec 21760 21748 21761
* 51 21753
* 112 21753
+ 21763 21764
* 51 4894
* 127 4894
+ 21766 21767
= 21768 1
+ 21753 21764
+ 4894 21767
= 21771 21758
= 21767 1
+ 3957 21267
= 5696 5721
spec 15 3957 2273
spec 21775 21267 21776
* 112 3278
+ 148 21778
* 127 3280
+ 146 21780
= 21781 1
+ 3957 21778
+ 3274 21780
= 21784 5696
= 21780 1
* 5 419
* 17 2503
= 21788 70
refl 21787
law 21790
subst 21789 419 3280 4999 21791
* 3957 17
* 3274 1
* 17 3996
= 21794 21795
spec 3287 112 3288
spec 21796 17 21797
* 148 17
* 146 112
= 21800 3295
refl 21799
law 21802
subst 21801 148 3957 20350 21803
= 1 21800
* 146 1
* 127 70
= 21806 21807
spec 12568 5 12569
spec 21808 17 21809
subst 21805 21799 21778 21810 21803
subst 21786 21799 21793 21804 21811
subst 21786 21793 21787 21798 21812
subst 21786 21787 21267 21792 21813
refl 21783
law 21815
subst 21785 21778 21267 21814 21816
+ 1 21780
= 21781 21818
refl 21779
law 21820
subst 21819 148 3957 20350 21821
subst 21782 21783 21774 21817 21822
* 127 25
+ 146 3996
= 21824 21825
* 435 8
+ 6140 2520
= 21827 21828
all 21829
spec 74 112 2273
spec 21830 5 21831
spec 21826 3278 21832
subst 21773 21779 21774 21823 21833
subst 21773 21774 21748 21777 21834
refl 21770
law 21836
subst 21772 21764 21748 21835 21837
+ 1 21767
= 21768 21839
= 21766 1
* 51 3278
+ 233 21842
+ 4093 20394
= 21844 1
+ 5 21842
+ 17 20394
= 21847 25
spec 56 3278 2273
refl 21846
law 21850
subst 21848 21842 3278 21849 21851
+ 1 20394
= 21844 21853
refl 21843
law 21855
subst 21854 233 5 12869 21856
subst 21845 21846 21753 21852 21857
spec 20414 3278 20415
subst 21841 21843 21753 21858 21859
refl 21765
law 21861
subst 21840 21763 21753 21860 21862
subst 21769 21770 21757 21838 21863
spec 20505 21753 20506
subst 21756 21765 21757 21864 21865
subst 21756 21757 21750 21762 21866
* 4902 267
* 4904 15669
= 21869 20503
= 15669 1
* 8397 5
* 4902 17
= 21873 1
+ 233 69
+ 4093 419
= 21876 1
+ 5 69
+ 17 419
= 21879 25
refl 21878
law 21881
subst 21880 69 3278 3298 21882
= 21876 21292
refl 21875
law 21885
subst 21884 233 5 12869 21886
subst 21877 21878 21753 21883 21887
= 20484 20487
spec 4121 17 4122
spec 21889 5 21890
subst 21874 21875 21753 21888 21891
= 15669 3939
refl 267
law 21894
subst 21893 168 8397 8420 21895
subst 21871 21872 21753 21892 21896
refl 21868
law 21898
subst 21870 267 21753 21897 21899
* 1 15669
= 21743 21901
subst 21902 369 4902 4950 21746
subst 21752 21868 21754 21900 21903
subst 21752 21754 21750 21867 21904
subst 21751 21742 21750 21905 21746
* 8397 5692
* 4902 5694
= 21908 1
+ 3278 21267
+ 5692 21910
+ 3280 21361
+ 5694 21912
= 21913 1
+ 3957 21910
+ 5 21915
+ 3274 21912
+ 17 21917
= 21918 25
= 21917 1
+ 3278 21774
+ 3274 21361
+ 3280 21922
= 21923 6410
refl 21921
law 21925
subst 21924 21774 21748 21777 21926
+ 3274 6410
+ 3280 5696
= 21928 21929
+ 12081 8
+ 12081 1
+ 5 21932
= 21931 21933
all 21934
spec 34 3957 2273
spec 21935 3278 21936
spec 21930 21267 21937
subst 21920 21921 21749 21927 21938
refl 21916
law 21940
subst 21919 21915 21749 21939 21941
spec 5698 21910 5703
subst 21914 21916 21750 21942 21943
* 51 5692
* 17 5692
+ 21945 21946
* 51 5694
* 112 5694
+ 21948 21949
= 21950 1
+ 5692 21946
+ 5694 21949
= 21953 5695
= 21949 1
+ 69 21397
* 112 3274
+ 419 21957
= 21958 1
+ 3278 21397
+ 3280 21957
= 21961 6410
= 21957 1
* 3278 112
spec 3283 112 3289
* 419 127
= 21966 4996
refl 21407
law 21968
subst 21967 69 3278 3298 21969
= 1 21966
spec 3305 112 3312
subst 21971 21407 21397 21972 21969
subst 21963 21407 21964 21970 21973
subst 21963 21964 21267 21965 21974
refl 21960
law 21976
subst 21962 21397 21267 21975 21977
+ 1 21957
= 21958 21979
refl 21956
law 21981
subst 21980 69 3278 3298 21982
subst 21959 21960 21910 21978 21983
* 112 25
+ 419 324
= 21985 21986
spec 3999 5 4000
spec 21987 3957 21988
subst 21955 21956 21910 21984 21989
refl 21952
law 21991
subst 21954 21946 21910 21990 21992
+ 1 21949
= 21950 21994
= 21948 1
+ 233 21071
* 51 3274
+ 4093 21998
= 21999 1
+ 5 21071
+ 17 21998
= 22002 25
spec 56 3957 2273
refl 22001
law 22005
subst 22003 21071 3957 22004 22006
+ 1 21998
= 21999 22008
refl 21997
law 22010
subst 22009 233 5 12869 22011
subst 22000 22001 5692 22007 22012
spec 20414 3957 20415
subst 21996 21997 5692 22013 22014
refl 21947
law 22016
subst 21995 21945 5692 22015 22017
subst 21951 21952 21911 21993 22018
spec 21889 5692 21890
subst 21909 21947 21911 22019 22020
subst 21909 21911 21750 21944 22021
* 8397 2161
* 4902 4859
= 22024 20484
= 4859 1
* 4902 5
* 4904 17
= 22028 1
+ 233 148
+ 4093 146
= 22031 1
+ 5 148
+ 17 146
= 22034 25
refl 22033
law 22036
subst 22035 148 3957 20350 22037
+ 1 146
= 22031 22039
refl 22030
law 22041
subst 22040 233 5 12869 22042
subst 22032 22033 5692 22038 22043
spec 20505 5 20506
subst 22029 22030 5692 22044 22045
= 4859 3939
refl 2161
law 22048
subst 22047 369 4902 4950 22049
subst 22026 22027 5692 22046 22050
refl 22023
law 22052
subst 22025 2161 5692 22051 22053
* 1 4859
= 21739 22055
refl 21733
law 22057
subst 22056 168 8397 8420 22058
subst 21741 22023 21907 22054 22059
subst 21741 21907 21750 22022 22060
subst 21741 21750 21742 21906 22061
subst 21741 21742 15904 21747 22062
subst 21740 21733 15904 22063 22058
* 17416 1
= 22065 21615
= 1 21736
= 21736 1
* 583 369
* 22069 15904
* 590 632
* 22071 17416
* 1 17416
= 22072 22073
spec 4054 369 4055
refl 22070
law 22076
subst 22074 22069 15904 22075 22077
= 1 22072
* 22071 1
* 590 642
= 22080 22081
spec 8081 369 8082
spec 22082 15904 22083
subst 22079 22070 21734 22084 22077
subst 22068 22070 21564 22078 22085
refl 21734
law 22087
subst 22067 21734 21564 22086 22088
refl 21565
law 22090
subst 22066 21564 21734 22089 22091
subst 21738 15904 21733 22064 22092
* 4859 1
* 16449 22094
* 21739 4053
= 22095 22096
* 16495 59
* 639 6170
= 22098 22099
all 22100
* 11508 59
* 1376 70
= 22102 22103
all 22104
all 22105
spec 425 168 2273
spec 22106 583 22107
spec 22101 2161 22108
spec 22097 21598 22109
subst 21732 21735 21565 22093 22110
refl 21619
law 22112
subst 21731 21619 21565 22111 22113
refl 21613
law 22115
subst 21730 21565 21619 22114 22116
subst 21618 21621 21604 21728 22117
+ 21610 1
= 21611 22119
refl 21609
law 22121
subst 22120 21563 21566 2273 22122
subst 21612 21613 21604 22118 22123
+ 21591 1
* 17417 22125
+ 21610 21706
= 22126 22127
* 21580 8
+ 21581 21712
= 22129 22130
all 22131
spec 74 15905 2273
spec 22132 21599 22133
spec 22128 1 22134
subst 21607 21609 21604 22124 22135
mp 21605 21606 22136
intro 22137
mp 21597 21601 22138
intro 22139
mp 21589 2273 22140
intro 22141
gen 22142
mp 21569 21578 22143
intro 22144
dne 22145
mp 21562 2273 22146
intro 22147
gen 22148
mp 21465 21553 22149
intro 22150
dne 22151
mp 21462 2273 22152
intro 22153
gen 22154
mp 449 2273 22155
intro 22156
dne 22157
intro 22158
intro 22159
intro 22160
intro 22161
gen 22162
gen 22163
gen 22164
gen 22165
mp 472 21452 22166
intro 22167
* 2503 69
= 22169 1
* 112 83
* 112 69
* 127 22172
= 22173 1
* 112 12786
* 146 148
= 1 22176
spec 21808 70 21809
refl 421
law 22179
subst 22177 421 22175 22178 22180
= 22173 3996
= 22172 1
* 17 148
= 1 22184
= 22184 1
= 22184 70
refl 12786
law 22188
subst 22187 70 3939 3973 22189
subst 22186 21395 21263 21416 22190
subst 22185 12786 21263 22191 22189
* 17 64
= 21778 1
* 1 69
= 21787 59
refl 22195
law 22197
subst 22196 69 3278 3298 22198
* 3939 5
spec 3965 5 3967
* 70 5
= 21799 3939
refl 22202
law 22204
subst 22203 70 3939 3973 22205
= 1 21799
spec 3286 5 3978
subst 22207 22202 22193 22208 22205
subst 22194 22202 22200 22206 22209
subst 22194 22200 22195 22201 22210
subst 22194 22195 21263 22199 22211
= 22172 324
refl 83
law 22214
subst 22213 59 64 12824 22215
subst 22183 22193 21263 22212 22216
subst 22183 21263 12786 22192 22217
refl 22171
law 22219
subst 22182 83 12786 22218 22220
subst 22174 22175 421 22181 22221
spec 20327 59 20328
subst 22170 22171 421 22222 22223
gen 22224
gen 22225
gen 22226
gen 22227
mp 426 22168 22228
intro 22229
spec 408 1 2273
mp 315 22231 2273
* 17 20921
s 22233
= 1403 22234
imp 22235 89
all 22236
imp 22237 89
s 59
* 6 22239
= 22240 412
spec 22236 22239 2273
s 64
* 193 22243
* 1 1
* 1 22245
s 22246
= 22244 22247
subst 5863 5 193 2273 5894
* 6 5
s 22250
* 16137 22251
= 22252 1
+ 22245 22246
+ 22245 22254
+ 22245 22255
+ 1 22256
+ 1 22257
+ 1 22258
+ 51 22259
+ 51 22260
* 193 193
* 193 22262
s 22263
* 6 6
* 6 22265
s 22266
= 1 22267
= 22267 1
+ 22260 51
+ 410 411
+ 410 22271
+ 410 22272
+ 5 22273
+ 5 22274
+ 5 22275
+ 51 22276
+ 22277 51
= 22278 1
+ 22259 51
+ 51 22280
+ 22276 51
+ 51 22282
= 22283 302
= 22282 1
+ 51 22258
+ 1 22286
spec 5035 22258 5037
+ 22258 51
+ 1 22289
+ 22275 51
+ 5 22291
= 22292 8
= 22291 1
+ 51 22257
+ 1 22295
spec 5035 22257 5037
+ 22257 51
+ 1 22298
+ 22274 51
+ 5 22300
= 22301 8
= 22300 1
+ 51 22256
+ 1 22304
spec 5035 22256 5037
+ 22256 51
+ 1 22307
+ 22273 51
+ 5 22309
= 22310 8
= 22309 1
+ 51 22255
+ 22245 22313
+ 410 302
+ 410 1
+ 51 22316
= 22315 22317
+ 20921 8
+ 20921 1
+ 5 22320
= 22319 22321
all 22322
spec 34 22245 2273
spec 22323 51 22324
spec 22318 22255 22325
+ 22255 51
+ 22245 22327
+ 22272 51
+ 410 22329
= 22330 22316
= 22329 1
+ 51 22254
+ 22245 22333
spec 22318 22254 22325
+ 22254 51
+ 22245 22336
+ 22271 51
+ 410 22338
= 22339 22316
= 22338 1
+ 51 22246
+ 22245 22342
spec 22318 22246 22325
+ 22246 51
+ 22245 22345
+ 411 51
+ 410 22347
= 22348 22316
+ 411 1
+ 1 411
= 22350 22351
spec 15 22246 2273
spec 22352 51 22353
refl 22346
law 22355
subst 22349 22345 22342 22354 22356
+ 22271 1
+ 410 22350
= 22358 22359
+ 20921 5
+ 22361 1
= 22362 22319
all 22363
spec 23 22245 2273
spec 22364 22246 22365
spec 22360 51 22366
subst 22341 22346 22343 22357 22367
subst 22341 22343 22333 22344 22368
refl 22337
law 22370
subst 22340 22336 22333 22369 22371
+ 22272 1
+ 410 22358
= 22373 22374
spec 22364 22254 22365
spec 22375 51 22376
subst 22332 22337 22334 22372 22377
subst 22332 22334 22313 22335 22378
refl 22328
law 22380
subst 22331 22327 22313 22379 22381
+ 22273 1
+ 410 22373
= 22383 22384
spec 22364 22255 22365
spec 22385 51 22386
subst 22312 22328 22314 22382 22387
subst 22312 22314 22304 22326 22388
refl 22308
law 22390
subst 22311 22307 22304 22389 22391
+ 22274 1
+ 5 22383
= 22393 22394
spec 22 22256 5047
spec 22395 51 22396
subst 22303 22308 22305 22392 22397
subst 22303 22305 22295 22306 22398
refl 22299
law 22400
subst 22302 22298 22295 22399 22401
+ 22275 1
+ 5 22393
= 22403 22404
spec 22 22257 5047
spec 22405 51 22406
subst 22294 22299 22296 22402 22407
subst 22294 22296 22286 22297 22408
refl 22290
law 22410
subst 22293 22289 22286 22409 22411
+ 22276 1
+ 5 22403
= 22413 22414
spec 22 22258 5047
spec 22415 51 22416
subst 22285 22290 22287 22412 22417
subst 22285 22287 22260 22288 22418
refl 22281
law 22420
subst 22284 22280 22260 22419 22421
+ 22277 1
+ 51 22413
= 22423 22424
spec 7350 22259 7351
spec 22425 51 22426
subst 22279 22281 22261 22422 22427
s 22260
= 1 22278
+ 22260 0
s 22431
+ 22277 0
s 22433
= 22434 193
add0 22260
law 22436
refl 22432
law 22438
subst 22435 22431 22260 22437 22439
addS 22260 0
law 22441
subst 22279 22432 22429 22440 22442
refl 22270
law 22444
subst 22430 22270 22429 22443 22445
= 22267 193
= 22266 1
+ 1 22245
+ 1 22449
+ 51 22450
* 302 22451
+ 5 410
+ 5 22453
+ 51 22454
* 4117 22455
= 22456 1
+ 1 22255
+ 22451 22458
+ 5 22272
+ 22455 22460
= 22461 1
+ 22450 22458
+ 51 22463
+ 22454 22460
+ 51 22465
= 22466 302
= 22465 1
+ 22449 22458
+ 1 22469
+ 22453 22460
+ 5 22471
= 22472 8
= 22471 1
+ 22245 22458
+ 1 22475
+ 410 22460
+ 5 22477
= 22478 8
+ 410 8
+ 5 22316
= 22480 22481
spec 22323 1 22324
spec 22482 22255 22483
refl 22476
law 22485
subst 22479 22475 22257 22484 22486
+ 22453 1
= 22488 22481
spec 22 22245 5047
spec 22489 22458 22490
subst 22474 22476 22258 22487 22491
refl 22470
law 22493
subst 22473 22469 22258 22492 22494
+ 22454 1
+ 5 22488
= 22496 22497
spec 22 22449 5047
spec 22498 22458 22499
subst 22468 22470 22259 22495 22500
refl 22464
law 22502
subst 22467 22463 22259 22501 22503
+ 22455 1
+ 51 22496
= 22505 22506
spec 7350 22450 7351
spec 22507 22458 22508
subst 22462 22464 22260 22504 22509
* 51 22451
* 1 22451
+ 22511 22512
* 51 22455
* 5 22455
+ 22514 22515
= 22516 1
+ 22451 22512
+ 22455 22515
= 22519 22505
= 22515 1
* 1 22450
+ 52 22522
* 5 22454
+ 4010 22524
= 22525 1
+ 1 22522
+ 5 22524
= 22528 8
= 22524 1
* 1 22449
+ 22245 22531
* 5 22453
+ 410 22533
= 22534 22316
* 5 8
+ 410 59
= 22536 22537
spec 73 1 4021
spec 22538 22245 22539
refl 22532
law 22541
subst 22535 22531 22254 22540 22542
spec 22538 22449 22539
subst 22530 22532 22255 22543 22544
refl 22527
law 22546
subst 22529 22522 22255 22545 22547
+ 1 22524
= 22525 22549
refl 22523
law 22551
subst 22550 52 1 4014 22552
subst 22526 22527 22458 22548 22553
spec 4020 22450 4022
subst 22521 22523 22458 22554 22555
refl 22518
law 22557
subst 22520 22512 22458 22556 22558
+ 1 22515
= 22516 22560
= 22514 1
* 51 22450
+ 21068 22563
* 51 22454
+ 21068 22565
= 22566 1
+ 51 22563
+ 51 22565
= 22569 302
= 22565 1
* 51 22449
+ 55 22572
* 51 22453
+ 233 22574
= 22575 1
+ 1 22572
+ 5 22574
= 22578 8
= 22574 1
* 51 22245
+ 55 22581
* 51 410
+ 233 22583
= 22584 1
+ 1 22581
+ 5 22583
= 22587 8
spec 56 22245 2273
refl 22586
law 22590
subst 22588 22581 22245 22589 22591
+ 1 22583
= 22584 22593
refl 22582
law 22595
subst 22594 55 1 13239 22596
subst 22585 22586 22449 22592 22597
spec 12724 1 12725
spec 12723 22245 22599
subst 22580 22582 22449 22598 22600
refl 22577
law 22602
subst 22579 22572 22449 22601 22603
+ 1 22574
= 22575 22605
refl 22573
law 22607
subst 22606 55 1 13239 22608
subst 22576 22577 22450 22604 22609
spec 12723 22449 22599
subst 22571 22573 22450 22610 22611
refl 22568
law 22613
subst 22570 22563 22450 22612 22614
+ 1 22565
= 22566 22616
refl 22564
law 22618
subst 22617 21068 51 21083 22619
subst 22567 22568 22451 22615 22620
spec 21090 22450 21091
subst 22562 22564 22451 22621 22622
refl 22513
law 22624
subst 22561 22511 22451 22623 22625
subst 22517 22518 22459 22559 22626
spec 4121 1 4122
spec 4120 22451 22628
subst 22457 22513 22459 22627 22629
subst 22457 22459 22260 22510 22630
* 302 22262
* 4117 22265
= 22633 4118
= 22265 1
* 302 302
* 4117 4117
= 22637 1
+ 302 22449
spec 7349 22449 21519
* 1 302
+ 21088 22641
* 51 4117
* 5 4117
+ 22643 22644
= 22645 1
+ 302 22641
+ 4117 22644
= 22648 7348
= 22644 1
+ 52 22245
+ 4010 410
+ 1 410
= 22652 22653
refl 22651
law 22655
subst 22654 52 1 4014 22656
spec 4020 1 4022
subst 22650 22651 22449 22657 22658
refl 22647
law 22660
subst 22649 22641 22449 22659 22661
+ 1 22644
= 22645 22663
= 22643 1
+ 21068 233
= 22666 1
+ 51 55
+ 51 233
= 22669 302
refl 22668
law 22671
subst 22670 55 1 13239 22672
+ 1 233
= 22666 22674
refl 21089
law 22676
subst 22675 21068 51 21083 22677
subst 22667 22668 302 22673 22678
spec 21090 1 21091
subst 22665 21089 302 22679 22680
refl 22642
law 22682
subst 22664 21088 302 22681 22683
subst 22646 22647 22639 22662 22684
spec 4120 302 22628
subst 22638 22642 22639 22685 22686
subst 22638 22639 22451 22640 22687
* 302 193
* 4117 6
= 22690 4118
refl 22689
law 22692
subst 22691 193 302 21542 22693
* 1 6
= 22265 22695
refl 22262
law 22697
subst 22696 193 302 21542 22698
subst 22635 22689 22636 22694 22699
subst 22635 22636 22451 22688 22700
refl 22632
law 22702
subst 22634 22262 22451 22701 22703
* 1 22265
= 22266 22705
refl 22263
law 22707
subst 22706 193 302 21542 22708
subst 22448 22632 22452 22704 22709
subst 22448 22452 22260 22631 22710
refl 22264
law 22712
subst 22447 22263 22260 22711 22713
subst 22269 22429 22270 22446 22714
subst 22269 22270 22261 22428 22715
subst 22268 22264 22261 22716 22713
+ 51 302
+ 51 22449
* 22718 22719
+ 51 4117
+ 51 22453
* 22721 22722
= 22723 1
+ 1 22458
+ 51 22725
+ 22719 22726
+ 5 22460
+ 51 22728
+ 22722 22729
= 22730 1
+ 22449 22726
+ 51 22732
+ 22453 22729
+ 51 22734
= 22735 302
= 22734 1
+ 22245 22726
+ 1 22738
+ 410 22729
+ 5 22740
= 22741 8
= 22740 1
+ 22245 22725
+ 51 22744
+ 410 22728
+ 51 22746
= 22747 302
= 22746 1
spec 22482 22458 22483
subst 22749 22476 22258 22487 22750
refl 22745
law 22752
subst 22748 22744 22258 22751 22753
spec 22318 22725 22325
subst 22743 22745 22286 22754 22755
refl 22739
law 22757
subst 22742 22738 22286 22756 22758
spec 22489 22726 22490
subst 22737 22739 22287 22759 22760
subst 22737 22287 22260 22288 22761
refl 22733
law 22763
subst 22736 22732 22260 22762 22764
+ 22722 1
+ 51 22488
= 22766 22767
spec 7350 22449 7351
spec 22768 22726 22769
subst 22731 22733 22261 22765 22770
* 51 22719
* 302 22719
+ 22772 22773
* 51 22722
* 4117 22722
+ 22775 22776
= 22777 1
+ 22719 22773
+ 22722 22776
= 22780 22766
= 22776 1
+ 1 22254
+ 22719 22783
+ 5 22271
+ 22722 22785
= 22786 1
+ 22449 22783
+ 51 22788
+ 22453 22785
+ 51 22790
= 22791 302
= 22790 1
+ 22245 22783
+ 1 22794
+ 410 22785
+ 5 22796
= 22797 8
spec 22482 22254 22483
refl 22795
law 22800
subst 22798 22794 22458 22799 22801
spec 22489 22783 22490
subst 22793 22795 22725 22802 22803
refl 22789
law 22805
subst 22792 22788 22725 22804 22806
spec 22768 22783 22769
subst 22787 22789 22726 22807 22808
* 1 22719
+ 22772 22810
* 5 22722
+ 22775 22812
= 22813 1
+ 22719 22810
+ 22722 22812
= 22816 22766
= 22812 1
+ 52 22531
+ 4010 22533
= 22820 1
+ 1 22531
+ 5 22533
= 22823 8
refl 22822
law 22825
subst 22824 22531 22254 22540 22826
+ 1 22533
= 22820 22828
refl 22819
law 22830
subst 22829 52 1 4014 22831
subst 22821 22822 22783 22827 22832
spec 4020 22449 4022
subst 22818 22819 22783 22833 22834
refl 22815
law 22836
subst 22817 22810 22783 22835 22837
+ 1 22812
= 22813 22839
= 22775 1
+ 21068 22572
+ 21068 22574
= 22843 1
+ 51 22572
+ 51 22574
= 22846 302
refl 22845
law 22848
subst 22847 22572 22449 22601 22849
= 22843 22605
refl 22842
law 22852
subst 22851 21068 51 21083 22853
subst 22844 22845 22719 22850 22854
spec 21090 22449 21091
subst 22841 22842 22719 22855 22856
refl 22811
law 22858
subst 22840 22772 22719 22857 22859
subst 22814 22815 22784 22838 22860
spec 4120 22719 22628
subst 22782 22811 22784 22861 22862
subst 22782 22784 22726 22809 22863
refl 22779
law 22865
subst 22781 22773 22726 22864 22866
+ 1 22776
= 22777 22868
refl 22774
law 22870
subst 22869 22772 22719 22857 22871
subst 22778 22779 22727 22867 22872
* 22721 1
+ 55 4118
= 22874 22875
spec 4121 302 4122
spec 22876 22719 22877
subst 22724 22774 22727 22873 22878
subst 22724 22727 22261 22771 22879
* 193 1
s 22881
* 22718 22882
* 22721 22251
= 22884 22874
= 22251 1
+ 22449 51
+ 22453 51
= 22888 1
+ 51 22245
+ 1 22890
spec 5035 22245 5037
+ 22245 51
+ 1 22893
+ 410 51
+ 5 22895
= 22896 8
= 22316 22653
spec 15 22245 2273
spec 22898 51 22899
refl 22894
law 22901
subst 22897 22893 22890 22900 22902
spec 22489 51 22490
subst 22889 22894 22891 22903 22904
subst 22889 22891 22719 22892 22905
s 22449
= 1 22888
+ 22449 0
s 22909
+ 22453 0
s 22911
= 22912 193
add0 22449
law 22914
refl 22910
law 22916
subst 22913 22909 22449 22915 22917
addS 22449 0
law 22919
subst 22889 22910 22907 22918 22920
refl 22887
law 22922
subst 22908 22887 22907 22921 22923
= 22251 193
= 22250 1
* 302 1
* 4117 5
= 22928 1
+ 55 22245
+ 233 410
= 22931 22653
refl 22930
law 22933
subst 22932 55 1 13239 22934
spec 4120 1 22628
subst 22929 22930 22449 22935 22936
= 22250 64
refl 22881
law 22939
subst 22938 193 302 21542 22940
subst 22926 22927 22449 22937 22941
refl 22882
law 22943
subst 22925 22881 22449 22942 22944
subst 22886 22907 22887 22924 22945
subst 22886 22887 22719 22906 22946
refl 22883
law 22948
subst 22885 22882 22719 22947 22949
* 1 22251
= 22252 22951
s 193
= 16137 1
+ 302 51
+ 4117 51
= 22956 1
+ 51 21523
+ 51 21497
= 22959 302
refl 22958
law 22961
subst 22960 21523 302 21525 22962
spec 7349 51 21519
subst 22957 22958 22718 22963 22964
s 302
= 1 22956
+ 302 0
s 22968
+ 4117 0
s 22970
= 22971 193
add0 302
law 22973
refl 22969
law 22975
subst 22972 22968 302 22974 22976
addS 302 0
law 22978
subst 22957 22969 22966 22977 22979
refl 22955
law 22981
subst 22967 22955 22966 22980 22982
= 16137 193
refl 22953
law 22985
subst 22984 193 302 21542 22986
subst 22954 22966 22955 22983 22987
subst 22954 22955 22718 22965 22988
* 22953 22882
refl 22990
law 22991
subst 22952 22953 22718 22989 22992
subst 22253 22883 22720 22950 22993
subst 22253 22720 22261 22880 22994
subst 22253 22261 22264 22717 22995
subst 22248 193 5 22249 22996
mp 22241 22242 22997
intro 22998
mp 22238 2273 22999
intro 23000
gen 23001
mp 196 22232 23002
intro 23003
dne 23004
intro 23005
gen 23006
mp 418 22230 23007
intro 23008
spec 5989 1 5990
mp 315 23010 2273
mp 5987 23011 8885
intro 23012
mp 192 8897 23013
intro 23014
gen 23015
mp 409 23009 23016
intro 23017
imp 396 89
all 23019
= 17799 17
imp 23021 89
all 23022
imp 23023 89
imp 23024 89
imp 687 23025
imp 23026 89
imp 23027 89
all 23028
imp 23029 89
* 193 5
spec 386 23031 2273
spec 23030 17 23032
imp 695 89
all 23034
imp 23035 89
spec 23034 1 2273
imp 17806 695
* 452 1
+ 23039 5
= 23040 583
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
imp 15634 23045
imp 23046 89
imp 23047 15643
all 23048
= 389 590
imp 23050 89
all 23051
imp 23052 89
imp 23053 89
imp 257 23054
imp 23055 89
= 590 259
imp 23057 89
all 23058
imp 23059 89
imp 23060 89
imp 257 23061
imp 23062 89
imp 23056 23063
all 23064
all 23065
spec 400 112 2273
spec 23066 17 23067
spec 23049 5 23068
spec 23038 1 23069
mp 396 23070 2273
mp 266 23037 23071
intro 23072
mp 23036 2273 23073
intro 23074
gen 23075
mp 23020 23033 23076
intro 23077
dne 23078
gen 23079
gen 23080
gen 23081
mp 407 23018 23082
intro 23083
mp 395 2273 17945
intro 23085
dne 23086
mp 257 2273 23087
mp 393 2273 2273
intro 23089
intro 23090
mp 395 2273 23091
intro 23092
dne 23093
spec 535 1 2273
= 1 17958
subst 23096 389 127 2273 17966
subst 8452 389 259 17967 23097
mp 260 23095 23098
intro 23099
mp 537 2273 23100
intro 23101
gen 23102
mp 392 23094 23103
intro 23104
dne 23105
mp 263 23088 23106
intro 23107
intro 23108
gen 23109
gen 23110
gen 23111
gen 23112
mp 401 23084 23113
intro 23114
= 375 168
imp 23116 89
all 23117
imp 23118 89
imp 23119 89
imp 373 23120
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 385 23125
all 23126
= 7 168
imp 23128 89
all 23129
imp 23130 89
+ 1403 5
= 23132 0
imp 23133 89
all 23134
imp 23135 89
imp 23136 89
imp 23131 23137
imp 23138 89
imp 23139 89
all 23140
imp 23141 89
ind 385
+ 58 0
= 23144 0
imp 23145 89
all 23146
imp 23147 89
imp 23148 89
imp 306 23149
imp 23150 89
spec 23140 0 2273
mp 306 2273 21467
* 193 0
+ 23154 0
= 23155 0
spec 23146 0 2273
* 6 0
+ 23158 0
= 23159 1
mul0 193
law 23161
add0 23154
law 23163
subst 23160 23154 0 23162 23164
mp 23156 23157 23165
intro 23166
mp 23148 23153 23167
intro 23168
mp 23151 23152 23169
intro 23170
mp 23142 23143 23171
+ 642 5
= 23173 369
imp 23174 89
all 23175
imp 23176 89
imp 23177 89
imp 9998 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
mp 379 2273 2273
intro 23184
intro 23185
mp 381 2273 23186
intro 23187
dne 23188
+ 10905 5
= 23190 632
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
imp 20681 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
= 6 369
imp 23201 89
= 9432 632
imp 23203 89
all 23204
imp 23205 89
+ 642 168
= 23207 369
imp 23208 89
all 23209
imp 23210 89
imp 23211 89
imp 23206 23212
imp 23213 89
spec 23198 6 2273
imp 21496 89
imp 23216 9502
imp 14691 23217
spec 210 6 2273
spec 23218 369 23219
mp 17152 23220 2273
mp 23202 23221 2273
mp 23206 2273 23222
+ 374 6
= 23224 168
spec 23209 1 2273
+ 639 168
= 23227 1
s 375
s 17988
= 23230 193
refl 23229
law 23232
subst 23231 375 17 2273 23233
addS 374 5
law 23235
subst 23228 23229 168 23234 23236
mp 23225 23226 23237
intro 23238
mp 23211 23223 23239
intro 23240
mp 23214 23215 23241
intro 23242
mp 23200 2273 23243
intro 23244
+ 642 0
= 23246 369
imp 23247 89
all 23248
imp 23249 89
imp 23250 89
imp 10768 23251
imp 23252 89
spec 23198 0 2273
spec 306 112 2273
mp 10768 2273 23255
* 369 193
+ 23257 0
= 23258 168
spec 23248 193 2273
+ 18391 0
= 23261 1
+ 374 369
= 18236 1
+ 64 1
+ 64 168
= 23265 23266
= 1 632
= 1 168
refl 6
law 23270
subst 23269 6 369 2273 23271
refl 369
law 23273
subst 23268 369 6 23272 23274
+ 58 6
refl 23276
law 23277
subst 23267 6 369 23275 23278
subst 23264 23224 168 23237 23279
mulS 369 1
law 23281
add0 23257
law 23283
subst 23262 23257 23263 23282 23284
subst 23262 23263 168 23280 23285
mp 23259 23260 23286
intro 23287
mp 23250 23256 23288
intro 23289
mp 23253 23254 23290
intro 23291
mp 23200 2273 23292
intro 23293
mp 23202 23245 23294
intro 23295
dne 23296
mp 23200 2273 23297
intro 23298
gen 23299
mp 378 23189 23300
intro 23301
dne 23302
intro 23303
mp 381 2273 18127
intro 23305
dne 23306
mp 373 23304 23307
mp 23183 2273 23308
intro 23309
gen 23310
mp 384 2273 23311
intro 23312
dne 23313
intro 23314
gen 23315
mp 23127 23172 23316
gen 23317
mp 387 23115 23318
intro 23319
imp 9507 354
imp 315 23321
all 23322
imp 23323 358
imp 23324 89
imp 23325 89
imp 315 23326
imp 23327 89
imp 23328 89
all 23329
imp 23330 89
imp 366 23331
all 23332
imp 8818 354
imp 315 23334
all 23335
imp 23336 200
imp 23337 89
imp 23338 89
imp 315 23339
imp 23340 89
imp 23341 89
all 23342
imp 23343 89
ind 366
= 59 168
imp 23346 89
all 23347
imp 23348 89
imp 8818 23349
imp 315 23350
all 23351
imp 102 89
imp 23352 23353
imp 23354 89
imp 23355 89
imp 306 23356
imp 23357 89
spec 23342 193 2273
= 302 0
imp 23360 89
all 23361
imp 23362 89
spec 181 0 2273
imp 108 315
imp 311 23365
all 23366
spec 125 51 2273
spec 23367 1 23368
spec 23366 0 23369
mp 315 23370 2273
mp 8818 23371 2273
mp 23363 23364 23372
intro 23373
dne 23374
intro 23375
intro 23376
gen 23377
mp 23352 2273 23378
mp 102 23379 17781
intro 23380
mp 23355 23153 23381
intro 23382
mp 23358 23359 23383
intro 23384
mp 23344 23345 23385
= 8 632
imp 23387 89
all 23388
imp 23389 89
imp 23390 354
imp 315 23391
all 23392
imp 706 89
imp 23393 23394
imp 23395 89
imp 23396 89
imp 315 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
* 5 168
= 302 23403
imp 23404 89
all 23405
imp 23406 89
= 59 4833
imp 23408 89
all 23409
imp 23410 89
imp 9507 23411
imp 315 23412
all 23413
= 113 23403
imp 23415 89
all 23416
imp 23417 89
imp 23418 89
imp 23414 23419
imp 23420 89
imp 23421 89
imp 23407 23422
imp 23423 89
spec 23400 22695 2273
= 302 168
imp 23426 89
all 23427
imp 23428 89
spec 322 1 2273
spec 321 6 23430
mp 315 23431 2273
spec 306 5 2273
mp 23429 23432 23433
mp 23407 2273 23434
imp 23269 89
= 70 112
imp 23437 89
all 23438
imp 23439 89
= 70 148
imp 23441 89
all 23442
imp 23443 89
imp 23440 23444
spec 335 1 2273
spec 334 5 23446
spec 23445 168 23447
imp 434 487
imp 315 23449
spec 23450 1 2273
mp 315 23451 2273
spec 337 17 20803
spec 209 168 18479
mp 9507 23454 2273
mp 23436 23455 2273
mp 373 23453 23456
mp 350 23452 23457
mp 354 23448 23458
mp 23411 2273 23459
intro 23460
= 64 23403
spec 23409 5 2273
= 3939 4833
subst 8318 1 168 2273 8391
= 374 8316
spec 66 168 2273
spec 23466 5 23467
subst 23464 168 1 23465 23468
mp 23462 23463 23469
intro 23470
mp 23411 2273 23471
intro 23472
mp 23436 23461 23473
intro 23474
dne 23475
intro 23476
intro 23477
gen 23478
mp 23414 2273 23479
= 8 23403
imp 23481 89
all 23482
imp 23483 89
spec 16945 1 16946
spec 18634 22695 23485
mp 121 23486 2273
spec 345 1 2273
spec 344 6 23488
mp 23429 23489 23433
mp 23484 23487 23490
mp 23418 23480 23491
intro 23492
mp 23421 23435 23493
intro 23494
mp 23424 23425 23495
intro 23496
intro 23497
mp 121 2273 2273
intro 23499
intro 23500
mp 359 2273 23501
intro 23502
dne 23503
mp 121 23498 23504
intro 23505
mp 357 2273 2273
intro 23507
intro 23508
mp 359 2273 23509
intro 23510
dne 23511
mp 357 23506 23512
intro 23513
mp 360 2273 2273
intro 23515
intro 23516
mp 362 2273 23517
intro 23518
dne 23519
mp 360 23514 23520
intro 23521
mp 362 2273 17113
intro 23523
dne 23524
mp 315 23522 23525
intro 23526
mp 363 23527 2273
mp 23402 2273 23528
intro 23529
gen 23530
mp 365 2273 23531
intro 23532
dne 23533
intro 23534
gen 23535
mp 23333 23386 23536
gen 23537
mp 368 23320 23538
intro 23539
+ 4907 1
= 23541 69
imp 23542 89
all 23543
imp 23544 89
= 25 4907
imp 23546 89
all 23547
imp 23548 89
= 113 4909
imp 23550 89
all 23551
imp 23552 89
+ 4909 1
= 23554 5
imp 23555 89
all 23556
imp 23557 89
imp 23558 121
imp 23553 23559
spec 18635 4010 18636
spec 23560 59 23561
= 5 4010
spec 18486 4010 18487
= 1 4907
refl 4010
law 23566
subst 23565 4010 5 5723 23567
mp 23563 23564 23568
mp 23549 23562 23569
= 23554 148
imp 23571 89
all 23572
imp 23573 89
imp 315 23574
imp 9738 23575
= 147 3306
imp 23577 89
all 23578
imp 23579 89
imp 108 23580
imp 9794 23581
all 23582
= 2228 112
imp 23584 89
all 23585
imp 23586 89
+ 3340 1
= 23588 148
imp 23589 89
all 23590
imp 23591 89
imp 108 23592
imp 23587 23593
all 23594
all 23595
spec 157 5 2273
spec 23596 5 23597
spec 23583 51 23598
spec 23576 1 23599
mp 10135 23600 17146
mp 315 23601 2273
mp 23545 23570 23602
intro 23603
gen 23604
gen 23605
mp 346 23540 23606
intro 23607
+ 8402 1
= 23609 21497
imp 23610 89
all 23611
imp 23612 89
= 11648 18
imp 23614 89
all 23615
imp 23616 89
imp 23617 18632
all 23618
spec 166 5 2273
spec 23619 1 23620
spec 164 51 23621
= 169 21497
imp 23623 89
all 23624
imp 23625 89
= 23609 168
imp 23627 89
all 23628
imp 23629 89
+ 4926 1
= 23631 369
imp 23632 89
all 23633
imp 23634 89
= 23631 5
imp 23636 89
all 23637
imp 23638 89
imp 14691 23639
imp 23635 23640
+ 4931 1
= 23642 17
imp 23643 89
all 23644
imp 23645 89
= 23642 5
imp 23647 89
all 23648
imp 23649 89
imp 108 23650
imp 23646 23651
all 23652
spec 125 21497 2273
spec 23653 6 23654
spec 23641 21523 23655
= 21497 6
imp 21500 23639
spec 110 21497 2273
spec 23658 6 23659
subst 23269 6 4117 21512 23271
subst 21500 4117 6 23661 21498
mp 23657 23660 23662
mp 23630 23656 23663
= 7 21497
imp 23665 89
all 23666
imp 23667 89
= 736 168
imp 23669 89
all 23670
imp 23671 89
imp 186 14691
imp 23672 23673
spec 14696 193 14697
spec 23674 21523 23675
mp 173 23676 2273
= 193 21523
imp 21522 186
spec 110 193 2273
spec 23679 21523 23680
subst 21526 21523 302 21525 21540
subst 21522 302 21523 23682 21542
mp 23678 23681 23683
mp 23668 23677 23684
mp 23626 23664 23685
mp 23613 23622 23686
intro 23687
gen 23688
gen 23689
mp 339 23608 23690
intro 23691
= 3996 419
imp 23693 89
all 23694
imp 23695 89
* 112 64
= 23697 69
spec 23694 64 2273
= 3320 1
* 324 5
= 3339 3939
refl 23701
law 23703
subst 23702 324 17 2273 23704
= 1 3339
spec 12568 1 12569
spec 3309 5 23707
subst 23706 23701 23697 23708 23704
subst 23700 23701 69 23705 23709
mp 23698 23699 23710
intro 23711
mp 23696 2273 23712
intro 23713
gen 23714
mp 327 2273 23715
intro 23716
dne 23717
intro 23718
gen 23719
gen 23720
gen 23721
mp 336 23692 23722
intro 23723
+ 21068 1
= 23725 69
imp 23726 89
all 23727
imp 23728 89
= 302 21068
imp 23730 89
all 23731
imp 23732 89
= 23725 5
imp 23734 89
all 23735
imp 23736 89
imp 23737 315
imp 23733 23738
spec 23367 21068 23368
spec 23739 59 23740
= 51 21068
= 51 1
imp 23743 315
spec 110 51 2273
spec 23744 21068 23745
= 1 21068
refl 21068
law 23748
subst 23747 21068 51 21083 23749
mp 23742 23746 23750
mp 23733 23741 23751
= 23725 148
imp 23753 89
all 23754
imp 23755 89
imp 315 23756
imp 564 23757
= 18692 3306
imp 23759 89
all 23760
imp 23761 89
imp 108 23762
imp 430 23763
all 23764
spec 18707 5 18708
spec 23765 51 23766
spec 23758 1 23767
mp 311 23768 2273
mp 315 23769 2273
mp 23729 23752 23770
intro 23771
intro 23772
gen 23773
gen 23774
mp 323 23724 23775
intro 23776
imp 97 306
spec 175 0 2273
spec 23778 1 23779
mp 97 23780 8849
gen 23781
mp 307 23777 23782
intro 23783
= 51 240
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
imp 238 23789
imp 23790 89
= 51 259
imp 23792 89
all 23793
imp 23794 89
imp 23795 89
imp 257 23796
imp 23797 89
= 51 278
imp 23799 89
all 23800
imp 23801 89
imp 23802 89
imp 276 23803
imp 23804 89
imp 23798 23805
imp 251 23806
all 23807
all 23808
imp 23791 89
imp 23809 23810
imp 23811 89
imp 23812 89
imp 23791 23813
imp 23814 89
imp 23815 89
all 23816
imp 23817 89
spec 299 51 2273
s 21068
= 232 23820
imp 23821 89
all 23822
imp 23823 89
* 1 23820
+ 23825 51
= 51 23826
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
imp 23824 23831
imp 23832 89
* 168 51
s 23834
= 7 23835
imp 23836 89
all 23837
imp 23838 89
* 1 23835
+ 23840 5
= 51 23841
imp 23842 89
all 23843
imp 23844 89
imp 23845 89
imp 23839 23846
imp 23847 89
* 270 51
s 23849
= 269 23850
imp 23851 89
all 23852
imp 23853 89
* 1 23850
+ 23855 267
= 51 23856
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 23854 23861
imp 23862 89
imp 23848 23863
imp 251 23864
all 23865
all 23866
imp 23833 89
imp 23867 23868
imp 23869 89
imp 23870 89
imp 23833 23871
imp 23872 89
spec 23816 51 2273
+ 231 0
= 23875 23820
spec 23822 0 2273
= 23875 1
+ 51 51
= 1 23820
= 23820 1
= 1 23879
= 23879 1
+ 51 0
s 23884
= 23885 193
refl 23885
law 23887
subst 23886 23884 51 10006 23888
addS 51 0
law 23890
subst 23883 23885 231 23889 23891
refl 23879
law 23893
subst 23882 23879 231 23892 23894
= 23820 193
refl 23820
law 23897
subst 23896 21068 51 21083 23898
subst 23881 231 23879 23895 23899
subst 23880 23820 23879 23900 23898
+ 23879 0
add0 23879
law 23903
= 23875 21528
refl 23875
law 23906
subst 23905 231 23879 23895 23907
subst 23878 23902 23879 23904 23908
subst 23878 23879 23820 23901 23909
mp 23876 23877 23910
intro 23911
mp 23824 2273 23912
* 0 23820
+ 23914 51
= 51 23915
spec 23828 0 2273
= 1 23915
= 23915 1
+ 0 51
spec 3 51 2273
= 23915 21523
= 23914 1
* 0 23879
spec 49 23879 2273
= 23914 48
refl 23914
law 23927
subst 23926 23820 23879 23900 23928
subst 23923 23924 0 23925 23929
refl 23915
law 23931
subst 23922 23914 0 23930 23932
subst 23919 23920 51 23921 23933
subst 23918 23915 51 23934 23932
mp 23916 23917 23935
intro 23936
mp 23830 23913 23937
intro 23938
mp 23833 2273 23939
mp 23867 2273 17195
mp 23833 23941 23939
intro 23942
mp 23870 23940 23943
intro 23944
mp 23873 23874 23945
intro 23946
mp 23818 23819 23947
intro 23948
mp 301 23784 23949
intro 23950
imp 117 89
= 221 220
* 112 193
= 220 23954
imp 23955 9547
imp 1770 23956
= 23954 221
= 112 5
imp 23958 23959
imp 18632 23960
all 23961
spec 226 5 2273
spec 23962 17 23963
spec 23957 1 23964
imp 23394 434
spec 206 17 2273
spec 23966 5 23967
mp 23952 23968 2273
mp 446 23965 23969
* 112 6
= 1 23971
refl 220
law 23973
subst 23972 220 221 2273 23974
mp 23953 23970 23975
subst 5863 5 17 23976 5894
mp 37 2273 23977
intro 23978
= 23954 220
imp 23980 9545
imp 132 23981
* 127 193
= 23983 221
= 127 5
imp 23984 23985
imp 16942 23986
all 23987
spec 226 17 2273
spec 23988 5 23989
spec 23982 1 23990
mp 117 23991 2273
mp 222 23992 2273
mp 37 2273 23993
intro 23994
mp 23952 23979 23995
intro 23996
dne 23997
intro 23998
gen 23999
gen 24000
gen 24001
mp 230 23951 24002
intro 24003
= 22695 0
= 127 128
= 1 4936
refl 4934
law 24008
subst 24007 4934 112 4940 24009
subst 24006 0 1 8885 24010
subst 10439 113 17 2273 24011
intro 24012
= 23265 0
= 12814 0
imp 24015 191
spec 218 64 2273
spec 24016 1 24017
+ 3278 5
= 24019 1
= 1 23403
mulS 1 5
law 24022
refl 22695
law 24024
subst 24021 22695 23265 24023 24025
subst 24020 22695 0 2273 24026
mp 24014 24018 24027
mp 191 24013 24028
intro 24029
+ 23971 22695
+ 23971 0
= 24031 24032
+ 1 23403
= 24034 21528
= 23403 0
imp 24035 24036
+ 1 4833
= 24038 13
= 4833 5
imp 24039 24040
all 24041
spec 46 22695 2273
spec 24042 0 24043
spec 24037 23971 24044
* 127 168
+ 24046 23403
= 24047 1
* 113 6
* 4079 168
= 24050 1
* 17 6
* 112 168
= 24053 1
+ 24046 0
= 1 24055
add0 23971
law 24057
refl 24032
law 24059
subst 24056 24032 23971 24058 24060
= 1 24046
refl 23971
law 24063
subst 24062 23971 24052 2273 24064
subst 24054 23971 24032 24061 24065
= 24050 2162
refl 24049
law 24068
subst 24067 113 17 2273 24069
subst 24051 24052 24032 24066 24070
+ 3957 112
+ 64 24072
+ 1 24073
= 1 24050
* 4965 4117
* 4968 8397
= 24077 1
+ 1 64
+ 24079 24072
+ 21753 1
+ 5 12814
= 24081 24082
spec 22 64 5047
spec 24083 24072 24084
* 1 4117
* 112 4117
+ 24086 24087
* 5 8397
* 127 8397
+ 24089 24090
= 24091 1
+ 24079 24087
+ 21753 24090
= 24094 24081
= 24090 1
+ 112 3957
spec 4928 3957 4929
+ 4909 148
* 127 51
+ 24100 146
= 24101 1
+ 112 148
+ 127 146
= 24104 128
refl 24103
law 24106
subst 24105 148 3957 20350 24107
= 24101 22039
spec 53 112 2273
refl 24099
law 24111
subst 24109 4909 112 24110 24112
subst 24102 24103 24097 24108 24113
* 127 302
+ 24100 3996
= 24115 24116
spec 21830 51 21831
spec 24117 5 24118
subst 24096 24099 24097 24114 24119
subst 24096 24097 24072 24098 24120
refl 24093
law 24122
subst 24095 24087 24072 24121 24123
+ 1 24090
= 24091 24125
= 24089 1
+ 52 64
+ 4010 3278
+ 1 3278
= 24129 24130
refl 24128
law 24132
subst 24131 52 1 4014 24133
spec 4020 5 4022
subst 24127 24128 24079 24134 24135
refl 24088
law 24137
subst 24126 24086 24079 24136 24138
subst 24092 24093 24080 24124 24139
spec 5005 4117 5007
subst 24078 24088 24080 24140 24141
subst 24078 24080 24074 24085 24142
* 4965 6
* 4968 168
= 24145 5003
refl 24144
law 24147
subst 24146 6 4117 21512 24148
subst 24067 113 4965 5071 24069
subst 24051 24144 24076 24149 24150
subst 24051 24076 24074 24143 24151
subst 24075 24049 24074 24152 24069
+ 24072 24079
+ 3274 127
+ 24155 21753
= 24156 1
+ 64 112
+ 1 24158
+ 3957 24159
+ 3278 127
+ 5 24161
+ 3274 24162
= 24163 1
+ 3957 24158
+ 1 24165
+ 3274 24161
+ 5 24167
= 24168 8
+ 3274 12814
+ 3278 5696
= 24170 24171
spec 21935 64 21936
spec 24172 112 24173
refl 24166
law 24175
subst 24169 24165 24073 24174 24176
spec 21935 1 21936
spec 20955 24158 24178
subst 24164 24166 24074 24177 24179
+ 112 24079
+ 3957 24181
+ 127 21753
+ 3274 24183
= 24184 5696
= 24183 1
+ 112 64
+ 1 24187
+ 127 3278
+ 5 24189
= 24190 8
spec 4928 64 4929
refl 24188
law 24193
subst 24191 24187 24158 24192 24194
spec 4979 64 19516
subst 24186 24188 24159 24195 24196
refl 24182
law 24198
subst 24185 24181 24159 24197 24199
+ 24155 1
+ 3274 128
= 24201 24202
+ 12081 5
+ 24204 1
= 24205 21931
all 24206
spec 23 3957 2273
spec 24207 112 24208
spec 24203 24079 24209
subst 24157 24182 24160 24200 24210
subst 24157 24160 24074 24180 24211
+ 24072 22695
+ 24155 23403
= 24214 24201
= 23403 1
= 23403 59
subst 24217 6 4117 21512 24025
subst 24216 24086 24079 24136 24218
refl 24213
law 24220
subst 24215 22695 24079 24219 24221
= 24047 24034
= 24046 1
= 24046 3996
subst 24225 6 4117 21512 24064
subst 24224 24087 24072 24121 24226
refl 24031
law 24228
subst 24223 23971 24072 24227 24229
subst 24048 24213 24154 24222 24230
subst 24048 24154 24074 24212 24231
subst 24048 24074 24049 24153 24232
subst 24048 24049 24032 24071 24233
mp 24033 24045 24234
mp 24005 24030 24235
mp 9545 2273 24236
intro 24237
gen 24238
mp 116 2273 24239
intro 24240
dne 24241
intro 24242
intro 24243
gen 24244
gen 24245
gen 24246
mp 227 24004 24247
intro 24248
+ 5 193
= 24250 0
= 193 0
imp 24251 24252
imp 217 24253
all 24254
= 21528 0
imp 24256 890
ind 217
mp 24257 24258 15497
= 9 0
nz 8
law 24261
s 18
= 24263 1
+ 17 6
= 1 24265
addS 5 1
law 24267
refl 24250
law 24269
subst 24266 24250 9 24268 24270
subst 24264 24250 0 2273 24271
mp 24260 24262 24272
intro 24273
dne 24274
intro 24275
intro 24276
gen 24277
mp 24255 24259 24278
gen 24279
mp 219 24249 24280
intro 24281
spec 16118 1 16119
mp 108 24283 2273
mp 187 24284 2273
mp 186 15503 24285
mp 204 24286 2273
mp 10130 15499 24287
intro 24288
dne 24289
intro 24290
intro 24291
gen 24292
gen 24293
mp 215 24282 24294
intro 24295
spec 1763 1 2273
= 9564 1
= 1 133
refl 135
law 24300
subst 24299 135 17 2273 24301
subst 5791 17 135 24302 5859
= 9564 128
+ 112 193
+ 127 6
= 1 24306
= 24306 1
+ 112 302
+ 127 4117
= 24310 1
+ 51 113
+ 51 4079
= 24313 302
refl 24312
law 24315
subst 24314 113 4965 5071 24316
+ 127 302
+ 51 128
= 24318 24319
spec 19508 51 19509
spec 24320 1 24321
subst 24311 24312 4966 24317 24322
= 24306 128
refl 24305
law 24325
subst 24324 193 302 21542 24326
subst 24308 24309 4966 24323 24327
subst 24307 24305 4966 24328 24326
+ 4902 1
+ 4904 5
= 24331 1
+ 4904 1
= 24333 24319
spec 7350 112 7351
spec 24334 1 24335
subst 24332 24312 4966 24317 24336
= 9564 13
refl 736
law 24339
subst 24338 369 4902 4950 24340
subst 24298 24330 4966 24337 24341
subst 24298 4966 24305 24329 24342
subst 24304 193 5 22249 24343
subst 24298 135 17 24303 24344
mp 1728 24297 24345
intro 24346
mp 1765 2273 24347
intro 24348
gen 24349
mp 196 8898 24350
intro 24351
dne 24352
mp 1731 2273 24353
intro 24354
= 112 113
= 1 4934
refl 8406
law 24358
subst 24357 8406 17 8410 24359
subst 24356 0 1 8885 24360
subst 9549 25 5 2273 24361
mp 37 2273 24362
intro 24363
dne 24364
mp 1731 2273 24365
intro 24366
mp 192 24355 24367
intro 24368
dne 24369
mp 1731 2273 24370
intro 24371
gen 24372
mp 107 2273 24373
intro 24374
dne 24375
intro 24376
intro 24377
gen 24378
gen 24379
mp 211 24296 24380
intro 24381
imp 1314 9441
all 24383
imp 206 24384
all 24385
imp 97 89
imp 24387 8818
all 24388
ind 206
mp 97 2273 8849
intro 24391
dne 24392
intro 24393
gen 24394
mp 24389 24390 24395
spec 175 1 2273
spec 174 17 24397
spec 23966 1 2273
= 633 6
imp 24400 89
all 24401
imp 24402 89
imp 706 24403
spec 175 17 2273
spec 24404 1 24405
mp 121 24406 2273
subst 9554 193 5 22249 24407
mp 1731 2273 24408
intro 24409
mp 358 24399 24410
mp 350 24398 24411
subst 23390 193 5 22249 24412
mp 8706 2273 24413
intro 24414
gen 24415
mp 196 8898 24416
intro 24417
dne 24418
mp 9441 2273 24419
intro 24420
spec 97 6 2273
subst 9507 0 1 8885 24422
mp 9441 2273 24423
intro 24424
mp 192 24421 24425
intro 24426
dne 24427
intro 24428
gen 24429
intro 24430
gen 24431
mp 24386 24396 24432
mp 207 24382 24433
intro 24434
imp 24252 89
= 6 193
imp 24437 89
all 24438
imp 24439 89
imp 24436 24440
imp 198 24441
all 24442
imp 890 89
= 0 193
imp 24445 89
all 24446
imp 24447 89
imp 24444 24448
ind 198
mp 890 2273 8852
intro 24451
dne 24452
intro 24453
mp 24449 24450 24454
= 193 193
spec 24438 1 2273
refl 193
law 24458
mp 24456 24457 24459
intro 24460
intro 24461
intro 24462
gen 24463
mp 24443 24455 24464
mp 199 24435 24465
intro 24466
spec 110 1 2273
spec 109 5 24468
subst 5863 5 1 2273 5894
mp 8318 24469 24470
mp 204 15504 24471
mp 10130 15499 24472
intro 24473
intro 24474
gen 24475
gen 24476
mp 190 24467 24477
intro 24478
nz 1
law 24480
= 24250 10163
+ 1 6
= 24483 21528
= 6 0
imp 24484 24485
+ 1 168
= 24487 13
= 168 5
imp 24488 24489
all 24490
spec 46 193 2273
spec 24491 0 24492
spec 24486 5 24493
= 24265 1
= 1 8406
refl 10163
law 24497
subst 24496 10163 5 10395 24498
subst 21481 5 10163 24499 2273
+ 17 4117
= 24501 1
+ 17 302
= 24503 21490
spec 19353 51 19354
spec 24504 1 24505
subst 24502 5034 21478 21488 24506
= 24265 25
subst 24508 193 302 21542 24270
subst 24495 5033 21478 24507 24509
subst 24495 21478 7 21517 24510
subst 24495 7 10163 24500 24511
mp 24482 24494 24512
mp 24252 24481 24513
mp 89 2273 24514
intro 24515
gen 24516
mp 179 2273 24517
intro 24518
dne 24519
intro 24520
gen 24521
mp 182 24479 24522
intro 24523
spec 23670 1 2273
+ 369 5
= 24526 193
= 1 135
refl 25
law 24529
subst 24528 25 5 2273 24530
subst 5863 5 25 24531 5894
= 24526 1
+ 51 42
s 25
s 135
= 1 24536
= 24536 1
+ 42 51
+ 5 112
+ 24540 51
= 24541 1
+ 1 8397
spec 5035 17 5037
+ 1 8402
+ 5 4926
= 24546 8
refl 24545
law 24548
subst 24547 8402 8397 8403 24549
+ 24540 1
= 24551 19351
spec 22 17 5047
spec 24552 51 24553
subst 24542 24545 24543 24550 24554
subst 24542 24543 24534 24544 24555
s 42
= 1 24541
+ 42 0
s 24559
+ 24540 0
s 24561
= 24562 193
add0 42
law 24564
refl 24560
law 24566
subst 24563 24559 42 24565 24567
addS 42 0
law 24569
subst 24542 24560 24557 24568 24570
refl 24539
law 24572
subst 24558 24539 24557 24571 24573
= 24536 193
spec 5758 1 5759
refl 24535
law 24577
subst 24575 25 42 24576 24578
subst 24538 24557 24539 24574 24579
subst 24538 24539 24534 24556 24580
subst 24537 24535 24534 24581 24578
+ 4902 5
= 24583 1
+ 51 135
= 24585 302
refl 21490
law 24587
subst 24586 25 42 24576 24588
= 24330 24312
spec 7350 17 7351
spec 24590 1 24591
subst 24584 21490 24534 24589 24592
= 24526 13
refl 169
law 24595
subst 24594 168 8397 8420 24596
subst 24533 21489 24534 24593 24597
subst 24533 24534 24535 24582 24598
subst 24527 25 5 24532 24599
mp 170 24525 24600
intro 24601
mp 23672 2273 24602
intro 24603
gen 24604
mp 107 2273 24605
intro 24606
dne 24607
intro 24608
gen 24609
gen 24610
mp 176 24524 24611
intro 24612
spec 130 1 2273
+ 113 5
= 24615 18
= 11648 113
= 4079 112
imp 24617 24618
= 16657 8
= 16656 5
imp 24620 24621
all 24622
spec 40 113 2273
spec 24623 17 24624
spec 24619 5 24625
+ 4079 17
= 24627 1
+ 1 24540
+ 133 5
= 1 24630
= 24630 1
+ 17 127
+ 24633 5
= 24634 1
+ 5 4965
spec 32 112 19369
+ 17 4079
= 24638 25
refl 19351
law 24640
subst 24639 113 4965 5071 24641
+ 24633 1
+ 17 128
= 24643 24644
spec 5701 112 5702
spec 24645 1 24646
subst 24635 19351 24636 24642 24647
subst 24635 24636 24629 24637 24648
= 24630 13
spec 4928 5 4929
refl 159
law 24652
subst 24650 135 24540 24651 24653
subst 24632 24551 24629 24649 24654
subst 24631 159 24629 24655 24653
+ 4965 5
+ 4968 17
= 24658 1
+ 1 135
+ 5 133
= 24661 8
refl 24660
law 24663
subst 24662 135 24540 24651 24664
spec 5046 5 5048
subst 24659 24660 24629 24665 24666
= 24627 42
refl 24615
law 24669
subst 24668 113 4965 5071 24670
subst 24628 24657 24629 24667 24671
subst 24628 24629 159 24656 24672
subst 24628 159 18 2273 24673
mp 24616 24626 24674
mp 114 24614 24675
intro 24676
mp 132 2273 24677
intro 24678
gen 24679
mp 162 2273 24680
intro 24681
dne 24682
intro 24683
gen 24684
gen 24685
gen 24686
mp 167 24613 24687
intro 24688
+ 3324 1
= 24690 146
imp 24691 89
all 24692
imp 24693 89
+ 12573 1
= 24695 3324
imp 24696 89
all 24697
imp 24698 89
+ 3957 3996
+ 3324 24700
= 24701 146
spec 24697 24700 2273
+ 3274 64
+ 12573 24704
= 24705 3295
= 1 18951
refl 546
law 24708
subst 24707 546 127 2273 24709
subst 4863 127 546 24710 4889
* 18951 5
+ 3274 24712
+ 12573 24713
* 18951 1
= 24714 24715
subst 4864 113 17 2273 4886
subst 5791 17 113 24717 5859
= 24714 1
+ 3957 12081
+ 3293 24720
+ 64 24721
* 546 113
* 18951 4079
= 1 24724
= 24724 1
+ 5 435
* 24727 4965
+ 17 583
* 24729 4968
= 24730 1
+ 64 3957
+ 3293 12081
+ 24732 24733
+ 3278 3274
+ 8091 12097
+ 24735 24736
= 24737 1
+ 3957 24733
+ 64 24739
+ 3274 24736
+ 3278 24741
= 24742 12814
+ 3274 19025
+ 8091 5696
= 24744 24745
spec 21935 3293 21936
spec 24746 12081 24747
refl 24740
law 24749
subst 24743 24739 24721 24748 24750
+ 24735 1
= 24752 24171
spec 13694 3957 13695
spec 24753 24733 24754
subst 24738 24740 24722 24751 24755
* 5 4965
* 435 4965
+ 24757 24758
* 17 4968
* 583 4968
+ 24760 24761
= 24762 1
+ 24732 24758
+ 24735 24761
= 24765 24752
= 24761 1
+ 2520 3324
+ 3351 12573
= 24769 1
+ 3293 3324
+ 8091 12573
= 24772 19025
refl 24771
law 24774
subst 24773 3324 12081 12576 24775
+ 1 12573
= 24769 24777
refl 24768
law 24779
subst 24778 2520 3293 12620 24780
subst 24770 24771 24733 24776 24781
* 583 8
+ 3351 4048
= 24783 24784
spec 6289 1 6290
spec 24785 112 24786
subst 24767 24768 24733 24782 24787
refl 24764
law 24789
subst 24766 24758 24733 24788 24790
+ 1 24761
= 24762 24792
= 24760 1
+ 59 3957
+ 69 3274
= 24796 5721
refl 24795
law 24798
subst 24797 59 64 12824 24799
spec 72 112 13223
subst 24794 24795 24732 24800 24801
refl 24759
law 24803
subst 24793 24757 24732 24802 24804
subst 24763 24764 24734 24791 24805
* 24729 1
+ 70 4048
= 24807 24808
spec 5745 435 5746
spec 24809 4965 24810
subst 24731 24759 24734 24806 24811
subst 24731 24734 24722 24756 24812
* 24727 113
* 24729 4079
= 24815 24807
refl 24814
law 24817
subst 24816 113 4965 5071 24818
* 1 4079
= 24724 24820
spec 11422 5 11423
refl 24723
law 24823
subst 24821 546 24727 24822 24824
subst 24726 24814 24728 24819 24825
subst 24726 24728 24722 24813 24826
subst 24725 24723 24722 24827 24824
+ 3293 3957
+ 64 24829
+ 12081 24830
+ 8091 3274
+ 3278 24832
+ 12097 24833
= 24834 1
+ 12081 24829
+ 64 24836
+ 12097 24832
+ 3278 24838
= 24839 12814
= 24838 1
+ 12081 3957
+ 3293 24842
+ 12097 3274
+ 8091 24844
= 24845 19025
+ 12097 1
+ 1 12097
= 24847 24848
spec 15 12081 2273
spec 24849 3957 24850
refl 24843
law 24852
subst 24846 24842 24720 24851 24853
+ 12097 19025
+ 8091 24847
= 24855 24856
+ 6061 8
+ 6061 1
+ 5 24859
= 24858 24860
all 24861
spec 34 12081 2273
spec 24862 3293 24863
spec 24857 3957 24864
subst 24841 24843 24721 24854 24865
refl 24837
law 24867
subst 24840 24836 24721 24866 24868
+ 12097 12814
+ 3278 24847
= 24870 24871
spec 24862 64 24863
spec 24872 24829 24873
subst 24835 24837 24722 24869 24874
* 546 1
+ 3957 24876
+ 12081 24877
+ 12097 24713
= 24879 24847
= 24713 1
+ 64 3293
+ 3957 24882
+ 3278 8091
+ 3274 24884
= 24885 1
+ 3957 3293
+ 64 24887
+ 3274 8091
+ 3278 24889
= 24890 12814
spec 21775 3293 21776
refl 24888
law 24893
subst 24891 24887 24829 24892 24894
spec 24172 3293 24173
subst 24886 24888 24830 24895 24896
= 24713 5696
= 24712 1
* 24727 1
* 24729 5
= 24901 1
+ 59 2520
+ 69 3351
= 24904 1
+ 64 2520
+ 3278 3351
= 24907 12814
refl 24906
law 24909
subst 24908 2520 3293 12620 24910
= 24904 13237
refl 24903
law 24913
subst 24912 59 64 12824 24914
subst 24905 24906 24882 24911 24915
spec 24809 1 24810
subst 24902 24903 24882 24916 24917
= 24712 64
refl 24876
law 24920
subst 24919 546 24727 24822 24921
subst 24899 24900 24882 24918 24922
refl 24877
law 24924
subst 24898 24876 24882 24923 24925
subst 24881 24883 24830 24897 24926
refl 24878
law 24928
subst 24880 24877 24830 24927 24929
+ 1 24713
= 24714 24931
+ 3324 24877
refl 24933
law 24934
subst 24932 3324 12081 12576 24935
subst 24719 24878 24831 24930 24936
subst 24719 24831 24722 24875 24937
subst 24719 24722 24723 24828 24938
subst 24716 113 17 24718 24939
subst 24706 546 127 24711 24940
mp 24702 24703 24941
intro 24942
mp 24699 2273 24943
intro 24944
gen 24945
mp 116 2273 24946
intro 24947
dne 24948
mp 24694 2273 24949
intro 24950
gen 24951
mp 131 2273 24952
intro 24953
dne 24954
intro 24955
intro 24956
gen 24957
gen 24958
gen 24959
gen 24960
mp 158 24689 24961
intro 24962
+ 1033 1
= 24964 133
imp 24965 89
all 24966
imp 24967 89
+ 3375 1
= 24969 1033
imp 24970 89
all 24971
imp 24972 89
+ 1033 8
= 24974 133
spec 24971 8 2273
+ 3375 18
= 24977 4965
+ 18951 1
= 24977 24979
= 24977 1
+ 112 435
+ 5 24982
+ 1 24983
+ 546 113
+ 18951 4079
= 1 24986
= 24986 1
+ 24727 4965
+ 24729 4968
= 24990 1
+ 1 24982
+ 5 24992
spec 32 24982 19369
+ 435 4965
+ 5 24995
+ 583 4968
+ 17 24997
= 24998 25
= 24997 1
+ 1 1033
+ 5 3375
= 25002 8
spec 11422 112 11423
refl 25001
law 25005
subst 25003 1033 24982 25004 25006
spec 11318 1 11319
spec 7290 112 25008
subst 25000 25001 24992 25007 25009
refl 24996
law 25011
subst 24999 24995 24992 25010 25012
+ 24729 1
+ 17 1104
= 25014 25015
spec 5701 435 5702
spec 25016 4965 25017
subst 24991 24996 24993 25013 25018
subst 24991 24993 24984 24994 25019
+ 24727 113
+ 24729 4079
= 25022 25014
refl 25021
law 25024
subst 25023 113 4965 5071 25025
+ 1 4079
= 24986 25027
refl 24985
law 25029
subst 25028 546 24727 24822 25030
subst 24988 25021 24989 25026 25031
subst 24988 24989 24984 25020 25032
subst 24987 24985 24984 25033 25030
+ 24982 13
+ 127 583
+ 25036 5687
= 25037 1
+ 1 24727
+ 112 25039
+ 5 24729
+ 127 25041
= 25042 1
+ 112 24727
+ 1 25044
+ 127 24729
+ 5 25046
= 25047 8
+ 127 25
= 25049 24644
spec 19508 5 19509
spec 25050 435 25051
refl 25045
law 25053
subst 25048 25044 24983 25052 25054
spec 4979 24727 19516
subst 25043 25045 24984 25055 25056
+ 435 13
+ 112 25058
+ 583 5687
+ 127 25060
= 25061 128
= 25060 1
+ 1 546
+ 5 18951
= 25065 8
refl 25064
law 25067
subst 25066 546 24727 24822 25068
spec 7290 5 25008
subst 25063 25064 25039 25069 25070
refl 25059
law 25072
subst 25062 25058 25039 25071 25073
+ 25036 1
+ 127 1104
= 25075 25076
+ 546 1
= 25078 19505
all 25079
spec 23 112 2273
spec 25080 435 25081
spec 25077 13 25082
subst 25038 25059 25040 25074 25083
subst 25038 25040 24984 25057 25084
+ 24982 8
+ 25036 18
= 25087 25075
refl 25086
law 25089
subst 25088 8 13 19311 25090
+ 1 18
= 24977 25092
refl 24974
law 25094
subst 25093 1033 24982 25004 25095
subst 24981 25086 25035 25091 25096
subst 24981 25035 24984 25085 25097
subst 24981 24984 24985 25034 25098
subst 24980 113 17 24718 25099
subst 24978 546 127 24711 25100
mp 24975 24976 25101
intro 25102
mp 24973 2273 25103
intro 25104
gen 25105
mp 116 2273 25106
intro 25107
dne 25108
mp 24968 2273 25109
intro 25110
gen 25111
mp 131 2273 25112
intro 25113
dne 25114
intro 25115
intro 25116
gen 25117
gen 25118
gen 25119
gen 25120
mp 145 24963 25121
intro 25122
= 4977 17
spec 23585 8 2273
+ 435 18
= 25126 1
= 25126 13
= 1 16656
subst 25129 4079 112 2273 16781
subst 2524 112 4079 25130 3270
+ 1 4968
+ 16656 5
= 1 25133
= 25133 1
+ 16949 5
= 25136 1
+ 5 4927
spec 32 127 19369
+ 17 546
= 25140 25
spec 13674 1 13675
refl 4978
law 25143
subst 25141 128 4927 25142 25144
+ 16949 1
+ 17 2228
= 25146 25147
spec 5701 127 5702
spec 25148 1 25149
subst 25137 4978 25138 25145 25150
subst 25137 25138 25132 25139 25151
= 25133 13
spec 13674 5 13675
refl 11648
law 25155
subst 25153 4079 4968 25154 25156
subst 25135 5045 25132 25152 25157
subst 25134 11648 25132 25158 25156
+ 127 13
+ 435 5687
= 25161 1
+ 5 16656
= 25163 8
refl 25027
law 25165
subst 25164 4079 4968 25154 25166
spec 7291 1 7292
spec 19507 5 25168
subst 25162 25027 25132 25167 25169
= 25126 2228
refl 4977
law 25172
subst 25171 8 13 19311 25173
subst 25127 25160 25132 25170 25174
subst 25127 25132 11648 25159 25175
subst 25128 4079 112 25131 25176
subst 25127 113 17 24718 25177
mp 25124 25125 25178
intro 25179
mp 23587 2273 25180
intro 25181
gen 25182
mp 116 2273 25183
intro 25184
dne 25185
mp 18632 2273 25186
intro 25187
gen 25188
mp 116 2273 25189
intro 25190
dne 25191
intro 25192
intro 25193
gen 25194
gen 25195
gen 25196
mp 126 25123 25197
intro 25198
= 10163 1
spec 106 0 2273
= 8406 1
subst 25202 5 1 2273 10395
mp 25200 25201 25203
intro 25204
intro 25205
gen 25206
gen 25207
mp 111 25199 25208
intro 25209
= 21523 193
spec 100 51 2273
= 1 6
subst 25213 193 302 21542 24459
subst 21527 302 193 25214 21525
mp 25211 25212 25215
intro 25216
gen 25217
mp 103 25210 25218
intro 25219
spec 95 1 2273
spec 3 1 2273
mp 3 25221 25222
intro 25223
gen 25224
mp 98 25220 25225
intro 25226
= 21528 1
spec 90 0 2273
mp 25228 25229 21532
intro 25230
gen 25231
mp 93 25227 25232
intro 25233
* 69 193
* 17 221
= 25235 25236
imp 84 25237
all 25238
* 5 8429
= 1000 25240
ind 84
* 69 0
= 25243 1
* 5 0
* 17 0
= 25246 70
= 1 25245
mul0 1
law 25249
refl 8429
law 25251
subst 25248 8429 0 25250 25252
refl 25245
law 25254
subst 25247 0 8429 25253 25255
= 1 25246
mul0 5
law 25258
subst 25257 25245 0 25259 25255
subst 5987 25245 25240 25256 25260
mul0 59
law 25262
subst 25244 0 25240 25261 25263
mp 25241 25242 25264
* 419 6
= 25266 1
+ 82 69
* 419 5
+ 25269 419
= 25270 1
+ 83 69
+ 22172 419
= 25273 1
+ 59 5
* 17 25275
+ 69 17
* 112 25277
= 25278 324
= 1 24052
mulS 5 1
law 25281
refl 221
law 25283
subst 25280 221 25275 25282 25284
refl 25276
law 25286
subst 25279 25275 221 25285 25287
= 1 25278
+ 69 1
* 112 25290
+ 22172 324
= 25291 25292
spec 3999 59 4000
spec 25293 5 25294
subst 25289 25276 25272 25295 25287
subst 25274 25276 25236 25288 25296
= 25270 21292
refl 25268
law 25299
subst 25298 82 83 2273 25300
subst 25271 25272 25236 25297 25301
mulS 69 1
law 25303
subst 25267 25268 25236 25302 25304
intro 25305
gen 25306
mp 25239 25265 25307
gen 25308
gen 25309
mp 87 25234 25310
intro 25311
* 4856 5
= 25313 1
* 1 18
* 5 4856
= 25316 1
+ 3939 64
+ 3957 3278
= 25319 1
+ 70 64
+ 148 3278
= 25322 4839
spec 66 1 2273
spec 65 5 25324
refl 25321
law 25326
subst 25323 64 59 25325 25327
= 25319 24130
spec 65 17 25324
refl 25318
law 25331
subst 25329 3939 70 25330 25332
subst 25320 25321 77 25328 25333
* 5 113
+ 3957 59
= 25335 25336
spec 73 17 4021
spec 25337 5 25338
subst 25317 25318 77 25334 25339
* 4856 1
* 1 4856
= 25341 25342
spec 66 18 2273
spec 25343 1 25344
subst 25314 25315 77 25340 25345
gen 25346
gen 25347
gen 25348
mp 81 25312 25349
intro 25350
* 17 24250
+ 69 220
= 25352 25353
imp 72 25354
all 25355
* 5 21528
+ 59 25245
= 25357 25358
ind 72
* 17 10163
= 25361 1
= 69 1
+ 59 0
+ 69 0
= 25365 25290
refl 25364
law 25367
subst 25366 0 25245 25260 25368
= 1 25365
add0 59
law 25371
subst 25370 25364 59 25372 25368
subst 25363 25364 25358 25369 25373
= 25361 70
refl 25357
law 25376
subst 25375 21528 1 21532 25377
subst 25362 59 25358 25374 25378
mp 25359 25360 25379
* 112 24265
= 25381 1
* 17 9
* 112 24263
= 25384 1
+ 68 17
* 112 18
+ 25387 112
= 25388 1
+ 71 17
+ 419 148
+ 25391 112
= 25392 1
+ 70 17
+ 69 25394
+ 148 112
+ 419 25396
+ 419 1
= 25397 25398
mulS 17 1
law 25400
subst 23972 220 25394 25401 23974
refl 25395
law 25403
subst 25399 25394 220 25402 25404
+ 25391 1
+ 419 4839
= 25406 25407
+ 2503 5
+ 25409 1
+ 2503 8
= 25410 25411
all 25412
spec 23 69 2273
spec 25413 70 25414
spec 25408 17 25415
subst 25393 25395 25353 25405 25416
= 25388 4965
refl 25386
law 25419
subst 25418 68 71 2273 25420
subst 25389 25390 25353 25417 25421
mulS 17 8
law 25423
subst 25385 25386 25353 25422 25424
= 25381 324
refl 25352
law 25427
subst 25426 24250 9 24268 25428
subst 25382 25383 25353 25425 25429
intro 25430
gen 25431
mp 25356 25380 25432
gen 25433
gen 25434
mp 75 25351 25435
intro 25436
= 221 23031
imp 65 25438
all 25439
= 8429 48
ind 65
= 25245 1
subst 25443 0 48 5902 25250
mp 25441 25442 25444
= 24052 1
= 25277 1
+ 64 5
= 1 16134
spec 62 1 2273
spec 61 5 25450
refl 23031
law 25452
subst 25449 23031 25448 25451 25453
= 25277 42
refl 25275
law 25456
subst 25455 59 64 2273 25457
subst 25447 25448 23031 25454 25458
subst 25446 25275 23031 25459 25282
intro 25460
gen 25461
mp 25440 25445 25462
gen 25463
mp 67 25437 25464
intro 25465
* 6 193
+ 221 193
= 25467 25468
imp 61 25469
all 25470
+ 8429 0
= 23154 25472
ind 61
= 23158 1
+ 25245 0
= 1 25476
add0 8429
law 25478
refl 25472
law 25480
subst 25477 25472 8429 25479 25481
subst 5987 8429 25472 25482 25253
subst 25475 0 25472 25483 23162
mp 25473 25474 25484
* 168 6
= 25486 1
+ 267 168
= 25488 1
+ 60 6
+ 69 5
+ 25491 168
= 25492 1
+ 60 5
s 25494
+ 25491 17
s 25496
= 25497 1
+ 25275 1
s 25499
+ 25277 5
s 25501
= 25502 1
+ 25275 193
+ 25277 6
= 25505 24483
refl 25504
law 25507
subst 25506 25275 221 25285 25508
= 1 25505
addS 25275 1
law 25511
subst 25510 25504 25500 25512 25508
subst 25503 25504 25468 25509 25513
= 25497 193
+ 25491 1
+ 25290 5
= 25516 25517
+ 516 1
+ 25398 5
= 25519 25520
all 25521
spec 29 59 2273
spec 25522 1 25523
spec 25518 5 25524
refl 25495
law 25526
subst 25515 25494 25499 25525 25527
subst 25498 25500 25468 25514 25528
addS 60 5
law 25530
subst 25493 25495 25468 25529 25531
= 25488 24487
subst 25533 58 60 2273 23278
subst 25489 25490 25468 25532 25534
mulS 6 1
law 25536
subst 25487 23276 25468 25535 25537
intro 25538
gen 25539
mp 25471 25485 25540
gen 25541
mp 63 25466 25542
intro 25543
* 51 193
= 25545 193
imp 56 25546
all 25547
* 51 0
= 25549 0
ind 56
mul0 51
law 25552
mp 25550 25551 25553
* 51 6
= 25555 1
+ 55 51
+ 233 51
= 25558 1
+ 55 0
s 25560
+ 233 0
s 25562
= 25563 1
s 55
= 234 193
refl 25565
law 25567
subst 25566 55 1 2273 25568
= 25563 193
add0 55
law 25571
refl 25561
law 25573
subst 25570 25560 55 25572 25574
subst 25564 25565 193 25569 25575
addS 55 0
law 25577
subst 25559 25561 193 25576 25578
mulS 51 1
law 25580
subst 25556 25557 193 25579 25581
intro 25582
gen 25583
mp 25548 25554 25584
mp 57 25544 25585
intro 25586
= 4010 1
+ 8429 1
+ 25245 5
= 25590 1
= 25590 13
refl 25589
law 25593
subst 25592 8429 0 25250 25594
subst 25591 2 1 25222 25595
mulS 1 0
law 25597
subst 25588 25589 1 25596 25598
gen 25599
mp 54 25587 25600
intro 25601
* 0 193
= 25603 0
imp 49 25604
all 25605
* 0 0
= 25607 0
ind 49
mul0 0
law 25610
mp 25608 25609 25611
* 0 6
= 25613 1
+ 48 0
+ 5861 0
= 25616 1
add0 48
law 25618
subst 25617 48 0 2273 25619
mulS 0 1
law 25621
subst 25614 25615 0 25620 25622
intro 25623
gen 25624
mp 25606 25612 25625
mp 50 25602 25626
intro 25627
= 113 25
imp 25629 9545
= 128 8
imp 25631 23985
all 25632
spec 40 17 2273
spec 25633 5 25634
spec 25630 1 25635
= 135 1
= 24540 1
spec 14 5 21524
subst 25638 13 8 25639 2273
subst 25637 42 8 25640 24576
mp 36 25636 25641
intro 25642
gen 25643
gen 25644
gen 25645
mp 47 25628 25646
intro 25647
+ 17 193
= 25649 24250
imp 25650 37
imp 38 25651
all 25652
= 10163 21528
imp 25654 104
ind 38
subst 25202 21528 1 21532 2273
subst 8478 10163 1 25657 24499
intro 25658
mp 25655 25656 25659
= 24535 9
inj 25 8
law 25662
+ 112 6
= 25664 1
subst 25665 24250 9 24268 2273
= 1 25664
addS 17 1
law 25668
refl 25649
law 25670
subst 25667 25649 24535 25669 25671
subst 24538 25649 9 25666 25672
mp 25661 25663 25673
mp 36 2273 25674
intro 25675
intro 25676
gen 25677
mp 25653 25660 25678
gen 25679
gen 25680
mp 41 25648 25681
intro 25682
+ 112 18
= 25684 1
+ 4856 5
= 25686 1
+ 5687 1
+ 5689 1
= 25689 19762
spec 5701 17 5702
spec 25690 1 25691
= 25686 13
refl 19
law 25694
subst 25693 18 5687 5760 25695
subst 25687 25688 31 25692 25696
= 1 25686
+ 4856 1
= 25699 19761
spec 11650 5 11651
spec 25700 1 25701
subst 25698 19 20 25702 25695
subst 25685 19 31 25697 25703
gen 25704
gen 25705
gen 25706
mp 35 25683 25707
intro 25708
+ 17 13
+ 135 17
= 1 25711
spec 11650 1 11651
spec 5700 5 25713
refl 26
law 25715
subst 25712 26 25710 25714 25716
= 25684 113
refl 20
law 25719
subst 25718 8 13 19311 25720
subst 25685 25710 26 25717 25721
subst 25687 20 26 25722 25702
gen 25723
gen 25724
gen 25725
mp 30 25709 25726
intro 25727
+ 18 193
+ 17 24250
= 25729 25730
imp 21 25731
all 25732
+ 8 0
+ 5 21528
= 25734 25735
ind 21
+ 18 0
= 25738 1
= 18 25
= 1 10163
refl 21528
law 25742
subst 25741 21528 1 21532 25743
subst 25740 1 21528 25744 10010
add0 8
law 25746
subst 25739 8 25735 25745 25747
mp 25736 25737 25748
+ 4856 6
= 25750 1
s 19
s 25686
= 25753 1
s 20
s 25684
= 25756 1
+ 17 9
+ 112 24263
= 25759 113
refl 25758
law 25761
subst 25760 9 24250 24271 25762
= 1 25759
addS 17 8
law 25765
subst 25764 25758 25755 25766 25762
subst 25757 25758 25730 25763 25767
= 25753 193
refl 25752
law 25770
subst 25769 19 20 2273 25771
subst 25754 25755 25730 25768 25772
addS 18 1
law 25774
subst 25751 25752 25730 25773 25775
intro 25776
gen 25777
mp 25733 25749 25778
gen 25779
gen 25780
mp 24 25728 25781
intro 25782
= 24250 21473
imp 14 25784
all 25785
= 21528 2
ind 14
= 1 15124
refl 2
law 25790
subst 25789 2 1 25222 25791
subst 25200 1 2 25792 21532
mp 25787 25788 25793
s 13
= 1 21476
spec 11 1 2273
spec 10 5 25797
subst 25796 21473 25795 25798 21544
= 24263 193
refl 9
law 25801
subst 25800 8 13 2273 25802
subst 24264 25795 21473 25799 25803
subst 24495 9 21473 25804 24268
intro 25805
gen 25806
mp 25786 25794 25807
gen 25808
mp 16 25783 25809
intro 25810
+ 6 193
s 24250
= 25812 25813
imp 10 25814
all 25815
+ 193 0
= 25817 21529
ind 10
+ 6 0
= 25820 1
subst 24437 1 21528 25744 24459
add0 193
law 25823
subst 25821 193 21529 25822 25824
mp 25818 25819 25825
+ 168 6
= 25827 1
s 7
s 21479
= 25830 1
s 9
s 24263
= 25833 193
refl 25832
law 25835
subst 25834 9 24250 24271 25836
= 25830 193
refl 25829
law 25839
subst 25838 7 9 2273 25840
subst 25831 25832 25813 25837 25841
addS 6 1
law 25843
subst 25828 25829 25813 25842 25844
intro 25845
gen 25846
mp 25816 25826 25847
gen 25848
mp 12 25811 25849
intro 25850
+ 0 193
= 25852 193
imp 3 25853
all 25854
+ 0 0
= 25856 0
ind 3
mp 25857 25858 10073
+ 0 6
= 25860 1
s 2
s 15124
= 25863 193
refl 25862
law 25865
subst 25864 2 1 2273 25866
addS 0 1
law 25868
subst 25861 25862 193 25867 25869
intro 25870
gen 25871
mp 25855 25859 25872
mp 4 25851 25873"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = (n1 + (Nat.succ 0))) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n1 + (Nat.succ 0)) + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n1 + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = (n1 + (Nat.succ 0)))) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((n1 + (Nat.succ 0)) + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n1 + (Nat.succ 0)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n2 = (n5 * n6)))))) → ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (n2 = (n3 * n4)))))))))) :=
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
