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
= 24 0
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
= 72 7
imp 73 9
all 74
imp 75 9
+ 14 38
= 13 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 76 82
imp 83 9
imp 84 9
imp 70 85
imp 86 9
imp 87 9
imp 22 88
imp 89 9
imp 90 9
all 91
imp 92 9
imp 93 9
all 94
imp 95 9
= 72 0
imp 97 9
all 98
imp 99 9
= 3 0
imp 100 101
+ 0 3
= 103 38
imp 104 9
all 105
imp 106 9
+ 0 31
v n7
= 108 109
v n12
= 24 111
imp 112 9
all 113
imp 114 9
imp 115 67
all 116
all 117
v n5
s 119
+ 120 3
v n10
s 122
* 123 5
s 124
= 121 125
imp 126 9
all 127
imp 128 9
* 3 125
+ 130 119
= 13 131
imp 132 9
all 133
imp 134 9
imp 135 9
imp 129 136
imp 137 9
imp 138 9
imp 118 139
imp 140 9
imp 141 9
imp 22 142
imp 143 9
imp 144 9
all 145
imp 146 9
imp 147 9
all 148
imp 149 9
v n8
= 24 151
imp 152 9
all 153
imp 154 9
imp 155 67
all 156
all 157
s 31
+ 159 3
v n6
s 161
* 162 5
s 163
= 160 164
imp 165 9
all 166
imp 167 9
* 3 164
+ 169 31
= 13 170
imp 171 9
all 172
imp 173 9
imp 174 9
imp 168 175
imp 176 9
imp 177 9
imp 158 178
imp 179 9
imp 180 9
imp 22 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 186 9
all 187
imp 188 9
* 5 3
* 190 38
= 191 13
imp 192 9
imp 189 193
imp 194 9
imp 195 9
imp 96 196
imp 197 9
imp 198 9
imp 150 199
imp 200 9
imp 201 9
imp 110 202
imp 203 9
imp 204 9
all 205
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
imp 107 216
imp 217 9
imp 102 218
imp 219 9
= 13 190
imp 221 9
imp 220 222
imp 223 9
imp 224 9
imp 96 225
imp 226 9
imp 227 9
all 228
imp 229 9
imp 230 9
all 231
imp 232 9
= 3 1
imp 233 234
all 235
all 236"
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
= 7 0
imp 1611 89
all 1612
imp 1613 89
= 51 0
imp 1614 1615
+ 0 112
= 1617 127
= 169 935
imp 1619 89
all 1620
imp 1621 89
imp 1622 396
all 1623
all 1624
* 1022 5
s 1626
= 1046 1627
imp 1628 89
all 1629
imp 1630 89
* 1 1627
+ 1632 240
= 17 1633
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
imp 1631 1638
imp 1639 89
imp 1640 89
imp 1625 1641
imp 1642 89
imp 1643 89
imp 372 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
= 239 359
imp 1653 89
all 1654
imp 1655 89
+ 364 127
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 399 1665
imp 1666 89
imp 1667 89
imp 372 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
* 59 51
= 1677 17
imp 1678 89
imp 1146 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
imp 1652 1685
imp 1686 89
imp 1687 89
imp 1618 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 97 1702
imp 1703 89
imp 1616 1704
imp 1705 89
all 1706
* 51 51
hyp
spec 56 51 1709
imp 376 1615
= 2 17
imp 1712 89
all 1713
imp 1714 89
= 1617 240
= 1046 1224
imp 1717 89
all 1718
imp 1719 89
+ 1229 240
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 1728 89
imp 1221 1729
imp 1730 89
imp 1731 89
imp 372 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 1685
imp 1741 89
imp 1742 89
imp 1716 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1715 1757
imp 1758 89
imp 1711 1759
imp 1760 89
= 239 0
imp 1762 89
all 1763
imp 1764 89
imp 1765 191
= 2 127
imp 1767 89
all 1768
imp 1769 89
= 1617 494
imp 1676 1272
imp 1772 89
imp 1773 89
imp 1348 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1770 1791
imp 1792 89
imp 1766 1793
imp 1794 89
imp 1590 89
imp 1795 1796
imp 1797 89
imp 1798 89
imp 1676 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 1046 0
imp 1808 89
all 1809
imp 1810 89
imp 1811 191
= 2 240
imp 1813 89
all 1814
imp 1815 89
= 1617 902
imp 1541 1774
imp 1818 89
imp 1819 89
imp 1817 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1816 1834
imp 1835 89
imp 1812 1836
imp 1837 89
= 112 59
imp 1839 89
imp 1838 1840
imp 1841 89
imp 1842 89
imp 1676 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
= 400 0
imp 1852 89
all 1853
imp 1854 89
imp 1855 191
= 2 112
imp 1857 89
all 1858
imp 1859 89
= 1617 457
imp 1214 1774
imp 1862 89
imp 1863 89
imp 1861 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1860 1878
imp 1879 89
imp 1856 1880
imp 1881 89
= 5 55
imp 1882 1883
imp 584 1884
imp 1851 1885
+ 458 1
= 1887 0
imp 1888 89
all 1889
imp 1890 89
imp 1891 191
= 2 457
imp 1893 89
all 1894
imp 1895 89
= 1617 935
= 1046 1087
imp 1898 89
all 1899
imp 1900 89
+ 1092 240
= 17 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1901 1907
imp 1908 89
imp 1909 89
imp 1083 1910
imp 1911 89
imp 1912 89
imp 372 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 1774
imp 1922 89
imp 1923 89
imp 1897 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1896 1938
imp 1939 89
imp 1892 1940
imp 1941 89
imp 1942 1460
imp 1943 89
imp 1944 89
imp 1676 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1795 1590
imp 1676 1954
imp 1953 1955
all 1956
= 1023 0
imp 1958 89
all 1959
imp 1960 89
imp 1961 191
= 2 494
imp 1963 89
all 1964
imp 1965 89
= 1617 1036
imp 1075 1774
imp 1968 89
imp 1969 89
imp 1967 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1966 1984
imp 1985 89
imp 1962 1986
imp 1987 89
imp 1988 1460
imp 1989 89
imp 1990 89
imp 1676 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1838 1590
imp 1676 2000
imp 1999 2001
all 2002
all 2003
+ 1222 1
= 2005 457
imp 2006 89
all 2007
imp 2008 89
imp 2009 191
= 1030 902
imp 2011 89
all 2012
imp 2013 89
= 1035 1179
v n16
= 169 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 396
all 2021
all 2022
s 1076
* 2024 5
s 2025
= 1046 2026
imp 2027 89
all 2028
imp 2029 89
* 1 2026
+ 2031 240
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
imp 2039 89
imp 2023 2040
imp 2041 89
imp 2042 89
imp 372 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 1437
imp 2052 89
imp 2053 89
imp 2015 2054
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
imp 2014 2068
imp 2069 89
imp 2010 2070
imp 2071 89
imp 2072 1460
imp 2073 89
imp 2074 89
imp 1249 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
= 1887 127
imp 2084 89
all 2085
imp 2086 89
imp 2087 191
= 128 457
imp 2089 89
all 2090
imp 2091 89
= 1505 935
imp 1921 1568
imp 2094 89
imp 2095 89
imp 2093 2096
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
imp 2107 89
all 2108
imp 2109 89
imp 2092 2110
imp 2111 89
imp 2088 2112
imp 2113 89
imp 2114 1590
imp 1495 2115
imp 2083 2116
all 2117
all 2118
all 2119
spec 1597 5 1709
spec 2120 0 2121
spec 2004 1 2122
spec 1957 51 2123
spec 1886 51 2124
mp 1807 2125 1709
mp 584 2126 1709
spec 1706 5 1709
mp 1761 2127 2128
subst 104 1708 51 1710 2129
intro 2130
gen 2131
gen 2132
intro 2133
spec 1017 1 1709
* 55 51
= 2136 1
+ 0 5
= 2138 5
+ 0 17
= 2140 17
= 2136 5
imp 1855 1615
imp 1214 1685
imp 2144 89
imp 2145 89
imp 1861 2146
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
imp 1860 2160
imp 2161 89
imp 2143 2162
imp 2163 89
imp 2142 2164
imp 528 2165
imp 584 2166
imp 563 2167
imp 2141 2168
= 1617 112
= 1046 1121
imp 2171 89
all 2172
imp 2173 89
+ 1126 240
= 17 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
imp 2182 89
imp 1119 2183
imp 2184 89
imp 2185 89
imp 372 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 1765 1615
imp 1348 1685
imp 2196 89
imp 2197 89
imp 1771 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 1770 2212
imp 2213 89
imp 2195 2214
imp 2215 89
imp 1678 2216
imp 1146 2217
imp 1676 2218
imp 2194 2219
imp 2170 2220
all 2221
+ 0 127
= 2223 127
= 400 1627
imp 2225 89
all 2226
imp 2227 89
+ 1632 112
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2236 89
imp 1625 2237
imp 2238 89
imp 2239 89
imp 372 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 1811 1615
imp 1541 1685
imp 2250 89
imp 2251 89
imp 1817 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 1816 2266
imp 2267 89
imp 2249 2268
imp 2269 89
imp 1678 2270
imp 2248 2271
imp 1676 2272
imp 1652 2273
imp 2224 2274
all 2275
all 2276
imp 1891 1615
imp 1921 1685
imp 2279 89
imp 2280 89
imp 1897 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 1896 2295
imp 2296 89
imp 2278 2297
imp 2298 89
imp 1678 2299
imp 1146 2300
imp 1676 2301
imp 1740 2302
imp 1716 2303
all 2304
all 2305
all 2306
imp 1961 1028
imp 1676 1152
imp 2309 89
imp 2310 89
imp 1075 2311
imp 2312 89
imp 2313 89
imp 1967 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 1966 2328
imp 2329 89
imp 2308 2330
imp 2331 89
imp 1251 2332
imp 1146 2333
imp 1676 2334
imp 1214 2335
imp 1861 2336
all 2337
all 2338
all 2339
all 2340
= 1177 494
imp 2009 1028
imp 2051 1155
imp 2344 89
imp 2345 89
imp 2015 2346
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
imp 2357 89
all 2358
imp 2359 89
imp 2014 2360
imp 2361 89
imp 2343 2362
imp 2363 89
imp 1251 2364
imp 1146 2365
imp 1249 2366
imp 1348 2367
imp 2342 2368
all 2369
all 2370
all 2371
all 2372
all 2373
spec 1609 5 1709
spec 2374 0 2375
spec 2341 51 2376
spec 2307 5 2377
spec 2277 1 2378
spec 2222 51 2379
spec 2169 1 2380
spec 3 5 1709
mp 2139 2381 2382
mp 984 2383 1709
mp 584 2384 1709
mp 984 2385 1709
* 358 51
= 2387 1
spec 53 1 1709
= 2387 52
spec 56 1 1709
refl 2136
law 2392
subst 2390 55 1 2391 2393
subst 2388 52 1 2389 2394
mp 2137 2386 2395
mp 1761 1709 2396
intro 2397
gen 2398
mp 1016 2135 2399
intro 2400
dne 2401
gen 2402
mp 1707 2134 2403
intro 2404
= 1023 494
imp 2406 89
all 2407
imp 2408 89
spec 181 457 1709
= 2005 494
imp 2411 89
all 2412
imp 2413 89
+ 494 1
= 2415 5
imp 2416 89
all 2417
imp 2418 89
= 2005 5
imp 2420 89
all 2421
imp 2422 89
imp 2419 2423
imp 2414 2424
+ 1187 1
= 2426 17
imp 2427 89
all 2428
imp 2429 89
= 2426 5
imp 2431 89
all 2432
imp 2433 89
imp 108 2434
imp 2430 2435
all 2436
spec 125 458 1709
spec 2437 240 2438
spec 2425 457 2439
mp 1027 2440 1709
spec 1032 112 1709
mp 1178 2442 1709
intro 2443
mp 1034 2441 2444
mp 2409 2410 2445
intro 2446
dne 2447
intro 2448
mp 1029 1709 2449
+ 902 457
= 2451 935
= 239 1516
imp 2453 89
all 2454
imp 2455 89
+ 1521 127
= 17 2457
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 2456 2462
imp 2463 89
imp 2464 89
imp 1513 2465
imp 2466 89
imp 2467 89
imp 372 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
= 400 1189
imp 2477 89
all 2478
imp 2479 89
+ 1194 112
= 17 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 89
imp 1186 2489
imp 2490 89
imp 2491 89
imp 372 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
* 59 494
= 2501 17
imp 2502 89
imp 2500 2503
imp 2504 89
imp 2505 89
imp 2476 2506
imp 2507 89
imp 2508 89
imp 1921 2509
imp 2510 89
imp 2511 89
imp 2452 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
spec 1170 112 1709
+ 494 240
= 2525 902
= 1023 1516
imp 2527 89
all 2528
imp 2529 89
+ 1521 494
= 17 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 2538 89
imp 1513 2539
imp 2540 89
imp 2541 89
imp 372 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
= 400 1224
imp 2551 89
all 2552
imp 2553 89
+ 1229 112
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 1221 2563
imp 2564 89
imp 2565 89
imp 372 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
* 59 457
= 2575 127
imp 2576 89
imp 2574 2577
imp 2578 89
imp 2579 89
imp 1565 2580
imp 2581 89
imp 2582 89
imp 2550 2583
imp 2584 89
imp 2585 89
imp 2526 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
spec 2521 17 1709
+ 457 127
= 2596 494
= 1887 1323
imp 2598 89
all 2599
imp 2600 89
+ 1328 457
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 1320 2610
imp 2611 89
imp 2612 89
imp 372 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
* 70 240
= 2622 112
imp 2623 89
imp 2248 2624
imp 2625 89
imp 2626 89
imp 1214 2627
imp 2628 89
imp 2629 89
imp 2621 2630
imp 2631 89
imp 2632 89
imp 2597 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
spec 2592 5 1709
spec 2636 1 1709
mp 1178 1709 1709
mp 1214 1709 1709
mp 1249 1709 1709
mp 1146 1709 1709
mp 1251 2644 1709
intro 2645
mp 1271 2643 2646
intro 2647
mp 1274 2642 2648
intro 2649
mp 1277 2641 2650
intro 2651
mp 1280 2640 2652
intro 2653
mp 2638 2639 2654
intro 2655
mp 2594 2595 2656
intro 2657
mp 2523 2524 2658
intro 2659
intro 2660
mp 1173 2450 2661
intro 2662
intro 2663
intro 2664
intro 2665
intro 2666
intro 2667
gen 2668
gen 2669
gen 2670
gen 2671
gen 2672
gen 2673
gen 2674
mp 1610 2405 2675
intro 2676
= 112 69
= 127 657
= 240 1
* 127 112
= 64 2681
= 1 17
= 1887 1224
imp 2684 89
all 2685
imp 2686 89
+ 1229 457
= 17 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2687 2693
imp 2694 89
imp 2695 89
imp 1221 2696
imp 2697 89
imp 2698 89
imp 372 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
= 17 1
imp 2500 2708
imp 1214 2709
= 400 1323
imp 2711 89
all 2712
imp 2713 89
+ 1328 112
= 17 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2722 89
imp 1320 2723
imp 2724 89
imp 2725 89
imp 372 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 104
imp 1565 2735
all 2736
spec 567 240 1709
spec 2737 5 2738
spec 2710 112 2739
mp 1249 2740 1709
mp 2707 2741 1709
refl 5
law 2743
subst 2683 5 112 2742 2744
* 127 1
= 2746 2681
= 1 5
= 17 0
imp 1027 2749
= 2575 17
imp 2751 89
imp 1146 2752
imp 2753 89
imp 2754 89
imp 1112 2755
imp 2756 89
imp 2757 89
imp 1075 2758
imp 2759 89
imp 2760 89
imp 1037 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 1034 2775
imp 2776 89
imp 2750 2777
imp 2778 89
imp 2414 1306
= 2415 902
imp 2781 89
all 2782
imp 2783 89
+ 1036 112
= 2785 1179
= 239 1050
imp 2787 89
all 2788
imp 2789 89
+ 1055 127
= 17 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
imp 2790 2796
imp 2797 89
imp 2798 89
imp 1045 2799
imp 2800 89
imp 2801 89
imp 372 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 1378
imp 2811 89
imp 2812 89
imp 2051 2813
imp 2814 89
imp 2815 89
imp 2786 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2784 2830
imp 2831 89
imp 2780 2832
imp 2833 89
imp 2414 191
imp 2810 1272
imp 2836 89
imp 2837 89
imp 2051 2838
imp 2839 89
imp 2840 89
imp 2786 2841
imp 2842 89
imp 2843 89
all 2844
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
imp 2784 2855
imp 2856 89
imp 2835 2857
imp 2858 89
imp 2859 104
imp 2834 2860
= 2426 902
imp 2862 89
all 2863
imp 2864 89
imp 2865 1306
+ 902 1
= 2867 935
imp 2868 89
all 2869
imp 2870 89
+ 1179 112
= 2872 1084
v n17
= 169 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 396
all 2879
all 2880
s 1038
* 2882 5
s 2883
= 1046 2884
imp 2885 89
all 2886
imp 2887 89
* 1 2884
+ 2889 240
= 17 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2888 2895
imp 2896 89
imp 2897 89
imp 2881 2898
imp 2899 89
imp 2900 89
imp 372 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 239 2026
imp 2910 89
all 2911
imp 2912 89
+ 2031 127
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
imp 2921 89
imp 2023 2922
imp 2923 89
imp 2924 89
imp 372 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 1378
imp 2934 89
imp 2935 89
imp 2909 2936
imp 2937 89
imp 2938 89
imp 2873 2939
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
imp 2871 2953
imp 2954 89
imp 2866 2955
imp 2956 89
imp 2865 191
imp 2933 1272
imp 2959 89
imp 2960 89
imp 2909 2961
imp 2962 89
imp 2963 89
imp 2873 2964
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
imp 2975 89
all 2976
imp 2977 89
imp 2871 2978
imp 2979 89
imp 2958 2980
imp 2981 89
imp 2982 104
imp 2957 2983
all 2984
+ 1321 1
= 2986 112
imp 2987 89
all 2988
imp 2989 89
imp 2990 1306
= 113 1036
imp 2992 89
all 2993
imp 2994 89
= 1312 1047
v n18
= 169 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 396
all 3002
all 3003
s 2016
* 3005 5
s 3006
= 1046 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 240
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
imp 3020 89
imp 3004 3021
imp 3022 89
imp 3023 89
imp 372 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 1381
imp 3033 89
imp 3034 89
imp 2996 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 2995 3049
imp 3050 89
imp 2991 3051
imp 3052 89
imp 2990 191
imp 3032 1406
imp 3055 89
imp 3056 89
imp 2996 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 2995 3071
imp 3072 89
imp 3054 3073
imp 3074 89
imp 3075 104
imp 3053 3076
all 3077
all 3078
spec 1432 457 1709
spec 3079 240 3080
spec 2985 1 3081
spec 2861 17 3082
mp 1458 3083 1709
mp 2779 3084 1709
refl 1
law 3086
subst 2748 1 17 3085 3087
refl 657
law 3089
subst 2747 17 1 3088 3090
subst 2682 112 5 2745 3091
subst 2680 59 657 3092 1709
intro 3093
mp 1459 1709 1709
intro 3095
intro 3096
mp 1461 1709 3097
intro 3098
dne 3099
mp 1459 3094 3100
intro 3101
mp 1458 1709 1709
intro 3103
intro 3104
mp 1461 1709 3105
intro 3106
dne 3107
mp 1458 3102 3108
intro 3109
mp 1462 1709 1709
intro 3111
intro 3112
mp 1464 1709 3113
intro 3114
dne 3115
mp 1462 3110 3116
intro 3117
intro 2643
intro 3119
mp 1464 1709 3120
intro 3121
dne 3122
mp 1249 3118 3123
intro 3124
mp 1465 3125 1709
mp 2679 1709 3126
intro 3127
gen 3128
mp 1467 1709 3129
intro 3130
dne 3131
mp 2678 1709 3132
intro 3133
gen 3134
mp 1470 1709 3135
intro 3136
dne 3137
intro 3138
intro 3139
intro 3140
gen 3141
gen 3142
gen 3143
gen 3144
gen 3145
mp 1598 2677 3146
intro 3147
imp 1305 89
= 1046 5
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
= 8 240
imp 3155 89
all 3156
imp 3157 89
imp 3154 3158
spec 571 112 1709
spec 3159 17 3160
mp 3149 3161 1709
imp 2574 89
all 3163
spec 1017 127 1709
= 112 17
= 127 112
imp 1146 89
all 3168
spec 1017 17 1709
= 240 127
= 69 193
imp 3172 89
all 3173
= 59 0
imp 3175 89
spec 198 59 1709
= 0 59
= 0 1
imp 3179 89
imp 592 3180
spec 189 0 1709
spec 3181 59 3182
= 428 148
imp 3184 89
all 3185
imp 3186 89
imp 592 3187
imp 782 3188
spec 599 5 1709
spec 3189 1 3190
imp 2734 592
spec 1020 457 1709
spec 3192 5 3193
mp 1372 3194 1709
mp 588 3191 3195
imp 2248 592
spec 1020 112 1709
spec 3197 1 3198
mp 1146 3199 1709
mp 592 3196 3200
mp 596 3183 3201
= 1 69
refl 59
law 3204
subst 3203 59 0 1709 3205
mp 3178 3202 3206
intro 3207
mp 3176 3177 3208
= 457 240
* 457 193
* 240 193
= 3211 3212
* 494 193
= 3214 3211
= 494 457
imp 3215 3216
* 902 193
= 3218 221
= 902 5
imp 3219 3220
all 3221
spec 229 457 1709
spec 3222 240 3223
spec 3217 1 3224
* 494 1
* 457 1
= 3226 3227
* 494 657
= 3229 1
* 69 457
* 240 69
* 657 494
= 3233 1
= 127 1
* 69 240
* 657 457
= 3237 1
* 17 240
* 5 3239
* 457 657
= 1 3241
= 3241 1
* 5 17
* 240 3244
* 17 112
* 457 3246
= 3247 1
* 240 17
* 5 3249
* 457 112
* 17 3251
= 3252 70
* 1 457
= 3227 3254
spec 66 240 1709
spec 3255 17 3256
refl 3250
law 3258
subst 3253 3249 3239 3257 3259
* 5 240
* 3261 17
* 17 457
* 3263 1
* 17 3227
= 3264 3265
* 148 1
* 112 59
= 3267 3268
all 3269
spec 86 5 1709
spec 3270 240 3271
spec 3266 17 3272
* 240 5
* 3274 17
* 457 17
* 3276 112
* 1 112
= 3277 3278
spec 3255 5 3256
refl 3275
law 3281
subst 3279 3274 3261 3280 3282
= 1 3277
* 3276 1
* 457 70
= 3285 3286
* 494 5
* 3288 1
* 494 59
= 3289 3290
all 3291
spec 86 240 1709
spec 3292 5 3293
spec 3287 17 3294
subst 3284 3275 3245 3295 3282
subst 3248 3275 3262 3283 3296
subst 3248 3262 3250 3273 3297
subst 3248 3250 3240 3260 3298
= 3241 3227
= 601 3278
spec 66 17 1709
spec 3301 5 3302
refl 3232
law 3304
subst 3300 69 3244 3303 3305
subst 3243 3245 3240 3299 3306
subst 3242 3232 3240 3307 3305
* 3244 240
* 3246 1
* 17 601
= 3310 3311
spec 3270 17 3271
spec 3312 240 3313
= 3237 3254
refl 3236
law 3316
subst 3315 69 3244 3303 3317
subst 3238 3309 3240 3314 3318
subst 3238 3240 3232 3308 3319
= 1 3237
= 239 1627
imp 3322 89
all 3323
imp 3324 89
+ 1632 127
= 17 3326
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 3333 89
imp 1625 3334
imp 3335 89
imp 3336 89
imp 372 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
= 1887 1516
imp 3346 89
all 3347
imp 3348 89
+ 1521 457
= 17 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
imp 3357 89
imp 1513 3358
imp 3359 89
imp 3360 89
imp 372 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
+ 494 127
= 3370 902
= 240 0
imp 2865 3372
* 59 935
= 3374 17
imp 3375 89
imp 1146 3376
imp 3377 89
imp 3378 89
imp 2933 3379
imp 3380 89
imp 3381 89
imp 2909 3382
imp 3383 89
imp 3384 89
imp 2873 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 2871 3399
imp 3400 89
imp 3373 3401
imp 3402 89
= 2986 935
imp 3404 89
all 3405
imp 3406 89
= 457 0
imp 3407 3408
+ 935 1
= 3410 1036
imp 3411 89
all 3412
imp 3413 89
+ 1084 112
= 3415 1047
= 239 2884
imp 3417 89
all 3418
imp 3419 89
+ 2889 127
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 3428 89
imp 2881 3429
imp 3430 89
imp 3431 89
imp 372 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
* 59 1036
= 3441 17
imp 3442 89
imp 1146 3443
imp 3444 89
imp 3445 89
imp 3440 3446
imp 3447 89
imp 3448 89
imp 3032 3449
imp 3450 89
imp 3451 89
imp 3416 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3414 3466
imp 3467 89
imp 3409 3468
imp 3469 89
+ 902 240
= 3471 935
= 1023 1087
imp 3473 89
all 3474
imp 3475 89
+ 1092 494
= 17 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3484 89
imp 1083 3485
imp 3486 89
imp 3487 89
imp 372 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
* 601 457
= 3497 127
imp 2574 3498
imp 3369 3499
imp 3496 3500
imp 3472 3501
imp 3470 3502
+ 1514 1
= 3504 1036
imp 3505 89
all 3506
imp 3507 89
= 494 0
imp 3508 3509
+ 1036 1
= 3511 1179
imp 3512 89
all 3513
imp 3514 89
+ 1047 112
= 3516 1076
v n19
= 169 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 396
all 3523
all 3524
s 2874
* 3526 5
s 3527
= 1046 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 240
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 89
imp 3525 3542
imp 3543 89
imp 3544 89
imp 372 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
= 239 3007
imp 3554 89
all 3555
imp 3556 89
+ 3012 127
= 17 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3557 3563
imp 3564 89
imp 3565 89
imp 3004 3566
imp 3567 89
imp 3568 89
imp 372 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
* 59 1179
= 3578 17
imp 3579 89
imp 1146 3580
imp 3581 89
imp 3582 89
imp 3577 3583
imp 3584 89
imp 3585 89
imp 3553 3586
imp 3587 89
imp 3588 89
imp 3517 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3515 3603
imp 3604 89
imp 3510 3605
imp 3606 89
+ 935 457
= 3608 1036
= 2005 1050
imp 3610 89
all 3611
imp 3612 89
+ 1055 902
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 1045 3622
imp 3623 89
imp 3624 89
imp 372 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
= 2501 240
imp 2500 3634
imp 1112 3635
imp 3633 3636
imp 3609 3637
imp 3607 3638
all 3639
+ 1085 1
= 3641 1179
imp 3642 89
all 3643
imp 3644 89
= 902 0
imp 3645 3646
+ 1179 1
= 3648 1084
imp 3649 89
all 3650
imp 3651 89
+ 1076 112
= 3653 1038
v n20
= 169 3655
imp 3656 89
all 3657
imp 3658 89
imp 3659 396
all 3660
all 3661
s 2997
* 3663 5
s 3664
= 1046 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 240
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 89
imp 3662 3679
imp 3680 89
imp 3681 89
imp 372 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
= 239 3528
imp 3691 89
all 3692
imp 3693 89
+ 3533 127
= 17 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 3694 3700
imp 3701 89
imp 3702 89
imp 3525 3703
imp 3704 89
imp 3705 89
imp 372 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
* 59 1084
= 3715 17
imp 3716 89
imp 1146 3717
imp 3718 89
imp 3719 89
imp 3714 3720
imp 3721 89
imp 3722 89
imp 3690 3723
imp 3724 89
imp 3725 89
imp 3654 3726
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
imp 3652 3740
imp 3741 89
imp 3647 3742
imp 3743 89
+ 1036 494
= 3745 1179
imp 2734 1148
imp 2810 3747
imp 2051 3748
imp 3746 3749
imp 3744 3750
all 3751
all 3752
+ 1048 1
= 3754 1084
imp 3755 89
all 3756
imp 3757 89
= 935 0
imp 3758 3759
+ 1084 1
= 3761 1047
imp 3762 89
all 3763
imp 3764 89
+ 1038 112
= 3766 2016
v n21
= 169 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 396
all 3773
all 3774
s 3518
* 3776 5
s 3777
= 1046 3778
imp 3779 89
all 3780
imp 3781 89
* 1 3778
+ 3783 240
= 17 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3782 3789
imp 3790 89
imp 3791 89
imp 3775 3792
imp 3793 89
imp 3794 89
imp 372 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
= 239 3665
imp 3804 89
all 3805
imp 3806 89
+ 3670 127
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
imp 3815 89
imp 3662 3816
imp 3817 89
imp 3818 89
imp 372 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
* 59 1047
= 3828 17
imp 3829 89
imp 1146 3830
imp 3831 89
imp 3832 89
imp 3827 3833
imp 3834 89
imp 3835 89
imp 3803 3836
imp 3837 89
imp 3838 89
imp 3767 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3765 3853
imp 3854 89
imp 3760 3855
imp 3856 89
imp 1146 3375
imp 2933 3858
imp 2909 3859
imp 2873 3860
imp 3857 3861
all 3862
all 3863
all 3864
+ 2024 1
= 3866 1047
imp 3867 89
all 3868
imp 3869 89
imp 3870 1028
+ 1047 1
= 3872 1076
imp 3873 89
all 3874
imp 3875 89
+ 2016 112
= 3877 2874
v n22
= 169 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 396
all 3884
all 3885
s 3655
* 3887 5
s 3888
= 1046 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 240
= 17 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
imp 3902 89
imp 3886 3903
imp 3904 89
imp 3905 89
imp 372 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
= 239 3778
imp 3915 89
all 3916
imp 3917 89
+ 3783 127
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3775 3927
imp 3928 89
imp 3929 89
imp 372 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 1152
imp 3939 89
imp 3940 89
imp 3914 3941
imp 3942 89
imp 3943 89
imp 3878 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3876 3958
imp 3959 89
imp 3871 3960
imp 3961 89
imp 3440 1252
imp 3032 3963
imp 3416 3964
imp 3962 3965
all 3966
all 3967
all 3968
all 3969
+ 2882 1
= 3971 457
imp 3972 89
all 3973
imp 3974 89
imp 3975 1028
= 1030 1038
imp 3977 89
all 3978
imp 3979 89
= 1035 2997
v n23
= 169 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 396
all 3987
all 3988
s 3768
* 3990 5
s 3991
= 1046 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 240
= 17 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
imp 4005 89
imp 3989 4006
imp 4007 89
imp 4008 89
imp 372 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 1155
imp 4018 89
imp 4019 89
imp 3981 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 3980 4034
imp 4035 89
imp 3976 4036
imp 4037 89
= 1177 1076
imp 3553 1253
imp 4039 4040
imp 4038 4041
all 4042
all 4043
all 4044
all 4045
all 4046
spec 1262 902 1709
spec 4047 494 4048
spec 3970 240 4049
spec 3865 127 4050
spec 3753 112 4051
spec 3640 17 4052
spec 3503 5 4053
mp 3403 4054 1709
mp 3371 4055 1709
mp 3369 4056 1709
mp 1348 4057 1709
mp 3345 4058 1709
subst 3321 3236 112 4059 3317
subst 3235 3236 3232 3320 4060
imp 2865 3408
imp 2933 3446
imp 4063 89
imp 4064 89
imp 2909 4065
imp 4066 89
imp 4067 89
imp 2873 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 2871 4082
imp 4083 89
imp 4062 4084
imp 4085 89
imp 3407 3509
imp 3440 3583
imp 4088 89
imp 4089 89
imp 3032 4090
imp 4091 89
imp 4092 89
imp 3416 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 3414 4107
imp 4108 89
imp 4087 4109
imp 4110 89
* 601 494
= 4112 127
imp 2574 4113
imp 3369 4114
imp 3496 4115
imp 3472 4116
imp 4111 4117
imp 3508 3646
imp 3577 3720
imp 4120 89
imp 4121 89
imp 3553 4122
imp 4123 89
imp 4124 89
imp 3517 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 3515 4139
imp 4140 89
imp 4119 4141
imp 4142 89
= 1147 240
imp 2500 4144
imp 1112 4145
imp 3633 4146
imp 3609 4147
imp 4143 4148
all 4149
imp 3645 3759
imp 3714 3833
imp 4152 89
imp 4153 89
imp 3690 4154
imp 4155 89
imp 4156 89
imp 3654 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 3652 4171
imp 4172 89
imp 4151 4173
imp 4174 89
imp 2734 3375
imp 2810 4176
imp 2051 4177
imp 3746 4178
imp 4175 4179
all 4180
all 4181
= 1036 0
imp 3758 4183
* 59 1076
= 4185 17
imp 4186 89
imp 1146 4187
imp 4188 89
imp 4189 89
imp 3827 4190
imp 4191 89
imp 4192 89
imp 3803 4193
imp 4194 89
imp 4195 89
imp 3767 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 3765 4210
imp 4211 89
imp 4184 4212
imp 4213 89
imp 1146 3442
imp 2933 4215
imp 2909 4216
imp 2873 4217
imp 4214 4218
all 4219
all 4220
all 4221
spec 3970 457 4049
spec 4222 127 4223
spec 4182 112 4224
spec 4150 17 4225
spec 4118 5 4226
mp 4086 4227 1709
mp 3371 4228 1709
mp 3369 4229 1709
mp 1348 4230 1709
mp 3345 4231 1709
subst 3234 112 3232 4061 4232
* 5 3263
= 1 3233
* 3244 457
spec 3312 457 3313
* 1 494
= 3233 4238
refl 3231
law 4240
subst 4239 69 3244 3303 4241
subst 3234 4236 4234 4237 4242
subst 4235 3231 4234 4243 4241
* 457 3244
* 494 3246
= 4246 1
* 5 3276
* 494 112
* 17 4249
= 4250 70
= 3226 4238
spec 66 457 1709
spec 4252 17 4253
refl 4248
law 4255
subst 4251 3276 3263 4254 4256
* 5 457
* 4258 17
* 17 494
* 4260 1
* 17 3226
= 4261 4262
spec 3270 457 3271
spec 4263 17 4264
* 457 5
* 4266 17
* 494 17
* 4268 112
= 4269 3278
spec 4252 5 4253
refl 4267
law 4272
subst 4270 4266 4258 4271 4273
= 1 4269
* 4268 1
* 494 70
= 4276 4277
* 902 5
* 4279 1
* 902 59
= 4280 4281
all 4282
spec 86 457 1709
spec 4283 5 4284
spec 4278 17 4285
subst 4275 4267 4245 4286 4273
subst 4247 4267 4259 4274 4287
subst 4247 4259 4248 4265 4288
subst 4247 4248 4234 4257 4289
= 3229 3226
* 457 69
refl 4292
law 4293
subst 4291 69 3244 3303 4294
subst 3230 4245 4234 4290 4295
subst 3230 4234 3231 4244 4296
subst 3230 3231 3232 4233 4297
subst 3228 69 193 1709 4298
mp 3213 3225 4299
mp 3210 1709 4300
intro 4301
gen 4302
mp 3174 3209 4303
intro 4304
dne 4305
mp 3171 1709 4306
intro 4307
gen 4308
mp 3169 3170 4309
intro 4310
dne 4311
mp 3167 1709 4312
intro 4313
gen 4314
mp 3164 3165 4315
intro 4316
dne 4317
mp 3166 1709 4318
intro 4319
gen 4320
mp 3164 3165 4321
intro 4322
dne 4323
mp 37 1709 4324
intro 4325
gen 4326
mp 1310 3162 4327
intro 4328
dne 4329
mp 104 1709 4330
intro 4331
imp 1589 191
imp 1499 4333
= 1887 17
imp 4335 89
all 4336
imp 4337 89
imp 4338 191
= 25 457
imp 4340 89
all 4341
imp 4342 89
= 1177 935
imp 1921 1275
imp 4345 89
imp 4346 89
imp 4344 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4343 4361
imp 4362 89
imp 4339 4363
imp 4364 89
imp 4365 191
imp 4338 4366
all 4367
spec 1300 112 1709
spec 4368 17 4369
spec 4334 1 4370
mp 1305 4371 1709
mp 1427 4372 1709
subst 2748 1 0 4373 3087
spec 4334 5 4370
mp 1305 4375 1709
mp 1402 4376 1709
subst 2708 0 1 4374 4377
mp 104 1709 4378
intro 4379
mp 3149 4332 4380
intro 4381
dne 4382
intro 4383
intro 4384
gen 4385
gen 4386
gen 4387
gen 4388
mp 1433 3148 4389
intro 4390
mp 1268 1709 1709
intro 4392
intro 4393
mp 1295 1709 4394
intro 4395
dne 4396
mp 1267 4397 1709
intro 4398
intro 4399
gen 4400
gen 4401
gen 4402
mp 1301 4391 4403
intro 4404
mp 1173 1709 1709
intro 4406
intro 4407
mp 1175 1709 4408
intro 4409
dne 4410
mp 1034 4411 2444
= 3236 112
= 3237 127
* 2681 494
= 4415 240
* 240 127
* 4417 902
= 4418 457
* 457 240
* 4420 935
= 4421 1
= 1 494
= 2426 1050
imp 4424 89
all 4425
imp 4426 89
+ 1055 935
= 17 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 4427 4433
imp 4434 89
imp 4435 89
imp 1045 4436
imp 4437 89
imp 4438 89
imp 372 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
= 2986 2026
imp 4448 89
all 4449
imp 4450 89
+ 2031 1036
= 17 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4451 4457
imp 4458 89
imp 4459 89
imp 2023 4460
imp 4461 89
imp 4462 89
imp 372 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
= 400 2026
imp 4472 89
all 4473
imp 4474 89
+ 2031 112
= 17 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
imp 4475 4481
imp 4482 89
imp 4483 89
imp 2023 4484
imp 4485 89
imp 4486 89
imp 372 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
= 494 1
imp 4495 4496
imp 4471 4497
= 400 2884
imp 4499 89
all 4500
imp 4501 89
+ 2889 112
= 17 4503
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
imp 4502 4508
imp 4509 89
imp 4510 89
imp 2881 4511
imp 4512 89
imp 4513 89
imp 372 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 104
imp 3440 4523
all 4524
spec 567 1036 1709
spec 4525 457 4526
spec 4498 17 4527
mp 4447 4528 1709
mp 1075 4529 1709
refl 457
law 4531
subst 4423 457 17 4530 4532
* 1 240
* 4534 935
= 4535 112
= 1 457
= 2005 1087
imp 4538 89
all 4539
imp 4540 89
+ 1092 902
= 17 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
imp 1083 4550
imp 4551 89
imp 4552 89
imp 372 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
= 400 1050
imp 4562 89
all 4563
imp 4564 89
+ 1055 112
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 1045 4574
imp 4575 89
imp 4576 89
imp 372 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
= 457 1
imp 4585 4586
imp 4447 4587
imp 4495 104
imp 2933 4589
all 4590
spec 567 935 1709
spec 4591 240 4592
spec 4588 5 4593
mp 4561 4594 1709
mp 1112 4595 1709
refl 240
law 4597
subst 4537 240 5 4596 4598
* 70 935
= 4600 112
= 1 240
= 1023 1323
imp 4603 89
all 4604
imp 4605 89
+ 1328 494
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 1320 4615
imp 4616 89
imp 4617 89
imp 372 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
= 2005 1516
imp 4627 89
all 4628
imp 4629 89
+ 1521 902
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
imp 4638 89
imp 1513 4639
imp 4640 89
imp 4641 89
imp 372 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
= 400 1516
imp 4651 89
all 4652
imp 4653 89
+ 1521 112
= 17 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
imp 4662 89
imp 1513 4663
imp 4664 89
imp 4665 89
imp 372 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 2680
imp 4650 4675
= 400 1087
imp 4677 89
all 4678
imp 4679 89
+ 1092 112
= 17 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 4688 89
imp 1083 4689
imp 4690 89
imp 4691 89
imp 372 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 104
imp 1112 4701
all 4702
spec 567 494 1709
spec 4703 127 4704
spec 4676 1 4705
mp 4626 4706 1709
imp 800 396
all 4708
all 4709
* 261 5
s 4711
= 239 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 127
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 89
imp 4710 4726
imp 4727 89
imp 4728 89
imp 372 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
+ 935 494
= 1035 4738
+ 1 127
+ 1 902
= 4740 4741
= 127 902
imp 4742 4743
+ 1 240
= 4745 13
= 240 5
imp 4746 4747
all 4748
spec 46 112 1709
spec 4749 494 4750
spec 4744 935 4751
+ 1036 127
= 4753 1
+ 1036 902
= 1 4755
refl 4738
law 4757
subst 4756 4738 1036 1709 4758
subst 4754 1036 4738 4759 1709
mp 4739 4752 4760
subst 4737 112 494 4761 1709
mp 2734 4707 4762
refl 127
law 4764
subst 4602 127 1 4763 4765
subst 4601 1 127 4766 1709
subst 4536 5 240 4599 4767
subst 4422 17 457 4533 4768
intro 4769
mp 1148 1709 1709
intro 4771
intro 4772
mp 1150 1709 4773
intro 4774
dne 4775
mp 1148 4770 4776
intro 4777
intro 2644
intro 4779
mp 1150 1709 4780
intro 4781
dne 4782
mp 1146 4778 4783
intro 4784
mp 1151 1709 1709
intro 4786
intro 4787
mp 1153 1709 4788
intro 4789
dne 4790
mp 1151 4785 4791
intro 4792
mp 1112 1709 1709
intro 4794
intro 4795
mp 1153 1709 4796
intro 4797
dne 4798
mp 1112 4793 4799
intro 4800
mp 1154 1709 1709
intro 4802
intro 4803
mp 1156 1709 4804
intro 4805
dne 4806
mp 1154 4801 4807
intro 4808
mp 1075 1709 1709
intro 4810
intro 4811
mp 1156 1709 4812
intro 4813
dne 4814
mp 1075 4809 4815
intro 4816
mp 1157 1709 1709
intro 4818
intro 4819
mp 1159 1709 4820
intro 4821
dne 4822
mp 1157 4817 4823
intro 4824
mp 1037 1709 1709
intro 4826
intro 4827
mp 1159 1709 4828
intro 4829
dne 4830
mp 1037 4825 4831
intro 4832
mp 1160 4833 1709
mp 4419 1709 4834
intro 4835
gen 4836
mp 1162 1709 4837
intro 4838
dne 4839
mp 4416 1709 4840
intro 4841
gen 4842
mp 1165 1709 4843
intro 4844
dne 4845
mp 4414 1709 4846
intro 4847
gen 4848
mp 1168 1709 4849
intro 4850
dne 4851
mp 4413 1709 4852
intro 4853
gen 4854
mp 1171 4412 4855
intro 4856
dne 4857
intro 4858
intro 4859
intro 4860
intro 4861
intro 4862
gen 4863
gen 4864
gen 4865
gen 4866
gen 4867
gen 4868
gen 4869
mp 1263 4405 4870
intro 4871
imp 493 592
all 4873
imp 1020 4874
all 4875
imp 424 592
all 4877
ind 1020
spec 426 1 1709
mp 424 4880 1709
subst 2748 1 51 4881 3087
spec 432 0 1709
subst 592 51 1 4882 4883
intro 4884
gen 4885
mp 4878 4879 4886
= 169 1022
imp 4888 89
all 4889
imp 4890 89
imp 4891 396
all 4892
all 4893
s 241
* 4895 5
s 4896
= 400 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 112
= 17 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
imp 4910 89
imp 4894 4911
imp 4912 89
imp 4913 89
imp 372 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
= 5 266
imp 4923 89
imp 1146 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4922 4929
spec 538 5 1709
spec 4930 1 4931
mp 493 4932 1709
subst 2683 5 529 1709 2744
= 428 261
imp 4935 89
all 4936
imp 4937 89
= 428 238
imp 4939 89
all 4940
imp 4941 89
= 428 246
imp 4943 89
all 4944
imp 4945 89
imp 592 4946
imp 4942 4947
spec 599 168 1709
spec 4948 1 4949
spec 432 17 1709
mp 4938 4950 4951
imp 1146 592
spec 4953 1 1709
mp 528 4954 1709
mp 592 4952 4955
subst 592 529 5 4934 4956
intro 4957
mp 530 1709 1709
intro 4959
intro 4960
mp 532 1709 4961
intro 4962
dne 4963
mp 530 4958 4964
intro 4965
mp 528 1709 1709
intro 4967
intro 4968
mp 532 1709 4969
intro 4970
dne 4971
mp 528 4966 4972
intro 4973
mp 533 4974 1709
mp 588 1709 4975
intro 4976
gen 4977
mp 535 4933 4978
intro 4979
dne 4980
intro 4981
gen 4982
intro 4983
gen 4984
mp 4876 4887 4985
mp 1021 4872 4986
intro 4987
imp 493 89
all 4989
imp 4990 89
imp 1017 4991
all 4992
imp 424 89
all 4994
imp 4995 89
ind 1017
spec 4994 51 1709
mp 584 4998 1709
intro 4999
mp 4996 4997 5000
imp 4922 89
all 5002
imp 5003 89
spec 5002 58 1709
* 241 112
s 5006
+ 5007 1
= 5008 4897
imp 5009 89
all 5010
imp 5011 89
+ 4902 5006
= 17 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
imp 5020 89
imp 4894 5021
imp 5022 89
imp 5023 89
imp 372 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 528 5032
spec 1013 5 1709
spec 5033 1 5034
mp 984 5035 1709
mp 1011 5005 5036
intro 5037
mp 5004 1709 5038
intro 5039
gen 5040
mp 1016 1709 5041
intro 5042
dne 5043
intro 5044
gen 5045
mp 4993 5001 5046
mp 1018 4988 5047
intro 5048
* 241 127
s 5050
+ 5051 1
= 5052 4897
imp 5053 89
all 5054
imp 5055 89
+ 4902 5050
= 17 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5056 5062
imp 5063 89
imp 5064 89
imp 4894 5065
imp 5066 89
imp 5067 89
imp 372 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
= 169 1222
imp 5077 89
all 5078
imp 5079 89
imp 5080 396
all 5081
all 5082
* 458 240
s 5084
+ 5085 1
s 458
* 5087 5
s 5088
= 5086 5089
imp 5090 89
all 5091
imp 5092 89
* 1 5089
+ 5094 5084
= 17 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5093 5100
imp 5101 89
imp 5102 89
imp 5083 5103
imp 5104 89
imp 5105 89
imp 372 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
= 7 685
imp 5115 89
all 5116
imp 5117 89
* 1 685
+ 5119 5
= 457 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
imp 5127 307
imp 5080 5128
all 5129
all 5130
imp 5131 89
imp 5102 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
s 1022
* 5140 5
s 5141
= 400 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 112
= 17 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
= 169 1187
imp 5156 89
all 5157
imp 5158 89
imp 815 307
imp 5159 5160
all 5161
all 5162
imp 5163 89
imp 5155 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
* 261 17
= 935 904
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 901 5178
imp 5179 89
imp 5180 307
imp 895 5181
all 5182
all 5183
imp 5184 89
imp 891 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
all 5193
all 5194
spec 927 5 1709
spec 5195 1 5196
spec 925 261 5197
spec 5172 5173 5198
imp 5159 396
all 5200
all 5201
* 1022 457
s 5203
+ 5204 1
= 5205 5142
imp 5206 89
all 5207
imp 5208 89
+ 5147 5203
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 89
imp 5202 5218
imp 5219 89
imp 5220 89
imp 372 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
= 169 1321
imp 5230 89
all 5231
imp 5232 89
imp 5233 396
all 5234
all 5235
* 1222 494
s 5237
+ 5238 1
s 1222
* 5240 5
s 5241
= 5239 5242
imp 5243 89
all 5244
imp 5245 89
* 1 5242
+ 5247 5237
= 17 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 5246 5253
imp 5254 89
imp 5255 89
imp 5236 5256
imp 5257 89
imp 5258 89
imp 372 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
= 112 365
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 363 5272
imp 5273 89
= 240 300
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 298 5279
imp 5280 89
= 240 388
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 386 5286
imp 5287 89
imp 5281 5288
imp 5159 5289
all 5290
all 5291
= 112 5210
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5209 5297
imp 5298 89
imp 5299 89
imp 5292 5300
imp 5301 89
imp 5302 89
imp 5274 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
spec 5265 5 1709
spec 5306 1 1709
* 51 112
s 5311
= 357 5312
imp 5313 89
all 5314
imp 5315 89
* 1 5312
+ 5317 51
= 127 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5316 5323
imp 5324 89
= 428 458
imp 5326 89
all 5327
imp 5328 89
= 428 1022
imp 5330 89
all 5331
imp 5332 89
* 51 127
s 5334
= 7 5335
imp 5336 89
all 5337
imp 5338 89
* 1 5335
+ 5340 5
= 240 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5339 5346
imp 5347 89
* 51 17
s 5349
= 7 5350
imp 5351 89
all 5352
imp 5353 89
* 1 5350
+ 5355 5
= 112 5356
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
imp 5354 5361
imp 5362 89
imp 5348 5363
imp 5333 5364
spec 5130 0 1709
spec 5365 51 5366
spec 432 240 1709
mp 5329 5367 5368
mp 5325 5369 1709
mp 372 1709 5370
= 5 494
imp 5372 89
* 380 240
s 5374
= 379 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 377
= 457 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
+ 380 1
= 5389 1222
imp 5390 89
all 5391
imp 5392 89
s 261
+ 5394 1
= 5395 1187
imp 5396 89
all 5397
imp 5398 89
* 5394 457
s 5400
= 7 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 5
= 494 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
* 5394 127
s 5415
= 7 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 5
= 240 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
imp 5414 5429
imp 5399 5430
imp 911 5127
imp 5233 5432
all 5433
spec 5434 6 1709
spec 5431 58 5435
= 400 5
imp 5437 89
all 5438
imp 5439 89
= 5395 6
imp 5441 89
all 5442
imp 5443 89
imp 5440 5444
spec 175 6 1709
spec 5445 494 5446
mp 1116 5447 1709
mp 5393 5436 5448
= 400 935
imp 5450 89
all 5451
imp 5452 89
* 261 457
s 5454
= 7 5455
imp 5456 89
all 5457
imp 5458 89
* 1 5455
+ 5460 5
= 494 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5459 5466
imp 5467 89
+ 4712 1
= 5469 5401
imp 5470 89
all 5471
imp 5472 89
+ 5406 4711
= 494 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5473 5479
imp 5480 89
imp 5468 5481
imp 5453 5482
* 380 494
s 5484
= 379 5485
imp 5486 89
all 5487
imp 5488 89
* 1 5485
+ 5490 377
= 902 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5489 5496
imp 5497 89
imp 911 5498
imp 1218 5499
all 5500
spec 5501 5 1709
spec 5483 1 5502
mp 1116 5503 1709
all 5434
= 169 1514
imp 5506 89
all 5507
imp 5508 89
imp 5509 945
all 5510
all 5511
= 400 1187
imp 5513 89
all 5514
imp 5515 89
imp 348 5468
imp 5516 5517
imp 5512 5518
= 169 1085
imp 5520 89
all 5521
imp 5522 89
* 168 935
s 5524
= 7 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 5
= 1036 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 911
imp 5523 5539
all 5540
all 5541
imp 5127 911
imp 5233 5543
imp 5542 5544
all 5545
* 168 1036
s 5547
= 7 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 5
= 1179 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
imp 5561 944
imp 800 5562
all 5563
all 5564
imp 815 944
imp 952 5566
imp 5565 5567
all 5568
all 5569
* 168 1179
s 5571
= 7 5572
imp 5573 89
all 5574
imp 5575 89
* 1 5572
+ 5577 5
= 1084 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
= 1036 808
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 806 5590
imp 5591 89
imp 5585 5592
imp 800 5593
all 5594
all 5595
= 902 856
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 854 5601
imp 5602 89
imp 5603 5538
imp 952 5604
imp 5596 5605
all 5606
all 5607
all 5608
* 168 1084
s 5610
= 7 5611
imp 5612 89
all 5613
imp 5614 89
* 1 5611
+ 5616 5
= 1047 5617
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
imp 5615 5622
imp 5623 89
imp 5624 815
imp 800 5625
all 5626
all 5627
imp 959 5561
imp 952 5629
imp 5628 5630
all 5631
all 5632
all 5633
all 5634
= 1076 937
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 934 5640
imp 5641 89
imp 5642 815
imp 800 5643
all 5644
all 5645
= 1084 808
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 806 5651
imp 5652 89
imp 959 5653
imp 952 5654
imp 5646 5655
all 5656
all 5657
all 5658
all 5659
all 5660
spec 968 240 1709
spec 5661 127 5662
spec 5635 112 5663
spec 5609 17 5664
spec 5570 1022 5665
spec 5546 5 5666
spec 5519 1 5667
mp 5505 5668 1709
mp 5080 5669 1709
mp 307 5670 1709
mp 5127 5504 5671
mp 5388 5449 5672
intro 5673
= 25 902
imp 5675 89
all 5676
imp 5677 89
imp 2708 89
imp 5679 5440
imp 121 5680
spec 210 5 1709
spec 5681 494 5682
= 400 6
imp 5684 89
all 5685
imp 5686 89
imp 5687 121
spec 615 5 1709
spec 5688 494 5689
mp 5080 5690 1709
mp 5678 5683 5691
mp 5373 5692 1709
mp 1116 5674 5693
mp 395 1709 5694
intro 5695
* 6 17
s 5697
+ 5698 1
s 6
* 5700 127
s 5701
= 5699 5702
imp 5703 89
all 5704
imp 5705 89
* 1 5702
+ 5707 5697
= 240 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 5706 5713
imp 5714 89
subst 2683 5 494 1709 2744
+ 1189 1
s 1187
* 5718 127
s 5719
= 5717 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 1188
= 240 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
* 1222 112
s 5734
= 7 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 5
= 127 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
= 1023 5735
imp 5749 89
all 5750
imp 5751 89
+ 5740 494
= 127 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5752 5758
imp 5759 89
* 1187 127
s 5761
= 2005 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 902
= 240 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
= 7 5762
imp 5776 89
all 5777
imp 5778 89
+ 5767 5
= 240 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
imp 5787 4496
imp 5775 5788
* 1321 240
s 5790
= 169 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 17
= 457 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
= 7 5791
imp 5805 89
all 5806
imp 5807 89
+ 5796 5
= 457 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5808 5814
imp 5815 89
imp 5816 104
imp 5804 5817
all 5818
= 169 5455
imp 5820 89
all 5821
imp 5822 89
+ 5460 17
= 494 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5823 5829
imp 5830 89
imp 5468 104
imp 5831 5832
all 5833
all 5834
= 902 329
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 327 5840
imp 5841 89
= 902 341
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 340 5847
imp 5848 89
imp 5849 104
imp 5842 5850
all 5851
all 5852
all 5853
spec 354 112 1709
spec 5854 17 5855
spec 5835 494 5856
spec 5819 457 5857
spec 5789 1 5858
* 1222 240
s 5860
= 1023 5861
imp 5862 89
all 5863
imp 5864 89
* 1 5861
+ 5866 494
= 457 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5865 5872
imp 5873 89
= 2005 1222
imp 5875 89
all 5876
imp 5877 89
= 2426 1187
imp 5879 89
all 5880
imp 5881 89
* 1187 457
s 5883
= 7 5884
imp 5885 89
all 5886
imp 5887 89
* 1 5884
+ 5889 5
= 494 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5888 5895
imp 5896 89
imp 5897 5787
imp 5882 5898
spec 5434 494 1709
spec 5899 457 5900
spec 92 1022 1709
mp 5878 5901 5902
mp 5874 5903 1709
mp 5760 5859 5904
= 169 729
imp 5906 89
all 5907
imp 5908 89
* 1 729
+ 5910 17
= 240 5911
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
subst 5918 5 494 1709 1709
mp 5748 5905 5919
subst 5733 457 1 5920 1709
subst 5715 494 5 5716 5921
mp 395 1709 5922
intro 5923
mp 5373 5696 5924
intro 5925
dne 5926
intro 5927
intro 5928
gen 5929
gen 5930
mp 5083 1709 5931
mp 5102 5932 1709
intro 5933
mp 5105 5371 5934
intro 5935
mp 5108 5310 5936
intro 5937
mp 5308 5309 5938
intro 5939
intro 5940
mp 5131 1709 1709
intro 5942
intro 5943
mp 5133 1709 5944
intro 5945
dne 5946
mp 5131 5941 5947
intro 5948
mp 5102 1709 1709
intro 5950
intro 5951
mp 5133 1709 5952
intro 5953
dne 5954
mp 5102 5949 5955
intro 5956
mp 5134 5957 1709
mp 5267 1709 5958
intro 5959
gen 5960
mp 5136 1709 5961
intro 5962
dne 5963
mp 5229 1709 5964
intro 5965
gen 5966
mp 5139 5199 5967
intro 5968
dne 5969
intro 5970
mp 891 1709 1709
intro 5972
intro 5973
mp 974 1709 5974
intro 5975
dne 5976
mp 891 5971 5977
intro 5978
mp 972 1709 1709
intro 5980
intro 5981
mp 974 1709 5982
intro 5983
dne 5984
mp 972 5979 5985
intro 5986
mp 975 1709 1709
intro 5988
intro 5989
mp 977 1709 5990
intro 5991
dne 5992
mp 975 5987 5993
intro 5994
mp 372 1709 1709
intro 5996
intro 5997
mp 977 1709 5998
intro 5999
dne 6000
mp 372 5995 6001
intro 6002
mp 978 6003 1709
mp 5114 1709 6004
intro 6005
gen 6006
mp 980 1709 6007
intro 6008
dne 6009
mp 5076 1709 6010
intro 6011
gen 6012
mp 983 1709 6013
intro 6014
dne 6015
intro 6016
gen 6017
gen 6018
mp 1014 5049 6019
intro 6020
* 261 494
s 6022
= 7 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 5
= 902 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
imp 6036 89
all 6037
imp 944 89
all 6039
imp 6040 89
= 1036 300
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 298 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
all 6051
spec 455 457 1709
spec 6052 240 6053
spec 6041 5 6054
= 169 6023
imp 6056 89
all 6057
imp 6058 89
+ 6028 17
= 902 6060
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
imp 6059 6065
imp 6066 89
* 238 902
s 6068
= 7 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 5
= 935 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
= 169 688
imp 6083 89
all 6084
imp 6085 89
* 1 688
+ 6087 17
= 457 6088
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
imp 6086 6093
imp 6094 89
= 7 688
imp 6096 89
all 6097
imp 6098 89
+ 6087 5
= 457 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
* 238 457
s 6108
= 169 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 17
= 494 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
= 7 6109
imp 6123 89
all 6124
imp 6125 89
+ 6114 5
= 494 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6126 6132
imp 6133 89
imp 6134 104
imp 6122 6135
* 241 494
s 6137
= 169 6138
imp 6139 89
all 6140
imp 6141 89
* 1 6138
+ 6143 17
= 902 6144
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
imp 6142 6149
imp 6150 89
= 7 6138
imp 6152 89
all 6153
imp 6154 89
+ 6143 5
= 902 6156
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
imp 6155 6161
imp 6162 89
imp 6163 104
imp 6151 6164
all 6165
* 261 902
s 6167
= 169 6168
imp 6169 89
all 6170
imp 6171 89
* 1 6168
+ 6173 17
= 935 6174
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
imp 6172 6179
imp 6180 89
= 7 6168
imp 6182 89
all 6183
imp 6184 89
+ 6173 5
= 935 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6185 6191
imp 6192 89
imp 6193 104
imp 6181 6194
all 6195
all 6196
= 1036 329
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 327 6202
imp 6203 89
= 1036 341
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 340 6209
imp 6210 89
imp 6211 104
imp 6204 6212
all 6213
all 6214
all 6215
spec 354 240 1709
spec 6216 127 6217
spec 6197 17 6218
spec 6166 1 6219
spec 6136 5 6220
= 400 127
imp 6222 89
all 6223
imp 6224 89
= 239 240
imp 6226 89
all 6227
imp 6228 89
imp 6082 6134
imp 6229 6230
imp 895 5539
all 6232
spec 6233 17 1709
spec 6231 1 6234
mp 6225 6235 1709
mp 6036 6236 1709
mp 6107 6221 6237
mp 6095 6238 1709
subst 6082 1 5 6239 1709
mp 6067 1709 6240
intro 6241
gen 6242
mp 6038 6055 6243
intro 6244
dne 6245
intro 6246
intro 6247
intro 6248
gen 6249
gen 6250
gen 6251
gen 6252
gen 6253
gen 6254
gen 6255
mp 969 6021 6256
intro 6257
imp 672 631
imp 592 6259
all 6260
+ 240 17
+ 6262 1
= 6263 5
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
imp 6270 89
imp 592 6271
imp 6272 89
imp 6273 89
all 6274
+ 1312 1
= 6276 5
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 634 6281
imp 6282 89
imp 6283 89
imp 592 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
spec 644 113 1709
spec 6289 5 6290
imp 944 307
imp 498 6292
all 6293
all 6294
imp 6295 89
imp 551 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 911 863
imp 895 6305
all 6306
all 6307
imp 6308 89
all 6309
+ 240 1
= 6311 5
imp 6312 89
all 6313
imp 6314 89
imp 3158 631
imp 592 6316
all 6317
= 1030 5
imp 6319 89
all 6320
imp 6321 89
imp 944 863
imp 498 6323
all 6324
all 6325
imp 6326 89
all 6327
imp 6328 89
imp 6322 6329
imp 6318 6330
imp 592 6331
imp 5538 863
imp 800 6333
all 6334
all 6335
imp 6336 89
all 6337
imp 6338 89
imp 2419 6339
imp 634 6340
imp 592 6341
all 6342
= 2867 5
imp 6344 89
all 6345
imp 6346 89
= 1179 808
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 806 6352
imp 6353 89
imp 6354 863
imp 800 6355
all 6356
all 6357
imp 6358 89
all 6359
imp 6360 89
imp 6347 6361
imp 634 6362
imp 592 6363
all 6364
all 6365
spec 876 127 1709
spec 6366 112 6367
spec 6343 17 6368
spec 6332 1 6369
mp 592 6370 1709
mp 6261 6371 1709
= 6311 6262
imp 6373 89
all 6374
imp 6375 89
= 1030 1312
imp 6377 89
all 6378
imp 6379 89
imp 6280 6322
imp 6380 6381
= 2415 17
imp 6383 89
all 6384
imp 6385 89
imp 108 2419
imp 6386 6387
all 6388
+ 127 5
spec 125 127 1709
spec 6389 6390 6391
spec 6382 1 6392
= 6390 6390
spec 6374 5 1709
refl 6390
law 6396
mp 6394 6395 6397
intro 6398
mp 6376 6393 6399
mp 6267 6400 1709
mp 6315 6372 6401
imp 5538 307
imp 1116 6403
all 6404
all 6405
imp 6406 89
imp 2182 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
= 239 5007
imp 6416 89
all 6417
imp 6418 89
* 1 5007
+ 6420 127
= 5 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
= 127 5120
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 5118 6433
imp 6434 89
= 112 5120
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 5118 6440
imp 6441 89
imp 6435 6442
imp 498 6443
all 6444
all 6445
imp 6446 89
imp 6428 6447
imp 6448 89
imp 6449 89
all 6450
imp 3158 720
imp 592 6452
all 6453
= 8 457
imp 6455 89
all 6456
imp 6457 89
imp 6458 786
imp 592 6459
all 6460
* 458 127
s 6462
= 169 6463
imp 6464 89
all 6465
imp 6466 89
* 1 6463
+ 6468 17
= 5 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6467 6474
imp 6475 89
= 240 808
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 806 6481
imp 6482 89
imp 6483 822
imp 1116 6484
all 6485
all 6486
imp 6487 89
imp 6476 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 627 6493
imp 6461 6494
imp 782 6495
imp 627 676
imp 592 6497
all 6498
= 5 6088
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6086 6504
imp 6505 89
= 457 904
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 901 6511
imp 6512 89
= 112 904
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 901 6518
imp 6519 89
imp 6513 6520
imp 800 6521
all 6522
all 6523
imp 6524 89
imp 6506 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 672 6530
imp 6499 6531
imp 668 6532
all 6533
spec 838 1 1709
spec 837 5 6535
spec 6534 112 6536
spec 6496 17 6537
mp 588 6538 1709
mp 6454 6539 1709
= 6276 17
imp 6541 89
all 6542
imp 6543 89
= 113 1312
imp 6545 89
all 6546
imp 6547 89
= 128 3370
imp 6549 89
all 6550
imp 6551 89
+ 3370 1
= 6553 5
imp 6554 89
all 6555
imp 6556 89
imp 6557 848
imp 6552 6558
= 6311 17
imp 6560 89
all 6561
imp 6562 89
imp 108 6315
imp 6563 6564
all 6565
spec 125 17 1709
spec 6566 6262 6567
spec 6559 5 6568
+ 17 240
= 6570 6262
spec 6546 240 1709
+ 1 112
= 113 6573
spec 15 17 1709
spec 6574 240 6575
mp 6571 6572 6576
intro 6577
mp 6548 6569 6578
mp 6544 6579 1709
mp 117 6540 6580
= 1887 1627
imp 6582 89
all 6583
imp 6584 89
+ 1632 457
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6585 6591
imp 6592 89
imp 5561 307
imp 1622 6594
all 6595
all 6596
imp 6597 89
imp 6593 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
spec 6604 1 1709
imp 944 6442
imp 498 6608
all 6609
all 6610
imp 6611 89
imp 6428 6612
imp 6613 89
spec 6410 17 1709
mp 6428 1709 1709
= 400 902
imp 6617 89
all 6618
imp 6619 89
= 240 5461
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 5459 6625
imp 6626 89
= 127 5461
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
imp 5459 6632
imp 6633 89
imp 6627 6634
imp 6620 6635
= 240 904
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 901 6641
imp 6642 89
imp 6513 6643
imp 1622 6644
all 6645
spec 6646 5 1709
spec 6636 1 6647
mp 498 6648 1709
* 261 935
s 6650
= 7 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 5
= 1036 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
imp 6664 6627
imp 6620 6665
imp 5561 6513
imp 1622 6667
all 6668
spec 6669 5 1709
spec 6666 1 6670
mp 498 6671 1709
mp 944 6672 1709
mp 6435 6649 6673
intro 6674
intro 6675
gen 6676
gen 6677
mp 6611 6616 6678
intro 6679
mp 6614 6615 6680
intro 6681
mp 6412 6607 6682
intro 6683
intro 6684
mp 6446 1709 1709
intro 6686
intro 6687
mp 6448 1709 6688
intro 6689
dne 6690
mp 6446 6685 6691
intro 6692
intro 6616
intro 6694
mp 6448 1709 6695
intro 6696
dne 6697
mp 6428 6693 6698
intro 6699
mp 6449 6700 1709
mp 6606 1709 6701
intro 6702
gen 6703
mp 6451 6581 6704
intro 6705
dne 6706
mp 6415 1709 6707
intro 6708
gen 6709
mp 6310 6402 6710
intro 6711
dne 6712
intro 6713
mp 6267 1709 1709
intro 6715
intro 6716
mp 6269 1709 6717
intro 6718
dne 6719
mp 6267 6714 6720
intro 6721
mp 6261 1709 1709
intro 6723
intro 6724
mp 6269 1709 6725
intro 6726
dne 6727
mp 6261 6722 6728
intro 6729
mp 6270 1709 1709
intro 6731
intro 6732
mp 6272 1709 6733
intro 6734
dne 6735
mp 6270 6730 6736
intro 6737
mp 592 1709 1709
intro 6739
intro 6740
mp 6272 1709 6741
intro 6742
dne 6743
mp 592 6738 6744
intro 6745
mp 6273 6746 1709
mp 6304 1709 6747
intro 6748
gen 6749
mp 6275 6291 6750
intro 6751
dne 6752
gen 6753
gen 6754
gen 6755
gen 6756
mp 928 6258 6757
intro 6758
= 169 127
imp 6760 89
all 6761
imp 6762 89
imp 911 6442
imp 6763 6764
all 6765
all 6766
imp 6767 89
all 6768
imp 6769 89
imp 627 6770
all 6771
= 25 17
imp 6773 89
all 6774
imp 6775 89
spec 6771 5 1709
spec 92 5 1709
mp 6776 6777 6778
intro 6779
= 169 238
imp 6781 89
all 6782
imp 6783 89
imp 6784 6764
all 6785
all 6786
imp 6787 89
all 6788
imp 6789 89
imp 727 6790
imp 6771 6791
all 6792
imp 376 864
all 6794
all 6795
imp 6796 89
all 6797
imp 6798 89
imp 1715 6799
ind 6771
= 0 300
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 298 6806
imp 6807 89
imp 5127 6808
imp 376 6809
all 6810
all 6811
spec 6797 0 1709
= 169 17
imp 6814 89
all 6815
imp 6816 89
spec 181 5 1709
imp 97 5440
imp 1855 6819
= 239 17
imp 6821 89
all 6822
imp 6823 89
= 239 5
imp 6825 89
all 6826
imp 6827 89
imp 108 6828
imp 6824 6829
all 6830
spec 125 6 1709
spec 6831 0 6832
spec 6820 5 6833
mp 376 6834 1709
spec 97 5 1709
mp 1715 6835 6836
mp 6817 6818 6837
intro 6838
dne 6839
intro 6840
intro 6841
gen 6842
gen 6843
mp 6812 6813 6844
intro 6845
intro 6846
mp 6800 6801 6847
mp 627 1709 1709
= 169 241
imp 6850 89
all 6851
imp 6852 89
imp 944 822
imp 6853 6854
all 6855
all 6856
imp 6857 89
all 6858
imp 6859 89
imp 5468 89
all 6861
imp 911 89
all 6863
imp 6864 89
= 935 300
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 298 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
all 6875
spec 455 240 1709
spec 6876 127 6877
spec 6865 5 6878
imp 5538 6520
imp 462 6880
all 6881
all 6882
imp 6883 89
all 6884
imp 6885 89
* 238 240
s 6887
= 169 6888
imp 6889 89
all 6890
imp 6891 89
* 1 6888
+ 6893 17
= 5 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6892 6899
imp 6900 89
imp 6643 6520
imp 895 6902
all 6903
all 6904
imp 6905 89
imp 6901 6906
imp 6907 89
imp 6908 89
all 6909
= 428 240
imp 6911 89
all 6912
imp 6913 89
= 59 457
imp 6915 89
all 6916
imp 6917 89
imp 3158 6918
imp 592 6919
all 6920
* 241 457
s 6922
= 169 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 17
= 5 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
= 457 937
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 934 6941
imp 6942 89
= 112 937
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 934 6948
imp 6949 89
imp 6943 6950
imp 498 6951
all 6952
all 6953
imp 6954 89
imp 6936 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 3158 6960
imp 6921 6961
imp 6914 6962
= 428 457
imp 6964 89
all 6965
imp 6966 89
= 59 494
imp 6968 89
all 6969
imp 6970 89
imp 627 6971
imp 592 6972
all 6973
= 5 6060
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6059 6979
imp 6980 89
= 494 5531
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 5529 6986
imp 6987 89
= 112 5531
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 5529 6993
imp 6994 89
imp 6988 6995
imp 800 6996
all 6997
all 6998
imp 6999 89
imp 6981 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 6458 7005
imp 6974 7006
imp 6967 7007
all 7008
= 902 808
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 806 7014
imp 7015 89
imp 7016 822
imp 800 7017
all 7018
all 7019
imp 7020 89
imp 796 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 627 7026
imp 789 7027
imp 782 7028
all 7029
all 7030
spec 838 5 1709
spec 7031 112 7032
spec 7009 17 7033
spec 6963 1 7034
mp 668 7035 1709
= 8 494
imp 7037 89
all 7038
imp 7039 89
imp 7040 6918
imp 592 7041
spec 7042 1 1709
mp 592 7043 1709
= 25 240
imp 7045 89
all 7046
imp 7047 89
imp 6315 108
imp 7048 7049
spec 125 1 1709
spec 124 112 7051
spec 7050 240 7052
mp 672 7053 1709
mp 2092 7054 1709
mp 6458 7044 7055
intro 7056
intro 7057
gen 7058
mp 679 7036 7059
= 2415 127
imp 7061 89
all 7062
imp 7063 89
imp 6347 108
imp 5678 7065
spec 124 457 7051
spec 7066 112 7067
* 238 494
s 7069
= 7 7070
imp 7071 89
all 7072
imp 7073 89
* 1 7070
+ 7075 5
= 902 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7074 7081
imp 7082 89
= 8 902
imp 7084 89
all 7085
imp 7086 89
imp 7083 7087
= 8 935
imp 7089 89
all 7090
imp 7091 89
imp 944 7092
all 7093
= 8 1036
imp 7095 89
all 7096
imp 7097 89
imp 6048 7098
all 7099
all 7100
spec 843 457 1709
spec 7101 240 7102
spec 7094 17 7103
spec 7088 1 7104
mp 5468 7105 1709
mp 7040 7068 7106
mp 7064 7107 1709
mp 672 7060 7108
imp 5561 6950
imp 4891 7110
all 7111
all 7112
imp 7113 89
all 7114
imp 7115 89
spec 7114 1 1709
= 5 240
imp 7118 89
= 400 494
imp 7120 89
all 7121
imp 7122 89
= 457 6186
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 6185 7128
imp 7129 89
= 127 6186
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 6185 7135
imp 7136 89
imp 7130 7137
imp 7123 7138
= 240 5531
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 5529 7144
imp 7145 89
imp 6988 7146
imp 1116 7147
all 7148
spec 7149 5 1709
spec 7139 1 7150
mp 895 7151 1709
* 261 1036
s 7153
= 7 7154
imp 7155 89
all 7156
imp 7157 89
* 1 7154
+ 7159 5
= 1179 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7158 7165
imp 7166 89
imp 7167 7130
imp 7123 7168
imp 5585 6988
imp 1116 7170
all 7171
spec 7172 5 1709
spec 7169 1 7173
mp 895 7174 1709
mp 5538 7175 1709
mp 6643 7152 7176
intro 7177
spec 5681 240 5682
spec 5688 240 5689
mp 462 7180 1709
mp 4343 7179 7181
mp 7119 7182 1709
mp 895 7178 7183
mp 6520 1709 7184
intro 7185
* 6 902
s 7187
= 169 7188
imp 7189 89
all 7190
imp 7191 89
* 1 7188
+ 7193 17
= 127 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7192 7199
imp 7200 89
subst 2683 5 240 1709 2744
* 458 935
s 7203
= 7 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 5
= 1036 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
* 1022 902
s 7218
= 7 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 5
= 127 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
= 239 7204
imp 7233 89
all 7234
imp 7235 89
+ 7209 127
= 1036 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
* 1022 1036
s 7245
= 1046 7246
imp 7247 89
all 7248
imp 7249 89
* 1 7246
+ 7251 240
= 1179 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7250 7257
imp 7258 89
= 7 7246
imp 7260 89
all 7261
imp 7262 89
+ 7251 5
= 1179 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
imp 7271 3235
imp 7259 7272
* 1222 1179
s 7274
= 169 7275
imp 7276 89
all 7277
imp 7278 89
* 1 7275
+ 7280 17
= 1084 7281
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
imp 7279 7286
imp 7287 89
= 7 7275
imp 7289 89
all 7290
imp 7291 89
+ 7280 5
= 1084 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 7300 104
imp 7288 7301
all 7302
* 261 1084
s 7304
= 169 7305
imp 7306 89
all 7307
imp 7308 89
* 1 7305
+ 7310 17
= 1047 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7309 7316
imp 7317 89
= 7 7305
imp 7319 89
all 7320
imp 7321 89
+ 7310 5
= 1047 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7322 7328
imp 7329 89
imp 7330 104
imp 7318 7331
all 7332
all 7333
= 1076 329
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 327 7339
imp 7340 89
= 1076 341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 340 7346
imp 7347 89
imp 7348 104
imp 7341 7349
all 7350
all 7351
all 7352
spec 354 935 1709
spec 7353 902 7354
spec 7334 240 7355
spec 7303 112 7356
spec 7273 1 7357
mp 7244 7358 1709
mp 7217 7359 1709
subst 7232 112 1 7360 1709
intro 7361
* 6 1036
s 7363
= 169 7364
imp 7365 89
all 7366
imp 7367 89
* 1 7364
+ 7369 17
= 1179 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
imp 7368 7375
imp 7376 89
subst 4537 240 5 7202 4598
subst 7377 5 240 7378 1709
mp 7217 7362 7379
subst 7201 240 5 7202 7380
mp 6520 1709 7381
intro 7382
mp 7119 7186 7383
intro 7384
dne 7385
intro 7386
intro 7387
gen 7388
gen 7389
mp 6883 7117 7390
intro 7391
intro 7392
mp 6905 1709 1709
intro 7394
intro 7395
mp 6907 1709 7396
intro 7397
dne 7398
mp 6905 7393 7399
intro 7400
mp 6901 1709 1709
intro 7402
intro 7403
mp 6907 1709 7404
intro 7405
dne 7406
mp 6901 7401 7407
intro 7408
mp 6908 7409 1709
mp 7116 1709 7410
intro 7411
gen 7412
mp 6910 7109 7413
intro 7414
dne 7415
mp 6886 1709 7416
intro 7417
gen 7418
mp 6862 6879 7419
intro 7420
dne 7421
mp 6860 1709 7422
intro 7423
gen 7424
mp 6769 6849 7425
intro 7426
dne 7427
intro 7428
= 25 168
imp 7430 89
all 7431
imp 7432 89
imp 186 108
imp 7433 7434
spec 124 193 7051
spec 7435 17 7436
spec 102 1 1709
mp 102 7437 7438
mp 727 7439 1709
mp 627 7429 7440
intro 7441
intro 7442
gen 7443
mp 6793 6848 7444
mp 6772 6780 7445
intro 7446
intro 7447
intro 7448
gen 7449
gen 7450
gen 7451
gen 7452
mp 877 6759 7453
intro 7454
mp 304 1709 1709
intro 7456
intro 7457
mp 306 1709 7458
intro 7459
dne 7460
+ 5 299
= 7462 127
spec 7046 299 1709
* 5 323
+ 17 7465
= 7466 1
subst 4602 127 300 1709 4765
= 25 42
spec 15 5 1709
spec 7469 299 7470
subst 7467 300 127 7468 7471
mp 7463 7464 7472
intro 7473
mp 7048 1709 7474
intro 7475
gen 7476
mp 303 7461 7477
intro 7478
dne 7479
intro 7480
gen 7481
gen 7482
gen 7483
gen 7484
mp 844 7455 7485
intro 7486
= 7 127
imp 7488 89
all 7489
imp 7490 89
* 6 240
s 7492
* 7493 1
* 6888 17
s 7495
= 7494 7496
imp 7497 89
all 7498
imp 7499 89
imp 7491 7500
all 7501
imp 7502 89
all 7503
imp 204 676
imp 592 7505
all 7506
* 6 457
s 7508
* 7509 1
* 5455 17
s 7511
= 7510 7512
imp 7513 89
all 7514
imp 7515 89
imp 727 7516
all 7517
imp 7518 89
all 7519
imp 7520 89
imp 7507 7521
imp 668 7522
spec 744 17 1709
spec 7523 5 7524
mp 782 7525 1709
mp 789 7526 1709
= 400 6888
imp 7528 89
all 7529
imp 7530 89
+ 6893 112
= 5 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7531 7537
imp 7538 89
imp 911 6520
imp 895 7540
all 7541
all 7542
imp 7543 89
imp 7539 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
* 323 5
s 7550
* 322 240
+ 7552 17
* 7551 7553
+ 240 7554
= 7555 329
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 327 7560
imp 7561 89
* 6923 112
s 7563
* 6922 494
+ 7565 127
* 7564 7566
+ 494 7567
= 7568 808
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 806 7573
imp 7574 89
imp 815 7575
imp 800 7576
all 7577
all 7578
imp 7579 89
imp 7562 7580
imp 7581 89
s 308
* 293 127
+ 7584 5
* 7583 7585
+ 127 7586
spec 7547 7587 1709
= 25 322
imp 7589 89
all 7590
imp 7591 89
imp 121 5687
spec 175 5 1709
spec 7593 293 7594
= 128 322
imp 7596 89
all 7597
imp 7598 89
= 25 127
imp 7600 89
all 7601
imp 7602 89
= 113 240
imp 7604 89
all 7605
imp 7606 89
imp 6315 121
imp 7607 7608
= 128 17
imp 7610 89
all 7611
imp 7612 89
imp 108 848
imp 7613 7614
all 7615
spec 125 5 1709
spec 7616 112 7617
spec 7609 293 7618
mp 7603 7619 1709
+ 5334 1
= 7621 322
imp 7622 89
all 7623
imp 7624 89
= 128 5334
imp 7626 89
all 7627
imp 7628 89
* 51 240
= 6311 7630
imp 7631 89
all 7632
imp 7633 89
+ 7630 1
= 7635 5
imp 7636 89
all 7637
imp 7638 89
imp 7639 6315
imp 7634 7640
= 1030 17
imp 7642 89
all 7643
imp 7644 89
imp 108 6322
imp 7645 7646
all 7647
spec 125 112 1709
spec 7648 5311 7649
spec 7641 293 7650
= 112 5311
imp 3235 6315
spec 110 112 1709
spec 7653 5311 7654
= 1 5334
spec 56 112 1709
refl 5311
law 7658
subst 7656 5311 112 7657 7659
mp 7652 7655 7660
mp 7629 7651 7661
= 128 127
imp 7663 89
all 7664
imp 7665 89
= 7635 246
imp 7667 89
all 7668
imp 7669 89
imp 6315 7670
imp 4942 7671
= 428 241
imp 7673 89
all 7674
imp 7675 89
+ 5349 1
= 7677 502
imp 7678 89
all 7679
imp 7680 89
imp 108 7681
imp 7676 7682
all 7683
= 7677 148
imp 7685 89
all 7686
imp 7687 89
imp 108 7688
imp 782 7689
all 7690
all 7691
spec 157 51 1709
spec 7692 168 7693
spec 7684 112 7694
spec 7672 112 7695
mp 4938 7696 4951
spec 92 112 1709
mp 7666 7697 7698
mp 7625 7662 7699
mp 7599 7620 7700
mp 7592 7595 7701
mp 327 1709 7702
* 1 7585
+ 7704 127
* 7705 294
+ 7706 5
= 7587 7707
spec 7557 7705 1709
s 759
* 7710 7553
+ 240 7711
* 1 7553
+ 7713 240
* 7714 323
+ 7715 17
= 7712 7716
* 6888 1
s 7718
* 6887 457
+ 7720 5
* 7719 7721
+ 457 7722
* 1 7721
+ 7724 457
* 7725 6888
+ 7726 5
= 7723 7727
all 7728
* 6923 1
s 7730
* 6922 17
+ 7732 5
* 7731 7733
+ 17 7734
* 1 7733
+ 7736 17
* 7737 6923
+ 7738 5
= 7735 7739
all 7740
all 7741
spec 757 293 1709
spec 7742 127 7743
spec 7729 5 7744
spec 7717 1 7745
mp 7708 7709 7746
intro 7747
mp 7559 7703 7748
intro 7749
mp 7562 1709 7750
* 802 1
= 7752 7567
imp 7753 89
all 7754
imp 7755 89
* 6023 1
= 7757 5
imp 7758 89
all 7759
imp 7760 89
+ 902 5
= 7762 6060
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 6059 7767
imp 7768 89
imp 7761 7769
imp 6067 7770
+ 7720 112
* 7496 7772
= 169 6069
imp 7774 89
all 7775
imp 7776 89
+ 6074 17
= 935 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7777 7783
imp 7784 89
* 6069 1
= 7786 5
imp 7787 89
all 7788
imp 7789 89
+ 935 5
= 7791 7778
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
imp 7777 7796
imp 7797 89
imp 7790 7798
imp 7785 7799
all 7800
= 169 6651
imp 7802 89
all 7803
imp 7804 89
+ 6656 17
= 1036 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7805 7811
imp 7812 89
* 6651 1
= 7814 5
imp 7815 89
all 7816
imp 7817 89
+ 1036 5
= 7819 7806
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7805 7824
imp 7825 89
imp 7818 7826
imp 7813 7827
all 7828
all 7829
= 1179 329
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 327 7835
imp 7836 89
+ 1179 5
= 7838 329
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 327 7843
imp 7844 89
imp 763 7845
imp 7837 7846
all 7847
all 7848
all 7849
spec 777 457 1709
spec 7850 240 7851
spec 7830 5 7852
spec 7801 1 7853
spec 7771 7773 7854
mp 815 7855 1709
= 7752 7564
imp 7857 89
all 7858
imp 7859 89
* 458 494
s 7861
* 7862 127
s 7863
= 7757 7864
imp 7865 89
all 7866
imp 7867 89
* 7864 5
= 7757 7869
imp 7870 89
all 7871
imp 7872 89
imp 7868 7873
= 7786 17
imp 7875 89
all 7876
imp 7877 89
= 7786 69
imp 7879 89
all 7880
imp 7881 89
imp 7878 7882
all 7883
spec 612 7493 1709
spec 7884 7496 7885
spec 7874 7772 7886
= 7 457
imp 7888 89
all 7889
imp 7890 89
* 6 494
s 7892
* 7893 1
= 7894 7864
imp 7895 89
all 7896
imp 7897 89
imp 7891 7898
spec 7899 5 1709
mp 800 7900 1709
mp 7860 7887 7901
mp 7756 7856 7902
intro 7903
intro 7904
gen 7905
gen 7906
mp 7579 7751 7907
intro 7908
mp 7582 7588 7909
intro 7910
mp 7549 1709 7911
intro 7912
gen 7913
mp 7504 7527 7914
intro 7915
dne 7916
intro 7917
intro 7918
intro 7919
gen 7920
gen 7921
gen 7922
gen 7923
mp 839 7487 7924
intro 7925
mp 327 1709 1709
intro 7927
intro 7928
mp 335 1709 7929
intro 7930
dne 7931
mp 327 1709 7932
mp 333 1709 1709
intro 7934
intro 7935
mp 335 1709 7936
intro 7937
dne 7938
+ 457 17
= 7940 7532
imp 7941 89
all 7942
imp 7943 89
= 7718 17
imp 7945 89
all 7946
+ 6928 127
= 1505 7948
imp 7949 89
all 7950
imp 7951 89
* 8 6888
+ 7953 112
= 7940 7954
spec 7950 8 1709
* 18 6923
+ 7957 127
= 6573 7958
* 5 6888
+ 7960 112
subst 4423 457 7961 1709 4532
* 17 6923
+ 7963 127
+ 7964 1
= 7965 7958
= 1 112
* 6923 5
= 1 7968
refl 7718
law 7970
subst 7969 7718 17 1709 7971
refl 17
law 7973
subst 7967 17 7718 7972 7974
+ 7964 7968
= 7976 1
* 127 240
* 1 7978
* 5 7978
+ 3261 112
+ 7980 7981
+ 5 7982
+ 4534 7983
+ 7979 7984
+ 1 7985
= 1 7958
= 7958 1
+ 7980 3261
+ 5 7989
+ 4534 7990
+ 7979 7991
+ 1 7992
+ 7993 112
* 240 457
* 5 7995
* 17 7995
+ 7997 3263
+ 17 7998
+ 4258 7999
+ 7996 8000
+ 5 8001
+ 8002 127
= 8003 1
+ 7992 112
+ 1 8005
+ 8001 127
+ 5 8007
= 8008 8
= 8007 1
+ 7991 112
+ 7979 8011
+ 8000 127
+ 7996 8013
+ 7996 1
= 8014 8015
= 8013 1
+ 7990 112
+ 4534 8018
+ 7999 127
+ 4258 8020
+ 4258 1
= 8021 8022
= 8020 1
+ 7989 112
+ 5 8025
+ 7998 127
+ 17 8027
= 8028 25
+ 7998 1
+ 3263 1
+ 7997 8031
= 8030 8032
* 457 494
* 112 8034
+ 8035 5
+ 8036 1
+ 8035 8
= 8037 8038
all 8039
spec 23 7980 1709
spec 8040 3261 8041
spec 8033 112 8042
refl 8026
law 8044
subst 8029 8025 7982 8043 8045
+ 7999 1
+ 17 8030
= 8047 8048
+ 112 8
= 159 8050
all 8051
spec 23 5 1709
spec 8052 7989 8053
spec 8049 112 8054
subst 8024 8026 7983 8046 8055
refl 8019
law 8057
subst 8023 8018 7983 8056 8058
+ 8000 1
+ 4258 8047
= 8060 8061
+ 4260 5
+ 8063 1
+ 4260 8
= 8064 8065
all 8066
spec 23 4534 1709
spec 8067 7990 8068
spec 8062 112 8069
subst 8017 8019 7984 8059 8070
refl 8012
law 8072
subst 8016 8011 7984 8071 8073
+ 8001 1
+ 7996 8060
= 8075 8076
* 17 8034
+ 8078 5
+ 8079 1
+ 8078 8
= 8080 8081
all 8082
spec 23 7979 1709
spec 8083 7991 8084
spec 8077 112 8085
subst 8010 8012 7985 8074 8086
refl 8006
law 8088
subst 8009 8005 7985 8087 8089
+ 8002 1
+ 5 8075
= 8091 8092
spec 23 1 1709
spec 22 7992 8094
spec 8093 112 8095
subst 8004 8006 7986 8090 8096
= 7958 4740
= 7957 1
+ 7978 240
+ 51 8100
* 13 8101
+ 5 17
+ 7995 457
+ 51 8104
* 8103 8105
= 8106 1
+ 7979 4534
+ 1 8108
+ 8109 7990
+ 7996 4258
+ 5 8111
+ 8112 7999
= 8113 1
+ 8108 7990
+ 1 8115
+ 8111 7999
+ 5 8117
= 8118 8
+ 8111 1
+ 7996 8022
= 8120 8121
spec 8083 4534 8084
spec 8122 7990 8123
refl 8116
law 8125
subst 8119 8115 7992 8124 8126
+ 8112 1
+ 5 8120
= 8128 8129
spec 22 8108 8094
spec 8130 7990 8131
subst 8114 8116 7993 8127 8132
* 1 8101
* 5 8101
+ 8134 8135
* 5 8105
* 17 8105
+ 8137 8138
= 8139 1
+ 8109 8135
+ 8112 8138
= 8142 8128
= 8138 1
* 5 51
* 5 8100
+ 8145 8146
* 17 51
* 17 8104
+ 8148 8149
= 8150 1
+ 5 8146
+ 17 8149
= 8153 25
+ 7995 1
* 17 8155
+ 7997 70
= 8156 8157
* 112 8
+ 148 601
= 8159 8160
all 8161
spec 74 5 1709
spec 8162 7978 8163
spec 8158 240 8164
refl 8152
law 8166
subst 8154 8146 7989 8165 8167
+ 1 8149
= 8150 8169
spec 53 5 1709
refl 8147
law 8172
subst 8170 8145 5 8171 8173
subst 8151 8152 7990 8168 8174
* 17 428
+ 8148 70
= 8176 8177
spec 8162 51 8163
spec 8178 8100 8179
subst 8144 8147 7990 8175 8180
refl 8141
law 8182
subst 8143 8135 7990 8181 8183
+ 1 8138
= 8139 8185
= 8137 1
* 1 8100
+ 52 8188
* 5 8104
+ 8145 8190
= 8191 1
+ 1 8188
+ 5 8190
= 8194 8
* 5 8155
+ 7996 59
= 8196 8197
spec 74 1 1709
spec 73 7978 8199
spec 8198 240 8200
refl 8193
law 8202
subst 8195 8188 8108 8201 8203
+ 1 8190
= 8191 8205
refl 8189
law 8207
subst 8206 52 1 2389 8208
subst 8192 8193 8109 8204 8209
* 5 428
+ 8145 59
= 8211 8212
spec 73 51 8199
spec 8213 8100 8214
subst 8187 8189 8109 8210 8215
refl 8136
law 8217
subst 8186 8134 8109 8216 8218
subst 8140 8141 8110 8184 8219
* 8103 1
+ 59 70
= 8221 8222
spec 80 1 1709
spec 79 5 8224
spec 8223 8101 8225
subst 8107 8136 8110 8220 8226
subst 8107 8110 7993 8133 8227
* 13 6888
* 8103 6923
= 8230 8221
= 6923 1
+ 8100 51
+ 8104 51
= 8234 1
+ 51 240
+ 7978 8236
+ 7995 428
+ 51 8155
= 8238 8239
+ 8034 8
+ 8034 1
+ 5 8242
= 8241 8243
all 8244
spec 34 7978 1709
spec 8245 51 8246
spec 8240 240 8247
+ 240 51
+ 7978 8249
+ 457 51
+ 7995 8251
= 8252 8155
+ 1 457
= 1030 8254
spec 15 240 1709
spec 8255 51 8256
refl 8250
law 8258
subst 8253 8249 8236 8257 8259
+ 8104 1
+ 7995 1030
= 8261 8262
+ 8034 5
+ 8264 1
= 8265 8241
all 8266
spec 23 7978 1709
spec 8267 240 8268
spec 8263 51 8269
subst 8235 8250 8237 8260 8270
subst 8235 8237 8101 8248 8271
s 8100
= 1 8234
+ 8100 0
s 8275
+ 8104 0
s 8277
= 8278 193
add0 8100
law 8280
refl 8276
law 8282
subst 8279 8275 8100 8281 8283
addS 8100 0
law 8285
subst 8235 8276 8273 8284 8286
refl 8233
law 8288
subst 8274 8233 8273 8287 8289
= 6923 193
= 6922 1
+ 51 127
* 8293 240
* 8236 457
= 8295 1
+ 240 7978
spec 8255 7978 8256
+ 7630 7978
* 51 457
+ 8300 7995
+ 1 7995
= 8301 8302
spec 56 240 1709
refl 8299
law 8305
subst 8303 7630 240 8304 8306
* 8236 1
* 240 1
+ 55 8309
= 8308 8310
+ 51 5
* 8312 1
+ 55 59
= 8313 8314
all 8315
spec 80 51 1709
spec 8316 127 8317
spec 8311 240 8318
subst 8296 8299 8297 8307 8319
subst 8296 8297 8100 8298 8320
= 6922 3254
= 241 1
+ 127 51
= 6311 4745
spec 15 127 1709
spec 8325 51 8326
= 1 8249
= 8249 1
+ 127 0
s 8330
+ 240 0
s 8332
= 8333 193
add0 127
law 8335
refl 8331
law 8337
subst 8334 8330 127 8336 8338
addS 127 0
law 8340
subst 8329 8331 238 8339 8341
refl 8324
law 8343
subst 8328 8324 238 8342 8344
subst 8323 8324 8293 8327 8345
refl 6887
law 8347
subst 8322 238 8293 8346 8348
subst 8292 8294 8100 8321 8349
refl 6888
law 8351
subst 8291 6887 8100 8350 8352
subst 8232 8273 8233 8290 8353
subst 8232 8233 8101 8272 8354
refl 8229
law 8356
subst 8231 6888 8101 8355 8357
= 7957 6928
spec 7469 1 7470
refl 7953
law 8361
subst 8359 8 13 8360 8362
subst 8099 8229 8102 8358 8363
subst 8099 8102 7993 8228 8364
refl 7954
law 8366
subst 8098 7953 7993 8365 8367
subst 7988 7994 7986 8097 8368
subst 7987 7954 7986 8369 8367
+ 7983 8109
+ 3263 127
+ 7997 8372
+ 17 8373
+ 8374 8112
= 8375 1
+ 4534 7982
+ 7979 8377
+ 1 8378
+ 5 8379
+ 4258 8373
+ 7996 8381
+ 5 8382
+ 17 8383
= 8384 1
+ 5 8378
+ 1 8386
+ 17 8382
+ 5 8388
= 8389 8
= 8388 1
+ 5 8377
+ 7979 8392
+ 17 8381
+ 7996 8394
= 8395 8015
+ 17 8022
+ 4258 25
= 8397 8398
+ 5 113
= 8050 8400
all 8401
spec 34 5 1709
spec 8402 4534 8403
spec 8399 7982 8404
refl 8393
law 8406
subst 8396 8392 7984 8405 8407
+ 17 8015
+ 7996 25
= 8409 8410
spec 8402 7979 8403
spec 8411 8377 8412
subst 8391 8393 7985 8408 8413
refl 8387
law 8415
subst 8390 8386 7985 8414 8416
spec 8402 1 8403
spec 32 8378 8418
subst 8385 8387 7986 8417 8419
+ 7982 8109
+ 5 8421
+ 8373 8112
+ 17 8423
= 8424 25
= 8423 1
+ 4534 7981
+ 7979 8427
+ 1 8428
+ 7980 8429
+ 4258 8372
+ 7996 8431
+ 5 8432
+ 7997 8433
= 8434 1
+ 7980 8428
+ 1 8436
+ 7997 8432
+ 5 8438
= 8439 8
= 8438 1
+ 7980 8427
+ 7979 8442
+ 7997 8431
+ 7996 8444
= 8445 8015
+ 7997 8022
+ 7997 1
+ 4258 8448
= 8447 8449
+ 8035 1
+ 5 8451
= 8038 8452
all 8453
spec 34 7980 1709
spec 8454 4534 8455
spec 8450 7981 8456
refl 8443
law 8458
subst 8446 8442 8377 8457 8459
+ 7997 8015
+ 7996 8448
= 8461 8462
spec 8454 7979 8455
spec 8463 8427 8464
subst 8441 8443 8378 8460 8465
refl 8437
law 8467
subst 8440 8436 8378 8466 8468
+ 7997 8
+ 5 8448
= 8470 8471
spec 8454 1 8455
spec 8472 8428 8473
subst 8435 8437 8379 8469 8474
+ 7981 8109
+ 7980 8476
+ 8372 8112
+ 7997 8478
= 8479 8448
= 8478 1
+ 4534 112
+ 7979 8482
+ 1 8483
+ 3261 8484
+ 4258 127
+ 7996 8486
+ 5 8487
+ 3263 8488
= 8489 1
+ 3261 8483
+ 1 8491
+ 3263 8487
+ 5 8493
= 8494 8
= 8493 1
+ 3261 8482
+ 7979 8497
+ 3263 8486
+ 7996 8499
= 8500 8015
+ 3263 8022
+ 4258 8031
= 8502 8503
* 112 494
+ 8505 8
+ 8505 1
+ 5 8507
= 8506 8508
all 8509
spec 34 3261 1709
spec 8510 4534 8511
spec 8504 112 8512
refl 8498
law 8514
subst 8501 8497 8427 8513 8515
+ 3263 8015
+ 7996 8031
= 8517 8518
spec 8510 7979 8511
spec 8519 8482 8520
subst 8496 8498 8428 8516 8521
refl 8492
law 8523
subst 8495 8491 8428 8522 8524
+ 3263 8
+ 5 8031
= 8526 8527
spec 8510 1 8511
spec 8528 8483 8529
subst 8490 8492 8429 8525 8530
+ 112 8109
+ 3261 8532
+ 127 8112
+ 3263 8534
= 8535 8031
= 8534 1
+ 112 8108
+ 1 8538
+ 127 8111
+ 5 8540
= 8541 8
= 8540 1
+ 112 4534
+ 7979 8544
+ 127 4258
+ 7996 8546
= 8547 8015
= 128 4740
spec 15 112 1709
spec 8549 4534 8550
refl 8545
law 8552
subst 8548 8544 8482 8551 8553
+ 127 8015
+ 7996 128
= 8555 8556
+ 240 8
+ 5 6311
= 8558 8559
all 8560
spec 34 112 1709
spec 8561 7979 8562
spec 8557 4534 8563
subst 8543 8545 8483 8554 8564
refl 8539
law 8566
subst 8542 8538 8483 8565 8567
+ 127 8
+ 5 128
= 8569 8570
spec 8561 1 8562
spec 8571 8108 8572
subst 8537 8539 8484 8568 8573
refl 8533
law 8575
subst 8536 8532 8484 8574 8576
+ 8372 1
+ 3263 128
= 8578 8579
+ 8505 5
+ 8581 1
= 8582 8506
all 8583
spec 23 3261 1709
spec 8584 112 8585
spec 8580 8109 8586
subst 8481 8533 8485 8577 8587
subst 8481 8485 8429 8531 8588
refl 8477
law 8590
subst 8480 8476 8429 8589 8591
+ 8373 1
+ 7997 8578
= 8593 8594
spec 8040 7981 8041
spec 8595 8109 8596
subst 8426 8477 8430 8592 8597
subst 8426 8430 8379 8475 8598
refl 8422
law 8600
subst 8425 8421 8379 8599 8601
+ 8374 1
+ 17 8593
= 8603 8604
spec 8052 7982 8053
spec 8605 8109 8606
subst 8376 8422 8380 8602 8607
subst 8376 8380 7986 8420 8608
+ 7983 7718
+ 8374 7968
= 8611 8603
= 7968 1
* 8101 1
* 8105 5
= 8615 1
* 8100 1
+ 55 8617
* 8104 5
+ 358 8619
= 8620 1
+ 1 8617
+ 5 8619
= 8623 8
= 8619 1
* 7978 1
+ 8626 8309
* 7995 5
+ 8628 4266
= 8629 1
+ 7979 8309
+ 7996 4266
= 8632 8015
spec 3255 1 3256
refl 8631
law 8635
subst 8633 8309 4534 8634 8636
+ 1 4266
= 8629 8638
= 8628 1
* 127 4534
* 240 4258
= 8642 1
* 1 127
* 8644 240
* 3261 1
* 5 8309
= 8646 8647
spec 86 1 1709
spec 85 127 8649
spec 8648 240 8650
* 2746 240
* 3274 457
= 8653 3254
= 8309 4534
spec 66 127 1709
spec 8655 1 8656
refl 8652
law 8658
subst 8654 2746 8644 8657 8659
= 1 8653
* 3274 1
* 240 59
= 8662 8663
* 4266 1
* 457 59
= 8665 8666
all 8667
spec 86 127 1709
spec 8668 1 8669
spec 8664 240 8670
subst 8661 8652 8641 8671 8659
subst 8643 8652 8645 8660 8672
subst 8643 8645 7979 8651 8673
* 127 8309
* 240 4266
= 8676 8309
refl 8675
law 8678
subst 8677 8309 4534 8634 8679
* 7995 1
* 240 3227
= 8681 8682
spec 8668 240 8669
spec 8683 1 8684
subst 8640 8675 8641 8680 8685
subst 8640 8641 7979 8674 8686
refl 8627
law 8688
subst 8639 8626 7979 8687 8689
subst 8630 8631 8108 8637 8690
* 8104 1
+ 8681 3227
= 8692 8693
* 8264 1
* 8034 1
+ 8696 59
= 8695 8697
all 8698
spec 80 7978 1709
spec 8699 240 8700
spec 8694 1 8701
subst 8625 8627 8108 8691 8702
refl 8622
law 8704
subst 8624 8617 8108 8703 8705
+ 1 8619
= 8620 8707
refl 8618
law 8709
subst 8708 55 1 2391 8710
subst 8621 8622 8109 8706 8711
* 8105 1
+ 55 8692
= 8713 8714
spec 8316 8100 8317
spec 8715 1 8716
subst 8616 8618 8109 8712 8717
= 7968 64
subst 8719 6888 8101 8355 7971
subst 8613 8614 8109 8718 8720
refl 8610
law 8722
subst 8612 7718 8109 8721 8723
+ 1 7968
= 7976 8725
= 7964 1
= 7964 4740
= 7963 1
= 7963 70
refl 7960
law 8731
subst 8730 6888 8101 8355 8732
subst 8729 8135 7990 8181 8733
refl 7961
law 8735
subst 8728 7960 7990 8734 8736
subst 8727 8018 7983 8056 8737
+ 7961 7718
refl 8739
law 8740
subst 8726 7961 7983 8738 8741
subst 7977 8610 8371 8724 8742
subst 7977 8371 7986 8609 8743
subst 7977 7986 7954 8370 8744
subst 7966 7718 17 7975 8745
subst 7959 7961 457 7962 8746
mp 7955 7956 8747
intro 8748
mp 7952 1709 8749
intro 8750
gen 8751
mp 7947 1709 8752
intro 8753
dne 8754
mp 7944 1709 8755
intro 8756
gen 8757
mp 332 7939 8758
intro 8759
dne 8760
mp 768 7933 8761
intro 8762
intro 8763
intro 8764
gen 8765
gen 8766
gen 8767
gen 8768
gen 8769
mp 778 7926 8770
intro 8771
+ 2681 17
* 878 8773
+ 112 8774
= 8775 1
* 5 112
* 1 8777
* 1 3246
* 112 112
* 17 8780
* 1 8781
+ 17 3246
+ 5 8783
+ 8782 8784
+ 8779 8785
+ 8778 8786
+ 64 8787
* 5 8773
+ 8789 112
* 8790 238
+ 8791 17
= 1 8792
= 8792 1
+ 8782 8783
+ 8779 8795
+ 8778 8796
+ 64 8797
+ 8798 5
* 17 127
* 5 8800
* 112 127
* 5 8802
* 127 127
* 112 8804
* 5 8805
+ 112 8802
+ 8806 8807
+ 8803 8808
+ 8801 8809
+ 3244 8810
+ 8811 17
= 8812 1
+ 8797 5
+ 64 8814
+ 8810 17
+ 3244 8816
+ 3244 1
= 8817 8818
= 8816 1
+ 8796 5
+ 8778 8821
+ 8809 17
+ 8801 8823
+ 8801 1
= 8824 8825
= 8823 1
+ 8795 5
+ 8779 8828
+ 8808 17
+ 8803 8830
+ 8803 1
= 8831 8832
= 8830 1
+ 8783 5
+ 8782 8835
+ 8807 17
+ 8806 8837
+ 8806 1
= 8838 8839
= 8837 1
+ 5 3246
+ 17 8842
+ 112 25
+ 17 113
= 8844 8845
all 8571
spec 34 17 1709
spec 8847 5 8848
spec 8846 3246 8849
+ 3246 5
+ 17 8851
+ 8802 17
+ 112 8853
= 8854 113
+ 8802 1
+ 1 8802
= 8856 8857
spec 15 3246 1709
spec 8858 5 8859
refl 8852
law 8861
subst 8855 8851 8842 8860 8862
+ 8807 1
+ 112 8856
= 8864 8865
+ 6390 1
= 8867 8569
all 8868
spec 23 17 1709
spec 8869 3246 8870
spec 8866 5 8871
subst 8841 8852 8843 8863 8872
subst 8841 8843 8784 8850 8873
refl 8836
law 8875
subst 8840 8835 8784 8874 8876
+ 8808 1
+ 8806 8864
= 8878 8879
* 240 240
* 127 8881
* 17 8882
+ 8883 5
+ 8884 1
+ 8883 8
= 8885 8886
all 8887
spec 23 8782 1709
spec 8888 8783 8889
spec 8880 5 8890
subst 8834 8836 8785 8877 8891
refl 8829
law 8893
subst 8833 8828 8785 8892 8894
+ 8809 1
+ 8803 8878
= 8896 8897
* 17 7978
+ 8899 5
+ 8900 1
+ 8899 8
= 8901 8902
all 8903
spec 23 8779 1709
spec 8904 8795 8905
spec 8898 5 8906
subst 8827 8829 8786 8895 8907
refl 8822
law 8909
subst 8826 8821 8786 8908 8910
+ 8810 1
+ 8801 8896
= 8912 8913
* 112 240
* 17 8915
+ 8916 5
+ 8917 1
+ 8916 8
= 8918 8919
all 8920
spec 23 8778 1709
spec 8921 8796 8922
spec 8914 5 8923
subst 8820 8822 8787 8911 8924
refl 8815
law 8926
subst 8819 8814 8787 8925 8927
+ 8811 1
+ 3244 8912
= 8929 8930
+ 8851 1
+ 3246 8
= 8932 8933
all 8934
spec 23 64 1709
spec 8935 8797 8936
spec 8931 5 8937
subst 8813 8815 8788 8928 8938
= 8792 42
= 8791 1
+ 8779 17
+ 64 8942
+ 51 112
* 8943 8944
+ 8803 112
+ 3244 8946
* 8947 8293
= 8948 1
+ 64 8778
+ 8950 8796
+ 3244 8801
+ 8952 1
+ 3244 8825
= 8953 8954
spec 8935 8778 8936
spec 8955 8796 8956
* 64 8944
* 8942 8944
+ 8958 8959
* 3244 8293
* 8946 8293
+ 8961 8962
= 8963 1
+ 8950 8959
+ 8952 8962
= 8966 8953
= 8962 1
+ 8779 8782
+ 8969 8783
+ 8803 8806
+ 8971 1
+ 8803 8839
= 8972 8973
spec 8904 8782 8905
spec 8974 8783 8975
* 8779 8944
* 17 8944
+ 8977 8978
* 8803 8293
* 112 8293
+ 8980 8981
= 8982 1
+ 8969 8978
+ 8971 8981
= 8985 8972
= 8981 1
+ 8148 3246
* 112 51
+ 8989 8802
= 8990 8857
spec 53 17 1709
refl 8988
law 8993
subst 8991 8148 17 8992 8994
* 112 428
+ 8989 601
= 8996 8997
* 127 8
* 127 5
+ 9000 2746
= 8999 9001
all 9002
spec 74 17 1709
spec 9003 51 9004
spec 8998 112 9005
subst 8987 8988 8783 8995 9006
refl 8984
law 9008
subst 8986 8978 8783 9007 9009
+ 1 8981
= 8982 9011
= 8980 1
* 8779 51
* 8779 112
+ 9014 9015
* 8803 51
* 8803 127
+ 9017 9018
= 9019 1
+ 8779 9015
+ 8803 9018
= 9022 8832
= 9018 1
* 3246 112
* 1 9025
* 8802 127
* 5 9027
= 9028 59
* 8802 1
* 112 2746
= 9030 9031
* 9000 1
* 127 59
= 9033 9034
all 9035
spec 86 17 1709
spec 9036 112 9037
spec 9032 112 9038
refl 9026
law 9040
subst 9029 9025 8781 9039 9041
* 8803 1
* 5 9030
= 9043 9044
spec 85 3246 8649
spec 9045 112 9046
subst 9024 9026 8782 9042 9047
refl 9021
law 9049
subst 9023 9015 8782 9048 9050
+ 1 9018
= 9019 9052
spec 53 8779 1709
refl 9016
law 9055
subst 9053 9014 8779 9054 9056
subst 9020 9021 8969 9051 9057
* 8803 428
+ 9017 9043
= 9059 9060
* 8899 8
* 8899 5
* 8899 1
+ 9063 9064
= 9062 9065
all 9066
spec 74 8779 1709
spec 9067 51 9068
spec 9061 112 9069
subst 9013 9016 8969 9058 9070
refl 8979
law 9072
subst 9012 8977 8969 9071 9073
subst 8983 8984 8970 9010 9074
* 8946 1
+ 9043 601
= 9076 9077
* 8900 1
+ 9064 59
= 9079 9080
all 9081
spec 80 8779 1709
spec 9082 17 9083
spec 9078 8944 9084
subst 8968 8979 8970 9075 9085
subst 8968 8970 8796 8976 9086
refl 8965
law 9088
subst 8967 8959 8796 9087 9089
+ 1 8962
= 8963 9091
= 8961 1
* 64 51
* 64 112
+ 9094 9095
* 3244 51
* 3244 127
+ 9097 9098
= 9099 1
+ 64 9095
+ 3244 9098
= 9102 8818
* 3244 1
* 5 70
= 9104 9105
spec 85 5 8649
spec 9106 112 9107
refl 9101
law 9109
subst 9103 9095 8778 9108 9110
+ 1 9098
= 9099 9112
spec 53 64 1709
refl 9096
law 9115
subst 9113 9094 64 9114 9116
subst 9100 9101 8950 9111 9117
* 3244 428
+ 9097 9104
= 9119 9120
* 3246 8
* 3246 5
+ 9123 3310
= 9122 9124
all 9125
spec 74 64 1709
spec 9126 51 9127
spec 9121 112 9128
subst 9093 9096 8950 9118 9129
refl 8960
law 9131
subst 9092 8958 8950 9130 9132
subst 8964 8965 8951 9090 9133
* 8947 1
+ 9104 9076
= 9135 9136
* 8851 1
+ 3310 59
= 9138 9139
all 9140
spec 80 64 1709
spec 9141 8942 9142
spec 9137 8944 9143
subst 8949 8960 8951 9134 9144
subst 8949 8951 8798 8957 9145
* 8943 261
* 8947 238
= 9148 9135
= 238 1
+ 112 51
spec 8549 51 8550
= 1 8324
= 8324 1
+ 112 0
s 9155
= 8331 193
add0 112
law 9158
refl 9156
law 9160
subst 9157 9155 112 9159 9161
addS 112 0
law 9163
subst 9154 9156 261 9162 9164
refl 9151
law 9166
subst 9153 9151 261 9165 9167
subst 9150 9151 8944 9152 9168
refl 9147
law 9170
subst 9149 261 8944 9169 9171
* 1 238
= 8791 9173
= 8790 1
+ 64 8779
+ 9176 17
+ 3244 8803
+ 9178 1
+ 3244 8832
= 9179 9180
spec 8935 8779 8936
spec 9181 17 9182
= 8790 6573
= 8789 1
* 1 8842
* 5 25
+ 3244 59
= 9187 9188
spec 73 5 8199
spec 9189 3246 9190
= 8789 59
= 8773 1
= 8773 42
= 2746 8644
spec 66 112 1709
spec 9195 17 9196
refl 747
law 9198
subst 9194 657 3246 9197 9199
subst 9193 8851 8842 8860 9200
refl 750
law 9202
subst 9192 747 8842 9201 9203
subst 9185 9186 9176 9191 9204
refl 751
law 9206
subst 9184 750 9176 9205 9207
subst 9175 9177 8943 9183 9208
refl 752
law 9210
subst 9174 751 8943 9209 9211
subst 8941 9147 8945 9172 9212
subst 8941 8945 8798 9146 9213
refl 753
law 9215
subst 8940 752 8798 9214 9216
subst 8794 8799 8788 8939 9217
subst 8793 753 8788 9218 9216
+ 8782 8842
+ 8779 9220
+ 8778 9221
+ 64 9222
+ 17 9223
+ 17 8802
+ 8806 9225
+ 8803 9226
+ 8801 9227
+ 3244 9228
+ 112 9229
= 9230 1
+ 17 9222
+ 64 9232
+ 112 9228
+ 3244 9234
= 9235 8818
= 9234 1
+ 17 9221
+ 8778 9238
+ 112 9227
+ 8801 9240
= 9241 8825
= 9240 1
+ 17 9220
+ 8779 9244
+ 112 9226
+ 8803 9246
= 9247 8832
= 9246 1
+ 8782 8843
+ 112 9225
+ 8806 9251
= 9252 8839
refl 9250
law 9254
subst 9253 8843 8784 8850 9255
+ 112 8839
+ 8806 113
= 9257 9258
spec 8847 8782 8848
spec 9259 8842 9260
subst 9249 9250 8785 9256 9261
refl 9245
law 9263
subst 9248 9244 8785 9262 9264
+ 112 8832
+ 8803 113
= 9266 9267
spec 8847 8779 8848
spec 9268 9220 9269
subst 9243 9245 8786 9265 9270
refl 9239
law 9272
subst 9242 9238 8786 9271 9273
+ 112 8825
+ 8801 113
= 9275 9276
spec 8847 8778 8848
spec 9277 9221 9278
subst 9237 9239 8787 9274 9279
refl 9233
law 9281
subst 9236 9232 8787 9280 9282
+ 112 8818
+ 3244 113
= 9284 9285
spec 8847 64 8848
spec 9286 9222 9287
subst 9231 9233 8788 9283 9288
= 8775 113
= 8774 1
+ 1 3278
+ 51 9292
* 9293 8842
* 5 127
+ 5 9295
+ 51 9296
* 9297 9225
= 9298 1
+ 8778 8969
+ 64 9300
+ 8842 9301
+ 8801 8971
+ 3244 9303
+ 9225 9304
= 9305 1
+ 8782 3246
+ 8779 9307
+ 8778 9308
+ 64 9309
+ 5 9310
+ 8806 8802
+ 8803 9312
+ 8801 9313
+ 3244 9314
+ 17 9315
= 9316 1
+ 5 9309
+ 64 9318
+ 17 9314
+ 3244 9320
= 9321 8818
= 9320 1
+ 5 9308
+ 8778 9324
+ 17 9313
+ 8801 9326
= 9327 8825
= 9326 1
+ 5 9307
+ 8779 9330
+ 17 9312
+ 8803 9332
= 9333 8832
+ 17 8839
+ 8806 25
= 9335 9336
spec 8402 8782 8403
spec 9337 3246 9338
refl 9331
law 9340
subst 9334 9330 9220 9339 9341
+ 17 8832
+ 8803 25
= 9343 9344
spec 8402 8779 8403
spec 9345 9307 9346
subst 9329 9331 9221 9342 9347
refl 9325
law 9349
subst 9328 9324 9221 9348 9350
+ 17 8825
+ 8801 25
= 9352 9353
spec 8402 8778 8403
spec 9354 9308 9355
subst 9323 9325 9222 9351 9356
refl 9319
law 9358
subst 9322 9318 9222 9357 9359
+ 17 8818
+ 3244 25
= 9361 9362
spec 8402 64 8403
spec 9363 9309 9364
subst 9317 9319 9223 9360 9365
+ 3246 9301
+ 5 9367
+ 8802 9304
+ 17 9369
= 9370 25
= 9369 1
+ 3246 9300
+ 64 9373
+ 8802 9303
+ 3244 9375
= 9376 8818
= 9375 1
+ 3246 8969
+ 8778 9379
+ 8802 8971
+ 8801 9381
= 9382 8825
= 9381 1
+ 3246 8782
+ 8779 9385
+ 8802 8806
+ 8803 9387
= 9388 8832
spec 8858 8782 8859
refl 9386
law 9391
subst 9389 9385 9307 9390 9392
+ 8802 8832
+ 8803 8856
= 9394 9395
+ 7978 8
+ 7978 1
+ 5 9398
= 9397 9399
all 9400
spec 34 3246 1709
spec 9401 8779 9402
spec 9396 8782 9403
subst 9384 9386 9308 9393 9404
refl 9380
law 9406
subst 9383 9379 9308 9405 9407
+ 8802 8825
+ 8801 8856
= 9409 9410
spec 9401 8778 9402
spec 9411 8969 9412
subst 9378 9380 9309 9408 9413
refl 9374
law 9415
subst 9377 9373 9309 9414 9416
+ 8802 8818
+ 3244 8856
= 9418 9419
spec 9401 64 9402
spec 9420 9300 9421
subst 9372 9374 9310 9417 9422
refl 9368
law 9424
subst 9371 9367 9310 9423 9425
+ 9225 1
+ 17 8856
= 9427 9428
spec 8052 3246 8053
spec 9429 9301 9430
subst 9306 9368 9311 9426 9431
subst 9306 9311 9223 9366 9432
* 51 8842
* 9292 8842
+ 9434 9435
* 51 9225
* 9296 9225
+ 9437 9438
= 9439 1
+ 8842 9435
+ 9225 9438
= 9442 9427
= 9438 1
+ 8778 8782
+ 9176 9445
+ 8801 8806
+ 9178 9447
= 9448 1
+ 8779 9445
+ 64 9450
+ 8803 9447
+ 3244 9452
= 9453 8818
+ 8803 8825
+ 8801 8832
= 9455 9456
+ 8899 1
+ 5 9458
= 8902 9459
all 9460
spec 34 8779 1709
spec 9461 8778 9462
spec 9457 8782 9463
refl 9451
law 9465
subst 9454 9450 9300 9464 9466
spec 9181 9445 9182
subst 9449 9451 9301 9467 9468
* 3278 8842
+ 9186 9470
* 5 9225
* 9295 9225
+ 9472 9473
= 9474 1
+ 9176 9470
+ 9178 9473
= 9477 9179
= 9473 1
* 3278 5
* 3278 3246
+ 9480 9481
* 9295 17
* 9295 8802
+ 9483 9484
= 9485 1
+ 8778 9481
+ 8801 9484
= 9488 8825
= 9484 1
* 112 3246
* 1 9491
* 127 8802
* 5 9493
= 9494 59
= 9493 1
* 657 112
* 2681 127
= 9498 8644
refl 9497
law 9500
subst 9499 657 3246 9197 9501
= 1 9498
* 2681 1
* 127 601
= 9504 9505
all 8664
spec 86 112 1709
spec 9507 17 9508
spec 9506 112 9509
subst 9503 9497 9491 9510 9501
subst 9496 9497 9025 9502 9511
subst 9496 9025 8781 9039 9512
refl 9492
law 9514
subst 9495 9491 8781 9513 9515
* 9295 1
* 5 2746
= 9517 9518
spec 85 112 8649
spec 9519 3246 9520
subst 9490 9492 8782 9516 9521
refl 9487
law 9523
subst 9489 9481 8782 9522 9524
+ 1 9484
= 9485 9526
= 9483 1
* 1 148
* 5 146
= 9530 59
spec 9195 5 9196
refl 9529
law 9533
subst 9531 148 8777 9532 9534
spec 9519 5 9520
subst 9528 9529 8778 9535 9536
refl 9482
law 9538
subst 9527 9480 8778 9537 9539
subst 9486 9487 9445 9525 9540
* 9295 25
+ 9483 9517
= 9542 9543
* 3239 8
* 3239 5
* 3239 1
+ 9546 9547
= 9545 9548
all 9549
spec 74 3278 1709
spec 9550 5 9551
spec 9544 3246 9552
subst 9479 9482 9445 9541 9553
refl 9476
law 9555
subst 9478 9470 9445 9554 9556
+ 1 9473
= 9474 9558
refl 9471
law 9560
subst 9559 9186 9176 9191 9561
subst 9475 9476 9446 9557 9562
* 9296 1
+ 59 9517
= 9564 9565
spec 79 3278 8224
spec 9566 8842 9567
subst 9444 9471 9446 9563 9568
subst 9444 9446 9301 9469 9569
refl 9441
law 9571
subst 9443 9435 9301 9570 9572
+ 1 9438
= 9439 9574
= 9437 1
* 51 3246
+ 358 9577
* 51 8802
+ 5349 9579
= 9580 1
+ 5 9577
+ 17 9579
= 9583 25
spec 56 3246 1709
refl 9582
law 9586
subst 9584 9577 3246 9585 9587
+ 1 9579
= 9580 9589
spec 56 5 1709
refl 9578
law 9592
subst 9590 358 5 9591 9593
subst 9581 9582 8842 9588 9594
* 51 25
+ 5349 55
= 9596 9597
* 51 8
+ 358 55
= 9599 9600
all 9601
spec 74 51 1709
spec 9602 5 9603
spec 9598 3246 9604
subst 9576 9578 8842 9595 9605
refl 9436
law 9607
subst 9575 9434 8842 9606 9608
subst 9440 9441 9302 9573 9609
* 9297 1
+ 55 9564
= 9611 9612
spec 8316 9292 8317
spec 9613 8842 9614
subst 9299 9436 9302 9610 9615
subst 9299 9302 9223 9433 9616
* 9293 747
* 9297 8773
= 9619 9611
refl 9618
law 9621
subst 9620 747 8842 9201 9622
* 1 8773
= 8774 9624
= 878 1
+ 9292 51
+ 9296 51
= 9628 1
+ 51 3278
+ 1 9630
+ 5 428
+ 51 8
= 9632 9633
spec 34 1 1709
spec 33 51 9635
spec 9634 3278 9636
+ 3278 51
+ 1 9638
+ 9295 51
+ 5 9640
= 9641 8
+ 9295 1
+ 1 9295
= 9643 9644
spec 15 3278 1709
spec 9645 51 9646
refl 9639
law 9648
subst 9642 9638 9630 9647 9649
+ 9296 1
+ 5 9643
= 9651 9652
spec 22 3278 8094
spec 9653 51 9654
subst 9629 9639 9631 9650 9655
subst 9629 9631 9293 9637 9656
s 9292
= 1 9628
+ 9292 0
s 9660
+ 9296 0
s 9662
= 9663 193
add0 9292
law 9665
refl 9661
law 9667
subst 9664 9660 9292 9666 9668
addS 9292 0
law 9670
subst 9629 9661 9658 9669 9671
refl 9627
law 9673
subst 9659 9627 9658 9672 9674
= 878 193
= 246 1
* 8944 1
* 8293 5
= 9679 1
+ 55 601
+ 358 9000
= 9682 1
+ 1 601
+ 5 9000
= 9685 8
spec 9195 1 9196
refl 9684
law 9688
subst 9686 601 3278 9687 9689
+ 1 9000
= 9682 9691
refl 9681
law 9693
subst 9692 55 1 2391 9694
subst 9683 9684 9292 9690 9695
* 8293 1
+ 55 2746
= 9697 9698
spec 8316 112 8317
spec 9699 1 9700
subst 9680 9681 9292 9696 9701
= 246 64
refl 266
law 9704
subst 9703 261 8944 9169 9705
subst 9677 9678 9292 9702 9706
refl 746
law 9708
subst 9676 266 9292 9707 9709
subst 9626 9658 9627 9675 9710
subst 9626 9627 9293 9657 9711
refl 748
law 9713
subst 9625 746 9293 9712 9714
subst 9291 9618 9294 9623 9715
subst 9291 9294 9223 9617 9716
refl 749
law 9718
subst 9290 748 9223 9717 9719
subst 8776 9224 8788 9289 9720
subst 8776 8788 753 9219 9721
gen 9722
gen 9723
gen 9724
gen 9725
mp 758 8772 9726
intro 9727
imp 727 7500
all 9729
imp 9730 89
all 9731
imp 9732 89
imp 204 9733
all 9734
spec 9734 1 1709
spec 92 1 1709
mp 92 9736 9737
intro 9738
imp 278 7500
all 9740
imp 9741 89
all 9742
imp 9743 89
imp 234 9744
imp 9734 9745
all 9746
imp 1614 736
all 9748
imp 9749 89
all 9750
imp 9751 89
imp 97 9752
ind 9734
* 6 112
s 9755
* 9756 1
* 294 0
s 9758
= 9757 9759
imp 9760 89
all 9761
imp 9762 89
imp 1614 9763
all 9764
spec 9750 0 1709
spec 181 1 1709
imp 97 186
imp 376 9768
imp 108 5440
imp 1267 9770
all 9771
spec 125 193 1709
spec 9772 0 9773
spec 9769 1 9774
mp 1614 9775 1709
spec 97 1 1709
mp 97 9776 9777
mp 180 9767 9778
intro 9779
dne 9780
intro 9781
gen 9782
mp 9765 9766 9783
intro 9784
intro 9785
mp 9753 9754 9786
spec 7435 5 7436
mp 102 9788 7438
mp 234 9789 1709
mp 204 1709 9790
= 7 238
imp 9792 89
all 9793
imp 9794 89
* 6923 17
s 9796
= 7510 9797
imp 9798 89
all 9799
imp 9800 89
imp 9795 9801
all 9802
imp 9803 89
all 9804
imp 9805 89
* 688 5
= 9807 7719
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
= 113 112
imp 9814 89
all 9815
imp 9816 89
* 802 5
= 9818 7731
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 7491 9825
imp 7666 9826
imp 6921 9827
imp 6914 9828
imp 6458 6971
imp 592 9830
all 9831
* 897 5
s 7757
= 9833 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
imp 234 9841
imp 7048 9842
imp 9832 9843
imp 6967 9844
all 9845
= 428 494
imp 9847 89
all 9848
imp 9849 89
= 59 902
imp 9851 89
all 9852
imp 9853 89
imp 672 9854
imp 592 9855
all 9856
* 930 5
* 6168 1
s 9859
= 9858 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 234 9867
imp 683 9868
imp 9857 9869
imp 9850 9870
all 9871
all 9872
spec 704 112 1709
spec 9873 17 9874
spec 9846 17 9875
spec 9829 5 9876
mp 668 9877 1709
mp 679 9878 1709
spec 92 17 1709
mp 9817 9879 9880
mp 952 9881 1709
= 7 241
imp 9883 89
all 9884
imp 9885 89
* 7862 17
s 9887
= 7894 9888
imp 9889 89
all 9890
imp 9891 89
imp 9886 9892
all 9893
imp 9894 89
all 9895
imp 9896 89
= 7 458
imp 9898 89
all 9899
imp 9900 89
* 7188 1
* 7219 17
s 9903
= 9902 9904
imp 9905 89
all 9906
imp 9907 89
imp 9901 9908
all 9909
imp 9910 89
all 9911
imp 9912 89
* 127 9888
+ 9914 17
* 7862 9915
s 9916
= 7894 9917
imp 9918 89
all 9919
imp 9920 89
imp 9886 9921
all 9922
* 17 7719
+ 9924 1
spec 9911 9925 1709
* 930 1
= 9927 5
imp 9928 89
all 9929
imp 9930 89
s 7968
* 7564 9932
* 112 9932
+ 9934 5
* 6923 9935
s 9936
= 1 9917
* 7862 1
s 9939
* 127 9940
+ 9941 1
* 7862 9942
s 9943
* 7864 9940
= 9944 9945
* 7219 1
s 9947
* 5 9948
+ 9949 1
* 7219 9950
s 9951
* 7219 5
s 9953
* 9954 9948
= 9952 9955
all 9956
spec 715 6923 1709
spec 9957 112 9958
spec 9946 5 9959
refl 9937
law 9961
subst 9938 9937 9933 9960 9962
= 1 127
imp 9964 89
* 7864 9888
= 7894 9966
imp 9967 89
all 9968
imp 9969 89
* 7219 240
s 9971
= 9927 9972
imp 9973 89
all 9974
imp 9975 89
* 9972 5
= 9927 9977
imp 9978 89
all 9979
imp 9980 89
imp 9976 9981
= 7814 17
imp 9983 89
all 9984
imp 9985 89
= 7814 69
imp 9987 89
all 9988
imp 9989 89
imp 9986 9990
all 9991
* 193 457
s 9993
spec 612 9994 1709
spec 9992 7564 9995
spec 9982 9932 9996
= 7 240
imp 9998 89
all 9999
imp 10000 89
= 9902 9972
imp 10002 89
all 10003
imp 10004 89
imp 7891 10005
spec 10006 1 1709
spec 210 1 1709
spec 209 127 10008
spec 615 1 1709
spec 614 127 10010
mp 9886 10011 1709
mp 3158 10009 10012
mp 9965 10013 1709
mp 10001 10007 10014
mp 7898 9997 10015
mp 9970 1709 10016
intro 10017
* 7219 112
s 10019
* 9972 10020
= 9902 10021
imp 10022 89
all 10023
imp 10024 89
subst 2748 1 127 1709 3087
* 458 902
s 10027
* 10028 1
= 10029 5
imp 10030 89
all 10031
imp 10032 89
* 9932 7564
= 1 9966
* 7864 1
* 1 7864
= 10036 10037
spec 66 7564 1709
spec 10038 9932 10039
refl 9933
law 10041
subst 10035 9933 10034 10040 10042
* 6138 1
= 10044 9888
imp 10045 89
all 10046
imp 10047 89
= 10029 10020
imp 10049 89
all 10050
imp 10051 89
* 10020 5
= 10029 10053
imp 10054 89
all 10055
imp 10056 89
imp 10052 10057
* 1022 935
s 10059
* 10060 1
= 10061 17
imp 10062 89
all 10063
imp 10064 89
= 10061 69
imp 10066 89
all 10067
imp 10068 89
imp 10065 10069
all 10070
spec 612 6109 1709
spec 10071 9932 10072
spec 10058 7564 10073
* 6109 17
= 10075 9932
spec 10046 17 1709
mp 10076 10077 1709
intro 10078
mp 10048 10074 10079
subst 10033 10034 9933 10043 10080
subst 10025 127 1 10026 10081
mp 9970 1709 10082
intro 10083
mp 9965 10018 10084
intro 10085
dne 10086
subst 9931 9933 9937 9963 10087
intro 10088
gen 10089
mp 9923 9926 10090
intro 10091
mp 9913 1709 10092
intro 10093
gen 10094
mp 9810 1709 10095
intro 10096
dne 10097
mp 9897 1709 10098
intro 10099
gen 10100
mp 9813 9882 10101
intro 10102
dne 10103
mp 9806 1709 10104
intro 10105
gen 10106
mp 9732 9791 10107
intro 10108
dne 10109
intro 10110
intro 10111
gen 10112
mp 9747 9787 10113
mp 9735 9739 10114
intro 10115
intro 10116
gen 10117
gen 10118
mp 745 9728 10119
intro 10120
s 148
* 17 10122
+ 10123 5
* 112 10124
s 10125
= 10126 1
* 17 17
* 5 10128
* 1 10129
* 1 17
+ 10131 3244
+ 10130 10132
+ 51 10133
s 657
* 10135 10122
= 1 10136
= 10136 1
+ 51 3244
+ 51 10131
* 10139 10140
+ 51 3246
+ 51 8777
* 10142 10143
= 10144 1
+ 10130 3244
+ 10140 10146
* 5 8781
+ 10148 3246
+ 10143 10149
= 10150 1
+ 10131 10146
+ 51 10152
+ 8777 10149
+ 51 10154
= 10155 428
+ 10148 1
+ 8777 10157
+ 8777 1
+ 10148 10159
= 10158 10160
+ 8800 8
+ 8800 1
+ 5 10163
= 10162 10164
all 10165
spec 34 10131 1709
spec 10166 10130 10167
spec 10161 3244 10168
refl 10153
law 10170
subst 10156 10152 10133 10169 10171
+ 10143 1
+ 51 10159
= 10173 10174
+ 8312 1
= 10176 9633
all 10177
spec 23 51 1709
spec 10178 10131 10179
spec 10175 10146 10180
subst 10151 10153 10134 10172 10181
* 51 10140
* 3244 10140
+ 10183 10184
* 51 10143
* 3246 10143
+ 10186 10187
= 10188 1
+ 10140 10184
+ 10143 10187
= 10191 10173
= 10187 1
+ 3244 10130
+ 3246 1
+ 1 3246
= 10195 10196
spec 15 3244 1709
spec 10197 10130 10198
* 3244 10131
+ 9097 10200
* 3246 51
* 3246 8777
+ 10202 10203
= 10204 1
+ 3244 10200
+ 3246 10203
= 10207 10195
= 10203 1
* 1 10128
* 5 10210
* 5 8780
* 17 10212
= 10213 1
* 64 10128
spec 9106 10128 9107
* 59 10128
* 69 8780
* 1 8780
= 10218 10219
= 70 10131
spec 66 5 1709
spec 10221 1 10222
refl 10217
law 10224
subst 10220 59 64 10223 10225
= 1 10218
spec 3270 1 3271
spec 84 10128 10228
subst 10227 10217 10211 10229 10225
subst 10214 10217 10215 10226 10230
subst 10214 10215 10130 10216 10231
* 17 10131
* 5 10233
* 112 8777
* 17 10235
= 10236 70
= 10235 1
* 10131 17
* 8777 1
* 5 601
= 10240 10241
spec 85 17 8649
spec 10242 17 10243
* 70 17
* 148 112
= 10246 3278
spec 3301 1 3302
refl 10245
law 10249
subst 10247 70 10131 10248 10250
= 1 10246
spec 9036 1 9037
spec 3269 17 10253
subst 10252 10245 10233 10254 10250
subst 10238 10245 10239 10251 10255
subst 10238 10239 10210 10244 10256
refl 10234
law 10258
subst 10237 10233 10210 10257 10259
spec 3312 10131 3313
subst 10209 10234 10211 10260 10261
subst 10209 10211 10130 10232 10262
refl 10206
law 10264
subst 10208 10200 10130 10263 10265
+ 1 10203
= 10204 10267
spec 53 3244 1709
refl 10201
law 10270
subst 10268 9097 3244 10269 10271
subst 10205 10206 10194 10266 10272
* 3246 428
+ 10202 3310
= 10274 10275
* 8802 8
* 8802 5
+ 10278 9030
= 10277 10279
all 10280
spec 74 3244 1709
spec 10281 51 10282
spec 10276 10131 10283
subst 10193 10201 10194 10273 10284
subst 10193 10194 10146 10199 10285
refl 10190
law 10287
subst 10192 10184 10146 10286 10288
+ 1 10187
= 10188 10290
= 10186 1
* 51 10131
+ 1708 10293
* 51 8777
+ 1708 10295
= 10296 1
+ 51 10293
+ 51 10295
= 10299 428
spec 56 10131 1709
refl 10298
law 10302
subst 10300 10293 10131 10301 10303
+ 1 10295
= 10296 10305
refl 10294
law 10307
subst 10306 1708 51 1710 10308
subst 10297 10298 10140 10304 10309
* 51 428
+ 1708 55
= 10311 10312
spec 9602 51 9603
spec 10313 10131 10314
subst 10292 10294 10140 10310 10315
refl 10185
law 10317
subst 10291 10183 10140 10316 10318
subst 10189 10190 10147 10289 10319
* 10142 1
+ 55 3310
= 10321 10322
spec 8316 3244 8317
spec 10323 10140 10324
subst 10145 10185 10147 10320 10325
subst 10145 10147 10134 10182 10326
* 10139 706
* 10142 10122
= 10329 10321
= 10122 1
+ 10131 51
+ 1 8777
= 10159 10333
spec 15 10131 1709
spec 10334 51 10335
s 10131
+ 8777 51
= 1 10338
= 10338 1
+ 10131 0
s 10341
+ 8777 0
s 10343
= 10344 193
add0 10131
law 10346
refl 10342
law 10348
subst 10345 10341 10131 10347 10349
addS 10131 0
law 10351
subst 10340 10342 10337 10350 10352
refl 10332
law 10354
subst 10339 10332 10337 10353 10355
= 10122 193
refl 706
law 10358
subst 10357 70 10131 10248 10359
subst 10331 10337 10332 10356 10360
subst 10331 10332 10140 10336 10361
refl 10328
law 10363
subst 10330 706 10140 10362 10364
* 1 10122
= 10136 10366
= 10135 1
+ 3244 51
spec 10197 51 10198
s 3244
+ 3246 51
= 1 10372
= 10372 1
+ 3244 0
s 10375
+ 3246 0
s 10377
= 10378 193
add0 3244
law 10380
refl 10376
law 10382
subst 10379 10375 3244 10381 10383
addS 3244 0
law 10385
subst 10374 10376 10371 10384 10386
refl 10369
law 10388
subst 10373 10369 10371 10387 10389
= 10135 193
refl 711
law 10392
subst 10391 69 3244 3303 10393
subst 10368 10371 10369 10390 10394
subst 10368 10369 10139 10370 10395
refl 712
law 10397
subst 10367 711 10139 10396 10398
subst 10138 10328 10141 10365 10399
subst 10138 10141 10134 10327 10400
subst 10137 712 10134 10401 10398
+ 10133 51
+ 8777 3246
+ 10148 10404
+ 10405 51
= 10406 1
+ 51 10132
+ 10130 10408
+ 10148 428
+ 51 10157
= 10410 10411
* 17 8805
+ 10413 8
+ 10413 1
+ 5 10415
= 10414 10416
all 10417
spec 34 10130 1709
spec 10418 51 10419
spec 10412 10132 10420
+ 10132 51
+ 10130 10422
+ 10404 51
+ 10148 10424
= 10425 10157
= 10424 1
+ 10131 10139
+ 8777 428
= 10429 10174
spec 10166 51 10167
spec 10430 3244 10431
+ 10131 10369
+ 8777 10372
= 10434 10159
refl 10433
law 10436
subst 10435 10369 10139 10370 10437
+ 10404 1
+ 8777 10195
= 10439 10440
+ 8800 5
+ 10442 1
= 10443 10162
all 10444
spec 23 10131 1709
spec 10445 3244 10446
spec 10441 51 10447
subst 10427 10433 10428 10438 10448
subst 10427 10428 10408 10432 10449
refl 10423
law 10451
subst 10426 10422 10408 10450 10452
+ 10405 1
+ 10148 10439
= 10454 10455
+ 10413 5
+ 10457 1
= 10458 10414
all 10459
spec 23 10130 1709
spec 10460 10132 10461
spec 10456 51 10462
subst 10407 10423 10409 10453 10463
subst 10407 10409 10134 10421 10464
s 10133
= 1 10406
+ 10133 0
s 10468
+ 10405 0
s 10470
= 10471 193
add0 10133
law 10473
refl 10469
law 10475
subst 10472 10468 10133 10474 10476
addS 10133 0
law 10478
subst 10407 10469 10466 10477 10479
refl 10403
law 10481
subst 10467 10403 10466 10480 10482
= 10126 193
= 10125 1
* 1 3244
+ 10486 5
+ 1 10487
* 17 10488
* 5 3246
+ 10490 17
+ 5 10491
* 112 10492
= 10493 1
* 17 10487
+ 70 10495
* 112 10491
+ 148 10497
= 10498 1
+ 10131 10495
+ 8777 10497
= 10501 10159
= 10497 1
* 17 10486
+ 10504 69
* 112 10490
+ 10506 657
= 10507 1
+ 10130 69
+ 10148 657
= 10510 10157
refl 10509
law 10512
subst 10511 69 3244 3303 10513
+ 1 657
= 10507 10515
= 10506 1
* 17 3244
* 1 10518
* 5 9491
= 10520 59
= 9491 1
* 3244 17
spec 3312 17 3313
* 69 17
= 9497 3278
refl 10525
law 10527
subst 10526 69 3244 3303 10528
= 1 9497
* 657 1
* 112 70
= 10531 10532
spec 9036 5 9037
spec 10533 17 10534
subst 10530 10525 10518 10535 10528
subst 10522 10525 10523 10529 10536
subst 10522 10523 10129 10524 10537
refl 10519
law 10539
subst 10521 10518 10129 10538 10540
* 10131 3244
spec 10242 3244 10243
* 70 3244
* 148 3246
= 10545 8779
refl 10544
law 10547
subst 10546 70 10131 10248 10548
= 1 10545
spec 3269 3244 10253
subst 10550 10544 10504 10551 10548
subst 10517 10544 10542 10549 10552
subst 10517 10542 10519 10543 10553
subst 10517 10519 10130 10541 10554
refl 10505
law 10556
subst 10516 10504 10130 10555 10557
subst 10508 10509 10146 10514 10558
+ 10490 1
* 112 10560
+ 10506 601
= 10561 10562
spec 9003 10486 9004
spec 10563 5 10564
subst 10503 10505 10146 10559 10565
refl 10500
law 10567
subst 10502 10495 10146 10566 10568
+ 1 10497
= 10498 10570
refl 10496
law 10572
subst 10571 70 10131 10248 10573
subst 10499 10500 10152 10569 10574
spec 9003 1 9004
spec 8161 10487 10576
subst 10494 10496 10152 10575 10577
subst 10494 10152 10133 10169 10578
= 10125 601
= 10124 1
+ 10487 1
+ 10491 5
= 10583 1
+ 10486 13
+ 10490 8
+ 5 10560
= 10586 10587
* 17 8802
+ 10589 8
+ 10589 1
+ 5 10591
= 10590 10592
all 10593
spec 34 10486 1709
spec 10594 1 10595
spec 10588 5 10596
+ 10486 8
+ 10490 18
= 10599 10560
refl 10598
law 10601
subst 10600 8 13 8360 10602
+ 10491 1
+ 10490 25
= 10604 10605
+ 10589 5
+ 10607 1
= 10608 10590
all 10609
spec 23 10486 1709
spec 10610 5 10611
spec 10606 1 10612
subst 10584 10598 10585 10603 10613
subst 10584 10585 10488 10597 10614
= 10124 13
= 10123 1
* 5 10140
* 17 10143
= 10619 1
+ 5 10486
spec 7469 10486 7470
* 5 10131
+ 8145 10623
* 17 8777
+ 8148 10625
= 10626 1
+ 5 10623
+ 17 10625
= 10629 25
= 10625 1
* 64 17
spec 9106 17 9107
* 59 17
* 69 112
= 10635 3278
refl 10634
law 10637
subst 10636 59 64 10223 10638
= 1 10635
spec 84 17 10228
subst 10640 10634 10623 10641 10638
subst 10631 10634 10632 10639 10642
subst 10631 10632 10486 10633 10643
refl 10628
law 10645
subst 10630 10623 10486 10644 10646
+ 1 10625
= 10626 10648
refl 10624
law 10650
subst 10649 8145 5 8171 10651
subst 10627 10628 10621 10647 10652
spec 8178 10131 8179
subst 10620 10624 10621 10653 10654
subst 10620 10621 10487 10622 10655
= 10123 70
refl 707
law 10658
subst 10657 706 10140 10362 10659
subst 10617 10618 10487 10656 10660
refl 708
law 10662
subst 10616 707 10487 10661 10663
subst 10581 10582 10488 10615 10664
refl 709
law 10666
subst 10580 708 10488 10665 10667
subst 10485 10489 10133 10579 10668
refl 710
law 10670
subst 10484 709 10133 10669 10671
subst 10127 10466 10403 10483 10672
subst 10127 10403 10134 10465 10673
subst 10127 10134 712 10402 10674
gen 10675
gen 10676
gen 10677
mp 716 10121 10678
intro 10679
* 5455 5
* 6109 1
s 10682
= 10681 10683
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
= 58 240
imp 10691 89
all 10692
spec 6920 193 1709
spec 432 1 1709
mp 432 10694 10695
imp 848 186
imp 6763 10697
spec 9772 17 9773
spec 10698 112 10699
+ 193 5
= 10701 17
spec 725 5 1709
+ 6 17
= 10704 1
+ 51 13
+ 168 5
= 1 10707
= 10707 1
+ 51 17
+ 10710 5
= 10711 1
+ 51 18
= 10713 428
refl 9633
law 10715
subst 10714 8 13 8360 10716
+ 10710 1
+ 51 25
= 10718 10719
spec 10178 5 10179
spec 10720 1 10721
subst 10712 9633 10706 10717 10722
= 10707 13
= 168 1
+ 5 51
spec 7469 51 7470
+ 17 51
= 1 10728
= 10728 1
+ 5 0
s 10731
+ 17 0
s 10733
= 10734 193
add0 5
law 10736
refl 10732
law 10738
subst 10735 10731 5 10737 10739
addS 5 0
law 10741
subst 10730 10732 6 10740 10742
refl 10726
law 10744
subst 10729 10726 6 10743 10745
subst 10725 10726 8312 10727 10746
refl 7
law 10748
subst 10724 6 8312 10747 10749
subst 10709 10176 10706 10723 10750
subst 10708 7 10706 10751 10749
+ 428 5
spec 10178 1 10179
spec 10177 5 10754
= 10704 42
= 6 1
+ 1 51
spec 15 1 1709
spec 14 51 10759
= 1 10726
= 10726 1
+ 1 0
s 10763
= 10732 193
add0 1
law 10766
refl 10764
law 10768
subst 10765 10763 1 10767 10769
addS 1 0
law 10771
subst 10762 10764 193 10770 10772
refl 10758
law 10774
subst 10761 10758 193 10773 10775
subst 10757 10758 428 10760 10776
refl 10701
law 10778
subst 10756 193 428 10777 10779
subst 10705 10753 10706 10755 10780
subst 10705 10706 7 10752 10781
subst 10705 7 17 1709 10782
mp 10702 10703 10783
intro 10784
mp 727 10700 10785
mp 1311 10786 1709
mp 7491 10696 10787
* 7070 5
s 10044
= 10789 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
* 5455 1
* 5454 5454
* 5454 10799
s 10800
= 10798 10801
imp 10802 89
all 10803
= 428 5454
imp 10805 89
all 10806
imp 10807 89
spec 655 684 1709
spec 4948 240 4949
mp 4938 10810 4951
mp 6967 10811 1709
mp 10808 10809 10812
* 241 902
s 10814
* 10815 5
s 10029
= 10816 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
* 238 17
* 238 7069
* 10825 10826
+ 10827 5
* 7070 10828
= 10829 10790
imp 10830 89
all 10831
imp 10832 89
* 261 5454
* 4711 10834
+ 10835 1
spec 10822 10836 1709
* 5455 10836
* 6109 10835
s 10839
= 10838 10840
spec 10831 10835 1709
= 10829 1
* 5455 10835
+ 10844 10798
* 7070 10827
+ 10846 10789
= 10847 1
+ 10844 10801
* 7069 7069
* 7069 10850
s 10851
+ 10846 10852
= 10853 1
* 801 10835
s 10855
+ 10844 10856
* 6022 10827
s 10858
+ 10846 10859
= 10860 1
+ 5455 801
* 10862 10835
s 10863
+ 7070 6022
* 10865 10827
s 10866
* 1 10827
s 10868
= 10867 10869
= 1 6138
= 6138 1
+ 261 168
* 10873 457
s 10874
+ 238 261
* 10876 494
s 10877
= 10878 1
+ 5454 801
s 10880
= 1 10865
+ 7070 1
+ 7069 1
s 10884
= 10883 10885
spec 11 5454 1709
spec 10886 801 10887
refl 10862
law 10889
subst 10882 10862 10881 10888 10890
= 10878 193
* 10876 1
+ 249 266
= 10893 10894
+ 241 5
* 10896 1
* 241 1
+ 10898 59
= 10897 10899
all 10900
spec 80 261 1709
spec 10901 168 10902
spec 10895 457 10903
refl 10875
law 10905
subst 10892 10874 10880 10904 10906
subst 10879 10881 10862 10891 10907
s 4238
= 6138 10909
+ 261 17
s 10911
= 1 10876
addS 261 17
law 10914
refl 10873
law 10916
subst 10913 10873 10912 10915 10917
= 241 193
+ 238 112
= 1 10920
refl 10911
law 10922
subst 10921 10911 127 1709 10923
refl 238
law 10925
subst 10919 127 10911 10924 10926
subst 8323 10912 10873 10918 10927
refl 6109
law 10929
subst 10910 238 10873 10928 10930
subst 10872 10875 10862 10908 10931
subst 10871 6109 10862 10932 10930
refl 10864
law 10934
subst 10870 10862 6109 10933 10935
+ 10844 10855
s 10937
+ 10846 10858
s 10939
= 10940 193
= 1 10866
* 10865 1
* 7070 1
* 6022 1
+ 10944 10945
= 10943 10946
+ 10815 5
* 10948 1
* 10815 1
+ 10950 59
= 10949 10951
all 10952
spec 80 5455 1709
spec 10953 801 10954
spec 10947 10835 10955
refl 10863
law 10957
subst 10942 10863 10937 10956 10958
refl 10938
law 10960
subst 10941 10937 10863 10959 10961
addS 10844 10855
law 10963
subst 10861 10938 10864 10962 10964
subst 10861 10864 10840 10936 10965
+ 10846 193
= 10853 10967
= 1 10858
= 10858 1
* 168 4711
* 457 10834
* 10971 10972
* 494 10826
* 1 10974
= 10975 10851
* 261 10825
= 1 10977
= 10977 1
* 261 377
* 238 5173
= 10981 249
refl 10980
law 10983
subst 10982 377 457 1709 10984
+ 10490 8777
+ 3244 10986
+ 5 10987
= 1 10981
= 10981 1
+ 5 3244
* 8944 10991
* 8293 8783
= 10993 1
+ 10991 10986
+ 8783 1
+ 17 10195
= 10996 10997
spec 8052 3244 8053
spec 10998 10986 10999
* 51 10991
* 112 10991
+ 11001 11002
* 51 8783
* 127 8783
+ 11004 11005
= 11006 1
+ 10991 11002
+ 8783 11005
= 11009 10996
= 11005 1
+ 8777 10490
+ 1 8800
= 10163 11013
spec 15 8777 1709
spec 11014 10490 11015
* 112 3244
+ 148 11017
* 127 3246
+ 146 11019
= 11020 1
+ 8777 11017
+ 8800 11019
= 11023 10163
= 11019 1
* 5 657
* 17 2681
= 11027 70
refl 11026
law 11029
subst 11028 657 3246 9197 11030
* 8777 17
* 8800 1
* 17 2746
= 11033 11034
spec 3270 112 3271
spec 11035 17 11036
* 148 17
* 146 112
= 11039 3278
refl 11038
law 11041
subst 11040 148 8777 9532 11042
= 1 11039
* 146 1
* 127 70
= 11045 11046
spec 9507 5 9508
spec 11047 17 11048
subst 11044 11038 11017 11049 11042
subst 11025 11038 11032 11043 11050
subst 11025 11032 11026 11037 11051
subst 11025 11026 10490 11031 11052
refl 11022
law 11054
subst 11024 11017 10490 11053 11055
+ 1 11019
= 11020 11057
refl 11018
law 11059
subst 11058 148 8777 9532 11060
subst 11021 11022 11012 11056 11061
* 127 25
+ 146 2746
= 11063 11064
* 240 8
+ 3274 8309
= 11066 11067
all 11068
spec 74 112 1709
spec 11069 5 11070
spec 11065 3244 11071
subst 11011 11018 11012 11062 11072
subst 11011 11012 10986 11016 11073
refl 11008
law 11075
subst 11010 11002 10986 11074 11076
+ 1 11005
= 11006 11078
= 11004 1
* 51 3244
+ 358 11081
+ 5349 9577
= 11083 1
+ 5 11081
+ 17 9577
= 11086 25
spec 56 3244 1709
refl 11085
law 11089
subst 11087 11081 3244 11088 11090
+ 1 9577
= 11083 11092
refl 11082
law 11094
subst 11093 358 5 9591 11095
subst 11084 11085 10991 11091 11096
spec 9598 3244 9604
subst 11080 11082 10991 11097 11098
refl 11003
law 11100
subst 11079 11001 10991 11099 11101
subst 11007 11008 10995 11077 11102
spec 9699 10991 9700
subst 10994 11003 10995 11103 11104
subst 10994 10995 10988 11000 11105
* 8944 377
* 8293 5173
= 11108 9697
= 5173 1
* 10710 5
* 8944 17
= 11112 1
+ 358 69
+ 5349 657
= 11115 1
+ 5 69
+ 17 657
= 11118 25
refl 11117
law 11120
subst 11119 69 3244 3303 11121
= 11115 10515
refl 11114
law 11124
subst 11123 358 5 9591 11125
subst 11116 11117 10991 11122 11126
= 9678 9681
spec 8316 17 8317
spec 11128 5 11129
subst 11113 11114 10991 11127 11130
= 5173 10131
= 261 1
spec 6574 51 6575
= 1 9151
= 9151 1
= 9156 193
add0 17
law 11138
refl 10734
law 11140
subst 11137 10733 17 11139 11141
addS 17 0
law 11143
subst 11136 10734 168 11142 11144
refl 10728
law 11146
subst 11135 10728 168 11145 11147
subst 11133 10728 10710 11134 11148
refl 377
law 11150
subst 11132 168 10710 11149 11151
subst 11110 11111 10991 11131 11152
refl 11107
law 11154
subst 11109 377 10991 11153 11155
* 1 5173
= 10981 11157
subst 11158 261 8944 9169 10984
subst 10990 11107 10992 11156 11159
subst 10990 10992 10988 11106 11160
subst 10989 10980 10988 11161 10984
+ 5 8777
* 10710 11163
+ 17 8800
* 8944 11165
= 11166 1
+ 3244 10490
+ 11163 11168
+ 3246 10589
+ 11165 11170
= 11171 1
+ 8777 11168
+ 5 11173
+ 8800 11170
+ 17 11175
= 11176 25
= 11175 1
+ 3244 11012
+ 8800 10589
+ 3246 11180
= 11181 10195
refl 11179
law 11183
subst 11182 11012 10986 11016 11184
+ 8800 10195
+ 3246 10163
= 11186 11187
+ 8915 8
+ 8915 1
+ 5 11190
= 11189 11191
all 11192
spec 34 8777 1709
spec 11193 3244 11194
spec 11188 10490 11195
subst 11178 11179 10987 11185 11196
refl 11174
law 11198
subst 11177 11173 10987 11197 11199
+ 11165 1
+ 17 10163
= 11201 11202
spec 8052 8777 8053
spec 11203 11168 11204
subst 11172 11174 10988 11200 11205
* 51 11163
* 17 11163
+ 11207 11208
* 51 11165
* 112 11165
+ 11210 11211
= 11212 1
+ 11163 11208
+ 11165 11211
= 11215 11201
= 11211 1
+ 69 10625
* 112 8800
+ 657 11219
= 11220 1
+ 3244 10625
+ 3246 11219
= 11223 10195
= 11219 1
* 3244 112
spec 3312 112 3313
* 657 127
= 11228 8644
refl 10635
law 11230
subst 11229 69 3244 3303 11231
= 1 11228
spec 10533 112 10534
subst 11233 10635 10625 11234 11231
subst 11225 10635 11226 11232 11235
subst 11225 11226 10490 11227 11236
refl 11222
law 11238
subst 11224 10625 10490 11237 11239
+ 1 11219
= 11220 11241
refl 11218
law 11243
subst 11242 69 3244 3303 11244
subst 11221 11222 11168 11240 11245
* 112 25
+ 657 601
= 11247 11248
spec 9003 5 9004
spec 11249 8777 11250
subst 11217 11218 11168 11246 11251
refl 11214
law 11253
subst 11216 11208 11168 11252 11254
+ 1 11211
= 11212 11256
= 11210 1
+ 358 10295
* 51 8800
+ 5349 11260
= 11261 1
+ 5 10295
+ 17 11260
= 11264 25
spec 56 8777 1709
refl 11263
law 11267
subst 11265 10295 8777 11266 11268
+ 1 11260
= 11261 11270
refl 11259
law 11272
subst 11271 358 5 9591 11273
subst 11262 11263 11163 11269 11274
spec 9598 8777 9604
subst 11258 11259 11163 11275 11276
refl 11209
law 11278
subst 11257 11207 11163 11277 11279
subst 11213 11214 11169 11255 11280
spec 11128 11163 11129
subst 11167 11209 11169 11281 11282
subst 11167 11169 10988 11206 11283
* 10710 4711
* 8944 10825
= 11286 9678
= 10825 1
* 8944 5
* 8293 17
= 11290 1
+ 358 148
+ 5349 146
= 11293 1
+ 5 148
+ 17 146
= 11296 25
refl 11295
law 11298
subst 11297 148 8777 9532 11299
+ 1 146
= 11293 11301
refl 11292
law 11303
subst 11302 358 5 9591 11304
subst 11294 11295 11163 11300 11305
spec 9699 5 9700
subst 11291 11292 11163 11306 11307
= 10825 10131
refl 4711
law 11310
subst 11309 261 8944 9169 11311
subst 11288 11289 11163 11308 11312
refl 11285
law 11314
subst 11287 4711 11163 11313 11315
* 1 10825
= 10977 11317
refl 10971
law 11319
subst 11318 168 10710 11149 11320
subst 10979 11285 11164 11316 11321
subst 10979 11164 10988 11284 11322
subst 10979 10988 10980 11162 11323
subst 10979 10980 5454 10985 11324
subst 10978 10971 5454 11325 11320
* 7069 1
= 11327 10851
= 1 10974
= 10974 1
* 457 261
* 11331 5454
* 494 238
* 11333 7069
* 1 7069
= 11334 11335
spec 4252 261 4253
refl 11332
law 11338
subst 11336 11331 5454 11337 11339
= 1 11334
* 11333 1
* 494 249
= 11342 11343
spec 4283 261 4284
spec 11344 5454 11345
subst 11341 11332 10972 11346 11339
subst 11330 11332 10799 11340 11347
refl 10972
law 11349
subst 11329 10972 10799 11348 11350
refl 10800
law 11352
subst 11328 10799 10972 11351 11353
subst 10976 5454 10971 11326 11354
* 10825 1
* 6022 11356
* 10977 3226
= 11357 11358
* 6068 59
* 902 1
* 246 11361
= 11360 11362
all 11363
* 241 17
* 11365 59
* 502 70
= 11366 11367
all 11368
all 11369
spec 663 168 1709
spec 11370 457 11371
spec 11364 4711 11372
spec 11359 10834 11373
subst 10970 10973 10800 11355 11374
refl 10855
law 11376
subst 10969 10855 10800 11375 11377
refl 10849
law 11379
subst 10968 10800 10855 11378 11380
subst 10854 10857 10840 10966 11381
+ 10846 1
= 10847 11383
refl 10845
law 11385
subst 11384 10798 10801 1709 11386
subst 10848 10849 10840 11382 11387
+ 10827 1
* 7070 11389
+ 10846 10944
= 11390 11391
* 10815 8
+ 10816 10950
= 11393 11394
all 11395
spec 74 5455 1709
spec 11396 10835 11397
spec 11392 1 11398
subst 10843 10845 10840 11388 11399
mp 10841 10842 11400
intro 11401
mp 10833 10837 11402
intro 11403
mp 10824 1709 11404
intro 11405
gen 11406
mp 10804 10813 11407
intro 11408
dne 11409
mp 10797 1709 11410
intro 11411
gen 11412
mp 10693 10788 11413
intro 11414
dne 11415
mp 10690 1709 11416
intro 11417
gen 11418
mp 233 1709 11419
intro 11420
dne 11421
intro 11422
intro 11423
intro 11424
intro 11425
gen 11426
gen 11427
gen 11428
gen 11429
mp 705 10680 11430
intro 11431
* 2681 69
= 11433 1
* 112 83
* 112 69
* 127 11436
= 11437 1
* 112 9105
* 146 148
= 1 11440
spec 11047 70 11048
refl 659
law 11443
subst 11441 659 11439 11442 11444
= 11437 2746
= 11436 1
* 17 148
= 1 11448
= 11448 1
= 11448 70
refl 9105
law 11452
subst 11451 70 10131 10248 11453
subst 11450 10623 10486 10644 11454
subst 11449 9105 10486 11455 11453
* 17 64
= 11017 1
* 1 69
= 11026 59
refl 11459
law 11461
subst 11460 69 3244 3303 11462
* 10131 5
spec 10242 5 10243
* 70 5
= 11038 10131
refl 11466
law 11468
subst 11467 70 10131 10248 11469
= 1 11038
spec 3269 5 10253
subst 11471 11466 11457 11472 11469
subst 11458 11466 11464 11470 11473
subst 11458 11464 11459 11465 11474
subst 11458 11459 10486 11463 11475
= 11436 601
refl 83
law 11478
subst 11477 59 64 10223 11479
subst 11447 11457 10486 11476 11480
subst 11447 10486 9105 11456 11481
refl 11435
law 11483
subst 11446 83 9105 11482 11484
subst 11438 11439 659 11445 11485
spec 9506 59 9509
subst 11434 11435 659 11486 11487
gen 11488
gen 11489
gen 11490
gen 11491
mp 664 11432 11492
intro 11493
spec 646 1 1709
mp 592 11495 1709
* 17 10128
s 11497
= 529 11498
imp 11499 89
all 11500
imp 11501 89
s 59
* 6 11503
= 11504 650
spec 11500 11503 1709
s 64
* 193 11507
* 1 1
* 1 11509
s 11510
= 11508 11511
subst 2683 5 193 1709 2744
* 6 5
s 11514
* 5700 11515
= 11516 1
+ 11509 11510
+ 11509 11518
+ 11509 11519
+ 1 11520
+ 1 11521
+ 1 11522
+ 51 11523
+ 51 11524
* 193 193
* 193 11526
s 11527
* 6 6
* 6 11529
s 11530
= 1 11531
= 11531 1
+ 11524 51
+ 648 649
+ 648 11535
+ 648 11536
+ 5 11537
+ 5 11538
+ 5 11539
+ 51 11540
+ 11541 51
= 11542 1
+ 11523 51
+ 51 11544
+ 11540 51
+ 51 11546
= 11547 428
= 11546 1
+ 51 11522
+ 1 11550
spec 9634 11522 9636
+ 11522 51
+ 1 11553
+ 11539 51
+ 5 11555
= 11556 8
= 11555 1
+ 51 11521
+ 1 11559
spec 9634 11521 9636
+ 11521 51
+ 1 11562
+ 11538 51
+ 5 11564
= 11565 8
= 11564 1
+ 51 11520
+ 1 11568
spec 9634 11520 9636
+ 11520 51
+ 1 11571
+ 11537 51
+ 5 11573
= 11574 8
= 11573 1
+ 51 11519
+ 11509 11577
+ 648 428
+ 648 1
+ 51 11580
= 11579 11581
+ 10128 8
+ 10128 1
+ 5 11584
= 11583 11585
all 11586
spec 34 11509 1709
spec 11587 51 11588
spec 11582 11519 11589
+ 11519 51
+ 11509 11591
+ 11536 51
+ 648 11593
= 11594 11580
= 11593 1
+ 51 11518
+ 11509 11597
spec 11582 11518 11589
+ 11518 51
+ 11509 11600
+ 11535 51
+ 648 11602
= 11603 11580
= 11602 1
+ 51 11510
+ 11509 11606
spec 11582 11510 11589
+ 11510 51
+ 11509 11609
+ 649 51
+ 648 11611
= 11612 11580
+ 649 1
+ 1 649
= 11614 11615
spec 15 11510 1709
spec 11616 51 11617
refl 11610
law 11619
subst 11613 11609 11606 11618 11620
+ 11535 1
+ 648 11614
= 11622 11623
+ 10128 5
+ 11625 1
= 11626 11583
all 11627
spec 23 11509 1709
spec 11628 11510 11629
spec 11624 51 11630
subst 11605 11610 11607 11621 11631
subst 11605 11607 11597 11608 11632
refl 11601
law 11634
subst 11604 11600 11597 11633 11635
+ 11536 1
+ 648 11622
= 11637 11638
spec 11628 11518 11629
spec 11639 51 11640
subst 11596 11601 11598 11636 11641
subst 11596 11598 11577 11599 11642
refl 11592
law 11644
subst 11595 11591 11577 11643 11645
+ 11537 1
+ 648 11637
= 11647 11648
spec 11628 11519 11629
spec 11649 51 11650
subst 11576 11592 11578 11646 11651
subst 11576 11578 11568 11590 11652
refl 11572
law 11654
subst 11575 11571 11568 11653 11655
+ 11538 1
+ 5 11647
= 11657 11658
spec 22 11520 8094
spec 11659 51 11660
subst 11567 11572 11569 11656 11661
subst 11567 11569 11559 11570 11662
refl 11563
law 11664
subst 11566 11562 11559 11663 11665
+ 11539 1
+ 5 11657
= 11667 11668
spec 22 11521 8094
spec 11669 51 11670
subst 11558 11563 11560 11666 11671
subst 11558 11560 11550 11561 11672
refl 11554
law 11674
subst 11557 11553 11550 11673 11675
+ 11540 1
+ 5 11667
= 11677 11678
spec 22 11522 8094
spec 11679 51 11680
subst 11549 11554 11551 11676 11681
subst 11549 11551 11524 11552 11682
refl 11545
law 11684
subst 11548 11544 11524 11683 11685
+ 11541 1
+ 51 11677
= 11687 11688
spec 10178 11523 10179
spec 11689 51 11690
subst 11543 11545 11525 11686 11691
s 11524
= 1 11542
+ 11524 0
s 11695
+ 11541 0
s 11697
= 11698 193
add0 11524
law 11700
refl 11696
law 11702
subst 11699 11695 11524 11701 11703
addS 11524 0
law 11705
subst 11543 11696 11693 11704 11706
refl 11534
law 11708
subst 11694 11534 11693 11707 11709
= 11531 193
= 11530 1
+ 1 11509
+ 1 11713
+ 51 11714
* 428 11715
+ 5 648
+ 5 11717
+ 51 11718
* 8312 11719
= 11720 1
+ 1 11519
+ 11715 11722
+ 5 11536
+ 11719 11724
= 11725 1
+ 11714 11722
+ 51 11727
+ 11718 11724
+ 51 11729
= 11730 428
= 11729 1
+ 11713 11722
+ 1 11733
+ 11717 11724
+ 5 11735
= 11736 8
= 11735 1
+ 11509 11722
+ 1 11739
+ 648 11724
+ 5 11741
= 11742 8
+ 648 8
+ 5 11580
= 11744 11745
spec 11587 1 11588
spec 11746 11519 11747
refl 11740
law 11749
subst 11743 11739 11521 11748 11750
+ 11717 1
= 11752 11745
spec 22 11509 8094
spec 11753 11722 11754
subst 11738 11740 11522 11751 11755
refl 11734
law 11757
subst 11737 11733 11522 11756 11758
+ 11718 1
+ 5 11752
= 11760 11761
spec 22 11713 8094
spec 11762 11722 11763
subst 11732 11734 11523 11759 11764
refl 11728
law 11766
subst 11731 11727 11523 11765 11767
+ 11719 1
+ 51 11760
= 11769 11770
spec 10178 11714 10179
spec 11771 11722 11772
subst 11726 11728 11524 11768 11773
* 51 11715
* 1 11715
+ 11775 11776
* 51 11719
* 5 11719
+ 11778 11779
= 11780 1
+ 11715 11776
+ 11719 11779
= 11783 11769
= 11779 1
* 1 11714
+ 52 11786
* 5 11718
+ 8145 11788
= 11789 1
+ 1 11786
+ 5 11788
= 11792 8
= 11788 1
* 1 11713
+ 11509 11795
* 5 11717
+ 648 11797
= 11798 11580
* 5 8
+ 648 59
= 11800 11801
spec 73 1 8199
spec 11802 11509 11803
refl 11796
law 11805
subst 11799 11795 11518 11804 11806
spec 11802 11713 11803
subst 11794 11796 11519 11807 11808
refl 11791
law 11810
subst 11793 11786 11519 11809 11811
+ 1 11788
= 11789 11813
refl 11787
law 11815
subst 11814 52 1 2389 11816
subst 11790 11791 11722 11812 11817
spec 8213 11714 8214
subst 11785 11787 11722 11818 11819
refl 11782
law 11821
subst 11784 11776 11722 11820 11822
+ 1 11779
= 11780 11824
= 11778 1
* 51 11714
+ 1708 11827
* 51 11718
+ 1708 11829
= 11830 1
+ 51 11827
+ 51 11829
= 11833 428
= 11829 1
* 51 11713
+ 55 11836
* 51 11717
+ 358 11838
= 11839 1
+ 1 11836
+ 5 11838
= 11842 8
= 11838 1
* 51 11509
+ 55 11845
* 51 648
+ 358 11847
= 11848 1
+ 1 11845
+ 5 11847
= 11851 8
spec 56 11509 1709
refl 11850
law 11854
subst 11852 11845 11509 11853 11855
+ 1 11847
= 11848 11857
refl 11846
law 11859
subst 11858 55 1 2391 11860
subst 11849 11850 11713 11856 11861
spec 9602 1 9603
spec 9601 11509 11863
subst 11844 11846 11713 11862 11864
refl 11841
law 11866
subst 11843 11836 11713 11865 11867
+ 1 11838
= 11839 11869
refl 11837
law 11871
subst 11870 55 1 2391 11872
subst 11840 11841 11714 11868 11873
spec 9601 11713 11863
subst 11835 11837 11714 11874 11875
refl 11832
law 11877
subst 11834 11827 11714 11876 11878
+ 1 11829
= 11830 11880
refl 11828
law 11882
subst 11881 1708 51 1710 11883
subst 11831 11832 11715 11879 11884
spec 10313 11714 10314
subst 11826 11828 11715 11885 11886
refl 11777
law 11888
subst 11825 11775 11715 11887 11889
subst 11781 11782 11723 11823 11890
spec 8316 1 8317
spec 8315 11715 11892
subst 11721 11777 11723 11891 11893
subst 11721 11723 11524 11774 11894
* 428 11526
* 8312 11529
= 11897 8313
= 11529 1
* 428 428
* 8312 8312
= 11901 1
+ 428 11713
spec 10177 11713 10754
* 1 428
+ 10311 11905
* 51 8312
* 5 8312
+ 11907 11908
= 11909 1
+ 428 11905
+ 8312 11908
= 11912 10176
= 11908 1
+ 52 11509
+ 8145 648
+ 1 648
= 11916 11917
refl 11915
law 11919
subst 11918 52 1 2389 11920
spec 8213 1 8214
subst 11914 11915 11713 11921 11922
refl 11911
law 11924
subst 11913 11905 11713 11923 11925
+ 1 11908
= 11909 11927
= 11907 1
+ 1708 358
= 11930 1
+ 51 55
+ 51 358
= 11933 428
refl 11932
law 11935
subst 11934 55 1 2391 11936
+ 1 358
= 11930 11938
refl 10312
law 11940
subst 11939 1708 51 1710 11941
subst 11931 11932 428 11937 11942
spec 10313 1 10314
subst 11929 10312 428 11943 11944
refl 11906
law 11946
subst 11928 10311 428 11945 11947
subst 11910 11911 11903 11926 11948
spec 8315 428 11892
subst 11902 11906 11903 11949 11950
subst 11902 11903 11715 11904 11951
* 428 193
* 8312 6
= 11954 8313
refl 11953
law 11956
subst 11955 193 428 10777 11957
* 1 6
= 11529 11959
refl 11526
law 11961
subst 11960 193 428 10777 11962
subst 11899 11953 11900 11958 11963
subst 11899 11900 11715 11952 11964
refl 11896
law 11966
subst 11898 11526 11715 11965 11967
* 1 11529
= 11530 11969
refl 11527
law 11971
subst 11970 193 428 10777 11972
subst 11712 11896 11716 11968 11973
subst 11712 11716 11524 11895 11974
refl 11528
law 11976
subst 11711 11527 11524 11975 11977
subst 11533 11693 11534 11710 11978
subst 11533 11534 11525 11692 11979
subst 11532 11528 11525 11980 11977
+ 51 428
+ 51 11713
* 11982 11983
+ 51 8312
+ 51 11717
* 11985 11986
= 11987 1
+ 1 11722
+ 51 11989
+ 11983 11990
+ 5 11724
+ 51 11992
+ 11986 11993
= 11994 1
+ 11713 11990
+ 51 11996
+ 11717 11993
+ 51 11998
= 11999 428
= 11998 1
+ 11509 11990
+ 1 12002
+ 648 11993
+ 5 12004
= 12005 8
= 12004 1
+ 11509 11989
+ 51 12008
+ 648 11992
+ 51 12010
= 12011 428
= 12010 1
spec 11746 11722 11747
subst 12013 11740 11522 11751 12014
refl 12009
law 12016
subst 12012 12008 11522 12015 12017
spec 11582 11989 11589
subst 12007 12009 11550 12018 12019
refl 12003
law 12021
subst 12006 12002 11550 12020 12022
spec 11753 11990 11754
subst 12001 12003 11551 12023 12024
subst 12001 11551 11524 11552 12025
refl 11997
law 12027
subst 12000 11996 11524 12026 12028
+ 11986 1
+ 51 11752
= 12030 12031
spec 10178 11713 10179
spec 12032 11990 12033
subst 11995 11997 11525 12029 12034
* 51 11983
* 428 11983
+ 12036 12037
* 51 11986
* 8312 11986
+ 12039 12040
= 12041 1
+ 11983 12037
+ 11986 12040
= 12044 12030
= 12040 1
+ 1 11518
+ 11983 12047
+ 5 11535
+ 11986 12049
= 12050 1
+ 11713 12047
+ 51 12052
+ 11717 12049
+ 51 12054
= 12055 428
= 12054 1
+ 11509 12047
+ 1 12058
+ 648 12049
+ 5 12060
= 12061 8
spec 11746 11518 11747
refl 12059
law 12064
subst 12062 12058 11722 12063 12065
spec 11753 12047 11754
subst 12057 12059 11989 12066 12067
refl 12053
law 12069
subst 12056 12052 11989 12068 12070
spec 12032 12047 12033
subst 12051 12053 11990 12071 12072
* 1 11983
+ 12036 12074
* 5 11986
+ 12039 12076
= 12077 1
+ 11983 12074
+ 11986 12076
= 12080 12030
= 12076 1
+ 52 11795
+ 8145 11797
= 12084 1
+ 1 11795
+ 5 11797
= 12087 8
refl 12086
law 12089
subst 12088 11795 11518 11804 12090
+ 1 11797
= 12084 12092
refl 12083
law 12094
subst 12093 52 1 2389 12095
subst 12085 12086 12047 12091 12096
spec 8213 11713 8214
subst 12082 12083 12047 12097 12098
refl 12079
law 12100
subst 12081 12074 12047 12099 12101
+ 1 12076
= 12077 12103
= 12039 1
+ 1708 11836
+ 1708 11838
= 12107 1
+ 51 11836
+ 51 11838
= 12110 428
refl 12109
law 12112
subst 12111 11836 11713 11865 12113
= 12107 11869
refl 12106
law 12116
subst 12115 1708 51 1710 12117
subst 12108 12109 11983 12114 12118
spec 10313 11713 10314
subst 12105 12106 11983 12119 12120
refl 12075
law 12122
subst 12104 12036 11983 12121 12123
subst 12078 12079 12048 12102 12124
spec 8315 11983 11892
subst 12046 12075 12048 12125 12126
subst 12046 12048 11990 12073 12127
refl 12043
law 12129
subst 12045 12037 11990 12128 12130
+ 1 12040
= 12041 12132
refl 12038
law 12134
subst 12133 12036 11983 12121 12135
subst 12042 12043 11991 12131 12136
* 11985 1
+ 55 8313
= 12138 12139
spec 8316 428 8317
spec 12140 11983 12141
subst 11988 12038 11991 12137 12142
subst 11988 11991 11525 12035 12143
* 193 1
s 12145
* 11982 12146
* 11985 11515
= 12148 12138
= 11515 1
+ 11713 51
+ 11717 51
= 12152 1
+ 51 11509
+ 1 12154
spec 9634 11509 9636
+ 11509 51
+ 1 12157
+ 648 51
+ 5 12159
= 12160 8
= 11580 11917
spec 15 11509 1709
spec 12162 51 12163
refl 12158
law 12165
subst 12161 12157 12154 12164 12166
spec 11753 51 11754
subst 12153 12158 12155 12167 12168
subst 12153 12155 11983 12156 12169
s 11713
= 1 12152
+ 11713 0
s 12173
+ 11717 0
s 12175
= 12176 193
add0 11713
law 12178
refl 12174
law 12180
subst 12177 12173 11713 12179 12181
addS 11713 0
law 12183
subst 12153 12174 12171 12182 12184
refl 12151
law 12186
subst 12172 12151 12171 12185 12187
= 11515 193
= 11514 1
* 428 1
* 8312 5
= 12192 1
+ 55 11509
+ 358 648
= 12195 11917
refl 12194
law 12197
subst 12196 55 1 2391 12198
spec 8315 1 11892
subst 12193 12194 11713 12199 12200
= 11514 64
refl 12145
law 12203
subst 12202 193 428 10777 12204
subst 12190 12191 11713 12201 12205
refl 12146
law 12207
subst 12189 12145 11713 12206 12208
subst 12150 12171 12151 12188 12209
subst 12150 12151 11983 12170 12210
refl 12147
law 12212
subst 12149 12146 11983 12211 12213
* 1 11515
= 11516 12215
s 193
= 5700 1
+ 428 51
+ 8312 51
= 12220 1
+ 51 10758
+ 51 10726
= 12223 428
refl 12222
law 12225
subst 12224 10758 428 10760 12226
spec 10177 51 10754
subst 12221 12222 11982 12227 12228
s 428
= 1 12220
+ 428 0
s 12232
+ 8312 0
s 12234
= 12235 193
add0 428
law 12237
refl 12233
law 12239
subst 12236 12232 428 12238 12240
addS 428 0
law 12242
subst 12221 12233 12230 12241 12243
refl 12219
law 12245
subst 12231 12219 12230 12244 12246
= 5700 193
refl 12217
law 12249
subst 12248 193 428 10777 12250
subst 12218 12230 12219 12247 12251
subst 12218 12219 11982 12229 12252
* 12217 12146
refl 12254
law 12255
subst 12216 12217 11982 12253 12256
subst 11517 12147 11984 12214 12257
subst 11517 11984 11525 12144 12258
subst 11517 11525 11528 11981 12259
subst 11512 193 5 11513 12260
mp 11505 11506 12261
intro 12262
mp 11502 1709 12263
intro 12264
gen 12265
mp 196 11496 12266
intro 12267
dne 12268
intro 12269
gen 12270
mp 656 11494 12271
intro 12272
spec 198 1 1709
spec 3181 1 3182
mp 592 12275 1709
subst 2748 1 0 1709 3087
mp 3179 12276 12277
intro 12278
mp 192 12274 12279
intro 12280
gen 12281
mp 647 12273 12282
intro 12283
= 8 261
imp 12285 89
all 12286
imp 12287 89
imp 12288 631
imp 592 12289
all 12290
imp 12291 635
imp 12292 89
imp 12293 89
imp 592 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 643 12299
all 12300
imp 216 89
all 12302
imp 12303 89
imp 12304 631
imp 592 12305
all 12306
imp 12307 200
imp 12308 89
imp 12309 89
imp 592 12310
imp 12311 89
imp 12312 89
all 12313
imp 12314 89
ind 643
= 59 168
imp 12317 89
all 12318
imp 12319 89
imp 12304 12320
imp 592 12321
all 12322
imp 102 89
imp 12323 12324
imp 12325 89
imp 12326 89
imp 432 12327
imp 12328 89
spec 12313 193 1709
mp 432 1709 10695
= 428 0
imp 12332 89
all 12333
imp 12334 89
spec 181 0 1709
imp 108 592
imp 588 12337
all 12338
spec 125 51 1709
spec 12339 1 12340
spec 12338 0 12341
mp 592 12342 1709
mp 12304 12343 1709
mp 12335 12336 12344
intro 12345
dne 12346
intro 12347
intro 12348
gen 12349
mp 12323 1709 12350
mp 102 12351 7438
intro 12352
mp 12326 12331 12353
intro 12354
mp 12329 12330 12355
intro 12356
mp 12315 12316 12357
= 8 238
imp 12359 89
all 12360
imp 12361 89
imp 12362 631
imp 592 12363
all 12364
imp 848 89
imp 12365 12366
imp 12367 89
imp 12368 89
imp 592 12369
imp 12370 89
imp 12371 89
all 12372
imp 12373 89
* 5 168
= 428 12375
imp 12376 89
all 12377
imp 12378 89
* 17 261
= 59 12380
imp 12381 89
all 12382
imp 12383 89
imp 12288 12384
imp 592 12385
all 12386
= 113 12375
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
imp 12387 12392
imp 12393 89
imp 12394 89
imp 12379 12395
imp 12396 89
spec 12372 11959 1709
= 428 168
imp 12399 89
all 12400
imp 12401 89
spec 599 1 1709
spec 598 6 12403
mp 592 12404 1709
spec 432 5 1709
mp 12402 12405 12406
mp 12379 1709 12407
= 1 168
imp 12409 89
= 70 112
imp 12411 89
all 12412
imp 12413 89
= 70 148
imp 12415 89
all 12416
imp 12417 89
imp 12414 12418
spec 612 1 1709
spec 611 5 12420
spec 12419 168 12421
imp 672 720
imp 592 12423
spec 12424 1 1709
mp 592 12425 1709
spec 614 17 10010
spec 209 168 10008
mp 12288 12428 1709
mp 12410 12429 1709
mp 278 12427 12430
mp 627 12426 12431
mp 631 12422 12432
mp 12384 1709 12433
intro 12434
= 64 12375
spec 12382 5 1709
= 10131 12380
subst 2748 1 168 1709 3087
* 1 261
= 266 12440
spec 66 168 1709
spec 12441 5 12442
subst 12438 168 1 12439 12443
mp 12436 12437 12444
intro 12445
mp 12384 1709 12446
intro 12447
mp 12410 12435 12448
intro 12449
dne 12450
intro 12451
intro 12452
gen 12453
mp 12387 1709 12454
= 8 12375
imp 12456 89
all 12457
imp 12458 89
spec 6566 1 6567
spec 7615 11959 12460
mp 121 12461 1709
spec 622 1 1709
spec 621 6 12463
mp 12402 12464 12406
mp 12459 12462 12465
mp 12391 12455 12466
intro 12467
mp 12394 12408 12468
intro 12469
mp 12397 12398 12470
intro 12471
intro 12472
mp 121 1709 1709
intro 12474
intro 12475
mp 636 1709 12476
intro 12477
dne 12478
mp 121 12473 12479
intro 12480
mp 634 1709 1709
intro 12482
intro 12483
mp 636 1709 12484
intro 12485
dne 12486
mp 634 12481 12487
intro 12488
mp 637 1709 1709
intro 12490
intro 12491
mp 639 1709 12492
intro 12493
dne 12494
mp 637 12489 12495
intro 12496
mp 639 1709 6741
intro 12498
dne 12499
mp 592 12497 12500
intro 12501
mp 640 12502 1709
mp 12374 1709 12503
intro 12504
gen 12505
mp 642 1709 12506
intro 12507
dne 12508
intro 12509
gen 12510
mp 12301 12358 12511
gen 12512
mp 645 12284 12513
intro 12514
+ 8148 1
= 12516 69
imp 12517 89
all 12518
imp 12519 89
= 25 8148
imp 12521 89
all 12522
imp 12523 89
= 113 8989
imp 12525 89
all 12526
imp 12527 89
+ 8989 1
= 12529 5
imp 12530 89
all 12531
imp 12532 89
imp 12533 121
imp 12528 12534
spec 7616 8145 7617
spec 12535 59 12536
= 5 8145
imp 2708 121
spec 110 5 1709
spec 12539 8145 12540
= 1 8148
refl 8145
law 12543
subst 12542 8145 5 8171 12544
mp 12538 12541 12545
mp 12524 12537 12546
= 12529 148
imp 12548 89
all 12549
imp 12550 89
imp 592 12551
imp 9817 12552
= 147 9000
imp 12554 89
all 12555
imp 12556 89
imp 108 12557
imp 7666 12558
all 12559
= 6311 112
imp 12561 89
all 12562
imp 12563 89
+ 3249 1
= 12565 148
imp 12566 89
all 12567
imp 12568 89
imp 108 12569
imp 12564 12570
all 12571
all 12572
spec 157 5 1709
spec 12573 5 12574
spec 12560 51 12575
spec 12553 1 12576
mp 6776 12577 6778
mp 592 12578 1709
mp 12520 12547 12579
intro 12580
gen 12581
gen 12582
mp 623 12515 12583
intro 12584
+ 10728 1
= 12586 10726
imp 12587 89
all 12588
imp 12589 89
= 8867 18
imp 12591 89
all 12592
imp 12593 89
imp 12594 7613
all 12595
spec 166 5 1709
spec 12596 1 12597
spec 164 51 12598
= 169 10726
imp 12600 89
all 12601
imp 12602 89
= 12586 168
imp 12604 89
all 12605
imp 12606 89
+ 9151 1
= 12608 261
imp 12609 89
all 12610
imp 12611 89
= 12608 5
imp 12613 89
all 12614
imp 12615 89
imp 5440 12616
imp 12612 12617
+ 8324 1
= 12619 17
imp 12620 89
all 12621
imp 12622 89
= 12619 5
imp 12624 89
all 12625
imp 12626 89
imp 108 12627
imp 12623 12628
all 12629
spec 125 10726 1709
spec 12630 6 12631
spec 12618 10758 12632
= 10726 6
imp 10730 12616
spec 110 10726 1709
spec 12635 6 12636
refl 6
law 12638
subst 12409 6 8312 10747 12639
subst 10730 8312 6 12640 10727
mp 12634 12637 12641
mp 12607 12633 12642
= 7 10726
imp 12644 89
all 12645
imp 12646 89
= 400 168
imp 12648 89
all 12649
imp 12650 89
imp 186 5440
imp 12651 12652
spec 6831 193 6832
spec 12653 10758 12654
mp 173 12655 1709
= 193 10758
imp 10757 186
spec 110 193 1709
spec 12658 10758 12659
subst 10761 10758 428 10760 10775
subst 10757 428 10758 12661 10777
mp 12657 12660 12662
mp 12647 12656 12663
mp 12603 12643 12664
mp 12590 12599 12665
intro 12666
gen 12667
gen 12668
mp 616 12585 12669
intro 12670
= 2746 657
imp 12672 89
all 12673
imp 12674 89
* 112 64
= 12676 69
spec 12673 64 1709
* 127 3244
= 12679 1
* 601 5
* 9000 17
= 12682 10131
refl 12681
law 12684
subst 12683 601 17 1709 12685
= 1 12682
spec 9507 1 9508
spec 9035 5 12688
subst 12687 12681 12676 12689 12685
subst 12680 12681 69 12686 12690
mp 12677 12678 12691
intro 12692
mp 12675 1709 12693
intro 12694
gen 12695
mp 604 1709 12696
intro 12697
dne 12698
intro 12699
gen 12700
gen 12701
gen 12702
mp 613 12671 12703
intro 12704
+ 1708 1
= 12706 69
imp 12707 89
all 12708
imp 12709 89
= 428 1708
imp 12711 89
all 12712
imp 12713 89
= 12706 5
imp 12715 89
all 12716
imp 12717 89
imp 12718 592
imp 12714 12719
spec 12339 1708 12340
spec 12720 59 12721
= 51 1708
= 51 1
imp 12724 592
spec 110 51 1709
spec 12725 1708 12726
= 1 1708
refl 1708
law 12729
subst 12728 1708 51 1710 12730
mp 12723 12727 12731
mp 12714 12722 12732
= 12706 148
imp 12734 89
all 12735
imp 12736 89
imp 592 12737
imp 782 12738
= 7677 9000
imp 12740 89
all 12741
imp 12742 89
imp 108 12743
imp 668 12744
all 12745
spec 7692 5 7693
spec 12746 51 12747
spec 12739 1 12748
mp 588 12749 1709
mp 592 12750 1709
mp 12710 12733 12751
intro 12752
intro 12753
gen 12754
gen 12755
mp 600 12705 12756
intro 12757
= 51 365
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 363 12763
imp 12764 89
= 51 300
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
imp 298 12770
imp 12771 89
= 51 388
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 386 12777
imp 12778 89
imp 12772 12779
imp 376 12780
all 12781
all 12782
imp 12765 89
imp 12783 12784
imp 12785 89
imp 12786 89
imp 12765 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
spec 582 51 1709
s 1708
= 357 12794
imp 12795 89
all 12796
imp 12797 89
* 1 12794
+ 12799 51
= 51 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12798 12805
imp 12806 89
* 168 51
s 12808
= 7 12809
imp 12810 89
all 12811
imp 12812 89
* 1 12809
+ 12814 5
= 51 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12813 12820
imp 12821 89
* 380 51
s 12823
= 379 12824
imp 12825 89
all 12826
imp 12827 89
* 1 12824
+ 12829 377
= 51 12830
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 12828 12835
imp 12836 89
imp 12822 12837
imp 376 12838
all 12839
all 12840
imp 12807 89
imp 12841 12842
imp 12843 89
imp 12844 89
imp 12807 12845
imp 12846 89
spec 12790 51 1709
+ 356 0
= 12849 12794
spec 12796 0 1709
= 12849 1
+ 51 51
= 1 12794
= 12794 1
= 1 12853
= 12853 1
+ 51 0
s 12858
= 12859 193
add0 51
law 12861
refl 12859
law 12863
subst 12860 12858 51 12862 12864
addS 51 0
law 12866
subst 12857 12859 356 12865 12867
refl 12853
law 12869
subst 12856 12853 356 12868 12870
= 12794 193
refl 12794
law 12873
subst 12872 1708 51 1710 12874
subst 12855 356 12853 12871 12875
subst 12854 12794 12853 12876 12874
+ 12853 0
add0 12853
law 12879
= 12849 10763
refl 12849
law 12882
subst 12881 356 12853 12871 12883
subst 12852 12878 12853 12880 12884
subst 12852 12853 12794 12877 12885
mp 12850 12851 12886
intro 12887
mp 12798 1709 12888
* 0 12794
+ 12890 51
= 51 12891
spec 12802 0 1709
= 1 12891
= 12891 1
+ 0 51
spec 3 51 1709
= 12891 10758
= 12890 1
* 0 12853
spec 49 12853 1709
= 12890 48
refl 12890
law 12903
subst 12902 12794 12853 12876 12904
subst 12899 12900 0 12901 12905
refl 12891
law 12907
subst 12898 12890 0 12906 12908
subst 12895 12896 51 12897 12909
subst 12894 12891 51 12910 12908
mp 12892 12893 12911
intro 12912
mp 12804 12889 12913
intro 12914
mp 12807 1709 12915
mp 12841 1709 6844
mp 12807 12917 12915
intro 12918
mp 12844 12916 12919
intro 12920
mp 12847 12848 12921
intro 12922
mp 12792 12793 12923
intro 12924
mp 584 12758 12925
intro 12926
imp 204 89
spec 236 1 1709
spec 235 5 12929
mp 12928 12930 1709
mp 186 1709 12931
intro 12932
dne 12933
intro 12934
gen 12935
gen 12936
mp 572 12927 12937
intro 12938
= 239 4897
imp 12940 89
all 12941
imp 12942 89
+ 4902 127
= 17 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
imp 12943 12949
imp 12950 89
imp 12951 89
imp 4894 12952
imp 12953 89
imp 12954 89
imp 372 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 4922 104
imp 12963 12964
all 12965
all 12966
imp 567 12967
all 12968
imp 424 104
imp 1676 12970
all 12971
all 12972
ind 567
spec 426 5 1709
mp 1676 12975 1709
subst 2708 51 1 4882 12976
intro 12977
intro 12978
gen 12979
gen 12980
mp 12973 12974 12981
= 17 266
imp 12983 89
imp 1146 12984
imp 12985 89
imp 12986 89
all 12987
= 400 5089
imp 12989 89
all 12990
imp 12991 89
+ 5094 112
= 17 12993
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 12992 12998
imp 12999 89
imp 13000 89
imp 5083 13001
imp 13002 89
imp 13003 89
imp 372 13004
imp 13005 89
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
= 5 249
imp 13013 89
imp 2248 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13012 13019
spec 538 17 1709
spec 13020 5 13021
mp 12963 13022 1709
= 17 249
imp 13024 89
imp 2248 13025
imp 13026 89
imp 13027 89
all 13028
= 239 5089
imp 13030 89
all 13031
imp 13032 89
+ 5094 127
= 17 13034
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 13033 13039
imp 13040 89
imp 13041 89
imp 5083 13042
imp 13043 89
imp 13044 89
imp 372 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 5155 89
imp 5202 13054
imp 13055 89
imp 13056 89
imp 372 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
= 5 10898
imp 13066 89
imp 2574 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 13065 13072
spec 538 112 1709
spec 13073 5 13074
mp 13053 13075 1709
= 11365 1
mp 13024 1709 1709
intro 13078
intro 13079
mp 13026 1709 13080
intro 13081
dne 13082
subst 7967 17 249 13083 7974
= 11365 10898
imp 2574 2708
imp 1740 13086
imp 2500 104
imp 1372 13088
all 13089
spec 13090 5 1709
spec 13087 1 13091
= 112 246
imp 13093 89
imp 3345 13094
mp 3345 1709 1709
intro 13096
intro 13097
mp 13095 1709 13098
intro 13099
dne 13100
mp 3345 13092 13101
mp 2248 1709 1709
intro 13103
intro 13104
mp 13026 1709 13105
intro 13106
dne 13107
mp 2248 13102 13108
refl 246
law 13110
subst 13085 5 1 13109 13111
subst 13077 249 17 13084 13112
mp 13093 1709 1709
intro 13114
intro 13115
mp 13095 1709 13116
intro 13117
dne 13118
subst 3235 246 17 13113 13119
mp 3166 1709 13120
intro 13121
gen 13122
mp 13029 13076 13123
intro 13124
dne 13125
mp 37 1709 13126
intro 13127
gen 13128
mp 12988 13023 13129
intro 13130
dne 13131
intro 13132
intro 13133
gen 13134
gen 13135
intro 13136
gen 13137
mp 12969 12982 13138
mp 568 12939 13139
intro 13140
imp 12988 89
= 112 249
imp 13143 89
imp 2248 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
s 11365
= 7 13150
imp 13151 89
all 13152
imp 13153 89
* 1 13150
+ 13155 5
= 112 13156
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 13154 13161
imp 13162 89
imp 13163 89
all 13164
imp 5281 89
all 13166
imp 13167 89
all 13168
spec 455 5 1709
spec 13169 1 13170
spec 453 112 13171
= 127 10898
imp 13173 89
imp 2574 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
spec 13177 1 1709
= 127 365
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 363 13185
imp 13186 89
= 457 300
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 298 13192
imp 13193 89
= 457 388
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 386 13199
imp 13200 89
imp 13194 13201
imp 1116 13202
all 13203
all 13204
= 169 1121
imp 13206 89
all 13207
imp 13208 89
+ 1126 17
= 127 13210
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 13209 13215
imp 13216 89
imp 13217 89
imp 13205 13218
imp 13219 89
imp 13220 89
imp 13187 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
spec 2246 17 1709
= 357 5350
imp 13228 89
all 13229
imp 13230 89
+ 5355 51
= 112 13232
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 13231 13237
imp 13238 89
* 380 127
s 13240
= 379 13241
imp 13242 89
all 13243
imp 13244 89
* 1 13241
+ 13246 377
= 240 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13245 13252
imp 13253 89
imp 959 13254
imp 498 13255
all 13256
all 13257
imp 13258 13164
imp 13259 89
imp 13260 89
imp 13239 13261
imp 13262 89
spec 13224 5 1709
mp 13239 1709 1709
= 400 1222
imp 13266 89
all 13267
imp 13268 89
* 5394 240
s 13270
= 5469 13271
imp 13272 89
all 13273
imp 13274 89
* 1 13271
+ 13276 4711
= 457 13277
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 13275 13282
imp 13283 89
imp 6107 13284
imp 13269 13285
* 380 457
s 13287
= 379 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 377
= 494 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
imp 815 13301
imp 5159 13302
all 13303
spec 13304 5 1709
spec 13286 1 13305
= 2415 1022
imp 13307 89
all 13308
imp 13309 89
imp 6347 5440
imp 6620 13311
spec 6831 457 6832
spec 13312 458 13313
mp 498 13314 1709
spec 102 457 1709
mp 13310 13315 13316
mp 4891 13306 13317
mp 959 13318 1709
intro 13319
intro 13320
gen 13321
gen 13322
mp 13258 1709 13323
mp 13163 13324 1709
intro 13325
mp 13260 13265 13326
intro 13327
mp 13263 13264 13328
intro 13329
mp 13226 13227 13330
intro 13331
mp 2248 1709 13332
+ 503 1
* 4895 17
s 13335
= 13334 13336
imp 13337 89
all 13338
imp 13339 89
* 1 13336
+ 13341 502
= 112 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 13340 13347
imp 13348 89
= 239 13336
imp 13350 89
all 13351
imp 13352 89
+ 13341 127
= 112 13354
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 13353 13359
imp 13360 89
* 5087 112
s 13362
= 1046 13363
imp 13364 89
all 13365
imp 13366 89
* 1 13363
+ 13368 240
= 127 13369
imp 13370 89
all 13371
imp 13372 89
imp 13373 89
imp 13367 13374
imp 13375 89
= 7 13363
imp 13377 89
all 13378
imp 13379 89
+ 13368 5
= 127 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13380 13386
imp 13387 89
imp 13388 3235
imp 13376 13389
* 5140 127
s 13391
= 169 13392
imp 13393 89
all 13394
imp 13395 89
* 1 13392
+ 13397 17
= 240 13398
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
imp 13396 13403
imp 13404 89
= 7 13392
imp 13406 89
all 13407
imp 13408 89
+ 13397 5
= 240 13410
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 13409 13415
imp 13416 89
imp 13417 104
imp 13405 13418
all 13419
imp 6107 104
imp 6095 13421
all 13422
all 13423
= 494 329
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 327 13429
imp 13430 89
= 494 341
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 340 13436
imp 13437 89
imp 13438 104
imp 13431 13439
all 13440
all 13441
all 13442
spec 354 17 1709
spec 13443 5 13444
spec 13424 238 13445
spec 13420 112 13446
spec 13390 249 13447
mp 13361 13448 1709
= 1046 241
imp 13450 89
all 13451
imp 13452 89
= 1887 458
imp 13454 89
all 13455
imp 13456 89
* 458 112
s 13458
= 7 13459
imp 13460 89
all 13461
imp 13462 89
* 1 13459
+ 13464 5
= 127 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13463 13470
imp 13471 89
+ 1121 1
= 13473 13363
imp 13474 89
all 13475
imp 13476 89
+ 13368 1120
= 127 13478
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 13477 13483
imp 13484 89
imp 13472 13485
imp 13457 13486
imp 4891 13255
all 13488
spec 13489 127 1709
spec 13487 1 13490
spec 92 238 1709
mp 13453 13491 13492
mp 13163 13493 1709
mp 13349 13449 13494
mp 13143 13333 13495
intro 13496
mp 13146 13180 13497
intro 13498
mp 13179 1709 13499
intro 13500
gen 13501
mp 13165 13172 13502
intro 13503
dne 13504
intro 13505
mp 481 1709 1709
intro 13507
intro 13508
mp 483 1709 13509
intro 13510
dne 13511
mp 481 13506 13512
intro 13513
mp 465 1709 1709
intro 13515
intro 13516
mp 483 1709 13517
intro 13518
dne 13519
mp 465 13514 13520
intro 13521
mp 484 1709 1709
intro 13523
intro 13524
mp 486 1709 13525
intro 13526
dne 13527
mp 484 13522 13528
intro 13529
mp 486 1709 5998
intro 13531
dne 13532
mp 372 13530 13533
intro 13534
mp 487 13535 1709
mp 13149 1709 13536
intro 13537
gen 13538
mp 489 1709 13539
intro 13540
dne 13541
mp 13142 1709 13542
intro 13543
gen 13544
mp 492 1709 13545
intro 13546
dne 13547
intro 13548
gen 13549
gen 13550
mp 539 13141 13551
intro 13552
imp 316 89
all 13554
+ 759 5
= 13556 17
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
imp 340 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
* 193 5
spec 444 13567 1709
spec 13566 17 13568
imp 348 89
all 13570
imp 13571 89
spec 13570 1 1709
= 13556 240
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 340 13578
imp 13579 89
imp 13580 348
* 685 1
+ 13582 5
= 13583 457
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 5118 13588
imp 13589 89
imp 13590 5127
all 13591
= 309 494
imp 13593 89
all 13594
imp 13595 89
imp 13596 89
imp 298 13597
imp 13598 89
= 494 300
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 298 13604
imp 13605 89
imp 13599 13606
all 13607
all 13608
spec 449 112 1709
spec 13609 17 13610
spec 13592 5 13611
spec 13581 1 13612
mp 316 13613 1709
mp 307 13573 13614
intro 13615
mp 13572 1709 13616
intro 13617
gen 13618
mp 13555 13569 13619
intro 13620
dne 13621
gen 13622
gen 13623
gen 13624
mp 456 13553 13625
intro 13626
mp 298 1709 1709
intro 13628
intro 13629
mp 315 1709 13630
intro 13631
dne 13632
mp 298 1709 13633
mp 313 1709 1709
intro 13635
intro 13636
mp 315 1709 13637
intro 13638
dne 13639
spec 331 1 1709
+ 7550 17
= 13642 42
= 759 328
spec 66 294 1709
spec 13644 1 13645
refl 309
law 13647
subst 13643 308 299 13646 13648
= 1 13642
subst 13650 309 127 1709 13648
subst 2680 309 300 13649 13651
mp 301 13641 13652
intro 13653
mp 333 1709 13654
intro 13655
gen 13656
mp 312 13640 13657
intro 13658
dne 13659
mp 304 13634 13660
intro 13661
intro 13662
gen 13663
gen 13664
gen 13665
gen 13666
mp 450 13627 13667
intro 13668
= 279 168
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 278 13674
imp 13675 89
imp 13676 89
all 13677
imp 13678 89
imp 443 13679
all 13680
= 7 168
imp 13682 89
all 13683
imp 13684 89
+ 529 5
= 13686 0
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13685 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
ind 443
+ 58 0
= 13698 0
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 432 13703
imp 13704 89
spec 13694 0 1709
* 193 0
+ 13707 0
= 13708 0
spec 13700 0 1709
* 6 0
+ 13711 0
= 13712 1
mul0 193
law 13714
add0 13707
law 13716
subst 13713 13707 0 13715 13717
mp 13709 13710 13718
intro 13719
mp 13702 12331 13720
intro 13721
mp 13705 13706 13722
intro 13723
mp 13696 13697 13724
+ 249 5
= 13726 261
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 9795 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
mp 437 1709 1709
intro 13737
intro 13738
mp 439 1709 13739
intro 13740
dne 13741
+ 10898 5
= 13743 238
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 9886 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
= 6 261
imp 13754 89
= 5389 238
imp 13756 89
all 13757
imp 13758 89
+ 249 168
= 13760 261
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 13759 13765
imp 13766 89
spec 13751 6 1709
imp 10725 89
= 5395 5
imp 13770 89
all 13771
imp 13772 89
imp 13769 13773
imp 5440 13774
spec 210 6 1709
spec 13775 261 13776
mp 6784 13777 1709
mp 13755 13778 1709
mp 13759 1709 13779
+ 266 6
= 13781 168
spec 13762 1 1709
+ 246 168
= 13784 1
s 279
+ 246 17
s 13787
= 13788 193
refl 13786
law 13790
subst 13789 279 17 1709 13791
addS 266 5
law 13793
subst 13785 13786 168 13792 13794
mp 13782 13783 13795
intro 13796
mp 13764 13780 13797
intro 13798
mp 13767 13768 13799
intro 13800
mp 13753 1709 13801
intro 13802
+ 249 0
= 13804 261
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 4942 13809
imp 13810 89
spec 13751 0 1709
spec 432 112 1709
mp 4942 1709 13813
* 261 193
+ 13815 0
= 13816 168
spec 13806 193 1709
* 238 6
+ 13819 0
= 13820 1
+ 266 261
+ 246 238
= 13823 1
+ 64 1
+ 64 168
= 13825 13826
= 1 238
subst 12409 6 261 1709 12639
refl 261
law 13830
subst 13828 261 6 13829 13831
+ 58 6
refl 13833
law 13834
subst 13827 6 261 13832 13835
subst 13824 13781 168 13795 13836
mulS 261 1
law 13838
add0 13815
law 13840
subst 13821 13815 13822 13839 13841
subst 13821 13822 168 13837 13842
mp 13817 13818 13843
intro 13844
mp 13808 13814 13845
intro 13846
mp 13811 13812 13847
intro 13848
mp 13753 1709 13849
intro 13850
mp 13755 13803 13851
intro 13852
dne 13853
mp 13753 1709 13854
intro 13855
gen 13856
mp 436 13742 13857
intro 13858
dne 13859
intro 13860
mp 278 1709 1709
intro 13862
intro 13863
mp 439 1709 13864
intro 13865
dne 13866
mp 278 13861 13867
mp 13736 1709 13868
intro 13869
gen 13870
mp 442 1709 13871
intro 13872
dne 13873
intro 13874
gen 13875
mp 13681 13725 13876
gen 13877
mp 445 13669 13878
intro 13879
imp 97 432
spec 175 0 1709
spec 13881 1 13882
mp 97 13883 9777
gen 13884
mp 433 13880 13885
intro 13886
= 5 51
= 17 51
= 239 5350
imp 13890 89
all 13891
imp 13892 89
+ 5355 127
= 112 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
= 112 1
imp 5363 13902
imp 13901 13903
= 169 5312
imp 13905 89
all 13906
imp 13907 89
+ 5317 17
= 127 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13908 13914
imp 13915 89
= 7 5312
imp 13917 89
all 13918
imp 13919 89
+ 5317 5
= 127 13921
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 13920 13926
imp 13927 89
imp 13928 104
imp 13916 13929
all 13930
= 457 329
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 327 13936
imp 13937 89
= 457 341
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 340 13943
imp 13944 89
imp 13945 104
imp 13938 13946
all 13947
all 13948
all 13949
spec 354 5 1709
spec 13950 1 13951
spec 352 0 13952
spec 13931 17 13953
spec 13904 51 13954
mp 412 13955 1709
mp 372 13956 1709
intro 13957
mp 412 1709 1709
intro 13959
intro 13960
mp 414 1709 13961
intro 13962
dne 13963
mp 412 13958 13964
intro 13965
mp 399 1709 1709
intro 13967
intro 13968
mp 414 1709 13969
intro 13970
dne 13971
mp 399 13966 13972
intro 13973
mp 415 1709 1709
intro 13975
intro 13976
mp 417 1709 13977
intro 13978
dne 13979
mp 415 13974 13980
intro 13981
mp 417 1709 5998
intro 13983
dne 13984
mp 372 13982 13985
intro 13986
mp 418 13987 1709
mp 13889 1709 13988
intro 13989
gen 13990
mp 420 1709 13991
intro 13992
dne 13993
mp 13888 1709 13994
intro 13995
gen 13996
mp 423 1709 13997
intro 13998
dne 13999
intro 14000
gen 14001
mp 427 13887 14002
intro 14003
+ 759 17
= 14005 240
imp 14006 89
all 14007
imp 14008 89
imp 14009 89
imp 327 14010
imp 14011 89
+ 7718 112
= 14013 457
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 7531 14018
imp 14019 89
= 7 6888
imp 14021 89
all 14022
imp 14023 89
+ 7718 5
= 14025 457
imp 14026 89
all 14027
imp 14028 89
imp 14029 89
imp 14024 14030
imp 14031 89
imp 14032 2708
imp 14020 14033
+ 7730 17
= 14035 494
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 6927 14040
imp 14041 89
= 7 6923
imp 14043 89
all 14044
imp 14045 89
+ 7730 5
= 14047 494
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
imp 14046 14052
imp 14053 89
imp 14054 104
imp 14042 14055
all 14056
= 267 902
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 265 14062
imp 14063 89
= 279 902
imp 14065 89
all 14066
imp 14067 89
imp 14068 89
imp 278 14069
imp 14070 89
imp 14071 104
imp 14064 14072
all 14073
all 14074
spec 291 127 1709
spec 14075 293 14076
spec 14057 5 14077
spec 14034 1 14078
+ 6893 5
= 457 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14024 14085
imp 14086 89
imp 14087 14032
+ 7752 5
= 14089 494
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 806 14094
imp 14095 89
imp 815 14096
all 14097
= 902 300
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 298 14103
imp 14104 89
= 309 902
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 298 14110
imp 14111 89
imp 14105 14112
all 14113
all 14114
spec 320 127 1709
spec 14115 112 14116
spec 14098 17 14117
spec 14088 5 14118
mp 336 14119 1709
mp 14012 14079 14120
spec 14088 1 14118
mp 348 14122 1709
mp 13580 14121 14123
intro 14124
intro 14125
gen 14126
gen 14127
gen 14128
gen 14129
gen 14130
mp 355 14004 14131
intro 14132
mp 306 1709 13630
intro 14134
dne 14135
mp 298 1709 14136
spec 14007 1 1709
= 13642 1
subst 14139 300 127 7468 13649
mp 310 14138 14140
intro 14141
mp 14009 1709 14142
intro 14143
gen 14144
mp 303 7461 14145
intro 14146
dne 14147
mp 313 14137 14148
intro 14149
intro 14150
gen 14151
gen 14152
gen 14153
gen 14154
mp 321 14133 14155
intro 14156
imp 251 89
all 14158
= 247 13787
= 4740 6573
imp 14161 3167
spec 4749 17 4750
spec 14162 246 14163
+ 11365 127
= 14165 1
+ 10898 112
+ 11365 112
= 14167 14168
imp 627 2708
imp 121 14170
spec 214 5 1709
spec 14171 1 14172
= 400 241
imp 14174 89
all 14175
imp 14176 89
= 239 458
imp 14178 89
all 14179
imp 14180 89
+ 502 112
= 14182 457
+ 10898 127
= 14184 457
imp 14185 204
imp 14183 14186
imp 14181 14187
= 1046 1022
imp 14189 89
all 14190
imp 14191 89
+ 1120 127
= 14193 494
* 458 1
+ 14195 240
= 14196 494
imp 14197 204
imp 14194 14198
imp 14192 14199
all 14200
= 1887 1222
imp 14202 89
all 14203
imp 14204 89
+ 1626 240
= 14206 902
* 1022 1
+ 14208 17
= 14209 902
imp 14210 204
imp 14207 14211
imp 14205 14212
all 14213
all 14214
= 239 1187
imp 14216 89
all 14217
imp 14218 89
+ 1223 112
= 14220 935
* 1222 1
+ 14222 17
= 14223 935
imp 14224 204
imp 14221 14225
imp 14219 14226
all 14227
all 14228
all 14229
= 247 1036
= 250 1036
imp 14232 204
imp 14231 14233
imp 245 14234
all 14235
all 14236
all 14237
all 14238
spec 259 240 1709
spec 14239 127 14240
spec 14230 17 14241
spec 14215 112 14242
spec 14201 1 14243
spec 14188 5 14244
mp 14177 14245 1709
mp 251 14246 1709
mp 248 14247 1709
mp 108 14173 14248
= 1046 458
imp 14250 89
all 14251
imp 14252 89
= 14165 457
= 14167 457
imp 14255 627
imp 14254 14256
imp 14253 14257
= 1887 1022
imp 14259 89
all 14260
imp 14261 89
+ 1120 240
= 14263 494
+ 14195 127
= 14265 494
imp 14266 204
imp 14264 14267
imp 14262 14268
all 14269
= 1023 1222
imp 14271 89
all 14272
imp 14273 89
+ 1626 457
= 14275 902
imp 14276 14211
imp 14274 14277
all 14278
all 14279
spec 14230 112 14241
spec 14280 17 14281
spec 14270 5 14282
spec 14258 1 14283
mp 245 14284 1709
mp 248 14285 1709
mp 251 14286 1709
mp 204 14249 14287
subst 2683 5 1 14288 2744
subst 2748 1 5 14289 3087
refl 13787
law 14291
subst 14169 5 1 14290 14292
= 1 14182
refl 250
law 14295
subst 14294 250 240 1709 14296
subst 4586 250 13787 14293 14297
subst 14166 240 13787 14298 1709
mp 14160 14164 14299
mp 3166 1709 14300
intro 14301
gen 14302
mp 14159 1709 14303
intro 14304
dne 14305
mp 37 1709 14306
intro 14307
gen 14308
mp 270 1709 14309
intro 14310
dne 14311
intro 14312
mp 283 1709 1709
intro 14314
intro 14315
mp 285 1709 14316
intro 14317
dne 14318
mp 283 14313 14319
intro 14320
mp 285 1709 13864
intro 14322
dne 14323
mp 278 14321 14324
intro 14325
mp 286 14326 1709
intro 14327
mp 271 1709 1709
intro 14329
intro 14330
mp 273 1709 14331
intro 14332
dne 14333
mp 271 14328 14334
intro 14335
mp 265 1709 1709
intro 14337
intro 14338
mp 273 1709 14339
intro 14340
dne 14341
mp 265 14336 14342
intro 14343
mp 274 14344 1709
intro 14345
intro 14346
gen 14347
gen 14348
gen 14349
gen 14350
mp 292 14157 14351
intro 14352
s 14165
+ 14354 1
= 14355 14165
imp 14356 89
all 14357
imp 14358 89
spec 181 247 1709
+ 14182 1
= 14361 14165
imp 14362 89
all 14363
imp 14364 89
= 14355 14182
imp 14366 89
all 14367
imp 14368 89
+ 13458 240
s 14370
+ 14371 1
* 458 17
+ 14373 127
= 14372 14374
imp 14375 89
all 14376
imp 14377 89
+ 14374 1
= 14379 5
imp 14380 89
all 14381
imp 14382 89
= 14372 5
imp 14384 89
all 14385
imp 14386 89
imp 14383 14387
imp 14378 14388
* 1022 127
+ 14390 457
s 14391
+ 14392 1
= 14393 17
imp 14394 89
all 14395
imp 14396 89
= 14393 5
imp 14398 89
all 14399
imp 14400 89
imp 108 14401
imp 14397 14402
all 14403
s 247
spec 125 14405 1709
spec 14404 250 14406
spec 14389 247 14407
+ 11365 241
+ 14409 1
= 14410 14182
imp 14411 89
all 14412
imp 14413 89
= 14355 14409
imp 14415 89
all 14416
imp 14417 89
+ 13458 458
= 14372 14419
imp 14420 89
all 14421
imp 14422 89
+ 14419 1
= 14424 5
imp 14425 89
all 14426
imp 14427 89
imp 14428 14387
imp 14423 14429
spec 14404 13823 14406
spec 14430 250 14431
+ 11365 238
+ 14433 1
= 14434 14409
imp 14435 89
all 14436
imp 14437 89
= 14355 14433
imp 14439 89
all 14440
imp 14441 89
+ 13458 241
= 14372 14443
imp 14444 89
all 14445
imp 14446 89
+ 14443 1
= 14448 5
imp 14449 89
all 14450
imp 14451 89
imp 14452 14387
imp 14447 14453
+ 246 261
spec 14404 14455 14406
spec 14454 13823 14456
= 14405 14455
= 14354 1
imp 14459 14387
spec 110 14405 1709
spec 14460 14455 14461
= 1 14433
addS 246 112
law 14464
refl 14455
law 14466
subst 14463 14455 14405 14465 14467
mp 14458 14462 14468
mp 14442 14457 14469
+ 11365 1
= 14471 11365
imp 14472 89
all 14473
imp 14474 89
+ 13458 1
= 14476 13458
imp 14477 89
all 14478
imp 14479 89
+ 13458 5
= 14448 14481
imp 14482 89
all 14483
imp 14484 89
imp 3153 14485
imp 14480 14486
+ 14390 1
= 14488 14390
imp 14489 89
all 14490
imp 14491 89
+ 14390 17
+ 14493 1
+ 14390 5
= 14494 14495
imp 14496 89
all 14497
imp 14498 89
imp 108 14499
imp 14492 14500
all 14501
+ 5860 1
= 14503 112
imp 14504 89
all 14505
imp 14506 89
+ 5860 17
+ 14508 1
= 14509 135
imp 14510 89
all 14511
imp 14512 89
imp 108 14513
imp 14507 14514
all 14515
all 14516
spec 144 246 1709
spec 14517 246 14518
spec 14502 261 14519
spec 14487 238 14520
spec 92 246 1709
mp 14475 14521 14522
mp 245 14523 1709
mp 14438 14470 14524
mp 14418 14432 14525
+ 502 1
= 14527 14182
imp 14528 89
all 14529
imp 14530 89
= 14410 502
imp 14532 89
all 14533
imp 14534 89
= 14424 14373
imp 14536 89
all 14537
imp 14538 89
+ 14373 1
= 14540 5
imp 14541 89
all 14542
imp 14543 89
imp 14544 14428
imp 14539 14545
+ 14390 1022
+ 14547 1
= 14548 17
imp 14549 89
all 14550
imp 14551 89
= 14548 5
imp 14553 89
all 14554
imp 14555 89
imp 108 14556
imp 14552 14557
all 14558
spec 125 13823 1709
spec 14559 249 14560
spec 14546 250 14561
* 241 168
+ 14563 1
= 14564 502
imp 14565 89
all 14566
imp 14567 89
= 14410 14563
imp 14569 89
all 14570
imp 14571 89
* 458 261
= 14424 14573
imp 14574 89
all 14575
imp 14576 89
+ 14573 1
= 14578 5
imp 14579 89
all 14580
imp 14581 89
imp 14582 14428
imp 14577 14583
spec 14559 13819 14560
spec 14584 249 14585
= 13823 13819
= 14409 1
imp 14588 14428
spec 110 13823 1709
spec 14589 13819 14590
= 1 14563
mulS 238 5
law 14593
refl 13819
law 14595
subst 14592 13819 13823 14594 14596
mp 14587 14591 14597
mp 14572 14586 14598
= 14578 1120
imp 14600 89
all 14601
imp 14602 89
imp 5440 14603
imp 13457 14604
= 1023 1022
imp 14606 89
all 14607
imp 14608 89
* 1022 17
+ 14610 1
= 14611 1626
imp 14612 89
all 14613
imp 14614 89
imp 108 14615
imp 14609 14616
all 14617
= 2005 112
imp 14619 89
all 14620
imp 14621 89
* 1222 17
+ 14623 1
= 14624 148
imp 14625 89
all 14626
imp 14627 89
imp 108 14628
imp 14622 14629
all 14630
all 14631
spec 157 238 1709
spec 14632 238 14633
spec 14618 6 14634
spec 14605 1 14635
mp 13453 14636 13492
mp 186 14637 1709
mp 14568 14599 14638
mp 14535 14562 14639
= 250 250
spec 14529 17 1709
mp 14641 14642 14296
intro 14643
mp 14531 14640 14644
mp 14414 14526 14645
mp 14369 14408 14646
= 250 247
= 14182 1
imp 14649 14383
spec 110 250 1709
spec 14650 247 14651
= 1 14165
refl 247
law 14654
subst 14653 247 240 1709 14655
subst 14649 240 247 14656 1709
mp 14648 14652 14657
mp 14365 14647 14658
mp 14359 14360 14659
intro 14660
mp 186 14661 12931
intro 14662
dne 14663
intro 14664
intro 14665
intro 14666
gen 14667
gen 14668
gen 14669
gen 14670
gen 14671
gen 14672
mp 260 14353 14673
intro 14674
imp 2748 89
spec 209 5 10008
imp 635 627
spec 206 5 1709
spec 14678 1 14679
mp 200 14680 1709
mp 204 14677 14681
spec 12539 1 12540
subst 2748 1 5 1709 3087
mp 104 14683 14684
mp 108 1709 14685
intro 14686
mp 14676 14682 14687
intro 14688
gen 14689
gen 14690
mp 237 14675 14691
intro 14692
imp 117 89
= 221 220
* 112 193
= 220 14696
= 17 112
imp 14697 14698
imp 1311 14699
= 14696 221
= 112 5
imp 14701 14702
imp 7613 14703
all 14704
spec 226 5 1709
spec 14705 17 14706
spec 14700 1 14707
imp 12366 672
spec 206 17 1709
spec 14709 5 14710
mp 14694 14711 1709
mp 683 14708 14712
* 112 6
= 1 14714
refl 220
law 14716
subst 14715 220 221 1709 14717
mp 14695 14713 14718
subst 2683 5 17 14719 2744
mp 37 1709 14720
intro 14721
= 14696 220
imp 14723 3166
imp 132 14724
* 127 193
= 14726 221
= 127 5
imp 14727 14728
imp 6563 14729
all 14730
spec 226 17 1709
spec 14731 5 14732
spec 14725 1 14733
mp 117 14734 1709
mp 222 14735 1709
mp 37 1709 14736
intro 14737
mp 14694 14722 14738
intro 14739
dne 14740
intro 14741
gen 14742
gen 14743
gen 14744
mp 230 14693 14745
intro 14746
= 11959 0
= 127 128
= 1 8330
refl 9155
law 14751
subst 14750 9155 112 9159 14752
subst 14749 0 1 12277 14753
subst 3235 113 17 1709 14754
intro 14755
= 13825 0
= 8818 0
imp 14758 191
spec 218 64 1709
spec 14759 1 14760
+ 3244 5
= 14762 1
= 1 12375
mulS 1 5
law 14765
refl 11959
law 14767
subst 14764 11959 13825 14766 14768
subst 14763 11959 0 1709 14769
mp 14757 14761 14770
mp 191 14756 14771
intro 14772
+ 14714 11959
+ 14714 0
= 14774 14775
+ 1 12375
= 14777 10763
= 12375 0
imp 14778 14779
+ 1 12380
= 14781 13
= 12380 5
imp 14782 14783
all 14784
spec 46 11959 1709
spec 14785 0 14786
spec 14780 14714 14787
* 127 168
+ 14789 12375
= 14790 1
* 113 6
* 6390 168
= 14793 1
* 17 6
* 112 168
= 14796 1
+ 14789 0
= 1 14798
add0 14714
law 14800
refl 14775
law 14802
subst 14799 14775 14714 14801 14803
= 1 14789
refl 14714
law 14806
subst 14805 14714 14795 1709 14807
subst 14797 14714 14775 14804 14808
* 1 168
= 14793 14810
refl 14792
law 14812
subst 14811 113 17 1709 14813
subst 14794 14795 14775 14809 14814
+ 8777 112
+ 64 14816
+ 1 14817
= 1 14793
* 6573 8312
+ 5 127
* 14821 10710
= 14822 1
+ 1 64
+ 14824 14816
+ 10991 1
+ 5 8818
= 14826 14827
spec 22 64 8094
spec 14828 14816 14829
* 1 8312
* 112 8312
+ 14831 14832
* 5 10710
* 127 10710
+ 14834 14835
= 14836 1
+ 14824 14832
+ 10991 14835
= 14839 14826
= 14835 1
+ 112 8777
spec 8549 8777 8550
+ 8989 148
* 127 51
+ 14845 146
= 14846 1
+ 112 148
+ 127 146
= 14849 128
refl 14848
law 14851
subst 14850 148 8777 9532 14852
= 14846 11301
spec 53 112 1709
refl 14844
law 14856
subst 14854 8989 112 14855 14857
subst 14847 14848 14842 14853 14858
* 127 428
+ 14845 2746
= 14860 14861
spec 11069 51 11070
spec 14862 5 14863
subst 14841 14844 14842 14859 14864
subst 14841 14842 14816 14843 14865
refl 14838
law 14867
subst 14840 14832 14816 14866 14868
+ 1 14835
= 14836 14870
= 14834 1
+ 52 64
+ 8145 3244
+ 1 3244
= 14874 14875
refl 14873
law 14877
subst 14876 52 1 2389 14878
spec 8213 5 8214
subst 14872 14873 14824 14879 14880
refl 14833
law 14882
subst 14871 14831 14824 14881 14883
subst 14837 14838 14825 14869 14884
* 14821 1
+ 59 2746
= 14886 14887
spec 79 112 8224
spec 14888 8312 14889
subst 14823 14833 14825 14885 14890
subst 14823 14825 14818 14830 14891
* 6573 6
* 14821 168
= 14894 14886
refl 14893
law 14896
subst 14895 6 8312 10747 14897
spec 8549 1 8550
subst 14811 113 6573 14899 14813
subst 14794 14893 14820 14898 14900
subst 14794 14820 14818 14892 14901
subst 14819 14792 14818 14902 14813
+ 14816 14824
+ 8800 127
+ 14905 10991
= 14906 1
+ 64 112
+ 1 14908
+ 8777 14909
+ 3244 127
+ 5 14911
+ 8800 14912
= 14913 1
+ 8777 14908
+ 1 14915
+ 8800 14911
+ 5 14917
= 14918 8
+ 8800 8818
+ 3244 10163
= 14920 14921
spec 11193 64 11194
spec 14922 112 14923
refl 14916
law 14925
subst 14919 14915 14817 14924 14926
spec 11193 1 11194
spec 10165 14908 14928
subst 14914 14916 14818 14927 14929
+ 112 14824
+ 8777 14931
+ 127 10991
+ 8800 14933
= 14934 10163
= 14933 1
+ 112 64
+ 1 14937
+ 127 3244
+ 5 14939
= 14940 8
spec 8549 64 8550
refl 14938
law 14943
subst 14941 14937 14908 14942 14944
spec 8571 64 8572
subst 14936 14938 14909 14945 14946
refl 14932
law 14948
subst 14935 14931 14909 14947 14949
+ 14905 1
+ 8800 128
= 14951 14952
+ 8915 5
+ 14954 1
= 14955 11189
all 14956
spec 23 8777 1709
spec 14957 112 14958
spec 14953 14824 14959
subst 14907 14932 14910 14950 14960
subst 14907 14910 14818 14930 14961
+ 14816 11959
+ 14905 12375
= 14964 14951
= 12375 1
= 12375 59
subst 14967 6 8312 10747 14768
subst 14966 14831 14824 14881 14968
refl 14963
law 14970
subst 14965 11959 14824 14969 14971
= 14790 14777
= 14789 1
= 14789 2746
subst 14975 6 8312 10747 14807
subst 14974 14832 14816 14866 14976
refl 14774
law 14978
subst 14973 14714 14816 14977 14979
subst 14791 14963 14904 14972 14980
subst 14791 14904 14818 14962 14981
subst 14791 14818 14792 14903 14982
subst 14791 14792 14775 14815 14983
mp 14776 14788 14984
mp 14748 14773 14985
mp 3166 1709 14986
intro 14987
gen 14988
mp 116 1709 14989
intro 14990
dne 14991
intro 14992
intro 14993
gen 14994
gen 14995
gen 14996
mp 227 14747 14997
intro 14998
+ 5 193
= 15000 0
= 193 0
imp 15001 15002
imp 217 15003
all 15004
= 10763 0
= 0 0
imp 15006 15007
ind 217
refl 0
law 15010
intro 15011
mp 15008 15009 15012
= 9 0
nz 8
law 15015
s 18
= 15017 1
+ 17 6
= 1 15019
addS 5 1
law 15021
refl 15000
law 15023
subst 15020 15000 9 15022 15024
subst 15018 15000 0 1709 15025
mp 15014 15016 15026
intro 15027
dne 15028
intro 15029
intro 15030
gen 15031
mp 15005 15013 15032
gen 15033
mp 219 14999 15034
intro 15035
spec 6831 1 6832
spec 9771 5 15037
spec 5681 1 5682
mp 108 15039 1709
mp 187 15040 1709
mp 186 15038 15041
mp 204 15042 1709
mp 6817 6818 15043
intro 15044
dne 15045
intro 15046
intro 15047
gen 15048
gen 15049
mp 215 15036 15050
intro 15051
mp 192 12274 1709
spec 1303 1 1709
+ 238 5
= 15055 1
= 1 133
refl 135
law 15058
subst 15057 135 17 1709 15059
subst 7967 17 135 15060 7974
= 15055 128
+ 51 6573
+ 112 193
+ 127 6
= 1 15065
= 15065 1
+ 112 428
+ 127 8312
= 15069 1
+ 51 113
+ 51 6390
= 15072 428
refl 15071
law 15074
subst 15073 113 6573 14899 15075
+ 127 428
+ 51 128
= 15077 15078
spec 8561 51 8562
spec 15079 1 15080
subst 15070 15071 15063 15076 15081
= 15065 128
refl 15064
law 15084
subst 15083 193 428 10777 15085
subst 15067 15068 15063 15082 15086
subst 15066 15064 15063 15087 15085
+ 8944 1
+ 8293 5
= 15090 1
+ 8293 1
= 15092 15078
spec 10178 112 10179
spec 15093 1 15094
subst 15091 15071 15063 15076 15095
= 15055 13
refl 400
law 15098
subst 15097 261 8944 9169 15099
subst 15056 15089 15063 15096 15100
subst 15056 15063 15064 15088 15101
subst 15062 193 5 11513 15102
subst 15056 135 17 15061 15103
mp 1264 15054 15104
intro 15105
mp 1305 1709 15106
intro 15107
gen 15108
mp 196 15053 15109
intro 15110
dne 15111
mp 1267 1709 15112
intro 15113
= 112 113
= 1 9155
refl 10733
law 15117
subst 15116 10733 17 11139 15118
subst 15115 0 1 12277 15119
subst 13902 25 5 1709 15120
mp 37 1709 15121
intro 15122
dne 15123
mp 1267 1709 15124
intro 15125
mp 192 15114 15126
intro 15127
dne 15128
mp 1267 1709 15129
intro 15130
gen 15131
mp 107 1709 15132
intro 15133
dne 15134
intro 15135
intro 15136
gen 15137
gen 15138
mp 211 15052 15139
intro 15140
= 8 168
imp 15142 89
all 15143
imp 15144 89
imp 569 15145
all 15146
imp 206 15147
all 15148
imp 97 89
imp 15150 12304
all 15151
ind 206
mp 97 1709 9777
intro 15154
dne 15155
intro 15156
gen 15157
mp 15152 15153 15158
= 25 261
imp 15160 89
all 15161
imp 15162 89
spec 175 1 1709
spec 174 17 15164
spec 14709 1 1709
= 239 6
imp 15167 89
all 15168
imp 15169 89
imp 848 15170
spec 175 17 1709
spec 15171 1 15172
mp 121 15173 1709
subst 6828 193 5 11513 15174
mp 1267 1709 15175
intro 15176
mp 635 15166 15177
mp 627 15165 15178
subst 12362 193 5 11513 15179
mp 15163 1709 15180
intro 15181
gen 15182
mp 196 15053 15183
intro 15184
dne 15185
mp 15145 1709 15186
intro 15187
spec 97 6 1709
subst 12288 0 1 12277 15189
mp 15145 1709 15190
intro 15191
mp 192 15188 15192
intro 15193
dne 15194
intro 15195
gen 15196
intro 15197
gen 15198
mp 15149 15159 15199
mp 207 15141 15200
intro 15201
imp 15002 89
= 6 193
imp 15204 89
all 15205
imp 15206 89
imp 15203 15207
imp 198 15208
all 15209
imp 15007 89
= 0 193
imp 15212 89
all 15213
imp 15214 89
imp 15211 15215
ind 198
mp 15007 1709 15011
intro 15218
dne 15219
intro 15220
mp 15216 15217 15221
= 193 193
spec 15205 1 1709
refl 193
law 15225
mp 15223 15224 15226
intro 15227
intro 15228
intro 15229
gen 15230
mp 15210 15222 15231
mp 199 15202 15232
intro 15233
mp 186 15038 1709
spec 110 1 1709
spec 109 5 15236
subst 2683 5 1 1709 2744
mp 2748 15237 15238
mp 204 15235 15239
mp 6817 6818 15240
intro 15241
intro 15242
gen 15243
gen 15244
mp 190 15234 15245
intro 15246
nz 1
law 15248
= 15000 10731
+ 1 6
= 15251 10763
= 6 0
imp 15252 15253
+ 1 168
= 15255 13
= 168 5
imp 15256 15257
all 15258
spec 46 193 1709
spec 15259 0 15260
spec 15254 5 15261
= 15019 1
= 1 10733
refl 10731
law 15265
subst 15264 10731 5 10737 15266
subst 10709 5 10731 15267 1709
+ 17 8312
= 15269 1
+ 17 428
= 15271 10719
spec 8402 51 8403
spec 15272 1 15273
subst 15270 9633 10706 10717 15274
= 15019 25
subst 15276 193 428 10777 15024
subst 15263 9632 10706 15275 15277
subst 15263 10706 7 10752 15278
subst 15263 7 10731 15268 15279
mp 15250 15262 15280
mp 15002 15249 15281
mp 89 1709 15282
intro 15283
gen 15284
mp 179 1709 15285
intro 15286
dne 15287
intro 15288
gen 15289
mp 182 15247 15290
intro 15291
spec 12649 1 1709
+ 261 5
= 15294 193
= 1 135
refl 25
law 15297
subst 15296 25 5 1709 15298
subst 2683 5 25 15299 2744
= 15294 1
+ 51 42
s 25
s 135
= 1 15304
= 15304 1
+ 42 51
+ 5 112
+ 15308 51
= 15309 1
+ 1 10710
spec 9634 17 9636
+ 1 10728
+ 5 9151
= 15314 8
refl 15313
law 15316
subst 15315 10728 10710 11134 15317
+ 15308 1
= 15319 8400
spec 22 17 8094
spec 15320 51 15321
subst 15310 15313 15311 15318 15322
subst 15310 15311 15302 15312 15323
s 42
= 1 15309
+ 42 0
s 15327
+ 15308 0
s 15329
= 15330 193
add0 42
law 15332
refl 15328
law 15334
subst 15331 15327 42 15333 15335
addS 42 0
law 15337
subst 15310 15328 15325 15336 15338
refl 15307
law 15340
subst 15326 15307 15325 15339 15341
= 15304 193
spec 6574 1 6575
refl 15303
law 15345
subst 15343 25 42 15344 15346
subst 15306 15325 15307 15342 15347
subst 15306 15307 15302 15324 15348
subst 15305 15303 15302 15349 15346
+ 8944 5
= 15351 1
+ 51 135
= 15353 428
refl 10719
law 15355
subst 15354 25 42 15344 15356
= 15089 15071
spec 10178 17 10179
spec 15358 1 15359
subst 15352 10719 15302 15357 15360
= 15294 13
refl 169
law 15363
subst 15362 168 10710 11149 15364
subst 15301 10718 15302 15361 15365
subst 15301 15302 15303 15350 15366
subst 15295 25 5 15300 15367
mp 170 15293 15368
intro 15369
mp 12651 1709 15370
intro 15371
gen 15372
mp 107 1709 15373
intro 15374
dne 15375
intro 15376
gen 15377
gen 15378
mp 176 15292 15379
intro 15380
spec 130 1 1709
+ 113 5
= 15383 18
= 8867 113
= 6390 112
imp 15385 15386
= 6263 8
= 6262 5
imp 15388 15389
all 15390
spec 40 113 1709
spec 15391 17 15392
spec 15387 5 15393
+ 6390 17
= 15395 1
+ 1 15308
+ 133 5
= 1 15398
= 15398 1
+ 17 127
+ 15401 5
= 15402 1
+ 5 6573
spec 32 112 8418
+ 17 6390
= 15406 25
refl 8400
law 15408
subst 15407 113 6573 14899 15409
+ 15401 1
+ 17 128
= 15411 15412
spec 8052 112 8053
spec 15413 1 15414
subst 15403 8400 15404 15410 15415
subst 15403 15404 15397 15405 15416
= 15398 13
spec 8549 5 8550
refl 159
law 15420
subst 15418 135 15308 15419 15421
subst 15400 15319 15397 15417 15422
subst 15399 159 15397 15423 15421
+ 6573 5
+ 14821 17
= 15426 1
+ 1 135
+ 5 133
= 15429 8
refl 15428
law 15431
subst 15430 135 15308 15419 15432
+ 14821 1
= 15434 8570
spec 22 112 8094
spec 15435 5 15436
subst 15427 15428 15397 15433 15437
= 15395 42
refl 15383
law 15440
subst 15439 113 6573 14899 15441
subst 15396 15425 15397 15438 15442
subst 15396 15397 159 15424 15443
subst 15396 159 18 1709 15444
mp 15384 15394 15445
mp 114 15382 15446
intro 15447
mp 132 1709 15448
intro 15449
gen 15450
mp 162 1709 15451
intro 15452
dne 15453
intro 15454
gen 15455
gen 15456
gen 15457
mp 167 15381 15458
intro 15459
* 240 112
+ 15461 1
= 15462 146
imp 15463 89
all 15464
imp 15465 89
* 457 127
+ 15467 1
= 15468 15461
imp 15469 89
all 15470
imp 15471 89
+ 8777 2746
+ 15461 15473
= 15474 146
spec 15470 15473 1709
+ 8800 64
+ 15467 15477
= 15478 3278
= 1 7940
refl 764
law 15481
subst 15480 764 127 1709 15482
subst 4602 127 764 15483 4765
* 7940 5
+ 8800 15485
+ 15467 15486
* 7940 1
= 15487 15488
= 1 6390
refl 113
law 15491
subst 15490 113 17 1709 15492
subst 7967 17 113 15493 7974
= 15487 1
+ 8777 8915
+ 4534 15496
+ 64 15497
* 764 113
* 7940 6390
= 1 15500
= 15500 1
+ 5 240
* 15503 6573
+ 17 457
* 15505 14821
= 15506 1
+ 64 8777
+ 4534 8915
+ 15508 15509
+ 3244 8800
* 127 457
+ 4258 15512
+ 15511 15513
= 15514 1
+ 8777 15509
+ 64 15516
+ 8800 15513
+ 3244 15518
= 15519 8818
+ 8800 8022
+ 4258 10163
= 15521 15522
spec 11193 4534 11194
spec 15523 8915 15524
refl 15517
law 15526
subst 15520 15516 15497 15525 15527
+ 15511 1
= 15529 14921
spec 8935 8777 8936
spec 15530 15509 15531
subst 15515 15517 15498 15528 15532
* 5 6573
* 240 6573
+ 15534 15535
* 17 14821
* 457 14821
+ 15537 15538
= 15539 1
+ 15508 15535
+ 15511 15538
= 15542 15529
= 15538 1
+ 8309 15461
+ 4266 15467
= 15546 1
+ 4534 15461
+ 4258 15467
= 15549 8022
spec 3255 112 3256
refl 15548
law 15552
subst 15550 15461 8915 15551 15553
+ 1 15467
= 15546 15555
refl 15545
law 15557
subst 15556 8309 4534 8634 15558
subst 15547 15548 15509 15554 15559
* 457 8
+ 4266 3227
= 15561 15562
* 494 8
+ 3288 3226
= 15564 15565
all 15566
spec 74 240 1709
spec 15567 1 15568
spec 15563 112 15569
subst 15544 15545 15509 15560 15570
refl 15541
law 15572
subst 15543 15535 15509 15571 15573
+ 1 15538
= 15539 15575
= 15537 1
+ 59 8777
+ 69 8800
= 15579 11013
refl 15578
law 15581
subst 15580 59 64 10223 15582
spec 8162 1 8163
spec 72 112 15584
subst 15577 15578 15508 15583 15585
refl 15536
law 15587
subst 15576 15534 15508 15586 15588
subst 15540 15541 15510 15574 15589
* 15505 1
+ 70 3227
= 15591 15592
* 135 1
+ 601 59
= 15594 15595
all 15596
spec 80 5 1709
spec 15597 240 15598
spec 15593 6573 15599
subst 15507 15536 15510 15590 15600
subst 15507 15510 15498 15533 15601
* 15503 113
* 15505 6390
= 15604 15591
refl 15603
law 15606
subst 15605 113 6573 14899 15607
* 1 6390
= 15500 15609
spec 8255 5 8256
refl 15499
law 15612
subst 15610 764 15503 15611 15613
subst 15502 15603 15504 15608 15614
subst 15502 15504 15498 15602 15615
subst 15501 15499 15498 15616 15613
+ 4534 8777
+ 64 15618
+ 8915 15619
+ 4258 8800
+ 3244 15621
+ 15512 15622
= 15623 1
+ 8915 15618
+ 64 15625
+ 15512 15621
+ 3244 15627
= 15628 8818
= 15627 1
+ 8915 8777
+ 4534 15631
+ 15512 8800
+ 4258 15633
= 15634 8022
+ 15512 1
+ 1 15512
= 15636 15637
spec 15 8915 1709
spec 15638 8777 15639
refl 15632
law 15641
subst 15635 15631 15496 15640 15642
+ 15512 8022
+ 4258 15636
= 15644 15645
* 240 494
+ 15647 8
+ 15647 1
+ 5 15649
= 15648 15650
all 15651
spec 34 8915 1709
spec 15652 4534 15653
spec 15646 8777 15654
subst 15630 15632 15497 15643 15655
refl 15626
law 15657
subst 15629 15625 15497 15656 15658
+ 15512 8818
+ 3244 15636
= 15660 15661
spec 15652 64 15653
spec 15662 15618 15663
subst 15624 15626 15498 15659 15664
* 764 1
+ 8777 15666
+ 8915 15667
+ 15512 15486
= 15669 15636
= 15486 1
+ 64 4534
+ 8777 15672
+ 3244 4258
+ 8800 15674
= 15675 1
+ 8777 4534
+ 64 15677
+ 8800 4258
+ 3244 15679
= 15680 8818
spec 11014 4534 11015
refl 15678
law 15683
subst 15681 15677 15618 15682 15684
spec 14922 4534 14923
subst 15676 15678 15619 15685 15686
= 15486 10163
= 15485 1
* 15503 1
* 15505 5
= 15691 1
+ 59 8309
+ 69 4266
= 15694 1
+ 64 8309
+ 3244 4266
= 15697 8818
refl 15696
law 15699
subst 15698 8309 4534 8634 15700
= 15694 8638
refl 15693
law 15703
subst 15702 59 64 10223 15704
subst 15695 15696 15672 15701 15705
spec 15593 1 15599
subst 15692 15693 15672 15706 15707
= 15485 64
refl 15666
law 15710
subst 15709 764 15503 15611 15711
subst 15689 15690 15672 15708 15712
refl 15667
law 15714
subst 15688 15666 15672 15713 15715
subst 15671 15673 15619 15687 15716
refl 15668
law 15718
subst 15670 15667 15619 15717 15719
+ 1 15486
= 15487 15721
+ 15461 15667
refl 15723
law 15724
subst 15722 15461 8915 15551 15725
subst 15495 15668 15620 15720 15726
subst 15495 15620 15498 15665 15727
subst 15495 15498 15499 15617 15728
subst 15489 113 17 15494 15729
subst 15479 764 127 15484 15730
mp 15475 15476 15731
intro 15732
mp 15472 1709 15733
intro 15734
gen 15735
mp 116 1709 15736
intro 15737
dne 15738
mp 15466 1709 15739
intro 15740
gen 15741
mp 131 1709 15742
intro 15743
dne 15744
intro 15745
intro 15746
gen 15747
gen 15748
gen 15749
gen 15750
mp 158 15460 15751
intro 15752
+ 1177 1
= 15754 133
imp 15755 89
all 15756
imp 15757 89
+ 2596 1
= 15759 1177
imp 15760 89
all 15761
imp 15762 89
+ 1177 8
= 15764 133
spec 15761 8 1709
+ 2596 18
= 15767 6573
+ 7940 1
= 15767 15769
= 15767 1
+ 112 240
+ 5 15772
+ 1 15773
+ 764 113
+ 7940 6390
= 1 15776
= 15776 1
+ 15503 6573
+ 15505 14821
= 15780 1
+ 1 15772
+ 5 15782
spec 32 15772 8418
+ 240 6573
+ 5 15785
+ 457 14821
+ 17 15787
= 15788 25
= 15787 1
+ 1 1177
+ 5 2596
= 15792 8
spec 8255 112 8256
refl 15791
law 15795
subst 15793 1177 15772 15794 15796
+ 457 8
+ 5 1030
= 15798 15799
+ 494 8
+ 5 2415
= 15801 15802
all 15803
spec 34 240 1709
spec 15804 1 15805
spec 15800 112 15806
subst 15790 15791 15782 15797 15807
refl 15786
law 15809
subst 15789 15785 15782 15808 15810
+ 15505 1
+ 17 1030
= 15812 15813
spec 8052 240 8053
spec 15814 6573 15815
subst 15781 15786 15783 15811 15816
subst 15781 15783 15774 15784 15817
+ 15503 113
+ 15505 6390
= 15820 15812
refl 15819
law 15822
subst 15821 113 6573 14899 15823
+ 1 6390
= 15776 15825
refl 15775
law 15827
subst 15826 764 15503 15611 15828
subst 15778 15819 15779 15824 15829
subst 15778 15779 15774 15818 15830
subst 15777 15775 15774 15831 15828
+ 15772 13
+ 127 457
+ 15834 8103
= 15835 1
+ 1 15503
+ 112 15837
+ 5 15505
+ 127 15839
= 15840 1
+ 112 15503
+ 1 15842
+ 127 15505
+ 5 15844
= 15845 8
+ 127 25
= 15847 15412
spec 8561 5 8562
spec 15848 240 15849
refl 15843
law 15851
subst 15846 15842 15773 15850 15852
spec 8571 15503 8572
subst 15841 15843 15774 15853 15854
+ 240 13
+ 112 15856
+ 457 8103
+ 127 15858
= 15859 128
= 15858 1
+ 1 764
+ 5 7940
= 15863 8
refl 15862
law 15865
subst 15864 764 15503 15611 15866
spec 15800 5 15806
subst 15861 15862 15837 15867 15868
refl 15857
law 15870
subst 15860 15856 15837 15869 15871
+ 15834 1
+ 127 1030
= 15873 15874
+ 764 1
= 15876 8558
all 15877
spec 23 112 1709
spec 15878 240 15879
spec 15875 13 15880
subst 15836 15857 15838 15872 15881
subst 15836 15838 15774 15855 15882
+ 15772 8
+ 15834 18
= 15885 15873
refl 15884
law 15887
subst 15886 8 13 8360 15888
+ 1 18
= 15767 15890
refl 15764
law 15892
subst 15891 1177 15772 15794 15893
subst 15771 15884 15833 15889 15894
subst 15771 15833 15774 15883 15895
subst 15771 15774 15775 15832 15896
subst 15770 113 17 15494 15897
subst 15768 764 127 15484 15898
mp 15765 15766 15899
intro 15900
mp 15763 1709 15901
intro 15902
gen 15903
mp 116 1709 15904
intro 15905
dne 15906
mp 15758 1709 15907
intro 15908
gen 15909
mp 131 1709 15910
intro 15911
dne 15912
intro 15913
intro 15914
gen 15915
gen 15916
gen 15917
gen 15918
mp 145 15753 15919
intro 15920
= 8569 17
spec 12562 8 1709
+ 240 18
= 15924 1
= 15924 13
= 1 6262
subst 15927 6390 112 1709 6397
refl 112
law 15929
subst 9964 112 6390 15928 15930
+ 1 14821
+ 6262 5
= 1 15933
= 15933 1
+ 6570 5
= 15936 1
+ 5 4740
spec 32 127 8418
+ 17 764
= 15940 25
spec 8325 1 8326
refl 8570
law 15943
subst 15941 128 4740 15942 15944
+ 6570 1
+ 17 6311
= 15946 15947
spec 8052 127 8053
spec 15948 1 15949
subst 15937 8570 15938 15945 15950
subst 15937 15938 15932 15939 15951
= 15933 13
spec 8325 5 8326
refl 8867
law 15955
subst 15953 6390 14821 15954 15956
subst 15935 15434 15932 15952 15957
subst 15934 8867 15932 15958 15956
+ 127 13
+ 240 8103
= 15961 1
+ 5 6262
= 15963 8
refl 15825
law 15965
subst 15964 6390 14821 15954 15966
all 15800
spec 34 127 1709
spec 15968 1 15969
spec 8560 5 15970
subst 15962 15825 15932 15967 15971
= 15924 6311
refl 8569
law 15974
subst 15973 8 13 8360 15975
subst 15925 15960 15932 15972 15976
subst 15925 15932 8867 15959 15977
subst 15926 6390 112 15931 15978
subst 15925 113 17 15494 15979
mp 15922 15923 15980
intro 15981
mp 12564 1709 15982
intro 15983
gen 15984
mp 116 1709 15985
intro 15986
dne 15987
mp 7613 1709 15988
intro 15989
gen 15990
mp 116 1709 15991
intro 15992
dne 15993
intro 15994
intro 15995
gen 15996
gen 15997
gen 15998
mp 126 15921 15999
intro 16000
= 10731 1
spec 106 0 1709
= 10733 1
subst 16004 5 1 1709 10737
mp 16002 16003 16005
intro 16006
intro 16007
gen 16008
gen 16009
mp 111 16001 16010
intro 16011
= 10758 193
spec 100 51 1709
= 1 6
subst 16015 193 428 10777 15226
subst 10762 428 193 16016 10760
mp 16013 16014 16017
intro 16018
gen 16019
mp 103 16012 16020
intro 16021
spec 95 1 1709
spec 3 1 1709
mp 3 16023 16024
intro 16025
gen 16026
mp 98 16022 16027
intro 16028
= 10763 1
spec 90 0 1709
mp 16030 16031 10767
intro 16032
gen 16033
mp 93 16029 16034
intro 16035
* 69 193
* 17 221
= 16037 16038
imp 84 16039
all 16040
* 59 0
* 1 0
* 5 16043
= 16042 16044
ind 84
* 69 0
= 16047 1
* 5 0
* 17 0
= 16050 70
= 1 16049
mul0 1
law 16053
refl 16043
law 16055
subst 16052 16043 0 16054 16056
refl 16049
law 16058
subst 16051 0 16043 16057 16059
= 1 16050
mul0 5
law 16062
subst 16061 16049 0 16063 16059
subst 3179 16049 16044 16060 16064
mul0 59
law 16066
subst 16048 0 16044 16065 16067
mp 16045 16046 16068
* 657 6
= 16070 1
+ 82 69
* 657 5
+ 16073 657
= 16074 1
+ 83 69
+ 11436 657
= 16077 1
+ 59 5
* 17 16079
+ 69 17
* 112 16081
= 16082 601
= 1 14795
mulS 5 1
law 16085
refl 221
law 16087
subst 16084 221 16079 16086 16088
refl 16080
law 16090
subst 16083 16079 221 16089 16091
= 1 16082
+ 69 1
* 112 16094
+ 11436 601
= 16095 16096
spec 9003 59 9004
spec 16097 5 16098
subst 16093 16080 16076 16099 16091
subst 16078 16080 16038 16092 16100
= 16074 10515
refl 16072
law 16103
subst 16102 82 83 1709 16104
subst 16075 16076 16038 16101 16105
mulS 69 1
law 16107
subst 16071 16072 16038 16106 16108
intro 16109
gen 16110
mp 16041 16069 16111
gen 16112
gen 16113
mp 87 16036 16114
intro 16115
+ 112 17
* 16117 5
= 16118 1
* 1 18
* 5 16117
= 16121 1
+ 10131 64
+ 8777 3244
= 16124 1
+ 70 64
+ 148 3244
+ 148 1
= 16127 16128
spec 66 1 1709
spec 65 5 16130
refl 16126
law 16132
subst 16129 64 59 16131 16133
= 16124 14875
spec 65 17 16130
refl 16123
law 16137
subst 16135 10131 70 16136 16138
subst 16125 16126 77 16134 16139
* 5 113
+ 8777 59
= 16141 16142
spec 73 17 8199
spec 16143 5 16144
subst 16122 16123 77 16140 16145
* 16117 1
* 1 16117
= 16147 16148
spec 66 18 1709
spec 16149 1 16150
subst 16119 16120 77 16146 16151
gen 16152
gen 16153
gen 16154
mp 81 16116 16155
intro 16156
* 17 15000
+ 69 220
= 16158 16159
imp 72 16160
all 16161
* 5 10763
+ 59 16049
= 16163 16164
ind 72
* 17 10731
= 16167 1
= 69 1
+ 59 0
+ 69 0
= 16171 16094
refl 16170
law 16173
subst 16172 0 16049 16064 16174
= 1 16171
add0 59
law 16177
subst 16176 16170 59 16178 16174
subst 16169 16170 16164 16175 16179
= 16167 70
refl 16163
law 16182
subst 16181 10763 1 10767 16183
subst 16168 59 16164 16180 16184
mp 16165 16166 16185
* 112 15019
= 16187 1
* 17 9
* 112 15017
= 16190 1
+ 68 17
* 112 18
+ 16193 112
= 16194 1
+ 71 17
+ 657 148
+ 16197 112
= 16198 1
+ 70 17
+ 69 16200
+ 148 112
+ 657 16202
+ 657 1
= 16203 16204
mulS 17 1
law 16206
subst 14715 220 16200 16207 14717
refl 16201
law 16209
subst 16205 16200 220 16208 16210
+ 16197 1
+ 657 16128
= 16212 16213
+ 2681 5
+ 16215 1
+ 2681 8
= 16216 16217
all 16218
spec 23 69 1709
spec 16219 70 16220
spec 16214 17 16221
subst 16199 16201 16159 16211 16222
= 16194 6573
refl 16192
law 16225
subst 16224 68 71 1709 16226
subst 16195 16196 16159 16223 16227
mulS 17 8
law 16229
subst 16191 16192 16159 16228 16230
= 16187 601
refl 16158
law 16233
subst 16232 15000 9 15022 16234
subst 16188 16189 16159 16231 16235
intro 16236
gen 16237
mp 16162 16186 16238
gen 16239
gen 16240
mp 75 16157 16241
intro 16242
= 221 13567
imp 65 16244
all 16245
= 16043 48
ind 65
= 16049 1
* 0 5
= 1 16250
spec 49 1 1709
refl 48
law 16253
subst 16251 48 0 16252 16254
subst 16249 0 48 16255 16054
mp 16247 16248 16256
= 14795 1
= 16081 1
+ 64 5
= 1 5697
spec 62 1 1709
spec 61 5 16262
refl 13567
law 16264
subst 16261 13567 16260 16263 16265
= 16081 42
refl 16079
law 16268
subst 16267 59 64 1709 16269
subst 16259 16260 13567 16266 16270
subst 16258 16079 13567 16271 16086
intro 16272
gen 16273
mp 16246 16257 16274
gen 16275
mp 67 16243 16276
intro 16277
* 6 193
+ 221 193
= 16279 16280
imp 61 16281
all 16282
+ 16043 0
= 13707 16284
ind 61
= 13711 1
+ 16049 0
= 1 16288
add0 16043
law 16290
refl 16284
law 16292
subst 16289 16284 16043 16291 16293
subst 3179 16043 16284 16294 16057
subst 16287 0 16284 16295 13715
mp 16285 16286 16296
* 168 6
= 16298 1
+ 377 168
= 16300 1
+ 60 6
+ 69 5
+ 16303 168
= 16304 1
+ 60 5
s 16306
+ 16303 17
s 16308
= 16309 1
+ 16079 1
s 16311
+ 16081 5
s 16313
= 16314 1
+ 16079 193
+ 16081 6
= 16317 15251
refl 16316
law 16319
subst 16318 16079 221 16089 16320
= 1 16317
addS 16079 1
law 16323
subst 16322 16316 16312 16324 16320
subst 16315 16316 16280 16321 16325
= 16309 193
+ 16303 1
+ 16094 5
= 16328 16329
+ 747 1
+ 16204 5
= 16331 16332
all 16333
spec 29 59 1709
spec 16334 1 16335
spec 16330 5 16336
refl 16307
law 16338
subst 16327 16306 16311 16337 16339
subst 16310 16312 16280 16326 16340
addS 60 5
law 16342
subst 16305 16307 16280 16341 16343
= 16300 15255
subst 16345 58 60 1709 13835
subst 16301 16302 16280 16344 16346
mulS 6 1
law 16348
subst 16299 13833 16280 16347 16349
intro 16350
gen 16351
mp 16283 16297 16352
gen 16353
mp 63 16278 16354
intro 16355
* 51 193
= 16357 193
imp 56 16358
all 16359
* 51 0
= 16361 0
ind 56
mul0 51
law 16364
mp 16362 16363 16365
* 51 6
= 16367 1
+ 55 51
+ 358 51
= 16370 1
+ 55 0
s 16372
+ 358 0
s 16374
= 16375 1
s 55
= 359 193
refl 16377
law 16379
subst 16378 55 1 1709 16380
= 16375 193
add0 55
law 16383
refl 16373
law 16385
subst 16382 16372 55 16384 16386
subst 16376 16377 193 16381 16387
addS 55 0
law 16389
subst 16371 16373 193 16388 16390
mulS 51 1
law 16392
subst 16368 16369 193 16391 16393
intro 16394
gen 16395
mp 16360 16366 16396
mp 57 16356 16397
intro 16398
= 8145 1
+ 16043 1
+ 16049 5
= 16402 1
= 16402 13
refl 16401
law 16405
subst 16404 16043 0 16054 16406
subst 16403 2 1 16024 16407
mulS 1 0
law 16409
subst 16400 16401 1 16408 16410
gen 16411
mp 54 16399 16412
intro 16413
* 0 193
= 16415 0
imp 49 16416
all 16417
* 0 0
= 16419 0
ind 49
mul0 0
law 16422
mp 16420 16421 16423
* 0 6
= 16425 1
+ 48 0
+ 16250 0
= 16428 1
add0 48
law 16430
subst 16429 48 0 1709 16431
mulS 0 1
law 16433
subst 16426 16427 0 16432 16434
intro 16435
gen 16436
mp 16418 16424 16437
mp 50 16414 16438
intro 16439
= 113 25
imp 16441 3166
= 128 8
imp 16443 14728
all 16444
spec 40 17 1709
spec 16445 5 16446
spec 16442 1 16447
= 135 1
= 15308 1
spec 14 5 10759
subst 16450 13 8 16451 1709
subst 16449 42 8 16452 15344
mp 36 16448 16453
intro 16454
gen 16455
gen 16456
gen 16457
mp 47 16440 16458
intro 16459
+ 17 193
= 16461 15000
imp 16462 37
imp 38 16463
all 16464
= 10731 10763
imp 16466 104
ind 38
subst 16004 10763 1 10767 1709
subst 2708 10731 1 16469 15267
intro 16470
mp 16467 16468 16471
= 15303 9
inj 25 8
law 16474
+ 112 6
= 16476 1
subst 16477 15000 9 15022 1709
= 1 16476
addS 17 1
law 16480
refl 16461
law 16482
subst 16479 16461 15303 16481 16483
subst 15306 16461 9 16478 16484
mp 16473 16475 16485
mp 36 1709 16486
intro 16487
intro 16488
gen 16489
mp 16465 16472 16490
gen 16491
gen 16492
mp 41 16460 16493
intro 16494
+ 112 18
= 16496 1
+ 16117 5
= 16498 1
+ 8103 1
+ 17 112
+ 16501 1
= 16502 8845
spec 8052 17 8053
spec 16503 1 16504
= 16498 13
spec 6574 5 6575
refl 19
law 16508
subst 16506 18 8103 16507 16509
subst 16499 16500 31 16505 16510
= 1 16498
+ 16117 1
= 16513 8844
spec 8869 5 8870
spec 16514 1 16515
subst 16512 19 20 16516 16509
subst 16497 19 31 16511 16517
gen 16518
gen 16519
gen 16520
mp 35 16495 16521
intro 16522
+ 17 13
+ 135 17
= 1 16525
spec 8869 1 8870
spec 8051 5 16527
refl 26
law 16529
subst 16526 26 16524 16528 16530
= 16496 113
refl 20
law 16533
subst 16532 8 13 8360 16534
subst 16497 16524 26 16531 16535
subst 16499 20 26 16536 16516
gen 16537
gen 16538
gen 16539
mp 30 16523 16540
intro 16541
+ 18 193
+ 17 15000
= 16543 16544
imp 21 16545
all 16546
+ 8 0
+ 5 10763
= 16548 16549
ind 21
+ 18 0
= 16552 1
= 18 25
= 1 10731
refl 10763
law 16556
subst 16555 10763 1 10767 16557
refl 8
law 16559
subst 16554 1 10763 16558 16560
add0 8
law 16562
subst 16553 8 16549 16561 16563
mp 16550 16551 16564
+ 16117 6
= 16566 1
s 19
s 16498
= 16569 1
s 20
s 16496
= 16572 1
+ 17 9
+ 112 15017
= 16575 113
refl 16574
law 16577
subst 16576 9 15000 15025 16578
= 1 16575
addS 17 8
law 16581
subst 16580 16574 16571 16582 16578
subst 16573 16574 16544 16579 16583
= 16569 193
refl 16568
law 16586
subst 16585 19 20 1709 16587
subst 16570 16571 16544 16584 16588
addS 18 1
law 16590
subst 16567 16568 16544 16589 16591
intro 16592
gen 16593
mp 16547 16565 16594
gen 16595
gen 16596
mp 24 16542 16597
intro 16598
= 15000 10701
imp 14 16600
all 16601
= 10763 2
ind 14
= 1 2138
refl 2
law 16606
subst 16605 2 1 16024 16607
subst 16002 1 2 16608 10767
mp 16603 16604 16609
s 13
= 1 10704
spec 11 1 1709
spec 10 5 16613
subst 16612 10701 16611 16614 10779
= 15017 193
refl 9
law 16617
subst 16616 8 13 1709 16618
subst 15018 16611 10701 16615 16619
subst 15263 9 10701 16620 15022
intro 16621
gen 16622
mp 16602 16610 16623
gen 16624
mp 16 16599 16625
intro 16626
+ 6 193
s 15000
= 16628 16629
imp 10 16630
all 16631
+ 193 0
= 16633 10764
ind 10
+ 6 0
= 16636 1
subst 15204 1 10763 16558 15226
add0 193
law 16639
subst 16637 193 10764 16638 16640
mp 16634 16635 16641
+ 168 6
= 16643 1
s 7
s 10707
= 16646 1
s 9
s 15017
= 16649 193
refl 16648
law 16651
subst 16650 9 15000 15025 16652
= 16646 193
refl 16645
law 16655
subst 16654 7 9 1709 16656
subst 16647 16648 16629 16653 16657
addS 6 1
law 16659
subst 16644 16645 16629 16658 16660
intro 16661
gen 16662
mp 16632 16642 16663
gen 16664
mp 12 16627 16665
intro 16666
+ 0 193
= 16668 193
imp 3 16669
all 16670
+ 0 0
= 16672 0
ind 3
add0 0
law 16675
mp 16673 16674 16676
+ 0 6
= 16678 1
s 2
s 2138
= 16681 193
refl 16680
law 16683
subst 16682 2 1 1709 16684
addS 0 1
law 16686
subst 16679 16680 193 16685 16687
intro 16688
gen 16689
mp 16671 16677 16690
mp 4 16667 16691"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = 0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = 0) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((0 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((0 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = 0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (n2 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = 0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ ((Nat.succ n6) * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + ((Nat.succ n6) * n7))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n2)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = 0)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((0 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((0 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = 0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) ∧ (n1 = (n2 * n3)))))) → (n1 = (Nat.succ 0))))) :=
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
