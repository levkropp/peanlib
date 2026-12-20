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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n4
v n3
+ 0 1
v n1
+ 2 3
v n2
+ 0 5
= 4 6
bot
imp 7 8
+ 6 3
= 10 2
imp 9 11
v n0
+ 1 13
= 14 5
imp 15 8
+ 5 13
= 17 1
imp 16 18
= 3 13
imp 19 20
imp 12 21
all 22
all 23
all 24
all 25
all 26"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
v n3
+ 43 1
= 44 17
bot
imp 45 46
all 47
imp 48 46
= 25 5
imp 50 46
all 51
imp 52 46
= 44 5
imp 54 46
all 55
imp 56 46
imp 53 57
imp 49 58
all 59
all 60
all 61
= 7 5
imp 63 46
all 64
imp 65 46
imp 66 46
all 67
= 1 0
imp 69 46
s 1
= 5 71
imp 72 46
all 73
imp 74 46
imp 70 75
all 76
= 5 1
imp 78 46
s 17
+ 80 1
= 81 5
imp 82 46
all 83
imp 84 46
imp 79 85
imp 53 86
all 87
all 88
= 8 17
imp 90 46
all 91
imp 92 46
imp 93 78
imp 53 94
all 95
all 96
+ 43 5
= 98 17
imp 99 46
= 18 43
imp 100 101
= 25 43
imp 47 103
imp 104 78
imp 102 105
all 106
all 107
all 108
all 109
v n4
+ 111 43
+ 112 1
+ 111 17
= 113 114
imp 115 46
+ 114 1
= 117 112
imp 116 118
+ 112 5
= 120 114
imp 121 46
+ 114 5
= 123 112
imp 122 124
v n5
+ 126 111
+ 127 17
+ 126 43
= 128 129
imp 130 46
+ 129 17
= 132 127
imp 131 133
+ 127 1
= 135 129
imp 136 46
+ 129 1
= 138 127
imp 137 139
= 17 1
imp 140 141
imp 134 142
v n6
+ 144 126
+ 145 5
+ 144 111
= 146 147
imp 148 46
+ 147 5
= 150 145
imp 149 151
+ 145 1
= 153 147
imp 154 46
+ 147 1
= 156 145
imp 155 157
imp 158 78
imp 152 159
all 160
v n7
+ 162 144
+ 163 5
= 164 17
imp 165 46
= 18 163
imp 166 167
+ 163 1
= 169 17
imp 170 46
= 25 163
imp 171 172
imp 173 78
imp 168 174
all 175
all 176
hyp
spec 109 112 178
spec 177 114 179
spec 161 5 180
spec 143 1 181
mp 125 182 178
+ 129 5
= 184 1
+ 111 25
+ 126 98
+ 126 1
= 187 188
mp 47 178 178
refl 186
law 191
subst 189 25 43 190 192
+ 17 111
+ 1 194
= 1 187
= 187 1
+ 111 37
+ 5 43
+ 126 199
= 200 1
+ 1 114
+ 5 129
= 203 8
+ 1 126
= 188 205
spec 15 111 178
spec 206 17 207
refl 202
law 209
subst 204 114 194 208 210
+ 126 8
+ 5 188
= 212 213
+ 144 8
+ 144 1
+ 5 216
= 215 217
all 218
spec 29 111 178
spec 219 1 220
spec 214 17 221
subst 201 202 195 211 222
+ 1 43
= 44 224
spec 15 17 178
spec 225 1 226
subst 189 25 37 227 192
subst 197 198 195 223 228
subst 196 186 195 229 192
+ 194 1
+ 43 126
+ 232 5
= 233 1
+ 1 111
+ 17 235
+ 43 8
+ 5 44
= 237 238
+ 111 8
+ 111 1
+ 5 241
= 240 242
all 243
spec 29 17 178
spec 244 1 245
spec 239 111 246
+ 17 241
+ 126 5
+ 43 249
= 250 44
spec 206 1 207
refl 248
law 253
subst 251 241 235 252 254
+ 232 1
+ 43 188
= 256 257
+ 111 5
+ 259 1
= 260 240
all 261
spec 23 17 178
spec 262 111 263
spec 258 1 264
subst 234 248 236 255 265
subst 234 236 195 247 266
= 184 13
refl 117
law 269
subst 268 114 194 208 270
subst 185 231 195 267 271
subst 185 195 186 230 272
subst 185 186 112 193 273
intro 274
mp 119 178 275
intro 276
+ 127 5
= 278 1
+ 111 44
+ 126 259
= 281 188
refl 280
law 283
subst 282 44 17 178 284
+ 43 111
+ 1 286
= 1 281
= 281 1
+ 111 224
+ 5 111
+ 126 291
= 292 1
+ 1 112
+ 5 127
= 295 8
spec 206 43 207
refl 294
law 298
subst 296 112 286 297 299
spec 214 43 221
subst 293 294 287 300 301
= 241 235
spec 15 43 178
spec 303 1 304
subst 282 44 224 305 284
subst 289 290 287 302 306
subst 288 280 287 307 284
+ 286 1
+ 111 126
+ 310 5
= 311 1
+ 43 235
all 214
spec 29 43 178
spec 314 1 315
spec 243 111 316
+ 43 241
+ 111 249
= 319 241
refl 318
law 321
subst 320 241 235 252 322
+ 310 1
+ 111 188
= 324 325
+ 249 1
= 327 212
all 328
spec 23 43 178
spec 329 111 330
spec 326 1 331
subst 312 318 313 323 332
subst 312 313 287 317 333
= 278 13
refl 113
law 336
subst 335 112 286 297 337
subst 279 309 287 334 338
subst 279 287 280 308 339
subst 279 280 114 285 340
mp 115 178 341
intro 342
dne 343
intro 344
mp 119 178 345
intro 346
mp 47 277 347
intro 348
dne 349
mp 119 183 350
intro 351
intro 352
gen 353
gen 354
gen 355
gen 356
gen 357
intro 358
= 18 25
= 224 13
= 43 5
imp 361 362
all 363
spec 41 5 178
spec 364 1 365
spec 39 17 366
+ 43 17
= 368 1
= 1 98
refl 25
law 371
subst 370 25 43 178 372
subst 369 43 25 373 178
mp 360 367 374
intro 375
mp 103 376 190
mp 78 178 377
intro 378
= 17 43
= 98 1
= 259 1
subst 382 17 43 178 178
= 98 13
subst 384 17 43 178 372
subst 381 44 43 383 385
mp 103 376 386
intro 387
= 241 43
imp 389 46
all 390
imp 391 46
= 44 111
imp 393 46
all 394
imp 395 46
= 241 5
imp 397 46
all 398
imp 399 46
= 8 111
imp 401 46
all 402
imp 403 46
= 43 1
imp 404 405
imp 400 406
spec 96 17 178
spec 407 43 408
spec 394 5 178
mp 101 410 178
intro 411
mp 396 409 412
spec 390 1 178
mp 45 414 178
intro 415
mp 392 413 416
mp 380 388 417
mp 78 178 418
intro 419
mp 47 379 420
intro 421
dne 422
intro 423
mp 100 178 178
mp 101 424 425
mp 78 178 426
intro 427
= 43 17
= 98 44
spec 39 43 366
= 114 1
= 1 259
refl 44
law 434
subst 433 44 17 178 435
subst 432 17 44 436 178
mp 430 431 437
intro 438
subst 381 43 17 178 178
= 259 13
subst 441 43 17 178 435
subst 382 25 17 440 442
mp 45 439 443
intro 444
= 188 5
imp 446 46
all 447
imp 448 46
= 8 126
imp 450 46
all 451
imp 452 46
= 111 1
imp 453 454
imp 449 455
spec 96 43 178
spec 456 17 457
spec 390 5 178
mp 99 459 178
intro 460
mp 392 458 461
spec 394 1 178
mp 103 463 178
intro 464
mp 396 462 465
mp 429 445 466
intro 467
mp 103 468 190
mp 78 178 469
intro 470
mp 78 178 438
intro 472
mp 47 471 473
intro 474
dne 475
mp 78 178 476
intro 477
mp 100 428 478
intro 479
dne 480
intro 481
intro 482
gen 483
gen 484
gen 485
gen 486
mp 110 359 487
intro 488
= 81 17
imp 490 46
all 491
imp 492 46
spec 67 5 178
s 43
+ 495 1
= 496 17
imp 497 46
all 498
imp 499 46
= 496 5
imp 501 46
all 502
imp 503 46
imp 53 504
imp 500 505
s 111
+ 507 1
= 508 17
imp 509 46
all 510
imp 511 46
= 508 5
imp 513 46
all 514
imp 515 46
imp 53 516
imp 512 517
all 518
spec 61 6 178
spec 519 1 520
spec 506 5 521
imp 141 46
imp 523 504
imp 57 524
spec 88 5 178
spec 525 1 526
mp 53 527 178
mp 79 528 178
mp 85 522 529
mp 93 530 178
mp 493 494 531
intro 532
dne 533
intro 534
intro 535
gen 536
gen 537
mp 97 489 538
intro 539
spec 76 1 178
mp 70 541 178
= 508 43
imp 543 46
all 544
imp 545 46
spec 544 1 178
+ 507 5
= 548 1
= 1 43
= 1 114
refl 98
law 552
subst 551 98 17 178 553
refl 17
law 555
subst 550 17 98 554 556
= 548 241
= 1 17
refl 5
law 560
subst 559 5 71 178 561
s 0
+ 563 224
+ 43 71
+ 111 6
= 1 566
= 566 1
+ 563 1
+ 43 569
+ 563 5
+ 111 571
= 572 1
+ 563 44
+ 563 259
= 575 569
refl 574
law 577
subst 576 44 224 305 578
+ 111 569
+ 563 241
= 580 581
spec 314 563 315
spec 582 1 583
subst 573 574 564 579 584
= 566 241
= 6 1
+ 1 563
spec 15 1 178
spec 14 563 589
+ 5 563
= 1 591
= 591 1
+ 1 0
s 594
+ 5 0
s 596
= 597 71
add0 1
law 599
refl 595
law 601
subst 598 594 1 600 602
addS 1 0
law 604
subst 593 595 71 603 605
refl 588
law 607
subst 592 588 71 606 608
subst 587 588 569 590 609
refl 565
law 611
subst 586 71 569 610 612
subst 568 570 564 585 613
subst 567 565 564 614 612
+ 563 43
+ 616 1
+ 563 111
+ 618 5
= 619 1
+ 618 1
= 621 581
+ 571 1
+ 563 8
= 623 624
all 625
spec 23 563 178
spec 626 43 627
spec 622 1 628
subst 620 574 564 579 629
= 548 13
= 507 1
+ 43 563
spec 303 563 304
+ 111 563
= 1 635
= 635 1
+ 43 0
s 638
+ 111 0
s 640
= 641 71
add0 43
law 643
refl 639
law 645
subst 642 638 43 644 646
addS 43 0
law 648
subst 637 639 495 647 649
refl 633
law 651
subst 636 633 495 650 652
subst 632 633 616 634 653
refl 496
law 655
subst 631 495 616 654 656
subst 549 617 564 630 657
subst 549 564 565 615 658
subst 558 71 5 562 659
subst 549 98 17 557 660
mp 497 547 661
intro 662
mp 546 178 663
intro 664
gen 665
mp 74 542 666
intro 667
dne 668
mp 500 178 669
intro 670
= 43 44
= 1 5
refl 1
law 674
subst 673 1 0 178 675
= 1 638
+ 17 0
add0 17
law 679
refl 678
law 681
subst 677 678 17 680 682
subst 672 0 1 676 683
subst 405 25 5 178 684
mp 32 178 685
intro 686
dne 687
mp 500 178 688
intro 689
mp 70 671 690
intro 691
dne 692
mp 500 178 693
intro 694
gen 695
mp 52 178 696
intro 697
dne 698
intro 699
intro 700
gen 701
gen 702
mp 89 540 703
intro 704
= 71 0
imp 706 46
= 6 71
imp 708 46
all 709
imp 710 46
imp 707 711
imp 76 712
all 713
= 0 0
imp 715 46
= 0 71
imp 717 46
all 718
imp 719 46
imp 716 720
ind 76
refl 0
law 723
mp 715 178 724
intro 725
dne 726
intro 727
mp 721 722 728
= 71 71
spec 709 1 178
refl 71
law 732
mp 730 731 733
intro 734
intro 735
intro 736
gen 737
mp 714 729 738
mp 77 705 739
intro 740
nz 1
law 742
+ 5 71
= 744 596
+ 1 6
= 746 594
= 6 0
imp 747 748
+ 1 80
= 750 13
= 80 5
imp 751 752
all 753
spec 41 71 178
spec 754 0 755
spec 749 5 756
+ 17 6
= 758 1
+ 80 5
= 760 1
= 1 678
add0 5
law 763
refl 596
law 765
subst 762 596 5 764 766
subst 761 5 596 767 178
+ 563 13
= 1 760
+ 563 17
+ 771 5
= 772 1
+ 563 18
= 774 569
= 25 37
spec 15 5 178
spec 776 1 777
refl 624
law 779
subst 775 8 13 778 780
+ 771 1
+ 563 25
= 782 783
spec 626 5 627
spec 784 1 785
subst 773 624 769 781 786
= 760 13
= 80 1
spec 776 563 777
+ 17 563
= 1 791
= 791 1
s 678
= 794 71
refl 597
law 796
subst 795 596 5 764 797
addS 5 0
law 799
subst 793 597 6 798 800
refl 591
law 802
subst 792 591 6 801 803
subst 789 591 571 790 804
refl 7
law 806
subst 788 6 571 805 807
subst 761 623 769 787 808
subst 770 7 769 809 807
+ 5 569
+ 17 571
= 812 1
+ 17 569
= 814 783
all 239
spec 29 5 178
spec 816 563 817
spec 815 1 818
subst 813 624 769 781 819
= 758 25
refl 744
law 822
subst 821 71 569 610 823
subst 759 811 769 820 824
subst 759 769 7 810 825
subst 759 7 596 768 826
mp 745 757 827
mp 706 743 828
mp 46 178 829
intro 830
gen 831
mp 65 178 832
intro 833
dne 834
intro 835
gen 836
mp 68 741 837
intro 838
= 241 17
imp 840 46
all 841
imp 842 46
= 188 43
imp 844 46
all 845
imp 846 46
= 240 17
spec 845 8 178
+ 126 18
= 850 1
subst 550 17 44 436 556
= 850 13
= 1 111
+ 126 17
= 1 855
refl 259
law 857
subst 856 259 43 178 858
refl 43
law 860
subst 854 43 259 859 861
+ 1 291
+ 855 5
= 1 864
= 864 1
+ 291 1
+ 17 126
+ 868 5
= 869 1
+ 5 235
spec 816 1 817
spec 27 111 872
+ 17 249
= 874 25
refl 242
law 876
subst 875 241 235 252 877
+ 868 1
+ 17 188
= 879 880
+ 98 1
= 882 237
all 883
spec 23 5 178
spec 884 111 885
spec 881 1 886
subst 870 242 871 878 887
subst 870 871 863 873 888
= 864 13
spec 206 5 207
refl 260
law 892
subst 890 259 291 891 893
subst 866 867 863 889 894
subst 865 260 863 895 893
+ 111 13
+ 5 17
+ 126 898
= 899 1
+ 1 259
+ 5 855
= 902 8
refl 901
law 904
subst 903 259 291 891 905
spec 214 5 221
subst 900 901 863 906 907
= 850 188
refl 240
law 910
subst 909 8 13 778 911
subst 851 897 863 908 912
subst 851 863 260 896 913
subst 853 259 43 862 914
subst 851 44 17 852 915
mp 848 849 916
intro 917
mp 847 178 918
intro 919
gen 920
mp 48 178 921
intro 922
dne 923
mp 843 178 924
intro 925
gen 926
mp 48 178 927
intro 928
dne 929
intro 930
intro 931
gen 932
gen 933
gen 934
mp 62 839 935
intro 936
= 44 25
imp 938 429
= 241 8
= 111 5
imp 940 941
all 942
spec 35 17 178
spec 943 5 944
spec 939 1 945
= 199 1
spec 14 5 589
subst 947 13 8 948 178
subst 381 37 8 949 227
mp 31 946 950
intro 951
gen 952
gen 953
gen 954
mp 42 937 955
intro 956
+ 17 71
= 958 744
imp 959 32
imp 33 960
all 961
= 596 594
imp 963 78
ind 33
= 678 1
subst 966 594 1 600 178
subst 141 596 1 967 767
intro 968
mp 964 965 969
s 25
= 971 9
inj 25 8
law 973
s 98
= 975 1
+ 43 6
= 977 1
addS 5 1
law 979
subst 978 744 9 980 178
= 1 977
addS 17 1
law 983
refl 958
law 985
subst 982 958 971 984 986
subst 976 958 9 981 987
mp 972 974 988
mp 31 178 989
intro 990
intro 991
gen 992
mp 962 970 993
gen 994
gen 995
mp 36 957 996
intro 997
+ 43 18
= 999 1
+ 368 5
= 1001 1
+ 898 1
+ 17 43
+ 1004 1
+ 17 44
= 1005 1006
spec 884 17 885
spec 1007 1 1008
= 1001 13
spec 225 5 226
refl 19
law 1012
subst 1010 18 898 1011 1013
subst 1002 1003 26 1009 1014
= 1 1001
+ 368 1
+ 43 25
= 1017 1018
spec 262 5 263
spec 1019 1 1020
subst 1016 19 20 1021 1013
subst 1000 19 26 1015 1022
gen 1023
gen 1024
gen 1025
mp 30 998 1026
intro 1027
+ 18 71
+ 17 744
= 1029 1030
imp 21 1031
all 1032
+ 8 0
+ 5 594
= 1034 1035
ind 21
+ 18 0
= 1038 1
= 1 596
refl 594
law 1041
subst 1040 594 1 600 1042
refl 8
law 1044
subst 360 1 594 1043 1045
add0 8
law 1047
subst 1039 8 1035 1046 1048
mp 1036 1037 1049
+ 368 6
= 1051 1
s 19
s 1001
= 1054 1
s 20
s 999
= 1057 1
+ 17 9
s 18
+ 43 1060
= 1061 44
= 1 758
subst 1063 744 9 980 823
refl 1059
law 1065
subst 1062 9 744 1064 1066
= 1 1061
addS 17 8
law 1069
subst 1068 1059 1056 1070 1066
subst 1058 1059 1030 1067 1071
= 1054 71
refl 1053
law 1074
subst 1073 19 20 178 1075
subst 1055 1056 1030 1072 1076
addS 18 1
law 1078
subst 1052 1053 1030 1077 1079
intro 1080
gen 1081
mp 1033 1050 1082
gen 1083
gen 1084
mp 24 1028 1085
intro 1086
+ 71 5
= 744 1088
imp 14 1089
all 1090
= 594 2
ind 14
= 596 1
+ 0 5
= 1 1095
spec 3 1 178
refl 2
law 1098
subst 1096 2 1 1097 1099
subst 1094 1 2 1100 600
mp 1092 1093 1101
= 1060 1
s 13
+ 6 17
= 1 1105
spec 11 1 178
spec 10 5 1107
refl 1088
law 1109
subst 1106 1088 1104 1108 1110
= 1060 71
refl 9
law 1113
subst 1112 8 13 178 1114
subst 1103 1104 1088 1111 1115
subst 759 9 1088 1116 980
intro 1117
gen 1118
mp 1091 1102 1119
gen 1120
mp 16 1087 1121
intro 1122
+ 6 71
s 744
= 1124 1125
imp 10 1126
all 1127
+ 71 0
= 1129 595
ind 10
+ 6 0
= 1132 1
subst 708 1 594 1043 733
add0 71
law 1135
subst 1133 71 595 1134 1136
mp 1130 1131 1137
+ 80 6
= 1139 1
s 7
s 760
= 1142 1
s 9
s 1060
= 1145 71
refl 1144
law 1147
subst 1146 9 744 1064 1148
= 1142 71
refl 1141
law 1151
subst 1150 7 9 178 1152
subst 1143 1144 1125 1149 1153
addS 6 1
law 1155
subst 1140 1141 1125 1154 1156
intro 1157
gen 1158
mp 1128 1138 1159
gen 1160
mp 12 1123 1161
intro 1162
+ 0 71
= 1164 71
imp 3 1165
all 1166
+ 0 0
= 1168 0
ind 3
add0 0
law 1171
mp 1169 1170 1172
+ 0 6
= 1174 1
s 2
s 1095
= 1177 71
refl 1176
law 1179
subst 1178 2 1 178 1180
addS 0 1
law 1182
subst 1175 1176 71 1181 1183
intro 1184
gen 1185
mp 1167 1173 1186
mp 4 1163 1187"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + n1) + n3) = (n0 + n2)) → False) → (((n0 + n2) + n3) = (n0 + n1))) → (((((n1 + n4) = n2) → False) → ((n2 + n4) = n1)) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + n1) + n3) = (n0 + n2)) → False) → (((n0 + n2) + n3) = (n0 + n1))) → (((((n1 + n4) = n2) → False) → ((n2 + n4) = n1)) → (n3 = n4)))))))) :=
  exportedNegative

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
