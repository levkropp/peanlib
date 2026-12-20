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
+ 5 1
= 4 6
bot
imp 7 8
+ 6 3
= 10 2
imp 9 11
v n0
+ 0 13
= 14 5
imp 15 8
+ 5 13
= 17 0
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
+ 17 43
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
+ 43 111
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
+ 111 126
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
+ 111 1
= 184 17
imp 185 46
+ 129 5
= 187 1
+ 25 43
+ 98 111
+ 1 111
= 190 191
mp 186 178 178
refl 189
law 194
subst 192 25 111 193 195
+ 1 114
= 1 190
= 190 1
+ 37 43
+ 5 43
+ 201 1
+ 5 44
= 202 203
spec 23 1 178
spec 22 17 205
spec 204 43 206
+ 1 43
= 44 208
spec 15 17 178
spec 209 1 210
subst 192 25 37 211 195
subst 199 200 197 207 212
subst 198 189 197 213 195
+ 17 208
+ 43 8
= 216 203
+ 111 8
+ 5 184
= 218 219
all 220
spec 29 17 178
spec 221 1 222
spec 217 43 223
+ 17 44
+ 111 5
+ 43 226
= 227 44
= 184 191
spec 15 43 178
spec 229 1 230
refl 225
law 232
subst 228 44 208 231 233
+ 43 184
= 138 235
+ 226 1
= 237 218
all 238
spec 23 17 178
spec 239 43 240
spec 236 1 241
subst 188 225 215 234 242
subst 188 215 197 224 243
subst 188 197 189 214 244
subst 188 189 112 196 245
intro 246
mp 119 178 247
intro 248
+ 127 5
= 250 1
+ 184 43
+ 126 5
+ 253 111
= 254 191
refl 252
law 256
subst 255 184 17 178 257
+ 1 129
= 1 254
= 254 1
+ 191 43
+ 5 126
+ 263 111
= 264 1
+ 1 112
+ 5 127
= 267 8
+ 126 1
+ 1 126
= 269 270
spec 15 111 178
spec 271 43 272
refl 266
law 274
subst 268 112 129 273 275
+ 263 1
+ 5 269
= 277 278
spec 22 111 205
spec 279 43 280
subst 265 266 259 276 281
spec 271 1 272
subst 255 184 191 283 257
subst 261 262 259 282 284
subst 260 252 259 285 257
= 150 1
+ 43 191
+ 126 8
= 289 278
all 290
spec 29 43 178
spec 291 1 292
spec 220 111 293
+ 111 253
= 295 184
refl 235
law 297
subst 296 184 191 283 298
+ 111 269
= 156 300
+ 253 1
= 302 289
all 303
spec 23 43 178
spec 304 111 305
spec 301 1 306
subst 287 235 288 299 307
subst 287 288 259 294 308
= 250 13
refl 113
law 311
subst 310 112 129 273 312
subst 251 138 259 309 313
subst 251 259 252 286 314
subst 251 252 114 258 315
mp 115 178 316
intro 317
dne 318
intro 319
mp 119 178 320
intro 321
mp 186 249 322
intro 323
dne 324
mp 119 183 325
intro 326
intro 327
gen 328
gen 329
gen 330
gen 331
gen 332
intro 333
= 18 25
= 208 13
= 43 5
imp 336 337
all 338
spec 41 5 178
spec 339 1 340
spec 39 17 341
+ 43 17
= 343 1
= 1 98
refl 25
law 346
subst 345 25 43 178 347
subst 344 43 25 348 178
mp 335 342 349
intro 350
mp 47 178 178
mp 103 351 352
mp 78 178 353
intro 354
= 17 43
= 98 1
= 226 1
subst 358 17 43 178 178
= 98 13
subst 360 17 43 178 347
subst 357 44 43 359 361
mp 103 351 362
intro 363
= 184 43
imp 365 46
all 366
imp 367 46
= 44 111
imp 369 46
all 370
imp 371 46
= 184 5
imp 373 46
all 374
imp 375 46
= 8 111
imp 377 46
all 378
imp 379 46
= 43 1
imp 380 381
imp 376 382
spec 96 17 178
spec 383 43 384
spec 370 5 178
mp 101 386 178
intro 387
mp 372 385 388
spec 366 1 178
mp 45 390 178
intro 391
mp 368 389 392
mp 356 364 393
mp 78 178 394
intro 395
mp 47 355 396
intro 397
dne 398
intro 399
mp 100 178 178
mp 101 400 401
mp 78 178 402
intro 403
= 43 17
= 98 44
spec 39 43 341
+ 111 17
= 408 1
= 1 226
refl 44
law 411
subst 410 44 17 178 412
subst 409 17 44 413 178
mp 406 407 414
intro 415
subst 357 43 17 178 178
= 226 13
subst 418 43 17 178 412
subst 358 25 17 417 419
mp 45 416 420
intro 421
= 269 5
imp 423 46
all 424
imp 425 46
= 8 126
imp 427 46
all 428
imp 429 46
= 111 1
imp 430 431
imp 426 432
spec 96 43 178
spec 433 17 434
spec 366 5 178
mp 99 436 178
intro 437
mp 368 435 438
spec 370 1 178
mp 103 440 178
intro 441
mp 372 439 442
mp 405 422 443
intro 444
mp 103 445 352
mp 78 178 446
intro 447
mp 78 178 415
intro 449
mp 47 448 450
intro 451
dne 452
mp 78 178 453
intro 454
mp 100 404 455
intro 456
dne 457
intro 458
intro 459
gen 460
gen 461
gen 462
gen 463
mp 110 334 464
intro 465
= 81 17
imp 467 46
all 468
imp 469 46
spec 67 5 178
s 43
+ 472 1
= 473 17
imp 474 46
all 475
imp 476 46
= 473 5
imp 478 46
all 479
imp 480 46
imp 53 481
imp 477 482
s 111
+ 484 1
= 485 17
imp 486 46
all 487
imp 488 46
= 485 5
imp 490 46
all 491
imp 492 46
imp 53 493
imp 489 494
all 495
spec 61 6 178
spec 496 1 497
spec 483 5 498
imp 141 46
imp 500 481
imp 57 501
spec 88 5 178
spec 502 1 503
mp 53 504 178
mp 79 505 178
mp 85 499 506
mp 93 507 178
mp 470 471 508
intro 509
dne 510
intro 511
intro 512
gen 513
gen 514
mp 97 466 515
intro 516
spec 76 1 178
mp 70 518 178
= 485 43
imp 520 46
all 521
imp 522 46
spec 521 1 178
+ 484 5
= 525 1
= 1 43
= 1 408
refl 98
law 529
subst 528 98 17 178 530
refl 17
law 532
subst 527 17 98 531 533
= 525 184
= 1 17
refl 5
law 537
subst 536 5 71 178 538
s 0
+ 540 208
+ 43 71
+ 111 6
= 1 543
= 543 1
+ 540 1
+ 43 546
+ 540 5
+ 111 548
= 549 1
+ 540 44
+ 540 226
= 552 546
refl 551
law 554
subst 553 44 208 231 555
+ 111 546
+ 540 184
= 557 558
spec 291 540 292
spec 559 1 560
subst 550 551 541 556 561
= 543 184
= 6 1
+ 1 540
spec 15 1 178
spec 14 540 566
+ 5 540
= 1 568
= 568 1
+ 1 0
s 571
+ 5 0
s 573
= 574 71
add0 1
law 576
refl 572
law 578
subst 575 571 1 577 579
addS 1 0
law 581
subst 570 572 71 580 582
refl 565
law 584
subst 569 565 71 583 585
subst 564 565 546 567 586
refl 542
law 588
subst 563 71 546 587 589
subst 545 547 541 562 590
subst 544 542 541 591 589
+ 540 43
+ 593 1
+ 540 111
+ 595 5
= 596 1
+ 595 1
= 598 558
+ 548 1
+ 540 8
= 600 601
all 602
spec 23 540 178
spec 603 43 604
spec 599 1 605
subst 597 551 541 556 606
= 525 13
= 484 1
+ 43 540
spec 229 540 230
+ 111 540
= 1 612
= 612 1
+ 43 0
s 615
+ 111 0
s 617
= 618 71
add0 43
law 620
refl 616
law 622
subst 619 615 43 621 623
addS 43 0
law 625
subst 614 616 472 624 626
refl 610
law 628
subst 613 610 472 627 629
subst 609 610 593 611 630
refl 473
law 632
subst 608 472 593 631 633
subst 526 594 541 607 634
subst 526 541 542 592 635
subst 535 71 5 539 636
subst 526 98 17 534 637
mp 474 524 638
intro 639
mp 523 178 640
intro 641
gen 642
mp 74 519 643
intro 644
dne 645
mp 477 178 646
intro 647
= 43 44
= 1 5
refl 1
law 651
subst 650 1 0 178 652
= 1 615
+ 17 0
add0 17
law 656
refl 655
law 658
subst 654 655 17 657 659
subst 649 0 1 653 660
subst 381 25 5 178 661
mp 32 178 662
intro 663
dne 664
mp 477 178 665
intro 666
mp 70 648 667
intro 668
dne 669
mp 477 178 670
intro 671
gen 672
mp 52 178 673
intro 674
dne 675
intro 676
intro 677
gen 678
gen 679
mp 89 517 680
intro 681
= 71 0
imp 683 46
= 6 71
imp 685 46
all 686
imp 687 46
imp 684 688
imp 76 689
all 690
= 0 0
imp 692 46
= 0 71
imp 694 46
all 695
imp 696 46
imp 693 697
ind 76
refl 0
law 700
mp 692 178 701
intro 702
dne 703
intro 704
mp 698 699 705
= 71 71
spec 686 1 178
refl 71
law 709
mp 707 708 710
intro 711
intro 712
intro 713
gen 714
mp 691 706 715
mp 77 682 716
intro 717
nz 1
law 719
+ 5 71
= 721 573
+ 1 6
= 723 571
= 6 0
imp 724 725
+ 1 80
= 727 13
= 80 5
imp 728 729
all 730
spec 41 71 178
spec 731 0 732
spec 726 5 733
+ 17 6
= 735 1
+ 80 5
= 737 1
= 1 655
add0 5
law 740
refl 573
law 742
subst 739 573 5 741 743
subst 738 5 573 744 178
+ 540 13
= 1 737
+ 540 17
+ 748 5
= 749 1
+ 540 18
= 751 546
= 25 37
spec 15 5 178
spec 753 1 754
refl 601
law 756
subst 752 8 13 755 757
+ 748 1
+ 540 25
= 759 760
spec 603 5 604
spec 761 1 762
subst 750 601 746 758 763
= 737 13
= 80 1
spec 753 540 754
+ 17 540
= 1 768
= 768 1
s 655
= 771 71
refl 574
law 773
subst 772 573 5 741 774
addS 5 0
law 776
subst 770 574 6 775 777
refl 568
law 779
subst 769 568 6 778 780
subst 766 568 548 767 781
refl 7
law 783
subst 765 6 548 782 784
subst 738 600 746 764 785
subst 747 7 746 786 784
+ 5 546
+ 17 548
= 789 1
+ 17 546
= 791 760
all 217
spec 29 5 178
spec 793 540 794
spec 792 1 795
subst 790 601 746 758 796
= 735 25
refl 721
law 799
subst 798 71 546 587 800
subst 736 788 746 797 801
subst 736 746 7 787 802
subst 736 7 573 745 803
mp 722 734 804
mp 683 720 805
mp 46 178 806
intro 807
gen 808
mp 65 178 809
intro 810
dne 811
intro 812
gen 813
mp 68 718 814
intro 815
all 186
imp 817 46
= 269 43
imp 819 46
all 820
imp 821 46
= 218 17
spec 820 8 178
+ 126 18
= 825 1
subst 527 17 44 413 533
= 825 13
= 1 111
+ 126 17
= 1 830
refl 226
law 832
subst 831 226 43 178 833
refl 43
law 835
subst 829 43 226 834 836
+ 5 111
+ 1 838
+ 830 5
= 1 840
= 840 1
+ 838 1
+ 17 126
+ 844 5
= 845 1
+ 5 191
spec 793 1 794
spec 27 111 848
+ 17 253
= 850 25
refl 219
law 852
subst 851 184 191 283 853
+ 844 1
+ 17 269
= 855 856
+ 98 1
= 858 216
all 859
spec 23 5 178
spec 860 111 861
spec 857 1 862
subst 846 219 847 854 863
subst 846 847 839 849 864
= 840 13
spec 271 5 272
refl 237
law 868
subst 866 226 838 867 869
subst 842 843 839 865 870
subst 841 237 839 871 869
+ 111 13
+ 5 17
+ 126 874
= 875 1
+ 1 226
+ 5 830
= 878 8
refl 877
law 880
subst 879 226 838 867 881
+ 144 8
+ 144 1
+ 5 884
= 883 885
all 886
spec 29 111 178
spec 887 1 888
spec 290 5 889
subst 876 877 839 882 890
= 825 269
refl 218
law 893
subst 892 8 13 755 894
subst 826 873 839 891 895
subst 826 839 237 872 896
subst 828 226 43 837 897
subst 826 44 17 827 898
mp 823 824 899
intro 900
mp 822 178 901
intro 902
gen 903
mp 48 178 904
intro 905
dne 906
mp 818 178 907
intro 908
gen 909
mp 48 178 910
intro 911
dne 912
intro 913
intro 914
gen 915
gen 916
gen 917
mp 62 816 918
intro 919
= 44 25
imp 921 405
= 184 8
= 111 5
imp 923 924
all 925
spec 35 17 178
spec 926 5 927
spec 922 1 928
= 201 1
spec 14 5 566
subst 930 13 8 931 178
subst 357 37 8 932 211
mp 31 929 933
intro 934
gen 935
gen 936
gen 937
mp 42 920 938
intro 939
+ 17 71
= 941 721
imp 942 32
imp 33 943
all 944
= 573 571
imp 946 78
ind 33
= 655 1
subst 949 571 1 577 178
subst 141 573 1 950 744
intro 951
mp 947 948 952
s 25
= 954 9
inj 25 8
law 956
s 98
= 958 1
+ 43 6
= 960 1
addS 5 1
law 962
subst 961 721 9 963 178
= 1 960
addS 17 1
law 966
refl 941
law 968
subst 965 941 954 967 969
subst 959 941 9 964 970
mp 955 957 971
mp 31 178 972
intro 973
intro 974
gen 975
mp 945 953 976
gen 977
gen 978
mp 36 940 979
intro 980
+ 43 18
= 982 1
+ 343 5
= 984 1
+ 874 1
= 117 225
spec 860 17 861
spec 987 1 988
= 984 13
spec 209 5 210
refl 19
law 992
subst 990 18 874 991 993
subst 985 986 26 989 994
= 1 984
+ 343 1
+ 43 25
= 997 998
spec 239 5 240
spec 999 1 1000
subst 996 19 20 1001 993
subst 983 19 26 995 1002
gen 1003
gen 1004
gen 1005
mp 30 981 1006
intro 1007
+ 18 71
+ 17 721
= 1009 1010
imp 21 1011
all 1012
+ 8 0
+ 5 571
= 1014 1015
ind 21
+ 18 0
= 1018 1
= 1 573
refl 571
law 1021
subst 1020 571 1 577 1022
refl 8
law 1024
subst 335 1 571 1023 1025
add0 8
law 1027
subst 1019 8 1015 1026 1028
mp 1016 1017 1029
+ 343 6
= 1031 1
s 19
s 984
= 1034 1
s 20
s 982
= 1037 1
+ 17 9
s 18
+ 43 1040
= 1041 44
= 1 735
subst 1043 721 9 963 800
refl 1039
law 1045
subst 1042 9 721 1044 1046
= 1 1041
addS 17 8
law 1049
subst 1048 1039 1036 1050 1046
subst 1038 1039 1010 1047 1051
= 1034 71
refl 1033
law 1054
subst 1053 19 20 178 1055
subst 1035 1036 1010 1052 1056
addS 18 1
law 1058
subst 1032 1033 1010 1057 1059
intro 1060
gen 1061
mp 1013 1030 1062
gen 1063
gen 1064
mp 24 1008 1065
intro 1066
+ 71 5
= 721 1068
imp 14 1069
all 1070
= 571 2
ind 14
= 573 1
+ 0 5
= 1 1075
spec 3 1 178
refl 2
law 1078
subst 1076 2 1 1077 1079
subst 1074 1 2 1080 577
mp 1072 1073 1081
= 1040 1
s 13
+ 6 17
= 1 1085
spec 11 1 178
spec 10 5 1087
refl 1068
law 1089
subst 1086 1068 1084 1088 1090
= 1040 71
refl 9
law 1093
subst 1092 8 13 178 1094
subst 1083 1084 1068 1091 1095
subst 736 9 1068 1096 963
intro 1097
gen 1098
mp 1071 1082 1099
gen 1100
mp 16 1067 1101
intro 1102
+ 6 71
s 721
= 1104 1105
imp 10 1106
all 1107
+ 71 0
= 1109 572
ind 10
+ 6 0
= 1112 1
subst 685 1 571 1023 710
add0 71
law 1115
subst 1113 71 572 1114 1116
mp 1110 1111 1117
+ 80 6
= 1119 1
s 7
s 737
= 1122 1
s 9
s 1040
= 1125 71
refl 1124
law 1127
subst 1126 9 721 1044 1128
= 1122 71
refl 1121
law 1131
subst 1130 7 9 178 1132
subst 1123 1124 1105 1129 1133
addS 6 1
law 1135
subst 1120 1121 1105 1134 1136
intro 1137
gen 1138
mp 1108 1118 1139
gen 1140
mp 12 1103 1141
intro 1142
+ 0 71
= 1144 71
imp 3 1145
all 1146
+ 0 0
= 1148 0
ind 3
add0 0
law 1151
mp 1149 1150 1152
+ 0 6
= 1154 1
s 2
s 1075
= 1157 71
refl 1156
law 1159
subst 1158 2 1 178 1160
addS 0 1
law 1162
subst 1155 1156 71 1161 1163
intro 1164
gen 1165
mp 1147 1153 1166
mp 4 1143 1167"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + n1) + n3) = (n2 + n1)) → False) → (((n2 + n1) + n3) = (n0 + n1))) → (((((n0 + n4) = n2) → False) → ((n2 + n4) = n0)) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 + n1) + n3) = (n2 + n1)) → False) → (((n2 + n1) + n3) = (n0 + n1))) → (((((n0 + n4) = n2) → False) → ((n2 + n4) = n0)) → (n3 = n4)))))))) :=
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
