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
v n1
+ 0 1
v n2
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
v n0
+ 3 10
= 11 0
imp 12 5
+ 0 10
= 14 3
imp 13 15
= 1 10
imp 16 17
imp 9 18
all 19
all 20
all 21
all 22"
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
v n3
+ 88 1
= 89 17
bot
imp 90 91
all 92
imp 93 91
= 25 5
imp 95 91
all 96
imp 97 91
= 89 5
imp 99 91
all 100
imp 101 91
imp 98 102
imp 94 103
all 104
all 105
all 106
= 7 5
imp 108 91
all 109
imp 110 91
imp 111 91
all 112
= 1 0
imp 114 91
s 1
= 5 116
imp 117 91
all 118
imp 119 91
imp 115 120
all 121
= 5 1
imp 123 91
s 17
+ 125 1
= 126 5
imp 127 91
all 128
imp 129 91
imp 124 130
imp 98 131
all 132
all 133
= 8 17
imp 135 91
all 136
imp 137 91
imp 138 123
imp 98 139
all 140
all 141
+ 88 5
= 143 17
imp 144 91
= 18 88
imp 145 146
= 25 88
imp 92 148
imp 149 123
imp 147 150
all 151
all 152
all 153
all 154
imp 96 135
imp 136 95
imp 156 157
all 158
all 159
all 160
imp 148 91
imp 162 90
imp 146 91
imp 164 144
+ 88 17
v n4
= 166 167
imp 168 91
+ 167 17
= 170 88
imp 169 171
= 89 167
imp 173 91
+ 167 1
= 175 88
imp 174 176
= 17 1
imp 177 178
imp 172 179
+ 167 5
v n5
= 181 182
imp 183 91
+ 182 5
= 185 167
imp 184 186
= 175 182
imp 188 91
+ 182 1
= 190 167
imp 189 191
imp 192 123
imp 187 193
all 194
= 185 17
imp 196 91
= 18 182
imp 197 198
= 190 17
imp 200 91
= 25 182
imp 201 202
imp 203 123
imp 199 204
all 205
all 206
hyp
spec 154 17 208
spec 207 88 209
spec 195 5 210
spec 180 1 211
imp 176 91
imp 213 173
imp 214 177
= 190 5
imp 216 91
= 8 182
imp 217 218
imp 218 91
imp 220 216
imp 219 221
all 222
spec 160 88 208
spec 223 17 224
spec 215 5 225
mp 147 226 208
mp 165 212 227
mp 163 228 208
intro 229
intro 230
gen 231
gen 232
gen 233
gen 234
intro 235
mp 96 208 208
mp 135 208 237
intro 238
dne 239
intro 240
intro 241
gen 242
gen 243
gen 244
mp 161 236 245
intro 246
= 18 25
+ 1 88
= 249 13
= 88 5
imp 250 251
all 252
spec 46 5 208
spec 253 1 254
spec 44 17 255
= 166 1
= 1 143
refl 25
law 259
subst 258 25 88 208 260
subst 257 88 25 261 208
mp 248 256 262
intro 263
mp 92 208 208
mp 148 264 265
mp 123 208 266
intro 267
= 17 88
= 143 1
= 181 1
subst 271 17 88 208 208
= 143 13
subst 273 17 88 208 260
subst 270 89 88 272 274
mp 148 264 275
intro 276
all 213
imp 278 91
all 174
imp 280 91
= 175 5
imp 282 91
all 283
imp 284 91
= 8 167
imp 286 91
all 287
imp 288 91
= 88 1
imp 289 290
imp 285 291
spec 141 17 208
spec 292 88 293
spec 174 5 208
mp 146 295 208
intro 296
mp 281 294 297
spec 213 1 208
mp 90 299 208
intro 300
mp 279 298 301
mp 269 277 302
mp 123 208 303
intro 304
mp 92 268 305
intro 306
dne 307
intro 308
mp 145 208 208
mp 146 309 310
mp 123 208 311
intro 312
= 88 17
= 143 89
spec 44 88 255
= 170 1
= 1 181
refl 89
law 319
subst 318 89 17 208 320
subst 317 17 89 321 208
mp 315 316 322
intro 323
subst 270 88 17 208 208
= 181 13
subst 326 88 17 208 320
subst 271 25 17 325 327
mp 90 324 328
intro 329
all 217
imp 331 91
all 220
imp 333 91
= 167 1
imp 334 335
imp 332 336
spec 141 88 208
spec 337 17 338
spec 213 5 208
mp 144 340 208
intro 341
mp 279 339 342
spec 174 1 208
mp 148 344 208
intro 345
mp 281 343 346
mp 314 330 347
intro 348
mp 148 349 265
mp 123 208 350
intro 351
mp 123 208 323
intro 353
mp 92 352 354
intro 355
dne 356
mp 123 208 357
intro 358
mp 145 313 359
intro 360
dne 361
intro 362
intro 363
gen 364
gen 365
gen 366
gen 367
mp 155 247 368
intro 369
= 126 17
imp 371 91
all 372
imp 373 91
spec 112 5 208
s 88
+ 376 1
= 377 17
imp 378 91
all 379
imp 380 91
= 377 5
imp 382 91
all 383
imp 384 91
imp 98 385
imp 381 386
s 167
+ 388 1
= 389 17
imp 390 91
all 391
imp 392 91
= 389 5
imp 394 91
all 395
imp 396 91
imp 98 397
imp 393 398
all 399
spec 106 6 208
spec 400 1 401
spec 387 5 402
imp 178 91
imp 404 385
imp 102 405
spec 133 5 208
spec 406 1 407
mp 98 408 208
mp 124 409 208
mp 130 403 410
mp 138 411 208
mp 374 375 412
intro 413
dne 414
intro 415
intro 416
gen 417
gen 418
mp 142 370 419
intro 420
spec 121 1 208
mp 115 422 208
= 389 88
imp 424 91
all 425
imp 426 91
spec 425 1 208
+ 388 5
= 429 1
= 1 88
= 1 170
refl 143
law 433
subst 432 143 17 208 434
refl 17
law 436
subst 431 17 143 435 437
= 429 175
= 1 17
refl 5
law 441
subst 440 5 116 208 442
+ 51 249
+ 88 116
+ 167 6
= 1 446
= 446 1
+ 51 1
+ 88 449
+ 51 5
+ 167 451
= 452 1
+ 51 89
+ 51 181
= 455 449
+ 1 167
= 175 457
spec 15 88 208
spec 458 1 459
refl 454
law 461
subst 456 89 249 460 462
+ 167 449
+ 51 175
= 464 465
+ 182 8
+ 5 190
= 467 468
all 469
spec 34 88 208
spec 470 51 471
spec 466 1 472
subst 453 454 444 463 473
= 446 175
= 6 1
+ 1 51
spec 15 1 208
spec 14 51 478
+ 5 51
= 1 480
= 480 1
+ 1 0
s 483
+ 5 0
s 485
= 486 116
add0 1
law 488
refl 484
law 490
subst 487 483 1 489 491
addS 1 0
law 493
subst 482 484 116 492 494
refl 477
law 496
subst 481 477 116 495 497
subst 476 477 449 479 498
refl 445
law 500
subst 475 116 449 499 501
subst 448 450 444 474 502
subst 447 445 444 503 501
+ 51 88
+ 505 1
+ 51 167
+ 507 5
= 508 1
+ 507 1
= 510 465
+ 451 1
+ 51 8
= 512 513
all 514
spec 23 51 208
spec 515 88 516
spec 511 1 517
subst 509 454 444 463 518
= 429 13
= 388 1
+ 88 51
spec 458 51 459
+ 167 51
= 1 524
= 524 1
+ 88 0
s 527
+ 167 0
s 529
= 530 116
add0 88
law 532
refl 528
law 534
subst 531 527 88 533 535
addS 88 0
law 537
subst 526 528 376 536 538
refl 522
law 540
subst 525 522 376 539 541
subst 521 522 505 523 542
refl 377
law 544
subst 520 376 505 543 545
subst 430 506 444 519 546
subst 430 444 445 504 547
subst 439 116 5 443 548
subst 430 143 17 438 549
mp 378 428 550
intro 551
mp 427 208 552
intro 553
gen 554
mp 119 423 555
intro 556
dne 557
mp 381 208 558
intro 559
= 88 89
= 1 5
refl 1
law 563
subst 562 1 0 208 564
= 1 527
+ 17 0
add0 17
law 568
refl 567
law 570
subst 566 567 17 569 571
subst 561 0 1 565 572
subst 290 25 5 208 573
mp 37 208 574
intro 575
dne 576
mp 381 208 577
intro 578
mp 115 560 579
intro 580
dne 581
mp 381 208 582
intro 583
gen 584
mp 97 208 585
intro 586
dne 587
intro 588
intro 589
gen 590
gen 591
mp 134 421 592
intro 593
= 116 0
imp 595 91
= 6 116
imp 597 91
all 598
imp 599 91
imp 596 600
imp 121 601
all 602
= 0 0
imp 604 91
= 0 116
imp 606 91
all 607
imp 608 91
imp 605 609
ind 121
refl 0
law 612
mp 604 208 613
intro 614
dne 615
intro 616
mp 610 611 617
= 116 116
spec 598 1 208
refl 116
law 621
mp 619 620 622
intro 623
intro 624
intro 625
gen 626
mp 603 618 627
mp 122 594 628
intro 629
nz 1
law 631
+ 5 116
= 633 485
+ 1 6
= 635 483
= 6 0
imp 636 637
+ 1 125
= 639 13
= 125 5
imp 640 641
all 642
spec 46 116 208
spec 643 0 644
spec 638 5 645
+ 17 6
= 647 1
+ 125 5
= 649 1
= 1 567
add0 5
law 652
refl 485
law 654
subst 651 485 5 653 655
subst 650 5 485 656 208
+ 51 13
= 1 649
+ 51 17
+ 660 5
= 661 1
+ 51 18
= 663 449
= 25 42
spec 15 5 208
spec 665 1 666
refl 513
law 668
subst 664 8 13 667 669
+ 660 1
+ 51 25
= 671 672
spec 515 5 516
spec 673 1 674
subst 662 513 658 670 675
= 649 13
= 125 1
spec 665 51 666
+ 17 51
= 1 680
= 680 1
s 567
= 683 116
refl 486
law 685
subst 684 485 5 653 686
addS 5 0
law 688
subst 682 486 6 687 689
refl 480
law 691
subst 681 480 6 690 692
subst 678 480 451 679 693
refl 7
law 695
subst 677 6 451 694 696
subst 650 512 658 676 697
subst 659 7 658 698 696
+ 5 449
+ 17 451
= 701 1
+ 17 449
= 703 672
+ 88 8
+ 5 89
= 705 706
all 707
spec 34 5 208
spec 708 51 709
spec 704 1 710
subst 702 513 658 670 711
= 647 25
refl 633
law 714
subst 713 116 449 499 715
subst 648 700 658 712 716
subst 648 658 7 699 717
subst 648 7 485 657 718
mp 634 646 719
mp 595 632 720
mp 91 208 721
intro 722
gen 723
mp 110 208 724
intro 725
dne 726
intro 727
gen 728
mp 113 630 729
intro 730
= 175 17
imp 732 91
all 733
imp 734 91
= 190 88
imp 736 91
all 737
imp 738 91
+ 167 8
= 740 17
spec 737 8 208
+ 182 18
= 743 1
subst 431 17 89 321 437
= 743 13
= 1 167
+ 182 17
= 1 748
refl 181
law 750
subst 749 181 88 208 751
refl 88
law 753
subst 747 88 181 752 754
+ 5 167
+ 1 756
+ 181 1
+ 748 5
= 1 759
= 759 1
+ 756 1
+ 17 182
+ 763 5
= 764 1
+ 5 457
spec 708 1 709
spec 32 167 767
+ 5 175
+ 17 185
= 770 25
+ 1 182
= 190 772
spec 15 167 208
spec 773 1 774
refl 769
law 776
subst 771 175 457 775 777
+ 763 1
+ 17 190
= 779 780
+ 143 1
= 782 705
all 783
spec 23 5 208
spec 784 167 785
spec 781 1 786
subst 765 769 766 778 787
subst 765 766 757 768 788
= 759 13
spec 773 5 774
refl 758
law 792
subst 790 181 756 791 793
subst 761 762 757 789 794
subst 760 758 757 795 793
+ 167 13
+ 5 17
+ 182 798
= 799 1
+ 1 181
+ 5 748
= 802 8
refl 801
law 804
subst 803 181 756 791 805
v n6
+ 807 8
+ 807 1
+ 5 809
= 808 810
all 811
spec 34 167 208
spec 812 1 813
spec 469 5 814
subst 800 801 757 806 815
= 743 190
refl 740
law 818
subst 817 8 13 667 819
subst 744 797 757 816 820
subst 744 757 758 796 821
subst 746 181 88 755 822
subst 744 89 17 745 823
mp 741 742 824
intro 825
mp 739 208 826
intro 827
gen 828
mp 93 208 829
intro 830
dne 831
mp 735 208 832
intro 833
gen 834
mp 93 208 835
intro 836
dne 837
intro 838
intro 839
gen 840
gen 841
gen 842
mp 107 731 843
intro 844
* 69 116
* 5 116
* 17 847
= 846 848
imp 84 849
all 850
* 59 0
* 1 0
* 5 853
= 852 854
ind 84
* 69 0
= 857 1
= 0 1
* 5 0
* 17 0
= 861 70
= 1 860
mul0 1
law 864
refl 853
law 866
subst 863 853 0 865 867
refl 860
law 869
subst 862 0 853 868 870
= 1 861
mul0 5
law 873
subst 872 860 0 874 870
subst 859 860 854 871 875
mul0 59
law 877
subst 858 0 854 876 878
mp 855 856 879
* 88 17
* 881 6
= 882 1
+ 82 69
* 881 5
+ 885 881
= 886 1
+ 83 69
* 88 69
+ 889 881
= 890 1
+ 59 5
* 17 892
+ 69 17
* 88 894
* 88 1
= 895 896
* 17 6
= 1 898
mulS 5 1
law 900
refl 847
law 902
subst 899 847 892 901 903
refl 893
law 905
subst 897 892 847 904 906
= 1 895
+ 69 1
* 88 909
+ 889 896
= 910 911
* 167 8
* 167 5
* 167 1
+ 914 915
= 913 916
all 917
spec 74 17 208
spec 918 59 919
spec 912 5 920
subst 908 893 888 921 906
subst 891 893 848 907 922
+ 1 881
= 886 924
refl 884
law 926
subst 925 82 83 208 927
subst 887 888 848 923 928
mulS 69 1
law 930
subst 883 884 848 929 931
intro 932
gen 933
mp 851 880 934
gen 935
gen 936
mp 87 845 937
intro 938
* 166 5
= 940 1
* 1 18
* 5 166
= 943 1
* 1 17
+ 945 64
* 5 88
* 5 17
+ 947 948
= 949 1
+ 70 64
* 88 5
+ 952 948
+ 952 1
= 953 954
spec 66 1 208
spec 65 5 956
refl 951
law 958
subst 955 64 59 957 959
+ 1 948
= 949 961
spec 65 17 956
refl 946
law 964
subst 962 945 70 963 965
subst 950 951 77 960 966
* 5 89
+ 947 59
= 968 969
spec 74 1 208
spec 73 17 971
spec 970 5 972
subst 944 946 77 967 973
* 166 1
* 1 166
= 975 976
spec 66 18 208
spec 977 1 978
subst 941 942 77 974 979
gen 980
gen 981
gen 982
mp 81 939 983
intro 984
* 17 633
* 17 116
+ 69 987
= 986 988
imp 72 989
all 990
* 5 483
+ 59 860
= 992 993
ind 72
* 17 485
= 996 1
= 69 1
+ 59 0
+ 69 0
= 1000 909
refl 999
law 1002
subst 1001 0 860 875 1003
= 1 1000
add0 59
law 1006
subst 1005 999 59 1007 1003
subst 998 999 993 1004 1008
= 996 70
refl 992
law 1011
subst 1010 483 1 489 1012
subst 997 59 993 1009 1013
mp 994 995 1014
* 88 647
= 1016 1
* 17 9
s 18
* 88 1019
= 1020 1
+ 68 17
* 88 18
+ 1023 88
= 1024 1
+ 71 17
+ 881 952
+ 1027 88
= 1028 1
+ 70 17
+ 69 1030
+ 952 88
+ 881 1032
+ 881 1
= 1033 1034
* 88 6
= 1 1036
mulS 17 1
law 1038
refl 987
law 1040
subst 1037 987 1030 1039 1041
refl 1031
law 1043
subst 1035 1030 987 1042 1044
+ 1027 1
+ 881 954
= 1046 1047
* 167 88
+ 1049 5
+ 1050 1
+ 1049 8
= 1051 1052
all 1053
spec 23 69 208
spec 1054 70 1055
spec 1048 17 1056
subst 1029 1031 988 1045 1057
= 1024 249
refl 1022
law 1060
subst 1059 68 71 208 1061
subst 1025 1026 988 1058 1062
mulS 17 8
law 1064
subst 1021 1022 988 1063 1065
= 1016 896
addS 5 1
law 1068
refl 986
law 1070
subst 1067 633 9 1069 1071
subst 1017 1018 988 1066 1072
intro 1073
gen 1074
mp 991 1015 1075
gen 1076
gen 1077
mp 75 985 1078
intro 1079
* 116 5
= 847 1081
imp 65 1082
all 1083
= 853 48
ind 65
= 860 1
* 0 5
= 1 1088
spec 49 1 208
refl 48
law 1091
subst 1089 48 0 1090 1092
subst 1087 0 48 1093 865
mp 1085 1086 1094
= 898 1
= 894 1
+ 64 5
* 6 17
= 1 1099
spec 62 1 208
spec 61 5 1101
refl 1081
law 1103
subst 1100 1081 1098 1102 1104
= 894 42
refl 892
law 1107
subst 1106 59 64 208 1108
subst 1097 1098 1081 1105 1109
subst 1096 892 1081 1110 901
intro 1111
gen 1112
mp 1084 1095 1113
gen 1114
mp 67 1080 1115
intro 1116
* 6 116
+ 847 116
= 1118 1119
imp 61 1120
all 1121
* 116 0
+ 853 0
= 1123 1124
ind 61
* 6 0
= 1127 1
+ 860 0
= 1 1129
add0 853
law 1131
refl 1124
law 1133
subst 1130 1124 853 1132 1134
subst 859 853 1124 1135 868
mul0 116
law 1137
subst 1128 0 1124 1136 1138
mp 1125 1126 1139
* 125 6
= 1141 1
+ 58 6
* 125 5
+ 1144 125
= 1145 1
+ 60 6
+ 69 5
+ 1148 125
= 1149 1
+ 60 5
s 1151
+ 1148 17
s 1153
= 1154 1
+ 892 1
s 1156
+ 894 5
s 1158
= 1159 1
+ 892 116
+ 894 6
= 1162 635
refl 1161
law 1164
subst 1163 892 847 904 1165
= 1 1162
addS 892 1
law 1168
subst 1167 1161 1157 1169 1165
subst 1160 1161 1119 1166 1170
= 1154 116
+ 1148 1
+ 909 5
= 1173 1174
+ 881 5
+ 1176 1
+ 1034 5
= 1177 1178
all 1179
spec 29 59 208
spec 1180 1 1181
spec 1175 5 1182
refl 1152
law 1184
subst 1172 1151 1156 1183 1185
subst 1155 1157 1119 1171 1186
addS 60 5
law 1188
subst 1150 1152 1119 1187 1189
= 1145 639
refl 1143
law 1192
subst 1191 58 60 208 1193
subst 1146 1147 1119 1190 1194
mulS 6 1
law 1196
subst 1142 1143 1119 1195 1197
intro 1198
gen 1199
mp 1122 1140 1200
gen 1201
mp 63 1117 1202
intro 1203
* 51 116
= 1205 116
imp 56 1206
all 1207
* 51 0
= 1209 0
ind 56
mul0 51
law 1212
mp 1210 1211 1213
* 51 6
= 1215 1
+ 55 51
* 51 5
+ 1218 51
= 1219 1
+ 55 0
s 1221
+ 1218 0
s 1223
= 1224 1
s 55
s 1218
= 1227 116
refl 1226
law 1229
subst 1228 55 1 208 1230
= 1224 116
add0 55
law 1233
refl 1222
law 1235
subst 1232 1221 55 1234 1236
subst 1225 1226 116 1231 1237
addS 55 0
law 1239
subst 1220 1222 116 1238 1240
mulS 51 1
law 1242
subst 1216 1217 116 1241 1243
intro 1244
gen 1245
mp 1208 1214 1246
mp 57 1204 1247
intro 1248
* 5 51
= 1250 1
+ 853 1
+ 860 5
= 1253 1
spec 3 1 208
= 1253 13
refl 1252
law 1257
subst 1256 853 0 865 1258
subst 1254 2 1 1255 1259
mulS 1 0
law 1261
subst 1251 1252 1 1260 1262
gen 1263
mp 54 1249 1264
intro 1265
* 0 116
= 1267 0
imp 49 1268
all 1269
* 0 0
= 1271 0
ind 49
mul0 0
law 1274
mp 1272 1273 1275
* 0 6
= 1277 1
+ 48 0
+ 1088 0
= 1280 1
add0 48
law 1282
subst 1281 48 0 208 1283
mulS 0 1
law 1285
subst 1278 1279 0 1284 1286
intro 1287
gen 1288
mp 1270 1276 1289
mp 50 1266 1290
intro 1291
= 89 25
imp 1293 314
= 175 8
= 167 5
imp 1295 1296
all 1297
spec 40 17 208
spec 1298 5 1299
spec 1294 1 1300
+ 5 88
= 1302 1
spec 14 5 478
subst 1303 13 8 1304 208
= 89 249
spec 15 17 208
spec 1306 1 1307
subst 270 42 8 1305 1308
mp 36 1301 1309
intro 1310
gen 1311
gen 1312
gen 1313
mp 47 1292 1314
intro 1315
+ 17 116
= 1317 633
imp 1318 37
imp 38 1319
all 1320
= 485 483
imp 1322 123
ind 38
= 567 1
subst 1325 483 1 489 208
subst 178 485 1 1326 656
intro 1327
mp 1323 1324 1328
s 25
= 1330 9
inj 25 8
law 1332
s 143
= 1334 1
+ 88 6
= 1336 1
subst 1337 633 9 1069 208
= 1 1336
addS 17 1
law 1340
refl 1317
law 1342
subst 1339 1317 1330 1341 1343
subst 1335 1317 9 1338 1344
mp 1331 1333 1345
mp 36 208 1346
intro 1347
intro 1348
gen 1349
mp 1321 1329 1350
gen 1351
gen 1352
mp 41 1316 1353
intro 1354
+ 88 18
= 1356 1
+ 166 5
= 1358 1
+ 798 1
+ 17 88
+ 1361 1
+ 17 89
= 1362 1363
spec 784 17 785
spec 1364 1 1365
= 1358 13
spec 1306 5 1307
refl 19
law 1369
subst 1367 18 798 1368 1370
subst 1359 1360 31 1366 1371
= 1 1358
+ 166 1
+ 88 25
= 1374 1375
= 758 740
all 1377
spec 23 17 208
spec 1378 5 1379
spec 1376 1 1380
subst 1373 19 20 1381 1370
subst 1357 19 31 1372 1382
gen 1383
gen 1384
gen 1385
mp 35 1355 1386
intro 1387
+ 17 13
+ 143 17
= 1 1390
spec 1378 1 1379
spec 783 5 1392
refl 26
law 1394
subst 1391 26 1389 1393 1395
= 1356 89
refl 20
law 1398
subst 1397 8 13 667 1399
subst 1357 1389 26 1396 1400
subst 1359 20 26 1401 1381
gen 1402
gen 1403
gen 1404
mp 30 1388 1405
intro 1406
+ 18 116
+ 17 633
= 1408 1409
imp 21 1410
all 1411
+ 8 0
+ 5 483
= 1413 1414
ind 21
+ 18 0
= 1417 1
= 1 485
refl 483
law 1420
subst 1419 483 1 489 1421
refl 8
law 1423
subst 248 1 483 1422 1424
add0 8
law 1426
subst 1418 8 1414 1425 1427
mp 1415 1416 1428
+ 166 6
= 1430 1
s 19
s 1358
= 1433 1
s 20
s 1356
= 1436 1
+ 17 9
+ 88 1019
= 1439 89
= 1 647
subst 1441 633 9 1069 715
refl 1438
law 1443
subst 1440 9 633 1442 1444
= 1 1439
addS 17 8
law 1447
subst 1446 1438 1435 1448 1444
subst 1437 1438 1409 1445 1449
= 1433 116
refl 1432
law 1452
subst 1451 19 20 208 1453
subst 1434 1435 1409 1450 1454
addS 18 1
law 1456
subst 1431 1432 1409 1455 1457
intro 1458
gen 1459
mp 1412 1429 1460
gen 1461
gen 1462
mp 24 1407 1463
intro 1464
+ 116 5
= 633 1466
imp 14 1467
all 1468
= 483 2
ind 14
= 485 1
+ 0 5
= 1 1473
refl 2
law 1475
subst 1474 2 1 1255 1476
subst 1472 1 2 1477 489
mp 1470 1471 1478
= 1019 1
s 13
+ 6 17
= 1 1482
spec 11 1 208
spec 10 5 1484
refl 1466
law 1486
subst 1483 1466 1481 1485 1487
= 1019 116
refl 9
law 1490
subst 1489 8 13 208 1491
subst 1480 1481 1466 1488 1492
subst 648 9 1466 1493 1069
intro 1494
gen 1495
mp 1469 1479 1496
gen 1497
mp 16 1465 1498
intro 1499
+ 6 116
s 633
= 1501 1502
imp 10 1503
all 1504
+ 116 0
= 1506 484
ind 10
+ 6 0
= 1509 1
subst 597 1 483 1422 622
add0 116
law 1512
subst 1510 116 484 1511 1513
mp 1507 1508 1514
+ 125 6
= 1516 1
s 7
s 649
= 1519 1
s 9
s 1019
= 1522 116
refl 1521
law 1524
subst 1523 9 633 1442 1525
= 1519 116
refl 1518
law 1528
subst 1527 7 9 208 1529
subst 1520 1521 1502 1526 1530
addS 6 1
law 1532
subst 1517 1518 1502 1531 1533
intro 1534
gen 1535
mp 1505 1515 1536
gen 1537
mp 12 1500 1538
intro 1539
+ 0 116
= 1541 116
imp 3 1542
all 1543
+ 0 0
= 1545 0
ind 3
add0 0
law 1548
mp 1546 1547 1549
+ 0 6
= 1551 1
s 2
s 1473
= 1554 116
refl 1553
law 1556
subst 1555 2 1 208 1557
addS 0 1
law 1559
subst 1552 1553 116 1558 1560
intro 1561
gen 1562
mp 1544 1550 1563
mp 4 1540 1564"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (((((n1 + n3) = n0) → False) → ((n0 + n3) = n1)) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (((((n1 + n3) = n0) → False) → ((n0 + n3) = n1)) → (n2 = n3))))))) :=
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
