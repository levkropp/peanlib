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
  peanis_table% "v n3
v n2
+ 0 1
v n1
v n0
+ 3 4
= 2 5
v n5
+ 7 3
= 8 0
bot
imp 9 10
+ 0 3
= 12 7
imp 11 13
+ 1 4
v n4
= 15 16
imp 17 10
+ 16 4
= 19 1
imp 18 20
= 3 4
imp 21 22
imp 14 23
all 24
all 25
imp 6 26
all 27
all 28
all 29
all 30"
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
= 25 111
imp 112 46
+ 111 1
= 114 17
imp 113 115
= 18 111
imp 117 46
+ 111 5
= 119 17
imp 118 120
+ 43 17
v n5
= 122 123
imp 124 46
+ 123 17
= 126 43
imp 125 127
= 44 123
imp 129 46
+ 123 1
= 131 43
imp 130 132
= 17 1
imp 133 134
imp 128 135
v n6
= 119 137
imp 138 46
+ 137 5
= 140 111
imp 139 141
= 114 137
imp 143 46
+ 137 1
= 145 111
imp 144 146
imp 147 78
imp 142 148
all 149
+ 123 5
= 151 17
imp 152 46
= 18 123
imp 153 154
= 131 17
imp 156 46
= 25 123
imp 157 158
imp 159 78
imp 155 160
all 161
all 162
hyp
spec 109 17 164
spec 163 111 165
spec 150 5 166
spec 136 1 167
= 151 43
imp 169 46
+ 43 119
= 171 122
+ 1 126
+ 1 43
= 173 174
imp 175 127
+ 137 43
+ 1 177
= 178 13
= 177 5
imp 179 180
all 181
spec 41 119 164
spec 182 17 183
spec 176 43 184
+ 111 126
= 186 1
+ 98 111
+ 111 17
+ 189 123
= 190 1
+ 123 111
+ 1 123
= 190 193
mp 170 164 164
refl 188
law 196
subst 194 98 123 195 197
subst 191 192 122 164 198
+ 43 111
+ 5 200
= 1 190
+ 5 43
+ 203 111
+ 17 111
+ 205 1
+ 17 114
= 206 207
+ 98 1
+ 43 8
= 209 210
all 211
spec 23 5 164
spec 212 43 213
spec 208 111 214
+ 1 111
= 114 216
spec 15 43 164
spec 217 5 218
subst 194 98 203 219 197
subst 191 204 201 215 220
subst 202 188 201 221 197
+ 5 111
+ 43 223
+ 111 25
= 225 207
+ 123 8
+ 5 131
= 227 228
all 229
spec 29 43 164
spec 230 5 231
spec 226 111 232
= 186 114
= 131 193
spec 15 111 164
spec 235 5 236
refl 171
law 238
subst 234 119 223 237 239
subst 187 224 201 233 240
subst 187 201 188 222 241
subst 187 188 122 199 242
mp 172 185 243
intro 244
mp 121 164 245
intro 246
+ 123 18
= 248 192
+ 1 122
= 250 193
imp 251 124
+ 111 43
+ 1 253
= 254 13
= 253 5
imp 255 256
all 257
spec 41 18 164
spec 258 111 259
spec 252 123 260
+ 137 122
= 262 1
+ 151 17
+ 137 17
+ 265 43
= 266 1
+ 137 123
= 1 268
refl 192
law 270
subst 269 192 122 164 271
= 266 174
refl 264
law 274
subst 273 151 43 164 275
subst 267 122 192 272 276
+ 17 123
+ 5 278
= 1 266
+ 5 123
+ 281 17
+ 17 137
+ 283 43
= 284 1
+ 5 126
+ 17 177
= 287 25
+ 1 137
= 145 289
spec 15 123 164
spec 290 17 291
refl 286
law 293
subst 288 126 278 292 294
+ 283 1
+ 17 145
= 296 297
spec 212 123 213
spec 298 17 299
subst 285 286 279 295 300
spec 290 5 291
subst 273 151 281 302 275
subst 267 282 279 301 303
subst 280 264 279 304 275
+ 5 17
+ 123 306
+ 17 43
+ 137 308
= 309 1
+ 137 25
= 311 297
v n7
+ 313 8
+ 313 1
+ 5 315
= 314 316
all 317
spec 29 123 164
spec 318 5 319
spec 312 17 320
subst 310 286 279 295 321
= 262 145
= 44 174
spec 15 17 164
spec 324 5 325
refl 248
law 327
subst 323 18 306 326 328
subst 263 307 279 322 329
subst 263 279 264 305 330
subst 263 264 192 277 331
mp 249 261 332
mp 117 164 333
intro 334
dne 335
intro 336
mp 121 164 337
intro 338
mp 170 247 339
intro 340
dne 341
mp 121 168 342
mp 116 343 164
intro 344
intro 345
gen 346
gen 347
intro 348
gen 349
gen 350
gen 351
gen 352
intro 353
= 18 25
= 174 13
= 43 5
imp 356 357
all 358
spec 41 5 164
spec 359 1 360
spec 39 17 361
= 122 1
= 1 98
refl 25
law 365
subst 364 25 43 164 366
subst 363 43 25 367 164
mp 355 362 368
intro 369
mp 47 164 164
mp 103 370 371
mp 78 164 372
intro 373
= 17 43
= 98 1
= 119 1
subst 377 17 43 164 164
= 98 13
subst 379 17 43 164 366
subst 376 44 43 378 380
mp 103 370 381
intro 382
= 114 43
imp 384 46
all 385
imp 386 46
= 44 111
imp 388 46
all 389
imp 390 46
= 114 5
imp 392 46
all 393
imp 394 46
= 8 111
imp 396 46
all 397
imp 398 46
= 43 1
imp 399 400
imp 395 401
spec 96 17 164
spec 402 43 403
spec 389 5 164
mp 101 405 164
intro 406
mp 391 404 407
spec 385 1 164
mp 45 409 164
intro 410
mp 387 408 411
mp 375 383 412
mp 78 164 413
intro 414
mp 47 374 415
intro 416
dne 417
intro 418
mp 100 164 164
mp 101 419 420
mp 78 164 421
intro 422
= 43 17
= 98 44
spec 39 43 361
= 189 1
= 1 119
refl 44
law 429
subst 428 44 17 164 430
subst 427 17 44 431 164
mp 425 426 432
intro 433
subst 376 43 17 164 164
= 119 13
subst 436 43 17 164 430
subst 377 25 17 435 437
mp 45 434 438
intro 439
= 131 5
imp 441 46
all 442
imp 443 46
= 8 123
imp 445 46
all 446
imp 447 46
= 111 1
imp 448 449
imp 444 450
spec 96 43 164
spec 451 17 452
spec 385 5 164
mp 99 454 164
intro 455
mp 387 453 456
spec 389 1 164
mp 103 458 164
intro 459
mp 391 457 460
mp 424 440 461
intro 462
mp 103 463 371
mp 78 164 464
intro 465
mp 78 164 433
intro 467
mp 47 466 468
intro 469
dne 470
mp 78 164 471
intro 472
mp 100 423 473
intro 474
dne 475
intro 476
intro 477
gen 478
gen 479
gen 480
gen 481
mp 110 354 482
intro 483
= 81 17
imp 485 46
all 486
imp 487 46
spec 67 5 164
s 43
+ 490 1
= 491 17
imp 492 46
all 493
imp 494 46
= 491 5
imp 496 46
all 497
imp 498 46
imp 53 499
imp 495 500
s 111
+ 502 1
= 503 17
imp 504 46
all 505
imp 506 46
= 503 5
imp 508 46
all 509
imp 510 46
imp 53 511
imp 507 512
all 513
spec 61 6 164
spec 514 1 515
spec 501 5 516
imp 134 46
imp 518 499
imp 57 519
spec 88 5 164
spec 520 1 521
mp 53 522 164
mp 79 523 164
mp 85 517 524
mp 93 525 164
mp 488 489 526
intro 527
dne 528
intro 529
intro 530
gen 531
gen 532
mp 97 484 533
intro 534
spec 76 1 164
mp 70 536 164
= 503 43
imp 538 46
all 539
imp 540 46
spec 539 1 164
+ 502 5
= 543 1
= 1 43
= 1 189
refl 98
law 547
subst 546 98 17 164 548
refl 17
law 550
subst 545 17 98 549 551
= 543 114
= 1 17
refl 5
law 555
subst 554 5 71 164 556
s 0
+ 558 174
+ 43 71
+ 111 6
= 1 561
= 561 1
+ 558 1
+ 43 564
+ 558 5
+ 111 566
= 567 1
+ 558 44
+ 558 119
= 570 564
spec 217 1 218
refl 569
law 573
subst 571 44 174 572 574
+ 111 564
+ 558 114
= 576 577
spec 230 558 231
spec 578 1 579
subst 568 569 559 575 580
= 561 114
= 6 1
+ 1 558
spec 15 1 164
spec 14 558 585
+ 5 558
= 1 587
= 587 1
+ 1 0
s 590
+ 5 0
s 592
= 593 71
add0 1
law 595
refl 591
law 597
subst 594 590 1 596 598
addS 1 0
law 600
subst 589 591 71 599 601
refl 584
law 603
subst 588 584 71 602 604
subst 583 584 564 586 605
refl 560
law 607
subst 582 71 564 606 608
subst 563 565 559 581 609
subst 562 560 559 610 608
+ 558 43
+ 612 1
+ 558 111
+ 614 5
= 615 1
+ 614 1
= 617 577
+ 566 1
+ 558 8
= 619 620
all 621
spec 23 558 164
spec 622 43 623
spec 618 1 624
subst 616 569 559 575 625
= 543 13
= 502 1
+ 43 558
spec 217 558 218
+ 111 558
= 1 631
= 631 1
+ 43 0
s 634
+ 111 0
s 636
= 637 71
add0 43
law 639
refl 635
law 641
subst 638 634 43 640 642
addS 43 0
law 644
subst 633 635 490 643 645
refl 629
law 647
subst 632 629 490 646 648
subst 628 629 612 630 649
refl 491
law 651
subst 627 490 612 650 652
subst 544 613 559 626 653
subst 544 559 560 611 654
subst 553 71 5 557 655
subst 544 98 17 552 656
mp 492 542 657
intro 658
mp 541 164 659
intro 660
gen 661
mp 74 537 662
intro 663
dne 664
mp 495 164 665
intro 666
= 43 44
= 1 5
refl 1
law 670
subst 669 1 0 164 671
= 1 634
+ 17 0
add0 17
law 675
refl 674
law 677
subst 673 674 17 676 678
subst 668 0 1 672 679
subst 400 25 5 164 680
mp 32 164 681
intro 682
dne 683
mp 495 164 684
intro 685
mp 70 667 686
intro 687
dne 688
mp 495 164 689
intro 690
gen 691
mp 52 164 692
intro 693
dne 694
intro 695
intro 696
gen 697
gen 698
mp 89 535 699
intro 700
= 71 0
imp 702 46
= 6 71
imp 704 46
all 705
imp 706 46
imp 703 707
imp 76 708
all 709
= 0 0
imp 711 46
= 0 71
imp 713 46
all 714
imp 715 46
imp 712 716
ind 76
refl 0
law 719
mp 711 164 720
intro 721
dne 722
intro 723
mp 717 718 724
= 71 71
spec 705 1 164
refl 71
law 728
mp 726 727 729
intro 730
intro 731
intro 732
gen 733
mp 710 725 734
mp 77 701 735
intro 736
nz 1
law 738
+ 5 71
= 740 592
+ 1 6
= 742 590
= 6 0
imp 743 744
+ 1 80
= 746 13
= 80 5
imp 747 748
all 749
spec 41 71 164
spec 750 0 751
spec 745 5 752
+ 17 6
= 754 1
+ 80 5
= 756 1
= 1 674
add0 5
law 759
refl 592
law 761
subst 758 592 5 760 762
subst 757 5 592 763 164
+ 558 13
= 1 756
+ 558 17
+ 767 5
= 768 1
+ 558 18
= 770 564
= 25 37
spec 15 5 164
spec 772 1 773
refl 620
law 775
subst 771 8 13 774 776
+ 767 1
+ 558 25
= 778 779
spec 622 5 623
spec 780 1 781
subst 769 620 765 777 782
= 756 13
= 80 1
spec 772 558 773
+ 17 558
= 1 787
= 787 1
s 674
= 790 71
refl 593
law 792
subst 791 592 5 760 793
addS 5 0
law 795
subst 789 593 6 794 796
refl 587
law 798
subst 788 587 6 797 799
subst 785 587 566 786 800
refl 7
law 802
subst 784 6 566 801 803
subst 757 619 765 783 804
subst 766 7 765 805 803
+ 5 564
+ 17 566
= 808 1
+ 17 564
= 810 779
+ 5 44
= 210 812
all 813
spec 29 5 164
spec 814 558 815
spec 811 1 816
subst 809 620 765 777 817
= 754 25
refl 740
law 820
subst 819 71 564 606 821
subst 755 807 765 818 822
subst 755 765 7 806 823
subst 755 7 592 764 824
mp 741 753 825
mp 702 739 826
mp 46 164 827
intro 828
gen 829
mp 65 164 830
intro 831
dne 832
intro 833
gen 834
mp 68 737 835
intro 836
imp 115 46
all 838
imp 839 46
imp 132 46
all 841
imp 842 46
+ 111 8
= 844 17
spec 841 8 164
= 248 1
subst 545 17 44 431 551
= 248 13
= 1 111
= 1 126
refl 119
law 852
subst 851 119 43 164 853
refl 43
law 855
subst 850 43 119 854 856
+ 1 223
+ 119 1
+ 126 5
= 1 860
= 860 1
+ 223 1
+ 278 5
= 864 1
+ 5 216
spec 814 1 815
spec 27 111 867
+ 5 114
+ 17 151
= 870 25
spec 235 1 236
refl 869
law 873
subst 871 114 216 872 874
+ 278 1
+ 17 131
= 876 877
spec 212 111 213
spec 878 1 879
subst 865 869 866 875 880
subst 865 866 858 868 881
= 860 13
refl 859
law 884
subst 883 119 223 237 885
subst 862 863 858 882 886
subst 861 859 858 887 885
+ 111 13
= 307 1
+ 1 119
= 286 8
refl 891
law 893
subst 892 119 223 237 894
+ 137 8
+ 5 145
= 896 897
all 898
spec 29 111 164
spec 899 1 900
spec 229 5 901
subst 890 891 858 895 902
= 248 131
refl 844
law 905
subst 904 8 13 774 906
subst 847 889 858 903 907
subst 847 858 859 888 908
subst 849 119 43 857 909
subst 847 44 17 848 910
mp 845 846 911
intro 912
mp 843 164 913
intro 914
gen 915
mp 48 164 916
intro 917
dne 918
mp 840 164 919
intro 920
gen 921
mp 48 164 922
intro 923
dne 924
intro 925
intro 926
gen 927
gen 928
gen 929
mp 62 837 930
intro 931
= 44 25
imp 933 424
= 114 8
= 111 5
imp 935 936
all 937
spec 35 17 164
spec 938 5 939
spec 934 1 940
= 203 1
spec 14 5 585
subst 942 13 8 943 164
spec 324 1 325
subst 376 37 8 944 945
mp 31 941 946
intro 947
gen 948
gen 949
gen 950
mp 42 932 951
intro 952
+ 17 71
= 954 740
imp 955 32
imp 33 956
all 957
= 592 590
imp 959 78
ind 33
= 674 1
subst 962 590 1 596 164
subst 134 592 1 963 763
intro 964
mp 960 961 965
s 25
= 967 9
inj 25 8
law 969
s 98
= 971 1
+ 43 6
= 973 1
addS 5 1
law 975
subst 974 740 9 976 164
= 1 973
addS 17 1
law 979
refl 954
law 981
subst 978 954 967 980 982
subst 972 954 9 977 983
mp 968 970 984
mp 31 164 985
intro 986
intro 987
gen 988
mp 958 966 989
gen 990
gen 991
mp 36 953 992
intro 993
+ 43 18
= 995 1
+ 122 5
= 997 1
+ 306 1
+ 308 1
+ 17 44
= 1000 1001
spec 212 17 213
spec 1002 1 1003
= 997 13
refl 19
law 1006
subst 1005 18 306 326 1007
subst 998 999 26 1004 1008
= 1 997
+ 122 1
+ 43 25
= 1011 1012
= 859 844
all 1014
spec 23 17 164
spec 1015 5 1016
spec 1013 1 1017
subst 1010 19 20 1018 1007
subst 996 19 26 1009 1019
gen 1020
gen 1021
gen 1022
mp 30 994 1023
intro 1024
+ 18 71
+ 17 740
= 1026 1027
imp 21 1028
all 1029
+ 8 0
+ 5 590
= 1031 1032
ind 21
+ 18 0
= 1035 1
= 1 592
refl 590
law 1038
subst 1037 590 1 596 1039
refl 8
law 1041
subst 355 1 590 1040 1042
add0 8
law 1044
subst 1036 8 1032 1043 1045
mp 1033 1034 1046
+ 122 6
= 1048 1
s 19
s 997
= 1051 1
s 20
s 995
= 1054 1
+ 17 9
s 18
+ 43 1057
= 1058 44
= 1 754
subst 1060 740 9 976 821
refl 1056
law 1062
subst 1059 9 740 1061 1063
= 1 1058
addS 17 8
law 1066
subst 1065 1056 1053 1067 1063
subst 1055 1056 1027 1064 1068
= 1051 71
refl 1050
law 1071
subst 1070 19 20 164 1072
subst 1052 1053 1027 1069 1073
addS 18 1
law 1075
subst 1049 1050 1027 1074 1076
intro 1077
gen 1078
mp 1030 1047 1079
gen 1080
gen 1081
mp 24 1025 1082
intro 1083
+ 71 5
= 740 1085
imp 14 1086
all 1087
= 590 2
ind 14
= 592 1
+ 0 5
= 1 1092
spec 3 1 164
refl 2
law 1095
subst 1093 2 1 1094 1096
subst 1091 1 2 1097 596
mp 1089 1090 1098
= 1057 1
s 13
+ 6 17
= 1 1102
spec 11 1 164
spec 10 5 1104
refl 1085
law 1106
subst 1103 1085 1101 1105 1107
= 1057 71
refl 9
law 1110
subst 1109 8 13 164 1111
subst 1100 1101 1085 1108 1112
subst 755 9 1085 1113 976
intro 1114
gen 1115
mp 1088 1099 1116
gen 1117
mp 16 1084 1118
intro 1119
+ 6 71
s 740
= 1121 1122
imp 10 1123
all 1124
+ 71 0
= 1126 591
ind 10
+ 6 0
= 1129 1
subst 704 1 590 1040 729
add0 71
law 1132
subst 1130 71 591 1131 1133
mp 1127 1128 1134
+ 80 6
= 1136 1
s 7
s 756
= 1139 1
s 9
s 1057
= 1142 71
refl 1141
law 1144
subst 1143 9 740 1061 1145
= 1139 71
refl 1138
law 1148
subst 1147 7 9 164 1149
subst 1140 1141 1122 1146 1150
addS 6 1
law 1152
subst 1137 1138 1122 1151 1153
intro 1154
gen 1155
mp 1125 1135 1156
gen 1157
mp 12 1120 1158
intro 1159
+ 0 71
= 1161 71
imp 3 1162
all 1163
+ 0 0
= 1165 0
ind 3
add0 0
law 1168
mp 1166 1167 1169
+ 0 6
= 1171 1
s 2
s 1092
= 1174 71
refl 1173
law 1176
subst 1175 2 1 164 1177
addS 0 1
law 1179
subst 1172 1173 71 1178 1180
intro 1181
gen 1182
mp 1164 1170 1183
mp 4 1160 1184"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n1) = (n2 + n3)) → (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n4) = n2) → False) → ((n2 + n4) = n0)) → (((((n3 + n5) = n1) → False) → ((n1 + n5) = n3)) → (n4 = n5)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n1) = (n2 + n3)) → (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n4) = n2) → False) → ((n2 + n4) = n0)) → (((((n3 + n5) = n1) → False) → ((n1 + n5) = n3)) → (n4 = n5)))))))))) :=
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
