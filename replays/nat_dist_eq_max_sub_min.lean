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
  peanis_table% "v n5
v n3
+ 0 1
v n4
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
v n6
v n0
+ 10 11
= 12 0
imp 13 5
all 14
imp 15 5
v n2
= 17 3
imp 16 18
+ 0 11
= 20 10
imp 21 5
all 22
imp 23 5
= 17 0
imp 24 25
imp 26 5
imp 19 27
imp 28 5
v n1
= 30 0
imp 16 31
= 30 3
imp 24 33
imp 34 5
imp 32 35
imp 36 5
+ 17 11
= 38 1
imp 39 5
all 40
imp 41 5
+ 30 11
= 43 17
imp 42 44
+ 1 11
= 46 17
imp 47 5
all 48
imp 49 5
z
= 11 51
imp 50 52
imp 53 5
imp 45 54
imp 55 5
= 1 11
imp 56 57
imp 37 58
imp 29 59
imp 9 60
all 61
all 62
all 63
all 64
all 65
all 66"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
s 17
+ 113 1
= 114 6
imp 115 89
all 116
imp 117 89
imp 103 118
all 119
all 120
= 7 5
imp 122 89
all 123
imp 124 89
imp 125 89
all 126
= 1 0
imp 128 89
s 1
= 5 130
imp 131 89
all 132
imp 133 89
imp 129 134
all 135
imp 103 89
= 8 17
imp 138 89
all 139
imp 140 89
imp 137 141
all 142
all 143
= 5 1
imp 145 89
= 114 5
imp 147 89
all 148
imp 149 89
imp 146 150
imp 103 151
all 152
all 153
imp 141 145
imp 103 155
all 156
all 157
+ 94 5
= 159 17
imp 160 89
= 18 94
imp 161 162
= 25 94
imp 97 164
imp 165 145
imp 163 166
all 167
all 168
all 169
all 170
v n6
+ 172 1
v n5
= 173 174
imp 175 89
all 176
imp 177 89
imp 178 89
= 94 1
hyp
+ 174 1
= 182 172
imp 183 89
all 184
imp 185 89
v n4
+ 187 1
= 188 174
imp 186 189
imp 178 128
imp 191 89
imp 190 192
imp 193 89
= 182 187
imp 195 89
imp 196 189
+ 174 94
= 198 187
imp 199 89
+ 187 94
= 201 174
imp 200 202
+ 172 187
= 204 174
imp 205 89
+ 174 187
= 207 172
imp 206 208
imp 176 183
= 187 1
imp 210 211
imp 209 212
v n7
+ 214 5
= 215 172
imp 216 89
+ 172 5
= 218 214
imp 217 219
+ 214 1
= 221 172
imp 222 89
= 173 214
imp 223 224
imp 225 145
imp 220 226
all 227
v n8
+ 229 5
= 230 17
imp 231 89
= 18 229
imp 232 233
+ 229 1
= 235 17
imp 236 89
= 25 229
imp 237 238
imp 239 145
imp 234 240
all 241
all 242
spec 170 174 181
spec 243 187 244
spec 228 94 245
spec 213 1 246
mp 203 247 181
mp 190 181 181
intro 249
intro 250
mp 193 181 251
intro 252
dne 253
= 221 5
imp 255 89
all 256
imp 257 89
imp 258 89
= 8 214
imp 260 89
all 261
imp 262 89
imp 259 263
spec 143 174 181
spec 264 187 265
mp 179 266 181
mp 186 254 267
intro 268
mp 197 248 269
intro 270
= 13 172
imp 263 272
= 5 0
imp 258 274
imp 275 89
imp 273 276
imp 277 89
= 5 174
imp 178 279
= 5 187
imp 186 281
imp 282 89
imp 280 283
mp 282 181 181
intro 285
intro 286
mp 284 181 287
intro 288
dne 289
mp 186 290 267
= 18 1
imp 107 292
= 8 94
imp 294 89
all 295
imp 296 89
imp 297 274
imp 298 89
imp 293 299
imp 300 89
= 17 187
imp 178 302
= 17 174
imp 186 304
imp 305 89
imp 303 306
mp 305 181 181
intro 308
intro 309
mp 307 181 310
intro 311
dne 312
mp 186 313 267
subst 301 17 174 314 181
subst 278 5 187 291 315
mp 194 271 316
mp 180 181 317
intro 318
imp 178 195
imp 186 128
imp 321 89
imp 320 322
imp 323 89
mp 320 181 181
intro 325
intro 326
mp 323 181 327
intro 328
dne 329
mp 178 330 181
mp 195 181 331
intro 332
dne 333
intro 334
mp 197 248 335
intro 336
= 8 172
imp 338 89
all 339
imp 340 89
= 13 174
imp 341 342
= 173 5
imp 344 89
all 345
imp 346 89
imp 347 274
imp 348 89
imp 343 349
imp 350 89
mp 280 181 181
intro 352
intro 353
mp 284 181 354
intro 355
dne 356
mp 178 357 181
mp 303 181 181
intro 359
intro 360
mp 307 181 361
intro 362
dne 363
mp 178 364 181
subst 301 17 187 365 181
subst 351 5 174 358 366
mp 324 337 367
mp 180 181 368
intro 369
mp 179 319 370
intro 371
dne 372
intro 373
intro 374
intro 375
intro 376
gen 377
gen 378
gen 379
gen 380
gen 381
gen 382
intro 383
= 18 25
+ 1 94
= 386 13
= 94 5
imp 387 388
all 389
spec 46 5 181
spec 390 1 391
spec 44 17 392
+ 94 17
= 394 1
= 1 159
refl 25
law 397
subst 396 25 94 181 398
subst 395 94 25 399 181
mp 385 393 400
intro 401
mp 97 181 181
mp 164 402 403
mp 145 181 404
intro 405
= 17 94
= 159 1
+ 187 5
= 409 1
subst 410 17 94 181 181
= 159 13
subst 412 17 94 181 398
subst 408 95 94 411 413
mp 164 402 414
intro 415
= 188 94
imp 417 89
all 418
imp 419 89
= 95 187
imp 421 89
all 422
imp 423 89
= 188 5
imp 425 89
all 426
imp 427 89
= 8 187
imp 429 89
all 430
imp 431 89
imp 432 180
imp 428 433
spec 157 17 181
spec 434 94 435
spec 422 5 181
mp 162 437 181
intro 438
mp 424 436 439
spec 418 1 181
mp 96 441 181
intro 442
mp 420 440 443
mp 407 416 444
mp 145 181 445
intro 446
mp 97 406 447
intro 448
dne 449
intro 450
mp 161 181 181
mp 162 451 452
mp 145 181 453
intro 454
= 94 17
= 159 95
spec 44 94 392
+ 187 17
= 459 1
= 1 409
refl 95
law 462
subst 461 95 17 181 463
subst 460 17 95 464 181
mp 457 458 465
intro 466
subst 408 94 17 181 181
= 409 13
subst 469 94 17 181 463
subst 410 25 17 468 470
mp 96 467 471
intro 472
= 182 5
imp 474 89
all 475
imp 476 89
= 8 174
imp 478 89
all 479
imp 480 89
imp 481 211
imp 477 482
spec 157 94 181
spec 483 17 484
spec 418 5 181
mp 160 486 181
intro 487
mp 420 485 488
spec 422 1 181
mp 164 490 181
intro 491
mp 424 489 492
mp 456 473 493
intro 494
mp 164 495 403
mp 145 181 496
intro 497
mp 145 181 466
intro 499
mp 97 498 500
intro 501
dne 502
mp 145 181 503
intro 504
mp 161 455 505
intro 506
dne 507
intro 508
intro 509
gen 510
gen 511
gen 512
gen 513
mp 171 384 514
intro 515
= 114 17
imp 517 89
all 518
imp 519 89
spec 126 5 181
s 94
+ 522 1
= 523 17
imp 524 89
all 525
imp 526 89
= 523 5
imp 528 89
all 529
imp 530 89
imp 103 531
imp 527 532
s 187
+ 534 1
= 535 17
imp 536 89
all 537
imp 538 89
= 535 5
imp 540 89
all 541
imp 542 89
imp 103 543
imp 539 544
all 545
spec 111 6 181
spec 546 1 547
spec 533 5 548
= 17 1
imp 550 89
imp 551 531
imp 107 552
spec 153 5 181
spec 553 1 554
mp 103 555 181
mp 146 556 181
mp 150 549 557
mp 141 558 181
mp 520 521 559
intro 560
dne 561
intro 562
intro 563
gen 564
gen 565
mp 158 516 566
intro 567
spec 135 1 181
mp 129 569 181
= 535 94
imp 571 89
all 572
imp 573 89
spec 572 1 181
+ 534 5
= 576 1
= 1 94
= 1 459
refl 159
law 580
subst 579 159 17 181 581
refl 17
law 583
subst 578 17 159 582 584
= 576 188
= 1 17
refl 5
law 588
subst 587 5 130 181 589
+ 51 386
+ 94 130
+ 187 6
= 1 593
= 593 1
+ 51 1
+ 94 596
+ 51 5
+ 187 598
= 599 1
+ 51 95
+ 51 409
= 602 596
+ 1 187
= 188 604
spec 15 94 181
spec 605 1 606
refl 601
law 608
subst 603 95 386 607 609
+ 187 596
+ 51 188
= 611 612
+ 174 8
+ 5 182
= 614 615
all 616
spec 34 94 181
spec 617 51 618
spec 613 1 619
subst 600 601 591 610 620
= 593 188
= 6 1
+ 1 51
spec 15 1 181
spec 14 51 625
+ 5 51
= 1 627
= 627 1
+ 1 0
s 630
+ 5 0
s 632
= 633 130
add0 1
law 635
refl 631
law 637
subst 634 630 1 636 638
addS 1 0
law 640
subst 629 631 130 639 641
refl 624
law 643
subst 628 624 130 642 644
subst 623 624 596 626 645
refl 592
law 647
subst 622 130 596 646 648
subst 595 597 591 621 649
subst 594 592 591 650 648
+ 51 94
+ 652 1
+ 51 187
+ 654 5
= 655 1
+ 654 1
= 657 612
+ 598 1
+ 51 8
= 659 660
all 661
spec 23 51 181
spec 662 94 663
spec 658 1 664
subst 656 601 591 610 665
= 576 13
= 534 1
+ 94 51
spec 605 51 606
+ 187 51
= 1 671
= 671 1
+ 94 0
s 674
+ 187 0
s 676
= 677 130
add0 94
law 679
refl 675
law 681
subst 678 674 94 680 682
addS 94 0
law 684
subst 673 675 522 683 685
refl 669
law 687
subst 672 669 522 686 688
subst 668 669 652 670 689
refl 523
law 691
subst 667 522 652 690 692
subst 577 653 591 666 693
subst 577 591 592 651 694
subst 586 130 5 590 695
subst 577 159 17 585 696
mp 524 575 697
intro 698
mp 574 181 699
intro 700
gen 701
mp 133 570 702
intro 703
dne 704
mp 527 181 705
intro 706
= 94 95
= 1 5
refl 1
law 710
subst 709 1 0 181 711
= 1 674
+ 17 0
add0 17
law 715
refl 714
law 717
subst 713 714 17 716 718
subst 708 0 1 712 719
subst 180 25 5 181 720
mp 37 181 721
intro 722
dne 723
mp 527 181 724
intro 725
mp 129 707 726
intro 727
dne 728
mp 527 181 729
intro 730
gen 731
mp 102 181 732
intro 733
dne 734
intro 735
intro 736
gen 737
gen 738
mp 154 568 739
intro 740
imp 150 89
= 8 113
imp 743 89
all 744
imp 745 89
imp 742 746
all 747
imp 143 748
all 749
imp 92 89
= 8 0
imp 752 89
all 753
imp 754 89
imp 751 755
all 756
ind 143
spec 92 1 181
mp 92 181 759
intro 760
dne 761
intro 762
gen 763
mp 757 758 764
= 25 522
imp 766 89
all 767
imp 768 89
= 8 534
imp 770 89
all 771
imp 772 89
spec 120 1 181
spec 119 17 774
imp 107 89
imp 428 89
imp 777 432
spec 778 1 181
= 535 6
imp 780 89
all 781
imp 782 89
imp 428 783
spec 120 17 181
spec 784 1 785
mp 107 786 181
subst 543 130 5 590 787
mp 527 181 788
intro 789
mp 776 779 790
mp 297 775 791
subst 773 130 5 590 792
mp 769 181 793
intro 794
gen 795
mp 133 570 796
intro 797
dne 798
mp 746 181 799
intro 800
= 8 522
imp 802 89
all 803
imp 804 89
spec 92 6 181
subst 805 0 1 712 806
mp 746 181 807
intro 808
mp 129 801 809
intro 810
dne 811
intro 812
gen 813
intro 814
gen 815
mp 750 765 816
mp 144 741 817
intro 818
= 130 0
imp 820 89
= 6 130
imp 822 89
all 823
imp 824 89
imp 821 825
imp 135 826
all 827
= 0 0
imp 829 89
= 0 130
imp 831 89
all 832
imp 833 89
imp 830 834
ind 135
refl 0
law 837
mp 829 181 838
intro 839
dne 840
intro 841
mp 835 836 842
= 130 130
spec 823 1 181
refl 130
law 846
mp 844 845 847
intro 848
intro 849
intro 850
gen 851
mp 828 843 852
mp 136 819 853
intro 854
nz 1
law 856
+ 5 130
= 858 632
+ 1 6
= 860 630
= 6 0
imp 861 862
+ 1 113
= 864 13
= 113 5
imp 865 866
all 867
spec 46 130 181
spec 868 0 869
spec 863 5 870
+ 17 6
= 872 1
+ 113 5
= 874 1
= 1 714
add0 5
law 877
refl 632
law 879
subst 876 632 5 878 880
subst 875 5 632 881 181
+ 51 13
= 1 874
+ 51 17
+ 885 5
= 886 1
+ 51 18
= 888 596
= 25 42
spec 15 5 181
spec 890 1 891
refl 660
law 893
subst 889 8 13 892 894
+ 885 1
+ 51 25
= 896 897
spec 662 5 663
spec 898 1 899
subst 887 660 883 895 900
= 874 13
= 113 1
spec 890 51 891
+ 17 51
= 1 905
= 905 1
s 714
= 908 130
refl 633
law 910
subst 909 632 5 878 911
addS 5 0
law 913
subst 907 633 6 912 914
refl 627
law 916
subst 906 627 6 915 917
subst 903 627 598 904 918
refl 7
law 920
subst 902 6 598 919 921
subst 875 659 883 901 922
subst 884 7 883 923 921
+ 5 596
+ 17 598
= 926 1
+ 17 596
= 928 897
+ 94 8
+ 5 95
= 930 931
all 932
spec 34 5 181
spec 933 51 934
spec 929 1 935
subst 927 660 883 895 936
= 872 25
refl 858
law 939
subst 938 130 596 646 940
subst 873 925 883 937 941
subst 873 883 7 924 942
subst 873 7 632 882 943
mp 859 871 944
mp 820 857 945
mp 89 181 946
intro 947
gen 948
mp 124 181 949
intro 950
dne 951
intro 952
gen 953
mp 127 855 954
intro 955
= 523 113
imp 957 89
all 958
imp 959 89
spec 958 1 181
+ 522 5
= 962 130
subst 396 25 5 181 398
subst 587 5 25 964 589
= 962 1
+ 51 42
s 25
s 159
= 1 969
= 969 1
+ 42 51
+ 5 94
+ 973 51
= 974 1
+ 1 885
= 925 660
spec 34 1 181
spec 33 51 978
spec 977 17 979
+ 1 905
+ 5 669
= 982 8
= 95 386
spec 15 17 181
spec 984 51 985
refl 981
law 987
subst 983 905 885 986 988
+ 973 1
= 990 931
spec 23 1 181
spec 22 17 992
spec 991 51 993
subst 975 981 976 989 994
subst 975 976 967 980 995
s 42
= 1 974
+ 42 0
s 999
+ 973 0
s 1001
= 1002 130
add0 42
law 1004
refl 1000
law 1006
subst 1003 999 42 1005 1007
addS 42 0
law 1009
subst 975 1000 997 1008 1010
refl 972
law 1012
subst 998 972 997 1011 1013
= 969 130
spec 984 1 985
refl 968
law 1017
subst 1015 25 42 1016 1018
subst 971 997 972 1014 1019
subst 971 972 967 996 1020
subst 970 968 967 1021 1018
+ 652 5
= 1023 1
+ 51 159
= 1025 596
refl 897
law 1027
subst 1026 25 42 1016 1028
= 653 601
spec 662 17 663
spec 1030 1 1031
subst 1024 897 967 1029 1032
= 962 13
= 522 1
= 1 669
= 669 1
= 675 130
refl 908
law 1039
subst 1038 714 17 716 1040
addS 17 0
law 1042
subst 1037 908 113 1041 1043
refl 905
law 1045
subst 1036 905 113 1044 1046
subst 1035 905 885 986 1047
refl 114
law 1049
subst 1034 113 885 1048 1050
subst 966 896 967 1033 1051
subst 966 967 968 1022 1052
subst 963 25 5 965 1053
mp 115 961 1054
intro 1055
mp 960 181 1056
intro 1057
gen 1058
mp 102 181 1059
intro 1060
dne 1061
intro 1062
gen 1063
gen 1064
mp 121 956 1065
intro 1066
= 188 17
imp 1068 89
all 1069
imp 1070 89
= 182 94
imp 1072 89
all 1073
imp 1074 89
+ 187 8
= 1076 17
spec 1073 8 181
+ 174 18
= 1079 1
subst 578 17 95 464 584
= 1079 13
= 1 187
+ 174 17
= 1 1084
refl 409
law 1086
subst 1085 409 94 181 1087
refl 94
law 1089
subst 1083 94 409 1088 1090
+ 5 187
+ 1 1092
+ 409 1
+ 1084 5
= 1 1095
= 1095 1
+ 1092 1
+ 17 174
+ 1099 5
= 1100 1
+ 5 604
spec 933 1 934
spec 32 187 1103
+ 5 188
+ 174 5
+ 17 1106
= 1107 25
+ 1 174
= 182 1109
spec 15 187 181
spec 1110 1 1111
refl 1105
law 1113
subst 1108 188 604 1112 1114
+ 1099 1
+ 17 182
= 1116 1117
+ 159 1
= 1119 930
all 1120
spec 23 5 181
spec 1121 187 1122
spec 1118 1 1123
subst 1101 1105 1102 1115 1124
subst 1101 1102 1093 1104 1125
= 1095 13
spec 1110 5 1111
refl 1094
law 1129
subst 1127 409 1092 1128 1130
subst 1097 1098 1093 1126 1131
subst 1096 1094 1093 1132 1130
+ 187 13
+ 5 17
+ 174 1135
= 1136 1
+ 1 409
+ 5 1084
= 1139 8
refl 1138
law 1141
subst 1140 409 1092 1128 1142
+ 172 8
+ 5 173
= 1144 1145
all 1146
spec 34 187 181
spec 1147 1 1148
spec 616 5 1149
subst 1137 1138 1093 1143 1150
= 1079 182
refl 1076
law 1153
subst 1152 8 13 892 1154
subst 1080 1134 1093 1151 1155
subst 1080 1093 1094 1133 1156
subst 1082 409 94 1091 1157
subst 1080 95 17 1081 1158
mp 1077 1078 1159
intro 1160
mp 1075 181 1161
intro 1162
gen 1163
mp 98 181 1164
intro 1165
dne 1166
mp 1071 181 1167
intro 1168
gen 1169
mp 98 181 1170
intro 1171
dne 1172
intro 1173
intro 1174
gen 1175
gen 1176
gen 1177
mp 112 1067 1178
intro 1179
spec 90 1 181
spec 3 1 181
mp 3 1181 1182
intro 1183
gen 1184
mp 93 1180 1185
intro 1186
* 69 130
* 5 130
* 17 1189
= 1188 1190
imp 84 1191
all 1192
* 59 0
* 1 0
* 5 1195
= 1194 1196
ind 84
* 69 0
= 1199 1
= 0 1
* 5 0
* 17 0
= 1203 70
= 1 1202
mul0 1
law 1206
refl 1195
law 1208
subst 1205 1195 0 1207 1209
refl 1202
law 1211
subst 1204 0 1195 1210 1212
= 1 1203
mul0 5
law 1215
subst 1214 1202 0 1216 1212
subst 1201 1202 1196 1213 1217
mul0 59
law 1219
subst 1200 0 1196 1218 1220
mp 1197 1198 1221
* 94 17
* 1223 6
= 1224 1
+ 82 69
* 1223 5
+ 1227 1223
= 1228 1
+ 83 69
* 94 69
+ 1231 1223
= 1232 1
+ 59 5
* 17 1234
+ 69 17
* 94 1236
* 94 1
= 1237 1238
* 17 6
= 1 1240
mulS 5 1
law 1242
refl 1189
law 1244
subst 1241 1189 1234 1243 1245
refl 1235
law 1247
subst 1239 1234 1189 1246 1248
= 1 1237
+ 69 1
* 94 1251
+ 1231 1238
= 1252 1253
* 187 8
* 187 5
* 187 1
+ 1256 1257
= 1255 1258
all 1259
spec 74 17 181
spec 1260 59 1261
spec 1254 5 1262
subst 1250 1235 1230 1263 1248
subst 1233 1235 1190 1249 1264
+ 1 1223
= 1228 1266
refl 1226
law 1268
subst 1267 82 83 181 1269
subst 1229 1230 1190 1265 1270
mulS 69 1
law 1272
subst 1225 1226 1190 1271 1273
intro 1274
gen 1275
mp 1193 1222 1276
gen 1277
gen 1278
mp 87 1187 1279
intro 1280
* 394 5
= 1282 1
* 1 18
* 5 394
= 1285 1
* 1 17
+ 1287 64
* 5 94
* 5 17
+ 1289 1290
= 1291 1
+ 70 64
* 94 5
+ 1294 1290
+ 1294 1
= 1295 1296
spec 66 1 181
spec 65 5 1298
refl 1293
law 1300
subst 1297 64 59 1299 1301
+ 1 1290
= 1291 1303
spec 65 17 1298
refl 1288
law 1306
subst 1304 1287 70 1305 1307
subst 1292 1293 77 1302 1308
* 5 95
+ 1289 59
= 1310 1311
spec 74 1 181
spec 73 17 1313
spec 1312 5 1314
subst 1286 1288 77 1309 1315
* 394 1
* 1 394
= 1317 1318
spec 66 18 181
spec 1319 1 1320
subst 1283 1284 77 1316 1321
gen 1322
gen 1323
gen 1324
mp 81 1281 1325
intro 1326
* 17 858
* 17 130
+ 69 1329
= 1328 1330
imp 72 1331
all 1332
* 5 630
+ 59 1202
= 1334 1335
ind 72
* 17 632
= 1338 1
= 69 1
+ 59 0
+ 69 0
= 1342 1251
refl 1341
law 1344
subst 1343 0 1202 1217 1345
= 1 1342
add0 59
law 1348
subst 1347 1341 59 1349 1345
subst 1340 1341 1335 1346 1350
= 1338 70
refl 1334
law 1353
subst 1352 630 1 636 1354
subst 1339 59 1335 1351 1355
mp 1336 1337 1356
* 94 872
= 1358 1
* 17 9
s 18
* 94 1361
= 1362 1
+ 68 17
* 94 18
+ 1365 94
= 1366 1
+ 71 17
+ 1223 1294
+ 1369 94
= 1370 1
+ 70 17
+ 69 1372
+ 1294 94
+ 1223 1374
+ 1223 1
= 1375 1376
* 94 6
= 1 1378
mulS 17 1
law 1380
refl 1329
law 1382
subst 1379 1329 1372 1381 1383
refl 1373
law 1385
subst 1377 1372 1329 1384 1386
+ 1369 1
+ 1223 1296
= 1388 1389
* 187 94
+ 1391 5
+ 1392 1
+ 1391 8
= 1393 1394
all 1395
spec 23 69 181
spec 1396 70 1397
spec 1390 17 1398
subst 1371 1373 1330 1387 1399
= 1366 386
refl 1364
law 1402
subst 1401 68 71 181 1403
subst 1367 1368 1330 1400 1404
mulS 17 8
law 1406
subst 1363 1364 1330 1405 1407
= 1358 1238
addS 5 1
law 1410
refl 1328
law 1412
subst 1409 858 9 1411 1413
subst 1359 1360 1330 1408 1414
intro 1415
gen 1416
mp 1333 1357 1417
gen 1418
gen 1419
mp 75 1327 1420
intro 1421
* 130 5
= 1189 1423
imp 65 1424
all 1425
= 1195 48
ind 65
= 1202 1
* 0 5
= 1 1430
spec 49 1 181
refl 48
law 1433
subst 1431 48 0 1432 1434
subst 1429 0 48 1435 1207
mp 1427 1428 1436
= 1240 1
= 1236 1
+ 64 5
* 6 17
= 1 1441
spec 62 1 181
spec 61 5 1443
refl 1423
law 1445
subst 1442 1423 1440 1444 1446
= 1236 42
refl 1234
law 1449
subst 1448 59 64 181 1450
subst 1439 1440 1423 1447 1451
subst 1438 1234 1423 1452 1243
intro 1453
gen 1454
mp 1426 1437 1455
gen 1456
mp 67 1422 1457
intro 1458
* 6 130
+ 1189 130
= 1460 1461
imp 61 1462
all 1463
* 130 0
+ 1195 0
= 1465 1466
ind 61
* 6 0
= 1469 1
+ 1202 0
= 1 1471
add0 1195
law 1473
refl 1466
law 1475
subst 1472 1466 1195 1474 1476
subst 1201 1195 1466 1477 1210
mul0 130
law 1479
subst 1470 0 1466 1478 1480
mp 1467 1468 1481
* 113 6
= 1483 1
+ 58 6
* 113 5
+ 1486 113
= 1487 1
+ 60 6
+ 69 5
+ 1490 113
= 1491 1
+ 60 5
s 1493
+ 1490 17
s 1495
= 1496 1
+ 1234 1
s 1498
+ 1236 5
s 1500
= 1501 1
+ 1234 130
+ 1236 6
= 1504 860
refl 1503
law 1506
subst 1505 1234 1189 1246 1507
= 1 1504
addS 1234 1
law 1510
subst 1509 1503 1499 1511 1507
subst 1502 1503 1461 1508 1512
= 1496 130
+ 1490 1
+ 1251 5
= 1515 1516
+ 1223 5
+ 1518 1
+ 1376 5
= 1519 1520
all 1521
spec 29 59 181
spec 1522 1 1523
spec 1517 5 1524
refl 1494
law 1526
subst 1514 1493 1498 1525 1527
subst 1497 1499 1461 1513 1528
addS 60 5
law 1530
subst 1492 1494 1461 1529 1531
= 1487 864
refl 1485
law 1534
subst 1533 58 60 181 1535
subst 1488 1489 1461 1532 1536
mulS 6 1
law 1538
subst 1484 1485 1461 1537 1539
intro 1540
gen 1541
mp 1464 1482 1542
gen 1543
mp 63 1459 1544
intro 1545
* 51 130
= 1547 130
imp 56 1548
all 1549
* 51 0
= 1551 0
ind 56
mul0 51
law 1554
mp 1552 1553 1555
* 51 6
= 1557 1
+ 55 51
* 51 5
+ 1560 51
= 1561 1
+ 55 0
s 1563
+ 1560 0
s 1565
= 1566 1
s 55
s 1560
= 1569 130
refl 1568
law 1571
subst 1570 55 1 181 1572
= 1566 130
add0 55
law 1575
refl 1564
law 1577
subst 1574 1563 55 1576 1578
subst 1567 1568 130 1573 1579
addS 55 0
law 1581
subst 1562 1564 130 1580 1582
mulS 51 1
law 1584
subst 1558 1559 130 1583 1585
intro 1586
gen 1587
mp 1550 1556 1588
mp 57 1546 1589
intro 1590
* 5 51
= 1592 1
+ 1195 1
+ 1202 5
= 1595 1
= 1595 13
refl 1594
law 1598
subst 1597 1195 0 1207 1599
subst 1596 2 1 1182 1600
mulS 1 0
law 1602
subst 1593 1594 1 1601 1603
gen 1604
mp 54 1591 1605
intro 1606
* 0 130
= 1608 0
imp 49 1609
all 1610
* 0 0
= 1612 0
ind 49
mul0 0
law 1615
mp 1613 1614 1616
* 0 6
= 1618 1
+ 48 0
+ 1430 0
= 1621 1
add0 48
law 1623
subst 1622 48 0 181 1624
mulS 0 1
law 1626
subst 1619 1620 0 1625 1627
intro 1628
gen 1629
mp 1611 1617 1630
mp 50 1607 1631
intro 1632
= 95 25
imp 1634 456
= 188 8
= 187 5
imp 1636 1637
all 1638
spec 40 17 181
spec 1639 5 1640
spec 1635 1 1641
= 973 1
spec 14 5 625
subst 1643 13 8 1644 181
subst 408 42 8 1645 1016
mp 36 1642 1646
intro 1647
gen 1648
gen 1649
gen 1650
mp 47 1633 1651
intro 1652
+ 17 130
= 1654 858
imp 1655 37
imp 38 1656
all 1657
= 632 630
imp 1659 145
ind 38
= 714 1
subst 1662 630 1 636 181
subst 550 632 1 1663 881
intro 1664
mp 1660 1661 1665
= 968 9
inj 25 8
law 1668
+ 94 6
= 1670 1
subst 1671 858 9 1411 181
= 1 1670
addS 17 1
law 1674
refl 1654
law 1676
subst 1673 1654 968 1675 1677
subst 971 1654 9 1672 1678
mp 1667 1669 1679
mp 36 181 1680
intro 1681
intro 1682
gen 1683
mp 1658 1666 1684
gen 1685
gen 1686
mp 41 1653 1687
intro 1688
+ 94 18
= 1690 1
+ 394 5
= 1692 1
+ 1135 1
+ 17 94
+ 1695 1
+ 17 95
= 1696 1697
spec 1121 17 1122
spec 1698 1 1699
= 1692 13
spec 984 5 985
refl 19
law 1703
subst 1701 18 1135 1702 1704
subst 1693 1694 31 1700 1705
= 1 1692
+ 394 1
+ 94 25
= 1708 1709
= 1094 1076
all 1711
spec 23 17 181
spec 1712 5 1713
spec 1710 1 1714
subst 1707 19 20 1715 1704
subst 1691 19 31 1706 1716
gen 1717
gen 1718
gen 1719
mp 35 1689 1720
intro 1721
+ 17 13
+ 159 17
= 1 1724
spec 1712 1 1713
spec 1120 5 1726
refl 26
law 1728
subst 1725 26 1723 1727 1729
= 1690 95
refl 20
law 1732
subst 1731 8 13 892 1733
subst 1691 1723 26 1730 1734
subst 1693 20 26 1735 1715
gen 1736
gen 1737
gen 1738
mp 30 1722 1739
intro 1740
+ 18 130
+ 17 858
= 1742 1743
imp 21 1744
all 1745
+ 8 0
+ 5 630
= 1747 1748
ind 21
+ 18 0
= 1751 1
= 1 632
refl 630
law 1754
subst 1753 630 1 636 1755
refl 8
law 1757
subst 385 1 630 1756 1758
add0 8
law 1760
subst 1752 8 1748 1759 1761
mp 1749 1750 1762
+ 394 6
= 1764 1
s 19
s 1692
= 1767 1
s 20
s 1690
= 1770 1
+ 17 9
+ 94 1361
= 1773 95
= 1 872
subst 1775 858 9 1411 940
refl 1772
law 1777
subst 1774 9 858 1776 1778
= 1 1773
addS 17 8
law 1781
subst 1780 1772 1769 1782 1778
subst 1771 1772 1743 1779 1783
= 1767 130
refl 1766
law 1786
subst 1785 19 20 181 1787
subst 1768 1769 1743 1784 1788
addS 18 1
law 1790
subst 1765 1766 1743 1789 1791
intro 1792
gen 1793
mp 1746 1763 1794
gen 1795
gen 1796
mp 24 1741 1797
intro 1798
+ 130 5
= 858 1800
imp 14 1801
all 1802
= 630 2
ind 14
= 632 1
+ 0 5
= 1 1807
refl 2
law 1809
subst 1808 2 1 1182 1810
subst 1806 1 2 1811 636
mp 1804 1805 1812
= 1361 1
s 13
+ 6 17
= 1 1816
spec 11 1 181
spec 10 5 1818
refl 1800
law 1820
subst 1817 1800 1815 1819 1821
= 1361 130
refl 9
law 1824
subst 1823 8 13 181 1825
subst 1814 1815 1800 1822 1826
subst 873 9 1800 1827 1411
intro 1828
gen 1829
mp 1803 1813 1830
gen 1831
mp 16 1799 1832
intro 1833
+ 6 130
s 858
= 1835 1836
imp 10 1837
all 1838
+ 130 0
= 1840 631
ind 10
+ 6 0
= 1843 1
subst 822 1 630 1756 847
add0 130
law 1846
subst 1844 130 631 1845 1847
mp 1841 1842 1848
+ 113 6
= 1850 1
s 7
s 874
= 1853 1
s 9
s 1361
= 1856 130
refl 1855
law 1858
subst 1857 9 858 1776 1859
= 1853 130
refl 1852
law 1862
subst 1861 7 9 181 1863
subst 1854 1855 1836 1860 1864
addS 6 1
law 1866
subst 1851 1852 1836 1865 1867
intro 1868
gen 1869
mp 1839 1849 1870
gen 1871
mp 12 1834 1872
intro 1873
+ 0 130
= 1875 130
imp 3 1876
all 1877
+ 0 0
= 1879 0
ind 3
add0 0
law 1882
mp 1880 1881 1883
+ 0 6
= 1885 1
s 2
s 1807
= 1888 130
refl 1887
law 1890
subst 1889 2 1 181 1891
addS 0 1
law 1893
subst 1886 1887 130 1892 1894
intro 1895
gen 1896
mp 1878 1884 1897
mp 4 1874 1898"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n3 = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n3 = n0)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (n4 = n0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → (n4 = n1)) → False)) → False) → ((((((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → ((n4 + n5) = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = n4) → False)) → False) → (n5 = 0)) → False)) → False) → (n2 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((∃ n6 : Nat, ((n0 + n6) = n1)) → (n3 = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n3 = n0))) → ((((∃ n6 : Nat, ((n0 + n6) = n1)) → (n4 = n0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (n4 = n1))) → ((((∃ n6 : Nat, ((n4 + n6) = n3)) → ((n4 + n5) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n4)) → (n5 = 0))) → (n2 = n5))))))))))) :=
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
