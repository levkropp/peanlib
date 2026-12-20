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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 9 3
= 10 0
imp 11 5
+ 0 3
= 13 9
imp 12 14
v n4
+ 16 1
= 17 9
imp 18 5
all 19
imp 20 5
+ 9 1
= 22 0
imp 21 23
= 22 16
imp 25 5
all 26
imp 27 5
z
= 1 29
imp 28 30
imp 31 5
imp 24 32
imp 33 5
= 3 1
imp 34 35
imp 15 36
all 37
all 38
imp 8 39
all 40
all 41"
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
v n4
+ 156 17
= 157 88
imp 158 91
+ 88 17
= 160 156
imp 159 161
+ 156 1
= 163 88
imp 164 91
= 89 156
imp 165 166
= 17 1
imp 167 168
imp 162 169
v n5
+ 171 5
= 172 156
imp 173 91
+ 156 5
= 175 171
imp 174 176
+ 171 1
= 178 156
imp 179 91
= 163 171
imp 180 181
imp 182 123
imp 177 183
all 184
v n6
+ 186 5
= 187 17
imp 188 91
= 18 186
imp 189 190
+ 186 1
= 192 17
imp 193 91
= 25 186
imp 194 195
imp 196 123
imp 191 197
all 198
all 199
hyp
spec 154 88 201
spec 200 17 202
spec 185 5 203
spec 170 1 204
mp 147 205 201
all 165
imp 207 91
imp 208 90
imp 166 91
all 210
imp 211 91
imp 212 114
imp 213 91
imp 209 214
mp 209 201 201
intro 216
intro 217
mp 215 201 218
intro 219
dne 220
mp 208 221 201
mp 90 201 222
intro 223
dne 224
intro 225
mp 149 206 226
intro 227
intro 228
gen 229
gen 230
intro 231
gen 232
gen 233
intro 234
= 18 25
+ 1 88
= 237 13
= 88 5
imp 238 239
all 240
spec 46 5 201
spec 241 1 242
spec 44 17 243
= 160 1
= 1 143
refl 25
law 247
subst 246 25 88 201 248
subst 245 88 25 249 201
mp 236 244 250
intro 251
mp 92 201 201
mp 148 252 253
mp 123 201 254
intro 255
= 17 88
= 143 1
= 175 1
subst 259 17 88 201 201
= 143 13
subst 261 17 88 201 248
subst 258 89 88 260 262
mp 148 252 263
intro 264
= 163 5
imp 266 91
all 267
imp 268 91
= 8 156
imp 270 91
all 271
imp 272 91
= 88 1
imp 273 274
imp 269 275
spec 141 17 201
spec 276 88 277
spec 210 5 201
mp 146 279 201
intro 280
mp 212 278 281
spec 165 1 201
mp 90 283 201
intro 284
mp 208 282 285
mp 257 265 286
mp 123 201 287
intro 288
mp 92 256 289
intro 290
dne 291
intro 292
mp 145 201 201
mp 146 293 294
mp 123 201 295
intro 296
= 88 17
= 143 89
spec 44 88 243
= 157 1
= 1 175
refl 89
law 303
subst 302 89 17 201 304
subst 301 17 89 305 201
mp 299 300 306
intro 307
subst 258 88 17 201 201
= 175 13
subst 310 88 17 201 304
subst 259 25 17 309 311
mp 90 308 312
intro 313
= 178 5
imp 315 91
all 316
imp 317 91
= 8 171
imp 319 91
all 320
imp 321 91
= 156 1
imp 322 323
imp 318 324
spec 141 88 201
spec 325 17 326
spec 165 5 201
mp 144 328 201
intro 329
mp 208 327 330
spec 210 1 201
mp 148 332 201
intro 333
mp 212 331 334
mp 298 314 335
intro 336
mp 148 337 253
mp 123 201 338
intro 339
mp 123 201 307
intro 341
mp 92 340 342
intro 343
dne 344
mp 123 201 345
intro 346
mp 145 297 347
intro 348
dne 349
intro 350
intro 351
gen 352
gen 353
gen 354
gen 355
mp 155 235 356
intro 357
= 126 17
imp 359 91
all 360
imp 361 91
spec 112 5 201
s 88
+ 364 1
= 365 17
imp 366 91
all 367
imp 368 91
= 365 5
imp 370 91
all 371
imp 372 91
imp 98 373
imp 369 374
s 156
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
all 387
spec 106 6 201
spec 388 1 389
spec 375 5 390
imp 168 91
imp 392 373
imp 102 393
spec 133 5 201
spec 394 1 395
mp 98 396 201
mp 124 397 201
mp 130 391 398
mp 138 399 201
mp 362 363 400
intro 401
dne 402
intro 403
intro 404
gen 405
gen 406
mp 142 358 407
intro 408
spec 121 1 201
mp 115 410 201
= 377 88
imp 412 91
all 413
imp 414 91
spec 413 1 201
+ 376 5
= 417 1
= 1 88
= 1 157
refl 143
law 421
subst 420 143 17 201 422
refl 17
law 424
subst 419 17 143 423 425
= 417 163
= 1 17
refl 5
law 429
subst 428 5 116 201 430
+ 51 237
+ 88 116
+ 156 6
= 1 434
= 434 1
+ 51 1
+ 88 437
+ 51 5
+ 156 439
= 440 1
+ 51 89
+ 51 175
= 443 437
+ 1 156
= 163 445
spec 15 88 201
spec 446 1 447
refl 442
law 449
subst 444 89 237 448 450
+ 156 437
+ 51 163
= 452 453
+ 171 8
+ 5 178
= 455 456
all 457
spec 34 88 201
spec 458 51 459
spec 454 1 460
subst 441 442 432 451 461
= 434 163
= 6 1
+ 1 51
spec 15 1 201
spec 14 51 466
+ 5 51
= 1 468
= 468 1
+ 1 0
s 471
+ 5 0
s 473
= 474 116
add0 1
law 476
refl 472
law 478
subst 475 471 1 477 479
addS 1 0
law 481
subst 470 472 116 480 482
refl 465
law 484
subst 469 465 116 483 485
subst 464 465 437 467 486
refl 433
law 488
subst 463 116 437 487 489
subst 436 438 432 462 490
subst 435 433 432 491 489
+ 51 88
+ 493 1
+ 51 156
+ 495 5
= 496 1
+ 495 1
= 498 453
+ 439 1
+ 51 8
= 500 501
all 502
spec 23 51 201
spec 503 88 504
spec 499 1 505
subst 497 442 432 451 506
= 417 13
= 376 1
+ 88 51
spec 446 51 447
+ 156 51
= 1 512
= 512 1
+ 88 0
s 515
+ 156 0
s 517
= 518 116
add0 88
law 520
refl 516
law 522
subst 519 515 88 521 523
addS 88 0
law 525
subst 514 516 364 524 526
refl 510
law 528
subst 513 510 364 527 529
subst 509 510 493 511 530
refl 365
law 532
subst 508 364 493 531 533
subst 418 494 432 507 534
subst 418 432 433 492 535
subst 427 116 5 431 536
subst 418 143 17 426 537
mp 366 416 538
intro 539
mp 415 201 540
intro 541
gen 542
mp 119 411 543
intro 544
dne 545
mp 369 201 546
intro 547
= 88 89
= 1 5
refl 1
law 551
subst 550 1 0 201 552
= 1 515
+ 17 0
add0 17
law 556
refl 555
law 558
subst 554 555 17 557 559
subst 549 0 1 553 560
subst 274 25 5 201 561
mp 37 201 562
intro 563
dne 564
mp 369 201 565
intro 566
mp 115 548 567
intro 568
dne 569
mp 369 201 570
intro 571
gen 572
mp 97 201 573
intro 574
dne 575
intro 576
intro 577
gen 578
gen 579
mp 134 409 580
intro 581
= 116 0
imp 583 91
= 6 116
imp 585 91
all 586
imp 587 91
imp 584 588
imp 121 589
all 590
= 0 0
imp 592 91
= 0 116
imp 594 91
all 595
imp 596 91
imp 593 597
ind 121
refl 0
law 600
mp 592 201 601
intro 602
dne 603
intro 604
mp 598 599 605
= 116 116
spec 586 1 201
refl 116
law 609
mp 607 608 610
intro 611
intro 612
intro 613
gen 614
mp 591 606 615
mp 122 582 616
intro 617
nz 1
law 619
+ 5 116
= 621 473
+ 1 6
= 623 471
= 6 0
imp 624 625
+ 1 125
= 627 13
= 125 5
imp 628 629
all 630
spec 46 116 201
spec 631 0 632
spec 626 5 633
+ 17 6
= 635 1
+ 125 5
= 637 1
= 1 555
add0 5
law 640
refl 473
law 642
subst 639 473 5 641 643
subst 638 5 473 644 201
+ 51 13
= 1 637
+ 51 17
+ 648 5
= 649 1
+ 51 18
= 651 437
= 25 42
spec 15 5 201
spec 653 1 654
refl 501
law 656
subst 652 8 13 655 657
+ 648 1
+ 51 25
= 659 660
spec 503 5 504
spec 661 1 662
subst 650 501 646 658 663
= 637 13
= 125 1
spec 653 51 654
+ 17 51
= 1 668
= 668 1
s 555
= 671 116
refl 474
law 673
subst 672 473 5 641 674
addS 5 0
law 676
subst 670 474 6 675 677
refl 468
law 679
subst 669 468 6 678 680
subst 666 468 439 667 681
refl 7
law 683
subst 665 6 439 682 684
subst 638 500 646 664 685
subst 647 7 646 686 684
+ 5 437
+ 17 439
= 689 1
+ 17 437
= 691 660
+ 88 8
+ 5 89
= 693 694
all 695
spec 34 5 201
spec 696 51 697
spec 692 1 698
subst 690 501 646 658 699
= 635 25
refl 621
law 702
subst 701 116 437 487 703
subst 636 688 646 700 704
subst 636 646 7 687 705
subst 636 7 473 645 706
mp 622 634 707
mp 583 620 708
mp 91 201 709
intro 710
gen 711
mp 110 201 712
intro 713
dne 714
intro 715
gen 716
mp 113 618 717
intro 718
= 163 17
imp 720 91
all 721
imp 722 91
= 178 88
imp 724 91
all 725
imp 726 91
+ 156 8
= 728 17
spec 725 8 201
+ 171 18
= 731 1
subst 419 17 89 305 425
= 731 13
= 1 156
+ 171 17
= 1 736
refl 175
law 738
subst 737 175 88 201 739
refl 88
law 741
subst 735 88 175 740 742
+ 5 156
+ 1 744
+ 175 1
+ 736 5
= 1 747
= 747 1
+ 744 1
+ 17 171
+ 751 5
= 752 1
+ 5 445
spec 696 1 697
spec 32 156 755
+ 5 163
+ 17 172
= 758 25
+ 1 171
= 178 760
spec 15 156 201
spec 761 1 762
refl 757
law 764
subst 759 163 445 763 765
+ 751 1
+ 17 178
= 767 768
+ 143 1
= 770 693
all 771
spec 23 5 201
spec 772 156 773
spec 769 1 774
subst 753 757 754 766 775
subst 753 754 745 756 776
= 747 13
spec 761 5 762
refl 746
law 780
subst 778 175 744 779 781
subst 749 750 745 777 782
subst 748 746 745 783 781
+ 156 13
+ 5 17
+ 171 786
= 787 1
+ 1 175
+ 5 736
= 790 8
refl 789
law 792
subst 791 175 744 779 793
+ 186 8
+ 5 192
= 795 796
all 797
spec 34 156 201
spec 798 1 799
spec 457 5 800
subst 788 789 745 794 801
= 731 178
refl 728
law 804
subst 803 8 13 655 805
subst 732 785 745 802 806
subst 732 745 746 784 807
subst 734 175 88 743 808
subst 732 89 17 733 809
mp 729 730 810
intro 811
mp 727 201 812
intro 813
gen 814
mp 93 201 815
intro 816
dne 817
mp 723 201 818
intro 819
gen 820
mp 93 201 821
intro 822
dne 823
intro 824
intro 825
gen 826
gen 827
gen 828
mp 107 719 829
intro 830
* 69 116
* 5 116
* 17 833
= 832 834
imp 84 835
all 836
* 59 0
* 1 0
* 5 839
= 838 840
ind 84
* 69 0
= 843 1
= 0 1
* 5 0
* 17 0
= 847 70
= 1 846
mul0 1
law 850
refl 839
law 852
subst 849 839 0 851 853
refl 846
law 855
subst 848 0 839 854 856
= 1 847
mul0 5
law 859
subst 858 846 0 860 856
subst 845 846 840 857 861
mul0 59
law 863
subst 844 0 840 862 864
mp 841 842 865
* 88 17
* 867 6
= 868 1
+ 82 69
* 867 5
+ 871 867
= 872 1
+ 83 69
* 88 69
+ 875 867
= 876 1
+ 59 5
* 17 878
+ 69 17
* 88 880
* 88 1
= 881 882
* 17 6
= 1 884
mulS 5 1
law 886
refl 833
law 888
subst 885 833 878 887 889
refl 879
law 891
subst 883 878 833 890 892
= 1 881
+ 69 1
* 88 895
+ 875 882
= 896 897
* 156 8
* 156 5
* 156 1
+ 900 901
= 899 902
all 903
spec 74 17 201
spec 904 59 905
spec 898 5 906
subst 894 879 874 907 892
subst 877 879 834 893 908
+ 1 867
= 872 910
refl 870
law 912
subst 911 82 83 201 913
subst 873 874 834 909 914
mulS 69 1
law 916
subst 869 870 834 915 917
intro 918
gen 919
mp 837 866 920
gen 921
gen 922
mp 87 831 923
intro 924
* 160 5
= 926 1
* 1 18
* 5 160
= 929 1
* 1 17
+ 931 64
* 5 88
* 5 17
+ 933 934
= 935 1
+ 70 64
* 88 5
+ 938 934
+ 938 1
= 939 940
spec 66 1 201
spec 65 5 942
refl 937
law 944
subst 941 64 59 943 945
+ 1 934
= 935 947
spec 65 17 942
refl 932
law 950
subst 948 931 70 949 951
subst 936 937 77 946 952
* 5 89
+ 933 59
= 954 955
spec 74 1 201
spec 73 17 957
spec 956 5 958
subst 930 932 77 953 959
* 160 1
* 1 160
= 961 962
spec 66 18 201
spec 963 1 964
subst 927 928 77 960 965
gen 966
gen 967
gen 968
mp 81 925 969
intro 970
* 17 621
* 17 116
+ 69 973
= 972 974
imp 72 975
all 976
* 5 471
+ 59 846
= 978 979
ind 72
* 17 473
= 982 1
= 69 1
+ 59 0
+ 69 0
= 986 895
refl 985
law 988
subst 987 0 846 861 989
= 1 986
add0 59
law 992
subst 991 985 59 993 989
subst 984 985 979 990 994
= 982 70
refl 978
law 997
subst 996 471 1 477 998
subst 983 59 979 995 999
mp 980 981 1000
* 88 635
= 1002 1
* 17 9
s 18
* 88 1005
= 1006 1
+ 68 17
* 88 18
+ 1009 88
= 1010 1
+ 71 17
+ 867 938
+ 1013 88
= 1014 1
+ 70 17
+ 69 1016
+ 938 88
+ 867 1018
+ 867 1
= 1019 1020
* 88 6
= 1 1022
mulS 17 1
law 1024
refl 973
law 1026
subst 1023 973 1016 1025 1027
refl 1017
law 1029
subst 1021 1016 973 1028 1030
+ 1013 1
+ 867 940
= 1032 1033
* 156 88
+ 1035 5
+ 1036 1
+ 1035 8
= 1037 1038
all 1039
spec 23 69 201
spec 1040 70 1041
spec 1034 17 1042
subst 1015 1017 974 1031 1043
= 1010 237
refl 1008
law 1046
subst 1045 68 71 201 1047
subst 1011 1012 974 1044 1048
mulS 17 8
law 1050
subst 1007 1008 974 1049 1051
= 1002 882
addS 5 1
law 1054
refl 972
law 1056
subst 1053 621 9 1055 1057
subst 1003 1004 974 1052 1058
intro 1059
gen 1060
mp 977 1001 1061
gen 1062
gen 1063
mp 75 971 1064
intro 1065
* 116 5
= 833 1067
imp 65 1068
all 1069
= 839 48
ind 65
= 846 1
* 0 5
= 1 1074
spec 49 1 201
refl 48
law 1077
subst 1075 48 0 1076 1078
subst 1073 0 48 1079 851
mp 1071 1072 1080
= 884 1
= 880 1
+ 64 5
* 6 17
= 1 1085
spec 62 1 201
spec 61 5 1087
refl 1067
law 1089
subst 1086 1067 1084 1088 1090
= 880 42
refl 878
law 1093
subst 1092 59 64 201 1094
subst 1083 1084 1067 1091 1095
subst 1082 878 1067 1096 887
intro 1097
gen 1098
mp 1070 1081 1099
gen 1100
mp 67 1066 1101
intro 1102
* 6 116
+ 833 116
= 1104 1105
imp 61 1106
all 1107
* 116 0
+ 839 0
= 1109 1110
ind 61
* 6 0
= 1113 1
+ 846 0
= 1 1115
add0 839
law 1117
refl 1110
law 1119
subst 1116 1110 839 1118 1120
subst 845 839 1110 1121 854
mul0 116
law 1123
subst 1114 0 1110 1122 1124
mp 1111 1112 1125
* 125 6
= 1127 1
+ 58 6
* 125 5
+ 1130 125
= 1131 1
+ 60 6
+ 69 5
+ 1134 125
= 1135 1
+ 60 5
s 1137
+ 1134 17
s 1139
= 1140 1
+ 878 1
s 1142
+ 880 5
s 1144
= 1145 1
+ 878 116
+ 880 6
= 1148 623
refl 1147
law 1150
subst 1149 878 833 890 1151
= 1 1148
addS 878 1
law 1154
subst 1153 1147 1143 1155 1151
subst 1146 1147 1105 1152 1156
= 1140 116
+ 1134 1
+ 895 5
= 1159 1160
+ 867 5
+ 1162 1
+ 1020 5
= 1163 1164
all 1165
spec 29 59 201
spec 1166 1 1167
spec 1161 5 1168
refl 1138
law 1170
subst 1158 1137 1142 1169 1171
subst 1141 1143 1105 1157 1172
addS 60 5
law 1174
subst 1136 1138 1105 1173 1175
= 1131 627
refl 1129
law 1178
subst 1177 58 60 201 1179
subst 1132 1133 1105 1176 1180
mulS 6 1
law 1182
subst 1128 1129 1105 1181 1183
intro 1184
gen 1185
mp 1108 1126 1186
gen 1187
mp 63 1103 1188
intro 1189
* 51 116
= 1191 116
imp 56 1192
all 1193
* 51 0
= 1195 0
ind 56
mul0 51
law 1198
mp 1196 1197 1199
* 51 6
= 1201 1
+ 55 51
* 51 5
+ 1204 51
= 1205 1
+ 55 0
s 1207
+ 1204 0
s 1209
= 1210 1
s 55
s 1204
= 1213 116
refl 1212
law 1215
subst 1214 55 1 201 1216
= 1210 116
add0 55
law 1219
refl 1208
law 1221
subst 1218 1207 55 1220 1222
subst 1211 1212 116 1217 1223
addS 55 0
law 1225
subst 1206 1208 116 1224 1226
mulS 51 1
law 1228
subst 1202 1203 116 1227 1229
intro 1230
gen 1231
mp 1194 1200 1232
mp 57 1190 1233
intro 1234
* 5 51
= 1236 1
+ 839 1
+ 846 5
= 1239 1
spec 3 1 201
= 1239 13
refl 1238
law 1243
subst 1242 839 0 851 1244
subst 1240 2 1 1241 1245
mulS 1 0
law 1247
subst 1237 1238 1 1246 1248
gen 1249
mp 54 1235 1250
intro 1251
* 0 116
= 1253 0
imp 49 1254
all 1255
* 0 0
= 1257 0
ind 49
mul0 0
law 1260
mp 1258 1259 1261
* 0 6
= 1263 1
+ 48 0
+ 1074 0
= 1266 1
add0 48
law 1268
subst 1267 48 0 201 1269
mulS 0 1
law 1271
subst 1264 1265 0 1270 1272
intro 1273
gen 1274
mp 1256 1262 1275
mp 50 1252 1276
intro 1277
= 89 25
imp 1279 298
= 163 8
= 156 5
imp 1281 1282
all 1283
spec 40 17 201
spec 1284 5 1285
spec 1280 1 1286
+ 5 88
= 1288 1
spec 14 5 466
subst 1289 13 8 1290 201
= 89 237
spec 15 17 201
spec 1292 1 1293
subst 258 42 8 1291 1294
mp 36 1287 1295
intro 1296
gen 1297
gen 1298
gen 1299
mp 47 1278 1300
intro 1301
+ 17 116
= 1303 621
imp 1304 37
imp 38 1305
all 1306
= 473 471
imp 1308 123
ind 38
= 555 1
subst 1311 471 1 477 201
subst 168 473 1 1312 644
intro 1313
mp 1309 1310 1314
s 25
= 1316 9
inj 25 8
law 1318
s 143
= 1320 1
+ 88 6
= 1322 1
subst 1323 621 9 1055 201
= 1 1322
addS 17 1
law 1326
refl 1303
law 1328
subst 1325 1303 1316 1327 1329
subst 1321 1303 9 1324 1330
mp 1317 1319 1331
mp 36 201 1332
intro 1333
intro 1334
gen 1335
mp 1307 1315 1336
gen 1337
gen 1338
mp 41 1302 1339
intro 1340
+ 88 18
= 1342 1
+ 160 5
= 1344 1
+ 786 1
+ 17 88
+ 1347 1
+ 17 89
= 1348 1349
spec 772 17 773
spec 1350 1 1351
= 1344 13
spec 1292 5 1293
refl 19
law 1355
subst 1353 18 786 1354 1356
subst 1345 1346 31 1352 1357
= 1 1344
+ 160 1
+ 88 25
= 1360 1361
= 746 728
all 1363
spec 23 17 201
spec 1364 5 1365
spec 1362 1 1366
subst 1359 19 20 1367 1356
subst 1343 19 31 1358 1368
gen 1369
gen 1370
gen 1371
mp 35 1341 1372
intro 1373
+ 17 13
+ 143 17
= 1 1376
spec 1364 1 1365
spec 771 5 1378
refl 26
law 1380
subst 1377 26 1375 1379 1381
= 1342 89
refl 20
law 1384
subst 1383 8 13 655 1385
subst 1343 1375 26 1382 1386
subst 1345 20 26 1387 1367
gen 1388
gen 1389
gen 1390
mp 30 1374 1391
intro 1392
+ 18 116
+ 17 621
= 1394 1395
imp 21 1396
all 1397
+ 8 0
+ 5 471
= 1399 1400
ind 21
+ 18 0
= 1403 1
= 1 473
refl 471
law 1406
subst 1405 471 1 477 1407
refl 8
law 1409
subst 236 1 471 1408 1410
add0 8
law 1412
subst 1404 8 1400 1411 1413
mp 1401 1402 1414
+ 160 6
= 1416 1
s 19
s 1344
= 1419 1
s 20
s 1342
= 1422 1
+ 17 9
+ 88 1005
= 1425 89
= 1 635
subst 1427 621 9 1055 703
refl 1424
law 1429
subst 1426 9 621 1428 1430
= 1 1425
addS 17 8
law 1433
subst 1432 1424 1421 1434 1430
subst 1423 1424 1395 1431 1435
= 1419 116
refl 1418
law 1438
subst 1437 19 20 201 1439
subst 1420 1421 1395 1436 1440
addS 18 1
law 1442
subst 1417 1418 1395 1441 1443
intro 1444
gen 1445
mp 1398 1415 1446
gen 1447
gen 1448
mp 24 1393 1449
intro 1450
+ 116 5
= 621 1452
imp 14 1453
all 1454
= 471 2
ind 14
= 473 1
+ 0 5
= 1 1459
refl 2
law 1461
subst 1460 2 1 1241 1462
subst 1458 1 2 1463 477
mp 1456 1457 1464
= 1005 1
s 13
+ 6 17
= 1 1468
spec 11 1 201
spec 10 5 1470
refl 1452
law 1472
subst 1469 1452 1467 1471 1473
= 1005 116
refl 9
law 1476
subst 1475 8 13 201 1477
subst 1466 1467 1452 1474 1478
subst 636 9 1452 1479 1055
intro 1480
gen 1481
mp 1455 1465 1482
gen 1483
mp 16 1451 1484
intro 1485
+ 6 116
s 621
= 1487 1488
imp 10 1489
all 1490
+ 116 0
= 1492 472
ind 10
+ 6 0
= 1495 1
subst 585 1 471 1408 610
add0 116
law 1498
subst 1496 116 472 1497 1499
mp 1493 1494 1500
+ 125 6
= 1502 1
s 7
s 637
= 1505 1
s 9
s 1005
= 1508 116
refl 1507
law 1510
subst 1509 9 621 1428 1511
= 1505 116
refl 1504
law 1514
subst 1513 7 9 201 1515
subst 1506 1507 1488 1512 1516
addS 6 1
law 1518
subst 1503 1504 1488 1517 1519
intro 1520
gen 1521
mp 1491 1501 1522
gen 1523
mp 12 1486 1524
intro 1525
+ 0 116
= 1527 116
imp 3 1528
all 1529
+ 0 0
= 1531 0
ind 3
add0 0
law 1534
mp 1532 1533 1535
+ 0 6
= 1537 1
s 2
s 1459
= 1540 116
refl 1539
law 1542
subst 1541 2 1 201 1543
addS 0 1
law 1545
subst 1538 1539 116 1544 1546
intro 1547
gen 1548
mp 1530 1536 1549
mp 4 1526 1550"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 1
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 1 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((n0 + n3) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n3 = 0)) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((∃ n4 : Nat, ((n0 + n4) = n1)) → ((n0 + n3) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n3 = 0))) → (n2 = n3)))))))) :=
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
