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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
+ 9 0
= 10 3
imp 11 5
+ 3 0
= 13 9
imp 12 14
+ 9 1
v n4
= 16 17
imp 18 5
all 19
imp 20 5
+ 3 1
= 22 9
imp 21 23
+ 17 1
= 25 9
imp 26 5
all 27
imp 28 5
z
= 1 30
imp 29 31
imp 32 5
imp 24 33
imp 34 5
= 0 1
imp 35 36
imp 15 37
all 38
all 39
imp 8 40
all 41
all 42"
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
imp 166 91
all 207
imp 208 91
imp 209 148
all 165
imp 211 91
imp 212 114
imp 213 91
imp 210 214
mp 210 201 201
intro 216
intro 217
mp 215 201 218
intro 219
dne 220
mp 209 221 201
intro 222
mp 149 206 223
intro 224
intro 225
gen 226
gen 227
intro 228
gen 229
gen 230
intro 231
= 18 25
+ 1 88
= 234 13
= 88 5
imp 235 236
all 237
spec 46 5 201
spec 238 1 239
spec 44 17 240
= 160 1
= 1 143
refl 25
law 244
subst 243 25 88 201 245
subst 242 88 25 246 201
mp 233 241 247
intro 248
mp 92 201 201
mp 148 249 250
mp 123 201 251
intro 252
= 17 88
= 143 1
= 175 1
subst 256 17 88 201 201
= 143 13
subst 258 17 88 201 245
subst 255 89 88 257 259
mp 148 249 260
intro 261
= 163 5
imp 263 91
all 264
imp 265 91
= 8 156
imp 267 91
all 268
imp 269 91
= 88 1
imp 270 271
imp 266 272
spec 141 17 201
spec 273 88 274
spec 207 5 201
mp 146 276 201
intro 277
mp 209 275 278
spec 165 1 201
mp 90 280 201
intro 281
mp 212 279 282
mp 254 262 283
mp 123 201 284
intro 285
mp 92 253 286
intro 287
dne 288
intro 289
mp 145 201 201
mp 146 290 291
mp 123 201 292
intro 293
= 88 17
= 143 89
spec 44 88 240
= 157 1
= 1 175
refl 89
law 300
subst 299 89 17 201 301
subst 298 17 89 302 201
mp 296 297 303
intro 304
subst 255 88 17 201 201
= 175 13
subst 307 88 17 201 301
subst 256 25 17 306 308
mp 90 305 309
intro 310
= 178 5
imp 312 91
all 313
imp 314 91
= 8 171
imp 316 91
all 317
imp 318 91
= 156 1
imp 319 320
imp 315 321
spec 141 88 201
spec 322 17 323
spec 165 5 201
mp 144 325 201
intro 326
mp 212 324 327
spec 207 1 201
mp 148 329 201
intro 330
mp 209 328 331
mp 295 311 332
intro 333
mp 148 334 250
mp 123 201 335
intro 336
mp 123 201 304
intro 338
mp 92 337 339
intro 340
dne 341
mp 123 201 342
intro 343
mp 145 294 344
intro 345
dne 346
intro 347
intro 348
gen 349
gen 350
gen 351
gen 352
mp 155 232 353
intro 354
= 126 17
imp 356 91
all 357
imp 358 91
spec 112 5 201
s 88
+ 361 1
= 362 17
imp 363 91
all 364
imp 365 91
= 362 5
imp 367 91
all 368
imp 369 91
imp 98 370
imp 366 371
s 156
+ 373 1
= 374 17
imp 375 91
all 376
imp 377 91
= 374 5
imp 379 91
all 380
imp 381 91
imp 98 382
imp 378 383
all 384
spec 106 6 201
spec 385 1 386
spec 372 5 387
imp 168 91
imp 389 370
imp 102 390
spec 133 5 201
spec 391 1 392
mp 98 393 201
mp 124 394 201
mp 130 388 395
mp 138 396 201
mp 359 360 397
intro 398
dne 399
intro 400
intro 401
gen 402
gen 403
mp 142 355 404
intro 405
spec 121 1 201
mp 115 407 201
= 374 88
imp 409 91
all 410
imp 411 91
spec 410 1 201
+ 373 5
= 414 1
= 1 88
= 1 157
refl 143
law 418
subst 417 143 17 201 419
refl 17
law 421
subst 416 17 143 420 422
= 414 163
= 1 17
refl 5
law 426
subst 425 5 116 201 427
+ 51 234
+ 88 116
+ 156 6
= 1 431
= 431 1
+ 51 1
+ 88 434
+ 51 5
+ 156 436
= 437 1
+ 51 89
+ 51 175
= 440 434
+ 1 156
= 163 442
spec 15 88 201
spec 443 1 444
refl 439
law 446
subst 441 89 234 445 447
+ 156 434
+ 51 163
= 449 450
+ 171 8
+ 5 178
= 452 453
all 454
spec 34 88 201
spec 455 51 456
spec 451 1 457
subst 438 439 429 448 458
= 431 163
= 6 1
+ 1 51
spec 15 1 201
spec 14 51 463
+ 5 51
= 1 465
= 465 1
+ 1 0
s 468
+ 5 0
s 470
= 471 116
add0 1
law 473
refl 469
law 475
subst 472 468 1 474 476
addS 1 0
law 478
subst 467 469 116 477 479
refl 462
law 481
subst 466 462 116 480 482
subst 461 462 434 464 483
refl 430
law 485
subst 460 116 434 484 486
subst 433 435 429 459 487
subst 432 430 429 488 486
+ 51 88
+ 490 1
+ 51 156
+ 492 5
= 493 1
+ 492 1
= 495 450
+ 436 1
+ 51 8
= 497 498
all 499
spec 23 51 201
spec 500 88 501
spec 496 1 502
subst 494 439 429 448 503
= 414 13
= 373 1
+ 88 51
spec 443 51 444
+ 156 51
= 1 509
= 509 1
+ 88 0
s 512
+ 156 0
s 514
= 515 116
add0 88
law 517
refl 513
law 519
subst 516 512 88 518 520
addS 88 0
law 522
subst 511 513 361 521 523
refl 507
law 525
subst 510 507 361 524 526
subst 506 507 490 508 527
refl 362
law 529
subst 505 361 490 528 530
subst 415 491 429 504 531
subst 415 429 430 489 532
subst 424 116 5 428 533
subst 415 143 17 423 534
mp 363 413 535
intro 536
mp 412 201 537
intro 538
gen 539
mp 119 408 540
intro 541
dne 542
mp 366 201 543
intro 544
= 88 89
= 1 5
refl 1
law 548
subst 547 1 0 201 549
= 1 512
+ 17 0
add0 17
law 553
refl 552
law 555
subst 551 552 17 554 556
subst 546 0 1 550 557
subst 271 25 5 201 558
mp 37 201 559
intro 560
dne 561
mp 366 201 562
intro 563
mp 115 545 564
intro 565
dne 566
mp 366 201 567
intro 568
gen 569
mp 97 201 570
intro 571
dne 572
intro 573
intro 574
gen 575
gen 576
mp 134 406 577
intro 578
= 116 0
imp 580 91
= 6 116
imp 582 91
all 583
imp 584 91
imp 581 585
imp 121 586
all 587
= 0 0
imp 589 91
= 0 116
imp 591 91
all 592
imp 593 91
imp 590 594
ind 121
refl 0
law 597
mp 589 201 598
intro 599
dne 600
intro 601
mp 595 596 602
= 116 116
spec 583 1 201
refl 116
law 606
mp 604 605 607
intro 608
intro 609
intro 610
gen 611
mp 588 603 612
mp 122 579 613
intro 614
nz 1
law 616
+ 5 116
= 618 470
+ 1 6
= 620 468
= 6 0
imp 621 622
+ 1 125
= 624 13
= 125 5
imp 625 626
all 627
spec 46 116 201
spec 628 0 629
spec 623 5 630
+ 17 6
= 632 1
+ 125 5
= 634 1
= 1 552
add0 5
law 637
refl 470
law 639
subst 636 470 5 638 640
subst 635 5 470 641 201
+ 51 13
= 1 634
+ 51 17
+ 645 5
= 646 1
+ 51 18
= 648 434
= 25 42
spec 15 5 201
spec 650 1 651
refl 498
law 653
subst 649 8 13 652 654
+ 645 1
+ 51 25
= 656 657
spec 500 5 501
spec 658 1 659
subst 647 498 643 655 660
= 634 13
= 125 1
spec 650 51 651
+ 17 51
= 1 665
= 665 1
s 552
= 668 116
refl 471
law 670
subst 669 470 5 638 671
addS 5 0
law 673
subst 667 471 6 672 674
refl 465
law 676
subst 666 465 6 675 677
subst 663 465 436 664 678
refl 7
law 680
subst 662 6 436 679 681
subst 635 497 643 661 682
subst 644 7 643 683 681
+ 5 434
+ 17 436
= 686 1
+ 17 434
= 688 657
+ 88 8
+ 5 89
= 690 691
all 692
spec 34 5 201
spec 693 51 694
spec 689 1 695
subst 687 498 643 655 696
= 632 25
refl 618
law 699
subst 698 116 434 484 700
subst 633 685 643 697 701
subst 633 643 7 684 702
subst 633 7 470 642 703
mp 619 631 704
mp 580 617 705
mp 91 201 706
intro 707
gen 708
mp 110 201 709
intro 710
dne 711
intro 712
gen 713
mp 113 615 714
intro 715
= 163 17
imp 717 91
all 718
imp 719 91
= 178 88
imp 721 91
all 722
imp 723 91
+ 156 8
= 725 17
spec 722 8 201
+ 171 18
= 728 1
subst 416 17 89 302 422
= 728 13
= 1 156
+ 171 17
= 1 733
refl 175
law 735
subst 734 175 88 201 736
refl 88
law 738
subst 732 88 175 737 739
+ 5 156
+ 1 741
+ 175 1
+ 733 5
= 1 744
= 744 1
+ 741 1
+ 17 171
+ 748 5
= 749 1
+ 5 442
spec 693 1 694
spec 32 156 752
+ 5 163
+ 17 172
= 755 25
+ 1 171
= 178 757
spec 15 156 201
spec 758 1 759
refl 754
law 761
subst 756 163 442 760 762
+ 748 1
+ 17 178
= 764 765
+ 143 1
= 767 690
all 768
spec 23 5 201
spec 769 156 770
spec 766 1 771
subst 750 754 751 763 772
subst 750 751 742 753 773
= 744 13
spec 758 5 759
refl 743
law 777
subst 775 175 741 776 778
subst 746 747 742 774 779
subst 745 743 742 780 778
+ 156 13
+ 5 17
+ 171 783
= 784 1
+ 1 175
+ 5 733
= 787 8
refl 786
law 789
subst 788 175 741 776 790
+ 186 8
+ 5 192
= 792 793
all 794
spec 34 156 201
spec 795 1 796
spec 454 5 797
subst 785 786 742 791 798
= 728 178
refl 725
law 801
subst 800 8 13 652 802
subst 729 782 742 799 803
subst 729 742 743 781 804
subst 731 175 88 740 805
subst 729 89 17 730 806
mp 726 727 807
intro 808
mp 724 201 809
intro 810
gen 811
mp 93 201 812
intro 813
dne 814
mp 720 201 815
intro 816
gen 817
mp 93 201 818
intro 819
dne 820
intro 821
intro 822
gen 823
gen 824
gen 825
mp 107 716 826
intro 827
* 69 116
* 5 116
* 17 830
= 829 831
imp 84 832
all 833
* 59 0
* 1 0
* 5 836
= 835 837
ind 84
* 69 0
= 840 1
= 0 1
* 5 0
* 17 0
= 844 70
= 1 843
mul0 1
law 847
refl 836
law 849
subst 846 836 0 848 850
refl 843
law 852
subst 845 0 836 851 853
= 1 844
mul0 5
law 856
subst 855 843 0 857 853
subst 842 843 837 854 858
mul0 59
law 860
subst 841 0 837 859 861
mp 838 839 862
* 88 17
* 864 6
= 865 1
+ 82 69
* 864 5
+ 868 864
= 869 1
+ 83 69
* 88 69
+ 872 864
= 873 1
+ 59 5
* 17 875
+ 69 17
* 88 877
* 88 1
= 878 879
* 17 6
= 1 881
mulS 5 1
law 883
refl 830
law 885
subst 882 830 875 884 886
refl 876
law 888
subst 880 875 830 887 889
= 1 878
+ 69 1
* 88 892
+ 872 879
= 893 894
* 156 8
* 156 5
* 156 1
+ 897 898
= 896 899
all 900
spec 74 17 201
spec 901 59 902
spec 895 5 903
subst 891 876 871 904 889
subst 874 876 831 890 905
+ 1 864
= 869 907
refl 867
law 909
subst 908 82 83 201 910
subst 870 871 831 906 911
mulS 69 1
law 913
subst 866 867 831 912 914
intro 915
gen 916
mp 834 863 917
gen 918
gen 919
mp 87 828 920
intro 921
* 160 5
= 923 1
* 1 18
* 5 160
= 926 1
* 1 17
+ 928 64
* 5 88
* 5 17
+ 930 931
= 932 1
+ 70 64
* 88 5
+ 935 931
+ 935 1
= 936 937
spec 66 1 201
spec 65 5 939
refl 934
law 941
subst 938 64 59 940 942
+ 1 931
= 932 944
spec 65 17 939
refl 929
law 947
subst 945 928 70 946 948
subst 933 934 77 943 949
* 5 89
+ 930 59
= 951 952
spec 74 1 201
spec 73 17 954
spec 953 5 955
subst 927 929 77 950 956
* 160 1
* 1 160
= 958 959
spec 66 18 201
spec 960 1 961
subst 924 925 77 957 962
gen 963
gen 964
gen 965
mp 81 922 966
intro 967
* 17 618
* 17 116
+ 69 970
= 969 971
imp 72 972
all 973
* 5 468
+ 59 843
= 975 976
ind 72
* 17 470
= 979 1
= 69 1
+ 59 0
+ 69 0
= 983 892
refl 982
law 985
subst 984 0 843 858 986
= 1 983
add0 59
law 989
subst 988 982 59 990 986
subst 981 982 976 987 991
= 979 70
refl 975
law 994
subst 993 468 1 474 995
subst 980 59 976 992 996
mp 977 978 997
* 88 632
= 999 1
* 17 9
s 18
* 88 1002
= 1003 1
+ 68 17
* 88 18
+ 1006 88
= 1007 1
+ 71 17
+ 864 935
+ 1010 88
= 1011 1
+ 70 17
+ 69 1013
+ 935 88
+ 864 1015
+ 864 1
= 1016 1017
* 88 6
= 1 1019
mulS 17 1
law 1021
refl 970
law 1023
subst 1020 970 1013 1022 1024
refl 1014
law 1026
subst 1018 1013 970 1025 1027
+ 1010 1
+ 864 937
= 1029 1030
* 156 88
+ 1032 5
+ 1033 1
+ 1032 8
= 1034 1035
all 1036
spec 23 69 201
spec 1037 70 1038
spec 1031 17 1039
subst 1012 1014 971 1028 1040
= 1007 234
refl 1005
law 1043
subst 1042 68 71 201 1044
subst 1008 1009 971 1041 1045
mulS 17 8
law 1047
subst 1004 1005 971 1046 1048
= 999 879
addS 5 1
law 1051
refl 969
law 1053
subst 1050 618 9 1052 1054
subst 1000 1001 971 1049 1055
intro 1056
gen 1057
mp 974 998 1058
gen 1059
gen 1060
mp 75 968 1061
intro 1062
* 116 5
= 830 1064
imp 65 1065
all 1066
= 836 48
ind 65
= 843 1
* 0 5
= 1 1071
spec 49 1 201
refl 48
law 1074
subst 1072 48 0 1073 1075
subst 1070 0 48 1076 848
mp 1068 1069 1077
= 881 1
= 877 1
+ 64 5
* 6 17
= 1 1082
spec 62 1 201
spec 61 5 1084
refl 1064
law 1086
subst 1083 1064 1081 1085 1087
= 877 42
refl 875
law 1090
subst 1089 59 64 201 1091
subst 1080 1081 1064 1088 1092
subst 1079 875 1064 1093 884
intro 1094
gen 1095
mp 1067 1078 1096
gen 1097
mp 67 1063 1098
intro 1099
* 6 116
+ 830 116
= 1101 1102
imp 61 1103
all 1104
* 116 0
+ 836 0
= 1106 1107
ind 61
* 6 0
= 1110 1
+ 843 0
= 1 1112
add0 836
law 1114
refl 1107
law 1116
subst 1113 1107 836 1115 1117
subst 842 836 1107 1118 851
mul0 116
law 1120
subst 1111 0 1107 1119 1121
mp 1108 1109 1122
* 125 6
= 1124 1
+ 58 6
* 125 5
+ 1127 125
= 1128 1
+ 60 6
+ 69 5
+ 1131 125
= 1132 1
+ 60 5
s 1134
+ 1131 17
s 1136
= 1137 1
+ 875 1
s 1139
+ 877 5
s 1141
= 1142 1
+ 875 116
+ 877 6
= 1145 620
refl 1144
law 1147
subst 1146 875 830 887 1148
= 1 1145
addS 875 1
law 1151
subst 1150 1144 1140 1152 1148
subst 1143 1144 1102 1149 1153
= 1137 116
+ 1131 1
+ 892 5
= 1156 1157
+ 864 5
+ 1159 1
+ 1017 5
= 1160 1161
all 1162
spec 29 59 201
spec 1163 1 1164
spec 1158 5 1165
refl 1135
law 1167
subst 1155 1134 1139 1166 1168
subst 1138 1140 1102 1154 1169
addS 60 5
law 1171
subst 1133 1135 1102 1170 1172
= 1128 624
refl 1126
law 1175
subst 1174 58 60 201 1176
subst 1129 1130 1102 1173 1177
mulS 6 1
law 1179
subst 1125 1126 1102 1178 1180
intro 1181
gen 1182
mp 1105 1123 1183
gen 1184
mp 63 1100 1185
intro 1186
* 51 116
= 1188 116
imp 56 1189
all 1190
* 51 0
= 1192 0
ind 56
mul0 51
law 1195
mp 1193 1194 1196
* 51 6
= 1198 1
+ 55 51
* 51 5
+ 1201 51
= 1202 1
+ 55 0
s 1204
+ 1201 0
s 1206
= 1207 1
s 55
s 1201
= 1210 116
refl 1209
law 1212
subst 1211 55 1 201 1213
= 1207 116
add0 55
law 1216
refl 1205
law 1218
subst 1215 1204 55 1217 1219
subst 1208 1209 116 1214 1220
addS 55 0
law 1222
subst 1203 1205 116 1221 1223
mulS 51 1
law 1225
subst 1199 1200 116 1224 1226
intro 1227
gen 1228
mp 1191 1197 1229
mp 57 1187 1230
intro 1231
* 5 51
= 1233 1
+ 836 1
+ 843 5
= 1236 1
spec 3 1 201
= 1236 13
refl 1235
law 1240
subst 1239 836 0 848 1241
subst 1237 2 1 1238 1242
mulS 1 0
law 1244
subst 1234 1235 1 1243 1245
gen 1246
mp 54 1232 1247
intro 1248
* 0 116
= 1250 0
imp 49 1251
all 1252
* 0 0
= 1254 0
ind 49
mul0 0
law 1257
mp 1255 1256 1258
* 0 6
= 1260 1
+ 48 0
+ 1071 0
= 1263 1
add0 48
law 1265
subst 1264 48 0 201 1266
mulS 0 1
law 1268
subst 1261 1262 0 1267 1269
intro 1270
gen 1271
mp 1253 1259 1272
mp 50 1249 1273
intro 1274
= 89 25
imp 1276 295
= 163 8
= 156 5
imp 1278 1279
all 1280
spec 40 17 201
spec 1281 5 1282
spec 1277 1 1283
+ 5 88
= 1285 1
spec 14 5 463
subst 1286 13 8 1287 201
= 89 234
spec 15 17 201
spec 1289 1 1290
subst 255 42 8 1288 1291
mp 36 1284 1292
intro 1293
gen 1294
gen 1295
gen 1296
mp 47 1275 1297
intro 1298
+ 17 116
= 1300 618
imp 1301 37
imp 38 1302
all 1303
= 470 468
imp 1305 123
ind 38
= 552 1
subst 1308 468 1 474 201
subst 168 470 1 1309 641
intro 1310
mp 1306 1307 1311
s 25
= 1313 9
inj 25 8
law 1315
s 143
= 1317 1
+ 88 6
= 1319 1
subst 1320 618 9 1052 201
= 1 1319
addS 17 1
law 1323
refl 1300
law 1325
subst 1322 1300 1313 1324 1326
subst 1318 1300 9 1321 1327
mp 1314 1316 1328
mp 36 201 1329
intro 1330
intro 1331
gen 1332
mp 1304 1312 1333
gen 1334
gen 1335
mp 41 1299 1336
intro 1337
+ 88 18
= 1339 1
+ 160 5
= 1341 1
+ 783 1
+ 17 88
+ 1344 1
+ 17 89
= 1345 1346
spec 769 17 770
spec 1347 1 1348
= 1341 13
spec 1289 5 1290
refl 19
law 1352
subst 1350 18 783 1351 1353
subst 1342 1343 31 1349 1354
= 1 1341
+ 160 1
+ 88 25
= 1357 1358
= 743 725
all 1360
spec 23 17 201
spec 1361 5 1362
spec 1359 1 1363
subst 1356 19 20 1364 1353
subst 1340 19 31 1355 1365
gen 1366
gen 1367
gen 1368
mp 35 1338 1369
intro 1370
+ 17 13
+ 143 17
= 1 1373
spec 1361 1 1362
spec 768 5 1375
refl 26
law 1377
subst 1374 26 1372 1376 1378
= 1339 89
refl 20
law 1381
subst 1380 8 13 652 1382
subst 1340 1372 26 1379 1383
subst 1342 20 26 1384 1364
gen 1385
gen 1386
gen 1387
mp 30 1371 1388
intro 1389
+ 18 116
+ 17 618
= 1391 1392
imp 21 1393
all 1394
+ 8 0
+ 5 468
= 1396 1397
ind 21
+ 18 0
= 1400 1
= 1 470
refl 468
law 1403
subst 1402 468 1 474 1404
refl 8
law 1406
subst 233 1 468 1405 1407
add0 8
law 1409
subst 1401 8 1397 1408 1410
mp 1398 1399 1411
+ 160 6
= 1413 1
s 19
s 1341
= 1416 1
s 20
s 1339
= 1419 1
+ 17 9
+ 88 1002
= 1422 89
= 1 632
subst 1424 618 9 1052 700
refl 1421
law 1426
subst 1423 9 618 1425 1427
= 1 1422
addS 17 8
law 1430
subst 1429 1421 1418 1431 1427
subst 1420 1421 1392 1428 1432
= 1416 116
refl 1415
law 1435
subst 1434 19 20 201 1436
subst 1417 1418 1392 1433 1437
addS 18 1
law 1439
subst 1414 1415 1392 1438 1440
intro 1441
gen 1442
mp 1395 1412 1443
gen 1444
gen 1445
mp 24 1390 1446
intro 1447
+ 116 5
= 618 1449
imp 14 1450
all 1451
= 468 2
ind 14
= 470 1
+ 0 5
= 1 1456
refl 2
law 1458
subst 1457 2 1 1238 1459
subst 1455 1 2 1460 474
mp 1453 1454 1461
= 1002 1
s 13
+ 6 17
= 1 1465
spec 11 1 201
spec 10 5 1467
refl 1449
law 1469
subst 1466 1449 1464 1468 1470
= 1002 116
refl 9
law 1473
subst 1472 8 13 201 1474
subst 1463 1464 1449 1471 1475
subst 633 9 1449 1476 1052
intro 1477
gen 1478
mp 1452 1462 1479
gen 1480
mp 16 1448 1481
intro 1482
+ 6 116
s 618
= 1484 1485
imp 10 1486
all 1487
+ 116 0
= 1489 469
ind 10
+ 6 0
= 1492 1
subst 582 1 468 1405 607
add0 116
law 1495
subst 1493 116 469 1494 1496
mp 1490 1491 1497
+ 125 6
= 1499 1
s 7
s 634
= 1502 1
s 9
s 1002
= 1505 116
refl 1504
law 1507
subst 1506 9 618 1425 1508
= 1502 116
refl 1501
law 1511
subst 1510 7 9 201 1512
subst 1503 1504 1485 1509 1513
addS 6 1
law 1515
subst 1500 1501 1485 1514 1516
intro 1517
gen 1518
mp 1488 1498 1519
gen 1520
mp 12 1483 1521
intro 1522
+ 0 116
= 1524 116
imp 3 1525
all 1526
+ 0 0
= 1528 0
ind 3
add0 0
law 1531
mp 1529 1530 1532
+ 0 6
= 1534 1
s 2
s 1456
= 1537 116
refl 1536
law 1539
subst 1538 2 1 201 1540
addS 0 1
law 1542
subst 1535 1536 116 1541 1543
intro 1544
gen 1545
mp 1527 1533 1546
mp 4 1523 1547"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((((∃ n4 : Nat, ((n1 + n4) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (n3 = 0))) → (n2 = n3)))))))) :=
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
