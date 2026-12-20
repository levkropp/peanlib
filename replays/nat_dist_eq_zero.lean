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
= 0 1
v n2
+ 3 1
= 4 0
bot
imp 5 6
+ 0 1
= 8 3
imp 7 9
z
= 1 11
imp 10 12
all 13
imp 2 14
all 15
all 16"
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
+ 5 0
= 156 1
imp 157 91
+ 1 0
= 159 5
imp 158 160
imp 161 123
imp 123 161
imp 163 91
imp 162 164
imp 165 91
all 166
all 167
+ 17 0
= 169 5
imp 170 91
= 156 17
imp 171 172
imp 96 135
v n4
+ 175 5
= 176 88
imp 177 91
= 143 175
imp 178 179
+ 175 1
= 181 88
imp 182 91
= 89 175
imp 183 184
imp 185 123
imp 180 186
all 187
v n5
+ 189 5
= 190 17
imp 191 91
= 18 189
imp 192 193
+ 189 1
= 195 17
imp 196 91
= 25 189
imp 197 198
imp 199 123
imp 194 200
all 201
all 202
hyp
spec 154 17 204
spec 203 5 205
spec 188 1 206
spec 151 0 207
mp 174 208 204
imp 173 37
imp 37 173
imp 211 91
imp 210 212
+ 88 0
= 214 1
imp 215 91
= 159 88
imp 216 217
= 88 1
imp 218 219
imp 219 218
imp 221 91
imp 220 222
imp 223 91
spec 167 17 204
spec 224 5 225
mp 211 204 204
intro 227
intro 228
mp 213 226 229
intro 230
dne 231
mp 37 232 204
mp 173 209 233
intro 234
gen 235
intro 236
gen 237
gen 238
intro 239
= 17 1
add0 1
law 242
= 1 156
mp 158 204 204
refl 159
law 246
subst 244 159 5 245 247
subst 241 159 1 243 248
mp 123 204 249
intro 250
= 1 169
add0 5
law 253
refl 156
law 255
subst 252 156 5 254 256
subst 241 156 1 204 257
mp 123 204 258
intro 259
mp 158 251 260
intro 261
dne 262
intro 263
mp 162 204 264
= 1 17
refl 5
law 267
subst 266 5 1 204 268
subst 157 1 5 269 243
intro 270
intro 271
mp 163 265 272
intro 273
gen 274
gen 275
mp 168 240 276
intro 277
= 18 25
+ 1 88
= 280 13
= 88 5
imp 281 282
all 283
spec 46 5 204
spec 284 1 285
spec 44 17 286
+ 88 17
= 288 1
= 1 143
refl 25
law 291
subst 290 25 88 204 292
subst 289 88 25 293 204
mp 279 287 294
intro 295
mp 92 204 204
mp 148 296 297
mp 123 204 298
intro 299
= 17 88
= 143 1
= 176 1
subst 303 17 88 204 204
= 143 13
subst 305 17 88 204 292
subst 302 89 88 304 306
mp 148 296 307
intro 308
all 183
imp 310 91
imp 184 91
all 312
imp 313 91
= 181 5
imp 315 91
all 316
imp 317 91
= 8 175
imp 319 91
all 320
imp 321 91
imp 322 219
imp 318 323
spec 141 17 204
spec 324 88 325
spec 312 5 204
mp 146 327 204
intro 328
mp 314 326 329
spec 183 1 204
mp 90 331 204
intro 332
mp 311 330 333
mp 301 309 334
mp 123 204 335
intro 336
mp 92 300 337
intro 338
dne 339
intro 340
mp 145 204 204
mp 146 341 342
mp 123 204 343
intro 344
= 88 17
= 143 89
spec 44 88 286
+ 175 17
= 349 1
= 1 176
refl 89
law 352
subst 351 89 17 204 353
subst 350 17 89 354 204
mp 347 348 355
intro 356
subst 302 88 17 204 204
= 176 13
subst 359 88 17 204 353
subst 303 25 17 358 360
mp 90 357 361
intro 362
= 195 5
imp 364 91
all 365
imp 366 91
= 8 189
imp 368 91
all 369
imp 370 91
= 175 1
imp 371 372
imp 367 373
spec 141 88 204
spec 374 17 375
spec 183 5 204
mp 144 377 204
intro 378
mp 311 376 379
spec 312 1 204
mp 148 381 204
intro 382
mp 314 380 383
mp 346 363 384
intro 385
mp 148 386 297
mp 123 204 387
intro 388
mp 123 204 356
intro 390
mp 92 389 391
intro 392
dne 393
mp 123 204 394
intro 395
mp 145 345 396
intro 397
dne 398
intro 399
intro 400
gen 401
gen 402
gen 403
gen 404
mp 155 278 405
intro 406
= 126 17
imp 408 91
all 409
imp 410 91
spec 112 5 204
s 88
+ 413 1
= 414 17
imp 415 91
all 416
imp 417 91
= 414 5
imp 419 91
all 420
imp 421 91
imp 98 422
imp 418 423
s 175
+ 425 1
= 426 17
imp 427 91
all 428
imp 429 91
= 426 5
imp 431 91
all 432
imp 433 91
imp 98 434
imp 430 435
all 436
spec 106 6 204
spec 437 1 438
spec 424 5 439
imp 241 91
imp 441 422
imp 102 442
spec 133 5 204
spec 443 1 444
mp 98 445 204
mp 124 446 204
mp 130 440 447
mp 138 448 204
mp 411 412 449
intro 450
dne 451
intro 452
intro 453
gen 454
gen 455
mp 142 407 456
intro 457
spec 121 1 204
mp 115 459 204
= 426 88
imp 461 91
all 462
imp 463 91
spec 462 1 204
+ 425 5
= 466 1
= 1 88
= 1 349
refl 143
law 470
subst 469 143 17 204 471
refl 17
law 473
subst 468 17 143 472 474
= 466 181
subst 266 5 116 204 268
+ 51 280
+ 88 116
+ 175 6
= 1 480
= 480 1
+ 51 1
+ 88 483
+ 51 5
+ 175 485
= 486 1
+ 51 89
+ 51 176
= 489 483
+ 1 175
= 181 491
spec 15 88 204
spec 492 1 493
refl 488
law 495
subst 490 89 280 494 496
+ 175 483
+ 51 181
= 498 499
+ 189 8
+ 5 195
= 501 502
all 503
spec 34 88 204
spec 504 51 505
spec 500 1 506
subst 487 488 478 497 507
= 480 181
= 6 1
+ 1 51
spec 15 1 204
spec 14 51 512
+ 5 51
= 1 514
= 514 1
s 159
s 156
= 518 116
refl 517
law 520
subst 519 159 1 243 521
addS 1 0
law 523
subst 516 517 116 522 524
refl 511
law 526
subst 515 511 116 525 527
subst 510 511 483 513 528
refl 479
law 530
subst 509 116 483 529 531
subst 482 484 478 508 532
subst 481 479 478 533 531
+ 51 88
+ 535 1
+ 51 175
+ 537 5
= 538 1
+ 537 1
= 540 499
+ 485 1
+ 51 8
= 542 543
all 544
spec 23 51 204
spec 545 88 546
spec 541 1 547
subst 539 488 478 497 548
= 466 13
= 425 1
+ 88 51
spec 492 51 493
+ 175 51
= 1 554
= 554 1
s 214
+ 175 0
s 558
= 559 116
add0 88
law 561
refl 557
law 563
subst 560 214 88 562 564
addS 88 0
law 566
subst 556 557 413 565 567
refl 552
law 569
subst 555 552 413 568 570
subst 551 552 535 553 571
refl 414
law 573
subst 550 413 535 572 574
subst 467 536 478 549 575
subst 467 478 479 534 576
subst 476 116 5 477 577
subst 467 143 17 475 578
mp 415 465 579
intro 580
mp 464 204 581
intro 582
gen 583
mp 119 460 584
intro 585
dne 586
mp 418 204 587
intro 588
= 88 89
= 1 5
refl 1
law 592
subst 591 1 0 204 593
= 1 214
add0 17
law 596
refl 169
law 598
subst 595 169 17 597 599
subst 590 0 1 594 600
subst 219 25 5 204 601
mp 37 204 602
intro 603
dne 604
mp 418 204 605
intro 606
mp 115 589 607
intro 608
dne 609
mp 418 204 610
intro 611
gen 612
mp 97 204 613
intro 614
dne 615
intro 616
intro 617
gen 618
gen 619
mp 134 458 620
intro 621
= 116 0
imp 623 91
= 6 116
imp 625 91
all 626
imp 627 91
imp 624 628
imp 121 629
all 630
= 0 0
imp 632 91
= 0 116
imp 634 91
all 635
imp 636 91
imp 633 637
ind 121
refl 0
law 640
mp 632 204 641
intro 642
dne 643
intro 644
mp 638 639 645
= 116 116
spec 626 1 204
refl 116
law 649
mp 647 648 650
intro 651
intro 652
intro 653
gen 654
mp 631 646 655
mp 122 622 656
intro 657
nz 1
law 659
+ 5 116
= 661 156
+ 1 6
= 663 159
= 6 0
imp 664 665
+ 1 125
= 667 13
= 125 5
imp 668 669
all 670
spec 46 116 204
spec 671 0 672
spec 666 5 673
+ 17 6
= 675 1
+ 125 5
= 677 1
subst 678 5 156 257 204
+ 51 13
= 1 677
+ 51 17
+ 682 5
= 683 1
+ 51 18
= 685 483
= 25 42
spec 15 5 204
spec 687 1 688
refl 543
law 690
subst 686 8 13 689 691
+ 682 1
+ 51 25
= 693 694
spec 545 5 546
spec 695 1 696
subst 684 543 680 692 697
= 677 13
= 125 1
spec 687 51 688
+ 17 51
= 1 702
= 702 1
s 169
= 705 116
refl 518
law 707
subst 706 156 5 254 708
addS 5 0
law 710
subst 704 518 6 709 711
refl 514
law 713
subst 703 514 6 712 714
subst 700 514 485 701 715
refl 7
law 717
subst 699 6 485 716 718
subst 678 542 680 698 719
subst 681 7 680 720 718
+ 5 483
+ 17 485
= 723 1
+ 17 483
= 725 694
+ 88 8
+ 5 89
= 727 728
all 729
spec 34 5 204
spec 730 51 731
spec 726 1 732
subst 724 543 680 692 733
= 675 25
refl 661
law 736
subst 735 116 483 529 737
subst 676 722 680 734 738
subst 676 680 7 721 739
subst 676 7 156 679 740
mp 662 674 741
mp 623 660 742
mp 91 204 743
intro 744
gen 745
mp 110 204 746
intro 747
dne 748
intro 749
gen 750
mp 113 658 751
intro 752
= 181 17
imp 754 91
all 755
imp 756 91
= 195 88
imp 758 91
all 759
imp 760 91
+ 175 8
= 762 17
spec 759 8 204
+ 189 18
= 765 1
subst 468 17 89 354 474
= 765 13
= 1 175
+ 189 17
= 1 770
refl 176
law 772
subst 771 176 88 204 773
refl 88
law 775
subst 769 88 176 774 776
+ 5 175
+ 1 778
+ 176 1
+ 770 5
= 1 781
= 781 1
+ 778 1
+ 17 189
+ 785 5
= 786 1
+ 5 491
spec 730 1 731
spec 32 175 789
+ 5 181
+ 17 190
= 792 25
+ 1 189
= 195 794
spec 15 175 204
spec 795 1 796
refl 791
law 798
subst 793 181 491 797 799
+ 785 1
+ 17 195
= 801 802
+ 143 1
= 804 727
all 805
spec 23 5 204
spec 806 175 807
spec 803 1 808
subst 787 791 788 800 809
subst 787 788 779 790 810
= 781 13
spec 795 5 796
refl 780
law 814
subst 812 176 778 813 815
subst 783 784 779 811 816
subst 782 780 779 817 815
+ 175 13
+ 5 17
+ 189 820
= 821 1
+ 1 176
+ 5 770
= 824 8
refl 823
law 826
subst 825 176 778 813 827
v n6
+ 829 8
+ 829 1
+ 5 831
= 830 832
all 833
spec 34 175 204
spec 834 1 835
spec 503 5 836
subst 822 823 779 828 837
= 765 195
refl 762
law 840
subst 839 8 13 689 841
subst 766 819 779 838 842
subst 766 779 780 818 843
subst 768 176 88 777 844
subst 766 89 17 767 845
mp 763 764 846
intro 847
mp 761 204 848
intro 849
gen 850
mp 93 204 851
intro 852
dne 853
mp 757 204 854
intro 855
gen 856
mp 93 204 857
intro 858
dne 859
intro 860
intro 861
gen 862
gen 863
gen 864
mp 107 753 865
intro 866
* 69 116
* 5 116
* 17 869
= 868 870
imp 84 871
all 872
* 59 0
* 1 0
* 5 875
= 874 876
ind 84
* 69 0
= 879 1
= 0 1
* 5 0
* 17 0
= 883 70
= 1 882
mul0 1
law 886
refl 875
law 888
subst 885 875 0 887 889
refl 882
law 891
subst 884 0 875 890 892
= 1 883
mul0 5
law 895
subst 894 882 0 896 892
subst 881 882 876 893 897
mul0 59
law 899
subst 880 0 876 898 900
mp 877 878 901
* 88 17
* 903 6
= 904 1
+ 82 69
* 903 5
+ 907 903
= 908 1
+ 83 69
* 88 69
+ 911 903
= 912 1
+ 59 5
* 17 914
+ 69 17
* 88 916
* 88 1
= 917 918
* 17 6
= 1 920
mulS 5 1
law 922
refl 869
law 924
subst 921 869 914 923 925
refl 915
law 927
subst 919 914 869 926 928
= 1 917
+ 69 1
* 88 931
+ 911 918
= 932 933
* 175 8
* 175 5
* 175 1
+ 936 937
= 935 938
all 939
spec 74 17 204
spec 940 59 941
spec 934 5 942
subst 930 915 910 943 928
subst 913 915 870 929 944
+ 1 903
= 908 946
refl 906
law 948
subst 947 82 83 204 949
subst 909 910 870 945 950
mulS 69 1
law 952
subst 905 906 870 951 953
intro 954
gen 955
mp 873 902 956
gen 957
gen 958
mp 87 867 959
intro 960
* 288 5
= 962 1
* 1 18
* 5 288
= 965 1
* 1 17
+ 967 64
* 5 88
* 5 17
+ 969 970
= 971 1
+ 70 64
* 88 5
+ 974 970
+ 974 1
= 975 976
spec 66 1 204
spec 65 5 978
refl 973
law 980
subst 977 64 59 979 981
+ 1 970
= 971 983
spec 65 17 978
refl 968
law 986
subst 984 967 70 985 987
subst 972 973 77 982 988
* 5 89
+ 969 59
= 990 991
spec 74 1 204
spec 73 17 993
spec 992 5 994
subst 966 968 77 989 995
* 288 1
* 1 288
= 997 998
spec 66 18 204
spec 999 1 1000
subst 963 964 77 996 1001
gen 1002
gen 1003
gen 1004
mp 81 961 1005
intro 1006
* 17 661
* 17 116
+ 69 1009
= 1008 1010
imp 72 1011
all 1012
* 5 159
+ 59 882
= 1014 1015
ind 72
* 17 156
= 1018 1
= 69 1
+ 59 0
+ 69 0
= 1022 931
refl 1021
law 1024
subst 1023 0 882 897 1025
= 1 1022
add0 59
law 1028
subst 1027 1021 59 1029 1025
subst 1020 1021 1015 1026 1030
= 1018 70
refl 1014
law 1033
subst 1032 159 1 243 1034
subst 1019 59 1015 1031 1035
mp 1016 1017 1036
* 88 675
= 1038 1
* 17 9
s 18
* 88 1041
= 1042 1
+ 68 17
* 88 18
+ 1045 88
= 1046 1
+ 71 17
+ 903 974
+ 1049 88
= 1050 1
+ 70 17
+ 69 1052
+ 974 88
+ 903 1054
+ 903 1
= 1055 1056
* 88 6
= 1 1058
mulS 17 1
law 1060
refl 1009
law 1062
subst 1059 1009 1052 1061 1063
refl 1053
law 1065
subst 1057 1052 1009 1064 1066
+ 1049 1
+ 903 976
= 1068 1069
* 175 88
+ 1071 5
+ 1072 1
+ 1071 8
= 1073 1074
all 1075
spec 23 69 204
spec 1076 70 1077
spec 1070 17 1078
subst 1051 1053 1010 1067 1079
= 1046 280
refl 1044
law 1082
subst 1081 68 71 204 1083
subst 1047 1048 1010 1080 1084
mulS 17 8
law 1086
subst 1043 1044 1010 1085 1087
= 1038 918
addS 5 1
law 1090
refl 1008
law 1092
subst 1089 661 9 1091 1093
subst 1039 1040 1010 1088 1094
intro 1095
gen 1096
mp 1013 1037 1097
gen 1098
gen 1099
mp 75 1007 1100
intro 1101
* 116 5
= 869 1103
imp 65 1104
all 1105
= 875 48
ind 65
= 882 1
* 0 5
= 1 1110
spec 49 1 204
refl 48
law 1113
subst 1111 48 0 1112 1114
subst 1109 0 48 1115 887
mp 1107 1108 1116
= 920 1
= 916 1
+ 64 5
* 6 17
= 1 1121
spec 62 1 204
spec 61 5 1123
refl 1103
law 1125
subst 1122 1103 1120 1124 1126
= 916 42
refl 914
law 1129
subst 1128 59 64 204 1130
subst 1119 1120 1103 1127 1131
subst 1118 914 1103 1132 923
intro 1133
gen 1134
mp 1106 1117 1135
gen 1136
mp 67 1102 1137
intro 1138
* 6 116
+ 869 116
= 1140 1141
imp 61 1142
all 1143
* 116 0
+ 875 0
= 1145 1146
ind 61
* 6 0
= 1149 1
+ 882 0
= 1 1151
add0 875
law 1153
refl 1146
law 1155
subst 1152 1146 875 1154 1156
subst 881 875 1146 1157 890
mul0 116
law 1159
subst 1150 0 1146 1158 1160
mp 1147 1148 1161
* 125 6
= 1163 1
+ 58 6
* 125 5
+ 1166 125
= 1167 1
+ 60 6
+ 69 5
+ 1170 125
= 1171 1
+ 60 5
s 1173
+ 1170 17
s 1175
= 1176 1
+ 914 1
s 1178
+ 916 5
s 1180
= 1181 1
+ 914 116
+ 916 6
= 1184 663
refl 1183
law 1186
subst 1185 914 869 926 1187
= 1 1184
addS 914 1
law 1190
subst 1189 1183 1179 1191 1187
subst 1182 1183 1141 1188 1192
= 1176 116
+ 1170 1
+ 931 5
= 1195 1196
+ 903 5
+ 1198 1
+ 1056 5
= 1199 1200
all 1201
spec 29 59 204
spec 1202 1 1203
spec 1197 5 1204
refl 1174
law 1206
subst 1194 1173 1178 1205 1207
subst 1177 1179 1141 1193 1208
addS 60 5
law 1210
subst 1172 1174 1141 1209 1211
= 1167 667
refl 1165
law 1214
subst 1213 58 60 204 1215
subst 1168 1169 1141 1212 1216
mulS 6 1
law 1218
subst 1164 1165 1141 1217 1219
intro 1220
gen 1221
mp 1144 1162 1222
gen 1223
mp 63 1139 1224
intro 1225
* 51 116
= 1227 116
imp 56 1228
all 1229
* 51 0
= 1231 0
ind 56
mul0 51
law 1234
mp 1232 1233 1235
* 51 6
= 1237 1
+ 55 51
* 51 5
+ 1240 51
= 1241 1
+ 55 0
s 1243
+ 1240 0
s 1245
= 1246 1
s 55
s 1240
= 1249 116
refl 1248
law 1251
subst 1250 55 1 204 1252
= 1246 116
add0 55
law 1255
refl 1244
law 1257
subst 1254 1243 55 1256 1258
subst 1247 1248 116 1253 1259
addS 55 0
law 1261
subst 1242 1244 116 1260 1262
mulS 51 1
law 1264
subst 1238 1239 116 1263 1265
intro 1266
gen 1267
mp 1230 1236 1268
mp 57 1226 1269
intro 1270
* 5 51
= 1272 1
+ 875 1
+ 882 5
= 1275 1
spec 3 1 204
= 1275 13
refl 1274
law 1279
subst 1278 875 0 887 1280
subst 1276 2 1 1277 1281
mulS 1 0
law 1283
subst 1273 1274 1 1282 1284
gen 1285
mp 54 1271 1286
intro 1287
* 0 116
= 1289 0
imp 49 1290
all 1291
* 0 0
= 1293 0
ind 49
mul0 0
law 1296
mp 1294 1295 1297
* 0 6
= 1299 1
+ 48 0
+ 1110 0
= 1302 1
add0 48
law 1304
subst 1303 48 0 204 1305
mulS 0 1
law 1307
subst 1300 1301 0 1306 1308
intro 1309
gen 1310
mp 1292 1298 1311
mp 50 1288 1312
intro 1313
= 89 25
imp 1315 346
= 181 8
= 175 5
imp 1317 1318
all 1319
spec 40 17 204
spec 1320 5 1321
spec 1316 1 1322
+ 5 88
= 1324 1
spec 14 5 512
subst 1325 13 8 1326 204
= 89 280
spec 15 17 204
spec 1328 1 1329
subst 302 42 8 1327 1330
mp 36 1323 1331
intro 1332
gen 1333
gen 1334
gen 1335
mp 47 1314 1336
intro 1337
+ 17 116
= 1339 661
imp 1340 37
imp 38 1341
all 1342
= 156 159
imp 1344 123
ind 38
= 169 1
subst 1347 159 1 243 204
subst 241 156 1 1348 257
intro 1349
mp 1345 1346 1350
s 25
= 1352 9
inj 25 8
law 1354
s 143
= 1356 1
+ 88 6
= 1358 1
subst 1359 661 9 1091 204
= 1 1358
addS 17 1
law 1362
refl 1339
law 1364
subst 1361 1339 1352 1363 1365
subst 1357 1339 9 1360 1366
mp 1353 1355 1367
mp 36 204 1368
intro 1369
intro 1370
gen 1371
mp 1343 1351 1372
gen 1373
gen 1374
mp 41 1338 1375
intro 1376
+ 88 18
= 1378 1
+ 288 5
= 1380 1
+ 820 1
+ 17 88
+ 1383 1
+ 17 89
= 1384 1385
spec 806 17 807
spec 1386 1 1387
= 1380 13
spec 1328 5 1329
refl 19
law 1391
subst 1389 18 820 1390 1392
subst 1381 1382 31 1388 1393
= 1 1380
+ 288 1
+ 88 25
= 1396 1397
= 780 762
all 1399
spec 23 17 204
spec 1400 5 1401
spec 1398 1 1402
subst 1395 19 20 1403 1392
subst 1379 19 31 1394 1404
gen 1405
gen 1406
gen 1407
mp 35 1377 1408
intro 1409
+ 17 13
+ 143 17
= 1 1412
spec 1400 1 1401
spec 805 5 1414
refl 26
law 1416
subst 1413 26 1411 1415 1417
= 1378 89
refl 20
law 1420
subst 1419 8 13 689 1421
subst 1379 1411 26 1418 1422
subst 1381 20 26 1423 1403
gen 1424
gen 1425
gen 1426
mp 30 1410 1427
intro 1428
+ 18 116
+ 17 661
= 1430 1431
imp 21 1432
all 1433
+ 8 0
+ 5 159
= 1435 1436
ind 21
+ 18 0
= 1439 1
subst 244 159 1 243 247
refl 8
law 1442
subst 279 1 159 1441 1443
add0 8
law 1445
subst 1440 8 1436 1444 1446
mp 1437 1438 1447
+ 288 6
= 1449 1
s 19
s 1380
= 1452 1
s 20
s 1378
= 1455 1
+ 17 9
+ 88 1041
= 1458 89
= 1 675
subst 1460 661 9 1091 737
refl 1457
law 1462
subst 1459 9 661 1461 1463
= 1 1458
addS 17 8
law 1466
subst 1465 1457 1454 1467 1463
subst 1456 1457 1431 1464 1468
= 1452 116
refl 1451
law 1471
subst 1470 19 20 204 1472
subst 1453 1454 1431 1469 1473
addS 18 1
law 1475
subst 1450 1451 1431 1474 1476
intro 1477
gen 1478
mp 1434 1448 1479
gen 1480
gen 1481
mp 24 1429 1482
intro 1483
+ 116 5
= 661 1485
imp 14 1486
all 1487
= 159 2
ind 14
+ 0 5
= 1 1491
refl 2
law 1493
subst 1492 2 1 1277 1494
subst 157 1 2 1495 243
mp 1489 1490 1496
= 1041 1
s 13
+ 6 17
= 1 1500
spec 11 1 204
spec 10 5 1502
refl 1485
law 1504
subst 1501 1485 1499 1503 1505
= 1041 116
refl 9
law 1508
subst 1507 8 13 204 1509
subst 1498 1499 1485 1506 1510
subst 676 9 1485 1511 1091
intro 1512
gen 1513
mp 1488 1497 1514
gen 1515
mp 16 1484 1516
intro 1517
+ 6 116
s 661
= 1519 1520
imp 10 1521
all 1522
+ 116 0
= 1524 517
ind 10
+ 6 0
= 1527 1
subst 625 1 159 1441 650
add0 116
law 1530
subst 1528 116 517 1529 1531
mp 1525 1526 1532
+ 125 6
= 1534 1
s 7
s 677
= 1537 1
s 9
s 1041
= 1540 116
refl 1539
law 1542
subst 1541 9 661 1461 1543
= 1537 116
refl 1536
law 1546
subst 1545 7 9 204 1547
subst 1538 1539 1520 1544 1548
addS 6 1
law 1550
subst 1535 1536 1520 1549 1551
intro 1552
gen 1553
mp 1523 1533 1554
gen 1555
mp 12 1518 1556
intro 1557
+ 0 116
= 1559 116
imp 3 1560
all 1561
+ 0 0
= 1563 0
ind 3
add0 0
law 1566
mp 1564 1565 1567
+ 0 6
= 1569 1
s 2
s 1491
= 1572 116
refl 1571
law 1574
subst 1573 2 1 204 1575
addS 0 1
law 1577
subst 1570 1571 116 1576 1578
intro 1579
gen 1580
mp 1562 1568 1581
mp 4 1558 1582"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((n0 = n1) → (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((n0 = n1) → (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (n2 = 0)))))) :=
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
