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
* 0 1
v n1
+ 2 3
v n2
* 0 5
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
* 0 13
= 3 20
imp 19 21
imp 12 22
all 23
all 24
all 25
all 26
all 27"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
v n3
+ 69 1
= 70 17
bot
imp 71 72
all 73
imp 74 72
= 25 5
imp 76 72
all 77
imp 78 72
= 70 5
imp 80 72
all 81
imp 82 72
imp 79 83
imp 75 84
all 85
all 86
all 87
= 7 5
imp 89 72
all 90
imp 91 72
imp 92 72
all 93
= 1 0
imp 95 72
s 1
= 5 97
imp 98 72
all 99
imp 100 72
imp 96 101
all 102
= 5 1
imp 104 72
s 17
+ 106 1
= 107 5
imp 108 72
all 109
imp 110 72
imp 105 111
imp 79 112
all 113
all 114
= 8 17
imp 116 72
all 117
imp 118 72
imp 119 104
imp 79 120
all 121
all 122
+ 69 5
= 124 17
imp 125 72
= 18 69
imp 126 127
= 25 69
imp 73 129
imp 130 104
imp 128 131
all 132
all 133
all 134
all 135
v n4
* 137 69
* 137 1
+ 138 139
* 137 17
= 140 141
imp 142 72
+ 141 139
= 144 138
imp 143 145
+ 138 5
= 147 141
imp 148 72
+ 141 5
= 150 138
imp 149 151
v n5
* 153 137
+ 154 17
* 153 69
= 155 156
imp 157 72
+ 156 17
= 159 154
imp 158 160
+ 154 1
= 162 156
imp 163 72
+ 156 1
= 165 154
imp 164 166
= 17 1
imp 167 168
imp 161 169
v n6
* 171 153
+ 172 5
* 171 137
= 173 174
imp 175 72
+ 174 5
= 177 172
imp 176 178
+ 172 1
= 180 174
imp 181 72
+ 174 1
= 183 172
imp 182 184
imp 185 104
imp 179 186
all 187
v n7
* 189 171
+ 190 5
= 191 17
imp 192 72
= 18 190
imp 193 194
+ 190 1
= 196 17
imp 197 72
= 25 190
imp 198 199
imp 200 104
imp 195 201
all 202
all 203
hyp
spec 135 138 205
spec 204 141 206
spec 188 5 207
spec 170 139 208
mp 152 209 205
* 153 5
+ 156 211
= 212 1
* 137 25
* 153 124
* 153 1
= 215 216
mp 73 205 205
refl 214
law 219
subst 217 25 69 218 220
* 1 137
* 17 137
+ 222 223
= 1 215
= 215 1
* 137 42
+ 5 69
* 153 228
= 229 1
+ 139 141
+ 211 156
= 232 1
+ 222 141
* 5 153
+ 235 156
+ 235 1
= 236 237
* 1 153
= 216 239
spec 59 137 205
spec 240 17 241
refl 234
law 243
subst 238 141 223 242 244
+ 1 156
= 232 246
spec 240 1 241
refl 231
law 249
subst 247 139 222 248 250
subst 233 234 224 245 251
* 153 8
+ 211 216
= 253 254
* 171 8
* 171 5
* 171 1
+ 257 258
= 256 259
all 260
spec 67 137 205
spec 261 1 262
spec 255 17 263
subst 230 231 224 252 264
+ 1 69
= 70 266
spec 15 17 205
spec 267 1 268
subst 217 25 42 269 220
subst 226 227 224 265 270
subst 225 214 224 271 220
+ 223 222
* 69 153
+ 274 1
+ 1 274
= 275 276
spec 15 223 205
spec 277 222 278
+ 223 139
+ 274 211
= 281 275
refl 280
law 283
subst 282 139 222 248 284
+ 1 211
= 212 286
refl 144
law 288
subst 287 141 223 242 289
subst 213 280 273 285 290
subst 213 273 224 279 291
subst 213 224 214 272 292
subst 213 214 138 221 293
intro 294
mp 146 205 295
intro 296
+ 154 211
= 298 1
* 137 70
+ 137 5
* 153 301
= 302 216
refl 300
law 304
subst 303 70 17 205 305
* 69 137
+ 222 307
= 1 302
= 302 1
* 137 266
+ 5 137
* 153 312
= 313 1
+ 139 138
+ 211 154
= 316 1
+ 222 138
+ 235 154
= 319 237
spec 240 69 241
refl 318
law 322
subst 320 138 307 321 323
+ 1 154
= 316 325
refl 315
law 327
subst 326 139 222 248 328
subst 317 318 308 324 329
spec 255 69 263
subst 314 315 308 330 331
+ 137 1
+ 1 137
= 333 334
spec 15 69 205
spec 335 1 336
subst 303 70 266 337 305
subst 310 311 308 332 338
subst 309 300 308 339 305
+ 307 222
* 137 153
+ 342 1
+ 1 342
= 343 344
spec 15 307 205
spec 345 222 346
+ 307 139
+ 342 211
= 349 343
refl 348
law 351
subst 350 139 222 248 352
= 298 286
refl 140
law 355
subst 354 138 307 321 356
subst 299 348 341 353 357
subst 299 341 308 347 358
subst 299 308 300 340 359
subst 299 300 141 306 360
mp 142 205 361
intro 362
dne 363
intro 364
mp 146 205 365
intro 366
mp 73 297 367
intro 368
dne 369
mp 146 210 370
intro 371
intro 372
gen 373
gen 374
gen 375
gen 376
gen 377
intro 378
= 18 25
= 266 13
= 69 5
imp 381 382
all 383
spec 46 5 205
spec 384 1 385
spec 44 17 386
+ 69 17
= 388 1
= 1 124
refl 25
law 391
subst 390 25 69 205 392
subst 389 69 25 393 205
mp 380 387 394
intro 395
mp 129 396 218
mp 104 205 397
intro 398
= 17 69
= 124 1
= 301 1
subst 402 17 69 205 205
= 124 13
subst 404 17 69 205 392
subst 401 70 69 403 405
mp 129 396 406
intro 407
= 333 69
imp 409 72
all 410
imp 411 72
= 70 137
imp 413 72
all 414
imp 415 72
= 333 5
imp 417 72
all 418
imp 419 72
= 8 137
imp 421 72
all 422
imp 423 72
= 69 1
imp 424 425
imp 420 426
spec 122 17 205
spec 427 69 428
spec 414 5 205
mp 127 430 205
intro 431
mp 416 429 432
spec 410 1 205
mp 71 434 205
intro 435
mp 412 433 436
mp 400 408 437
mp 104 205 438
intro 439
mp 73 399 440
intro 441
dne 442
intro 443
mp 126 205 205
mp 127 444 445
mp 104 205 446
intro 447
= 69 17
= 124 70
spec 44 69 386
+ 137 17
= 452 1
= 1 301
refl 70
law 455
subst 454 70 17 205 456
subst 453 17 70 457 205
mp 450 451 458
intro 459
subst 401 69 17 205 205
= 301 13
subst 462 69 17 205 456
subst 402 25 17 461 463
mp 71 460 464
intro 465
+ 153 1
= 467 5
imp 468 72
all 469
imp 470 72
= 8 153
imp 472 72
all 473
imp 474 72
= 137 1
imp 475 476
imp 471 477
spec 122 69 205
spec 478 17 479
spec 410 5 205
mp 125 481 205
intro 482
mp 412 480 483
spec 414 1 205
mp 129 485 205
intro 486
mp 416 484 487
mp 449 466 488
intro 489
mp 129 490 218
mp 104 205 491
intro 492
mp 104 205 459
intro 494
mp 73 493 495
intro 496
dne 497
mp 104 205 498
intro 499
mp 126 448 500
intro 501
dne 502
intro 503
intro 504
gen 505
gen 506
gen 507
gen 508
mp 136 379 509
intro 510
= 107 17
imp 512 72
all 513
imp 514 72
spec 93 5 205
s 69
+ 517 1
= 518 17
imp 519 72
all 520
imp 521 72
= 518 5
imp 523 72
all 524
imp 525 72
imp 79 526
imp 522 527
s 137
+ 529 1
= 530 17
imp 531 72
all 532
imp 533 72
= 530 5
imp 535 72
all 536
imp 537 72
imp 79 538
imp 534 539
all 540
spec 87 6 205
spec 541 1 542
spec 528 5 543
imp 168 72
imp 545 526
imp 83 546
spec 114 5 205
spec 547 1 548
mp 79 549 205
mp 105 550 205
mp 111 544 551
mp 119 552 205
mp 515 516 553
intro 554
dne 555
intro 556
intro 557
gen 558
gen 559
mp 123 511 560
intro 561
spec 102 1 205
mp 96 563 205
= 530 69
imp 565 72
all 566
imp 567 72
spec 566 1 205
+ 529 5
= 570 1
= 1 69
= 1 452
refl 124
law 574
subst 573 124 17 205 575
refl 17
law 577
subst 572 17 124 576 578
= 570 333
= 1 17
refl 5
law 582
subst 581 5 97 205 583
s 0
+ 585 266
+ 69 97
+ 137 6
= 1 588
= 588 1
+ 585 1
+ 69 591
+ 585 5
+ 137 593
= 594 1
+ 585 70
+ 585 301
= 597 591
refl 596
law 599
subst 598 70 266 337 600
+ 137 591
+ 585 333
= 602 603
+ 153 8
+ 5 467
= 605 606
all 607
spec 34 69 205
spec 608 585 609
spec 604 1 610
subst 595 596 586 601 611
= 588 333
= 6 1
+ 1 585
spec 15 1 205
spec 14 585 616
+ 5 585
= 1 618
= 618 1
+ 1 0
s 621
+ 5 0
s 623
= 624 97
add0 1
law 626
refl 622
law 628
subst 625 621 1 627 629
addS 1 0
law 631
subst 620 622 97 630 632
refl 615
law 634
subst 619 615 97 633 635
subst 614 615 591 617 636
refl 587
law 638
subst 613 97 591 637 639
subst 590 592 586 612 640
subst 589 587 586 641 639
+ 585 69
+ 643 1
+ 585 137
+ 645 5
= 646 1
+ 645 1
= 648 603
+ 593 1
+ 585 8
= 650 651
all 652
spec 23 585 205
spec 653 69 654
spec 649 1 655
subst 647 596 586 601 656
= 570 13
= 529 1
+ 69 585
spec 335 585 336
+ 137 585
= 1 662
= 662 1
+ 69 0
s 665
+ 137 0
s 667
= 668 97
add0 69
law 670
refl 666
law 672
subst 669 665 69 671 673
addS 69 0
law 675
subst 664 666 517 674 676
refl 660
law 678
subst 663 660 517 677 679
subst 659 660 643 661 680
refl 518
law 682
subst 658 517 643 681 683
subst 571 644 586 657 684
subst 571 586 587 642 685
subst 580 97 5 584 686
subst 571 124 17 579 687
mp 519 569 688
intro 689
mp 568 205 690
intro 691
gen 692
mp 100 564 693
intro 694
dne 695
mp 522 205 696
intro 697
= 69 70
= 1 5
refl 1
law 701
subst 700 1 0 205 702
= 1 665
+ 17 0
add0 17
law 706
refl 705
law 708
subst 704 705 17 707 709
subst 699 0 1 703 710
subst 425 25 5 205 711
mp 37 205 712
intro 713
dne 714
mp 522 205 715
intro 716
mp 96 698 717
intro 718
dne 719
mp 522 205 720
intro 721
gen 722
mp 78 205 723
intro 724
dne 725
intro 726
intro 727
gen 728
gen 729
mp 115 562 730
intro 731
= 97 0
imp 733 72
= 6 97
imp 735 72
all 736
imp 737 72
imp 734 738
imp 102 739
all 740
= 0 0
imp 742 72
= 0 97
imp 744 72
all 745
imp 746 72
imp 743 747
ind 102
refl 0
law 750
mp 742 205 751
intro 752
dne 753
intro 754
mp 748 749 755
= 97 97
spec 736 1 205
refl 97
law 759
mp 757 758 760
intro 761
intro 762
intro 763
gen 764
mp 741 756 765
mp 103 732 766
intro 767
nz 1
law 769
+ 5 97
= 771 623
+ 1 6
= 773 621
= 6 0
imp 774 775
+ 1 106
= 777 13
= 106 5
imp 778 779
all 780
spec 46 97 205
spec 781 0 782
spec 776 5 783
+ 17 6
= 785 1
+ 106 5
= 787 1
= 1 705
add0 5
law 790
refl 623
law 792
subst 789 623 5 791 793
subst 788 5 623 794 205
+ 585 13
= 1 787
+ 585 17
+ 798 5
= 799 1
+ 585 18
= 801 591
= 25 42
spec 15 5 205
spec 803 1 804
refl 651
law 806
subst 802 8 13 805 807
+ 798 1
+ 585 25
= 809 810
spec 653 5 654
spec 811 1 812
subst 800 651 796 808 813
= 787 13
= 106 1
spec 803 585 804
+ 17 585
= 1 818
= 818 1
s 705
= 821 97
refl 624
law 823
subst 822 623 5 791 824
addS 5 0
law 826
subst 820 624 6 825 827
refl 618
law 829
subst 819 618 6 828 830
subst 816 618 593 817 831
refl 7
law 833
subst 815 6 593 832 834
subst 788 650 796 814 835
subst 797 7 796 836 834
+ 5 591
+ 17 593
= 839 1
+ 17 591
= 841 810
+ 69 8
+ 5 70
= 843 844
all 845
spec 34 5 205
spec 846 585 847
spec 842 1 848
subst 840 651 796 808 849
= 785 25
refl 771
law 852
subst 851 97 591 637 853
subst 786 838 796 850 854
subst 786 796 7 837 855
subst 786 7 623 795 856
mp 772 784 857
mp 733 770 858
mp 72 205 859
intro 860
gen 861
mp 91 205 862
intro 863
dne 864
intro 865
gen 866
mp 94 768 867
intro 868
= 333 17
imp 870 72
all 871
imp 872 72
= 467 69
imp 874 72
all 875
imp 876 72
+ 137 8
= 878 17
spec 875 8 205
+ 153 18
= 881 1
subst 572 17 70 457 578
= 881 13
= 1 137
+ 153 17
= 1 886
refl 301
law 888
subst 887 301 69 205 889
refl 69
law 891
subst 885 69 301 890 892
+ 1 312
+ 301 1
+ 886 5
= 1 896
= 896 1
+ 312 1
+ 17 153
+ 900 5
= 901 1
+ 5 334
spec 846 1 847
spec 32 137 904
+ 5 333
+ 153 5
+ 17 907
= 908 25
+ 1 153
= 467 910
spec 15 137 205
spec 911 1 912
refl 906
law 914
subst 909 333 334 913 915
+ 900 1
+ 17 467
= 917 918
+ 124 1
= 920 843
all 921
spec 23 5 205
spec 922 137 923
spec 919 1 924
subst 902 906 903 916 925
subst 902 903 894 905 926
= 896 13
spec 911 5 912
refl 895
law 930
subst 928 301 312 929 931
subst 898 899 894 927 932
subst 897 895 894 933 931
+ 137 13
+ 5 17
+ 153 936
= 937 1
+ 1 301
+ 5 886
= 940 8
refl 939
law 942
subst 941 301 312 929 943
+ 171 8
+ 171 1
+ 5 946
= 945 947
all 948
spec 34 137 205
spec 949 1 950
spec 607 5 951
subst 938 939 894 944 952
= 881 467
refl 878
law 955
subst 954 8 13 805 956
subst 882 935 894 953 957
subst 882 894 895 934 958
subst 884 301 69 893 959
subst 882 70 17 883 960
mp 879 880 961
intro 962
mp 877 205 963
intro 964
gen 965
mp 74 205 966
intro 967
dne 968
mp 873 205 969
intro 970
gen 971
mp 74 205 972
intro 973
dne 974
intro 975
intro 976
gen 977
gen 978
gen 979
mp 88 869 980
intro 981
* 17 771
* 17 97
+ 62 984
= 983 985
imp 65 986
all 987
* 5 621
* 5 0
+ 52 990
= 989 991
ind 65
* 17 623
= 994 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 998 999
* 17 0
= 1 1001
mul0 5
law 1003
refl 990
law 1005
subst 1002 990 0 1004 1006
refl 997
law 1008
subst 1000 0 990 1007 1009
= 1 998
add0 52
law 1012
subst 1011 997 52 1013 1009
subst 996 997 991 1010 1014
= 994 63
refl 989
law 1017
subst 1016 621 1 627 1018
subst 995 52 991 1015 1019
mp 992 993 1020
* 69 785
= 1022 1
* 17 9
s 18
* 69 1025
= 1026 1
+ 61 17
* 69 18
+ 1029 69
= 1030 1
+ 64 17
* 69 17
* 69 5
+ 1033 1034
+ 1035 69
= 1036 1
+ 63 17
+ 62 1038
+ 1034 69
+ 1033 1040
+ 1033 1
= 1041 1042
* 69 6
= 1 1044
mulS 17 1
law 1046
refl 984
law 1048
subst 1045 984 1038 1047 1049
refl 1039
law 1051
subst 1043 1038 984 1050 1052
+ 1035 1
+ 1034 1
+ 1033 1055
= 1054 1056
+ 147 1
+ 138 8
= 1058 1059
all 1060
spec 23 62 205
spec 1061 63 1062
spec 1057 17 1063
subst 1037 1039 985 1053 1064
= 1030 266
refl 1028
law 1067
subst 1066 61 64 205 1068
subst 1031 1032 985 1065 1069
mulS 17 8
law 1071
subst 1027 1028 985 1070 1072
* 69 1
= 1022 1074
addS 5 1
law 1076
refl 983
law 1078
subst 1075 771 9 1077 1079
subst 1023 1024 985 1073 1080
intro 1081
gen 1082
mp 988 1021 1083
gen 1084
gen 1085
mp 68 982 1086
intro 1087
* 5 97
* 97 5
= 1089 1090
imp 58 1091
all 1092
* 1 0
= 1094 48
ind 58
= 990 1
* 0 5
= 1 1098
spec 49 1 205
refl 48
law 1101
subst 1099 48 0 1100 1102
mul0 1
law 1104
subst 1097 0 48 1103 1105
mp 1095 1096 1106
* 17 6
= 1108 1
+ 52 5
+ 62 17
= 1111 1
+ 57 5
* 6 17
= 1 1114
spec 55 1 205
spec 54 5 1116
refl 1090
law 1118
subst 1115 1090 1113 1117 1119
= 1111 42
refl 1110
law 1122
subst 1121 52 57 205 1123
subst 1112 1113 1090 1120 1124
mulS 5 1
law 1126
subst 1109 1110 1090 1125 1127
intro 1128
gen 1129
mp 1093 1107 1130
gen 1131
mp 60 1088 1132
intro 1133
* 6 97
+ 1089 97
= 1135 1136
imp 54 1137
all 1138
* 97 0
+ 1094 0
= 1140 1141
ind 54
* 6 0
= 1144 1
= 0 1
+ 990 0
= 1 1147
add0 1094
law 1149
refl 1141
law 1151
subst 1148 1141 1094 1150 1152
= 1 990
refl 1094
law 1155
subst 1154 1094 0 1105 1156
subst 1146 1094 1141 1153 1157
mul0 97
law 1159
subst 1145 0 1141 1158 1160
mp 1142 1143 1161
* 106 6
= 1163 1
+ 51 6
* 106 5
+ 1166 106
= 1167 1
+ 53 6
+ 62 5
+ 1170 106
= 1171 1
+ 53 5
s 1173
+ 1170 17
s 1175
= 1176 1
+ 1110 1
s 1178
+ 1111 5
s 1180
= 1181 1
+ 1110 97
+ 1111 6
= 1184 773
= 1 1108
refl 1089
law 1187
subst 1186 1089 1110 1127 1188
refl 1183
law 1190
subst 1185 1110 1089 1189 1191
= 1 1184
addS 1110 1
law 1194
subst 1193 1183 1179 1195 1191
subst 1182 1183 1136 1192 1196
= 1176 97
+ 1170 1
+ 999 5
= 1199 1200
+ 1033 5
+ 1202 1
+ 1042 5
= 1203 1204
all 1205
spec 29 52 205
spec 1206 1 1207
spec 1201 5 1208
refl 1174
law 1210
subst 1198 1173 1178 1209 1211
subst 1177 1179 1136 1197 1212
addS 53 5
law 1214
subst 1172 1174 1136 1213 1215
= 1167 777
refl 1165
law 1218
subst 1217 51 53 205 1219
subst 1168 1169 1136 1216 1220
mulS 6 1
law 1222
subst 1164 1165 1136 1221 1223
intro 1224
gen 1225
mp 1139 1162 1226
gen 1227
mp 56 1134 1228
intro 1229
* 0 97
= 1231 0
imp 49 1232
all 1233
* 0 0
= 1235 0
ind 49
mul0 0
law 1238
mp 1236 1237 1239
* 0 6
= 1241 1
+ 48 0
+ 1098 0
= 1244 1
add0 48
law 1246
subst 1245 48 0 205 1247
mulS 0 1
law 1249
subst 1242 1243 0 1248 1250
intro 1251
gen 1252
mp 1234 1240 1253
mp 50 1230 1254
intro 1255
= 70 25
imp 1257 449
= 333 8
= 137 5
imp 1259 1260
all 1261
spec 40 17 205
spec 1262 5 1263
spec 1258 1 1264
= 228 1
spec 14 5 616
subst 1266 13 8 1267 205
subst 401 42 8 1268 269
mp 36 1265 1269
intro 1270
gen 1271
gen 1272
gen 1273
mp 47 1256 1274
intro 1275
+ 17 97
= 1277 771
imp 1278 37
imp 38 1279
all 1280
= 623 621
imp 1282 104
ind 38
= 705 1
subst 1285 621 1 627 205
subst 168 623 1 1286 794
intro 1287
mp 1283 1284 1288
s 25
= 1290 9
inj 25 8
law 1292
s 124
= 1294 1
+ 69 6
= 1296 1
subst 1297 771 9 1077 205
= 1 1296
addS 17 1
law 1300
refl 1277
law 1302
subst 1299 1277 1290 1301 1303
subst 1295 1277 9 1298 1304
mp 1291 1293 1305
mp 36 205 1306
intro 1307
intro 1308
gen 1309
mp 1281 1289 1310
gen 1311
gen 1312
mp 41 1276 1313
intro 1314
+ 69 18
= 1316 1
+ 388 5
= 1318 1
+ 936 1
+ 17 69
+ 1321 1
+ 17 70
= 1322 1323
spec 922 17 923
spec 1324 1 1325
= 1318 13
spec 267 5 268
refl 19
law 1329
subst 1327 18 936 1328 1330
subst 1319 1320 31 1326 1331
= 1 1318
+ 388 1
+ 69 25
= 1334 1335
= 895 878
all 1337
spec 23 17 205
spec 1338 5 1339
spec 1336 1 1340
subst 1333 19 20 1341 1330
subst 1317 19 31 1332 1342
gen 1343
gen 1344
gen 1345
mp 35 1315 1346
intro 1347
+ 17 13
+ 124 17
= 1 1350
spec 1338 1 1339
spec 921 5 1352
refl 26
law 1354
subst 1351 26 1349 1353 1355
= 1316 70
refl 20
law 1358
subst 1357 8 13 805 1359
subst 1317 1349 26 1356 1360
subst 1319 20 26 1361 1341
gen 1362
gen 1363
gen 1364
mp 30 1348 1365
intro 1366
+ 18 97
+ 17 771
= 1368 1369
imp 21 1370
all 1371
+ 8 0
+ 5 621
= 1373 1374
ind 21
+ 18 0
= 1377 1
= 1 623
refl 621
law 1380
subst 1379 621 1 627 1381
refl 8
law 1383
subst 380 1 621 1382 1384
add0 8
law 1386
subst 1378 8 1374 1385 1387
mp 1375 1376 1388
+ 388 6
= 1390 1
s 19
s 1318
= 1393 1
s 20
s 1316
= 1396 1
+ 17 9
+ 69 1025
= 1399 70
= 1 785
subst 1401 771 9 1077 853
refl 1398
law 1403
subst 1400 9 771 1402 1404
= 1 1399
addS 17 8
law 1407
subst 1406 1398 1395 1408 1404
subst 1397 1398 1369 1405 1409
= 1393 97
refl 1392
law 1412
subst 1411 19 20 205 1413
subst 1394 1395 1369 1410 1414
addS 18 1
law 1416
subst 1391 1392 1369 1415 1417
intro 1418
gen 1419
mp 1372 1389 1420
gen 1421
gen 1422
mp 24 1367 1423
intro 1424
+ 97 5
= 771 1426
imp 14 1427
all 1428
= 621 2
ind 14
= 623 1
+ 0 5
= 1 1433
spec 3 1 205
refl 2
law 1436
subst 1434 2 1 1435 1437
subst 1432 1 2 1438 627
mp 1430 1431 1439
= 1025 1
s 13
+ 6 17
= 1 1443
spec 11 1 205
spec 10 5 1445
refl 1426
law 1447
subst 1444 1426 1442 1446 1448
= 1025 97
refl 9
law 1451
subst 1450 8 13 205 1452
subst 1441 1442 1426 1449 1453
subst 786 9 1426 1454 1077
intro 1455
gen 1456
mp 1429 1440 1457
gen 1458
mp 16 1425 1459
intro 1460
+ 6 97
s 771
= 1462 1463
imp 10 1464
all 1465
+ 97 0
= 1467 622
ind 10
+ 6 0
= 1470 1
subst 735 1 621 1382 760
add0 97
law 1473
subst 1471 97 622 1472 1474
mp 1468 1469 1475
+ 106 6
= 1477 1
s 7
s 787
= 1480 1
s 9
s 1025
= 1483 97
refl 1482
law 1485
subst 1484 9 771 1402 1486
= 1480 97
refl 1479
law 1489
subst 1488 7 9 205 1490
subst 1481 1482 1463 1487 1491
addS 6 1
law 1493
subst 1478 1479 1463 1492 1494
intro 1495
gen 1496
mp 1466 1476 1497
gen 1498
mp 12 1461 1499
intro 1500
+ 0 97
= 1502 97
imp 3 1503
all 1504
+ 0 0
= 1506 0
ind 3
add0 0
law 1509
mp 1507 1508 1510
+ 0 6
= 1512 1
s 2
s 1433
= 1515 97
refl 1514
law 1517
subst 1516 2 1 205 1518
addS 0 1
law 1520
subst 1513 1514 97 1519 1521
intro 1522
gen 1523
mp 1505 1511 1524
mp 4 1501 1525"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n1) + n3) = (n0 * n2)) → False) → (((n0 * n2) + n3) = (n0 * n1))) → (((((n1 + n4) = n2) → False) → ((n2 + n4) = n1)) → (n3 = (n0 * n4))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n1) + n3) = (n0 * n2)) → False) → (((n0 * n2) + n3) = (n0 * n1))) → (((((n1 + n4) = n2) → False) → ((n2 + n4) = n1)) → (n3 = (n0 * n4))))))))) :=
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
