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
* 5 1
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
* 13 1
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
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
v n3
+ 75 1
= 76 17
bot
imp 77 78
all 79
imp 80 78
= 25 5
imp 82 78
all 83
imp 84 78
= 76 5
imp 86 78
all 87
imp 88 78
imp 85 89
imp 81 90
all 91
all 92
all 93
= 7 5
imp 95 78
all 96
imp 97 78
imp 98 78
all 99
= 1 0
imp 101 78
s 1
= 5 103
imp 104 78
all 105
imp 106 78
imp 102 107
all 108
= 5 1
imp 110 78
s 17
+ 112 1
= 113 5
imp 114 78
all 115
imp 116 78
imp 111 117
imp 85 118
all 119
all 120
= 8 17
imp 122 78
all 123
imp 124 78
imp 125 110
imp 85 126
all 127
all 128
+ 75 5
= 130 17
imp 131 78
= 18 75
imp 132 133
= 25 75
imp 79 135
imp 136 110
imp 134 137
all 138
all 139
all 140
all 141
v n4
* 143 75
* 1 75
+ 144 145
* 17 75
= 146 147
imp 148 78
+ 147 145
= 150 144
imp 149 151
+ 144 5
= 153 147
imp 154 78
+ 147 5
= 156 144
imp 155 157
v n5
* 159 143
+ 160 17
* 75 143
= 161 162
imp 163 78
+ 162 17
= 165 160
imp 164 166
+ 160 1
= 168 162
imp 169 78
+ 162 1
= 171 160
imp 170 172
= 17 1
imp 173 174
imp 167 175
v n6
* 177 159
+ 178 5
* 143 159
= 179 180
imp 181 78
+ 180 5
= 183 178
imp 182 184
+ 178 1
= 186 180
imp 187 78
+ 180 1
= 189 178
imp 188 190
imp 191 110
imp 185 192
all 193
v n7
* 195 177
+ 196 5
= 197 17
imp 198 78
= 18 196
imp 199 200
+ 196 1
= 202 17
imp 203 78
= 25 196
imp 204 205
imp 206 110
imp 201 207
all 208
all 209
hyp
spec 141 144 211
spec 210 147 212
spec 194 5 213
spec 176 145 214
mp 158 215 211
+ 143 1
= 217 17
imp 218 78
* 5 143
+ 162 220
= 221 1
* 25 75
* 130 143
* 1 143
= 224 225
mp 219 211 211
refl 223
law 228
subst 226 25 143 227 229
+ 145 147
= 1 224
= 224 1
* 42 75
+ 5 75
* 235 1
* 75 1
+ 52 237
= 236 238
spec 73 1 211
spec 72 17 240
spec 239 75 241
+ 1 75
= 76 243
spec 15 17 211
spec 244 1 245
subst 226 25 42 246 229
subst 233 234 231 242 247
subst 232 223 231 248 229
+ 1 162
= 171 250
spec 15 147 211
spec 251 145 252
subst 222 231 223 249 253
subst 222 223 144 230 254
intro 255
mp 152 211 256
intro 257
+ 160 220
= 259 1
* 217 75
+ 159 5
* 262 143
= 263 225
refl 261
law 265
subst 264 217 17 211 266
+ 145 162
= 1 263
= 263 1
+ 1 143
* 271 75
+ 5 159
* 273 143
= 274 1
+ 145 144
+ 220 160
+ 220 1
= 277 278
* 159 1
* 1 159
= 280 281
spec 59 143 211
spec 282 75 283
refl 276
law 285
subst 279 144 162 284 286
* 273 1
+ 52 280
= 288 289
spec 72 143 240
spec 290 75 291
subst 275 276 268 287 292
+ 159 1
+ 1 159
= 294 295
spec 15 143 211
spec 296 1 297
subst 264 217 271 298 266
subst 270 272 268 293 299
subst 269 261 268 300 266
+ 162 145
+ 1 180
= 189 303
spec 15 162 211
spec 304 145 305
+ 1 220
= 259 307
refl 146
law 309
subst 308 144 162 284 310
subst 260 302 268 306 311
subst 260 268 261 301 312
subst 260 261 147 267 313
mp 148 211 314
intro 315
dne 316
intro 317
mp 152 211 318
intro 319
mp 219 258 320
intro 321
dne 322
mp 152 216 323
intro 324
intro 325
gen 326
gen 327
gen 328
gen 329
gen 330
intro 331
= 18 25
= 243 13
= 75 5
imp 334 335
all 336
spec 46 5 211
spec 337 1 338
spec 44 17 339
+ 75 17
= 341 1
= 1 130
refl 25
law 344
subst 343 25 75 211 345
subst 342 75 25 346 211
mp 333 340 347
intro 348
mp 79 211 211
mp 135 349 350
mp 110 211 351
intro 352
= 17 75
= 130 1
+ 143 5
= 356 1
subst 357 17 75 211 211
= 130 13
subst 359 17 75 211 345
subst 355 76 75 358 360
mp 135 349 361
intro 362
= 217 75
imp 364 78
all 365
imp 366 78
= 76 143
imp 368 78
all 369
imp 370 78
= 217 5
imp 372 78
all 373
imp 374 78
= 8 143
imp 376 78
all 377
imp 378 78
= 75 1
imp 379 380
imp 375 381
spec 128 17 211
spec 382 75 383
spec 369 5 211
mp 133 385 211
intro 386
mp 371 384 387
spec 365 1 211
mp 77 389 211
intro 390
mp 367 388 391
mp 354 363 392
mp 110 211 393
intro 394
mp 79 353 395
intro 396
dne 397
intro 398
mp 132 211 211
mp 133 399 400
mp 110 211 401
intro 402
= 75 17
= 130 76
spec 44 75 339
+ 143 17
= 407 1
= 1 356
refl 76
law 410
subst 409 76 17 211 411
subst 408 17 76 412 211
mp 405 406 413
intro 414
subst 355 75 17 211 211
= 356 13
subst 417 75 17 211 411
subst 357 25 17 416 418
mp 77 415 419
intro 420
= 294 5
imp 422 78
all 423
imp 424 78
= 8 159
imp 426 78
all 427
imp 428 78
= 143 1
imp 429 430
imp 425 431
spec 128 75 211
spec 432 17 433
spec 365 5 211
mp 131 435 211
intro 436
mp 367 434 437
spec 369 1 211
mp 135 439 211
intro 440
mp 371 438 441
mp 404 421 442
intro 443
mp 135 444 350
mp 110 211 445
intro 446
mp 110 211 414
intro 448
mp 79 447 449
intro 450
dne 451
mp 110 211 452
intro 453
mp 132 403 454
intro 455
dne 456
intro 457
intro 458
gen 459
gen 460
gen 461
gen 462
mp 142 332 463
intro 464
= 113 17
imp 466 78
all 467
imp 468 78
spec 99 5 211
s 75
+ 471 1
= 472 17
imp 473 78
all 474
imp 475 78
= 472 5
imp 477 78
all 478
imp 479 78
imp 85 480
imp 476 481
s 143
+ 483 1
= 484 17
imp 485 78
all 486
imp 487 78
= 484 5
imp 489 78
all 490
imp 491 78
imp 85 492
imp 488 493
all 494
spec 93 6 211
spec 495 1 496
spec 482 5 497
imp 174 78
imp 499 480
imp 89 500
spec 120 5 211
spec 501 1 502
mp 85 503 211
mp 111 504 211
mp 117 498 505
mp 125 506 211
mp 469 470 507
intro 508
dne 509
intro 510
intro 511
gen 512
gen 513
mp 129 465 514
intro 515
spec 108 1 211
mp 102 517 211
= 484 75
imp 519 78
all 520
imp 521 78
spec 520 1 211
+ 483 5
= 524 1
= 1 75
= 1 407
refl 130
law 528
subst 527 130 17 211 529
refl 17
law 531
subst 526 17 130 530 532
= 524 217
= 1 17
refl 5
law 536
subst 535 5 103 211 537
s 0
+ 539 243
+ 75 103
+ 143 6
= 1 542
= 542 1
+ 539 1
+ 75 545
+ 539 5
+ 143 547
= 548 1
+ 539 76
+ 539 356
= 551 545
= 217 271
spec 15 75 211
spec 553 1 554
refl 550
law 556
subst 552 76 243 555 557
+ 143 545
+ 539 217
= 559 560
+ 159 8
+ 5 294
= 562 563
all 564
spec 34 75 211
spec 565 539 566
spec 561 1 567
subst 549 550 540 558 568
= 542 217
= 6 1
+ 1 539
spec 15 1 211
spec 14 539 573
+ 5 539
= 1 575
= 575 1
+ 1 0
s 578
+ 5 0
s 580
= 581 103
add0 1
law 583
refl 579
law 585
subst 582 578 1 584 586
addS 1 0
law 588
subst 577 579 103 587 589
refl 572
law 591
subst 576 572 103 590 592
subst 571 572 545 574 593
refl 541
law 595
subst 570 103 545 594 596
subst 544 546 540 569 597
subst 543 541 540 598 596
+ 539 75
+ 600 1
+ 539 143
+ 602 5
= 603 1
+ 602 1
= 605 560
+ 547 1
+ 539 8
= 607 608
all 609
spec 23 539 211
spec 610 75 611
spec 606 1 612
subst 604 550 540 558 613
= 524 13
= 483 1
+ 75 539
spec 553 539 554
+ 143 539
= 1 619
= 619 1
+ 75 0
s 622
+ 143 0
s 624
= 625 103
add0 75
law 627
refl 623
law 629
subst 626 622 75 628 630
addS 75 0
law 632
subst 621 623 471 631 633
refl 617
law 635
subst 620 617 471 634 636
subst 616 617 600 618 637
refl 472
law 639
subst 615 471 600 638 640
subst 525 601 540 614 641
subst 525 540 541 599 642
subst 534 103 5 538 643
subst 525 130 17 533 644
mp 473 523 645
intro 646
mp 522 211 647
intro 648
gen 649
mp 106 518 650
intro 651
dne 652
mp 476 211 653
intro 654
= 75 76
= 1 5
refl 1
law 658
subst 657 1 0 211 659
= 1 622
+ 17 0
add0 17
law 663
refl 662
law 665
subst 661 662 17 664 666
subst 656 0 1 660 667
subst 380 25 5 211 668
mp 37 211 669
intro 670
dne 671
mp 476 211 672
intro 673
mp 102 655 674
intro 675
dne 676
mp 476 211 677
intro 678
gen 679
mp 84 211 680
intro 681
dne 682
intro 683
intro 684
gen 685
gen 686
mp 121 516 687
intro 688
= 103 0
imp 690 78
= 6 103
imp 692 78
all 693
imp 694 78
imp 691 695
imp 108 696
all 697
= 0 0
imp 699 78
= 0 103
imp 701 78
all 702
imp 703 78
imp 700 704
ind 108
refl 0
law 707
mp 699 211 708
intro 709
dne 710
intro 711
mp 705 706 712
= 103 103
spec 693 1 211
refl 103
law 716
mp 714 715 717
intro 718
intro 719
intro 720
gen 721
mp 698 713 722
mp 109 689 723
intro 724
nz 1
law 726
+ 5 103
= 728 580
+ 1 6
= 730 578
= 6 0
imp 731 732
+ 1 112
= 734 13
= 112 5
imp 735 736
all 737
spec 46 103 211
spec 738 0 739
spec 733 5 740
+ 17 6
= 742 1
+ 112 5
= 744 1
= 1 662
add0 5
law 747
refl 580
law 749
subst 746 580 5 748 750
subst 745 5 580 751 211
+ 539 13
= 1 744
+ 539 17
+ 755 5
= 756 1
+ 539 18
= 758 545
= 25 42
spec 15 5 211
spec 760 1 761
refl 608
law 763
subst 759 8 13 762 764
+ 755 1
+ 539 25
= 766 767
spec 610 5 611
spec 768 1 769
subst 757 608 753 765 770
= 744 13
= 112 1
spec 760 539 761
+ 17 539
= 1 775
= 775 1
s 662
= 778 103
refl 581
law 780
subst 779 580 5 748 781
addS 5 0
law 783
subst 777 581 6 782 784
refl 575
law 786
subst 776 575 6 785 787
subst 773 575 547 774 788
refl 7
law 790
subst 772 6 547 789 791
subst 745 607 753 771 792
subst 754 7 753 793 791
+ 5 545
+ 17 547
= 796 1
+ 17 545
= 798 767
+ 75 8
+ 5 76
= 800 801
all 802
spec 34 5 211
spec 803 539 804
spec 799 1 805
subst 797 608 753 765 806
= 742 25
refl 728
law 809
subst 808 103 545 594 810
subst 743 795 753 807 811
subst 743 753 7 794 812
subst 743 7 580 752 813
mp 729 741 814
mp 690 727 815
mp 78 211 816
intro 817
gen 818
mp 97 211 819
intro 820
dne 821
intro 822
gen 823
mp 100 725 824
intro 825
all 219
imp 827 78
= 294 75
imp 829 78
all 830
imp 831 78
+ 143 8
= 833 17
spec 830 8 211
+ 159 18
= 836 1
subst 526 17 76 412 532
= 836 13
= 1 143
+ 159 17
= 1 841
refl 356
law 843
subst 842 356 75 211 844
refl 75
law 846
subst 840 75 356 845 847
+ 5 143
+ 1 849
+ 356 1
+ 841 5
= 1 852
= 852 1
+ 849 1
+ 17 159
+ 856 5
= 857 1
+ 5 271
spec 803 1 804
spec 32 143 860
+ 5 217
+ 17 262
= 863 25
refl 862
law 865
subst 864 217 271 298 866
+ 856 1
+ 17 294
= 868 869
+ 130 1
= 871 800
all 872
spec 23 5 211
spec 873 143 874
spec 870 1 875
subst 858 862 859 867 876
subst 858 859 850 861 877
= 852 13
spec 296 5 297
refl 851
law 881
subst 879 356 849 880 882
subst 854 855 850 878 883
subst 853 851 850 884 882
+ 143 13
+ 5 17
+ 159 887
= 888 1
+ 1 356
+ 5 841
= 891 8
refl 890
law 893
subst 892 356 849 880 894
+ 177 8
+ 177 1
+ 5 897
= 896 898
all 899
spec 34 143 211
spec 900 1 901
spec 564 5 902
subst 889 890 850 895 903
= 836 294
refl 833
law 906
subst 905 8 13 762 907
subst 837 886 850 904 908
subst 837 850 851 885 909
subst 839 356 75 848 910
subst 837 76 17 838 911
mp 834 835 912
intro 913
mp 832 211 914
intro 915
gen 916
mp 80 211 917
intro 918
dne 919
mp 828 211 920
intro 921
gen 922
mp 80 211 923
intro 924
dne 925
intro 926
intro 927
gen 928
gen 929
gen 930
mp 94 826 931
intro 932
* 341 5
= 934 1
* 1 18
* 5 341
= 937 1
* 1 17
+ 939 57
* 5 75
* 5 17
+ 941 942
= 943 1
+ 63 57
* 75 5
+ 946 942
+ 946 1
= 947 948
spec 59 1 211
spec 58 5 950
refl 945
law 952
subst 949 57 52 951 953
+ 1 942
= 943 955
spec 58 17 950
refl 940
law 958
subst 956 939 63 957 959
subst 944 945 70 954 960
* 5 76
+ 941 52
= 962 963
spec 67 1 211
spec 66 17 965
spec 964 5 966
subst 938 940 70 961 967
* 341 1
* 1 341
= 969 970
spec 59 18 211
spec 971 1 972
subst 935 936 70 968 973
gen 974
gen 975
gen 976
mp 74 933 977
intro 978
* 17 728
* 17 103
+ 62 981
= 980 982
imp 65 983
all 984
* 5 578
* 5 0
+ 52 987
= 986 988
ind 65
* 17 580
= 991 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 995 996
* 17 0
= 1 998
mul0 5
law 1000
refl 987
law 1002
subst 999 987 0 1001 1003
refl 994
law 1005
subst 997 0 987 1004 1006
= 1 995
add0 52
law 1009
subst 1008 994 52 1010 1006
subst 993 994 988 1007 1011
= 991 63
refl 986
law 1014
subst 1013 578 1 584 1015
subst 992 52 988 1012 1016
mp 989 990 1017
* 75 742
= 1019 1
* 17 9
s 18
* 75 1022
= 1023 1
+ 61 17
* 75 18
+ 1026 75
= 1027 1
+ 64 17
* 75 17
+ 1030 946
+ 1031 75
= 1032 1
+ 63 17
+ 62 1034
+ 946 75
+ 1030 1036
+ 1030 1
= 1037 1038
* 75 6
= 1 1040
mulS 17 1
law 1042
refl 981
law 1044
subst 1041 981 1034 1043 1045
refl 1035
law 1047
subst 1039 1034 981 1046 1048
+ 1031 1
+ 1030 948
= 1050 1051
+ 153 1
+ 144 8
= 1053 1054
all 1055
spec 23 62 211
spec 1056 63 1057
spec 1052 17 1058
subst 1033 1035 982 1049 1059
= 1027 243
refl 1025
law 1062
subst 1061 61 64 211 1063
subst 1028 1029 982 1060 1064
mulS 17 8
law 1066
subst 1024 1025 982 1065 1067
= 1019 237
addS 5 1
law 1070
refl 980
law 1072
subst 1069 728 9 1071 1073
subst 1020 1021 982 1068 1074
intro 1075
gen 1076
mp 985 1018 1077
gen 1078
gen 1079
mp 68 979 1080
intro 1081
* 5 103
* 103 5
= 1083 1084
imp 58 1085
all 1086
* 1 0
= 1088 48
ind 58
= 987 1
* 0 5
= 1 1092
spec 49 1 211
refl 48
law 1095
subst 1093 48 0 1094 1096
mul0 1
law 1098
subst 1091 0 48 1097 1099
mp 1089 1090 1100
* 17 6
= 1102 1
+ 52 5
+ 62 17
= 1105 1
+ 57 5
* 6 17
= 1 1108
spec 55 1 211
spec 54 5 1110
refl 1084
law 1112
subst 1109 1084 1107 1111 1113
= 1105 42
refl 1104
law 1116
subst 1115 52 57 211 1117
subst 1106 1107 1084 1114 1118
mulS 5 1
law 1120
subst 1103 1104 1084 1119 1121
intro 1122
gen 1123
mp 1087 1101 1124
gen 1125
mp 60 1082 1126
intro 1127
* 6 103
+ 1083 103
= 1129 1130
imp 54 1131
all 1132
* 103 0
+ 1088 0
= 1134 1135
ind 54
* 6 0
= 1138 1
= 0 1
+ 987 0
= 1 1141
add0 1088
law 1143
refl 1135
law 1145
subst 1142 1135 1088 1144 1146
= 1 987
refl 1088
law 1149
subst 1148 1088 0 1099 1150
subst 1140 1088 1135 1147 1151
mul0 103
law 1153
subst 1139 0 1135 1152 1154
mp 1136 1137 1155
* 112 6
= 1157 1
+ 51 6
* 112 5
+ 1160 112
= 1161 1
+ 53 6
+ 62 5
+ 1164 112
= 1165 1
+ 53 5
s 1167
+ 1164 17
s 1169
= 1170 1
+ 1104 1
s 1172
+ 1105 5
s 1174
= 1175 1
+ 1104 103
+ 1105 6
= 1178 730
= 1 1102
refl 1083
law 1181
subst 1180 1083 1104 1121 1182
refl 1177
law 1184
subst 1179 1104 1083 1183 1185
= 1 1178
addS 1104 1
law 1188
subst 1187 1177 1173 1189 1185
subst 1176 1177 1130 1186 1190
= 1170 103
+ 1164 1
+ 996 5
= 1193 1194
+ 1030 5
+ 1196 1
+ 1038 5
= 1197 1198
all 1199
spec 29 52 211
spec 1200 1 1201
spec 1195 5 1202
refl 1168
law 1204
subst 1192 1167 1172 1203 1205
subst 1171 1173 1130 1191 1206
addS 53 5
law 1208
subst 1166 1168 1130 1207 1209
= 1161 734
refl 1159
law 1212
subst 1211 51 53 211 1213
subst 1162 1163 1130 1210 1214
mulS 6 1
law 1216
subst 1158 1159 1130 1215 1217
intro 1218
gen 1219
mp 1133 1156 1220
gen 1221
mp 56 1128 1222
intro 1223
* 0 103
= 1225 0
imp 49 1226
all 1227
* 0 0
= 1229 0
ind 49
mul0 0
law 1232
mp 1230 1231 1233
* 0 6
= 1235 1
+ 48 0
+ 1092 0
= 1238 1
add0 48
law 1240
subst 1239 48 0 211 1241
mulS 0 1
law 1243
subst 1236 1237 0 1242 1244
intro 1245
gen 1246
mp 1228 1234 1247
mp 50 1224 1248
intro 1249
= 76 25
imp 1251 404
= 217 8
= 143 5
imp 1253 1254
all 1255
spec 40 17 211
spec 1256 5 1257
spec 1252 1 1258
= 235 1
spec 14 5 573
subst 1260 13 8 1261 211
subst 355 42 8 1262 246
mp 36 1259 1263
intro 1264
gen 1265
gen 1266
gen 1267
mp 47 1250 1268
intro 1269
+ 17 103
= 1271 728
imp 1272 37
imp 38 1273
all 1274
= 580 578
imp 1276 110
ind 38
= 662 1
subst 1279 578 1 584 211
subst 174 580 1 1280 751
intro 1281
mp 1277 1278 1282
s 25
= 1284 9
inj 25 8
law 1286
s 130
= 1288 1
+ 75 6
= 1290 1
subst 1291 728 9 1071 211
= 1 1290
addS 17 1
law 1294
refl 1271
law 1296
subst 1293 1271 1284 1295 1297
subst 1289 1271 9 1292 1298
mp 1285 1287 1299
mp 36 211 1300
intro 1301
intro 1302
gen 1303
mp 1275 1283 1304
gen 1305
gen 1306
mp 41 1270 1307
intro 1308
+ 75 18
= 1310 1
+ 341 5
= 1312 1
+ 887 1
+ 17 75
+ 1315 1
+ 17 76
= 1316 1317
spec 873 17 874
spec 1318 1 1319
= 1312 13
spec 244 5 245
refl 19
law 1323
subst 1321 18 887 1322 1324
subst 1313 1314 31 1320 1325
= 1 1312
+ 341 1
+ 75 25
= 1328 1329
= 851 833
all 1331
spec 23 17 211
spec 1332 5 1333
spec 1330 1 1334
subst 1327 19 20 1335 1324
subst 1311 19 31 1326 1336
gen 1337
gen 1338
gen 1339
mp 35 1309 1340
intro 1341
+ 17 13
+ 130 17
= 1 1344
spec 1332 1 1333
spec 872 5 1346
refl 26
law 1348
subst 1345 26 1343 1347 1349
= 1310 76
refl 20
law 1352
subst 1351 8 13 762 1353
subst 1311 1343 26 1350 1354
subst 1313 20 26 1355 1335
gen 1356
gen 1357
gen 1358
mp 30 1342 1359
intro 1360
+ 18 103
+ 17 728
= 1362 1363
imp 21 1364
all 1365
+ 8 0
+ 5 578
= 1367 1368
ind 21
+ 18 0
= 1371 1
= 1 580
refl 578
law 1374
subst 1373 578 1 584 1375
refl 8
law 1377
subst 333 1 578 1376 1378
add0 8
law 1380
subst 1372 8 1368 1379 1381
mp 1369 1370 1382
+ 341 6
= 1384 1
s 19
s 1312
= 1387 1
s 20
s 1310
= 1390 1
+ 17 9
+ 75 1022
= 1393 76
= 1 742
subst 1395 728 9 1071 810
refl 1392
law 1397
subst 1394 9 728 1396 1398
= 1 1393
addS 17 8
law 1401
subst 1400 1392 1389 1402 1398
subst 1391 1392 1363 1399 1403
= 1387 103
refl 1386
law 1406
subst 1405 19 20 211 1407
subst 1388 1389 1363 1404 1408
addS 18 1
law 1410
subst 1385 1386 1363 1409 1411
intro 1412
gen 1413
mp 1366 1383 1414
gen 1415
gen 1416
mp 24 1361 1417
intro 1418
+ 103 5
= 728 1420
imp 14 1421
all 1422
= 578 2
ind 14
= 580 1
+ 0 5
= 1 1427
spec 3 1 211
refl 2
law 1430
subst 1428 2 1 1429 1431
subst 1426 1 2 1432 584
mp 1424 1425 1433
= 1022 1
s 13
+ 6 17
= 1 1437
spec 11 1 211
spec 10 5 1439
refl 1420
law 1441
subst 1438 1420 1436 1440 1442
= 1022 103
refl 9
law 1445
subst 1444 8 13 211 1446
subst 1435 1436 1420 1443 1447
subst 743 9 1420 1448 1071
intro 1449
gen 1450
mp 1423 1434 1451
gen 1452
mp 16 1419 1453
intro 1454
+ 6 103
s 728
= 1456 1457
imp 10 1458
all 1459
+ 103 0
= 1461 579
ind 10
+ 6 0
= 1464 1
subst 692 1 578 1376 717
add0 103
law 1467
subst 1465 103 579 1466 1468
mp 1462 1463 1469
+ 112 6
= 1471 1
s 7
s 744
= 1474 1
s 9
s 1022
= 1477 103
refl 1476
law 1479
subst 1478 9 728 1396 1480
= 1474 103
refl 1473
law 1483
subst 1482 7 9 211 1484
subst 1475 1476 1457 1481 1485
addS 6 1
law 1487
subst 1472 1473 1457 1486 1488
intro 1489
gen 1490
mp 1460 1470 1491
gen 1492
mp 12 1455 1493
intro 1494
+ 0 103
= 1496 103
imp 3 1497
all 1498
+ 0 0
= 1500 0
ind 3
add0 0
law 1503
mp 1501 1502 1504
+ 0 6
= 1506 1
s 2
s 1427
= 1509 103
refl 1508
law 1511
subst 1510 2 1 211 1512
addS 0 1
law 1514
subst 1507 1508 103 1513 1515
intro 1516
gen 1517
mp 1499 1505 1518
mp 4 1495 1519"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n1) + n3) = (n2 * n1)) → False) → (((n2 * n1) + n3) = (n0 * n1))) → (((((n0 + n4) = n2) → False) → ((n2 + n4) = n0)) → (n3 = (n4 * n1))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 * n1) + n3) = (n2 * n1)) → False) → (((n2 * n1) + n3) = (n0 * n1))) → (((((n0 + n4) = n2) → False) → ((n2 + n4) = n0)) → (n3 = (n4 * n1))))))))) :=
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
