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
  peanis_table% "v n1
v n0
= 0 1
bot
imp 2 3
v n2
+ 5 1
= 6 0
imp 7 3
+ 0 1
= 9 5
imp 8 10
z
s 12
+ 13 1
= 14 0
imp 15 3
all 16
imp 17 3
imp 11 18
all 19
imp 4 20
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 1 0
imp 82 77
s 1
= 5 84
imp 85 77
all 86
imp 87 77
imp 83 88
all 89
= 25 5
imp 91 77
all 92
imp 93 77
= 5 1
imp 95 77
s 17
+ 97 1
= 98 5
imp 99 77
all 100
imp 101 77
imp 96 102
imp 94 103
all 104
all 105
+ 5 0
= 107 1
imp 108 77
+ 1 0
= 110 5
imp 109 111
imp 112 95
imp 95 112
imp 114 77
imp 113 115
imp 116 77
all 117
all 118
= 0 1
imp 120 77
+ 39 1
= 122 5
imp 123 77
all 124
imp 125 77
imp 121 126
imp 80 127
hyp
spec 105 0 129
spec 128 1 130
spec 80 1 129
mp 80 131 132
= 17 5
+ 17 0
= 135 5
imp 136 77
= 107 17
imp 137 138
imp 139 134
imp 134 139
imp 141 77
imp 140 142
v n3
+ 144 0
= 145 1
imp 146 77
= 110 144
imp 147 148
= 144 1
imp 149 150
imp 150 149
imp 152 77
imp 151 153
imp 154 77
spec 118 17 129
spec 155 5 156
mp 140 129 129
intro 158
intro 159
mp 143 157 160
intro 161
dne 162
+ 144 1
= 164 17
imp 165 77
= 25 144
imp 166 167
refl 0
law 169
subst 82 0 1 129 170
subst 168 1 0 171 129
mp 139 163 172
mp 134 129 173
intro 174
mp 121 133 175
intro 176
gen 177
intro 178
gen 179
gen 180
intro 181
= 17 1
add0 1
law 184
= 1 107
mp 109 129 129
refl 110
law 188
subst 186 110 5 187 189
subst 183 110 1 185 190
mp 95 129 191
intro 192
= 1 135
add0 5
law 195
refl 107
law 197
subst 194 107 5 196 198
subst 183 107 1 129 199
mp 95 129 200
intro 201
mp 109 193 202
intro 203
dne 204
intro 205
mp 113 129 206
= 1 17
refl 5
law 209
subst 208 5 1 129 210
subst 108 1 5 211 185
intro 212
intro 213
mp 114 207 214
intro 215
gen 216
gen 217
mp 119 182 218
intro 219
s 144
+ 221 1
= 222 17
imp 223 77
all 224
imp 225 77
spec 89 1 129
mp 83 227 129
v n4
s 229
+ 230 1
= 231 144
imp 232 77
all 233
imp 234 77
spec 233 1 129
+ 230 5
= 237 1
+ 144 5
= 1 144
+ 229 17
= 1 241
refl 239
law 243
subst 242 239 17 129 244
refl 17
law 246
subst 240 17 239 245 247
+ 229 1
= 237 249
subst 208 5 84 129 210
+ 1 144
+ 39 252
+ 144 84
+ 229 6
= 1 255
= 255 1
+ 144 122
+ 39 5
+ 229 259
= 260 1
+ 39 164
+ 229 5
+ 39 263
= 264 122
+ 1 229
= 249 266
spec 15 144 129
spec 267 1 268
refl 262
law 270
subst 265 164 252 269 271
+ 229 122
+ 39 249
= 273 274
v n5
+ 276 8
+ 276 1
+ 5 278
= 277 279
all 280
spec 34 144 129
spec 281 39 282
spec 275 1 283
subst 261 262 253 272 284
= 255 249
= 6 1
+ 1 39
spec 15 1 129
spec 14 39 289
+ 5 39
= 1 291
= 291 1
s 110
s 107
= 295 84
refl 294
law 297
subst 296 110 1 185 298
addS 1 0
law 300
subst 293 294 84 299 301
refl 288
law 303
subst 292 288 84 302 304
subst 287 288 122 290 305
refl 254
law 307
subst 286 84 122 306 308
subst 257 258 253 285 309
subst 256 254 253 310 308
+ 39 144
+ 312 1
+ 39 229
+ 314 5
= 315 1
+ 314 1
= 317 274
+ 259 1
+ 39 8
= 319 320
all 321
spec 23 39 129
spec 322 144 323
spec 318 1 324
subst 316 262 253 272 325
= 237 13
= 230 1
+ 144 39
spec 267 39 268
+ 229 39
= 1 331
= 331 1
s 145
+ 229 0
s 335
= 336 84
add0 144
law 338
refl 334
law 340
subst 337 145 144 339 341
addS 144 0
law 343
subst 333 334 221 342 344
refl 329
law 346
subst 332 329 221 345 347
subst 328 329 312 330 348
refl 222
law 350
subst 327 221 312 349 351
subst 238 313 253 326 352
subst 238 253 254 311 353
subst 250 84 5 251 354
subst 238 239 17 248 355
mp 223 236 356
intro 357
mp 235 129 358
intro 359
gen 360
mp 87 228 361
intro 362
dne 363
mp 226 129 364
intro 365
= 144 164
= 1 5
refl 1
law 369
subst 368 1 0 129 370
= 1 145
add0 17
law 373
refl 135
law 375
subst 372 135 17 374 376
subst 367 0 1 371 377
subst 150 25 5 129 378
mp 134 129 379
intro 380
dne 381
mp 226 129 382
intro 383
mp 83 366 384
intro 385
dne 386
mp 226 129 387
intro 388
gen 389
mp 93 129 390
intro 391
dne 392
intro 393
intro 394
gen 395
gen 396
mp 106 220 397
intro 398
= 84 0
imp 400 77
= 6 84
imp 402 77
all 403
imp 404 77
imp 401 405
imp 89 406
all 407
= 0 0
imp 409 77
= 0 84
imp 411 77
all 412
imp 413 77
imp 410 414
ind 89
mp 409 129 170
intro 417
dne 418
intro 419
mp 415 416 420
= 84 84
spec 403 1 129
refl 84
law 424
mp 422 423 425
intro 426
intro 427
intro 428
gen 429
mp 408 421 430
mp 90 399 431
intro 432
spec 78 1 129
spec 3 1 129
mp 3 434 435
intro 436
gen 437
mp 81 433 438
intro 439
* 57 84
* 5 84
* 17 442
= 441 443
imp 72 444
all 445
* 47 0
* 1 0
* 5 448
= 447 449
ind 72
* 57 0
= 452 1
* 5 0
* 17 0
= 455 58
= 1 454
mul0 1
law 458
refl 448
law 460
subst 457 448 0 459 461
refl 454
law 463
subst 456 0 448 462 464
= 1 455
mul0 5
law 467
subst 466 454 0 468 464
subst 120 454 449 465 469
mul0 47
law 471
subst 453 0 449 470 472
mp 450 451 473
* 144 17
* 475 6
= 476 1
+ 70 57
* 475 5
+ 479 475
= 480 1
+ 71 57
* 144 57
+ 483 475
= 484 1
+ 47 5
* 17 486
+ 57 17
* 144 488
* 144 1
= 489 490
* 17 6
= 1 492
mulS 5 1
law 494
refl 442
law 496
subst 493 442 486 495 497
refl 487
law 499
subst 491 486 442 498 500
= 1 489
+ 57 1
* 144 503
+ 483 490
= 504 505
* 229 8
* 229 5
* 229 1
+ 508 509
= 507 510
all 511
spec 62 17 129
spec 512 47 513
spec 506 5 514
subst 502 487 482 515 500
subst 485 487 443 501 516
+ 1 475
= 480 518
refl 478
law 520
subst 519 70 71 129 521
subst 481 482 443 517 522
mulS 57 1
law 524
subst 477 478 443 523 525
intro 526
gen 527
mp 446 474 528
gen 529
gen 530
mp 75 440 531
intro 532
+ 144 17
* 534 5
= 535 1
* 1 18
* 5 534
= 538 1
* 1 17
+ 540 52
* 5 144
* 5 17
+ 542 543
= 544 1
+ 58 52
* 144 5
+ 547 543
+ 547 1
= 548 549
spec 54 1 129
spec 53 5 551
refl 546
law 553
subst 550 52 47 552 554
+ 1 543
= 544 556
spec 53 17 551
refl 541
law 559
subst 557 540 58 558 560
subst 545 546 65 555 561
* 5 164
+ 542 47
= 563 564
spec 62 1 129
spec 61 17 566
spec 565 5 567
subst 539 541 65 562 568
* 534 1
* 1 534
= 570 571
spec 54 18 129
spec 572 1 573
subst 536 537 65 569 574
gen 575
gen 576
gen 577
mp 69 533 578
intro 579
+ 5 84
* 17 581
* 17 84
+ 57 583
= 582 584
imp 60 585
all 586
* 5 110
+ 47 454
= 588 589
ind 60
* 17 107
= 592 1
= 57 1
+ 47 0
+ 57 0
= 596 503
refl 595
law 598
subst 597 0 454 469 599
= 1 596
add0 47
law 602
subst 601 595 47 603 599
subst 594 595 589 600 604
= 592 58
refl 588
law 607
subst 606 110 1 185 608
subst 593 47 589 605 609
mp 590 591 610
+ 17 6
* 144 612
= 613 1
* 17 9
s 18
* 144 616
= 617 1
+ 56 17
* 144 18
+ 620 144
= 621 1
+ 59 17
+ 475 547
+ 624 144
= 625 1
+ 58 17
+ 57 627
+ 547 144
+ 475 629
+ 475 1
= 630 631
* 144 6
= 1 633
mulS 17 1
law 635
refl 583
law 637
subst 634 583 627 636 638
refl 628
law 640
subst 632 627 583 639 641
+ 624 1
+ 475 549
= 643 644
* 229 144
+ 646 5
+ 647 1
+ 646 8
= 648 649
all 650
spec 23 57 129
spec 651 58 652
spec 645 17 653
subst 626 628 584 642 654
= 621 252
refl 619
law 657
subst 656 56 59 129 658
subst 622 623 584 655 659
mulS 17 8
law 661
subst 618 619 584 660 662
= 613 490
addS 5 1
law 665
refl 582
law 667
subst 664 581 9 666 668
subst 614 615 584 663 669
intro 670
gen 671
mp 587 611 672
gen 673
gen 674
mp 63 580 675
intro 676
* 84 5
= 442 678
imp 53 679
all 680
= 448 36
ind 53
= 454 1
* 0 5
= 1 685
spec 37 1 129
refl 36
law 688
subst 686 36 0 687 689
subst 684 0 36 690 459
mp 682 683 691
= 492 1
= 488 1
+ 52 5
* 6 17
= 1 696
spec 50 1 129
spec 49 5 698
refl 678
law 700
subst 697 678 695 699 701
+ 1 17
= 488 703
refl 486
law 705
subst 704 47 52 129 706
subst 694 695 678 702 707
subst 693 486 678 708 495
intro 709
gen 710
mp 681 692 711
gen 712
mp 55 677 713
intro 714
* 6 84
+ 442 84
= 716 717
imp 49 718
all 719
* 84 0
+ 448 0
= 721 722
ind 49
* 6 0
= 725 1
+ 454 0
= 1 727
add0 448
law 729
refl 722
law 731
subst 728 722 448 730 732
subst 120 448 722 733 462
mul0 84
law 735
subst 726 0 722 734 736
mp 723 724 737
* 97 6
= 739 1
+ 46 6
* 97 5
+ 742 97
= 743 1
+ 48 6
+ 57 5
+ 746 97
= 747 1
+ 48 5
s 749
+ 746 17
s 751
= 752 1
+ 486 1
s 754
+ 488 5
s 756
= 757 1
+ 486 84
+ 488 6
+ 1 6
= 760 761
refl 759
law 763
subst 762 486 442 498 764
= 1 760
addS 486 1
law 767
subst 766 759 755 768 764
subst 758 759 717 765 769
= 752 84
+ 746 1
+ 503 5
= 772 773
+ 475 5
+ 775 1
+ 631 5
= 776 777
all 778
spec 29 47 129
spec 779 1 780
spec 774 5 781
refl 750
law 783
subst 771 749 754 782 784
subst 753 755 717 770 785
addS 48 5
law 787
subst 748 750 717 786 788
+ 1 97
= 743 790
refl 741
law 792
subst 791 46 48 129 793
subst 744 745 717 789 794
mulS 6 1
law 796
subst 740 741 717 795 797
intro 798
gen 799
mp 720 738 800
gen 801
mp 51 715 802
intro 803
* 39 84
= 805 84
imp 44 806
all 807
* 39 0
= 809 0
ind 44
mul0 39
law 812
mp 810 811 813
* 39 6
= 815 1
+ 43 39
* 39 5
+ 818 39
= 819 1
+ 43 0
s 821
+ 818 0
s 823
= 824 1
s 43
s 818
= 827 84
refl 826
law 829
subst 828 43 1 129 830
= 824 84
add0 43
law 833
refl 822
law 835
subst 832 821 43 834 836
subst 825 826 84 831 837
addS 43 0
law 839
subst 820 822 84 838 840
mulS 39 1
law 842
subst 816 817 84 841 843
intro 844
gen 845
mp 808 814 846
mp 45 804 847
intro 848
* 5 39
= 850 1
+ 448 1
+ 454 5
= 853 1
= 853 13
refl 852
law 856
subst 855 448 0 459 857
subst 854 2 1 435 858
mulS 1 0
law 860
subst 851 852 1 859 861
gen 862
mp 42 849 863
intro 864
* 0 84
= 866 0
imp 37 867
all 868
* 0 0
= 870 0
ind 37
mul0 0
law 873
mp 871 872 874
* 0 6
= 876 1
+ 36 0
+ 685 0
= 879 1
add0 36
law 881
subst 880 36 0 129 882
mulS 0 1
law 884
subst 877 878 0 883 885
intro 886
gen 887
mp 869 875 888
mp 38 865 889
intro 890
+ 144 18
= 892 1
+ 534 5
= 894 1
+ 5 17
+ 896 1
+ 17 144
+ 898 1
+ 17 164
= 899 900
+ 239 1
+ 144 8
= 902 903
all 904
spec 23 5 129
spec 905 17 906
spec 901 1 907
= 894 13
= 164 252
spec 15 17 129
spec 910 5 911
refl 19
law 913
subst 909 18 896 912 914
subst 895 897 31 908 915
= 1 894
+ 534 1
+ 144 25
= 918 919
+ 263 1
+ 229 8
= 921 922
all 923
spec 23 17 129
spec 924 5 925
spec 920 1 926
subst 917 19 20 927 914
subst 893 19 31 916 928
gen 929
gen 930
gen 931
mp 35 891 932
intro 933
+ 17 13
+ 239 17
= 1 936
spec 924 1 925
spec 904 5 938
refl 26
law 940
subst 937 26 935 939 941
= 892 164
= 25 703
spec 15 5 129
spec 944 1 945
refl 20
law 947
subst 943 8 13 946 948
subst 893 935 26 942 949
subst 895 20 26 950 927
gen 951
gen 952
gen 953
mp 30 934 954
intro 955
+ 18 84
+ 17 581
= 957 958
imp 21 959
all 960
+ 8 0
+ 5 110
= 962 963
ind 21
+ 18 0
= 966 1
= 18 25
subst 186 110 1 185 189
refl 8
law 970
subst 968 1 110 969 971
add0 8
law 973
subst 967 8 963 972 974
mp 964 965 975
+ 534 6
= 977 1
s 19
s 894
= 980 1
s 20
s 892
= 983 1
+ 17 9
+ 144 616
= 986 164
= 1 612
refl 581
law 989
subst 988 581 9 666 990
refl 985
law 992
subst 987 9 581 991 993
= 1 986
addS 17 8
law 996
subst 995 985 982 997 993
subst 984 985 958 994 998
= 980 84
refl 979
law 1001
subst 1000 19 20 129 1002
subst 981 982 958 999 1003
addS 18 1
law 1005
subst 978 979 958 1004 1006
intro 1007
gen 1008
mp 961 976 1009
gen 1010
gen 1011
mp 24 956 1012
intro 1013
+ 84 5
= 581 1015
imp 14 1016
all 1017
= 110 2
ind 14
+ 0 5
= 1 1021
refl 2
law 1023
subst 1022 2 1 435 1024
subst 108 1 2 1025 185
mp 1019 1020 1026
= 612 1
= 616 1
s 13
+ 6 17
= 1 1031
spec 11 1 129
spec 10 5 1033
refl 1015
law 1035
subst 1032 1015 1030 1034 1036
= 616 84
refl 9
law 1039
subst 1038 8 13 129 1040
subst 1029 1030 1015 1037 1041
subst 1028 9 1015 1042 666
intro 1043
gen 1044
mp 1018 1027 1045
gen 1046
mp 16 1014 1047
intro 1048
+ 6 84
s 581
= 1050 1051
imp 10 1052
all 1053
+ 84 0
= 1055 294
ind 10
+ 6 0
= 1058 1
subst 402 1 110 969 425
add0 84
law 1061
subst 1059 84 294 1060 1062
mp 1056 1057 1063
+ 97 6
= 1065 1
s 7
+ 97 5
s 1068
= 1069 1
s 9
s 616
= 1072 84
refl 1071
law 1074
subst 1073 9 581 991 1075
= 1069 84
refl 1067
law 1078
subst 1077 7 9 129 1079
subst 1070 1071 1051 1076 1080
addS 6 1
law 1082
subst 1066 1067 1051 1081 1083
intro 1084
gen 1085
mp 1054 1064 1086
gen 1087
mp 12 1049 1088
intro 1089
+ 0 84
= 1091 84
imp 3 1092
all 1093
+ 0 0
= 1095 0
ind 3
add0 0
law 1098
mp 1096 1097 1099
+ 0 6
= 1101 1
s 2
s 1021
= 1104 84
refl 1103
law 1106
subst 1105 2 1 129 1107
addS 0 1
law 1109
subst 1102 1103 84 1108 1110
intro 1111
gen 1112
mp 1094 1100 1113
mp 4 1090 1114"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = n1) → False) → (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = n1) → False) → (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) :=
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
