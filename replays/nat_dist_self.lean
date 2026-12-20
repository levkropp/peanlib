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
= 2 0
bot
imp 3 4
imp 5 3
z
= 1 7
imp 6 8
all 9
all 10"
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
= 156 5
imp 169 91
imp 170 169
= 8 5
imp 172 91
imp 173 172
= 18 17
imp 175 91
imp 176 175
= 25 17
imp 178 91
imp 179 178
imp 180 123
imp 177 181
= 143 88
imp 183 91
imp 184 183
= 89 88
imp 186 91
imp 187 186
imp 188 123
imp 185 189
all 190
v n4
+ 192 5
= 193 17
imp 194 91
= 18 192
imp 195 196
+ 192 1
= 198 17
imp 199 91
= 25 192
imp 200 201
imp 202 123
imp 197 203
all 204
all 205
hyp
spec 154 5 207
spec 206 5 208
spec 191 1 209
spec 182 0 210
mp 174 211 207
= 5 5
imp 171 213
imp 213 171
imp 215 91
imp 214 216
+ 17 0
= 218 1
imp 219 91
= 159 17
imp 220 221
= 17 1
imp 222 223
imp 223 222
imp 225 91
imp 224 226
imp 227 91
spec 167 5 207
spec 228 5 229
mp 215 207 207
intro 231
intro 232
mp 217 230 233
intro 234
dne 235
refl 5
law 237
mp 213 236 238
mp 171 212 239
intro 240
gen 241
gen 242
intro 243
add0 1
law 245
= 1 156
mp 158 207 207
refl 159
law 249
subst 247 159 5 248 250
subst 223 159 1 246 251
mp 123 207 252
intro 253
= 1 218
add0 5
law 256
refl 156
law 258
subst 255 156 5 257 259
subst 223 156 1 207 260
mp 123 207 261
intro 262
mp 158 254 263
intro 264
dne 265
intro 266
mp 162 207 267
= 1 17
subst 269 5 1 207 238
subst 157 1 5 270 246
intro 271
intro 272
mp 163 268 273
intro 274
gen 275
gen 276
mp 168 244 277
intro 278
= 18 25
+ 1 88
= 281 13
= 88 5
imp 282 283
all 284
spec 46 5 207
spec 285 1 286
spec 44 17 287
+ 88 17
= 289 1
= 1 143
refl 25
law 292
subst 291 25 88 207 293
subst 290 88 25 294 207
mp 280 288 295
intro 296
mp 92 207 207
mp 148 297 298
mp 123 207 299
intro 300
= 17 88
= 143 1
= 193 1
subst 304 17 88 207 207
= 143 13
subst 306 17 88 207 293
subst 303 89 88 305 307
mp 148 297 308
intro 309
= 198 88
imp 311 91
all 312
imp 313 91
= 89 192
imp 315 91
all 316
imp 317 91
= 198 5
imp 319 91
all 320
imp 321 91
= 8 192
imp 323 91
all 324
imp 325 91
= 88 1
imp 326 327
imp 322 328
spec 141 17 207
spec 329 88 330
spec 316 5 207
mp 146 332 207
intro 333
mp 318 331 334
spec 312 1 207
mp 90 336 207
intro 337
mp 314 335 338
mp 302 310 339
mp 123 207 340
intro 341
mp 92 301 342
intro 343
dne 344
intro 345
mp 145 207 207
mp 146 346 347
mp 123 207 348
intro 349
= 88 17
= 143 89
spec 44 88 287
+ 192 17
= 354 1
= 1 193
refl 89
law 357
subst 356 89 17 207 358
subst 355 17 89 359 207
mp 352 353 360
intro 361
subst 303 88 17 207 207
= 193 13
subst 364 88 17 207 358
subst 304 25 17 363 365
mp 90 362 366
intro 367
v n5
+ 369 1
= 370 5
imp 371 91
all 372
imp 373 91
= 8 369
imp 375 91
all 376
imp 377 91
= 192 1
imp 378 379
imp 374 380
spec 141 88 207
spec 381 17 382
spec 312 5 207
mp 144 384 207
intro 385
mp 314 383 386
spec 316 1 207
mp 148 388 207
intro 389
mp 318 387 390
mp 351 368 391
intro 392
mp 148 393 298
mp 123 207 394
intro 395
mp 123 207 361
intro 397
mp 92 396 398
intro 399
dne 400
mp 123 207 401
intro 402
mp 145 350 403
intro 404
dne 405
intro 406
intro 407
gen 408
gen 409
gen 410
gen 411
mp 155 279 412
intro 413
= 126 17
imp 415 91
all 416
imp 417 91
spec 112 5 207
s 88
+ 420 1
= 421 17
imp 422 91
all 423
imp 424 91
= 421 5
imp 426 91
all 427
imp 428 91
imp 98 429
imp 425 430
s 192
+ 432 1
= 433 17
imp 434 91
all 435
imp 436 91
= 433 5
imp 438 91
all 439
imp 440 91
imp 98 441
imp 437 442
all 443
spec 106 6 207
spec 444 1 445
spec 431 5 446
imp 223 91
imp 448 429
imp 102 449
spec 133 5 207
spec 450 1 451
mp 98 452 207
mp 124 453 207
mp 130 447 454
mp 138 455 207
mp 418 419 456
intro 457
dne 458
intro 459
intro 460
gen 461
gen 462
mp 142 414 463
intro 464
spec 121 1 207
mp 115 466 207
= 433 88
imp 468 91
all 469
imp 470 91
spec 469 1 207
+ 432 5
= 473 1
= 1 88
= 1 354
refl 143
law 477
subst 476 143 17 207 478
refl 17
law 480
subst 475 17 143 479 481
= 473 198
subst 269 5 116 207 238
+ 51 281
+ 88 116
+ 192 6
= 1 487
= 487 1
+ 51 1
+ 88 490
+ 51 5
+ 192 492
= 493 1
+ 51 89
+ 51 193
= 496 490
+ 1 192
= 198 498
spec 15 88 207
spec 499 1 500
refl 495
law 502
subst 497 89 281 501 503
+ 192 490
+ 51 198
= 505 506
+ 369 8
+ 5 370
= 508 509
all 510
spec 34 88 207
spec 511 51 512
spec 507 1 513
subst 494 495 485 504 514
= 487 198
= 6 1
+ 1 51
spec 15 1 207
spec 14 51 519
+ 5 51
= 1 521
= 521 1
s 159
s 156
= 525 116
refl 524
law 527
subst 526 159 1 246 528
addS 1 0
law 530
subst 523 524 116 529 531
refl 518
law 533
subst 522 518 116 532 534
subst 517 518 490 520 535
refl 486
law 537
subst 516 116 490 536 538
subst 489 491 485 515 539
subst 488 486 485 540 538
+ 51 88
+ 542 1
+ 51 192
+ 544 5
= 545 1
+ 544 1
= 547 506
+ 492 1
+ 51 8
= 549 550
all 551
spec 23 51 207
spec 552 88 553
spec 548 1 554
subst 546 495 485 504 555
= 473 13
= 432 1
+ 88 51
spec 499 51 500
+ 192 51
= 1 561
= 561 1
+ 88 0
s 564
+ 192 0
s 566
= 567 116
add0 88
law 569
refl 565
law 571
subst 568 564 88 570 572
addS 88 0
law 574
subst 563 565 420 573 575
refl 559
law 577
subst 562 559 420 576 578
subst 558 559 542 560 579
refl 421
law 581
subst 557 420 542 580 582
subst 474 543 485 556 583
subst 474 485 486 541 584
subst 483 116 5 484 585
subst 474 143 17 482 586
mp 422 472 587
intro 588
mp 471 207 589
intro 590
gen 591
mp 119 467 592
intro 593
dne 594
mp 425 207 595
intro 596
= 88 89
= 1 5
refl 1
law 600
subst 599 1 0 207 601
= 1 564
add0 17
law 604
refl 218
law 606
subst 603 218 17 605 607
subst 598 0 1 602 608
subst 327 25 5 207 609
mp 37 207 610
intro 611
dne 612
mp 425 207 613
intro 614
mp 115 597 615
intro 616
dne 617
mp 425 207 618
intro 619
gen 620
mp 97 207 621
intro 622
dne 623
intro 624
intro 625
gen 626
gen 627
mp 134 465 628
intro 629
= 116 0
imp 631 91
= 6 116
imp 633 91
all 634
imp 635 91
imp 632 636
imp 121 637
all 638
= 0 0
imp 640 91
= 0 116
imp 642 91
all 643
imp 644 91
imp 641 645
ind 121
refl 0
law 648
mp 640 207 649
intro 650
dne 651
intro 652
mp 646 647 653
= 116 116
spec 634 1 207
refl 116
law 657
mp 655 656 658
intro 659
intro 660
intro 661
gen 662
mp 639 654 663
mp 122 630 664
intro 665
nz 1
law 667
+ 5 116
= 669 156
+ 1 6
= 671 159
= 6 0
imp 672 673
+ 1 125
= 675 13
= 125 5
imp 676 677
all 678
spec 46 116 207
spec 679 0 680
spec 674 5 681
+ 17 6
= 683 1
+ 125 5
= 685 1
subst 686 5 156 260 207
+ 51 13
= 1 685
+ 51 17
+ 690 5
= 691 1
+ 51 18
= 693 490
= 25 42
spec 15 5 207
spec 695 1 696
refl 550
law 698
subst 694 8 13 697 699
+ 690 1
+ 51 25
= 701 702
spec 552 5 553
spec 703 1 704
subst 692 550 688 700 705
= 685 13
= 125 1
spec 695 51 696
+ 17 51
= 1 710
= 710 1
s 218
= 713 116
refl 525
law 715
subst 714 156 5 257 716
addS 5 0
law 718
subst 712 525 6 717 719
refl 521
law 721
subst 711 521 6 720 722
subst 708 521 492 709 723
refl 7
law 725
subst 707 6 492 724 726
subst 686 549 688 706 727
subst 689 7 688 728 726
+ 5 490
+ 17 492
= 731 1
+ 17 490
= 733 702
+ 88 8
+ 5 89
= 735 736
all 737
spec 34 5 207
spec 738 51 739
spec 734 1 740
subst 732 550 688 700 741
= 683 25
refl 669
law 744
subst 743 116 490 536 745
subst 684 730 688 742 746
subst 684 688 7 729 747
subst 684 7 156 687 748
mp 670 682 749
mp 631 668 750
mp 91 207 751
intro 752
gen 753
mp 110 207 754
intro 755
dne 756
intro 757
gen 758
mp 113 666 759
intro 760
all 200
imp 762 91
= 370 88
imp 764 91
all 765
imp 766 91
+ 192 8
= 768 17
spec 765 8 207
+ 369 18
= 771 1
subst 475 17 89 359 481
= 771 13
= 1 192
+ 369 17
= 1 776
refl 193
law 778
subst 777 193 88 207 779
refl 88
law 781
subst 775 88 193 780 782
+ 5 192
+ 1 784
+ 193 1
+ 776 5
= 1 787
= 787 1
+ 784 1
+ 17 369
+ 791 5
= 792 1
+ 5 498
spec 738 1 739
spec 32 192 795
+ 5 198
+ 369 5
+ 17 798
= 799 25
+ 1 369
= 370 801
spec 15 192 207
spec 802 1 803
refl 797
law 805
subst 800 198 498 804 806
+ 791 1
+ 17 370
= 808 809
+ 143 1
= 811 735
all 812
spec 23 5 207
spec 813 192 814
spec 810 1 815
subst 793 797 794 807 816
subst 793 794 785 796 817
= 787 13
spec 802 5 803
refl 786
law 821
subst 819 193 784 820 822
subst 789 790 785 818 823
subst 788 786 785 824 822
+ 192 13
+ 5 17
+ 369 827
= 828 1
+ 1 193
+ 5 776
= 831 8
refl 830
law 833
subst 832 193 784 820 834
v n6
+ 836 8
+ 836 1
+ 5 838
= 837 839
all 840
spec 34 192 207
spec 841 1 842
spec 510 5 843
subst 829 830 785 835 844
= 771 370
refl 768
law 847
subst 846 8 13 697 848
subst 772 826 785 845 849
subst 772 785 786 825 850
subst 774 193 88 783 851
subst 772 89 17 773 852
mp 769 770 853
intro 854
mp 767 207 855
intro 856
gen 857
mp 93 207 858
intro 859
dne 860
mp 763 207 861
intro 862
gen 863
mp 93 207 864
intro 865
dne 866
intro 867
intro 868
gen 869
gen 870
gen 871
mp 107 761 872
intro 873
* 69 116
* 5 116
* 17 876
= 875 877
imp 84 878
all 879
* 59 0
* 1 0
* 5 882
= 881 883
ind 84
* 69 0
= 886 1
= 0 1
* 5 0
* 17 0
= 890 70
= 1 889
mul0 1
law 893
refl 882
law 895
subst 892 882 0 894 896
refl 889
law 898
subst 891 0 882 897 899
= 1 890
mul0 5
law 902
subst 901 889 0 903 899
subst 888 889 883 900 904
mul0 59
law 906
subst 887 0 883 905 907
mp 884 885 908
* 88 17
* 910 6
= 911 1
+ 82 69
* 910 5
+ 914 910
= 915 1
+ 83 69
* 88 69
+ 918 910
= 919 1
+ 59 5
* 17 921
+ 69 17
* 88 923
* 88 1
= 924 925
* 17 6
= 1 927
mulS 5 1
law 929
refl 876
law 931
subst 928 876 921 930 932
refl 922
law 934
subst 926 921 876 933 935
= 1 924
+ 69 1
* 88 938
+ 918 925
= 939 940
* 192 8
* 192 5
* 192 1
+ 943 944
= 942 945
all 946
spec 74 17 207
spec 947 59 948
spec 941 5 949
subst 937 922 917 950 935
subst 920 922 877 936 951
+ 1 910
= 915 953
refl 913
law 955
subst 954 82 83 207 956
subst 916 917 877 952 957
mulS 69 1
law 959
subst 912 913 877 958 960
intro 961
gen 962
mp 880 909 963
gen 964
gen 965
mp 87 874 966
intro 967
* 289 5
= 969 1
* 1 18
* 5 289
= 972 1
* 1 17
+ 974 64
* 5 88
* 5 17
+ 976 977
= 978 1
+ 70 64
* 88 5
+ 981 977
+ 981 1
= 982 983
spec 66 1 207
spec 65 5 985
refl 980
law 987
subst 984 64 59 986 988
+ 1 977
= 978 990
spec 65 17 985
refl 975
law 993
subst 991 974 70 992 994
subst 979 980 77 989 995
* 5 89
+ 976 59
= 997 998
spec 74 1 207
spec 73 17 1000
spec 999 5 1001
subst 973 975 77 996 1002
* 289 1
* 1 289
= 1004 1005
spec 66 18 207
spec 1006 1 1007
subst 970 971 77 1003 1008
gen 1009
gen 1010
gen 1011
mp 81 968 1012
intro 1013
* 17 669
* 17 116
+ 69 1016
= 1015 1017
imp 72 1018
all 1019
* 5 159
+ 59 889
= 1021 1022
ind 72
* 17 156
= 1025 1
= 69 1
+ 59 0
+ 69 0
= 1029 938
refl 1028
law 1031
subst 1030 0 889 904 1032
= 1 1029
add0 59
law 1035
subst 1034 1028 59 1036 1032
subst 1027 1028 1022 1033 1037
= 1025 70
refl 1021
law 1040
subst 1039 159 1 246 1041
subst 1026 59 1022 1038 1042
mp 1023 1024 1043
* 88 683
= 1045 1
* 17 9
s 18
* 88 1048
= 1049 1
+ 68 17
* 88 18
+ 1052 88
= 1053 1
+ 71 17
+ 910 981
+ 1056 88
= 1057 1
+ 70 17
+ 69 1059
+ 981 88
+ 910 1061
+ 910 1
= 1062 1063
* 88 6
= 1 1065
mulS 17 1
law 1067
refl 1016
law 1069
subst 1066 1016 1059 1068 1070
refl 1060
law 1072
subst 1064 1059 1016 1071 1073
+ 1056 1
+ 910 983
= 1075 1076
* 192 88
+ 1078 5
+ 1079 1
+ 1078 8
= 1080 1081
all 1082
spec 23 69 207
spec 1083 70 1084
spec 1077 17 1085
subst 1058 1060 1017 1074 1086
= 1053 281
refl 1051
law 1089
subst 1088 68 71 207 1090
subst 1054 1055 1017 1087 1091
mulS 17 8
law 1093
subst 1050 1051 1017 1092 1094
= 1045 925
addS 5 1
law 1097
refl 1015
law 1099
subst 1096 669 9 1098 1100
subst 1046 1047 1017 1095 1101
intro 1102
gen 1103
mp 1020 1044 1104
gen 1105
gen 1106
mp 75 1014 1107
intro 1108
* 116 5
= 876 1110
imp 65 1111
all 1112
= 882 48
ind 65
= 889 1
* 0 5
= 1 1117
spec 49 1 207
refl 48
law 1120
subst 1118 48 0 1119 1121
subst 1116 0 48 1122 894
mp 1114 1115 1123
= 927 1
= 923 1
+ 64 5
* 6 17
= 1 1128
spec 62 1 207
spec 61 5 1130
refl 1110
law 1132
subst 1129 1110 1127 1131 1133
= 923 42
refl 921
law 1136
subst 1135 59 64 207 1137
subst 1126 1127 1110 1134 1138
subst 1125 921 1110 1139 930
intro 1140
gen 1141
mp 1113 1124 1142
gen 1143
mp 67 1109 1144
intro 1145
* 6 116
+ 876 116
= 1147 1148
imp 61 1149
all 1150
* 116 0
+ 882 0
= 1152 1153
ind 61
* 6 0
= 1156 1
+ 889 0
= 1 1158
add0 882
law 1160
refl 1153
law 1162
subst 1159 1153 882 1161 1163
subst 888 882 1153 1164 897
mul0 116
law 1166
subst 1157 0 1153 1165 1167
mp 1154 1155 1168
* 125 6
= 1170 1
+ 58 6
* 125 5
+ 1173 125
= 1174 1
+ 60 6
+ 69 5
+ 1177 125
= 1178 1
+ 60 5
s 1180
+ 1177 17
s 1182
= 1183 1
+ 921 1
s 1185
+ 923 5
s 1187
= 1188 1
+ 921 116
+ 923 6
= 1191 671
refl 1190
law 1193
subst 1192 921 876 933 1194
= 1 1191
addS 921 1
law 1197
subst 1196 1190 1186 1198 1194
subst 1189 1190 1148 1195 1199
= 1183 116
+ 1177 1
+ 938 5
= 1202 1203
+ 910 5
+ 1205 1
+ 1063 5
= 1206 1207
all 1208
spec 29 59 207
spec 1209 1 1210
spec 1204 5 1211
refl 1181
law 1213
subst 1201 1180 1185 1212 1214
subst 1184 1186 1148 1200 1215
addS 60 5
law 1217
subst 1179 1181 1148 1216 1218
= 1174 675
refl 1172
law 1221
subst 1220 58 60 207 1222
subst 1175 1176 1148 1219 1223
mulS 6 1
law 1225
subst 1171 1172 1148 1224 1226
intro 1227
gen 1228
mp 1151 1169 1229
gen 1230
mp 63 1146 1231
intro 1232
* 51 116
= 1234 116
imp 56 1235
all 1236
* 51 0
= 1238 0
ind 56
mul0 51
law 1241
mp 1239 1240 1242
* 51 6
= 1244 1
+ 55 51
* 51 5
+ 1247 51
= 1248 1
+ 55 0
s 1250
+ 1247 0
s 1252
= 1253 1
s 55
s 1247
= 1256 116
refl 1255
law 1258
subst 1257 55 1 207 1259
= 1253 116
add0 55
law 1262
refl 1251
law 1264
subst 1261 1250 55 1263 1265
subst 1254 1255 116 1260 1266
addS 55 0
law 1268
subst 1249 1251 116 1267 1269
mulS 51 1
law 1271
subst 1245 1246 116 1270 1272
intro 1273
gen 1274
mp 1237 1243 1275
mp 57 1233 1276
intro 1277
* 5 51
= 1279 1
+ 882 1
+ 889 5
= 1282 1
spec 3 1 207
= 1282 13
refl 1281
law 1286
subst 1285 882 0 894 1287
subst 1283 2 1 1284 1288
mulS 1 0
law 1290
subst 1280 1281 1 1289 1291
gen 1292
mp 54 1278 1293
intro 1294
* 0 116
= 1296 0
imp 49 1297
all 1298
* 0 0
= 1300 0
ind 49
mul0 0
law 1303
mp 1301 1302 1304
* 0 6
= 1306 1
+ 48 0
+ 1117 0
= 1309 1
add0 48
law 1311
subst 1310 48 0 207 1312
mulS 0 1
law 1314
subst 1307 1308 0 1313 1315
intro 1316
gen 1317
mp 1299 1305 1318
mp 50 1295 1319
intro 1320
= 89 25
imp 1322 351
= 198 8
= 192 5
imp 1324 1325
all 1326
spec 40 17 207
spec 1327 5 1328
spec 1323 1 1329
+ 5 88
= 1331 1
spec 14 5 519
subst 1332 13 8 1333 207
= 89 281
spec 15 17 207
spec 1335 1 1336
subst 303 42 8 1334 1337
mp 36 1330 1338
intro 1339
gen 1340
gen 1341
gen 1342
mp 47 1321 1343
intro 1344
+ 17 116
= 1346 669
imp 1347 37
imp 38 1348
all 1349
= 156 159
imp 1351 123
ind 38
subst 219 159 1 246 207
subst 223 156 1 1354 260
intro 1355
mp 1352 1353 1356
s 25
= 1358 9
inj 25 8
law 1360
s 143
= 1362 1
+ 88 6
= 1364 1
subst 1365 669 9 1098 207
= 1 1364
addS 17 1
law 1368
refl 1346
law 1370
subst 1367 1346 1358 1369 1371
subst 1363 1346 9 1366 1372
mp 1359 1361 1373
mp 36 207 1374
intro 1375
intro 1376
gen 1377
mp 1350 1357 1378
gen 1379
gen 1380
mp 41 1345 1381
intro 1382
+ 88 18
= 1384 1
+ 289 5
= 1386 1
+ 827 1
+ 17 88
+ 1389 1
+ 17 89
= 1390 1391
spec 813 17 814
spec 1392 1 1393
= 1386 13
spec 1335 5 1336
refl 19
law 1397
subst 1395 18 827 1396 1398
subst 1387 1388 31 1394 1399
= 1 1386
+ 289 1
+ 88 25
= 1402 1403
= 786 768
all 1405
spec 23 17 207
spec 1406 5 1407
spec 1404 1 1408
subst 1401 19 20 1409 1398
subst 1385 19 31 1400 1410
gen 1411
gen 1412
gen 1413
mp 35 1383 1414
intro 1415
+ 17 13
+ 143 17
= 1 1418
spec 1406 1 1407
spec 812 5 1420
refl 26
law 1422
subst 1419 26 1417 1421 1423
= 1384 89
refl 20
law 1426
subst 1425 8 13 697 1427
subst 1385 1417 26 1424 1428
subst 1387 20 26 1429 1409
gen 1430
gen 1431
gen 1432
mp 30 1416 1433
intro 1434
+ 18 116
+ 17 669
= 1436 1437
imp 21 1438
all 1439
+ 8 0
+ 5 159
= 1441 1442
ind 21
+ 18 0
= 1445 1
subst 247 159 1 246 250
refl 8
law 1448
subst 280 1 159 1447 1449
add0 8
law 1451
subst 1446 8 1442 1450 1452
mp 1443 1444 1453
+ 289 6
= 1455 1
s 19
s 1386
= 1458 1
s 20
s 1384
= 1461 1
+ 17 9
+ 88 1048
= 1464 89
= 1 683
subst 1466 669 9 1098 745
refl 1463
law 1468
subst 1465 9 669 1467 1469
= 1 1464
addS 17 8
law 1472
subst 1471 1463 1460 1473 1469
subst 1462 1463 1437 1470 1474
= 1458 116
refl 1457
law 1477
subst 1476 19 20 207 1478
subst 1459 1460 1437 1475 1479
addS 18 1
law 1481
subst 1456 1457 1437 1480 1482
intro 1483
gen 1484
mp 1440 1454 1485
gen 1486
gen 1487
mp 24 1435 1488
intro 1489
+ 116 5
= 669 1491
imp 14 1492
all 1493
= 159 2
ind 14
+ 0 5
= 1 1497
refl 2
law 1499
subst 1498 2 1 1284 1500
subst 157 1 2 1501 246
mp 1495 1496 1502
= 1048 1
s 13
+ 6 17
= 1 1506
spec 11 1 207
spec 10 5 1508
refl 1491
law 1510
subst 1507 1491 1505 1509 1511
= 1048 116
refl 9
law 1514
subst 1513 8 13 207 1515
subst 1504 1505 1491 1512 1516
subst 684 9 1491 1517 1098
intro 1518
gen 1519
mp 1494 1503 1520
gen 1521
mp 16 1490 1522
intro 1523
+ 6 116
s 669
= 1525 1526
imp 10 1527
all 1528
+ 116 0
= 1530 524
ind 10
+ 6 0
= 1533 1
subst 633 1 159 1447 658
add0 116
law 1536
subst 1534 116 524 1535 1537
mp 1531 1532 1538
+ 125 6
= 1540 1
s 7
s 685
= 1543 1
s 9
s 1048
= 1546 116
refl 1545
law 1548
subst 1547 9 669 1467 1549
= 1543 116
refl 1542
law 1552
subst 1551 7 9 207 1553
subst 1544 1545 1526 1550 1554
addS 6 1
law 1556
subst 1541 1542 1526 1555 1557
intro 1558
gen 1559
mp 1529 1539 1560
gen 1561
mp 12 1524 1562
intro 1563
+ 0 116
= 1565 116
imp 3 1566
all 1567
+ 0 0
= 1569 0
ind 3
add0 0
law 1572
mp 1570 1571 1573
+ 0 6
= 1575 1
s 2
s 1497
= 1578 116
refl 1577
law 1580
subst 1579 2 1 207 1581
addS 0 1
law 1583
subst 1576 1577 116 1582 1584
intro 1585
gen 1586
mp 1568 1574 1587
mp 4 1564 1588"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 + n1) = n0) → False) → ((n0 + n1) = n0)) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 + n1) = n0) → False) → ((n0 + n1) = n0)) → (n1 = 0)))) :=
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
