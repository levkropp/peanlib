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
s 0
v n1
+ 1 2
v n2
s 4
= 3 5
bot
imp 6 7
+ 5 2
= 9 1
imp 8 10
v n0
+ 0 12
= 13 4
imp 14 7
+ 4 12
= 16 0
imp 15 17
= 2 12
imp 18 19
imp 11 20
all 21
all 22
all 23
all 24"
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
s 43
+ 111 1
= 112 80
imp 113 46
= 81 111
imp 114 115
+ 111 5
= 117 80
imp 118 46
+ 80 5
= 120 111
imp 119 121
v n4
s 123
+ 124 17
= 125 111
imp 126 46
+ 111 17
= 128 124
imp 127 129
+ 124 1
= 131 111
imp 132 46
= 112 124
imp 133 134
= 17 1
imp 135 136
imp 130 137
v n5
s 139
+ 140 5
= 141 124
imp 142 46
+ 124 5
= 144 140
imp 143 145
+ 140 1
= 147 124
imp 148 46
= 131 140
imp 149 150
imp 151 78
imp 146 152
all 153
v n6
s 155
+ 156 5
= 157 17
imp 158 46
= 18 156
imp 159 160
+ 156 1
= 162 17
imp 163 46
= 25 156
imp 164 165
imp 166 78
imp 161 167
all 168
all 169
hyp
spec 109 111 171
spec 170 80 172
spec 154 5 173
spec 138 1 174
mp 122 175 171
= 117 1
s 25
s 98
= 179 71
mp 47 171 171
refl 178
law 182
subst 180 25 43 181 183
s 0
+ 185 37
= 1 179
= 179 1
+ 37 185
+ 5 43
+ 190 185
= 191 1
+ 185 17
+ 1 193
+ 185 1
+ 5 195
+ 185 8
= 196 197
spec 29 1 171
spec 28 185 199
spec 198 17 200
+ 17 185
+ 1 202
+ 43 185
+ 5 204
= 205 8
+ 1 43
= 44 207
spec 15 17 171
spec 208 185 209
refl 203
law 211
subst 206 202 193 210 212
+ 190 1
+ 5 44
= 214 215
spec 23 1 171
spec 22 17 217
spec 216 185 218
subst 192 203 194 213 219
subst 192 194 186 201 220
s 37
= 1 191
+ 37 0
s 224
+ 190 0
s 226
= 227 71
add0 37
law 229
refl 225
law 231
subst 228 224 37 230 232
addS 37 0
law 234
subst 192 225 222 233 235
refl 189
law 237
subst 223 189 222 236 238
spec 208 1 209
subst 180 25 37 240 183
subst 188 222 189 239 241
subst 188 189 186 221 242
subst 187 178 186 243 183
+ 193 1
+ 185 43
+ 246 5
= 247 1
+ 185 25
+ 185 98
= 250 195
refl 249
law 252
subst 251 25 37 240 253
+ 246 1
+ 185 44
= 255 256
+ 185 5
+ 258 1
= 259 197
all 260
spec 23 185 171
spec 261 17 262
spec 257 1 263
subst 248 249 186 254 264
= 117 13
= 111 1
= 1 204
= 204 1
+ 17 0
s 270
+ 43 0
s 272
= 273 71
add0 17
law 275
refl 271
law 277
subst 274 270 17 276 278
addS 17 0
law 280
subst 269 271 80 279 281
refl 202
law 283
subst 268 202 80 282 284
subst 267 202 193 210 285
refl 81
law 287
subst 266 80 193 286 288
subst 177 245 186 265 289
subst 177 186 178 244 290
subst 177 178 111 184 291
intro 292
mp 116 171 293
intro 294
= 144 1
s 44
+ 123 5
s 298
= 299 71
refl 297
law 301
subst 300 44 17 171 302
+ 185 207
= 1 299
= 299 1
+ 207 185
+ 5 123
+ 308 185
= 309 1
+ 1 246
spec 198 43 200
+ 1 204
+ 123 185
+ 5 314
= 315 8
+ 123 1
+ 1 123
= 317 318
spec 15 43 171
spec 319 185 320
refl 313
law 322
subst 316 204 246 321 323
+ 308 1
+ 5 317
= 325 326
spec 22 43 217
spec 327 185 328
subst 310 313 311 324 329
subst 310 311 304 312 330
s 207
= 1 309
+ 207 0
s 334
+ 308 0
s 336
= 337 71
add0 207
law 339
refl 335
law 341
subst 338 334 207 340 342
addS 207 0
law 344
subst 310 335 332 343 345
refl 307
law 347
subst 333 307 332 346 348
spec 319 1 320
subst 300 44 207 350 302
subst 306 332 307 349 351
subst 306 307 304 331 352
subst 305 297 304 353 302
+ 185 123
+ 355 5
= 356 1
+ 185 298
= 358 195
refl 256
law 360
subst 359 44 207 350 361
+ 355 1
+ 185 317
= 363 364
spec 261 43 262
spec 365 1 366
subst 357 256 304 362 367
= 144 13
= 124 1
= 1 314
= 314 1
+ 123 0
s 373
= 374 71
add0 43
law 376
refl 273
law 378
subst 375 272 43 377 379
addS 43 0
law 381
subst 372 273 111 380 382
refl 204
law 384
subst 371 204 111 383 385
subst 370 204 246 321 386
refl 112
law 388
subst 369 111 246 387 389
subst 296 255 304 368 390
subst 296 304 297 354 391
subst 296 297 80 303 392
mp 113 171 393
intro 394
dne 395
intro 396
mp 116 171 397
intro 398
mp 47 295 399
intro 400
dne 401
mp 116 176 402
intro 403
intro 404
gen 405
gen 406
gen 407
gen 408
intro 409
= 18 25
= 207 13
= 43 5
imp 412 413
all 414
spec 41 5 171
spec 415 1 416
spec 39 17 417
+ 43 17
= 419 1
= 1 98
refl 25
law 422
subst 421 25 43 171 423
subst 420 43 25 424 171
mp 411 418 425
intro 426
mp 103 427 181
mp 78 171 428
intro 429
= 17 43
= 98 1
= 298 1
subst 433 17 43 171 171
= 98 13
subst 435 17 43 171 423
subst 432 44 43 434 436
mp 103 427 437
intro 438
= 317 43
imp 440 46
all 441
imp 442 46
= 44 123
imp 444 46
all 445
imp 446 46
= 317 5
imp 448 46
all 449
imp 450 46
= 8 123
imp 452 46
all 453
imp 454 46
= 43 1
imp 455 456
imp 451 457
spec 96 17 171
spec 458 43 459
spec 445 5 171
mp 101 461 171
intro 462
mp 447 460 463
spec 441 1 171
mp 45 465 171
intro 466
mp 443 464 467
mp 431 439 468
mp 78 171 469
intro 470
mp 47 430 471
intro 472
dne 473
intro 474
mp 100 171 171
mp 101 475 476
mp 78 171 477
intro 478
= 43 17
= 98 44
spec 39 43 417
+ 123 17
= 483 1
= 1 298
refl 44
law 486
subst 485 44 17 171 487
subst 484 17 44 488 171
mp 481 482 489
intro 490
subst 432 43 17 171 171
= 298 13
subst 493 43 17 171 487
subst 433 25 17 492 494
mp 45 491 495
intro 496
+ 139 1
= 498 5
imp 499 46
all 500
imp 501 46
= 8 139
imp 503 46
all 504
imp 505 46
= 123 1
imp 506 507
imp 502 508
spec 96 43 171
spec 509 17 510
spec 441 5 171
mp 99 512 171
intro 513
mp 443 511 514
spec 445 1 171
mp 103 516 171
intro 517
mp 447 515 518
mp 480 497 519
intro 520
mp 103 521 181
mp 78 171 522
intro 523
mp 78 171 490
intro 525
mp 47 524 526
intro 527
dne 528
mp 78 171 529
intro 530
mp 100 479 531
intro 532
dne 533
intro 534
intro 535
gen 536
gen 537
gen 538
gen 539
mp 110 410 540
intro 541
= 81 17
imp 543 46
all 544
imp 545 46
spec 67 5 171
= 112 17
imp 548 46
all 549
imp 550 46
= 112 5
imp 552 46
all 553
imp 554 46
imp 53 555
imp 551 556
= 131 17
imp 558 46
all 559
imp 560 46
= 131 5
imp 562 46
all 563
imp 564 46
imp 53 565
imp 561 566
all 567
spec 61 6 171
spec 568 1 569
spec 557 5 570
imp 136 46
imp 572 555
imp 57 573
spec 88 5 171
spec 574 1 575
mp 53 576 171
mp 79 577 171
mp 85 571 578
mp 93 579 171
mp 546 547 580
intro 581
dne 582
intro 583
intro 584
gen 585
gen 586
mp 97 542 587
intro 588
spec 76 1 171
mp 70 590 171
= 131 43
imp 592 46
all 593
imp 594 46
spec 593 1 171
= 1 43
= 1 483
refl 98
law 599
subst 598 98 17 171 600
refl 17
law 602
subst 597 17 98 601 603
= 144 317
= 1 17
refl 5
law 607
subst 606 5 71 171 608
+ 43 71
+ 123 6
= 1 611
= 611 1
+ 43 195
+ 123 258
= 615 1
+ 123 195
= 617 364
+ 139 8
+ 5 498
= 619 620
all 621
spec 29 43 171
spec 622 185 623
spec 618 1 624
subst 616 256 304 362 625
= 611 317
= 6 1
+ 1 185
spec 15 1 171
spec 14 185 630
+ 5 185
= 1 632
= 632 1
+ 1 0
s 635
+ 5 0
s 637
= 638 71
add0 1
law 640
refl 636
law 642
subst 639 635 1 641 643
addS 1 0
law 645
subst 634 636 71 644 646
refl 629
law 648
subst 633 629 71 647 649
subst 628 629 195 631 650
refl 610
law 652
subst 627 71 195 651 653
subst 613 614 304 626 654
subst 612 610 304 655 653
subst 296 304 610 656 391
subst 605 71 5 609 657
subst 296 98 17 604 658
mp 548 596 659
intro 660
mp 595 171 661
intro 662
gen 663
mp 74 591 664
intro 665
dne 666
mp 551 171 667
intro 668
= 43 44
= 1 5
refl 1
law 672
subst 671 1 0 171 673
= 1 272
refl 270
law 676
subst 675 270 17 276 677
subst 670 0 1 674 678
subst 456 25 5 171 679
mp 32 171 680
intro 681
dne 682
mp 551 171 683
intro 684
mp 70 669 685
intro 686
dne 687
mp 551 171 688
intro 689
gen 690
mp 52 171 691
intro 692
dne 693
intro 694
intro 695
gen 696
gen 697
mp 89 589 698
intro 699
= 71 0
imp 701 46
= 6 71
imp 703 46
all 704
imp 705 46
imp 702 706
imp 76 707
all 708
= 0 0
imp 710 46
= 0 71
imp 712 46
all 713
imp 714 46
imp 711 715
ind 76
refl 0
law 718
mp 710 171 719
intro 720
dne 721
intro 722
mp 716 717 723
= 71 71
spec 704 1 171
refl 71
law 727
mp 725 726 728
intro 729
intro 730
intro 731
gen 732
mp 709 724 733
mp 77 700 734
intro 735
nz 1
law 737
+ 5 71
= 739 637
+ 1 6
= 741 635
= 6 0
imp 742 743
+ 1 80
= 745 13
= 80 5
imp 746 747
all 748
spec 41 71 171
spec 749 0 750
spec 744 5 751
+ 17 6
= 753 1
= 120 1
= 1 270
add0 5
law 757
refl 637
law 759
subst 756 637 5 758 760
subst 755 5 637 761 171
+ 185 13
= 1 120
+ 193 5
= 765 1
+ 185 18
= 767 195
= 25 37
spec 15 5 171
spec 769 1 770
refl 197
law 772
subst 768 8 13 771 773
= 245 249
spec 261 5 262
spec 775 1 776
subst 766 197 763 774 777
= 120 13
= 80 1
spec 769 185 770
= 1 202
= 202 1
= 271 71
refl 638
law 785
subst 784 637 5 758 786
addS 5 0
law 788
subst 783 638 6 787 789
refl 632
law 791
subst 782 632 6 790 792
subst 780 632 258 781 793
refl 7
law 795
subst 779 6 258 794 796
subst 755 259 763 778 797
subst 764 7 763 798 796
+ 17 258
= 800 1
+ 17 195
= 802 249
+ 43 8
= 804 215
all 805
spec 29 5 171
spec 806 185 807
spec 803 1 808
subst 801 197 763 774 809
= 753 25
refl 739
law 812
subst 811 71 195 651 813
subst 754 196 763 810 814
subst 754 763 7 799 815
subst 754 7 637 762 816
mp 740 752 817
mp 701 738 818
mp 46 171 819
intro 820
gen 821
mp 65 171 822
intro 823
dne 824
intro 825
gen 826
mp 68 736 827
intro 828
= 317 17
imp 830 46
all 831
imp 832 46
= 498 43
imp 834 46
all 835
imp 836 46
+ 123 8
= 838 17
spec 835 8 171
+ 139 18
= 841 1
subst 597 17 44 488 603
= 841 13
= 1 123
+ 139 17
= 1 846
refl 298
law 848
subst 847 298 43 171 849
refl 43
law 851
subst 845 43 298 850 852
+ 1 308
+ 298 1
+ 846 5
= 1 856
= 856 1
+ 17 139
+ 859 5
= 860 1
+ 5 318
spec 806 1 807
spec 27 123 863
+ 139 5
+ 17 865
= 866 25
+ 1 139
= 498 868
spec 15 123 171
spec 869 1 870
refl 326
law 872
subst 867 317 318 871 873
+ 859 1
+ 17 498
= 875 876
+ 98 1
= 878 804
all 879
spec 23 5 171
spec 880 123 881
spec 877 1 882
subst 861 326 862 874 883
subst 861 862 854 864 884
= 856 13
spec 869 5 870
refl 855
law 888
subst 886 298 308 887 889
subst 858 325 854 885 890
subst 857 855 854 891 889
+ 123 13
+ 5 17
+ 139 894
= 895 1
+ 1 298
+ 5 846
= 898 8
refl 897
law 900
subst 899 298 308 887 901
+ 155 8
+ 155 1
+ 5 904
= 903 905
all 906
spec 29 123 171
spec 907 1 908
spec 621 5 909
subst 896 897 854 902 910
= 841 498
refl 838
law 913
subst 912 8 13 771 914
subst 842 893 854 911 915
subst 842 854 855 892 916
subst 844 298 43 853 917
subst 842 44 17 843 918
mp 839 840 919
intro 920
mp 837 171 921
intro 922
gen 923
mp 48 171 924
intro 925
dne 926
mp 833 171 927
intro 928
gen 929
mp 48 171 930
intro 931
dne 932
intro 933
intro 934
gen 935
gen 936
gen 937
mp 62 829 938
intro 939
= 44 25
imp 941 480
= 317 8
= 123 5
imp 943 944
all 945
spec 35 17 171
spec 946 5 947
spec 942 1 948
= 190 1
spec 14 5 630
subst 950 13 8 951 171
subst 432 37 8 952 240
mp 31 949 953
intro 954
gen 955
gen 956
gen 957
mp 42 940 958
intro 959
+ 17 71
= 961 739
imp 962 32
imp 33 963
all 964
= 637 635
imp 966 78
ind 33
= 270 1
subst 969 635 1 641 171
subst 136 637 1 970 761
intro 971
mp 967 968 972
= 178 9
inj 25 8
law 975
+ 43 6
= 977 1
addS 5 1
law 979
subst 978 739 9 980 171
= 1 977
addS 17 1
law 983
refl 961
law 985
subst 982 961 178 984 986
subst 188 961 9 981 987
mp 974 976 988
mp 31 171 989
intro 990
intro 991
gen 992
mp 965 973 993
gen 994
gen 995
mp 36 960 996
intro 997
+ 43 18
= 999 1
+ 419 5
= 1001 1
+ 894 1
+ 17 43
+ 1004 1
+ 17 44
= 1005 1006
spec 880 17 881
spec 1007 1 1008
= 1001 13
spec 208 5 209
refl 19
law 1012
subst 1010 18 894 1011 1013
subst 1002 1003 26 1009 1014
= 1 1001
+ 419 1
+ 43 25
= 1017 1018
= 855 838
all 1020
spec 23 17 171
spec 1021 5 1022
spec 1019 1 1023
subst 1016 19 20 1024 1013
subst 1000 19 26 1015 1025
gen 1026
gen 1027
gen 1028
mp 30 998 1029
intro 1030
+ 18 71
+ 17 739
= 1032 1033
imp 21 1034
all 1035
+ 8 0
+ 5 635
= 1037 1038
ind 21
+ 18 0
= 1041 1
= 1 637
refl 635
law 1044
subst 1043 635 1 641 1045
refl 8
law 1047
subst 411 1 635 1046 1048
add0 8
law 1050
subst 1042 8 1038 1049 1051
mp 1039 1040 1052
+ 419 6
= 1054 1
s 19
s 1001
= 1057 1
s 20
s 999
= 1060 1
+ 17 9
s 18
+ 43 1063
= 1064 44
= 1 753
subst 1066 739 9 980 813
refl 1062
law 1068
subst 1065 9 739 1067 1069
= 1 1064
addS 17 8
law 1072
subst 1071 1062 1059 1073 1069
subst 1061 1062 1033 1070 1074
= 1057 71
refl 1056
law 1077
subst 1076 19 20 171 1078
subst 1058 1059 1033 1075 1079
addS 18 1
law 1081
subst 1055 1056 1033 1080 1082
intro 1083
gen 1084
mp 1036 1053 1085
gen 1086
gen 1087
mp 24 1031 1088
intro 1089
+ 71 5
= 739 1091
imp 14 1092
all 1093
= 635 2
ind 14
= 637 1
+ 0 5
= 1 1098
spec 3 1 171
refl 2
law 1101
subst 1099 2 1 1100 1102
subst 1097 1 2 1103 641
mp 1095 1096 1104
= 1063 1
s 13
+ 6 17
= 1 1108
spec 11 1 171
spec 10 5 1110
refl 1091
law 1112
subst 1109 1091 1107 1111 1113
= 1063 71
refl 9
law 1116
subst 1115 8 13 171 1117
subst 1106 1107 1091 1114 1118
subst 754 9 1091 1119 980
intro 1120
gen 1121
mp 1094 1105 1122
gen 1123
mp 16 1090 1124
intro 1125
+ 6 71
s 739
= 1127 1128
imp 10 1129
all 1130
+ 71 0
= 1132 636
ind 10
+ 6 0
= 1135 1
subst 703 1 635 1046 728
add0 71
law 1138
subst 1136 71 636 1137 1139
mp 1133 1134 1140
+ 80 6
= 1142 1
s 7
s 120
= 1145 1
s 9
s 1063
= 1148 71
refl 1147
law 1150
subst 1149 9 739 1067 1151
= 1145 71
refl 1144
law 1154
subst 1153 7 9 171 1155
subst 1146 1147 1128 1152 1156
addS 6 1
law 1158
subst 1143 1144 1128 1157 1159
intro 1160
gen 1161
mp 1131 1141 1162
gen 1163
mp 12 1126 1164
intro 1165
+ 0 71
= 1167 71
imp 3 1168
all 1169
+ 0 0
= 1171 0
ind 3
add0 0
law 1174
mp 1172 1173 1175
+ 0 6
= 1177 1
s 2
s 1098
= 1180 71
refl 1179
law 1182
subst 1181 2 1 171 1183
addS 0 1
law 1185
subst 1178 1179 71 1184 1186
intro 1187
gen 1188
mp 1170 1176 1189
mp 4 1166 1190"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ n0) + n2) = (Nat.succ n1)) → False) → (((Nat.succ n1) + n2) = (Nat.succ n0))) → (((((n0 + n3) = n1) → False) → ((n1 + n3) = n0)) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ n0) + n2) = (Nat.succ n1)) → False) → (((Nat.succ n1) + n2) = (Nat.succ n0))) → (((((n0 + n3) = n1) → False) → ((n1 + n3) = n0)) → (n2 = n3))))))) :=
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
