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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
v n3
+ 10 3
= 2 11
imp 12 5
all 13
imp 14 5
imp 9 15
all 16
all 17
all 18"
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
= 5 1
= 25 5
bot
imp 77 78
all 79
imp 80 78
imp 76 81
all 82
all 83
v n3
+ 85 1
= 86 17
imp 87 78
all 88
imp 89 78
= 86 5
imp 91 78
all 92
imp 93 78
imp 81 94
imp 90 95
all 96
all 97
all 98
+ 85 5
= 25 100
imp 101 78
all 102
imp 103 78
hyp
= 86 100
imp 106 78
all 107
imp 108 78
= 25 85
imp 110 78
all 111
imp 112 78
v n4
= 86 114
imp 115 78
all 116
imp 117 78
+ 114 1
= 119 5
imp 120 78
all 121
imp 122 78
imp 123 94
imp 118 124
= 119 17
imp 126 78
all 127
imp 128 78
imp 81 123
imp 129 130
all 131
spec 98 5 105
spec 132 17 133
spec 125 25 134
= 8 17
spec 111 1 105
mp 79 105 105
mp 136 137 138
intro 139
mp 113 135 140
= 25 25
spec 107 1 105
refl 25
law 144
mp 142 143 145
intro 146
mp 109 141 147
mp 104 105 148
intro 149
= 5 25
= 17 1
imp 152 94
spec 83 5 105
spec 153 25 154
= 1 100
subst 156 25 5 105 145
mp 151 155 157
mp 104 105 158
intro 159
mp 79 150 160
intro 161
dne 162
intro 163
gen 164
gen 165
gen 166
intro 167
v n5
+ 169 1
= 170 85
imp 171 78
all 172
imp 173 78
+ 114 8
= 175 17
spec 172 8 105
+ 169 18
= 178 1
= 1 85
+ 114 5
= 1 181
refl 86
law 183
subst 182 86 17 105 184
refl 17
law 186
subst 180 17 86 185 187
= 178 13
= 1 114
+ 169 17
= 1 191
refl 181
law 193
subst 192 181 85 105 194
refl 85
law 196
subst 190 85 181 195 197
+ 5 114
+ 1 199
+ 181 1
+ 191 5
= 1 202
= 202 1
+ 199 1
+ 17 169
+ 206 5
= 207 1
+ 1 114
+ 5 209
+ 85 8
+ 5 86
= 211 212
all 213
spec 34 5 105
spec 214 1 215
spec 32 114 216
+ 5 119
+ 169 5
+ 17 219
= 220 25
+ 1 169
= 170 222
spec 15 114 105
spec 223 1 224
refl 218
law 226
subst 221 119 209 225 227
+ 206 1
+ 17 170
= 229 230
+ 100 1
= 232 211
all 233
spec 23 5 105
spec 234 114 235
spec 231 1 236
subst 208 218 210 228 237
subst 208 210 200 217 238
= 202 13
spec 223 5 224
refl 201
law 242
subst 240 181 199 241 243
subst 204 205 200 239 244
subst 203 201 200 245 243
+ 114 13
+ 5 17
+ 169 248
= 249 1
+ 1 181
+ 5 191
= 252 8
refl 251
law 254
subst 253 181 199 241 255
+ 169 8
+ 5 170
= 257 258
v n6
+ 260 8
+ 260 1
+ 5 262
= 261 263
all 264
spec 34 114 105
spec 265 1 266
spec 259 5 267
subst 250 251 200 256 268
= 178 170
+ 1 17
= 25 271
spec 15 5 105
spec 272 1 273
refl 175
law 275
subst 270 8 13 274 276
subst 179 247 200 269 277
subst 179 200 201 246 278
subst 189 181 85 198 279
subst 179 86 17 188 280
mp 176 177 281
intro 282
mp 174 105 283
intro 284
gen 285
mp 89 105 286
intro 287
dne 288
mp 129 105 289
intro 290
gen 291
mp 89 105 292
intro 293
dne 294
intro 295
intro 296
gen 297
gen 298
gen 299
mp 99 168 300
intro 301
+ 5 0
= 303 1
spec 79 0 105
+ 17 0
= 306 1
add0 5
law 308
subst 307 5 1 105 309
mp 304 305 310
intro 311
intro 312
gen 313
gen 314
mp 84 302 315
intro 316
s 1
* 57 318
* 5 318
* 17 320
= 319 321
imp 72 322
all 323
* 47 0
* 1 0
* 5 326
= 325 327
ind 72
* 57 0
= 330 1
= 0 1
* 5 0
* 17 0
= 334 58
= 1 333
mul0 1
law 337
refl 326
law 339
subst 336 326 0 338 340
refl 333
law 342
subst 335 0 326 341 343
= 1 334
mul0 5
law 346
subst 345 333 0 347 343
subst 332 333 327 344 348
mul0 47
law 350
subst 331 0 327 349 351
mp 328 329 352
* 85 17
* 354 6
= 355 1
+ 70 57
* 354 5
+ 358 354
= 359 1
+ 71 57
* 85 57
+ 362 354
= 363 1
+ 47 5
* 17 365
+ 57 17
* 85 367
* 85 1
= 368 369
* 17 6
= 1 371
mulS 5 1
law 373
refl 320
law 375
subst 372 320 365 374 376
refl 366
law 378
subst 370 365 320 377 379
= 1 368
+ 57 1
* 85 382
+ 362 369
= 383 384
* 114 8
* 114 5
* 114 1
+ 387 388
= 386 389
all 390
spec 62 17 105
spec 391 47 392
spec 385 5 393
subst 381 366 361 394 379
subst 364 366 321 380 395
+ 1 354
= 359 397
refl 357
law 399
subst 398 70 71 105 400
subst 360 361 321 396 401
mulS 57 1
law 403
subst 356 357 321 402 404
intro 405
gen 406
mp 324 353 407
gen 408
gen 409
mp 75 317 410
intro 411
+ 85 17
* 413 5
= 414 1
* 1 18
* 5 413
= 417 1
* 1 17
+ 419 52
* 5 85
* 5 17
+ 421 422
= 423 1
+ 58 52
* 85 5
+ 426 422
+ 426 1
= 427 428
spec 54 1 105
spec 53 5 430
refl 425
law 432
subst 429 52 47 431 433
+ 1 422
= 423 435
spec 53 17 430
refl 420
law 438
subst 436 419 58 437 439
subst 424 425 65 434 440
* 5 86
+ 421 47
= 442 443
spec 62 1 105
spec 61 17 445
spec 444 5 446
subst 418 420 65 441 447
* 413 1
* 1 413
= 449 450
spec 54 18 105
spec 451 1 452
subst 415 416 65 448 453
gen 454
gen 455
gen 456
mp 69 412 457
intro 458
+ 5 318
* 17 460
* 17 318
+ 57 462
= 461 463
imp 60 464
all 465
+ 1 0
* 5 467
+ 47 333
= 468 469
ind 60
* 17 303
= 472 1
= 57 1
+ 47 0
+ 57 0
= 476 382
refl 475
law 478
subst 477 0 333 348 479
= 1 476
add0 47
law 482
subst 481 475 47 483 479
subst 474 475 469 480 484
= 472 58
add0 1
law 487
refl 468
law 489
subst 486 467 1 488 490
subst 473 47 469 485 491
mp 470 471 492
+ 17 6
* 85 494
= 495 1
* 17 9
s 18
* 85 498
= 499 1
+ 56 17
* 85 18
+ 502 85
= 503 1
+ 59 17
+ 354 426
+ 506 85
= 507 1
+ 58 17
+ 57 509
+ 426 85
+ 354 511
+ 354 1
= 512 513
* 85 6
= 1 515
mulS 17 1
law 517
refl 462
law 519
subst 516 462 509 518 520
refl 510
law 522
subst 514 509 462 521 523
+ 506 1
+ 354 428
= 525 526
* 114 85
+ 528 5
+ 529 1
+ 528 8
= 530 531
all 532
spec 23 57 105
spec 533 58 534
spec 527 17 535
subst 508 510 463 524 536
+ 1 85
= 503 538
refl 501
law 540
subst 539 56 59 105 541
subst 504 505 463 537 542
mulS 17 8
law 544
subst 500 501 463 543 545
= 495 369
addS 5 1
law 548
refl 461
law 550
subst 547 460 9 549 551
subst 496 497 463 546 552
intro 553
gen 554
mp 466 493 555
gen 556
gen 557
mp 63 459 558
intro 559
* 318 5
= 320 561
imp 53 562
all 563
= 326 36
ind 53
= 333 1
* 0 5
= 1 568
spec 37 1 105
refl 36
law 571
subst 569 36 0 570 572
subst 567 0 36 573 338
mp 565 566 574
= 371 1
= 367 1
+ 52 5
* 6 17
= 1 579
spec 50 1 105
spec 49 5 581
refl 561
law 583
subst 580 561 578 582 584
= 367 271
refl 365
law 587
subst 586 47 52 105 588
subst 577 578 561 585 589
subst 576 365 561 590 374
intro 591
gen 592
mp 564 575 593
gen 594
mp 55 560 595
intro 596
* 6 318
+ 320 318
= 598 599
imp 49 600
all 601
* 318 0
+ 326 0
= 603 604
ind 49
* 6 0
= 607 1
+ 333 0
= 1 609
add0 326
law 611
refl 604
law 613
subst 610 604 326 612 614
subst 332 326 604 615 341
mul0 318
law 617
subst 608 0 604 616 618
mp 605 606 619
s 17
* 621 6
= 622 1
+ 46 6
* 621 5
+ 625 621
= 626 1
+ 48 6
+ 57 5
+ 629 621
= 630 1
+ 48 5
s 632
+ 629 17
s 634
= 635 1
+ 365 1
s 637
+ 367 5
s 639
= 640 1
+ 365 318
+ 367 6
+ 1 6
= 643 644
refl 642
law 646
subst 645 365 320 377 647
= 1 643
addS 365 1
law 650
subst 649 642 638 651 647
subst 641 642 599 648 652
= 635 318
+ 629 1
+ 382 5
= 655 656
+ 354 5
+ 658 1
+ 513 5
= 659 660
all 661
spec 29 47 105
spec 662 1 663
spec 657 5 664
refl 633
law 666
subst 654 632 637 665 667
subst 636 638 599 653 668
addS 48 5
law 670
subst 631 633 599 669 671
+ 1 621
= 626 673
refl 624
law 675
subst 674 46 48 105 676
subst 627 628 599 672 677
mulS 6 1
law 679
subst 623 624 599 678 680
intro 681
gen 682
mp 602 620 683
gen 684
mp 51 597 685
intro 686
* 39 318
= 688 318
imp 44 689
all 690
* 39 0
= 692 0
ind 44
mul0 39
law 695
mp 693 694 696
* 39 6
= 698 1
+ 43 39
* 39 5
+ 701 39
= 702 1
+ 43 0
s 704
+ 701 0
s 706
= 707 1
s 43
s 701
= 710 318
refl 709
law 712
subst 711 43 1 105 713
= 707 318
add0 43
law 716
refl 705
law 718
subst 715 704 43 717 719
subst 708 709 318 714 720
addS 43 0
law 722
subst 703 705 318 721 723
mulS 39 1
law 725
subst 699 700 318 724 726
intro 727
gen 728
mp 691 697 729
mp 45 687 730
intro 731
* 5 39
= 733 1
+ 326 1
+ 333 5
= 736 1
spec 3 1 105
= 736 13
refl 735
law 740
subst 739 326 0 338 741
subst 737 2 1 738 742
mulS 1 0
law 744
subst 734 735 1 743 745
gen 746
mp 42 732 747
intro 748
* 0 318
= 750 0
imp 37 751
all 752
* 0 0
= 754 0
ind 37
mul0 0
law 757
mp 755 756 758
* 0 6
= 760 1
+ 36 0
+ 568 0
= 763 1
add0 36
law 765
subst 764 36 0 105 766
mulS 0 1
law 768
subst 761 762 0 767 769
intro 770
gen 771
mp 753 759 772
mp 38 749 773
intro 774
+ 85 18
= 776 1
+ 413 5
= 778 1
+ 248 1
+ 17 85
+ 781 1
+ 17 86
= 782 783
spec 234 17 235
spec 784 1 785
= 778 13
= 86 538
spec 15 17 105
spec 788 5 789
refl 19
law 791
subst 787 18 248 790 792
subst 779 780 31 786 793
= 1 778
+ 413 1
+ 85 25
= 796 797
= 201 175
all 799
spec 23 17 105
spec 800 5 801
spec 798 1 802
subst 795 19 20 803 792
subst 777 19 31 794 804
gen 805
gen 806
gen 807
mp 35 775 808
intro 809
+ 17 13
+ 100 17
= 1 812
spec 800 1 801
spec 233 5 814
refl 26
law 816
subst 813 26 811 815 817
= 776 86
refl 20
law 820
subst 819 8 13 274 821
subst 777 811 26 818 822
subst 779 20 26 823 803
gen 824
gen 825
gen 826
mp 30 810 827
intro 828
+ 18 318
+ 17 460
= 830 831
imp 21 832
all 833
+ 8 0
+ 5 467
= 835 836
ind 21
+ 18 0
= 839 1
= 18 25
= 1 303
refl 467
law 843
subst 842 467 1 488 844
refl 8
law 846
subst 841 1 467 845 847
add0 8
law 849
subst 840 8 836 848 850
mp 837 838 851
+ 413 6
= 853 1
s 19
s 778
= 856 1
s 20
s 776
= 859 1
+ 17 9
+ 85 498
= 862 86
= 1 494
refl 460
law 865
subst 864 460 9 549 866
refl 861
law 868
subst 863 9 460 867 869
= 1 862
addS 17 8
law 872
subst 871 861 858 873 869
subst 860 861 831 870 874
= 856 318
refl 855
law 877
subst 876 19 20 105 878
subst 857 858 831 875 879
addS 18 1
law 881
subst 854 855 831 880 882
intro 883
gen 884
mp 834 852 885
gen 886
gen 887
mp 24 829 888
intro 889
+ 318 5
= 460 891
imp 14 892
all 893
= 467 2
ind 14
+ 0 5
= 1 897
refl 2
law 899
subst 898 2 1 738 900
subst 304 1 2 901 488
mp 895 896 902
= 494 1
= 498 1
s 13
+ 6 17
= 1 907
spec 11 1 105
spec 10 5 909
refl 891
law 911
subst 908 891 906 910 912
= 498 318
refl 9
law 915
subst 914 8 13 105 916
subst 905 906 891 913 917
subst 904 9 891 918 549
intro 919
gen 920
mp 894 903 921
gen 922
mp 16 890 923
intro 924
+ 6 318
s 460
= 926 927
imp 10 928
all 929
+ 318 0
s 467
= 931 932
ind 10
+ 6 0
= 935 1
= 6 318
refl 318
law 938
subst 937 1 467 845 939
add0 318
law 941
subst 936 318 932 940 942
mp 933 934 943
+ 621 6
= 945 1
s 7
+ 621 5
s 948
= 949 1
s 9
s 498
= 952 318
refl 951
law 954
subst 953 9 460 867 955
= 949 318
refl 947
law 958
subst 957 7 9 105 959
subst 950 951 927 956 960
addS 6 1
law 962
subst 946 947 927 961 963
intro 964
gen 965
mp 930 944 966
gen 967
mp 12 925 968
intro 969
+ 0 318
= 971 318
imp 3 972
all 973
+ 0 0
= 975 0
ind 3
add0 0
law 978
mp 976 977 979
+ 0 6
= 981 1
s 2
s 897
= 984 318
refl 983
law 986
subst 985 2 1 105 987
addS 0 1
law 989
subst 982 983 318 988 990
intro 991
gen 992
mp 974 980 993
mp 4 970 994"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((∀ n3 : Nat, (((n1 + n3) = (n0 + n2)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (∃ n3 : Nat, ((n1 + n3) = (n0 + n2))))))) :=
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
