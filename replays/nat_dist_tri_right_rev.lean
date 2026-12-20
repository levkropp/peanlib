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
+ 10 1
+ 0 3
= 11 12
imp 13 5
all 14
imp 15 5
imp 9 16
all 17
all 18
all 19"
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
= 8 17
imp 79 100
+ 85 5
= 25 102
imp 103 78
all 104
imp 105 78
imp 101 106
all 107
all 108
all 109
imp 100 78
imp 111 77
imp 101 112
all 113
all 114
all 115
= 25 85
imp 117 78
imp 118 87
v n4
+ 120 1
= 121 102
imp 122 78
all 123
imp 124 78
imp 119 125
= 8 85
imp 92 127
+ 120 5
= 25 129
imp 130 78
all 131
imp 132 78
imp 128 133
all 134
hyp
spec 109 5 136
spec 135 17 137
spec 126 1 138
imp 88 117
imp 140 119
= 121 5
imp 142 78
= 8 120
imp 143 144
imp 144 78
imp 146 142
imp 145 147
all 148
spec 115 17 136
spec 149 5 150
spec 141 1 151
mp 101 152 136
mp 112 139 153
intro 154
gen 155
gen 156
gen 157
intro 158
mp 79 136 136
mp 100 136 160
intro 161
dne 162
intro 163
intro 164
gen 165
gen 166
gen 167
mp 116 159 168
intro 169
= 86 102
imp 171 78
all 172
imp 173 78
all 118
imp 175 78
= 86 120
imp 177 78
all 178
imp 179 78
all 143
imp 181 78
imp 182 94
imp 180 183
= 121 17
imp 185 78
all 186
imp 187 78
imp 81 182
imp 188 189
all 190
spec 98 5 136
spec 191 17 192
spec 184 25 193
spec 118 1 136
mp 100 195 160
intro 196
mp 176 194 197
= 25 25
spec 172 1 136
refl 25
law 201
mp 199 200 202
intro 203
mp 174 198 204
mp 106 136 205
intro 206
= 5 25
= 17 1
imp 209 94
spec 83 5 136
spec 210 25 211
= 1 102
subst 213 25 5 136 202
mp 208 212 214
mp 106 136 215
intro 216
mp 79 207 217
intro 218
dne 219
intro 220
gen 221
gen 222
gen 223
mp 110 170 224
intro 225
v n5
+ 227 1
= 228 85
imp 229 78
all 230
imp 231 78
+ 120 8
= 233 17
spec 230 8 136
+ 227 18
= 236 1
= 1 85
= 1 129
refl 86
law 240
subst 239 86 17 136 241
refl 17
law 243
subst 238 17 86 242 244
= 236 13
= 1 120
+ 227 17
= 1 248
refl 129
law 250
subst 249 129 85 136 251
refl 85
law 253
subst 247 85 129 252 254
+ 5 120
+ 1 256
+ 129 1
+ 248 5
= 1 259
= 259 1
+ 256 1
+ 17 227
+ 263 5
= 264 1
+ 1 120
+ 5 266
+ 85 8
+ 5 86
= 268 269
all 270
spec 34 5 136
spec 271 1 272
spec 32 120 273
+ 5 121
+ 227 5
+ 17 276
= 277 25
+ 1 227
= 228 279
spec 15 120 136
spec 280 1 281
refl 275
law 283
subst 278 121 266 282 284
+ 263 1
+ 17 228
= 286 287
+ 102 1
= 289 268
all 290
spec 23 5 136
spec 291 120 292
spec 288 1 293
subst 265 275 267 285 294
subst 265 267 257 274 295
= 259 13
spec 280 5 281
refl 258
law 299
subst 297 129 256 298 300
subst 261 262 257 296 301
subst 260 258 257 302 300
+ 120 13
+ 5 17
+ 227 305
= 306 1
+ 1 129
+ 5 248
= 309 8
refl 308
law 311
subst 310 129 256 298 312
+ 227 8
+ 5 228
= 314 315
v n6
+ 317 8
+ 317 1
+ 5 319
= 318 320
all 321
spec 34 120 136
spec 322 1 323
spec 316 5 324
subst 307 308 257 313 325
= 236 228
+ 1 17
= 25 328
spec 15 5 136
spec 329 1 330
refl 233
law 332
subst 327 8 13 331 333
subst 237 304 257 326 334
subst 237 257 258 303 335
subst 246 129 85 255 336
subst 237 86 17 245 337
mp 234 235 338
intro 339
mp 232 136 340
intro 341
gen 342
mp 89 136 343
intro 344
dne 345
mp 188 136 346
intro 347
gen 348
mp 89 136 349
intro 350
dne 351
intro 352
intro 353
gen 354
gen 355
gen 356
mp 99 226 357
intro 358
+ 5 0
= 360 1
spec 79 0 136
+ 17 0
= 363 1
add0 5
law 365
subst 364 5 1 136 366
mp 361 362 367
intro 368
intro 369
gen 370
gen 371
mp 84 359 372
intro 373
s 1
* 57 375
* 5 375
* 17 377
= 376 378
imp 72 379
all 380
* 47 0
* 1 0
* 5 383
= 382 384
ind 72
* 57 0
= 387 1
= 0 1
* 5 0
* 17 0
= 391 58
= 1 390
mul0 1
law 394
refl 383
law 396
subst 393 383 0 395 397
refl 390
law 399
subst 392 0 383 398 400
= 1 391
mul0 5
law 403
subst 402 390 0 404 400
subst 389 390 384 401 405
mul0 47
law 407
subst 388 0 384 406 408
mp 385 386 409
* 85 17
* 411 6
= 412 1
+ 70 57
* 411 5
+ 415 411
= 416 1
+ 71 57
* 85 57
+ 419 411
= 420 1
+ 47 5
* 17 422
+ 57 17
* 85 424
* 85 1
= 425 426
* 17 6
= 1 428
mulS 5 1
law 430
refl 377
law 432
subst 429 377 422 431 433
refl 423
law 435
subst 427 422 377 434 436
= 1 425
+ 57 1
* 85 439
+ 419 426
= 440 441
* 120 8
* 120 5
* 120 1
+ 444 445
= 443 446
all 447
spec 62 17 136
spec 448 47 449
spec 442 5 450
subst 438 423 418 451 436
subst 421 423 378 437 452
+ 1 411
= 416 454
refl 414
law 456
subst 455 70 71 136 457
subst 417 418 378 453 458
mulS 57 1
law 460
subst 413 414 378 459 461
intro 462
gen 463
mp 381 410 464
gen 465
gen 466
mp 75 374 467
intro 468
+ 85 17
* 470 5
= 471 1
* 1 18
* 5 470
= 474 1
* 1 17
+ 476 52
* 5 85
* 5 17
+ 478 479
= 480 1
+ 58 52
* 85 5
+ 483 479
+ 483 1
= 484 485
spec 54 1 136
spec 53 5 487
refl 482
law 489
subst 486 52 47 488 490
+ 1 479
= 480 492
spec 53 17 487
refl 477
law 495
subst 493 476 58 494 496
subst 481 482 65 491 497
* 5 86
+ 478 47
= 499 500
spec 62 1 136
spec 61 17 502
spec 501 5 503
subst 475 477 65 498 504
* 470 1
* 1 470
= 506 507
spec 54 18 136
spec 508 1 509
subst 472 473 65 505 510
gen 511
gen 512
gen 513
mp 69 469 514
intro 515
+ 5 375
* 17 517
* 17 375
+ 57 519
= 518 520
imp 60 521
all 522
+ 1 0
* 5 524
+ 47 390
= 525 526
ind 60
* 17 360
= 529 1
= 57 1
+ 47 0
+ 57 0
= 533 439
refl 532
law 535
subst 534 0 390 405 536
= 1 533
add0 47
law 539
subst 538 532 47 540 536
subst 531 532 526 537 541
= 529 58
add0 1
law 544
refl 525
law 546
subst 543 524 1 545 547
subst 530 47 526 542 548
mp 527 528 549
+ 17 6
* 85 551
= 552 1
* 17 9
s 18
* 85 555
= 556 1
+ 56 17
* 85 18
+ 559 85
= 560 1
+ 59 17
+ 411 483
+ 563 85
= 564 1
+ 58 17
+ 57 566
+ 483 85
+ 411 568
+ 411 1
= 569 570
* 85 6
= 1 572
mulS 17 1
law 574
refl 519
law 576
subst 573 519 566 575 577
refl 567
law 579
subst 571 566 519 578 580
+ 563 1
+ 411 485
= 582 583
* 120 85
+ 585 5
+ 586 1
+ 585 8
= 587 588
all 589
spec 23 57 136
spec 590 58 591
spec 584 17 592
subst 565 567 520 581 593
+ 1 85
= 560 595
refl 558
law 597
subst 596 56 59 136 598
subst 561 562 520 594 599
mulS 17 8
law 601
subst 557 558 520 600 602
= 552 426
addS 5 1
law 605
refl 518
law 607
subst 604 517 9 606 608
subst 553 554 520 603 609
intro 610
gen 611
mp 523 550 612
gen 613
gen 614
mp 63 516 615
intro 616
* 375 5
= 377 618
imp 53 619
all 620
= 383 36
ind 53
= 390 1
* 0 5
= 1 625
spec 37 1 136
refl 36
law 628
subst 626 36 0 627 629
subst 624 0 36 630 395
mp 622 623 631
= 428 1
= 424 1
+ 52 5
* 6 17
= 1 636
spec 50 1 136
spec 49 5 638
refl 618
law 640
subst 637 618 635 639 641
= 424 328
refl 422
law 644
subst 643 47 52 136 645
subst 634 635 618 642 646
subst 633 422 618 647 431
intro 648
gen 649
mp 621 632 650
gen 651
mp 55 617 652
intro 653
* 6 375
+ 377 375
= 655 656
imp 49 657
all 658
* 375 0
+ 383 0
= 660 661
ind 49
* 6 0
= 664 1
+ 390 0
= 1 666
add0 383
law 668
refl 661
law 670
subst 667 661 383 669 671
subst 389 383 661 672 398
mul0 375
law 674
subst 665 0 661 673 675
mp 662 663 676
s 17
* 678 6
= 679 1
+ 46 6
* 678 5
+ 682 678
= 683 1
+ 48 6
+ 57 5
+ 686 678
= 687 1
+ 48 5
s 689
+ 686 17
s 691
= 692 1
+ 422 1
s 694
+ 424 5
s 696
= 697 1
+ 422 375
+ 424 6
+ 1 6
= 700 701
refl 699
law 703
subst 702 422 377 434 704
= 1 700
addS 422 1
law 707
subst 706 699 695 708 704
subst 698 699 656 705 709
= 692 375
+ 686 1
+ 439 5
= 712 713
+ 411 5
+ 715 1
+ 570 5
= 716 717
all 718
spec 29 47 136
spec 719 1 720
spec 714 5 721
refl 690
law 723
subst 711 689 694 722 724
subst 693 695 656 710 725
addS 48 5
law 727
subst 688 690 656 726 728
+ 1 678
= 683 730
refl 681
law 732
subst 731 46 48 136 733
subst 684 685 656 729 734
mulS 6 1
law 736
subst 680 681 656 735 737
intro 738
gen 739
mp 659 677 740
gen 741
mp 51 654 742
intro 743
* 39 375
= 745 375
imp 44 746
all 747
* 39 0
= 749 0
ind 44
mul0 39
law 752
mp 750 751 753
* 39 6
= 755 1
+ 43 39
* 39 5
+ 758 39
= 759 1
+ 43 0
s 761
+ 758 0
s 763
= 764 1
s 43
s 758
= 767 375
refl 766
law 769
subst 768 43 1 136 770
= 764 375
add0 43
law 773
refl 762
law 775
subst 772 761 43 774 776
subst 765 766 375 771 777
addS 43 0
law 779
subst 760 762 375 778 780
mulS 39 1
law 782
subst 756 757 375 781 783
intro 784
gen 785
mp 748 754 786
mp 45 744 787
intro 788
* 5 39
= 790 1
+ 383 1
+ 390 5
= 793 1
spec 3 1 136
= 793 13
refl 792
law 797
subst 796 383 0 395 798
subst 794 2 1 795 799
mulS 1 0
law 801
subst 791 792 1 800 802
gen 803
mp 42 789 804
intro 805
* 0 375
= 807 0
imp 37 808
all 809
* 0 0
= 811 0
ind 37
mul0 0
law 814
mp 812 813 815
* 0 6
= 817 1
+ 36 0
+ 625 0
= 820 1
add0 36
law 822
subst 821 36 0 136 823
mulS 0 1
law 825
subst 818 819 0 824 826
intro 827
gen 828
mp 810 816 829
mp 38 806 830
intro 831
+ 85 18
= 833 1
+ 470 5
= 835 1
+ 305 1
+ 17 85
+ 838 1
+ 17 86
= 839 840
spec 291 17 292
spec 841 1 842
= 835 13
= 86 595
spec 15 17 136
spec 845 5 846
refl 19
law 848
subst 844 18 305 847 849
subst 836 837 31 843 850
= 1 835
+ 470 1
+ 85 25
= 853 854
= 258 233
all 856
spec 23 17 136
spec 857 5 858
spec 855 1 859
subst 852 19 20 860 849
subst 834 19 31 851 861
gen 862
gen 863
gen 864
mp 35 832 865
intro 866
+ 17 13
+ 102 17
= 1 869
spec 857 1 858
spec 290 5 871
refl 26
law 873
subst 870 26 868 872 874
= 833 86
refl 20
law 877
subst 876 8 13 331 878
subst 834 868 26 875 879
subst 836 20 26 880 860
gen 881
gen 882
gen 883
mp 30 867 884
intro 885
+ 18 375
+ 17 517
= 887 888
imp 21 889
all 890
+ 8 0
+ 5 524
= 892 893
ind 21
+ 18 0
= 896 1
= 18 25
= 1 360
refl 524
law 900
subst 899 524 1 545 901
refl 8
law 903
subst 898 1 524 902 904
add0 8
law 906
subst 897 8 893 905 907
mp 894 895 908
+ 470 6
= 910 1
s 19
s 835
= 913 1
s 20
s 833
= 916 1
+ 17 9
+ 85 555
= 919 86
= 1 551
refl 517
law 922
subst 921 517 9 606 923
refl 918
law 925
subst 920 9 517 924 926
= 1 919
addS 17 8
law 929
subst 928 918 915 930 926
subst 917 918 888 927 931
= 913 375
refl 912
law 934
subst 933 19 20 136 935
subst 914 915 888 932 936
addS 18 1
law 938
subst 911 912 888 937 939
intro 940
gen 941
mp 891 909 942
gen 943
gen 944
mp 24 886 945
intro 946
+ 375 5
= 517 948
imp 14 949
all 950
= 524 2
ind 14
+ 0 5
= 1 954
refl 2
law 956
subst 955 2 1 795 957
subst 361 1 2 958 545
mp 952 953 959
= 551 1
= 555 1
s 13
+ 6 17
= 1 964
spec 11 1 136
spec 10 5 966
refl 948
law 968
subst 965 948 963 967 969
= 555 375
refl 9
law 972
subst 971 8 13 136 973
subst 962 963 948 970 974
subst 961 9 948 975 606
intro 976
gen 977
mp 951 960 978
gen 979
mp 16 947 980
intro 981
+ 6 375
s 517
= 983 984
imp 10 985
all 986
+ 375 0
s 524
= 988 989
ind 10
+ 6 0
= 992 1
= 6 375
refl 375
law 995
subst 994 1 524 902 996
add0 375
law 998
subst 993 375 989 997 999
mp 990 991 1000
+ 678 6
= 1002 1
s 7
+ 678 5
s 1005
= 1006 1
s 9
s 555
= 1009 375
refl 1008
law 1011
subst 1010 9 517 924 1012
= 1006 375
refl 1004
law 1015
subst 1014 7 9 136 1016
subst 1007 1008 984 1013 1017
addS 6 1
law 1019
subst 1003 1004 984 1018 1020
intro 1021
gen 1022
mp 987 1001 1023
gen 1024
mp 12 982 1025
intro 1026
+ 0 375
= 1028 375
imp 3 1029
all 1030
+ 0 0
= 1032 0
ind 3
add0 0
law 1035
mp 1033 1034 1036
+ 0 6
= 1038 1
s 2
s 954
= 1041 375
refl 1040
law 1043
subst 1042 2 1 136 1044
addS 0 1
law 1046
subst 1039 1040 375 1045 1047
intro 1048
gen 1049
mp 1031 1037 1050
mp 4 1027 1051"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → ((∀ n3 : Nat, (((n0 + n3) = (n1 + n2)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (∃ n3 : Nat, ((n0 + n3) = (n1 + n2))))))) :=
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
