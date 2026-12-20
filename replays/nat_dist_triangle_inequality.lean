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
  peanis_table% "v n5
v n2
+ 0 1
v n3
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
v n1
+ 0 10
v n4
= 11 12
imp 13 5
+ 12 10
= 15 0
imp 14 16
v n0
+ 12 18
= 19 3
imp 20 5
+ 3 18
= 22 12
imp 21 23
+ 1 10
= 22 25
imp 26 5
all 27
imp 28 5
imp 24 29
imp 17 30
imp 9 31
all 32
all 33
all 34
all 35
all 36
all 37"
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
= 8 5
bot
imp 37 38
all 39
imp 40 38
all 41
= 5 1
= 25 5
imp 44 38
all 45
imp 46 38
imp 43 47
all 48
all 49
v n3
+ 51 1
= 52 17
imp 53 38
all 54
imp 55 38
= 52 5
imp 57 38
all 58
imp 59 38
imp 47 60
imp 56 61
all 62
all 63
all 64
v n4
+ 66 1
= 67 51
imp 68 38
all 69
imp 70 38
+ 66 17
+ 72 1
+ 51 5
= 73 74
imp 75 38
all 76
imp 77 38
imp 47 78
imp 71 79
all 80
all 81
all 82
all 83
+ 74 1
= 85 18
imp 86 38
all 87
imp 88 38
imp 89 56
all 90
all 91
all 92
= 74 17
imp 94 38
= 18 51
imp 95 96
+ 66 5
= 52 98
imp 99 38
all 100
imp 101 38
= 67 74
imp 103 38
all 104
imp 105 38
imp 106 47
imp 102 107
imp 97 108
all 109
all 110
all 111
all 112
= 8 17
imp 45 114
= 25 74
imp 116 38
all 117
imp 118 38
imp 115 119
all 120
all 121
all 122
imp 114 38
imp 124 44
imp 115 125
all 126
all 127
all 128
v n6
+ 130 1
+ 66 18
= 131 132
imp 133 38
all 134
imp 135 38
+ 130 18
= 67 137
imp 138 38
all 139
imp 140 38
v n5
+ 142 17
= 143 51
imp 144 38
+ 51 17
= 146 142
imp 145 147
+ 130 51
= 149 66
imp 150 38
+ 66 51
= 152 130
imp 151 153
+ 142 1
v n7
+ 156 5
= 155 157
imp 158 38
all 159
imp 160 38
+ 156 1
+ 142 5
= 162 163
imp 164 38
all 165
imp 166 38
= 67 5
imp 168 38
all 169
imp 170 38
imp 167 171
imp 161 172
imp 154 173
= 157 142
imp 175 38
= 163 156
imp 176 177
v n8
+ 179 5
= 131 180
imp 181 38
all 182
imp 183 38
+ 179 1
+ 130 5
= 185 186
imp 187 38
all 188
imp 189 38
imp 190 47
imp 184 191
imp 178 192
all 193
= 180 17
imp 195 38
= 18 179
imp 196 197
v n9
+ 199 5
= 52 200
imp 201 38
all 202
imp 203 38
+ 199 1
= 205 74
imp 206 38
all 207
imp 208 38
imp 209 47
imp 204 210
imp 198 211
all 212
all 213
hyp
spec 112 142 215
spec 214 51 216
spec 194 17 217
spec 174 8 218
mp 148 219 215
+ 163 1
= 221 137
imp 222 38
all 223
imp 224 38
= 67 163
imp 226 38
all 227
imp 228 38
+ 130 17
= 155 230
imp 231 38
all 232
imp 233 38
+ 230 1
= 235 5
imp 236 38
all 237
imp 238 38
= 155 5
imp 240 38
all 241
imp 242 38
imp 239 243
imp 234 244
+ 142 8
= 131 17
imp 247 38
all 248
imp 249 38
= 131 5
imp 251 38
all 252
imp 253 38
imp 47 254
imp 250 255
all 256
spec 64 51 215
spec 257 67 258
spec 245 246 259
= 52 66
imp 69 261
= 155 66
imp 263 38
= 67 142
imp 264 265
= 155 186
imp 267 38
all 268
imp 269 38
imp 266 270
= 8 130
imp 252 272
= 25 157
imp 274 38
all 275
imp 276 38
imp 273 277
all 278
spec 122 66 215
spec 279 51 280
spec 271 1 281
mp 262 282 215
mp 229 260 283
= 221 163
imp 285 38
all 286
imp 287 38
= 235 230
imp 289 38
all 290
imp 291 38
imp 239 239
imp 292 293
+ 156 51
+ 295 1
= 296 17
imp 297 38
all 298
imp 299 38
= 296 5
imp 301 38
all 302
imp 303 38
imp 47 304
imp 300 305
all 306
spec 64 67 215
spec 307 67 308
spec 294 246 309
= 67 67
= 163 1
imp 312 239
spec 49 67 215
spec 313 67 314
refl 67
law 316
mp 311 315 317
mp 288 310 318
+ 230 5
+ 320 1
= 321 137
imp 322 38
all 323
imp 324 38
= 221 320
imp 326 38
all 327
imp 328 38
+ 295 17
= 235 330
imp 331 38
all 332
imp 333 38
+ 330 1
= 335 5
imp 336 38
all 337
imp 338 38
imp 339 239
imp 334 340
spec 307 221 308
spec 341 246 342
= 131 295
imp 344 38
all 345
imp 346 38
+ 295 5
= 235 348
imp 349 38
all 350
imp 351 38
imp 47 352
imp 347 353
+ 179 66
= 162 355
imp 356 38
all 357
imp 358 38
+ 156 17
+ 360 1
+ 355 5
= 361 362
imp 363 38
all 364
imp 365 38
imp 47 366
imp 359 367
all 368
= 185 51
imp 370 38
all 371
imp 372 38
+ 179 17
+ 374 1
= 375 74
imp 376 38
all 377
imp 378 38
imp 47 379
imp 373 380
all 381
all 382
spec 83 66 215
spec 383 163 384
spec 369 1 385
spec 354 1 386
= 163 66
imp 388 38
= 98 142
imp 389 390
= 131 142
imp 392 38
= 155 130
imp 393 394
= 131 157
imp 396 38
all 397
imp 398 38
imp 395 399
= 162 5
imp 401 38
= 8 156
imp 402 403
= 25 180
imp 405 38
all 406
imp 407 38
imp 404 408
all 409
spec 122 142 215
spec 410 66 411
spec 400 5 412
mp 391 413 215
mp 234 387 414
spec 41 1 215
mp 41 415 416
mp 329 343 417
= 221 246
= 320 1
imp 420 339
spec 49 221 215
spec 421 246 422
+ 5 142
+ 1 424
= 1 137
= 137 1
+ 142 13
+ 5 17
+ 130 429
= 430 1
+ 1 163
+ 5 230
= 433 8
+ 1 130
= 131 435
spec 15 142 215
spec 436 5 437
refl 432
law 439
subst 434 163 424 438 440
+ 130 8
+ 5 131
= 442 443
+ 156 8
+ 5 162
= 445 446
all 447
spec 29 142 215
spec 448 1 449
spec 444 5 450
subst 431 432 425 441 451
= 137 131
+ 1 17
= 25 454
spec 15 5 215
spec 455 1 456
refl 246
law 458
subst 453 8 13 457 459
subst 427 428 425 452 460
subst 426 246 425 461 459
+ 424 1
+ 17 130
+ 464 5
= 465 1
+ 1 142
+ 5 467
+ 51 8
+ 5 52
= 469 470
all 471
spec 29 5 215
spec 472 1 473
spec 27 142 474
+ 5 155
+ 17 186
= 477 25
spec 436 1 437
refl 476
law 480
subst 478 155 467 479 481
+ 464 1
+ 17 131
= 483 484
= 85 469
all 486
spec 23 5 215
spec 487 142 488
spec 485 1 489
subst 466 476 468 482 490
subst 466 468 425 475 491
= 320 13
refl 221
law 494
subst 493 163 424 438 495
subst 420 463 425 492 496
subst 420 425 246 462 497
mp 419 423 498
mp 325 418 499
mp 225 319 500
mp 225 284 501
mp 141 220 502
+ 143 1
= 504 132
imp 505 38
all 506
imp 507 38
= 131 143
imp 509 38
all 510
imp 511 38
= 162 149
imp 513 38
all 514
imp 515 38
+ 149 1
= 517 5
imp 518 38
all 519
imp 520 38
all 402
imp 522 38
imp 521 523
imp 516 524
= 185 17
imp 526 38
all 527
imp 528 38
= 185 5
imp 530 38
all 531
imp 532 38
imp 47 533
imp 529 534
all 535
spec 64 142 215
spec 536 98 537
spec 525 469 538
imp 390 38
imp 540 388
imp 394 38
imp 542 392
= 162 186
imp 544 38
all 545
imp 546 38
imp 543 547
spec 279 142 280
spec 548 5 549
imp 395 543
imp 403 38
imp 552 401
imp 404 553
all 554
spec 128 142 215
spec 555 66 556
spec 551 5 557
mp 391 558 215
mp 541 550 559
mp 512 539 560
= 504 143
imp 562 38
all 563
imp 564 38
= 517 149
imp 566 38
all 567
imp 568 38
imp 521 521
imp 569 570
+ 156 66
+ 572 1
= 573 17
imp 574 38
all 575
imp 576 38
= 573 5
imp 578 38
all 579
imp 580 38
imp 47 581
imp 577 582
all 583
spec 64 98 215
spec 584 98 585
spec 571 469 586
= 98 98
= 143 1
imp 589 521
spec 49 98 215
spec 590 98 591
refl 98
law 593
mp 588 592 594
mp 565 587 595
+ 98 17
+ 597 1
= 598 132
imp 599 38
all 600
imp 601 38
= 504 597
imp 603 38
all 604
imp 605 38
+ 143 51
= 517 607
imp 608 38
all 609
imp 610 38
+ 607 1
= 612 5
imp 613 38
all 614
imp 615 38
imp 616 521
imp 611 617
+ 52 5
spec 584 619 585
spec 618 469 620
= 25 17
imp 622 38
all 623
imp 624 38
= 155 98
imp 626 38
all 627
imp 628 38
+ 143 5
= 517 630
imp 631 38
all 632
imp 633 38
imp 60 634
imp 512 635
+ 149 5
= 361 637
imp 638 38
all 639
imp 640 38
imp 47 641
imp 516 642
all 643
spec 383 52 384
spec 644 5 645
spec 636 5 646
imp 261 38
imp 648 68
imp 265 38
imp 650 263
= 131 163
imp 652 38
all 653
imp 654 38
imp 651 655
= 8 142
imp 241 657
= 25 186
imp 659 38
all 660
imp 661 38
imp 658 662
all 663
spec 122 51 215
spec 664 66 665
spec 656 1 666
imp 266 651
imp 272 38
imp 669 251
imp 273 670
all 671
spec 128 66 215
spec 672 51 673
spec 668 1 674
mp 262 675 215
mp 649 667 676
mp 629 647 677
spec 41 5 215
mp 625 678 679
mp 606 621 680
= 619 469
= 597 1
imp 683 616
spec 49 619 215
spec 684 469 685
+ 5 51
+ 1 687
= 1 132
= 132 1
+ 51 13
+ 66 429
= 692 1
+ 1 74
+ 5 72
= 695 8
+ 1 66
= 67 697
spec 15 51 215
spec 698 5 699
refl 694
law 701
subst 696 74 687 700 702
+ 66 8
+ 5 67
= 704 705
= 246 476
all 707
spec 29 51 215
spec 708 1 709
spec 706 5 710
subst 693 694 688 703 711
= 132 67
refl 469
law 714
subst 713 8 13 457 715
subst 690 691 688 712 716
subst 689 469 688 717 715
+ 1 51
+ 719 5
+ 5 66
+ 721 17
= 722 1
+ 721 1
= 724 705
spec 23 1 215
spec 22 51 726
spec 725 5 727
subst 723 694 688 703 728
= 597 454
spec 698 1 699
refl 619
law 732
subst 730 52 719 731 733
subst 683 720 688 729 734
subst 683 688 469 718 735
mp 682 686 736
mp 602 681 737
mp 508 596 738
mp 508 561 739
mp 136 503 740
intro 741
intro 742
intro 743
gen 744
gen 745
gen 746
gen 747
gen 748
gen 749
intro 750
mp 45 215 215
mp 114 215 752
intro 753
dne 754
intro 755
intro 756
gen 757
gen 758
gen 759
mp 129 751 760
intro 761
= 52 74
imp 763 38
all 764
imp 765 38
= 25 51
imp 767 38
all 768
imp 769 38
all 648
imp 771 38
imp 171 60
imp 772 773
= 67 17
imp 775 38
all 776
imp 777 38
imp 47 171
imp 778 779
all 780
spec 64 5 215
spec 781 17 782
spec 774 25 783
spec 768 1 215
mp 114 785 752
intro 786
mp 770 784 787
= 25 25
spec 764 1 215
refl 25
law 791
mp 789 790 792
intro 793
mp 766 788 794
mp 119 215 795
intro 796
= 5 25
= 17 1
imp 799 60
spec 49 5 215
spec 800 25 801
= 1 74
subst 803 25 5 215 792
mp 798 802 804
mp 119 215 805
intro 806
mp 45 797 807
intro 808
dne 809
intro 810
gen 811
gen 812
gen 813
mp 123 762 814
intro 815
+ 17 51
+ 817 1
= 818 687
imp 819 38
all 820
imp 821 38
+ 98 1
= 823 18
imp 824 38
all 825
imp 826 38
imp 827 778
all 828
spec 92 5 215
spec 829 1 830
spec 90 17 831
= 67 687
imp 833 38
all 834
imp 835 38
= 818 66
imp 837 38
all 838
imp 839 38
+ 51 66
+ 841 1
= 842 142
imp 843 38
all 844
imp 845 38
= 842 5
imp 847 38
all 848
imp 849 38
imp 243 850
imp 846 851
+ 66 142
+ 853 1
= 854 17
imp 855 38
all 856
imp 857 38
= 854 5
imp 859 38
all 860
imp 861 38
imp 47 862
imp 858 863
all 864
spec 64 429 215
spec 865 51 866
spec 852 454 867
= 429 51
= 817 1
imp 870 850
spec 49 429 215
spec 871 51 872
mp 95 215 215
= 1 146
= 52 719
spec 15 17 215
spec 876 5 877
refl 18
law 879
subst 875 18 429 878 880
subst 870 18 51 874 881
mp 869 873 882
mp 840 868 883
= 85 687
imp 885 38
all 886
imp 887 38
= 155 72
imp 889 38
all 890
imp 891 38
= 73 5
imp 893 38
all 894
imp 895 38
imp 896 243
imp 892 897
spec 257 25 258
spec 898 454 899
mp 106 900 215
= 74 1
imp 902 896
spec 49 25 215
spec 903 454 904
spec 876 1 877
mp 455 905 906
mp 888 901 907
mp 836 884 908
mp 822 832 909
mp 47 215 910
intro 911
+ 17 66
+ 913 1
= 914 721
imp 915 38
all 916
imp 917 38
spec 90 51 831
= 52 721
imp 920 38
all 921
imp 922 38
= 914 51
imp 924 38
all 925
imp 926 38
+ 51 142
+ 928 1
= 929 66
imp 930 38
all 931
imp 932 38
= 929 5
imp 934 38
all 935
imp 936 38
imp 171 937
imp 933 938
+ 66 130
+ 940 1
= 941 17
imp 942 38
all 943
imp 944 38
= 941 5
imp 946 38
all 947
imp 948 38
imp 47 949
imp 945 950
all 951
spec 64 687 215
spec 952 17 953
spec 939 719 954
= 687 17
= 913 1
imp 957 937
spec 49 687 215
spec 958 17 959
= 1 72
refl 74
law 962
subst 961 74 687 700 963
subst 957 74 17 215 964
mp 956 960 965
mp 927 955 966
= 823 721
imp 968 38
all 969
imp 970 38
= 67 143
imp 972 38
all 973
imp 974 38
= 504 5
imp 976 38
all 977
imp 978 38
imp 979 171
imp 975 980
= 155 17
imp 982 38
all 983
imp 984 38
imp 47 243
imp 985 986
all 987
spec 64 17 215
spec 988 52 989
spec 981 719 990
mp 102 991 215
= 98 1
imp 993 979
spec 49 52 215
spec 994 719 995
mp 876 996 731
mp 971 992 997
mp 923 967 998
mp 918 919 999
mp 47 215 1000
intro 1001
mp 95 912 1002
intro 1003
dne 1004
intro 1005
intro 1006
intro 1007
gen 1008
gen 1009
gen 1010
gen 1011
mp 113 816 1012
intro 1013
spec 69 1 215
= 619 18
= 823 52
= 98 51
imp 1017 1018
= 504 8
= 143 5
imp 1020 1021
all 1022
spec 35 52 215
spec 1023 17 1024
spec 1019 5 1025
+ 72 5
= 1 1027
= 1027 1
+ 687 1
+ 913 5
= 1031 1
+ 5 719
spec 27 51 474
+ 17 98
= 1035 25
refl 470
law 1037
subst 1036 52 719 731 1038
+ 17 67
= 914 1040
spec 487 51 488
spec 1041 1 1042
subst 1032 470 1033 1039 1043
subst 1032 1033 688 1034 1044
= 1027 13
refl 85
law 1047
subst 1046 74 687 700 1048
subst 1029 1030 688 1045 1049
subst 1028 85 688 1050 1048
subst 683 688 85 1051 735
subst 683 85 18 215 1052
mp 1016 1026 1053
mp 53 1015 1054
intro 1055
mp 71 215 1056
intro 1057
gen 1058
mp 88 215 1059
intro 1060
dne 1061
intro 1062
gen 1063
gen 1064
gen 1065
mp 93 1014 1066
intro 1067
+ 142 51
+ 1069 1
= 1070 72
imp 1071 38
all 1072
imp 1073 38
+ 130 66
+ 1075 1
= 1076 1069
imp 1077 38
all 1078
imp 1079 38
+ 1069 8
= 1081 72
spec 1078 8 215
+ 1075 18
= 1084 719
= 1 142
= 1 230
refl 163
law 1088
subst 1087 163 66 215 1089
refl 66
law 1091
subst 1086 66 163 1090 1092
= 1084 235
= 1 51
= 1 98
refl 52
law 1097
subst 1096 52 17 215 1098
refl 17
law 1100
subst 1095 17 52 1099 1101
= 1084 1
+ 5 928
+ 1 1104
+ 163 52
+ 230 98
= 1 1107
= 1107 1
+ 424 719
+ 464 721
= 1111 1
+ 1 928
+ 5 1113
spec 27 928 474
+ 142 719
+ 5 1116
+ 130 721
+ 17 1118
= 1119 25
= 1118 1
+ 1 1069
+ 5 1075
= 1123 8
spec 436 51 437
refl 1122
law 1126
subst 1124 1069 928 1125 1127
spec 444 51 450
subst 1121 1122 1113 1128 1129
refl 1117
law 1131
subst 1120 1116 1113 1130 1132
spec 485 719 489
subst 1112 1117 1114 1133 1134
subst 1112 1114 1105 1115 1135
+ 424 52
+ 464 98
= 1138 483
refl 1137
law 1140
subst 1139 52 719 731 1141
+ 1 98
= 1107 1143
refl 1106
law 1145
subst 1144 163 424 438 1146
subst 1109 1137 1110 1142 1147
subst 1109 1110 1105 1136 1148
subst 1108 1106 1105 1149 1146
+ 928 13
+ 940 429
= 1152 1
+ 51 425
+ 5 464
+ 66 1155
= 1156 1
+ 51 424
+ 1 1158
+ 66 464
+ 5 1160
= 1161 8
+ 66 25
= 1163 1040
spec 708 5 709
spec 1164 142 1165
refl 1159
law 1167
subst 1162 1158 1104 1166 1168
spec 706 424 710
subst 1157 1159 1105 1169 1170
+ 51 428
+ 66 430
= 1173 67
refl 1172
law 1175
subst 1174 428 425 452 1176
+ 66 131
= 941 1178
all 419
spec 23 51 215
spec 1180 142 1181
spec 1179 13 1182
subst 1153 1172 1154 1177 1183
subst 1153 1154 1105 1171 1184
+ 928 8
+ 940 18
= 1187 941
refl 1186
law 1189
subst 1188 8 13 457 1190
+ 1 18
= 1084 1192
refl 1081
law 1194
subst 1193 1069 928 1125 1195
subst 1103 1186 1151 1191 1196
subst 1103 1151 1105 1185 1197
subst 1103 1105 1106 1150 1198
subst 1094 52 17 1102 1199
subst 1085 163 66 1093 1200
mp 1082 1083 1201
intro 1202
mp 1080 215 1203
intro 1204
gen 1205
mp 55 215 1206
intro 1207
dne 1208
mp 1074 215 1209
intro 1210
gen 1211
mp 70 215 1212
intro 1213
dne 1214
intro 1215
intro 1216
gen 1217
gen 1218
gen 1219
gen 1220
mp 84 1068 1221
intro 1222
= 155 51
imp 1224 38
all 1225
imp 1226 38
= 704 17
spec 1225 8 215
+ 142 18
= 1230 1
= 1230 13
= 1 66
= 1 143
subst 1234 98 51 215 594
refl 51
law 1236
subst 1233 51 98 1235 1237
+ 1 721
= 1 630
= 630 1
+ 17 142
+ 1242 5
= 1243 1
+ 5 697
spec 27 66 474
+ 17 163
= 1247 25
= 155 467
spec 15 66 215
spec 1249 1 1250
refl 705
law 1252
subst 1248 67 697 1251 1253
+ 1242 1
+ 17 155
= 1255 1256
spec 487 66 488
spec 1257 1 1258
subst 1244 705 1245 1254 1259
subst 1244 1245 1239 1246 1260
= 630 13
spec 1249 5 1250
refl 823
law 1264
subst 1262 98 721 1263 1265
subst 1241 724 1239 1261 1266
subst 1240 823 1239 1267 1265
+ 66 13
+ 142 429
= 1270 1
+ 5 143
= 1272 8
refl 1143
law 1274
subst 1273 98 721 1263 1275
all 444
spec 29 66 215
spec 1277 1 1278
spec 707 5 1279
subst 1271 1143 1239 1276 1280
= 1230 155
refl 704
law 1283
subst 1282 8 13 457 1284
subst 1231 1269 1239 1281 1285
subst 1231 1239 823 1268 1286
subst 1232 98 51 1238 1287
subst 1231 52 17 1102 1288
mp 1228 1229 1289
intro 1290
mp 1227 215 1291
intro 1292
gen 1293
mp 55 215 1294
intro 1295
dne 1296
mp 778 215 1297
intro 1298
gen 1299
mp 55 215 1300
intro 1301
dne 1302
intro 1303
intro 1304
gen 1305
gen 1306
gen 1307
mp 65 1223 1308
intro 1309
+ 5 0
= 1311 1
spec 45 0 215
+ 17 0
= 1314 1
add0 5
law 1316
subst 1315 5 1 215 1317
mp 1312 1313 1318
intro 1319
intro 1320
gen 1321
gen 1322
mp 50 1310 1323
intro 1324
+ 1 0
= 1326 1
spec 39 0 215
add0 1
law 1329
mp 1327 1328 1330
intro 1331
gen 1332
mp 42 1325 1333
intro 1334
s 1
+ 17 1336
+ 5 1336
= 1337 1338
imp 1339 32
imp 33 1340
all 1341
= 1311 1326
imp 1343 43
ind 33
subst 1315 1326 1 1330 215
= 1 1314
refl 1311
law 1348
subst 1347 1311 5 1317 1349
subst 799 1311 1 1346 1350
intro 1351
mp 1344 1345 1352
s 25
= 1354 9
inj 25 8
law 1356
s 74
= 1358 1
+ 51 6
= 1360 1
addS 5 1
law 1362
subst 1361 1338 9 1363 215
= 1 1360
addS 17 1
law 1366
refl 1337
law 1368
subst 1365 1337 1354 1367 1369
subst 1359 1337 9 1364 1370
mp 1355 1357 1371
mp 31 215 1372
intro 1373
intro 1374
gen 1375
mp 1342 1353 1376
gen 1377
gen 1378
mp 36 1335 1379
intro 1380
+ 51 18
= 1382 1
+ 146 5
= 1384 1
+ 429 1
+ 17 52
= 818 1387
spec 487 17 488
spec 1388 1 1389
= 1384 13
refl 19
law 1392
subst 1391 18 429 878 1393
subst 1385 1386 26 1390 1394
= 1 1384
+ 146 1
+ 51 25
= 1397 1398
= 823 704
all 1400
spec 23 17 215
spec 1401 5 1402
spec 1399 1 1403
subst 1396 19 20 1404 1393
subst 1383 19 26 1395 1405
gen 1406
gen 1407
gen 1408
mp 30 1381 1409
intro 1410
+ 18 1336
+ 17 1338
= 1412 1413
imp 21 1414
all 1415
+ 8 0
+ 5 1326
= 1417 1418
ind 21
+ 18 0
= 1421 1
= 18 25
= 1 1311
refl 1326
law 1425
subst 1424 1326 1 1330 1426
refl 8
law 1428
subst 1423 1 1326 1427 1429
add0 8
law 1431
subst 1422 8 1418 1430 1432
mp 1419 1420 1433
+ 146 6
= 1435 1
s 19
s 1384
= 1438 1
s 20
s 1382
= 1441 1
+ 17 9
s 18
+ 51 1444
= 1445 52
+ 17 6
= 1 1447
refl 1338
law 1449
subst 1448 1338 9 1363 1450
refl 1443
law 1452
subst 1446 9 1338 1451 1453
= 1 1445
addS 17 8
law 1456
subst 1455 1443 1440 1457 1453
subst 1442 1443 1413 1454 1458
= 1438 1336
refl 1437
law 1461
subst 1460 19 20 215 1462
subst 1439 1440 1413 1459 1463
addS 18 1
law 1465
subst 1436 1437 1413 1464 1466
intro 1467
gen 1468
mp 1416 1434 1469
gen 1470
gen 1471
mp 24 1411 1472
intro 1473
+ 1336 5
= 1338 1475
imp 14 1476
all 1477
= 1326 2
ind 14
+ 0 5
= 1 1481
spec 3 1 215
refl 2
law 1484
subst 1482 2 1 1483 1485
subst 1312 1 2 1486 1330
mp 1479 1480 1487
= 1447 1
= 1444 1
s 13
+ 6 17
= 1 1492
spec 11 1 215
spec 10 5 1494
refl 1475
law 1496
subst 1493 1475 1491 1495 1497
= 1444 1336
refl 9
law 1500
subst 1499 8 13 215 1501
subst 1490 1491 1475 1498 1502
subst 1489 9 1475 1503 1363
intro 1504
gen 1505
mp 1478 1488 1506
gen 1507
mp 16 1474 1508
intro 1509
+ 6 1336
s 1338
= 1511 1512
imp 10 1513
all 1514
+ 1336 0
s 1326
= 1516 1517
ind 10
+ 6 0
= 1520 1
= 6 1336
refl 1336
law 1523
subst 1522 1 1326 1427 1524
add0 1336
law 1526
subst 1521 1336 1517 1525 1527
mp 1518 1519 1528
s 17
+ 1530 6
= 1531 1
s 7
+ 1530 5
s 1534
= 1535 1
s 9
s 1444
= 1538 1336
refl 1537
law 1540
subst 1539 9 1338 1451 1541
= 1535 1336
refl 1533
law 1544
subst 1543 7 9 215 1545
subst 1536 1537 1512 1542 1546
addS 6 1
law 1548
subst 1532 1533 1512 1547 1549
intro 1550
gen 1551
mp 1515 1529 1552
gen 1553
mp 12 1510 1554
intro 1555
+ 0 1336
= 1557 1336
imp 3 1558
all 1559
+ 0 0
= 1561 0
ind 3
add0 0
law 1564
mp 1562 1563 1565
+ 0 6
= 1567 1
s 2
s 1481
= 1570 1336
refl 1569
law 1572
subst 1571 2 1 215 1573
addS 0 1
law 1575
subst 1568 1569 1336 1574 1576
intro 1577
gen 1578
mp 1560 1566 1579
mp 4 1556 1580"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n3) = n2) → False) → ((n2 + n3) = n0)) → (((((n0 + n4) = n1) → False) → ((n1 + n4) = n0)) → (((((n1 + n5) = n2) → False) → ((n2 + n5) = n1)) → ((∀ n6 : Nat, (((n3 + n6) = (n4 + n5)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n3) = n2) → False) → ((n2 + n3) = n0)) → (((((n0 + n4) = n1) → False) → ((n1 + n4) = n0)) → (((((n1 + n5) = n2) → False) → ((n2 + n5) = n1)) → (∃ n6 : Nat, ((n3 + n6) = (n4 + n5)))))))))))) :=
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
