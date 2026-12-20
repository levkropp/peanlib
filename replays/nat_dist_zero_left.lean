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
  peanis_table% "z
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
= 1 3
imp 9 10
all 11
all 12"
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
+ 0 5
= 156 5
imp 157 91
+ 5 5
= 159 0
imp 158 160
= 2 5
imp 162 91
= 8 0
imp 163 164
= 156 17
imp 166 91
= 18 0
imp 167 168
= 2 17
imp 170 91
= 25 0
imp 171 172
imp 173 123
imp 169 174
= 156 88
imp 176 91
= 143 0
imp 177 178
= 2 88
imp 180 91
= 89 0
imp 181 182
imp 183 123
imp 179 184
all 185
all 175
all 187
hyp
spec 154 0 189
spec 188 5 190
spec 186 1 191
spec 175 5 192
mp 165 193 189
spec 3 5 189
mp 157 189 195
intro 196
dne 197
intro 198
mp 161 194 199
intro 200
gen 201
gen 202
intro 203
= 18 25
+ 1 88
= 206 13
= 88 5
imp 207 208
all 209
spec 46 5 189
spec 210 1 211
spec 44 17 212
+ 88 17
= 214 1
= 1 143
refl 25
law 217
subst 216 25 88 189 218
subst 215 88 25 219 189
mp 205 213 220
intro 221
mp 92 189 189
mp 148 222 223
mp 123 189 224
intro 225
= 17 88
= 143 1
v n4
+ 229 5
= 230 1
subst 231 17 88 189 189
= 143 13
subst 233 17 88 189 218
subst 228 89 88 232 234
mp 148 222 235
intro 236
+ 229 1
= 238 88
imp 239 91
all 240
imp 241 91
= 89 229
imp 243 91
all 244
imp 245 91
= 238 5
imp 247 91
all 248
imp 249 91
= 8 229
imp 251 91
all 252
imp 253 91
= 88 1
imp 254 255
imp 250 256
spec 141 17 189
spec 257 88 258
spec 244 5 189
mp 146 260 189
intro 261
mp 246 259 262
spec 240 1 189
mp 90 264 189
intro 265
mp 242 263 266
mp 227 237 267
mp 123 189 268
intro 269
mp 92 226 270
intro 271
dne 272
intro 273
mp 145 189 189
mp 146 274 275
mp 123 189 276
intro 277
= 88 17
= 143 89
spec 44 88 212
+ 229 17
= 282 1
= 1 230
refl 89
law 285
subst 284 89 17 189 286
subst 283 17 89 287 189
mp 280 281 288
intro 289
subst 228 88 17 189 189
= 230 13
subst 292 88 17 189 286
subst 231 25 17 291 293
mp 90 290 294
intro 295
v n5
+ 297 1
= 298 5
imp 299 91
all 300
imp 301 91
= 8 297
imp 303 91
all 304
imp 305 91
= 229 1
imp 306 307
imp 302 308
spec 141 88 189
spec 309 17 310
spec 240 5 189
mp 144 312 189
intro 313
mp 242 311 314
spec 244 1 189
mp 148 316 189
intro 317
mp 246 315 318
mp 279 296 319
intro 320
mp 148 321 223
mp 123 189 322
intro 323
mp 123 189 289
intro 325
mp 92 324 326
intro 327
dne 328
mp 123 189 329
intro 330
mp 145 278 331
intro 332
dne 333
intro 334
intro 335
gen 336
gen 337
gen 338
gen 339
mp 155 204 340
intro 341
= 126 17
imp 343 91
all 344
imp 345 91
spec 112 5 189
s 88
+ 348 1
= 349 17
imp 350 91
all 351
imp 352 91
= 349 5
imp 354 91
all 355
imp 356 91
imp 98 357
imp 353 358
s 229
+ 360 1
= 361 17
imp 362 91
all 363
imp 364 91
= 361 5
imp 366 91
all 367
imp 368 91
imp 98 369
imp 365 370
all 371
spec 106 6 189
spec 372 1 373
spec 359 5 374
= 17 1
imp 376 91
imp 377 357
imp 102 378
spec 133 5 189
spec 379 1 380
mp 98 381 189
mp 124 382 189
mp 130 375 383
mp 138 384 189
mp 346 347 385
intro 386
dne 387
intro 388
intro 389
gen 390
gen 391
mp 142 342 392
intro 393
spec 121 1 189
mp 115 395 189
= 361 88
imp 397 91
all 398
imp 399 91
spec 398 1 189
+ 360 5
= 402 1
= 1 88
= 1 282
refl 143
law 406
subst 405 143 17 189 407
refl 17
law 409
subst 404 17 143 408 410
= 402 238
= 1 17
refl 5
law 414
subst 413 5 116 189 415
+ 51 206
+ 88 116
+ 229 6
= 1 419
= 419 1
+ 51 1
+ 88 422
+ 51 5
+ 229 424
= 425 1
+ 51 89
+ 51 230
= 428 422
+ 1 229
= 238 430
spec 15 88 189
spec 431 1 432
refl 427
law 434
subst 429 89 206 433 435
+ 229 422
+ 51 238
= 437 438
+ 297 8
+ 5 298
= 440 441
all 442
spec 34 88 189
spec 443 51 444
spec 439 1 445
subst 426 427 417 436 446
= 419 238
= 6 1
+ 1 51
spec 15 1 189
spec 14 51 451
+ 5 51
= 1 453
= 453 1
+ 1 0
s 456
+ 5 0
s 458
= 459 116
add0 1
law 461
refl 457
law 463
subst 460 456 1 462 464
addS 1 0
law 466
subst 455 457 116 465 467
refl 450
law 469
subst 454 450 116 468 470
subst 449 450 422 452 471
refl 418
law 473
subst 448 116 422 472 474
subst 421 423 417 447 475
subst 420 418 417 476 474
+ 51 88
+ 478 1
+ 51 229
+ 480 5
= 481 1
+ 480 1
= 483 438
+ 424 1
+ 51 8
= 485 486
all 487
spec 23 51 189
spec 488 88 489
spec 484 1 490
subst 482 427 417 436 491
= 402 13
= 360 1
+ 88 51
spec 431 51 432
+ 229 51
= 1 497
= 497 1
+ 88 0
s 500
+ 229 0
s 502
= 503 116
add0 88
law 505
refl 501
law 507
subst 504 500 88 506 508
addS 88 0
law 510
subst 499 501 348 509 511
refl 495
law 513
subst 498 495 348 512 514
subst 494 495 478 496 515
refl 349
law 517
subst 493 348 478 516 518
subst 403 479 417 492 519
subst 403 417 418 477 520
subst 412 116 5 416 521
subst 403 143 17 411 522
mp 350 401 523
intro 524
mp 400 189 525
intro 526
gen 527
mp 119 396 528
intro 529
dne 530
mp 353 189 531
intro 532
= 88 89
= 1 5
refl 1
law 536
subst 535 1 0 189 537
= 1 500
+ 17 0
add0 17
law 541
refl 540
law 543
subst 539 540 17 542 544
subst 534 0 1 538 545
subst 255 25 5 189 546
mp 37 189 547
intro 548
dne 549
mp 353 189 550
intro 551
mp 115 533 552
intro 553
dne 554
mp 353 189 555
intro 556
gen 557
mp 97 189 558
intro 559
dne 560
intro 561
intro 562
gen 563
gen 564
mp 134 394 565
intro 566
= 116 0
imp 568 91
= 6 116
imp 570 91
all 571
imp 572 91
imp 569 573
imp 121 574
all 575
= 0 0
imp 577 91
= 0 116
imp 579 91
all 580
imp 581 91
imp 578 582
ind 121
refl 0
law 585
mp 577 189 586
intro 587
dne 588
intro 589
mp 583 584 590
= 116 116
spec 571 1 189
refl 116
law 594
mp 592 593 595
intro 596
intro 597
intro 598
gen 599
mp 576 591 600
mp 122 567 601
intro 602
nz 1
law 604
+ 5 116
= 606 458
+ 1 6
= 608 456
= 6 0
imp 609 610
+ 1 125
= 612 13
= 125 5
imp 613 614
all 615
spec 46 116 189
spec 616 0 617
spec 611 5 618
+ 17 6
= 620 1
+ 125 5
= 622 1
= 1 540
add0 5
law 625
refl 458
law 627
subst 624 458 5 626 628
subst 623 5 458 629 189
+ 51 13
= 1 622
+ 51 17
+ 633 5
= 634 1
+ 51 18
= 636 422
= 25 42
spec 15 5 189
spec 638 1 639
refl 486
law 641
subst 637 8 13 640 642
+ 633 1
+ 51 25
= 644 645
spec 488 5 489
spec 646 1 647
subst 635 486 631 643 648
= 622 13
= 125 1
spec 638 51 639
+ 17 51
= 1 653
= 653 1
s 540
= 656 116
refl 459
law 658
subst 657 458 5 626 659
addS 5 0
law 661
subst 655 459 6 660 662
refl 453
law 664
subst 654 453 6 663 665
subst 651 453 424 652 666
refl 7
law 668
subst 650 6 424 667 669
subst 623 485 631 649 670
subst 632 7 631 671 669
+ 5 422
+ 17 424
= 674 1
+ 17 422
= 676 645
+ 88 8
+ 5 89
= 678 679
all 680
spec 34 5 189
spec 681 51 682
spec 677 1 683
subst 675 486 631 643 684
= 620 25
refl 606
law 687
subst 686 116 422 472 688
subst 621 673 631 685 689
subst 621 631 7 672 690
subst 621 7 458 630 691
mp 607 619 692
mp 568 605 693
mp 91 189 694
intro 695
gen 696
mp 110 189 697
intro 698
dne 699
intro 700
gen 701
mp 113 603 702
intro 703
= 238 17
imp 705 91
all 706
imp 707 91
= 298 88
imp 709 91
all 710
imp 711 91
+ 229 8
= 713 17
spec 710 8 189
+ 297 18
= 716 1
subst 404 17 89 287 410
= 716 13
= 1 229
+ 297 17
= 1 721
refl 230
law 723
subst 722 230 88 189 724
refl 88
law 726
subst 720 88 230 725 727
+ 5 229
+ 1 729
+ 230 1
+ 721 5
= 1 732
= 732 1
+ 729 1
+ 17 297
+ 736 5
= 737 1
+ 5 430
spec 681 1 682
spec 32 229 740
+ 5 238
+ 297 5
+ 17 743
= 744 25
+ 1 297
= 298 746
spec 15 229 189
spec 747 1 748
refl 742
law 750
subst 745 238 430 749 751
+ 736 1
+ 17 298
= 753 754
+ 143 1
= 756 678
all 757
spec 23 5 189
spec 758 229 759
spec 755 1 760
subst 738 742 739 752 761
subst 738 739 730 741 762
= 732 13
spec 747 5 748
refl 731
law 766
subst 764 230 729 765 767
subst 734 735 730 763 768
subst 733 731 730 769 767
+ 229 13
+ 5 17
+ 297 772
= 773 1
+ 1 230
+ 5 721
= 776 8
refl 775
law 778
subst 777 230 729 765 779
v n6
+ 781 8
+ 781 1
+ 5 783
= 782 784
all 785
spec 34 229 189
spec 786 1 787
spec 442 5 788
subst 774 775 730 780 789
= 716 298
refl 713
law 792
subst 791 8 13 640 793
subst 717 771 730 790 794
subst 717 730 731 770 795
subst 719 230 88 728 796
subst 717 89 17 718 797
mp 714 715 798
intro 799
mp 712 189 800
intro 801
gen 802
mp 93 189 803
intro 804
dne 805
mp 708 189 806
intro 807
gen 808
mp 93 189 809
intro 810
dne 811
intro 812
intro 813
gen 814
gen 815
gen 816
mp 107 704 817
intro 818
* 69 116
* 5 116
* 17 821
= 820 822
imp 84 823
all 824
* 59 0
* 1 0
* 5 827
= 826 828
ind 84
* 69 0
= 831 1
= 0 1
* 5 0
* 17 0
= 835 70
= 1 834
mul0 1
law 838
refl 827
law 840
subst 837 827 0 839 841
refl 834
law 843
subst 836 0 827 842 844
= 1 835
mul0 5
law 847
subst 846 834 0 848 844
subst 833 834 828 845 849
mul0 59
law 851
subst 832 0 828 850 852
mp 829 830 853
* 88 17
* 855 6
= 856 1
+ 82 69
* 855 5
+ 859 855
= 860 1
+ 83 69
* 88 69
+ 863 855
= 864 1
+ 59 5
* 17 866
+ 69 17
* 88 868
* 88 1
= 869 870
* 17 6
= 1 872
mulS 5 1
law 874
refl 821
law 876
subst 873 821 866 875 877
refl 867
law 879
subst 871 866 821 878 880
= 1 869
+ 69 1
* 88 883
+ 863 870
= 884 885
* 229 8
* 229 5
* 229 1
+ 888 889
= 887 890
all 891
spec 74 17 189
spec 892 59 893
spec 886 5 894
subst 882 867 862 895 880
subst 865 867 822 881 896
+ 1 855
= 860 898
refl 858
law 900
subst 899 82 83 189 901
subst 861 862 822 897 902
mulS 69 1
law 904
subst 857 858 822 903 905
intro 906
gen 907
mp 825 854 908
gen 909
gen 910
mp 87 819 911
intro 912
* 214 5
= 914 1
* 1 18
* 5 214
= 917 1
* 1 17
+ 919 64
* 5 88
* 5 17
+ 921 922
= 923 1
+ 70 64
* 88 5
+ 926 922
+ 926 1
= 927 928
spec 66 1 189
spec 65 5 930
refl 925
law 932
subst 929 64 59 931 933
+ 1 922
= 923 935
spec 65 17 930
refl 920
law 938
subst 936 919 70 937 939
subst 924 925 77 934 940
* 5 89
+ 921 59
= 942 943
spec 74 1 189
spec 73 17 945
spec 944 5 946
subst 918 920 77 941 947
* 214 1
* 1 214
= 949 950
spec 66 18 189
spec 951 1 952
subst 915 916 77 948 953
gen 954
gen 955
gen 956
mp 81 913 957
intro 958
* 17 606
* 17 116
+ 69 961
= 960 962
imp 72 963
all 964
* 5 456
+ 59 834
= 966 967
ind 72
* 17 458
= 970 1
= 69 1
+ 59 0
+ 69 0
= 974 883
refl 973
law 976
subst 975 0 834 849 977
= 1 974
add0 59
law 980
subst 979 973 59 981 977
subst 972 973 967 978 982
= 970 70
refl 966
law 985
subst 984 456 1 462 986
subst 971 59 967 983 987
mp 968 969 988
* 88 620
= 990 1
* 17 9
s 18
* 88 993
= 994 1
+ 68 17
* 88 18
+ 997 88
= 998 1
+ 71 17
+ 855 926
+ 1001 88
= 1002 1
+ 70 17
+ 69 1004
+ 926 88
+ 855 1006
+ 855 1
= 1007 1008
* 88 6
= 1 1010
mulS 17 1
law 1012
refl 961
law 1014
subst 1011 961 1004 1013 1015
refl 1005
law 1017
subst 1009 1004 961 1016 1018
+ 1001 1
+ 855 928
= 1020 1021
* 229 88
+ 1023 5
+ 1024 1
+ 1023 8
= 1025 1026
all 1027
spec 23 69 189
spec 1028 70 1029
spec 1022 17 1030
subst 1003 1005 962 1019 1031
= 998 206
refl 996
law 1034
subst 1033 68 71 189 1035
subst 999 1000 962 1032 1036
mulS 17 8
law 1038
subst 995 996 962 1037 1039
= 990 870
addS 5 1
law 1042
refl 960
law 1044
subst 1041 606 9 1043 1045
subst 991 992 962 1040 1046
intro 1047
gen 1048
mp 965 989 1049
gen 1050
gen 1051
mp 75 959 1052
intro 1053
* 116 5
= 821 1055
imp 65 1056
all 1057
= 827 48
ind 65
= 834 1
* 0 5
= 1 1062
spec 49 1 189
refl 48
law 1065
subst 1063 48 0 1064 1066
subst 1061 0 48 1067 839
mp 1059 1060 1068
= 872 1
= 868 1
+ 64 5
* 6 17
= 1 1073
spec 62 1 189
spec 61 5 1075
refl 1055
law 1077
subst 1074 1055 1072 1076 1078
= 868 42
refl 866
law 1081
subst 1080 59 64 189 1082
subst 1071 1072 1055 1079 1083
subst 1070 866 1055 1084 875
intro 1085
gen 1086
mp 1058 1069 1087
gen 1088
mp 67 1054 1089
intro 1090
* 6 116
+ 821 116
= 1092 1093
imp 61 1094
all 1095
* 116 0
+ 827 0
= 1097 1098
ind 61
* 6 0
= 1101 1
+ 834 0
= 1 1103
add0 827
law 1105
refl 1098
law 1107
subst 1104 1098 827 1106 1108
subst 833 827 1098 1109 842
mul0 116
law 1111
subst 1102 0 1098 1110 1112
mp 1099 1100 1113
* 125 6
= 1115 1
+ 58 6
* 125 5
+ 1118 125
= 1119 1
+ 60 6
+ 69 5
+ 1122 125
= 1123 1
+ 60 5
s 1125
+ 1122 17
s 1127
= 1128 1
+ 866 1
s 1130
+ 868 5
s 1132
= 1133 1
+ 866 116
+ 868 6
= 1136 608
refl 1135
law 1138
subst 1137 866 821 878 1139
= 1 1136
addS 866 1
law 1142
subst 1141 1135 1131 1143 1139
subst 1134 1135 1093 1140 1144
= 1128 116
+ 1122 1
+ 883 5
= 1147 1148
+ 855 5
+ 1150 1
+ 1008 5
= 1151 1152
all 1153
spec 29 59 189
spec 1154 1 1155
spec 1149 5 1156
refl 1126
law 1158
subst 1146 1125 1130 1157 1159
subst 1129 1131 1093 1145 1160
addS 60 5
law 1162
subst 1124 1126 1093 1161 1163
= 1119 612
refl 1117
law 1166
subst 1165 58 60 189 1167
subst 1120 1121 1093 1164 1168
mulS 6 1
law 1170
subst 1116 1117 1093 1169 1171
intro 1172
gen 1173
mp 1096 1114 1174
gen 1175
mp 63 1091 1176
intro 1177
* 51 116
= 1179 116
imp 56 1180
all 1181
* 51 0
= 1183 0
ind 56
mul0 51
law 1186
mp 1184 1185 1187
* 51 6
= 1189 1
+ 55 51
* 51 5
+ 1192 51
= 1193 1
+ 55 0
s 1195
+ 1192 0
s 1197
= 1198 1
s 55
s 1192
= 1201 116
refl 1200
law 1203
subst 1202 55 1 189 1204
= 1198 116
add0 55
law 1207
refl 1196
law 1209
subst 1206 1195 55 1208 1210
subst 1199 1200 116 1205 1211
addS 55 0
law 1213
subst 1194 1196 116 1212 1214
mulS 51 1
law 1216
subst 1190 1191 116 1215 1217
intro 1218
gen 1219
mp 1182 1188 1220
mp 57 1178 1221
intro 1222
* 5 51
= 1224 1
+ 827 1
+ 834 5
= 1227 1
spec 3 1 189
= 1227 13
refl 1226
law 1231
subst 1230 827 0 839 1232
subst 1228 2 1 1229 1233
mulS 1 0
law 1235
subst 1225 1226 1 1234 1236
gen 1237
mp 54 1223 1238
intro 1239
* 0 116
= 1241 0
imp 49 1242
all 1243
* 0 0
= 1245 0
ind 49
mul0 0
law 1248
mp 1246 1247 1249
* 0 6
= 1251 1
+ 48 0
+ 1062 0
= 1254 1
add0 48
law 1256
subst 1255 48 0 189 1257
mulS 0 1
law 1259
subst 1252 1253 0 1258 1260
intro 1261
gen 1262
mp 1244 1250 1263
mp 50 1240 1264
intro 1265
= 89 25
imp 1267 279
= 238 8
= 229 5
imp 1269 1270
all 1271
spec 40 17 189
spec 1272 5 1273
spec 1268 1 1274
+ 5 88
= 1276 1
spec 14 5 451
subst 1277 13 8 1278 189
= 89 206
spec 15 17 189
spec 1280 1 1281
subst 228 42 8 1279 1282
mp 36 1275 1283
intro 1284
gen 1285
gen 1286
gen 1287
mp 47 1266 1288
intro 1289
+ 17 116
= 1291 606
imp 1292 37
imp 38 1293
all 1294
= 458 456
imp 1296 123
ind 38
= 540 1
subst 1299 456 1 462 189
subst 376 458 1 1300 629
intro 1301
mp 1297 1298 1302
s 25
= 1304 9
inj 25 8
law 1306
s 143
= 1308 1
+ 88 6
= 1310 1
subst 1311 606 9 1043 189
= 1 1310
addS 17 1
law 1314
refl 1291
law 1316
subst 1313 1291 1304 1315 1317
subst 1309 1291 9 1312 1318
mp 1305 1307 1319
mp 36 189 1320
intro 1321
intro 1322
gen 1323
mp 1295 1303 1324
gen 1325
gen 1326
mp 41 1290 1327
intro 1328
+ 88 18
= 1330 1
+ 214 5
= 1332 1
+ 772 1
+ 17 88
+ 1335 1
+ 17 89
= 1336 1337
spec 758 17 759
spec 1338 1 1339
= 1332 13
spec 1280 5 1281
refl 19
law 1343
subst 1341 18 772 1342 1344
subst 1333 1334 31 1340 1345
= 1 1332
+ 214 1
+ 88 25
= 1348 1349
= 731 713
all 1351
spec 23 17 189
spec 1352 5 1353
spec 1350 1 1354
subst 1347 19 20 1355 1344
subst 1331 19 31 1346 1356
gen 1357
gen 1358
gen 1359
mp 35 1329 1360
intro 1361
+ 17 13
+ 143 17
= 1 1364
spec 1352 1 1353
spec 757 5 1366
refl 26
law 1368
subst 1365 26 1363 1367 1369
= 1330 89
refl 20
law 1372
subst 1371 8 13 640 1373
subst 1331 1363 26 1370 1374
subst 1333 20 26 1375 1355
gen 1376
gen 1377
gen 1378
mp 30 1362 1379
intro 1380
+ 18 116
+ 17 606
= 1382 1383
imp 21 1384
all 1385
+ 8 0
+ 5 456
= 1387 1388
ind 21
+ 18 0
= 1391 1
= 1 458
refl 456
law 1394
subst 1393 456 1 462 1395
refl 8
law 1397
subst 205 1 456 1396 1398
add0 8
law 1400
subst 1392 8 1388 1399 1401
mp 1389 1390 1402
+ 214 6
= 1404 1
s 19
s 1332
= 1407 1
s 20
s 1330
= 1410 1
+ 17 9
+ 88 993
= 1413 89
= 1 620
subst 1415 606 9 1043 688
refl 1412
law 1417
subst 1414 9 606 1416 1418
= 1 1413
addS 17 8
law 1421
subst 1420 1412 1409 1422 1418
subst 1411 1412 1383 1419 1423
= 1407 116
refl 1406
law 1426
subst 1425 19 20 189 1427
subst 1408 1409 1383 1424 1428
addS 18 1
law 1430
subst 1405 1406 1383 1429 1431
intro 1432
gen 1433
mp 1386 1403 1434
gen 1435
gen 1436
mp 24 1381 1437
intro 1438
+ 116 5
= 606 1440
imp 14 1441
all 1442
= 456 2
ind 14
= 458 1
= 1 156
refl 2
law 1448
subst 1447 2 1 1229 1449
subst 1446 1 2 1450 462
mp 1444 1445 1451
= 993 1
s 13
+ 6 17
= 1 1455
spec 11 1 189
spec 10 5 1457
refl 1440
law 1459
subst 1456 1440 1454 1458 1460
= 993 116
refl 9
law 1463
subst 1462 8 13 189 1464
subst 1453 1454 1440 1461 1465
subst 621 9 1440 1466 1043
intro 1467
gen 1468
mp 1443 1452 1469
gen 1470
mp 16 1439 1471
intro 1472
+ 6 116
s 606
= 1474 1475
imp 10 1476
all 1477
+ 116 0
= 1479 457
ind 10
+ 6 0
= 1482 1
subst 570 1 456 1396 595
add0 116
law 1485
subst 1483 116 457 1484 1486
mp 1480 1481 1487
+ 125 6
= 1489 1
s 7
s 622
= 1492 1
s 9
s 993
= 1495 116
refl 1494
law 1497
subst 1496 9 606 1416 1498
= 1492 116
refl 1491
law 1501
subst 1500 7 9 189 1502
subst 1493 1494 1475 1499 1503
addS 6 1
law 1505
subst 1490 1491 1475 1504 1506
intro 1507
gen 1508
mp 1478 1488 1509
gen 1510
mp 12 1473 1511
intro 1512
+ 0 116
= 1514 116
imp 3 1515
all 1516
+ 0 0
= 1518 0
ind 3
add0 0
law 1521
mp 1519 1520 1522
+ 0 6
= 1524 1
s 2
s 156
= 1527 116
refl 1526
law 1529
subst 1528 2 1 189 1530
addS 0 1
law 1532
subst 1525 1526 116 1531 1533
intro 1534
gen 1535
mp 1517 1523 1536
mp 4 1513 1537"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((((0 + n1) = n0) → False) → ((n0 + n1) = 0)) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((0 + n1) = n0) → False) → ((n0 + n1) = 0)) → (n1 = n0)))) :=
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
