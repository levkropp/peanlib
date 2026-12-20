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
z
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
= 1 0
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
+ 5 5
= 156 0
imp 157 91
+ 0 5
= 159 5
imp 158 160
= 8 0
imp 162 91
= 2 5
imp 163 164
= 18 0
imp 166 91
= 159 17
imp 167 168
= 25 0
imp 170 91
= 2 17
imp 171 172
imp 173 123
imp 169 174
= 143 0
imp 176 91
= 159 88
imp 177 178
= 89 0
imp 180 91
= 2 88
imp 181 182
imp 183 123
imp 179 184
all 185
v n4
+ 187 5
= 188 17
imp 189 91
= 18 187
imp 190 191
+ 187 1
= 193 17
imp 194 91
= 25 187
imp 195 196
imp 197 123
imp 192 198
all 199
all 200
hyp
spec 154 5 202
spec 201 0 203
spec 186 1 204
spec 175 5 205
mp 165 206 202
spec 3 5 202
intro 208
mp 161 207 209
intro 210
gen 211
gen 212
intro 213
= 18 25
+ 1 88
= 216 13
= 88 5
imp 217 218
all 219
spec 46 5 202
spec 220 1 221
spec 44 17 222
+ 88 17
= 224 1
= 1 143
refl 25
law 227
subst 226 25 88 202 228
subst 225 88 25 229 202
mp 215 223 230
intro 231
mp 92 202 202
mp 148 232 233
mp 123 202 234
intro 235
= 17 88
= 143 1
= 188 1
subst 239 17 88 202 202
= 143 13
subst 241 17 88 202 228
subst 238 89 88 240 242
mp 148 232 243
intro 244
= 193 88
imp 246 91
all 247
imp 248 91
= 89 187
imp 250 91
all 251
imp 252 91
= 193 5
imp 254 91
all 255
imp 256 91
= 8 187
imp 258 91
all 259
imp 260 91
= 88 1
imp 261 262
imp 257 263
spec 141 17 202
spec 264 88 265
spec 251 5 202
mp 146 267 202
intro 268
mp 253 266 269
spec 247 1 202
mp 90 271 202
intro 272
mp 249 270 273
mp 237 245 274
mp 123 202 275
intro 276
mp 92 236 277
intro 278
dne 279
intro 280
mp 145 202 202
mp 146 281 282
mp 123 202 283
intro 284
= 88 17
= 143 89
spec 44 88 222
+ 187 17
= 289 1
= 1 188
refl 89
law 292
subst 291 89 17 202 293
subst 290 17 89 294 202
mp 287 288 295
intro 296
subst 238 88 17 202 202
= 188 13
subst 299 88 17 202 293
subst 239 25 17 298 300
mp 90 297 301
intro 302
v n5
+ 304 1
= 305 5
imp 306 91
all 307
imp 308 91
= 8 304
imp 310 91
all 311
imp 312 91
= 187 1
imp 313 314
imp 309 315
spec 141 88 202
spec 316 17 317
spec 247 5 202
mp 144 319 202
intro 320
mp 249 318 321
spec 251 1 202
mp 148 323 202
intro 324
mp 253 322 325
mp 286 303 326
intro 327
mp 148 328 233
mp 123 202 329
intro 330
mp 123 202 296
intro 332
mp 92 331 333
intro 334
dne 335
mp 123 202 336
intro 337
mp 145 285 338
intro 339
dne 340
intro 341
intro 342
gen 343
gen 344
gen 345
gen 346
mp 155 214 347
intro 348
= 126 17
imp 350 91
all 351
imp 352 91
spec 112 5 202
s 88
+ 355 1
= 356 17
imp 357 91
all 358
imp 359 91
= 356 5
imp 361 91
all 362
imp 363 91
imp 98 364
imp 360 365
s 187
+ 367 1
= 368 17
imp 369 91
all 370
imp 371 91
= 368 5
imp 373 91
all 374
imp 375 91
imp 98 376
imp 372 377
all 378
spec 106 6 202
spec 379 1 380
spec 366 5 381
= 17 1
imp 383 91
imp 384 364
imp 102 385
spec 133 5 202
spec 386 1 387
mp 98 388 202
mp 124 389 202
mp 130 382 390
mp 138 391 202
mp 353 354 392
intro 393
dne 394
intro 395
intro 396
gen 397
gen 398
mp 142 349 399
intro 400
spec 121 1 202
mp 115 402 202
= 368 88
imp 404 91
all 405
imp 406 91
spec 405 1 202
+ 367 5
= 409 1
= 1 88
= 1 289
refl 143
law 413
subst 412 143 17 202 414
refl 17
law 416
subst 411 17 143 415 417
= 409 193
= 1 17
refl 5
law 421
subst 420 5 116 202 422
+ 51 216
+ 88 116
+ 187 6
= 1 426
= 426 1
+ 51 1
+ 88 429
+ 51 5
+ 187 431
= 432 1
+ 51 89
+ 51 188
= 435 429
+ 1 187
= 193 437
spec 15 88 202
spec 438 1 439
refl 434
law 441
subst 436 89 216 440 442
+ 187 429
+ 51 193
= 444 445
+ 304 8
+ 5 305
= 447 448
all 449
spec 34 88 202
spec 450 51 451
spec 446 1 452
subst 433 434 424 443 453
= 426 193
= 6 1
+ 1 51
spec 15 1 202
spec 14 51 458
+ 5 51
= 1 460
= 460 1
+ 1 0
s 463
+ 5 0
s 465
= 466 116
add0 1
law 468
refl 464
law 470
subst 467 463 1 469 471
addS 1 0
law 473
subst 462 464 116 472 474
refl 457
law 476
subst 461 457 116 475 477
subst 456 457 429 459 478
refl 425
law 480
subst 455 116 429 479 481
subst 428 430 424 454 482
subst 427 425 424 483 481
+ 51 88
+ 485 1
+ 51 187
+ 487 5
= 488 1
+ 487 1
= 490 445
+ 431 1
+ 51 8
= 492 493
all 494
spec 23 51 202
spec 495 88 496
spec 491 1 497
subst 489 434 424 443 498
= 409 13
= 367 1
+ 88 51
spec 438 51 439
+ 187 51
= 1 504
= 504 1
+ 88 0
s 507
+ 187 0
s 509
= 510 116
add0 88
law 512
refl 508
law 514
subst 511 507 88 513 515
addS 88 0
law 517
subst 506 508 355 516 518
refl 502
law 520
subst 505 502 355 519 521
subst 501 502 485 503 522
refl 356
law 524
subst 500 355 485 523 525
subst 410 486 424 499 526
subst 410 424 425 484 527
subst 419 116 5 423 528
subst 410 143 17 418 529
mp 357 408 530
intro 531
mp 407 202 532
intro 533
gen 534
mp 119 403 535
intro 536
dne 537
mp 360 202 538
intro 539
= 88 89
= 1 5
refl 1
law 543
subst 542 1 0 202 544
= 1 507
+ 17 0
add0 17
law 548
refl 547
law 550
subst 546 547 17 549 551
subst 541 0 1 545 552
subst 262 25 5 202 553
mp 37 202 554
intro 555
dne 556
mp 360 202 557
intro 558
mp 115 540 559
intro 560
dne 561
mp 360 202 562
intro 563
gen 564
mp 97 202 565
intro 566
dne 567
intro 568
intro 569
gen 570
gen 571
mp 134 401 572
intro 573
= 116 0
imp 575 91
= 6 116
imp 577 91
all 578
imp 579 91
imp 576 580
imp 121 581
all 582
= 0 0
imp 584 91
= 0 116
imp 586 91
all 587
imp 588 91
imp 585 589
ind 121
refl 0
law 592
mp 584 202 593
intro 594
dne 595
intro 596
mp 590 591 597
= 116 116
spec 578 1 202
refl 116
law 601
mp 599 600 602
intro 603
intro 604
intro 605
gen 606
mp 583 598 607
mp 122 574 608
intro 609
nz 1
law 611
+ 5 116
= 613 465
+ 1 6
= 615 463
= 6 0
imp 616 617
+ 1 125
= 619 13
= 125 5
imp 620 621
all 622
spec 46 116 202
spec 623 0 624
spec 618 5 625
+ 17 6
= 627 1
+ 125 5
= 629 1
= 1 547
add0 5
law 632
refl 465
law 634
subst 631 465 5 633 635
subst 630 5 465 636 202
+ 51 13
= 1 629
+ 51 17
+ 640 5
= 641 1
+ 51 18
= 643 429
= 25 42
spec 15 5 202
spec 645 1 646
refl 493
law 648
subst 644 8 13 647 649
+ 640 1
+ 51 25
= 651 652
spec 495 5 496
spec 653 1 654
subst 642 493 638 650 655
= 629 13
= 125 1
spec 645 51 646
+ 17 51
= 1 660
= 660 1
s 547
= 663 116
refl 466
law 665
subst 664 465 5 633 666
addS 5 0
law 668
subst 662 466 6 667 669
refl 460
law 671
subst 661 460 6 670 672
subst 658 460 431 659 673
refl 7
law 675
subst 657 6 431 674 676
subst 630 492 638 656 677
subst 639 7 638 678 676
+ 5 429
+ 17 431
= 681 1
+ 17 429
= 683 652
+ 88 8
+ 5 89
= 685 686
all 687
spec 34 5 202
spec 688 51 689
spec 684 1 690
subst 682 493 638 650 691
= 627 25
refl 613
law 694
subst 693 116 429 479 695
subst 628 680 638 692 696
subst 628 638 7 679 697
subst 628 7 465 637 698
mp 614 626 699
mp 575 612 700
mp 91 202 701
intro 702
gen 703
mp 110 202 704
intro 705
dne 706
intro 707
gen 708
mp 113 610 709
intro 710
all 195
imp 712 91
= 305 88
imp 714 91
all 715
imp 716 91
+ 187 8
= 718 17
spec 715 8 202
+ 304 18
= 721 1
subst 411 17 89 294 417
= 721 13
= 1 187
+ 304 17
= 1 726
refl 188
law 728
subst 727 188 88 202 729
refl 88
law 731
subst 725 88 188 730 732
+ 5 187
+ 1 734
+ 188 1
+ 726 5
= 1 737
= 737 1
+ 734 1
+ 17 304
+ 741 5
= 742 1
+ 5 437
spec 688 1 689
spec 32 187 745
+ 5 193
+ 304 5
+ 17 748
= 749 25
+ 1 304
= 305 751
spec 15 187 202
spec 752 1 753
refl 747
law 755
subst 750 193 437 754 756
+ 741 1
+ 17 305
= 758 759
+ 143 1
= 761 685
all 762
spec 23 5 202
spec 763 187 764
spec 760 1 765
subst 743 747 744 757 766
subst 743 744 735 746 767
= 737 13
spec 752 5 753
refl 736
law 771
subst 769 188 734 770 772
subst 739 740 735 768 773
subst 738 736 735 774 772
+ 187 13
+ 5 17
+ 304 777
= 778 1
+ 1 188
+ 5 726
= 781 8
refl 780
law 783
subst 782 188 734 770 784
v n6
+ 786 8
+ 786 1
+ 5 788
= 787 789
all 790
spec 34 187 202
spec 791 1 792
spec 449 5 793
subst 779 780 735 785 794
= 721 305
refl 718
law 797
subst 796 8 13 647 798
subst 722 776 735 795 799
subst 722 735 736 775 800
subst 724 188 88 733 801
subst 722 89 17 723 802
mp 719 720 803
intro 804
mp 717 202 805
intro 806
gen 807
mp 93 202 808
intro 809
dne 810
mp 713 202 811
intro 812
gen 813
mp 93 202 814
intro 815
dne 816
intro 817
intro 818
gen 819
gen 820
gen 821
mp 107 711 822
intro 823
* 69 116
* 5 116
* 17 826
= 825 827
imp 84 828
all 829
* 59 0
* 1 0
* 5 832
= 831 833
ind 84
* 69 0
= 836 1
= 0 1
* 5 0
* 17 0
= 840 70
= 1 839
mul0 1
law 843
refl 832
law 845
subst 842 832 0 844 846
refl 839
law 848
subst 841 0 832 847 849
= 1 840
mul0 5
law 852
subst 851 839 0 853 849
subst 838 839 833 850 854
mul0 59
law 856
subst 837 0 833 855 857
mp 834 835 858
* 88 17
* 860 6
= 861 1
+ 82 69
* 860 5
+ 864 860
= 865 1
+ 83 69
* 88 69
+ 868 860
= 869 1
+ 59 5
* 17 871
+ 69 17
* 88 873
* 88 1
= 874 875
* 17 6
= 1 877
mulS 5 1
law 879
refl 826
law 881
subst 878 826 871 880 882
refl 872
law 884
subst 876 871 826 883 885
= 1 874
+ 69 1
* 88 888
+ 868 875
= 889 890
* 187 8
* 187 5
* 187 1
+ 893 894
= 892 895
all 896
spec 74 17 202
spec 897 59 898
spec 891 5 899
subst 887 872 867 900 885
subst 870 872 827 886 901
+ 1 860
= 865 903
refl 863
law 905
subst 904 82 83 202 906
subst 866 867 827 902 907
mulS 69 1
law 909
subst 862 863 827 908 910
intro 911
gen 912
mp 830 859 913
gen 914
gen 915
mp 87 824 916
intro 917
* 224 5
= 919 1
* 1 18
* 5 224
= 922 1
* 1 17
+ 924 64
* 5 88
* 5 17
+ 926 927
= 928 1
+ 70 64
* 88 5
+ 931 927
+ 931 1
= 932 933
spec 66 1 202
spec 65 5 935
refl 930
law 937
subst 934 64 59 936 938
+ 1 927
= 928 940
spec 65 17 935
refl 925
law 943
subst 941 924 70 942 944
subst 929 930 77 939 945
* 5 89
+ 926 59
= 947 948
spec 74 1 202
spec 73 17 950
spec 949 5 951
subst 923 925 77 946 952
* 224 1
* 1 224
= 954 955
spec 66 18 202
spec 956 1 957
subst 920 921 77 953 958
gen 959
gen 960
gen 961
mp 81 918 962
intro 963
* 17 613
* 17 116
+ 69 966
= 965 967
imp 72 968
all 969
* 5 463
+ 59 839
= 971 972
ind 72
* 17 465
= 975 1
= 69 1
+ 59 0
+ 69 0
= 979 888
refl 978
law 981
subst 980 0 839 854 982
= 1 979
add0 59
law 985
subst 984 978 59 986 982
subst 977 978 972 983 987
= 975 70
refl 971
law 990
subst 989 463 1 469 991
subst 976 59 972 988 992
mp 973 974 993
* 88 627
= 995 1
* 17 9
s 18
* 88 998
= 999 1
+ 68 17
* 88 18
+ 1002 88
= 1003 1
+ 71 17
+ 860 931
+ 1006 88
= 1007 1
+ 70 17
+ 69 1009
+ 931 88
+ 860 1011
+ 860 1
= 1012 1013
* 88 6
= 1 1015
mulS 17 1
law 1017
refl 966
law 1019
subst 1016 966 1009 1018 1020
refl 1010
law 1022
subst 1014 1009 966 1021 1023
+ 1006 1
+ 860 933
= 1025 1026
* 187 88
+ 1028 5
+ 1029 1
+ 1028 8
= 1030 1031
all 1032
spec 23 69 202
spec 1033 70 1034
spec 1027 17 1035
subst 1008 1010 967 1024 1036
= 1003 216
refl 1001
law 1039
subst 1038 68 71 202 1040
subst 1004 1005 967 1037 1041
mulS 17 8
law 1043
subst 1000 1001 967 1042 1044
= 995 875
addS 5 1
law 1047
refl 965
law 1049
subst 1046 613 9 1048 1050
subst 996 997 967 1045 1051
intro 1052
gen 1053
mp 970 994 1054
gen 1055
gen 1056
mp 75 964 1057
intro 1058
* 116 5
= 826 1060
imp 65 1061
all 1062
= 832 48
ind 65
= 839 1
* 0 5
= 1 1067
spec 49 1 202
refl 48
law 1070
subst 1068 48 0 1069 1071
subst 1066 0 48 1072 844
mp 1064 1065 1073
= 877 1
= 873 1
+ 64 5
* 6 17
= 1 1078
spec 62 1 202
spec 61 5 1080
refl 1060
law 1082
subst 1079 1060 1077 1081 1083
= 873 42
refl 871
law 1086
subst 1085 59 64 202 1087
subst 1076 1077 1060 1084 1088
subst 1075 871 1060 1089 880
intro 1090
gen 1091
mp 1063 1074 1092
gen 1093
mp 67 1059 1094
intro 1095
* 6 116
+ 826 116
= 1097 1098
imp 61 1099
all 1100
* 116 0
+ 832 0
= 1102 1103
ind 61
* 6 0
= 1106 1
+ 839 0
= 1 1108
add0 832
law 1110
refl 1103
law 1112
subst 1109 1103 832 1111 1113
subst 838 832 1103 1114 847
mul0 116
law 1116
subst 1107 0 1103 1115 1117
mp 1104 1105 1118
* 125 6
= 1120 1
+ 58 6
* 125 5
+ 1123 125
= 1124 1
+ 60 6
+ 69 5
+ 1127 125
= 1128 1
+ 60 5
s 1130
+ 1127 17
s 1132
= 1133 1
+ 871 1
s 1135
+ 873 5
s 1137
= 1138 1
+ 871 116
+ 873 6
= 1141 615
refl 1140
law 1143
subst 1142 871 826 883 1144
= 1 1141
addS 871 1
law 1147
subst 1146 1140 1136 1148 1144
subst 1139 1140 1098 1145 1149
= 1133 116
+ 1127 1
+ 888 5
= 1152 1153
+ 860 5
+ 1155 1
+ 1013 5
= 1156 1157
all 1158
spec 29 59 202
spec 1159 1 1160
spec 1154 5 1161
refl 1131
law 1163
subst 1151 1130 1135 1162 1164
subst 1134 1136 1098 1150 1165
addS 60 5
law 1167
subst 1129 1131 1098 1166 1168
= 1124 619
refl 1122
law 1171
subst 1170 58 60 202 1172
subst 1125 1126 1098 1169 1173
mulS 6 1
law 1175
subst 1121 1122 1098 1174 1176
intro 1177
gen 1178
mp 1101 1119 1179
gen 1180
mp 63 1096 1181
intro 1182
* 51 116
= 1184 116
imp 56 1185
all 1186
* 51 0
= 1188 0
ind 56
mul0 51
law 1191
mp 1189 1190 1192
* 51 6
= 1194 1
+ 55 51
* 51 5
+ 1197 51
= 1198 1
+ 55 0
s 1200
+ 1197 0
s 1202
= 1203 1
s 55
s 1197
= 1206 116
refl 1205
law 1208
subst 1207 55 1 202 1209
= 1203 116
add0 55
law 1212
refl 1201
law 1214
subst 1211 1200 55 1213 1215
subst 1204 1205 116 1210 1216
addS 55 0
law 1218
subst 1199 1201 116 1217 1219
mulS 51 1
law 1221
subst 1195 1196 116 1220 1222
intro 1223
gen 1224
mp 1187 1193 1225
mp 57 1183 1226
intro 1227
* 5 51
= 1229 1
+ 832 1
+ 839 5
= 1232 1
spec 3 1 202
= 1232 13
refl 1231
law 1236
subst 1235 832 0 844 1237
subst 1233 2 1 1234 1238
mulS 1 0
law 1240
subst 1230 1231 1 1239 1241
gen 1242
mp 54 1228 1243
intro 1244
* 0 116
= 1246 0
imp 49 1247
all 1248
* 0 0
= 1250 0
ind 49
mul0 0
law 1253
mp 1251 1252 1254
* 0 6
= 1256 1
+ 48 0
+ 1067 0
= 1259 1
add0 48
law 1261
subst 1260 48 0 202 1262
mulS 0 1
law 1264
subst 1257 1258 0 1263 1265
intro 1266
gen 1267
mp 1249 1255 1268
mp 50 1245 1269
intro 1270
= 89 25
imp 1272 286
= 193 8
= 187 5
imp 1274 1275
all 1276
spec 40 17 202
spec 1277 5 1278
spec 1273 1 1279
+ 5 88
= 1281 1
spec 14 5 458
subst 1282 13 8 1283 202
= 89 216
spec 15 17 202
spec 1285 1 1286
subst 238 42 8 1284 1287
mp 36 1280 1288
intro 1289
gen 1290
gen 1291
gen 1292
mp 47 1271 1293
intro 1294
+ 17 116
= 1296 613
imp 1297 37
imp 38 1298
all 1299
= 465 463
imp 1301 123
ind 38
= 547 1
subst 1304 463 1 469 202
subst 383 465 1 1305 636
intro 1306
mp 1302 1303 1307
s 25
= 1309 9
inj 25 8
law 1311
s 143
= 1313 1
+ 88 6
= 1315 1
subst 1316 613 9 1048 202
= 1 1315
addS 17 1
law 1319
refl 1296
law 1321
subst 1318 1296 1309 1320 1322
subst 1314 1296 9 1317 1323
mp 1310 1312 1324
mp 36 202 1325
intro 1326
intro 1327
gen 1328
mp 1300 1308 1329
gen 1330
gen 1331
mp 41 1295 1332
intro 1333
+ 88 18
= 1335 1
+ 224 5
= 1337 1
+ 777 1
+ 17 88
+ 1340 1
+ 17 89
= 1341 1342
spec 763 17 764
spec 1343 1 1344
= 1337 13
spec 1285 5 1286
refl 19
law 1348
subst 1346 18 777 1347 1349
subst 1338 1339 31 1345 1350
= 1 1337
+ 224 1
+ 88 25
= 1353 1354
= 736 718
all 1356
spec 23 17 202
spec 1357 5 1358
spec 1355 1 1359
subst 1352 19 20 1360 1349
subst 1336 19 31 1351 1361
gen 1362
gen 1363
gen 1364
mp 35 1334 1365
intro 1366
+ 17 13
+ 143 17
= 1 1369
spec 1357 1 1358
spec 762 5 1371
refl 26
law 1373
subst 1370 26 1368 1372 1374
= 1335 89
refl 20
law 1377
subst 1376 8 13 647 1378
subst 1336 1368 26 1375 1379
subst 1338 20 26 1380 1360
gen 1381
gen 1382
gen 1383
mp 30 1367 1384
intro 1385
+ 18 116
+ 17 613
= 1387 1388
imp 21 1389
all 1390
+ 8 0
+ 5 463
= 1392 1393
ind 21
+ 18 0
= 1396 1
= 1 465
refl 463
law 1399
subst 1398 463 1 469 1400
refl 8
law 1402
subst 215 1 463 1401 1403
add0 8
law 1405
subst 1397 8 1393 1404 1406
mp 1394 1395 1407
+ 224 6
= 1409 1
s 19
s 1337
= 1412 1
s 20
s 1335
= 1415 1
+ 17 9
+ 88 998
= 1418 89
= 1 627
subst 1420 613 9 1048 695
refl 1417
law 1422
subst 1419 9 613 1421 1423
= 1 1418
addS 17 8
law 1426
subst 1425 1417 1414 1427 1423
subst 1416 1417 1388 1424 1428
= 1412 116
refl 1411
law 1431
subst 1430 19 20 202 1432
subst 1413 1414 1388 1429 1433
addS 18 1
law 1435
subst 1410 1411 1388 1434 1436
intro 1437
gen 1438
mp 1391 1408 1439
gen 1440
gen 1441
mp 24 1386 1442
intro 1443
+ 116 5
= 613 1445
imp 14 1446
all 1447
= 463 2
ind 14
= 465 1
= 1 159
refl 2
law 1453
subst 1452 2 1 1234 1454
subst 1451 1 2 1455 469
mp 1449 1450 1456
= 998 1
s 13
+ 6 17
= 1 1460
spec 11 1 202
spec 10 5 1462
refl 1445
law 1464
subst 1461 1445 1459 1463 1465
= 998 116
refl 9
law 1468
subst 1467 8 13 202 1469
subst 1458 1459 1445 1466 1470
subst 628 9 1445 1471 1048
intro 1472
gen 1473
mp 1448 1457 1474
gen 1475
mp 16 1444 1476
intro 1477
+ 6 116
s 613
= 1479 1480
imp 10 1481
all 1482
+ 116 0
= 1484 464
ind 10
+ 6 0
= 1487 1
subst 577 1 463 1401 602
add0 116
law 1490
subst 1488 116 464 1489 1491
mp 1485 1486 1492
+ 125 6
= 1494 1
s 7
s 629
= 1497 1
s 9
s 998
= 1500 116
refl 1499
law 1502
subst 1501 9 613 1421 1503
= 1497 116
refl 1496
law 1506
subst 1505 7 9 202 1507
subst 1498 1499 1480 1504 1508
addS 6 1
law 1510
subst 1495 1496 1480 1509 1511
intro 1512
gen 1513
mp 1483 1493 1514
gen 1515
mp 12 1478 1516
intro 1517
+ 0 116
= 1519 116
imp 3 1520
all 1521
+ 0 0
= 1523 0
ind 3
add0 0
law 1526
mp 1524 1525 1527
+ 0 6
= 1529 1
s 2
s 159
= 1532 116
refl 1531
law 1534
subst 1533 2 1 202 1535
addS 0 1
law 1537
subst 1530 1531 116 1536 1538
intro 1539
gen 1540
mp 1522 1528 1541
mp 4 1518 1542"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 + n1) = 0) → False) → ((0 + n1) = n0)) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 + n1) = 0) → False) → ((0 + n1) = n0)) → (n1 = n0)))) :=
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
