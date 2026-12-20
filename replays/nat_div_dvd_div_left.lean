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
  peanis_table% "v n2
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
* 9 1
= 10 0
imp 11 5
all 12
imp 13 5
z
= 9 15
= 3 15
imp 16 17
s 15
+ 19 1
v n4
= 20 21
imp 22 5
all 23
imp 24 5
s 3
+ 26 1
v n5
= 27 28
imp 29 5
all 30
imp 31 5
* 21 0
+ 33 1
= 34 9
imp 35 5
imp 32 36
imp 37 5
imp 38 5
all 39
imp 40 5
imp 25 41
imp 42 5
imp 18 43
imp 44 5
= 21 15
= 1 15
imp 46 47
= 20 28
imp 49 5
all 50
imp 51 5
v n6
= 27 53
imp 54 5
all 55
imp 56 5
* 28 3
+ 58 1
= 59 9
imp 60 5
imp 57 61
imp 62 5
imp 63 5
all 64
imp 65 5
imp 52 66
imp 67 5
imp 48 68
imp 69 5
imp 70 8
imp 45 71
all 72
all 73
imp 14 74
imp 8 75
all 76
all 77
all 78"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 5 1
= 25 5
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 86
all 107
imp 108 86
= 105 5
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 17
+ 125 1
+ 104 5
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 17
+ 138 1
* 104 5
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 17
+ 151 1
= 152 6
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 7 5
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 5
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 1 0
imp 174 86
s 1
= 5 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 8 17
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 8 0
imp 199 174
all 200
all 201
* 17 176
* 5 176
= 203 204
imp 205 37
imp 109 206
all 207
all 208
all 209
all 206
all 211
all 212
+ 51 1
= 214 5
imp 215 86
all 216
imp 217 86
imp 218 180
all 219
= 214 6
imp 221 86
all 222
imp 223 86
all 224
s 104
= 7 226
imp 227 86
all 228
imp 229 86
* 226 1
+ 231 5
= 232 17
imp 233 86
all 234
imp 235 86
imp 236 86
imp 230 237
imp 238 86
imp 239 86
all 240
imp 241 86
all 242
all 243
= 7 104
imp 245 86
all 246
imp 247 86
+ 66 1
= 249 104
imp 250 86
imp 248 251
imp 252 86
imp 253 86
all 254
imp 255 86
imp 256 86
all 257
imp 258 86
imp 218 259
all 260
all 261
= 17 0
= 5 0
imp 263 264
= 214 104
imp 266 86
all 267
imp 268 86
= 7 119
imp 270 86
all 271
imp 272 86
* 104 17
+ 274 1
= 275 119
imp 276 86
imp 273 277
imp 278 86
imp 279 86
all 280
imp 281 86
imp 269 282
imp 283 86
imp 265 284
imp 285 86
imp 253 286
all 287
all 288
all 289
all 290
imp 264 174
= 214 17
imp 293 86
all 294
imp 295 86
imp 296 256
imp 297 86
imp 292 298
imp 299 86
imp 300 86
all 301
imp 302 86
all 303
all 304
= 7 17
imp 306 86
all 307
imp 308 86
imp 183 309
all 310
all 311
s 119
+ 313 1
v n5
s 315
= 314 316
imp 317 86
all 318
imp 319 86
* 313 5
+ 321 104
= 322 315
* 313 1
+ 324 17
= 325 315
imp 326 187
imp 323 327
imp 320 328
all 329
all 330
all 331
all 332
all 333
all 334
+ 226 1
= 336 315
imp 337 86
all 338
imp 339 86
* 119 104
+ 341 17
= 342 315
imp 343 86
imp 340 344
imp 345 86
= 7 315
imp 347 86
all 348
imp 349 86
* 119 5
+ 351 1
= 352 315
imp 353 86
imp 350 354
imp 355 86
= 104 5
= 17 1
imp 358 86
imp 357 359
imp 360 86
imp 356 361
imp 346 362
all 363
all 364
all 365
all 366
all 367
all 368
imp 263 174
+ 140 1
= 371 119
imp 372 86
imp 273 373
imp 374 86
imp 375 86
all 376
imp 377 86
imp 269 378
imp 379 86
imp 370 380
imp 381 86
imp 382 96
imp 286 383
all 384
all 385
all 386
all 387
* 104 1
= 389 17
imp 390 86
all 391
imp 392 86
= 371 17
imp 394 86
imp 273 395
imp 396 86
imp 397 86
all 398
imp 399 86
imp 269 400
imp 401 86
imp 370 402
imp 403 86
= 67 5
imp 404 405
imp 393 406
all 407
all 408
all 409
imp 405 86
all 411
imp 412 86
= 389 5
imp 414 86
all 415
imp 416 86
imp 413 417
imp 393 418
all 419
all 420
all 421
= 0 0
imp 423 174
= 214 0
imp 425 86
all 426
imp 427 86
= 7 0
imp 429 86
all 430
imp 431 86
* 0 5
+ 433 1
= 434 17
imp 435 86
imp 432 436
imp 437 86
imp 438 86
all 439
imp 440 86
imp 428 441
imp 442 86
imp 424 443
imp 444 86
imp 445 174
all 446
all 447
= 119 0
imp 449 263
= 214 315
imp 451 86
all 452
imp 453 86
v n6
= 7 455
imp 456 86
all 457
imp 458 86
* 315 104
+ 460 1
= 461 119
imp 462 86
imp 459 463
imp 464 86
imp 465 86
all 466
imp 467 86
imp 454 468
imp 469 86
imp 450 470
imp 471 86
= 315 0
imp 473 264
= 214 455
imp 475 86
all 476
imp 477 86
v n7
= 7 479
imp 480 86
all 481
imp 482 86
* 455 17
+ 484 1
= 485 315
imp 486 86
imp 483 487
imp 488 86
imp 489 86
all 490
imp 491 86
imp 478 492
imp 493 86
imp 474 494
imp 495 86
imp 473 174
* 455 5
+ 498 1
= 499 119
imp 500 86
imp 483 501
imp 502 86
imp 503 86
all 504
imp 505 86
imp 478 506
imp 507 86
imp 497 508
imp 509 86
= 66 1
imp 510 511
imp 496 512
imp 472 513
all 514
all 515
all 516
imp 393 517
imp 413 518
all 519
all 520
all 521
= 499 315
imp 523 86
imp 483 524
imp 525 86
imp 526 86
all 527
imp 528 86
imp 478 529
imp 530 86
imp 497 531
imp 532 86
imp 533 86
all 534
= 249 455
imp 536 86
imp 248 537
imp 538 86
imp 539 86
all 540
imp 541 86
imp 296 542
imp 543 86
imp 292 544
imp 545 86
imp 546 86
all 547
imp 548 86
hyp
spec 304 104 550
spec 549 119 551
spec 391 1 550
= 485 119
imp 554 86
imp 483 555
imp 556 86
imp 557 86
all 558
imp 559 86
imp 478 560
imp 561 86
imp 474 562
imp 563 86
= 104 0
imp 473 565
* 455 119
+ 567 1
= 568 315
imp 569 86
imp 483 570
imp 571 86
imp 572 86
all 573
imp 574 86
imp 478 575
imp 576 86
imp 566 577
imp 578 86
= 455 0
imp 580 264
= 214 479
imp 582 86
all 583
imp 584 86
v n8
= 7 586
imp 587 86
all 588
imp 589 86
* 479 17
+ 591 1
= 592 455
imp 593 86
imp 590 594
imp 595 86
imp 596 86
all 597
imp 598 86
imp 585 599
imp 600 86
imp 581 601
imp 602 86
imp 580 174
* 479 5
+ 605 1
= 606 315
imp 607 86
imp 590 608
imp 609 86
imp 610 86
all 611
imp 612 86
imp 585 613
imp 614 86
imp 604 615
imp 616 86
= 140 1
imp 617 618
imp 603 619
imp 579 620
imp 580 449
* 479 315
+ 623 1
= 624 455
imp 625 86
imp 590 626
imp 627 86
imp 628 86
all 629
imp 630 86
imp 585 631
imp 632 86
imp 622 633
imp 634 86
= 479 0
imp 636 264
= 214 586
imp 638 86
all 639
imp 640 86
v n9
= 7 642
imp 643 86
all 644
imp 645 86
* 586 17
+ 647 1
= 648 479
imp 649 86
imp 646 650
imp 651 86
imp 652 86
all 653
imp 654 86
imp 641 655
imp 656 86
imp 637 657
imp 658 86
imp 636 174
* 586 5
+ 661 1
= 662 455
imp 663 86
imp 646 664
imp 665 86
imp 666 86
all 667
imp 668 86
imp 641 669
imp 670 86
imp 660 671
imp 672 86
= 351 1
imp 673 674
imp 659 675
imp 635 676
all 677
imp 636 263
* 586 104
+ 680 1
= 681 479
imp 682 86
imp 646 683
imp 684 86
imp 685 86
all 686
imp 687 86
imp 641 688
imp 689 86
imp 679 690
imp 691 86
= 586 0
imp 693 264
= 214 642
imp 695 86
all 696
imp 697 86
v n10
= 7 699
imp 700 86
all 701
imp 702 86
* 642 17
+ 704 1
= 705 586
imp 706 86
imp 703 707
imp 708 86
imp 709 86
all 710
imp 711 86
imp 698 712
imp 713 86
imp 694 714
imp 715 86
imp 693 174
* 642 5
+ 718 1
= 719 479
imp 720 86
imp 703 721
imp 722 86
imp 723 86
all 724
imp 725 86
imp 698 726
imp 727 86
imp 717 728
imp 729 86
imp 730 511
imp 716 731
imp 692 732
all 733
all 734
* 455 1
= 736 315
imp 737 86
all 738
imp 739 86
* 315 1
= 741 119
imp 742 86
all 743
imp 744 86
= 736 5
imp 746 86
all 747
imp 748 86
* 479 1
= 750 455
imp 751 86
all 752
imp 753 86
imp 693 263
* 642 104
+ 756 1
= 757 119
imp 758 86
imp 703 759
imp 760 86
imp 761 86
all 762
imp 763 86
imp 698 764
imp 765 86
imp 755 766
imp 767 86
= 642 0
imp 769 264
= 214 699
imp 771 86
all 772
imp 773 86
v n11
= 7 775
imp 776 86
all 777
imp 778 86
* 699 17
+ 780 1
= 781 642
imp 782 86
imp 779 783
imp 784 86
imp 785 86
all 786
imp 787 86
imp 774 788
imp 789 86
imp 770 790
imp 791 86
imp 769 174
* 699 5
+ 794 1
= 795 119
imp 796 86
imp 779 797
imp 798 86
imp 799 86
all 800
imp 801 86
imp 774 802
imp 803 86
imp 793 804
imp 805 86
imp 806 511
imp 792 807
imp 768 808
all 809
all 810
all 811
imp 754 812
imp 749 813
* 586 1
= 815 17
imp 816 86
all 817
imp 818 86
= 699 0
imp 820 264
= 214 775
imp 822 86
all 823
imp 824 86
v n12
= 7 826
imp 827 86
all 828
imp 829 86
* 775 17
+ 831 1
= 832 315
imp 833 86
imp 830 834
imp 835 86
imp 836 86
all 837
imp 838 86
imp 825 839
imp 840 86
imp 821 841
imp 842 86
imp 820 174
* 775 5
+ 845 1
= 846 119
imp 847 86
imp 830 848
imp 849 86
imp 850 86
all 851
imp 852 86
imp 825 853
imp 854 86
imp 844 855
imp 856 86
imp 857 511
imp 843 858
imp 472 859
all 860
all 861
all 862
imp 819 863
imp 413 864
all 865
spec 521 315 550
spec 866 119 867
spec 814 104 868
mp 745 869 550
mp 740 870 550
spec 735 17 871
spec 678 1 872
spec 621 5 873
mp 472 874 550
mp 533 875 550
mp 564 876 550
mp 405 553 877
intro 878
mp 393 550 879
intro 880
gen 881
mp 535 552 882
intro 883
dne 884
intro 885
intro 886
gen 887
gen 888
intro 889
intro 890
gen 891
gen 892
gen 893
intro 894
imp 473 86
= 455 176
imp 897 86
all 898
spec 181 315 550
mp 896 900 550
= 274 5
* 274 176
= 903 204
* 341 176
= 905 203
= 341 17
imp 906 907
* 315 119
* 909 176
= 910 204
= 909 5
imp 911 912
all 913
spec 212 274 550
spec 914 5 915
spec 908 1 916
* 341 1
= 918 67
* 341 479
= 920 1
* 484 104
* 5 455
* 479 104
* 924 119
= 925 1
= 567 1
= 315 1
* 1 479
= 750 929
spec 63 455 550
spec 930 5 931
= 1 591
= 592 315
imp 934 86
imp 590 935
imp 936 86
imp 937 86
all 938
imp 939 86
imp 585 940
imp 941 86
imp 581 942
imp 943 86
= 750 315
imp 945 86
all 946
imp 947 86
= 815 455
imp 949 86
all 950
imp 951 86
imp 673 945
imp 952 953
* 642 1
= 955 17
imp 956 86
all 957
imp 958 86
= 719 17
imp 960 86
imp 703 961
imp 962 86
imp 963 86
all 964
imp 965 86
imp 698 966
imp 967 86
imp 717 968
imp 969 86
= 815 5
imp 970 971
imp 959 972
all 973
spec 409 455 550
spec 974 119 975
spec 954 5 976
= 815 479
imp 978 86
all 979
imp 980 86
= 750 5
imp 982 86
all 983
imp 984 86
imp 971 86
all 986
imp 987 86
imp 985 988
imp 981 989
= 955 5
imp 991 86
all 992
imp 993 86
imp 413 994
imp 959 995
all 996
spec 421 455 550
spec 997 315 998
spec 990 119 999
mp 754 1000 550
mp 740 1001 550
mp 948 977 1002
mp 944 1003 550
refl 498
law 1005
subst 933 498 119 1004 1006
subst 928 498 923 932 1007
= 606 455
imp 1009 86
imp 590 1010
imp 1011 86
imp 1012 86
all 1013
imp 1014 86
imp 585 1015
imp 1016 86
imp 604 1017
imp 1018 86
imp 1019 737
imp 754 1020
= 662 17
imp 1022 86
imp 646 1023
imp 1024 86
imp 1025 86
all 1026
imp 1027 86
imp 641 1028
imp 1029 86
imp 660 1030
imp 1031 86
imp 1032 982
imp 819 1033
all 1034
spec 409 315 550
spec 1035 119 1036
spec 1021 104 1037
mp 740 1038 550
mp 579 1039 550
subst 927 119 923 1008 1040
* 1 119
= 925 1042
imp 580 263
+ 924 1
= 1045 455
imp 1046 86
imp 590 1047
imp 1048 86
imp 1049 86
all 1050
imp 1051 86
imp 585 1052
imp 1053 86
imp 1044 1054
imp 1055 86
= 662 479
imp 1057 86
imp 646 1058
imp 1059 86
imp 1060 86
all 1061
imp 1062 86
imp 641 1063
imp 1064 86
imp 660 1065
imp 1066 86
imp 1067 751
imp 981 1068
spec 974 315 975
spec 1069 17 1070
mp 754 1071 550
mp 1056 1072 550
refl 922
law 1074
subst 1043 484 315 1073 1075
subst 926 460 923 1041 1076
* 104 455
* 17 1078
= 1 925
* 17 455
* 1081 104
* 104 479
* 1083 119
= 1084 1
* 455 104
* 17 1086
* 479 119
* 104 1088
= 1089 389
spec 930 104 931
refl 1087
law 1092
subst 1090 1086 1078 1091 1093
* 1083 1
* 104 750
= 1095 1096
* 351 1
* 119 56
= 1098 1099
all 1100
spec 83 17 550
spec 1101 455 1102
spec 1097 104 1103
subst 1085 1087 1079 1094 1104
spec 930 17 931
subst 1043 484 1081 1106 1075
subst 926 1082 1079 1105 1107
subst 1080 922 1079 1108 1075
* 17 104
* 1110 455
* 104 119
* 1112 1
* 119 1
* 104 1114
= 1113 1115
spec 1101 104 1102
spec 1116 455 1117
= 920 929
= 1114 1042
spec 63 104 550
spec 1120 17 1121
* 274 455
refl 1123
law 1124
subst 1119 274 1110 1122 1125
subst 921 1111 1079 1118 1126
subst 921 1079 922 1109 1127
subst 921 922 923 1077 1128
subst 919 455 176 550 1129
mp 904 917 1130
mp 902 550 1131
intro 1132
gen 1133
mp 899 901 1134
intro 1135
dne 1136
mp 511 550 1137
intro 1138
= 274 1
* 17 0
* 104 0
= 1142 1
= 1 5
= 434 119
imp 1145 86
imp 432 1146
imp 1147 86
imp 1148 86
all 1149
imp 1150 86
imp 428 1151
imp 1152 86
imp 424 1153
imp 1154 86
= 434 315
imp 1156 86
imp 432 1157
imp 1158 86
imp 1159 86
all 1160
imp 1161 86
imp 428 1162
imp 1163 86
imp 424 1164
imp 1165 86
imp 1166 174
spec 447 104 550
spec 1167 1 1168
imp 174 264
* 5 17
+ 1171 1
= 1172 315
imp 1173 86
imp 309 1174
imp 1175 86
imp 1176 86
all 1177
imp 1178 86
imp 218 1179
imp 1180 86
imp 1170 1181
imp 1182 86
subst 1183 315 0 550 550
mp 1155 1169 1184
refl 1
law 1186
subst 1144 1 0 1185 1187
mul0 17
law 1189
subst 1143 0 1 1188 1190
= 274 389
imp 423 264
* 0 17
+ 1194 1
= 1195 315
imp 1196 86
imp 432 1197
imp 1198 86
imp 1199 86
all 1200
imp 1201 86
imp 428 1202
imp 1203 86
imp 1193 1204
imp 1205 86
= 434 455
imp 1207 86
imp 432 1208
imp 1209 86
imp 1210 86
all 1211
imp 1212 86
imp 428 1213
imp 1214 86
imp 424 1215
imp 1216 86
imp 1217 174
spec 447 119 550
spec 1218 5 1219
imp 174 263
* 5 104
+ 1222 1
= 1223 455
imp 1224 86
imp 309 1225
imp 1226 86
imp 1227 86
all 1228
imp 1229 86
imp 218 1230
imp 1231 86
imp 1221 1232
imp 1233 86
subst 1234 315 0 550 550
mp 1206 1220 1235
refl 66
law 1237
subst 1192 5 0 1236 1238
subst 1140 1141 1 1191 1239
mp 511 550 1240
intro 1241
mp 896 1139 1242
intro 1243
dne 1244
intro 1245
intro 1246
intro 1247
gen 1248
gen 1249
gen 1250
intro 1251
intro 1252
gen 1253
gen 1254
gen 1255
mp 522 895 1256
intro 1257
mp 424 550 550
intro 1259
intro 1260
mp 444 550 1261
intro 1262
dne 1263
refl 0
law 1265
mp 423 1264 1266
intro 1267
gen 1268
gen 1269
mp 448 1258 1270
intro 1271
= 1114 17
imp 1273 86
all 1274
imp 1275 86
= 741 104
imp 1277 86
all 1278
imp 1279 86
= 1099 17
spec 1278 56 550
* 315 66
= 1283 1
* 315 17
* 1285 5
= 1286 1
= 1286 61
refl 1098
law 1289
subst 1288 351 104 550 1290
subst 1287 389 17 550 1291
= 1 1286
* 1285 1
* 315 67
= 1294 1295
* 498 1
* 455 56
= 1297 1298
all 1299
spec 83 119 550
spec 1300 5 1301
spec 1296 1 1302
subst 1293 1098 1099 1303 1290
subst 1284 1098 17 1292 1304
mp 1281 1282 1305
intro 1306
mp 1280 550 1307
intro 1308
gen 1309
mp 392 550 1310
intro 1311
dne 1312
mp 1276 550 1313
intro 1314
gen 1315
mp 392 550 1316
intro 1317
dne 1318
intro 1319
intro 1320
gen 1321
gen 1322
gen 1323
mp 422 1272 1324
intro 1325
= 140 17
imp 565 86
= 138 1
= 138 1114
imp 565 174
= 214 119
imp 1332 86
all 1333
imp 1334 86
= 352 104
imp 1336 86
imp 350 1337
imp 1338 86
imp 1339 86
all 1340
imp 1341 86
imp 1335 1342
imp 1343 86
imp 1331 1344
imp 1345 86
imp 565 264
= 139 104
imp 1348 86
imp 350 1349
imp 1350 86
imp 1351 86
all 1352
imp 1353 86
imp 1335 1354
imp 1355 86
imp 1347 1356
imp 1357 86
imp 449 174
* 315 5
+ 1360 1
= 1361 119
imp 1362 86
imp 459 1363
imp 1364 86
imp 1365 86
all 1366
imp 1367 86
imp 454 1368
imp 1369 86
imp 1359 1370
imp 1371 86
imp 1372 358
imp 472 1373
imp 533 96
imp 496 1375
all 1376
= 275 455
imp 1378 86
imp 273 1379
imp 1380 86
imp 1381 86
all 1382
imp 1383 86
imp 269 1384
imp 1385 86
imp 265 1386
imp 1387 86
= 371 455
imp 1389 86
imp 273 1390
imp 1391 86
imp 1392 86
all 1393
imp 1394 86
imp 269 1395
imp 1396 86
imp 370 1397
imp 1398 86
imp 1399 96
imp 1388 1400
all 1401
all 1402
spec 387 17 550
spec 1403 104 1404
spec 1377 5 1405
spec 1374 1 1406
mp 1358 1407 550
+ 389 0
= 1409 17
imp 1410 86
imp 1335 1411
imp 1412 86
imp 449 264
+ 1285 1
= 1415 119
imp 1416 86
imp 459 1417
imp 1418 86
imp 1419 86
all 1420
imp 1421 86
imp 454 1422
imp 1423 86
imp 1414 1424
imp 1425 86
imp 1339 1426
imp 1365 496
all 1428
= 249 315
imp 1430 86
imp 248 1431
imp 1432 86
imp 1433 1388
all 1434
all 1435
spec 290 17 550
spec 1436 104 1437
spec 1429 1 1438
spec 1427 0 1439
= 0 104
imp 1441 86
= 2 119
imp 1443 86
all 1444
imp 1445 86
= 0 1
imp 1447 86
imp 1448 218
imp 94 1449
spec 193 0 550
spec 1450 104 1451
spec 94 104 550
mp 1446 1452 1453
subst 174 0 104 550 1266
mp 565 550 1455
intro 1456
mp 1442 1454 1457
mp 1335 550 1458
+ 351 0
= 1460 1
* 1 104
= 1 351
spec 1120 1 1121
refl 389
law 1465
subst 1463 389 1462 1464 1466
+ 1462 0
add0 1462
law 1469
+ 1 0
= 1460 1471
refl 1409
law 1473
subst 1472 389 1462 1464 1474
subst 1461 1468 1462 1470 1475
subst 1461 1462 389 1467 1476
subst 1461 389 17 550 1477
mp 1410 1459 1478
intro 1479
mp 1413 1440 1480
mp 1346 1408 1481
refl 140
law 1483
subst 1330 5 1 1482 1484
subst 1329 389 17 550 1485
mp 1327 550 1486
intro 1487
= 1194 1
= 433 1
= 433 61
= 1 119
refl 104
law 1493
subst 1492 104 0 550 1494
refl 48
law 1496
subst 1491 0 104 1495 1497
subst 1490 389 17 550 1498
= 1 433
spec 49 1 550
subst 1500 48 0 1501 1497
spec 49 5 550
subst 1489 0 48 1502 1503
subst 1489 48 17 1499 1504
* 1 17
= 138 1506
subst 1507 104 0 550 1484
subst 1329 433 17 1505 1508
mp 1327 550 1509
intro 1510
mp 1328 1488 1511
intro 1512
dne 1513
mp 1327 550 1514
intro 1515
gen 1516
mp 392 550 1517
intro 1518
dne 1519
intro 1520
intro 1521
gen 1522
gen 1523
gen 1524
mp 410 1326 1525
intro 1526
imp 263 86
mp 283 550 550
intro 1529
intro 1530
mp 285 550 1531
intro 1532
dne 1533
= 0 17
imp 1535 86
= 2 104
imp 1537 86
all 1538
imp 1539 86
spec 1450 17 1451
spec 94 17 550
mp 1540 1541 1542
subst 174 0 17 550 1266
mp 263 550 1544
intro 1545
mp 1536 1543 1546
mp 269 1534 1547
= 139 315
imp 1549 86
imp 350 1550
imp 1551 86
imp 1552 86
all 1553
imp 1554 86
imp 1335 1555
imp 1556 86
imp 1347 1557
mp 1556 550 550
intro 1559
intro 1560
mp 1558 550 1561
intro 1562
dne 1563
mp 1335 1564 1458
= 104 17
imp 1566 170
= 152 315
imp 1568 86
all 1569
imp 1570 86
+ 341 5
= 1572 315
imp 1573 86
imp 1571 1574
imp 1575 86
= 336 455
imp 1577 86
all 1578
imp 1579 86
+ 909 17
= 1581 455
imp 1582 86
imp 1580 1583
imp 1584 86
= 461 455
imp 1586 86
imp 459 1587
imp 1588 86
= 119 104
imp 1590 359
imp 1591 86
imp 1589 1592
imp 1585 1593
= 314 479
imp 1595 86
all 1596
imp 1597 86
* 455 315
+ 1599 104
= 1600 479
imp 1601 86
imp 1598 1602
imp 1603 86
= 499 479
imp 1605 86
imp 483 1606
imp 1607 86
= 315 5
= 104 1
imp 1610 86
imp 1609 1611
imp 1612 86
imp 1608 1613
imp 1604 1614
all 1615
= 336 586
imp 1617 86
all 1618
imp 1619 86
* 479 455
+ 1621 17
= 1622 586
imp 1623 86
imp 1620 1624
imp 1625 86
= 606 586
imp 1627 86
imp 590 1628
imp 1629 86
= 455 5
imp 1631 359
imp 1632 86
imp 1630 1633
imp 1626 1634
all 1635
all 1636
= 336 642
imp 1638 86
all 1639
imp 1640 86
+ 680 17
= 1642 642
imp 1643 86
imp 1641 1644
imp 1645 86
= 662 642
imp 1647 86
imp 646 1648
imp 1649 86
imp 1650 361
imp 1646 1651
all 1652
all 1653
all 1654
= 342 699
imp 1656 86
imp 340 1657
imp 1658 86
= 352 699
imp 1660 86
imp 350 1661
imp 1662 86
imp 1663 361
imp 1659 1664
all 1665
all 1666
all 1667
all 1668
spec 368 315 550
spec 1669 119 1670
spec 1655 104 1671
spec 1637 5 1672
spec 1616 17 1673
spec 1594 1 1674
mp 1576 1675 550
mp 1552 1676 550
mp 1566 550 550
intro 1678
intro 1679
mp 1567 1677 1680
intro 1681
dne 1682
intro 1683
mp 1549 550 550
intro 1685
intro 1686
mp 1551 550 1687
intro 1688
dne 1689
mp 1549 1684 1690
intro 1691
mp 350 550 550
intro 1693
intro 1694
mp 1551 550 1695
intro 1696
dne 1697
mp 350 1692 1698
intro 1699
mp 1552 1700 550
mp 1566 550 1701
intro 1702
gen 1703
mp 1554 1565 1704
intro 1705
dne 1706
intro 1707
mp 276 550 550
intro 1709
intro 1710
mp 278 550 1711
intro 1712
dne 1713
mp 276 1708 1714
intro 1715
mp 273 550 550
intro 1717
intro 1718
mp 278 550 1719
intro 1720
dne 1721
mp 273 1716 1722
intro 1723
mp 279 1724 550
mp 37 550 1725
intro 1726
gen 1727
mp 281 1548 1728
intro 1729
dne 1730
mp 96 550 1731
intro 1732
mp 370 550 550
intro 1734
intro 1735
mp 381 550 1736
intro 1737
dne 1738
mp 263 1739 550
subst 1144 1 0 1740 1187
mp 265 550 550
intro 1742
intro 1743
mp 285 550 1744
intro 1745
dne 1746
mp 263 1747 550
subst 358 0 1 1741 1748
mp 96 550 1749
intro 1750
mp 1528 1733 1751
intro 1752
dne 1753
intro 1754
intro 1755
gen 1756
gen 1757
gen 1758
gen 1759
mp 388 1527 1760
intro 1761
= 315 176
imp 1763 86
all 1764
spec 219 119 550
= 214 226
imp 1767 86
all 1768
imp 1769 86
= 214 313
imp 1771 86
all 1772
imp 1773 86
= 314 5
imp 1775 86
all 1776
imp 1777 86
imp 1778 218
imp 1774 1779
imp 100 218
imp 296 1781
all 1782
spec 117 51 550
spec 1783 151 1784
spec 1780 119 1785
imp 94 224
spec 158 0 550
spec 1787 17 1788
mp 1540 1789 1542
mp 1770 1786 1790
mp 340 550 550
intro 1792
intro 1793
mp 345 550 1794
intro 1795
dne 1796
mp 340 1791 1797
mp 454 1766 1798
= 119 17
imp 357 86
imp 1800 1801
imp 1802 86
= 314 6
imp 1804 86
all 1805
imp 1806 86
* 176 119
+ 1808 104
= 1809 455
imp 1810 86
imp 1807 1811
imp 1812 86
* 176 17
+ 1814 5
= 1815 455
imp 1816 86
imp 156 1817
imp 1818 86
= 105 315
imp 1820 86
all 1821
imp 1822 86
+ 315 1
= 1824 104
imp 1825 86
all 1826
imp 1827 86
+ 455 1
= 1829 5
imp 1830 86
all 1831
imp 1832 86
= 8 455
imp 1834 86
all 1835
imp 1836 86
imp 1837 928
imp 1833 1838
spec 197 119 550
spec 1839 17 1840
= 336 151
imp 1842 86
all 1843
imp 1844 86
* 6 104
+ 1846 17
= 1847 479
+ 55 119
= 1849 479
= 8 119
imp 1851 86
all 1852
imp 1853 86
imp 1850 1854
imp 1848 1855
imp 1845 1856
= 314 226
imp 1858 86
all 1859
imp 1860 86
* 151 5
+ 1862 104
= 1863 586
* 151 1
+ 1865 315
= 1866 586
imp 1867 187
imp 1864 1868
imp 1861 1869
all 1870
+ 316 1
= 1872 313
imp 1873 86
all 1874
imp 1875 86
* 226 5
+ 1877 119
= 1878 642
+ 231 17
= 1880 642
imp 1881 187
imp 1879 1882
imp 1876 1883
all 1884
all 1885
= 322 699
= 325 699
imp 1888 187
imp 1887 1889
imp 320 1890
all 1891
all 1892
all 1893
= 322 775
= 325 775
imp 1896 187
imp 1895 1897
imp 320 1898
all 1899
all 1900
all 1901
all 1902
spec 334 455 550
spec 1903 1 1904
spec 1894 5 1905
spec 1886 104 1906
spec 1871 17 1907
spec 1857 119 1908
mp 156 1909 550
mp 1816 1910 550
mp 1810 1911 550
mp 1828 1841 1912
= 1872 151
imp 1914 86
all 1915
imp 1916 86
* 6 315
+ 1918 119
= 1919 479
+ 55 17
= 1921 479
imp 1922 1837
imp 1920 1923
imp 1917 1924
s 455
+ 1926 1
= 1927 226
imp 1928 86
all 1929
imp 1930 86
+ 1862 315
= 1932 586
+ 1865 104
= 1934 586
imp 1935 187
imp 1933 1936
imp 1931 1937
all 1938
s 479
+ 1940 1
= 1941 313
imp 1942 86
all 1943
imp 1944 86
+ 1877 455
= 1946 642
imp 1947 1882
imp 1945 1948
all 1949
all 1950
spec 1894 104 1905
spec 1951 5 1952
spec 1939 119 1953
spec 1925 17 1954
mp 1807 1955 550
mp 1810 1956 550
mp 1816 1957 550
mp 1823 1913 1958
mp 1800 550 1959
+ 1808 5
= 1809 1961
+ 1 119
= 1963 42
imp 1964 1800
+ 1 315
= 1966 13
imp 1967 1609
all 1968
spec 46 104 550
spec 1969 5 1970
spec 1965 1808 1971
= 1919 1
= 479 1
= 1847 1921
= 1 315
refl 119
law 1977
subst 1976 119 17 1959 1978
refl 1815
law 1980
subst 1975 17 119 1979 1981
= 1 1847
subst 1983 1815 455 550 1981
subst 1974 1815 1961 1982 1984
subst 1973 455 1961 1985 550
mp 1962 1972 1986
mp 357 1960 1987
intro 1988
intro 1989
mp 1816 550 550
intro 1991
intro 1992
mp 1818 550 1993
intro 1994
dne 1995
mp 1816 1990 1996
intro 1997
mp 156 550 550
intro 1999
intro 2000
mp 1818 550 2001
intro 2002
dne 2003
mp 156 1998 2004
intro 2005
= 336 5
imp 2007 86
all 2008
imp 2009 86
+ 1462 17
= 2011 479
imp 2012 86
imp 2010 2013
imp 2014 86
subst 2015 315 176 550 550
mp 1819 2006 2016
intro 2017
mp 1810 550 550
intro 2019
intro 2020
mp 1812 550 2021
intro 2022
dne 2023
mp 1810 2018 2024
intro 2025
mp 1807 550 550
intro 2027
intro 2028
mp 1812 550 2029
intro 2030
dne 2031
mp 1807 2026 2032
intro 2033
= 1872 5
imp 2035 86
all 2036
imp 2037 86
* 1 315
+ 2039 119
= 2040 479
imp 2041 86
imp 2038 2042
imp 2043 86
subst 2044 315 176 550 550
mp 1813 2034 2045
mp 1803 550 2046
intro 2047
gen 2048
mp 1765 1799 2049
intro 2050
dne 2051
intro 2052
intro 2053
gen 2054
gen 2055
gen 2056
gen 2057
gen 2058
gen 2059
mp 369 1762 2060
intro 2061
* 316 17
+ 2063 119
s 2064
+ 2065 1
= 2066 2064
imp 2067 86
all 2068
imp 2069 86
spec 164 322 550
* 316 5
+ 2072 104
+ 2073 1
= 2074 2064
imp 2075 86
all 2076
imp 2077 86
= 2066 2073
imp 2079 86
all 2080
imp 2081 86
* 1926 104
+ 2083 315
s 2084
+ 2085 1
* 1926 17
+ 2087 119
= 2086 2088
imp 2089 86
all 2090
imp 2091 86
+ 2088 1
= 2093 5
imp 2094 86
all 2095
imp 2096 86
= 2086 5
imp 2098 86
all 2099
imp 2100 86
imp 2097 2101
imp 2092 2102
* 1940 119
+ 2104 455
s 2105
+ 2106 1
= 2107 17
imp 2108 86
all 2109
imp 2110 86
= 2107 5
imp 2112 86
all 2113
imp 2114 86
imp 100 2115
imp 2111 2116
all 2117
s 322
spec 117 2119 550
spec 2118 325 2120
spec 2103 322 2121
+ 2063 316
+ 2123 1
= 2124 2073
imp 2125 86
all 2126
imp 2127 86
= 2066 2123
imp 2129 86
all 2130
imp 2131 86
+ 2083 1926
= 2086 2133
imp 2134 86
all 2135
imp 2136 86
+ 2133 1
= 2138 5
imp 2139 86
all 2140
imp 2141 86
imp 2142 2101
imp 2137 2143
+ 321 313
spec 2118 2145 2120
spec 2144 325 2146
+ 2063 313
+ 2148 1
= 2149 2123
imp 2150 86
all 2151
imp 2152 86
= 2066 2148
imp 2154 86
all 2155
imp 2156 86
+ 2083 316
= 2086 2158
imp 2159 86
all 2160
imp 2161 86
+ 2158 1
= 2163 5
imp 2164 86
all 2165
imp 2166 86
imp 2167 2101
imp 2162 2168
+ 321 226
spec 2118 2170 2120
spec 2169 2145 2171
= 2119 2170
= 2065 1
imp 2174 2101
spec 102 2119 550
spec 2175 2170 2176
= 1 2148
addS 321 104
law 2179
refl 2170
law 2181
subst 2178 2170 2119 2180 2182
mp 2173 2177 2183
mp 2157 2172 2184
+ 2063 1
= 2186 2063
imp 2187 86
all 2188
imp 2189 86
+ 2083 1
= 2191 2083
imp 2192 86
all 2193
imp 2194 86
+ 2083 5
= 2163 2196
imp 2197 86
all 2198
imp 2199 86
imp 2038 2200
imp 2195 2201
+ 2104 1
= 2203 2104
imp 2204 86
all 2205
imp 2206 86
+ 2104 17
+ 2208 1
+ 2104 5
= 2209 2210
imp 2211 86
all 2212
imp 2213 86
imp 100 2214
imp 2207 2215
all 2216
s 586
* 2218 315
+ 2219 1
= 2220 104
imp 2221 86
all 2222
imp 2223 86
+ 2219 17
+ 2225 1
= 2226 127
imp 2227 86
all 2228
imp 2229 86
imp 100 2230
imp 2224 2231
all 2232
all 2233
spec 136 321 550
spec 2234 321 2235
spec 2217 226 2236
spec 2202 313 2237
spec 89 321 550
mp 2190 2238 2239
mp 320 2240 550
mp 2153 2185 2241
mp 2132 2147 2242
+ 2072 1
= 2244 2073
imp 2245 86
all 2246
imp 2247 86
= 2124 2072
imp 2249 86
all 2250
imp 2251 86
= 2138 2087
imp 2253 86
all 2254
imp 2255 86
+ 2087 1
= 2257 5
imp 2258 86
all 2259
imp 2260 86
imp 2261 2142
imp 2256 2262
+ 2104 1940
+ 2264 1
= 2265 17
imp 2266 86
all 2267
imp 2268 86
= 2265 5
imp 2270 86
all 2271
imp 2272 86
imp 100 2273
imp 2269 2274
all 2275
spec 117 2145 550
spec 2276 324 2277
spec 2263 325 2278
* 316 151
+ 2280 1
= 2281 2072
imp 2282 86
all 2283
imp 2284 86
= 2124 2280
imp 2286 86
all 2287
imp 2288 86
* 1926 226
= 2138 2290
imp 2291 86
all 2292
imp 2293 86
+ 2290 1
= 2295 5
imp 2296 86
all 2297
imp 2298 86
imp 2299 2142
imp 2294 2300
* 313 6
spec 2276 2302 2277
spec 2301 324 2303
= 2145 2302
= 2123 1
imp 2306 2142
spec 102 2145 550
spec 2307 2302 2308
= 1 2280
mulS 313 5
law 2311
refl 2302
law 2313
subst 2310 2302 2145 2312 2314
mp 2305 2309 2315
mp 2289 2304 2316
= 1872 316
imp 2318 86
all 2319
imp 2320 86
= 1927 1926
imp 2322 86
all 2323
imp 2324 86
* 1926 5
= 2295 2326
imp 2327 86
all 2328
imp 2329 86
imp 2010 2330
imp 2325 2331
= 1941 1940
imp 2333 86
all 2334
imp 2335 86
* 1940 17
+ 2337 1
* 1940 5
= 2338 2339
imp 2340 86
all 2341
imp 2342 86
imp 100 2343
imp 2336 2344
all 2345
+ 2218 1
= 2347 104
imp 2348 86
all 2349
imp 2350 86
* 2218 17
+ 2352 1
= 2353 140
imp 2354 86
all 2355
imp 2356 86
imp 100 2357
imp 2351 2358
all 2359
all 2360
spec 149 313 550
spec 2361 313 2362
spec 2346 6 2363
spec 2332 1 2364
spec 89 313 550
mp 2321 2365 2366
mp 169 2367 550
mp 2285 2317 2368
mp 2252 2279 2369
= 325 325
spec 2246 17 550
refl 325
law 2373
mp 2371 2372 2374
intro 2375
mp 2248 2370 2376
mp 2128 2243 2377
mp 2082 2122 2378
= 325 322
= 2073 1
imp 2381 2097
spec 102 325 550
spec 2382 322 2383
= 1 2064
refl 322
law 2386
subst 2385 322 315 550 2387
subst 2381 315 322 2388 550
mp 2380 2384 2389
mp 2078 2379 2390
mp 2070 2071 2391
intro 2392
imp 187 86
spec 311 1 550
spec 310 5 2395
mp 2394 2396 550
mp 169 2393 2397
intro 2398
dne 2399
intro 2400
intro 2401
intro 2402
gen 2403
gen 2404
gen 2405
gen 2406
gen 2407
gen 2408
mp 335 2062 2409
intro 2410
imp 1144 86
spec 193 1 550
spec 192 5 2413
imp 113 86
= 8 104
imp 2416 86
all 2417
imp 2418 86
imp 2415 2419
spec 189 5 550
spec 2420 1 2421
mp 183 2422 550
mp 187 2414 2423
imp 358 113
spec 102 5 550
spec 2425 1 2426
subst 1144 1 5 550 1187
mp 96 2427 2428
mp 100 550 2429
intro 2430
mp 2412 2424 2431
intro 2432
gen 2433
gen 2434
mp 312 2411 2435
intro 2436
= 249 119
imp 2438 86
imp 248 2439
imp 2440 86
imp 2441 86
all 2442
imp 2443 86
imp 2444 86
all 2445
imp 2446 86
imp 218 2447
spec 261 5 550
spec 2448 1 2449
spec 1450 1 1451
spec 94 1 550
mp 94 2451 2452
subst 174 0 1 550 1266
mp 174 550 2454
intro 2455
mp 1448 2453 2456
mp 218 2450 2457
imp 382 86
all 2459
imp 2460 86
imp 356 86
all 2462
imp 2463 86
imp 1335 2464
imp 2465 86
imp 1331 2466
imp 2467 86
imp 2468 86
all 2469
imp 2470 86
spec 2469 5 550
imp 565 263
+ 341 1
= 2474 315
imp 2475 86
imp 350 2476
imp 2477 86
imp 2478 86
all 2479
imp 2480 86
imp 1335 2481
imp 2482 86
imp 2473 2483
imp 2484 86
imp 279 2485
= 1415 455
imp 2487 86
imp 459 2488
imp 2489 86
imp 2490 86
all 2491
imp 2492 86
imp 454 2493
imp 2494 86
imp 1414 2495
imp 2496 86
imp 356 2497
all 2498
= 275 479
imp 2500 86
imp 273 2501
imp 2502 86
imp 2503 86
all 2504
imp 2505 86
imp 269 2506
imp 2507 86
imp 265 2508
imp 2509 86
imp 539 2510
all 2511
all 2512
spec 290 104 550
spec 2513 17 2514
spec 2499 5 2515
spec 2486 1 2516
mp 253 2517 550
mp 286 2472 2518
intro 2519
mp 2471 550 2520
intro 2521
gen 2522
mp 255 550 2523
intro 2524
dne 2525
mp 2461 550 2526
intro 2527
gen 2528
mp 258 2458 2529
intro 2530
dne 2531
mp 303 550 2532
intro 2533
imp 174 423
* 5 0
+ 2536 1
= 2537 17
imp 2538 86
imp 309 2539
imp 2540 86
imp 2541 86
all 2542
imp 2543 86
imp 218 2544
imp 2545 86
imp 2535 2546
imp 2547 86
spec 301 0 550
intro 1266
mp 2535 550 2550
imp 218 1448
spec 172 0 550
spec 2552 1 2553
mp 218 2554 550
subst 1144 1 0 550 1187
mp 1447 2555 2556
intro 2557
dne 2558
intro 2559
mp 2545 2551 2560
intro 2561
mp 2548 2549 2562
intro 2563
mp 303 550 2564
intro 2565
mp 175 2534 2566
intro 2567
dne 2568
gen 2569
gen 2570
mp 305 2437 2571
intro 2572
spec 2552 17 2553
= 214 151
imp 2575 86
all 2576
imp 2577 86
imp 169 218
imp 2578 2579
spec 1783 176 1784
spec 2580 17 2581
spec 1787 1 1788
mp 94 2583 2452
mp 224 2582 2584
mp 248 550 550
intro 2586
intro 2587
mp 252 550 2588
intro 2589
dne 2590
mp 248 2585 2591
mp 269 2574 2592
= 1 104
refl 17
law 2595
subst 2594 17 0 550 2596
mp 1535 2593 2597
intro 2598
dne 2599
intro 2600
mp 265 550 2601
spec 280 1 550
mp 253 2603 550
intro 2604
intro 2605
mp 283 2602 2606
intro 2607
intro 2608
gen 2609
gen 2610
gen 2611
gen 2612
mp 291 2573 2613
intro 2614
spec 219 1 550
mp 218 2616 550
imp 378 86
all 2618
imp 2619 86
imp 1433 86
all 2621
imp 2622 86
imp 2623 86
all 2624
imp 2625 86
= 1 17
refl 5
law 2628
subst 2627 5 176 550 2629
= 7 151
imp 2631 86
all 2632
imp 2633 86
+ 1865 5
= 2635 119
imp 2636 86
all 2637
imp 2638 86
imp 2639 86
imp 2634 2640
imp 2641 86
imp 2642 86
all 2643
spec 243 1 550
spec 242 17 2645
= 7 313
imp 2647 86
all 2648
imp 2649 86
+ 1877 1
= 2651 315
imp 2652 86
imp 2650 2653
imp 2654 86
imp 2655 86
all 2656
imp 2657 86
imp 2658 86
all 2659
imp 2660 86
= 7 316
imp 2662 86
all 2663
imp 2664 86
+ 321 1
= 2666 455
imp 2667 86
imp 2665 2668
imp 2669 86
imp 2670 86
all 2671
imp 2672 86
imp 2673 86
all 2674
imp 2675 86
spec 2674 1 550
= 152 226
imp 2678 86
all 2679
imp 2680 86
imp 2681 2637
imp 2682 86
spec 2656 5 550
mp 2681 550 550
mp 2636 2685 550
intro 2686
mp 2683 2684 2687
intro 2688
mp 2658 2677 2689
intro 2690
mp 2676 550 2691
intro 2692
gen 2693
mp 2638 550 2694
intro 2695
dne 2696
intro 2697
mp 2639 550 550
intro 2699
intro 2700
mp 2641 550 2701
intro 2702
dne 2703
mp 2639 2698 2704
intro 2705
mp 2634 550 550
intro 2707
intro 2708
mp 2641 550 2709
intro 2710
dne 2711
mp 2634 2706 2712
intro 2713
mp 2642 2714 550
mp 2661 550 2715
intro 2716
gen 2717
mp 2644 2646 2718
intro 2719
dne 2720
subst 2626 176 5 2630 2721
mp 2620 550 2722
intro 2723
gen 2724
mp 179 2617 2725
intro 2726
dne 2727
intro 2728
gen 2729
gen 2730
mp 262 2615 2731
intro 2732
= 232 151
imp 2734 86
all 2735
imp 2736 86
imp 2737 86
imp 230 2738
imp 2739 86
imp 2740 86
all 2741
imp 2742 86
imp 242 2743
all 2744
= 2635 0
imp 2746 86
all 2747
imp 2748 86
imp 2749 86
imp 2634 2750
imp 2751 86
imp 2752 86
all 2753
imp 2754 86
ind 242
+ 55 0
= 2757 0
imp 2758 86
all 2759
imp 2760 86
imp 2761 86
imp 224 2762
imp 2763 86
spec 2753 0 550
spec 224 1 550
mp 224 550 2766
* 176 0
+ 2768 0
= 2769 0
spec 2759 0 550
* 6 0
+ 2772 0
= 2773 1
mul0 176
law 2775
add0 2768
law 2777
subst 2774 2768 0 2776 2778
mp 2770 2771 2779
intro 2780
mp 2761 2767 2781
intro 2782
mp 2764 2765 2783
intro 2784
mp 2755 2756 2785
+ 324 5
= 2787 226
imp 2788 86
all 2789
imp 2790 86
imp 2791 86
imp 2650 2792
imp 2793 86
imp 2794 86
all 2795
imp 2796 86
mp 236 550 550
intro 2798
intro 2799
mp 238 550 2800
intro 2801
dne 2802
* 316 1
+ 2804 5
= 2805 313
imp 2806 86
all 2807
imp 2808 86
imp 2809 86
imp 2665 2810
imp 2811 86
imp 2812 86
all 2813
imp 2814 86
= 6 226
imp 2816 86
s 151
+ 2818 1
= 2819 313
imp 2820 86
all 2821
imp 2822 86
+ 324 151
= 2824 226
imp 2825 86
all 2826
imp 2827 86
imp 2828 86
imp 2823 2829
imp 2830 86
spec 2813 6 550
= 152 313
imp 2833 86
all 2834
imp 2835 86
= 151 1
imp 2837 86
s 226
+ 2839 1
= 2840 5
imp 2841 86
all 2842
imp 2843 86
imp 2838 2844
imp 2010 2845
spec 193 6 550
spec 2846 226 2847
mp 2836 2848 550
mp 2817 2849 550
mp 2823 550 2850
+ 231 6
= 2852 151
spec 2826 1 550
+ 321 151
= 2855 1
s 232
+ 321 17
s 2858
= 2859 176
refl 2857
law 2861
subst 2860 232 17 550 2862
addS 231 5
law 2864
subst 2856 2857 151 2863 2865
mp 2853 2854 2866
intro 2867
mp 2828 2851 2868
intro 2869
mp 2831 2832 2870
intro 2871
mp 2815 550 2872
intro 2873
+ 324 0
= 2875 226
imp 2876 86
all 2877
imp 2878 86
imp 2879 86
imp 1774 2880
imp 2881 86
spec 2813 0 550
spec 224 104 550
mp 1774 550 2884
* 226 176
+ 2886 0
= 2887 151
spec 2877 176 550
+ 2302 0
= 2890 1
+ 231 226
= 2145 1
+ 61 1
+ 61 151
= 2894 2895
= 1 313
= 1 151
refl 6
law 2899
subst 2898 6 226 550 2900
refl 226
law 2902
subst 2897 226 6 2901 2903
+ 55 6
refl 2905
law 2906
subst 2896 6 226 2904 2907
subst 2893 2852 151 2866 2908
mulS 226 1
law 2910
add0 2886
law 2912
subst 2891 2886 2892 2911 2913
subst 2891 2892 151 2909 2914
mp 2888 2889 2915
intro 2916
mp 2879 2885 2917
intro 2918
mp 2882 2883 2919
intro 2920
mp 2815 550 2921
intro 2922
mp 2817 2874 2923
intro 2924
dne 2925
mp 2815 550 2926
intro 2927
gen 2928
mp 235 2803 2929
intro 2930
dne 2931
intro 2932
mp 230 550 550
intro 2934
intro 2935
mp 238 550 2936
intro 2937
dne 2938
mp 230 2933 2939
mp 2797 550 2940
intro 2941
gen 2942
mp 241 550 2943
intro 2944
dne 2945
intro 2946
gen 2947
mp 2745 2786 2948
gen 2949
mp 244 2733 2950
intro 2951
gen 2584
mp 225 2952 2953
intro 2954
spec 181 1 550
mp 175 2956 2558
intro 2957
gen 2958
mp 220 2955 2959
intro 2960
imp 109 86
= 204 203
= 25 104
imp 2964 86
all 2965
imp 2966 86
= 105 119
imp 2968 86
all 2969
imp 2970 86
* 104 176
= 203 2972
= 17 104
imp 2973 2974
imp 2971 2975
= 120 17
imp 2977 86
all 2978
imp 2979 86
= 2972 204
imp 2981 357
imp 2980 2982
all 2983
spec 209 5 550
spec 2984 17 2985
spec 2976 1 2986
= 120 5
imp 2988 86
all 2989
imp 2990 86
imp 2991 86
imp 2992 1854
spec 189 17 550
spec 2993 5 2994
mp 2962 2995 550
mp 2967 2987 2996
* 104 6
= 1 2998
refl 203
law 3000
subst 2999 203 204 550 3001
mp 2963 2997 3002
subst 2627 5 17 3003 2629
mp 37 550 3004
intro 3005
= 2972 203
imp 3007 1566
imp 124 3008
= 1824 17
imp 3010 86
all 3011
imp 3012 86
* 119 176
= 3014 204
= 119 5
imp 3015 3016
imp 3013 3017
all 3018
spec 209 17 550
spec 3019 5 3020
spec 3009 1 3021
mp 109 3022 550
mp 205 3023 550
mp 37 550 3024
intro 3025
mp 2962 3006 3026
intro 3027
dne 3028
intro 3029
gen 3030
gen 3031
gen 3032
mp 213 2961 3033
intro 3034
* 1 6
= 3036 0
= 119 1
= 119 120
+ 119 0
= 1 3040
+ 104 0
add0 104
law 3043
refl 3042
law 3045
subst 3041 3042 104 3044 3046
subst 3039 0 1 2556 3047
subst 3038 105 17 550 3048
intro 3049
= 2894 0
= 1172 0
imp 3052 174
spec 201 61 550
spec 3053 1 3054
+ 1171 5
= 3056 1
* 5 151
= 1 3058
mulS 1 5
law 3060
refl 3036
law 3062
subst 3059 3036 2894 3061 3063
subst 3057 3036 0 550 3064
mp 3051 3055 3065
mp 174 3050 3066
intro 3067
+ 2998 3036
+ 2998 0
= 3069 3070
+ 1 3058
= 3072 1471
= 3058 0
imp 3073 3074
* 17 226
+ 1 3076
= 3077 13
= 3076 5
imp 3078 3079
all 3080
spec 46 3036 550
spec 3081 0 3082
spec 3075 2998 3083
* 119 151
+ 3085 3058
= 3086 1
* 105 6
+ 119 5
* 3089 151
= 3090 1
* 17 6
* 104 151
= 3093 1
+ 3085 0
= 1 3095
add0 2998
law 3097
refl 3070
law 3099
subst 3096 3070 2998 3098 3100
= 1 3085
refl 2998
law 3103
subst 3102 2998 3092 550 3104
subst 3094 2998 3070 3101 3105
* 1 151
= 3090 3107
refl 3088
law 3109
subst 3108 105 17 550 3110
subst 3091 3092 3070 3106 3111
+ 1222 104
+ 61 3113
+ 1 3114
= 1 3090
+ 1 104
+ 51 5
* 3117 3118
+ 5 119
+ 51 17
* 3120 3121
= 3122 1
+ 1 61
+ 3124 3113
+ 5 1171
+ 3126 1
+ 5 1172
= 3127 3128
spec 23 1 550
spec 22 61 3130
spec 3129 3113 3131
* 1 3118
* 104 3118
+ 3133 3134
* 5 3121
* 119 3121
+ 3136 3137
= 3138 1
+ 3124 3134
+ 3126 3137
= 3141 3127
= 3137 1
+ 104 1222
= 120 1963
spec 15 104 550
spec 3145 1222 3146
* 104 51
+ 3148 140
* 119 51
+ 3150 138
= 3151 1
+ 104 140
+ 119 138
= 3154 120
spec 1120 5 1121
refl 3153
law 3157
subst 3155 140 1222 3156 3158
+ 1 138
= 3151 3160
spec 53 104 550
refl 3149
law 3163
subst 3161 3148 104 3162 3164
subst 3152 3153 3144 3159 3165
* 119 214
+ 3150 1114
= 3167 3168
* 315 8
+ 1360 741
= 3170 3171
all 3172
spec 71 104 550
spec 3173 51 3174
spec 3169 5 3175
subst 3143 3149 3144 3166 3176
subst 3143 3144 3113 3147 3177
refl 3140
law 3179
subst 3142 3134 3113 3178 3180
+ 1 3137
= 3138 3182
= 3136 1
+ 52 61
* 5 51
+ 3186 1171
+ 1 1171
= 3187 3188
spec 53 1 550
refl 3185
law 3191
subst 3189 52 1 3190 3192
* 5 214
+ 3186 56
= 3194 3195
spec 71 1 550
spec 70 51 3197
spec 3196 5 3198
subst 3184 3185 3124 3193 3199
refl 3135
law 3201
subst 3183 3133 3124 3200 3202
subst 3139 3140 3125 3181 3203
* 3120 1
+ 56 1114
= 3205 3206
spec 77 1 550
spec 76 104 3208
spec 3207 3118 3209
subst 3123 3135 3125 3204 3210
subst 3123 3125 3115 3132 3211
* 3117 6
* 3120 151
= 3214 3205
+ 5 51
= 25 42
spec 15 5 550
spec 3217 51 3218
+ 17 51
= 1 3220
= 3220 1
+ 5 0
s 3223
+ 17 0
s 3225
= 3226 176
add0 5
law 3228
refl 3224
law 3230
subst 3227 3223 5 3229 3231
addS 5 0
law 3233
subst 3222 3224 6 3232 3234
refl 3216
law 3236
subst 3221 3216 6 3235 3237
subst 2837 3216 3118 3219 3238
refl 3213
law 3240
subst 3215 6 3118 3239 3241
spec 3145 1 3146
subst 3108 105 3117 3243 3110
subst 3091 3213 3119 3242 3244
subst 3091 3119 3115 3212 3245
subst 3116 3088 3115 3246 3110
+ 3113 3124
* 17 119
+ 3249 119
+ 3250 3126
= 3251 1
+ 61 104
+ 1 3253
+ 1222 3254
+ 1171 119
+ 5 3256
+ 3249 3257
= 3258 1
+ 1222 3253
+ 1 3260
+ 3249 3256
+ 5 3262
= 3263 8
+ 3249 1172
+ 3249 1
+ 1171 3266
= 3265 3267
* 104 315
+ 3269 8
+ 3269 1
+ 5 3271
= 3270 3272
all 3273
spec 34 1222 550
spec 3274 61 3275
spec 3268 104 3276
refl 3261
law 3278
subst 3264 3260 3114 3277 3279
+ 3249 8
+ 5 3266
= 3281 3282
spec 3274 1 3275
spec 3283 3253 3284
subst 3259 3261 3115 3280 3285
+ 104 3124
+ 1222 3287
+ 119 3126
+ 3249 3289
= 3290 3266
= 3289 1
+ 104 61
+ 1 3293
+ 119 1171
+ 5 3295
= 3296 8
spec 3145 61 3146
refl 3294
law 3299
subst 3297 3293 3253 3298 3300
+ 119 8
+ 5 120
= 3302 3303
+ 315 8
+ 5 1824
= 3305 3306
all 3307
spec 34 104 550
spec 3308 1 3309
spec 3304 61 3310
subst 3292 3294 3254 3301 3311
refl 3288
law 3313
subst 3291 3287 3254 3312 3314
+ 3250 1
+ 3249 120
= 3316 3317
+ 3269 5
+ 3319 1
= 3320 3270
all 3321
spec 23 1222 550
spec 3322 104 3323
spec 3318 3124 3324
subst 3252 3288 3255 3315 3325
subst 3252 3255 3115 3286 3326
+ 3113 3036
+ 3250 3058
= 3329 3316
= 3058 1
= 3058 56
subst 3332 6 3118 3239 3063
subst 3331 3133 3124 3200 3333
refl 3328
law 3335
subst 3330 3036 3124 3334 3336
= 3086 3072
= 3085 1
= 3085 1114
subst 3340 6 3118 3239 3104
subst 3339 3134 3113 3178 3341
refl 3069
law 3343
subst 3338 2998 3113 3342 3344
subst 3087 3328 3248 3337 3345
subst 3087 3248 3115 3327 3346
subst 3087 3115 3088 3247 3347
subst 3087 3088 3070 3112 3348
mp 3071 3084 3349
mp 3037 3068 3350
mp 1566 550 3351
intro 3352
gen 3353
mp 108 550 3354
intro 3355
dne 3356
intro 3357
intro 3358
gen 3359
gen 3360
gen 3361
mp 210 3035 3362
intro 3363
+ 5 176
= 3365 0
= 176 0
imp 3366 3367
imp 200 3368
all 3369
= 1471 0
imp 3371 423
ind 200
mp 3372 3373 2550
= 9 0
nz 8
law 3376
s 18
= 3378 1
+ 17 6
= 1 3380
addS 5 1
law 3382
refl 3365
law 3384
subst 3381 3365 9 3383 3385
subst 3379 3365 0 550 3386
mp 3375 3377 3387
intro 3388
dne 3389
intro 3390
intro 3391
gen 3392
mp 3370 3374 3393
gen 3394
mp 202 3364 3395
intro 3396
= 152 17
imp 3398 86
all 3399
imp 3400 86
spec 164 5 550
= 336 17
imp 3403 86
all 3404
imp 3405 86
imp 100 2010
imp 3406 3407
= 314 17
imp 3409 86
all 3410
imp 3411 86
imp 100 1778
imp 3412 3413
all 3414
spec 117 6 550
spec 3415 1 3416
spec 3408 5 3417
imp 359 2010
imp 113 3419
spec 193 5 550
spec 3420 1 3421
mp 100 3422 550
mp 170 3423 550
mp 169 3418 3424
mp 187 3425 550
mp 3401 3402 3426
intro 3427
dne 3428
intro 3429
intro 3430
gen 3431
gen 3432
mp 198 3397 3433
intro 3434
mp 175 2956 550
= 314 104
imp 3437 86
all 3438
imp 3439 86
spec 3438 1 550
+ 313 5
= 3442 1
= 1 125
refl 127
law 3445
subst 3444 127 17 550 3446
subst 2594 17 127 3447 2596
= 3442 120
+ 51 3117
+ 104 176
+ 119 6
= 1 3452
= 3452 1
+ 104 214
+ 119 3118
= 3456 1
+ 51 105
+ 51 3089
= 3459 214
refl 3458
law 3461
subst 3460 105 3117 3243 3462
+ 119 214
+ 51 120
= 3464 3465
spec 3308 51 3309
spec 3466 1 3467
subst 3457 3458 3450 3463 3468
= 3452 120
= 6 1
+ 1 51
spec 15 1 550
spec 14 51 3473
= 1 3216
= 3216 1
s 1471
= 3224 176
add0 1
law 3479
refl 3477
law 3481
subst 3478 1471 1 3480 3482
addS 1 0
law 3484
subst 3476 3477 176 3483 3485
refl 3472
law 3487
subst 3475 3472 176 3486 3488
subst 3471 3472 214 3474 3489
refl 3451
law 3491
subst 3470 176 214 3490 3492
subst 3454 3455 3450 3469 3493
subst 3453 3451 3450 3494 3492
+ 51 104
+ 3496 1
+ 51 119
+ 3498 5
= 3499 1
+ 3498 1
= 3501 3465
+ 3118 1
+ 51 8
= 3503 3504
all 3505
spec 23 51 550
spec 3506 104 3507
spec 3502 1 3508
subst 3500 3458 3450 3463 3509
= 3442 13
= 313 1
+ 104 51
spec 3145 51 3146
+ 119 51
= 1 3515
= 3515 1
s 3042
s 3040
= 3519 176
refl 3518
law 3521
subst 3520 3042 104 3044 3522
addS 104 0
law 3524
subst 3517 3518 226 3523 3525
refl 3513
law 3527
subst 3516 3513 226 3526 3528
subst 3512 3513 3496 3514 3529
refl 336
law 3531
subst 3511 226 3496 3530 3532
subst 3443 3497 3450 3510 3533
subst 3443 3450 3451 3495 3534
subst 3449 176 5 2630 3535
subst 3443 127 17 3448 3536
mp 3403 3441 3537
intro 3538
mp 3440 550 3539
intro 3540
gen 3541
mp 179 3436 3542
intro 3543
dne 3544
mp 3406 550 3545
intro 3546
= 104 105
= 1 3042
add0 17
law 3550
refl 3225
law 3552
subst 3549 3225 17 3551 3553
subst 3548 0 1 2556 3554
subst 1610 25 5 550 3555
mp 37 550 3556
intro 3557
dne 3558
mp 3406 550 3559
intro 3560
mp 175 3547 3561
intro 3562
dne 3563
mp 3406 550 3564
intro 3565
gen 3566
mp 99 550 3567
intro 3568
dne 3569
intro 3570
intro 3571
gen 3572
gen 3573
mp 194 3435 3574
intro 3575
imp 169 86
= 8 151
imp 3578 86
all 3579
imp 3580 86
imp 3577 3581
all 3582
imp 189 3583
all 3584
imp 94 86
imp 199 86
all 3587
imp 3588 86
imp 3586 3589
all 3590
ind 189
mp 94 550 2452
intro 3593
dne 3594
intro 3595
gen 3596
mp 3591 3592 3597
= 25 226
imp 3599 86
all 3600
imp 3601 86
= 8 313
imp 3603 86
all 3604
imp 3605 86
spec 158 1 550
spec 157 17 3607
spec 2993 1 550
imp 2991 1807
spec 158 17 550
spec 3610 1 3611
mp 113 3612 550
subst 1778 176 5 2630 3613
mp 3406 550 3614
intro 3615
mp 2415 3609 3616
mp 2419 3608 3617
subst 3606 176 5 2630 3618
mp 3602 550 3619
intro 3620
gen 3621
mp 179 3436 3622
intro 3623
dne 3624
mp 3581 550 3625
intro 3626
= 8 226
imp 3628 86
all 3629
imp 3630 86
spec 94 6 550
subst 3631 0 1 2556 3632
mp 3581 550 3633
intro 3634
mp 175 3627 3635
intro 3636
dne 3637
intro 3638
gen 3639
intro 3640
gen 3641
mp 3585 3598 3642
mp 190 3576 3643
intro 3644
imp 3367 86
= 6 176
imp 3647 86
all 3648
imp 3649 86
imp 3646 3650
imp 181 3651
all 3652
imp 423 86
= 0 176
imp 3655 86
all 3656
imp 3657 86
imp 3654 3658
ind 181
mp 423 550 1266
intro 3661
dne 3662
intro 3663
mp 3659 3660 3664
= 176 176
spec 3648 1 550
refl 176
law 3668
mp 3666 3667 3669
intro 3670
intro 3671
intro 3672
gen 3673
mp 3653 3665 3674
mp 182 3645 3675
intro 3676
mp 169 3418 550
spec 102 1 550
spec 101 5 3679
subst 2627 5 1 550 2629
mp 1144 3680 3681
mp 187 3678 3682
mp 3401 3402 3683
intro 3684
intro 3685
gen 3686
gen 3687
mp 173 3677 3688
intro 3689
nz 1
law 3691
= 3365 3223
+ 1 6
= 3694 1471
= 6 0
imp 3695 3696
+ 1 151
= 3698 13
= 151 5
imp 3699 3700
all 3701
spec 46 176 550
spec 3702 0 3703
spec 3697 5 3704
= 3380 1
+ 151 5
= 3707 1
= 1 3225
refl 3223
law 3710
subst 3709 3223 5 3229 3711
subst 3708 5 3223 3712 550
+ 51 13
= 1 3707
+ 3121 5
= 3716 1
+ 51 18
= 3718 214
spec 3217 1 3218
refl 3504
law 3721
subst 3719 8 13 3720 3722
+ 3121 1
+ 51 25
= 3724 3725
spec 3506 5 3507
spec 3726 1 3727
subst 3717 3504 3714 3723 3728
= 3707 13
refl 7
law 3731
subst 3730 6 3118 3239 3732
subst 3708 3503 3714 3729 3733
subst 3715 7 3714 3734 3732
+ 5 214
+ 17 3118
= 3737 1
+ 17 214
= 3739 3725
+ 104 8
+ 5 105
= 3741 3742
all 3743
spec 34 5 550
spec 3744 51 3745
spec 3740 1 3746
subst 3738 3504 3714 3723 3747
= 3380 25
subst 3749 176 214 3490 3385
subst 3706 3736 3714 3748 3750
subst 3706 3714 7 3735 3751
subst 3706 7 3223 3713 3752
mp 3693 3705 3753
mp 3367 3692 3754
mp 86 550 3755
intro 3756
gen 3757
mp 162 550 3758
intro 3759
dne 3760
intro 3761
gen 3762
mp 165 3690 3763
intro 3764
spec 1843 1 550
+ 226 5
= 3767 176
= 1 127
refl 25
law 3770
subst 3769 25 5 550 3771
subst 2627 5 25 3772 2629
= 3767 1
+ 51 42
s 25
s 127
= 1 3777
= 3777 1
+ 42 51
+ 5 104
+ 3781 51
= 3782 1
+ 1 3121
= 3736 3504
spec 34 1 550
spec 33 51 3786
spec 3785 17 3787
+ 1 3220
+ 5 3513
= 3790 8
= 105 3117
spec 15 17 550
spec 3792 51 3793
refl 3789
law 3795
subst 3791 3220 3121 3794 3796
+ 3781 1
= 3798 3742
spec 22 17 3130
spec 3799 51 3800
subst 3783 3789 3784 3797 3801
subst 3783 3784 3775 3788 3802
s 42
= 1 3782
+ 42 0
s 3806
+ 3781 0
s 3808
= 3809 176
add0 42
law 3811
refl 3807
law 3813
subst 3810 3806 42 3812 3814
addS 42 0
law 3816
subst 3783 3807 3804 3815 3817
refl 3780
law 3819
subst 3805 3780 3804 3818 3820
= 3777 176
spec 3792 1 3793
refl 3776
law 3824
subst 3822 25 42 3823 3825
subst 3779 3804 3780 3821 3826
subst 3779 3780 3775 3803 3827
subst 3778 3776 3775 3828 3825
+ 3496 5
= 3830 1
+ 51 127
= 3832 214
refl 3725
law 3834
subst 3833 25 42 3823 3835
= 3497 3458
spec 3506 17 3507
spec 3837 1 3838
subst 3831 3725 3775 3836 3839
= 3767 13
= 226 1
= 1 3513
= 3513 1
= 3518 176
refl 3226
law 3846
subst 3845 3225 17 3551 3847
addS 17 0
law 3849
subst 3844 3226 151 3848 3850
refl 3220
law 3852
subst 3843 3220 151 3851 3853
subst 3842 3220 3121 3794 3854
refl 152
law 3856
subst 3841 151 3121 3855 3857
subst 3774 3724 3775 3840 3858
subst 3774 3775 3776 3829 3859
subst 3768 25 5 3773 3860
mp 153 3766 3861
intro 3862
mp 1845 550 3863
intro 3864
gen 3865
mp 99 550 3866
intro 3867
dne 3868
intro 3869
gen 3870
gen 3871
mp 159 3765 3872
intro 3873
= 461 138
imp 3875 86
all 3876
imp 3877 86
= 568 460
imp 3879 86
all 3880
imp 3881 86
+ 1222 1114
+ 460 3883
= 3884 138
spec 3880 3883 550
+ 3249 61
+ 567 3887
= 3888 1462
+ 315 5
+ 455 17
= 1 3891
refl 3890
law 3893
subst 3892 3890 119 550 3894
subst 1976 119 3890 3895 1978
* 3891 5
+ 3249 3897
+ 567 3898
* 3891 1
= 3899 3900
= 1 3089
refl 105
law 3903
subst 3902 105 17 550 3904
subst 2594 17 105 3905 2596
= 3899 1
+ 1222 3269
+ 2039 3908
+ 61 3909
* 3890 105
* 3891 3089
= 1 3912
= 3912 1
+ 5 315
* 3915 3117
+ 17 455
* 3917 3120
= 3918 1
+ 61 1222
+ 2039 3269
+ 3920 3921
+ 1171 3249
* 119 455
+ 923 3924
+ 3923 3925
= 3926 1
+ 1222 3921
+ 61 3928
+ 3249 3925
+ 1171 3930
= 3931 1172
+ 923 1
+ 3249 3933
+ 923 3266
= 3934 3935
spec 3274 2039 3275
spec 3936 3269 3937
refl 3929
law 3939
subst 3932 3928 3909 3938 3940
+ 3923 1
= 3942 3267
+ 1110 5
+ 3944 1
+ 1110 8
= 3945 3946
all 3947
spec 23 61 550
spec 3948 1222 3949
spec 3943 3921 3950
subst 3927 3929 3910 3941 3951
* 5 3117
* 315 3117
+ 3953 3954
* 17 3120
* 455 3120
+ 3956 3957
= 3958 1
+ 3920 3954
+ 3923 3957
= 3961 3942
= 3957 1
+ 741 460
+ 498 567
= 3965 1
+ 2039 460
+ 923 567
= 3968 3933
* 1 455
= 736 3970
spec 63 315 550
spec 3971 104 3972
refl 3967
law 3974
subst 3969 460 3269 3973 3975
+ 1 567
= 3965 3977
spec 3971 1 3972
refl 3964
law 3980
subst 3978 741 2039 3979 3981
subst 3966 3967 3921 3976 3982
* 455 8
+ 498 736
= 3984 3985
* 479 8
+ 605 750
= 3987 3988
all 3989
spec 71 315 550
spec 3990 1 3991
spec 3986 104 3992
subst 3963 3964 3921 3983 3993
refl 3960
law 3995
subst 3962 3954 3921 3994 3996
+ 1 3957
= 3958 3998
= 3956 1
+ 56 1222
+ 66 3249
+ 1 3249
= 4002 4003
= 67 1506
spec 63 5 550
spec 4005 1 4006
refl 4001
law 4008
subst 4004 56 61 4007 4009
* 104 8
+ 140 389
= 4011 4012
all 4013
spec 71 5 550
spec 4014 1 4015
spec 69 104 4016
subst 4000 4001 3920 4010 4017
refl 3955
law 4019
subst 3999 3953 3920 4018 4020
subst 3959 3960 3922 3997 4021
* 3917 1
+ 67 736
= 4023 4024
* 127 1
+ 389 56
= 4026 4027
all 4028
spec 77 5 550
spec 4029 315 4030
spec 4025 3117 4031
subst 3919 3955 3922 4022 4032
subst 3919 3922 3910 3952 4033
* 3915 105
* 3917 3089
= 4036 4023
refl 4035
law 4038
subst 4037 105 3117 3243 4039
* 1 3089
= 3912 4041
+ 1 455
= 1829 4043
spec 15 315 550
spec 4044 5 4045
refl 3911
law 4047
subst 4042 3890 3915 4046 4048
subst 3914 4035 3916 4040 4049
subst 3914 3916 3910 4034 4050
subst 3913 3911 3910 4051 4048
+ 2039 1222
+ 61 4053
+ 3269 4054
+ 923 3249
+ 1171 4056
+ 3924 4057
= 4058 1
+ 3269 4053
+ 61 4060
+ 3924 4056
+ 1171 4062
= 4063 1172
= 4062 1
+ 3269 1222
+ 2039 4066
+ 3924 3249
+ 923 4068
= 4069 3933
+ 3924 1
+ 1 3924
= 4071 4072
spec 15 3269 550
spec 4073 1222 4074
refl 4067
law 4076
subst 4070 4066 3908 4075 4077
+ 3924 3933
+ 923 4071
= 4079 4080
* 315 479
+ 4082 8
+ 4082 1
+ 5 4084
= 4083 4085
all 4086
spec 34 3269 550
spec 4087 2039 4088
spec 4081 1222 4089
subst 4065 4067 3909 4078 4090
refl 4061
law 4092
subst 4064 4060 3909 4091 4093
+ 3924 1172
+ 1171 4071
= 4095 4096
spec 4087 61 4088
spec 4097 4053 4098
subst 4059 4061 3910 4094 4099
* 3890 1
+ 1222 4101
+ 3269 4102
+ 3924 3898
= 4104 4071
= 3898 1
+ 61 2039
+ 1222 4107
+ 1171 923
+ 3249 4109
= 4110 1
+ 1222 2039
+ 61 4112
+ 3249 923
+ 1171 4114
= 4115 1172
= 3266 4003
spec 15 1222 550
spec 4117 2039 4118
refl 4113
law 4120
subst 4116 4112 4053 4119 4121
spec 3268 2039 3276
subst 4111 4113 4054 4122 4123
= 3898 3266
= 3897 1
* 3915 1
* 3917 5
= 4128 1
+ 56 741
+ 66 498
= 4131 1
+ 61 741
+ 1171 498
= 4134 1172
refl 4133
law 4136
subst 4135 741 2039 3979 4137
+ 1 498
= 4131 4139
refl 4130
law 4141
subst 4140 56 61 4007 4142
subst 4132 4133 4107 4138 4143
spec 4025 1 4031
subst 4129 4130 4107 4144 4145
= 3897 61
refl 4101
law 4148
subst 4147 3890 3915 4046 4149
subst 4126 4127 4107 4146 4150
refl 4102
law 4152
subst 4125 4101 4107 4151 4153
subst 4106 4108 4054 4124 4154
refl 4103
law 4156
subst 4105 4102 4054 4155 4157
+ 1 3898
= 3899 4159
+ 460 4102
refl 4161
law 4162
subst 4160 460 3269 3973 4163
subst 3907 4103 4055 4158 4164
subst 3907 4055 3910 4100 4165
subst 3907 3910 3911 4052 4166
subst 3901 105 17 3906 4167
subst 3889 3890 119 3896 4168
mp 3885 3886 4169
intro 4170
mp 3882 550 4171
intro 4172
gen 4173
mp 108 550 4174
intro 4175
dne 4176
mp 3878 550 4177
intro 4178
gen 4179
mp 123 550 4180
intro 4181
dne 4182
intro 4183
intro 4184
gen 4185
gen 4186
gen 4187
gen 4188
mp 150 3874 4189
intro 4190
+ 315 104
+ 4192 1
= 4193 125
imp 4194 86
all 4195
imp 4196 86
+ 455 119
+ 4198 1
= 4199 4192
imp 4200 86
all 4201
imp 4202 86
+ 4192 8
= 4204 125
spec 4201 8 550
+ 4198 18
= 4207 3117
+ 3891 1
= 4207 4209
= 4207 1
+ 104 315
+ 5 4212
+ 1 4213
+ 3890 105
+ 3891 3089
= 1 4216
= 4216 1
+ 3915 3117
+ 3917 3120
= 4220 1
+ 1 4212
+ 5 4222
spec 3744 1 3745
spec 32 4212 4224
+ 315 3117
+ 5 4226
+ 455 3120
+ 17 4228
= 4229 25
= 4228 1
+ 1 4192
+ 5 4198
= 4233 8
spec 4044 104 4045
refl 4232
law 4236
subst 4234 4192 4212 4235 4237
+ 455 8
+ 5 1829
= 4239 4240
+ 479 8
+ 479 1
+ 5 4243
= 4242 4244
all 4245
spec 34 315 550
spec 4246 1 4247
spec 4241 104 4248
subst 4231 4232 4222 4238 4249
refl 4227
law 4251
subst 4230 4226 4222 4250 4252
+ 3917 1
+ 17 1829
= 4254 4255
+ 127 1
= 4257 3741
all 4258
spec 23 5 550
spec 4259 315 4260
spec 4256 3117 4261
subst 4221 4227 4223 4253 4262
subst 4221 4223 4214 4225 4263
+ 3915 105
+ 3917 3089
= 4266 4254
refl 4265
law 4268
subst 4267 105 3117 3243 4269
+ 1 3089
= 4216 4271
refl 4215
law 4273
subst 4272 3890 3915 4046 4274
subst 4218 4265 4219 4270 4275
subst 4218 4219 4214 4264 4276
subst 4217 4215 4214 4277 4274
+ 4212 13
+ 119 455
+ 5 17
+ 4280 4281
= 4282 1
+ 1 3915
+ 104 4284
+ 5 3917
+ 119 4286
= 4287 1
+ 104 3915
+ 1 4289
+ 119 3917
+ 5 4291
= 4292 8
+ 119 25
+ 17 120
= 4294 4295
spec 3308 5 3309
spec 4296 315 4297
refl 4290
law 4299
subst 4293 4289 4213 4298 4300
spec 3304 3915 3310
subst 4288 4290 4214 4301 4302
+ 315 13
+ 104 4304
+ 455 4281
+ 119 4306
= 4307 120
= 4306 1
+ 1 3890
+ 5 3891
= 4311 8
refl 4310
law 4313
subst 4312 3890 3915 4046 4314
spec 4241 5 4248
subst 4309 4310 4284 4315 4316
refl 4305
law 4318
subst 4308 4304 4284 4317 4319
+ 4280 1
+ 119 1829
= 4321 4322
+ 3890 1
= 4324 3305
all 4325
spec 23 104 550
spec 4326 315 4327
spec 4323 13 4328
subst 4283 4305 4285 4320 4329
subst 4283 4285 4214 4303 4330
+ 4212 8
+ 4280 18
= 4333 4321
refl 4332
law 4335
subst 4334 8 13 3720 4336
+ 1 18
= 4207 4338
refl 4204
law 4340
subst 4339 4192 4212 4235 4341
subst 4211 4332 4279 4337 4342
subst 4211 4279 4214 4331 4343
subst 4211 4214 4215 4278 4344
subst 4210 105 17 3906 4345
subst 4208 3890 119 3896 4346
mp 4205 4206 4347
intro 4348
mp 4203 550 4349
intro 4350
gen 4351
mp 108 550 4352
intro 4353
dne 4354
mp 4197 550 4355
intro 4356
gen 4357
mp 123 550 4358
intro 4359
dne 4360
intro 4361
intro 4362
gen 4363
gen 4364
gen 4365
gen 4366
mp 137 4191 4367
intro 4368
= 3302 17
spec 1826 8 550
+ 315 18
= 4372 1
= 4372 13
+ 315 17
= 1 4375
refl 3089
law 4377
subst 4376 3089 104 550 4378
subst 1492 104 3089 4379 1494
+ 1 3120
+ 3089 1
+ 4375 5
= 1 4383
= 4383 1
+ 3120 1
+ 17 315
+ 4387 5
= 4388 1
+ 5 1963
spec 32 119 4224
+ 17 3890
= 4392 25
= 1824 1966
spec 15 119 550
spec 4394 1 4395
refl 3303
law 4397
subst 4393 120 1963 4396 4398
+ 4387 1
+ 17 1824
= 4400 4401
spec 4259 119 4260
spec 4402 1 4403
subst 4389 3303 4390 4399 4404
subst 4389 4390 4381 4391 4405
= 4383 13
spec 4394 5 4395
refl 4382
law 4409
subst 4407 3089 3120 4408 4410
subst 4385 4386 4381 4406 4411
subst 4384 4382 4381 4412 4410
+ 119 13
+ 315 4281
= 4415 1
+ 5 4375
= 4417 8
refl 4271
law 4419
subst 4418 3089 3120 4408 4420
all 4241
spec 34 119 550
spec 4422 1 4423
spec 3307 5 4424
subst 4416 4271 4381 4421 4425
= 4372 1824
refl 3302
law 4428
subst 4427 8 13 3720 4429
subst 4373 4414 4381 4426 4430
subst 4373 4381 4382 4413 4431
subst 4374 3089 104 4380 4432
subst 4373 105 17 3906 4433
mp 4370 4371 4434
intro 4435
mp 1828 550 4436
intro 4437
gen 4438
mp 108 550 4439
intro 4440
dne 4441
mp 2980 550 4442
intro 4443
gen 4444
mp 108 550 4445
intro 4446
dne 4447
intro 4448
intro 4449
gen 4450
gen 4451
gen 4452
mp 118 4369 4453
intro 4454
= 3223 1
spec 98 0 550
= 3225 1
subst 4458 5 1 550 3229
mp 4456 4457 4459
intro 4460
intro 4461
gen 4462
gen 4463
mp 103 4455 4464
intro 4465
spec 92 1 550
spec 3 1 550
mp 3 4467 4468
intro 4469
gen 4470
mp 95 4466 4471
intro 4472
= 1471 1
spec 87 0 550
mp 4474 4475 3480
intro 4476
gen 4477
mp 90 4473 4478
intro 4479
* 66 176
* 17 204
= 4481 4482
imp 81 4483
all 4484
* 56 0
* 1 0
* 5 4487
= 4486 4488
ind 81
* 66 0
= 4491 1
= 1141 67
= 1 2536
mul0 1
law 4495
refl 4487
law 4497
subst 4494 4487 0 4496 4498
refl 2536
law 4500
subst 4493 0 4487 4499 4501
= 1 1141
mul0 5
law 4504
subst 4503 2536 0 4505 4501
subst 1447 2536 4488 4502 4506
mul0 56
law 4508
subst 4492 0 4488 4507 4509
mp 4489 4490 4510
* 274 6
= 4512 1
+ 79 66
* 274 5
+ 4515 274
= 4516 1
+ 80 66
* 104 66
+ 4519 274
= 4520 1
+ 56 5
* 17 4522
+ 66 17
* 104 4524
= 4525 389
= 1 3092
mulS 5 1
law 4528
refl 204
law 4530
subst 4527 204 4522 4529 4531
refl 4523
law 4533
subst 4526 4522 204 4532 4534
= 1 4525
* 104 249
+ 4519 389
= 4537 4538
* 119 8
+ 351 1114
= 4540 4541
all 4542
spec 71 17 550
spec 4543 56 4544
spec 4539 5 4545
subst 4536 4523 4518 4546 4534
subst 4521 4523 4482 4535 4547
+ 1 274
= 4516 4549
refl 4514
law 4551
subst 4550 79 80 550 4552
subst 4517 4518 4482 4548 4553
mulS 66 1
law 4555
subst 4513 4514 4482 4554 4556
intro 4557
gen 4558
mp 4485 4511 4559
gen 4560
gen 4561
mp 84 4480 4562
intro 4563
+ 104 17
* 4565 5
= 4566 1
* 1 18
* 5 4565
= 4569 1
+ 1506 61
+ 1222 1171
= 4572 1
+ 67 61
+ 140 1171
= 4575 371
spec 63 1 550
spec 62 5 4577
refl 4574
law 4579
subst 4576 61 56 4578 4580
= 4572 3188
spec 62 17 4577
refl 4571
law 4584
subst 4582 1506 67 4583 4585
subst 4573 4574 74 4581 4586
* 5 105
+ 1222 56
= 4588 4589
spec 70 17 3197
spec 4590 5 4591
subst 4570 4571 74 4587 4592
* 4565 1
* 1 4565
= 4594 4595
spec 63 18 550
spec 4596 1 4597
subst 4567 4568 74 4593 4598
gen 4599
gen 4600
gen 4601
mp 78 4564 4602
intro 4603
* 17 3365
+ 66 203
= 4605 4606
imp 69 4607
all 4608
* 5 1471
+ 56 2536
= 4610 4611
ind 69
* 17 3223
= 4614 1
+ 56 0
+ 66 0
= 4617 249
refl 4616
law 4619
subst 4618 0 2536 4506 4620
= 1 4617
add0 56
law 4623
subst 4622 4616 56 4624 4620
subst 511 4616 4611 4621 4625
= 4614 67
refl 4610
law 4628
subst 4627 1471 1 3480 4629
subst 4615 56 4611 4626 4630
mp 4612 4613 4631
* 104 3380
= 4633 1
* 17 9
* 104 3378
= 4636 1
+ 65 17
* 104 18
+ 4639 104
= 4640 1
+ 68 17
+ 274 140
+ 4643 104
= 4644 1
+ 67 17
+ 66 4646
+ 140 104
+ 274 4648
= 4649 275
mulS 17 1
law 4651
subst 2999 203 4646 4652 3001
refl 4647
law 4654
subst 4650 4646 203 4653 4655
+ 4643 1
+ 274 371
= 4657 4658
+ 1572 1
+ 341 8
= 4660 4661
all 4662
spec 23 66 550
spec 4663 67 4664
spec 4659 17 4665
subst 4645 4647 4606 4656 4666
= 4640 3117
refl 4638
law 4669
subst 4668 65 68 550 4670
subst 4641 4642 4606 4667 4671
mulS 17 8
law 4673
subst 4637 4638 4606 4672 4674
= 4633 389
refl 4605
law 4677
subst 4676 3365 9 3383 4678
subst 4634 4635 4606 4675 4679
intro 4680
gen 4681
mp 4609 4632 4682
gen 4683
gen 4684
mp 72 4604 4685
intro 4686
* 176 5
= 204 4688
imp 62 4689
all 4690
= 4487 48
ind 62
= 2536 1
subst 4694 0 48 1502 4496
mp 4692 4693 4695
= 3092 1
= 4524 1
+ 61 5
* 6 17
= 1 4700
spec 59 1 550
spec 58 5 4702
refl 4688
law 4704
subst 4701 4688 4699 4703 4705
= 4524 42
refl 4522
law 4708
subst 4707 56 61 550 4709
subst 4698 4699 4688 4706 4710
subst 4697 4522 4688 4711 4529
intro 4712
gen 4713
mp 4691 4696 4714
gen 4715
mp 64 4687 4716
intro 4717
* 6 176
+ 204 176
= 4719 4720
imp 58 4721
all 4722
+ 4487 0
= 2768 4724
ind 58
= 2772 1
+ 2536 0
= 1 4728
add0 4487
law 4730
refl 4724
law 4732
subst 4729 4724 4487 4731 4733
subst 1447 4487 4724 4734 4499
subst 4727 0 4724 4735 2776
mp 4725 4726 4736
* 151 6
= 4738 1
+ 1862 151
= 4740 1
+ 57 6
+ 66 5
+ 4743 151
= 4744 1
+ 57 5
s 4746
+ 4743 17
s 4748
= 4749 1
+ 4522 1
s 4751
+ 4524 5
s 4753
= 4754 1
+ 4522 176
+ 4524 6
= 4757 3694
refl 4756
law 4759
subst 4758 4522 204 4532 4760
= 1 4757
addS 4522 1
law 4763
subst 4762 4756 4752 4764 4760
subst 4755 4756 4720 4761 4765
= 4749 176
+ 4743 1
+ 249 5
= 4768 4769
+ 274 5
+ 4771 1
+ 275 5
= 4772 4773
all 4774
spec 29 56 550
spec 4775 1 4776
spec 4770 5 4777
refl 4747
law 4779
subst 4767 4746 4751 4778 4780
subst 4750 4752 4720 4766 4781
addS 57 5
law 4783
subst 4745 4747 4720 4782 4784
= 4740 3698
subst 4786 55 57 550 2907
subst 4741 4742 4720 4785 4787
mulS 6 1
law 4789
subst 4739 2905 4720 4788 4790
intro 4791
gen 4792
mp 4723 4737 4793
gen 4794
mp 60 4718 4795
intro 4796
= 3186 1
+ 4487 1
+ 2536 5
= 4800 1
= 4800 13
refl 4799
law 4803
subst 4802 4487 0 4496 4804
subst 4801 2 1 4468 4805
mulS 1 0
law 4807
subst 4798 4799 1 4806 4808
gen 4809
mp 54 4797 4810
intro 4811
* 0 176
= 4813 0
imp 49 4814
all 4815
* 0 0
= 4817 0
ind 49
mul0 0
law 4820
mp 4818 4819 4821
* 0 6
= 4823 1
+ 48 0
+ 433 0
= 4826 1
add0 48
law 4828
subst 4827 48 0 550 4829
mulS 0 1
law 4831
subst 4824 4825 0 4830 4832
intro 4833
gen 4834
mp 4816 4822 4835
mp 50 4812 4836
intro 4837
= 105 25
imp 4839 1566
= 120 8
imp 4841 3016
all 4842
spec 40 17 550
spec 4843 5 4844
spec 4840 1 4845
= 127 1
= 3781 1
spec 14 5 3473
subst 4848 13 8 4849 550
subst 4847 42 8 4850 3823
mp 36 4846 4851
intro 4852
gen 4853
gen 4854
gen 4855
mp 47 4838 4856
intro 4857
+ 17 176
= 4859 3365
imp 4860 37
imp 38 4861
all 4862
= 3223 1471
imp 4864 96
ind 38
subst 4458 1471 1 3480 550
subst 358 3223 1 4867 3712
intro 4868
mp 4865 4866 4869
= 3776 9
inj 25 8
law 4872
+ 104 6
= 4874 1
subst 4875 3365 9 3383 550
= 1 4874
addS 17 1
law 4878
refl 4859
law 4880
subst 4877 4859 3776 4879 4881
subst 3779 4859 9 4876 4882
mp 4871 4873 4883
mp 36 550 4884
intro 4885
intro 4886
gen 4887
mp 4863 4870 4888
gen 4889
gen 4890
mp 41 4858 4891
intro 4892
+ 104 18
= 4894 1
+ 4565 5
= 4896 1
+ 4281 1
+ 17 104
+ 4899 1
+ 17 105
= 4900 4901
spec 4259 17 4260
spec 4902 1 4903
= 4896 13
spec 3792 5 3793
refl 19
law 4907
subst 4905 18 4281 4906 4908
subst 4897 4898 31 4904 4909
= 1 4896
+ 4565 1
+ 104 25
= 4912 4913
= 4382 3302
all 4915
spec 23 17 550
spec 4916 5 4917
spec 4914 1 4918
subst 4911 19 20 4919 4908
subst 4895 19 31 4910 4920
gen 4921
gen 4922
gen 4923
mp 35 4893 4924
intro 4925
+ 17 13
+ 127 17
= 1 4928
spec 4916 1 4917
spec 4258 5 4930
refl 26
law 4932
subst 4929 26 4927 4931 4933
= 4894 105
refl 20
law 4936
subst 4935 8 13 3720 4937
subst 4895 4927 26 4934 4938
subst 4897 20 26 4939 4919
gen 4940
gen 4941
gen 4942
mp 30 4926 4943
intro 4944
+ 18 176
+ 17 3365
= 4946 4947
imp 21 4948
all 4949
+ 8 0
+ 5 1471
= 4951 4952
ind 21
+ 18 0
= 4955 1
= 18 25
= 1 3223
refl 1471
law 4959
subst 4958 1471 1 3480 4960
refl 8
law 4962
subst 4957 1 1471 4961 4963
add0 8
law 4965
subst 4956 8 4952 4964 4966
mp 4953 4954 4967
+ 4565 6
= 4969 1
s 19
s 4896
= 4972 1
s 20
s 4894
= 4975 1
+ 17 9
+ 104 3378
= 4978 105
refl 4977
law 4980
subst 4979 9 3365 3386 4981
= 1 4978
addS 17 8
law 4984
subst 4983 4977 4974 4985 4981
subst 4976 4977 4947 4982 4986
= 4972 176
refl 4971
law 4989
subst 4988 19 20 550 4990
subst 4973 4974 4947 4987 4991
addS 18 1
law 4993
subst 4970 4971 4947 4992 4994
intro 4995
gen 4996
mp 4950 4968 4997
gen 4998
gen 4999
mp 24 4945 5000
intro 5001
+ 176 5
= 3365 5003
imp 14 5004
all 5005
= 1471 2
ind 14
+ 0 5
= 1 5009
refl 2
law 5011
subst 5010 2 1 4468 5012
subst 4456 1 2 5013 3480
mp 5007 5008 5014
s 13
+ 6 17
= 1 5017
spec 11 1 550
spec 10 5 5019
refl 5003
law 5021
subst 5018 5003 5016 5020 5022
= 3378 176
refl 9
law 5025
subst 5024 8 13 550 5026
subst 3379 5016 5003 5023 5027
subst 3706 9 5003 5028 3383
intro 5029
gen 5030
mp 5006 5015 5031
gen 5032
mp 16 5002 5033
intro 5034
+ 6 176
s 3365
= 5036 5037
imp 10 5038
all 5039
+ 176 0
= 5041 3477
ind 10
+ 6 0
= 5044 1
subst 3647 1 1471 4961 3669
add0 176
law 5047
subst 5045 176 3477 5046 5048
mp 5042 5043 5049
+ 151 6
= 5051 1
s 7
s 3707
= 5054 1
s 9
s 3378
= 5057 176
refl 5056
law 5059
subst 5058 9 3365 3386 5060
= 5054 176
refl 5053
law 5063
subst 5062 7 9 550 5064
subst 5055 5056 5037 5061 5065
addS 6 1
law 5067
subst 5052 5053 5037 5066 5068
intro 5069
gen 5070
mp 5040 5050 5071
gen 5072
mp 12 5035 5073
intro 5074
+ 0 176
= 5076 176
imp 3 5077
all 5078
+ 0 0
= 5080 0
ind 3
add0 0
law 5083
mp 5081 5082 5084
+ 0 6
= 5086 1
s 2
s 5009
= 5089 176
refl 5088
law 5091
subst 5090 2 1 550 5092
addS 0 1
law 5094
subst 5087 5088 176 5093 5095
intro 5096
gen 5097
mp 5079 5085 5098
mp 4 5075 5099"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((((n1 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → ((((n1 * n3) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n0) → False)) → False) → ((((n0 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (((n1 * n3) + n5) = n2))))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n0)) ∧ (((n0 * n4) + n5) = n2))))) → (∃ n5 : Nat, ((n3 * n5) = n4))))))))))) :=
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
