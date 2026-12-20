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
= 10 3
imp 11 5
all 12
imp 13 5
v n6
z
= 15 16
v n4
= 18 16
imp 17 19
s 16
+ 21 1
v n7
= 22 23
imp 24 5
all 25
imp 26 5
s 3
+ 28 1
v n8
= 29 30
imp 31 5
all 32
imp 33 5
v n5
* 23 35
+ 36 1
= 37 15
imp 38 5
imp 34 39
imp 40 5
imp 41 5
all 42
imp 43 5
imp 27 44
imp 45 5
imp 20 46
imp 47 5
= 23 16
= 9 16
imp 49 50
= 22 30
imp 52 5
all 53
imp 54 5
v n9
= 29 56
imp 57 5
all 58
imp 59 5
* 30 18
+ 61 1
= 62 15
imp 63 5
imp 60 64
imp 65 5
imp 66 5
all 67
imp 68 5
imp 55 69
imp 70 5
imp 51 71
imp 72 5
* 35 1
= 74 9
imp 75 5
all 76
imp 77 5
* 18 1
= 79 9
imp 80 5
all 81
imp 82 5
* 15 1
= 84 3
imp 85 5
all 86
imp 87 5
= 74 3
imp 89 5
all 90
imp 91 5
= 79 3
imp 93 5
all 94
imp 95 5
imp 92 96
imp 88 97
all 98
imp 99 5
imp 83 100
imp 101 5
imp 102 5
imp 78 103
imp 104 5
= 2 23
imp 106 5
all 107
imp 108 5
= 2 30
imp 110 5
all 111
imp 112 5
* 3 1
= 114 30
imp 115 5
all 116
imp 117 5
= 114 56
imp 119 5
all 120
imp 121 5
= 114 9
imp 123 5
all 124
imp 125 5
imp 122 126
imp 118 127
all 128
imp 129 5
imp 113 130
imp 131 5
imp 132 5
imp 109 133
imp 134 5
= 3 16
= 1 16
imp 136 137
= 22 0
imp 139 5
all 140
imp 141 5
= 29 9
imp 143 5
all 144
imp 145 5
* 0 3
+ 147 1
= 148 15
imp 149 5
imp 146 150
imp 151 5
imp 152 5
all 153
imp 154 5
imp 142 155
imp 156 5
imp 138 157
imp 158 5
= 0 1
imp 159 160
imp 135 161
imp 105 162
imp 73 163
imp 48 164
all 165
all 166
all 167
all 168
all 169
imp 14 170
imp 8 171
all 172
all 173
all 174"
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
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 56 0
imp 91 86
all 92
imp 93 86
all 94
= 8 5
imp 96 86
all 97
imp 98 86
all 99
= 2 5
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 17
+ 135 1
+ 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 5
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 1 0
imp 193 86
s 1
= 5 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 8 17
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
= 8 0
imp 218 193
all 219
all 220
* 17 195
* 5 195
= 222 223
imp 224 37
imp 119 225
all 226
all 227
all 228
all 225
all 230
all 231
+ 51 1
= 233 5
imp 234 86
all 235
imp 236 86
= 25 66
imp 238 86
all 239
imp 240 86
imp 237 241
all 242
all 243
= 67 5
imp 245 86
all 246
imp 247 86
imp 194 110
imp 248 249
all 250
all 251
= 48 5
imp 253 86
all 254
imp 255 86
imp 256 193
all 257
= 56 17
imp 259 86
all 260
imp 261 86
imp 262 106
imp 248 263
all 264
all 265
imp 237 199
all 267
= 233 6
imp 269 86
all 270
imp 271 86
all 272
s 114
= 7 274
imp 275 86
all 276
imp 277 86
* 274 1
+ 279 5
= 280 17
imp 281 86
all 282
imp 283 86
imp 284 86
imp 278 285
imp 286 86
imp 287 86
all 288
imp 289 86
all 290
all 291
= 7 114
imp 293 86
all 294
imp 295 86
+ 66 1
= 297 114
imp 298 86
imp 296 299
imp 300 86
imp 301 86
all 302
imp 303 86
imp 304 86
all 305
imp 306 86
imp 237 307
all 308
all 309
= 17 0
= 5 0
imp 311 312
= 233 114
imp 314 86
all 315
imp 316 86
= 7 129
imp 318 86
all 319
imp 320 86
* 114 17
+ 322 1
= 323 129
imp 324 86
imp 321 325
imp 326 86
imp 327 86
all 328
imp 329 86
imp 317 330
imp 331 86
imp 313 332
imp 333 86
imp 301 334
all 335
all 336
all 337
all 338
imp 312 193
= 233 17
imp 341 86
all 342
imp 343 86
imp 344 304
imp 345 86
imp 340 346
imp 347 86
imp 348 86
all 349
imp 350 86
all 351
all 352
= 7 17
imp 354 86
all 355
imp 356 86
imp 202 357
all 358
all 359
s 129
+ 361 1
v n5
s 363
= 362 364
imp 365 86
all 366
imp 367 86
* 361 5
+ 369 114
= 370 363
* 361 1
+ 372 17
= 373 363
imp 374 206
imp 371 375
imp 368 376
all 377
all 378
all 379
all 380
all 381
all 382
+ 274 1
= 384 363
imp 385 86
all 386
imp 387 86
* 129 114
+ 389 17
= 390 363
imp 391 86
imp 388 392
imp 393 86
= 7 363
imp 395 86
all 396
imp 397 86
* 129 5
+ 399 1
= 400 363
imp 401 86
imp 398 402
imp 403 86
= 114 5
= 17 1
imp 406 86
imp 405 407
imp 408 86
imp 404 409
imp 394 410
all 411
all 412
all 413
all 414
all 415
all 416
imp 311 193
+ 150 1
= 419 129
imp 420 86
imp 321 421
imp 422 86
imp 423 86
all 424
imp 425 86
imp 317 426
imp 427 86
imp 418 428
imp 429 86
imp 430 106
imp 334 431
all 432
all 433
all 434
all 435
* 114 1
= 437 17
imp 438 86
all 439
imp 440 86
= 419 17
imp 442 86
imp 321 443
imp 444 86
imp 445 86
all 446
imp 447 86
imp 317 448
imp 449 86
imp 418 450
imp 451 86
imp 452 245
imp 441 453
all 454
all 455
all 456
= 437 5
imp 458 86
all 459
imp 460 86
imp 248 461
imp 441 462
all 463
all 464
all 465
= 0 0
imp 467 193
= 233 0
imp 469 86
all 470
imp 471 86
= 7 0
imp 473 86
all 474
imp 475 86
* 0 5
+ 477 1
= 478 17
imp 479 86
imp 476 480
imp 481 86
imp 482 86
all 483
imp 484 86
imp 472 485
imp 486 86
imp 468 487
imp 488 86
imp 489 193
all 490
all 491
= 129 0
imp 493 311
= 233 363
imp 495 86
all 496
imp 497 86
v n6
= 7 499
imp 500 86
all 501
imp 502 86
* 363 114
+ 504 1
= 505 129
imp 506 86
imp 503 507
imp 508 86
imp 509 86
all 510
imp 511 86
imp 498 512
imp 513 86
imp 494 514
imp 515 86
= 363 0
imp 517 312
= 233 499
imp 519 86
all 520
imp 521 86
v n7
= 7 523
imp 524 86
all 525
imp 526 86
* 499 17
+ 528 1
= 529 363
imp 530 86
imp 527 531
imp 532 86
imp 533 86
all 534
imp 535 86
imp 522 536
imp 537 86
imp 518 538
imp 539 86
imp 517 193
* 499 5
+ 542 1
= 543 129
imp 544 86
imp 527 545
imp 546 86
imp 547 86
all 548
imp 549 86
imp 522 550
imp 551 86
imp 541 552
imp 553 86
= 66 1
imp 554 555
imp 540 556
imp 516 557
all 558
all 559
all 560
imp 441 561
imp 248 562
all 563
all 564
all 565
= 114 0
imp 567 312
= 233 129
imp 569 86
all 570
imp 571 86
= 149 114
imp 573 86
imp 398 574
imp 575 86
imp 576 86
all 577
imp 578 86
imp 572 579
imp 580 86
imp 568 581
imp 582 86
imp 493 193
* 363 5
+ 585 1
= 586 114
imp 587 86
imp 503 588
imp 589 86
imp 590 86
all 591
imp 592 86
imp 498 593
imp 594 86
imp 584 595
imp 596 86
imp 597 248
imp 583 598
all 599
all 600
imp 441 601
imp 248 602
all 603
all 604
all 605
imp 311 86
* 322 1
= 608 150
imp 609 86
all 610
imp 611 86
imp 612 248
imp 607 613
all 614
all 615
all 616
imp 218 86
all 618
imp 619 86
imp 620 193
all 621
imp 262 262
imp 94 623
all 624
imp 625 86
imp 89 626
imp 627 86
imp 628 86
imp 94 629
imp 630 86
all 631
= 1 114
imp 311 633
+ 437 5
= 635 129
imp 636 86
all 637
imp 638 86
imp 639 86
imp 296 640
imp 641 86
imp 317 642
imp 643 86
imp 634 644
imp 645 86
imp 301 646
all 647
all 648
all 649
all 650
= 1 17
imp 312 652
+ 67 5
= 654 114
imp 655 86
all 656
imp 657 86
imp 658 86
imp 357 659
imp 660 86
imp 344 661
imp 662 86
imp 653 663
imp 664 86
imp 665 86
all 666
imp 667 86
all 668
all 669
imp 175 110
all 671
all 672
= 56 114
imp 674 86
all 675
imp 676 86
= 56 129
imp 678 86
all 679
imp 680 86
imp 677 262
imp 681 682
all 683
imp 684 86
imp 262 685
imp 686 86
imp 687 86
imp 677 688
imp 689 86
imp 681 262
imp 677 691
all 692
imp 693 86
imp 677 694
imp 695 86
imp 696 86
imp 262 697
imp 698 86
imp 690 699
all 700
all 701
all 702
= 437 18
imp 704 86
all 705
imp 706 86
imp 707 461
imp 441 708
all 709
all 710
all 711
imp 707 441
imp 461 713
all 714
all 715
all 716
+ 17 150
+ 0 437
= 718 719
imp 720 86
all 721
imp 722 86
imp 723 86
all 724
imp 725 86
imp 726 248
all 727
all 728
+ 129 585
* 363 1
+ 114 731
= 730 732
imp 733 86
all 734
imp 735 86
imp 736 86
all 737
imp 738 86
+ 114 585
+ 17 731
= 740 741
imp 742 86
all 743
imp 744 86
imp 745 86
all 746
imp 747 86
= 730 741
imp 749 86
all 750
imp 751 86
imp 752 86
all 753
imp 754 86
imp 748 755
imp 739 756
all 757
all 758
all 759
all 760
+ 114 399
* 129 1
+ 17 763
= 762 764
imp 765 86
all 766
imp 767 86
imp 768 86
all 769
imp 770 86
+ 17 399
+ 114 763
= 772 773
imp 774 86
all 775
imp 776 86
imp 777 86
all 778
imp 779 86
imp 771 780
all 781
all 782
all 783
= 763 114
imp 785 86
all 786
imp 787 86
imp 771 748
imp 788 789
all 790
all 791
all 792
all 793
imp 248 726
all 795
all 796
= 56 363
imp 798 86
all 799
imp 800 86
imp 801 262
imp 681 802
all 803
imp 804 86
imp 681 805
imp 806 86
imp 807 86
imp 677 808
imp 809 86
imp 677 802
all 811
imp 812 86
imp 681 813
imp 814 86
imp 815 86
imp 262 816
imp 817 86
imp 810 818
imp 739 819
all 820
all 821
all 822
all 823
imp 646 301
imp 334 825
imp 317 826
all 827
all 828
all 829
all 830
imp 646 298
imp 334 832
all 833
all 834
all 835
all 836
+ 129 437
= 718 838
imp 839 86
all 840
imp 841 86
imp 842 86
all 843
imp 844 86
imp 665 845
all 846
all 847
all 848
= 5 17
imp 567 850
= 171 129
imp 852 86
all 853
imp 854 86
+ 763 17
= 856 114
imp 857 86
all 858
imp 859 86
imp 860 86
imp 855 861
imp 862 86
imp 572 863
imp 864 86
imp 851 865
imp 866 86
imp 801 691
all 868
imp 869 86
imp 677 870
imp 871 86
imp 872 86
imp 681 873
imp 874 86
imp 818 875
imp 867 876
all 877
all 878
all 879
all 880
= 25 114
imp 882 86
all 883
imp 884 86
imp 690 86
all 886
imp 887 86
imp 885 888
all 889
all 890
all 891
all 888
all 893
imp 248 612
all 895
all 896
all 897
= 437 363
imp 899 86
all 900
imp 901 86
= 437 129
imp 903 86
all 904
imp 905 86
= 56 499
imp 907 86
all 908
imp 909 86
imp 801 681
imp 910 911
all 912
imp 913 86
imp 906 914
imp 915 86
imp 916 86
imp 902 917
imp 918 86
* 17 363
= 56 920
imp 921 86
all 922
imp 923 86
* 17 129
= 56 925
imp 926 86
all 927
imp 928 86
* 17 114
= 56 930
imp 931 86
all 932
imp 933 86
imp 929 934
imp 924 935
imp 919 936
all 937
all 938
all 939
all 940
all 941
= 763 5
imp 943 86
all 944
imp 945 86
= 114 1
imp 681 947
imp 946 948
hyp
spec 265 17 950
spec 949 1 951
= 731 5
imp 953 86
all 954
imp 955 86
* 499 1
= 957 5
imp 958 86
all 959
imp 960 86
imp 956 946
imp 961 962
all 963
imp 964 86
imp 788 965
= 731 114
imp 967 86
all 968
imp 969 86
imp 966 86
imp 971 86
imp 970 972
mp 971 950 950
intro 974
intro 975
mp 973 950 976
intro 977
dne 978
mp 964 950 950
intro 980
intro 981
mp 966 979 982
intro 983
dne 984
spec 963 1 985
= 297 499
imp 987 86
imp 296 988
imp 989 86
imp 990 86
all 991
imp 992 86
imp 344 993
imp 994 86
imp 340 995
imp 996 86
= 499 0
imp 998 493
= 233 523
imp 1000 86
all 1001
imp 1002 86
v n8
= 7 1004
imp 1005 86
all 1006
imp 1007 86
* 523 363
+ 1009 1
= 1010 499
imp 1011 86
imp 1008 1012
imp 1013 86
imp 1014 86
all 1015
imp 1016 86
imp 1003 1017
imp 1018 86
imp 999 1019
imp 1020 86
= 523 0
imp 1022 517
= 233 1004
imp 1024 86
all 1025
imp 1026 86
v n9
= 7 1028
imp 1029 86
all 1030
imp 1031 86
* 1004 499
+ 1033 1
= 1034 523
imp 1035 86
imp 1032 1036
imp 1037 86
imp 1038 86
all 1039
imp 1040 86
imp 1027 1041
imp 1042 86
imp 1023 1043
imp 1044 86
= 419 523
imp 1046 86
imp 321 1047
imp 1048 86
imp 1049 86
all 1050
imp 1051 86
imp 317 1052
imp 1053 86
imp 418 1054
imp 1055 86
imp 1056 961
imp 1045 1057
= 1004 0
imp 1059 312
= 233 1028
imp 1061 86
all 1062
imp 1063 86
v n10
= 7 1065
imp 1066 86
all 1067
imp 1068 86
* 1028 17
+ 1070 1
= 1071 1004
imp 1072 86
imp 1069 1073
imp 1074 86
imp 1075 86
all 1076
imp 1077 86
imp 1064 1078
imp 1079 86
imp 1060 1080
imp 1081 86
imp 567 193
= 400 1004
imp 1084 86
imp 398 1085
imp 1086 86
imp 1087 86
all 1088
imp 1089 86
imp 572 1090
imp 1091 86
imp 1083 1092
imp 1093 86
imp 1094 248
imp 1082 1095
all 1096
= 67 523
imp 1098 86
all 1099
imp 1100 86
* 523 1
= 1102 499
imp 1103 86
all 1104
imp 1105 86
* 1004 1
= 1107 5
imp 1108 86
all 1109
imp 1110 86
= 437 1004
imp 1112 86
all 1113
imp 1114 86
= 1028 0
imp 1116 312
= 233 1065
imp 1118 86
all 1119
imp 1120 86
v n11
= 7 1122
imp 1123 86
all 1124
imp 1125 86
* 1065 17
+ 1127 1
= 1128 114
imp 1129 86
imp 1126 1130
imp 1131 86
imp 1132 86
all 1133
imp 1134 86
imp 1121 1135
imp 1136 86
imp 1117 1137
imp 1138 86
imp 1139 598
all 1140
all 1141
imp 1115 1142
imp 1111 1143
= 763 17
imp 1145 86
all 1146
imp 1147 86
= 543 114
imp 1149 86
imp 527 1150
imp 1151 86
imp 1152 86
all 1153
imp 1154 86
imp 522 1155
imp 1156 86
imp 541 1157
imp 1158 86
imp 1159 248
imp 583 1160
all 1161
all 1162
imp 1148 1163
imp 248 1164
all 1165
spec 605 5 950
spec 1166 499 1167
spec 1144 363 1168
mp 1106 1169 950
= 67 1004
imp 1171 86
all 1172
imp 1173 86
= 56 1004
imp 1175 86
all 1176
imp 1177 86
= 56 1028
imp 1179 86
all 1180
imp 1181 86
imp 1182 677
imp 1178 1183
all 1184
imp 1185 86
imp 1174 1186
imp 1187 86
imp 1188 86
imp 1101 1189
mp 1101 950 950
intro 1191
intro 1192
mp 1190 950 1193
intro 1194
dne 1195
mp 1101 1170 1196
spec 1097 129 1197
spec 1058 1 1198
mp 1021 1199 950
mp 997 1200 950
mp 956 986 1201
imp 1022 567
* 1004 129
+ 1204 1
= 1205 499
imp 1206 86
imp 1032 1207
imp 1208 86
imp 1209 86
all 1210
imp 1211 86
imp 1027 1212
imp 1213 86
imp 1203 1214
imp 1215 86
imp 1059 493
* 1028 363
+ 1218 1
= 1219 523
imp 1220 86
imp 1069 1221
imp 1222 86
imp 1223 86
all 1224
imp 1225 86
imp 1064 1226
imp 1227 86
imp 1217 1228
imp 1229 86
imp 1056 956
imp 1230 1231
= 1128 1004
imp 1233 86
imp 1126 1234
imp 1235 86
imp 1236 86
all 1237
imp 1238 86
imp 1121 1239
imp 1240 86
imp 1117 1241
imp 1242 86
imp 1243 1095
all 1244
= 1107 499
imp 1246 86
all 1247
imp 1248 86
* 1028 1
= 1250 5
imp 1251 86
all 1252
imp 1253 86
= 437 1028
imp 1255 86
all 1256
imp 1257 86
= 1065 0
imp 1259 312
= 233 1122
imp 1261 86
all 1262
imp 1263 86
v n12
= 7 1265
imp 1266 86
all 1267
imp 1268 86
* 1122 17
+ 1270 1
= 1271 114
imp 1272 86
imp 1269 1273
imp 1274 86
imp 1275 86
all 1276
imp 1277 86
imp 1264 1278
imp 1279 86
imp 1260 1280
imp 1281 86
imp 1282 598
all 1283
all 1284
imp 1258 1285
imp 1254 1286
spec 1166 523 1167
spec 1287 363 1288
mp 1249 1289 950
mp 1188 950 950
intro 1291
intro 1292
mp 1190 950 1293
intro 1294
dne 1295
mp 1174 950 950
intro 1297
intro 1298
mp 1187 1296 1299
intro 1300
dne 1301
mp 1174 1290 1302
spec 1245 114 1303
spec 1232 1 1304
mp 1216 1305 950
mp 997 1306 950
mp 946 1202 1307
mp 461 952 1308
imp 312 86
= 79 930
imp 1311 86
all 1312
imp 1313 86
imp 567 86
* 148 1
= 1316 399
imp 1317 86
all 1318
imp 1319 86
imp 1320 248
imp 1315 1321
all 1322
spec 616 5 950
spec 1323 1 1324
spec 614 17 1325
mp 1310 1326 950
* 114 129
= 56 1328
imp 1329 86
all 1330
imp 1331 86
= 1 66
= 67 499
imp 1334 86
all 1335
imp 1336 86
= 437 523
imp 1338 86
all 1339
imp 1340 86
imp 1056 1334
imp 1341 1342
= 400 17
imp 1344 86
imp 398 1345
imp 1346 86
imp 1347 86
all 1348
imp 1349 86
imp 572 1350
imp 1351 86
imp 1083 1352
imp 1353 86
imp 1354 458
imp 1148 1355
all 1356
spec 456 5 950
spec 1357 363 1358
spec 1343 1 1359
imp 1111 461
imp 1115 1361
imp 248 946
imp 1148 1363
all 1364
spec 465 5 950
spec 1365 499 1366
spec 1362 363 1367
mp 1101 1368 1196
mp 1106 1369 950
mp 1337 1360 1370
mp 997 1371 950
refl 56
law 1373
subst 1333 56 363 1372 1374
= 1102 5
imp 1376 86
all 1377
imp 1378 86
* 5 17
* 1 114
= 437 1381
spec 63 17 950
spec 1382 5 1383
* 114 1004
= 957 1385
imp 1386 86
all 1387
imp 1388 86
* 114 523
= 957 1390
imp 1391 86
all 1392
imp 1393 86
imp 1190 86
= 56 1065
imp 1396 86
all 1397
imp 1398 86
imp 1399 681
imp 1182 1400
all 1401
imp 1402 86
imp 1258 1403
imp 1404 86
imp 1405 86
imp 1115 1406
imp 1407 86
* 129 1004
= 56 1409
imp 1410 86
all 1411
imp 1412 86
* 129 1028
= 56 1414
imp 1415 86
all 1416
imp 1417 86
= 56 389
imp 1419 86
all 1420
imp 1421 86
imp 1418 1422
imp 1413 1423
imp 1408 1424
= 763 1028
imp 1426 86
all 1427
imp 1428 86
= 763 1065
imp 1430 86
all 1431
imp 1432 86
= 56 1122
imp 1434 86
all 1435
imp 1436 86
imp 1437 801
imp 1399 1438
all 1439
imp 1440 86
imp 1433 1441
imp 1442 86
imp 1443 86
imp 1429 1444
imp 1445 86
* 17 1028
= 56 1447
imp 1448 86
all 1449
imp 1450 86
* 17 1065
= 56 1452
imp 1453 86
all 1454
imp 1455 86
imp 1456 929
imp 1451 1457
imp 1446 1458
all 1459
= 437 1065
imp 1461 86
all 1462
imp 1463 86
= 437 1122
imp 1465 86
all 1466
imp 1467 86
= 56 1265
imp 1469 86
all 1470
imp 1471 86
imp 1472 681
imp 1437 1473
all 1474
imp 1475 86
imp 1468 1476
imp 1477 86
imp 1478 86
imp 1464 1479
imp 1480 86
* 17 1122
= 56 1482
imp 1483 86
all 1484
imp 1485 86
imp 1486 934
imp 1456 1487
imp 1481 1488
all 1489
all 1490
imp 1472 911
all 1492
imp 1493 86
imp 906 1494
imp 1495 86
imp 1496 86
imp 1468 1497
imp 1498 86
imp 1486 935
imp 1499 1500
all 1501
all 1502
all 1503
spec 941 499 950
spec 1504 523 1505
spec 1491 5 1506
spec 1460 17 1507
spec 1425 363 1508
mp 1395 1509 950
* 499 129
= 1107 523
imp 1512 86
all 1513
imp 1514 86
imp 1022 193
* 1004 5
+ 1517 1
= 1518 523
imp 1519 86
imp 1032 1520
imp 1521 86
imp 1522 86
all 1523
imp 1524 86
imp 1027 1525
imp 1526 86
imp 1516 1527
imp 1528 86
imp 1529 1103
imp 1515 1530
= 1250 17
imp 1532 86
all 1533
imp 1534 86
imp 1059 193
* 1028 5
+ 1537 1
= 1538 17
imp 1539 86
imp 1069 1540
imp 1541 86
imp 1542 86
all 1543
imp 1544 86
imp 1064 1545
imp 1546 86
imp 1536 1547
imp 1548 86
imp 1549 1108
imp 1535 1550
all 1551
spec 456 499 950
spec 1552 363 1553
spec 1531 129 1554
mp 1106 1555 950
mp 1021 1556 950
mp 970 950 950
intro 1558
intro 1559
mp 973 950 1560
intro 1561
dne 1562
* 1033 1
= 1564 1409
imp 1565 86
all 1566
imp 1567 86
* 1009 1
= 1569 1390
spec 1566 1 950
* 1033 5
= 1572 1
* 731 523
* 542 1004
* 1 1004
= 1575 1576
refl 1574
law 1578
subst 1577 731 114 950 1579
* 363 523
* 1 1581
= 1 1575
= 1575 1
* 1 363
* 1585 523
* 5 499
* 1587 1
* 5 957
= 1588 1589
spec 83 1 950
spec 82 363 1591
spec 1590 523 1592
* 1 499
= 957 1594
spec 63 363 950
spec 1595 1 1596
subst 1577 731 1585 1597 1579
subst 1584 1586 1582 1593 1598
subst 1583 1574 1582 1599 1579
* 1581 1
* 499 1004
* 1602 5
= 1603 1
* 1 523
* 363 1605
* 5 1004
* 499 1607
= 1608 1
* 542 1
* 499 56
= 1610 1611
* 523 5
* 1613 1
* 523 56
= 1614 1615
all 1616
spec 83 363 950
spec 1617 1 1618
spec 1612 523 1619
subst 1583 1574 1606 1620 1579
subst 1609 1574 1586 1598 1621
subst 1609 1586 1582 1593 1622
* 363 1102
* 499 1517
= 1625 957
= 1107 1576
spec 63 523 950
spec 1627 1 1628
refl 1624
law 1630
subst 1626 1102 1605 1629 1631
* 1602 1
* 499 1107
= 1633 1634
spec 1617 523 1618
spec 1635 1 1636
subst 1604 1624 1606 1632 1637
subst 1604 1606 1582 1623 1638
= 1572 61
spec 1627 363 1628
refl 1569
law 1642
subst 1640 1009 1581 1641 1643
subst 1573 1601 1582 1639 1644
subst 1573 1582 1574 1600 1645
subst 1573 1574 1390 1580 1646
mp 1570 1571 1647
intro 1648
mp 1568 950 1649
intro 1650
gen 1651
mp 969 1563 1652
intro 1653
dne 1654
subst 1413 1511 363 1557 1655
mp 1394 1510 1656
* 523 114
= 1250 523
imp 1659 86
all 1660
imp 1661 86
= 1538 523
imp 1663 86
imp 1069 1664
imp 1665 86
imp 1666 86
all 1667
imp 1668 86
imp 1064 1669
imp 1670 86
imp 1536 1671
imp 1672 86
imp 1673 1246
imp 1662 1674
* 1065 1
= 1676 17
imp 1677 86
all 1678
imp 1679 86
imp 1116 193
* 1065 5
+ 1682 1
= 1683 17
imp 1684 86
imp 1126 1685
imp 1686 86
imp 1687 86
all 1688
imp 1689 86
imp 1121 1690
imp 1691 86
imp 1681 1692
imp 1693 86
imp 1694 1251
imp 1680 1695
all 1696
spec 456 523 950
spec 1697 363 1698
spec 1675 114 1699
mp 1249 1700 950
mp 1216 1701 950
mp 788 950 950
intro 1703
intro 1704
mp 966 979 1705
intro 1706
dne 1707
* 1218 1
= 1709 1414
imp 1710 86
all 1711
imp 1712 86
* 1204 1
= 1714 1385
spec 1711 1 950
* 1218 5
= 1717 1
* 763 1004
* 585 1028
* 1 1028
= 1720 1721
refl 1719
law 1723
subst 1722 763 114 950 1724
* 1 1409
= 1 1720
= 1720 1
* 1 129
* 1729 1004
* 5 363
* 1731 1
* 5 731
= 1732 1733
spec 82 129 1591
spec 1734 1004 1735
= 731 1585
spec 63 129 950
spec 1737 1 1738
subst 1722 763 1729 1739 1724
subst 1728 1730 1726 1736 1740
subst 1727 1719 1726 1741 1724
* 1409 1
* 363 1028
* 1744 5
= 1745 1
* 129 1576
* 5 1028
* 363 1748
= 1749 1
* 585 1
* 363 56
= 1751 1752
all 1612
spec 83 129 950
spec 1754 1 1755
spec 1753 1004 1756
subst 1727 1719 1747 1757 1724
subst 1750 1719 1730 1740 1758
subst 1750 1730 1726 1736 1759
* 129 1107
* 363 1537
= 1762 731
= 1250 1721
spec 63 1004 950
spec 1764 1 1765
refl 1761
law 1767
subst 1763 1107 1576 1766 1768
* 1744 1
* 363 1250
= 1770 1771
spec 1754 1004 1755
spec 1772 1 1773
subst 1746 1761 1747 1769 1774
subst 1746 1747 1726 1760 1775
= 1717 61
spec 1764 129 1765
refl 1714
law 1779
subst 1777 1204 1409 1778 1780
subst 1718 1743 1726 1776 1781
subst 1718 1726 1719 1742 1782
subst 1718 1719 1385 1725 1783
mp 1715 1716 1784
intro 1785
mp 1713 950 1786
intro 1787
gen 1788
mp 787 1708 1789
intro 1790
dne 1791
subst 1418 1658 363 1702 1792
mp 1389 1657 1793
subst 1379 66 1380 1384 1794
subst 1332 363 56 1375 1795
mp 1314 1327 1796
mp 677 950 1797
intro 1798
= 363 1
= 1 5
= 478 499
imp 1802 86
imp 476 1803
imp 1804 86
imp 1805 86
all 1806
imp 1807 86
imp 472 1808
imp 1809 86
imp 468 1810
imp 1811 86
= 478 523
imp 1813 86
imp 476 1814
imp 1815 86
imp 1816 86
all 1817
imp 1818 86
imp 472 1819
imp 1820 86
imp 468 1821
imp 1822 86
imp 1823 193
spec 491 363 950
spec 1824 1 1825
imp 193 312
+ 1380 1
= 1828 523
imp 1829 86
imp 357 1830
imp 1831 86
imp 1832 86
all 1833
imp 1834 86
imp 237 1835
imp 1836 86
imp 1827 1837
imp 1838 86
subst 1839 5 0 950 950
mp 1812 1826 1840
refl 1
law 1842
subst 1801 1 0 1841 1843
imp 467 493
* 0 363
+ 1846 1
= 1847 499
imp 1848 86
imp 476 1849
imp 1850 86
imp 1851 86
all 1852
imp 1853 86
imp 472 1854
imp 1855 86
imp 1845 1856
imp 1857 86
spec 1824 129 1825
imp 193 517
+ 1587 1
= 1861 523
imp 1862 86
imp 357 1863
imp 1864 86
imp 1865 86
all 1866
imp 1867 86
imp 237 1868
imp 1869 86
imp 1860 1870
imp 1871 86
= 48 523
imp 1873 86
all 1874
imp 1875 86
spec 257 499 950
subst 1178 5 0 950 1196
mp 1876 1877 1878
subst 1872 499 0 1879 950
mp 1858 1859 1880
subst 1800 0 1 1844 1881
subst 681 129 1 1882 1563
mp 677 950 1883
intro 1884
mp 1310 1799 1885
intro 1886
dne 1887
mp 677 1309 1888
intro 1889
intro 1890
intro 1891
intro 1892
intro 1893
gen 1894
gen 1895
gen 1896
gen 1897
gen 1898
intro 1899
intro 1900
gen 1901
gen 1902
gen 1903
intro 1904
* 114 499
= 56 1906
imp 1907 86
all 1908
imp 1909 86
* 114 363
= 56 1911
imp 1912 86
all 1913
imp 1914 86
* 129 523
= 56 1916
imp 1917 86
all 1918
imp 1919 86
* 129 499
= 56 1921
imp 1922 86
all 1923
imp 1924 86
imp 1925 262
imp 1920 1926
all 1927
imp 1928 86
imp 1915 1929
imp 1930 86
imp 1931 86
imp 1910 1932
imp 1933 86
imp 1934 86
all 1935
* 363 1004
= 56 1937
imp 1938 86
all 1939
imp 1940 86
imp 1941 682
all 1942
imp 1943 86
imp 262 1944
imp 1945 86
imp 1946 86
imp 1920 1947
imp 1948 86
imp 1949 86
all 1950
imp 1951 86
* 5 114
* 5 129
spec 893 1954 950
spec 1952 1953 1955
= 67 1328
imp 1957 86
all 1958
imp 1959 86
= 437 1911
imp 1961 86
all 1962
imp 1963 86
= 437 1906
imp 1965 86
all 1966
imp 1967 86
mp 1931 950 950
intro 1969
intro 1970
mp 1933 950 1971
intro 1972
dne 1973
mp 1928 950 950
intro 1975
intro 1976
mp 1930 1974 1977
intro 1978
dne 1979
spec 1927 17 1980
= 920 920
spec 1966 363 950
refl 920
law 1984
mp 1982 1983 1985
intro 1986
mp 1968 1981 1987
= 925 925
spec 1962 129 950
refl 925
law 1991
mp 1989 1990 1992
intro 1993
mp 1964 1988 1994
* 129 363
= 437 1996
imp 1997 86
all 1998
imp 1999 86
= 67 1996
imp 2001 86
all 2002
imp 2003 86
imp 461 946
imp 788 2005
= 731 17
imp 2007 86
all 2008
imp 2009 86
imp 248 956
imp 2010 2011
all 2012
spec 465 17 950
spec 2013 5 2014
spec 2006 1328 2015
= 437 1921
imp 2017 86
all 2018
imp 2019 86
= 437 1916
imp 2021 86
all 2022
imp 2023 86
= 56 1581
imp 2025 86
all 2026
imp 2027 86
imp 2028 677
imp 1941 2029
= 67 1921
imp 2031 86
all 2032
imp 2033 86
all 2030
imp 2035 86
imp 2034 2036
= 67 1916
imp 2038 86
all 2039
imp 2040 86
imp 2037 86
imp 2042 86
imp 2041 2043
mp 2042 950 950
intro 2045
intro 2046
mp 2044 950 2047
intro 2048
dne 2049
mp 2035 950 950
intro 2051
intro 2052
mp 2037 2050 2053
intro 2054
dne 2055
spec 2030 17 2056
mp 2024 2057 950
mp 2020 2058 950
mp 441 2016 2059
* 363 499
= 56 2061
imp 2062 86
all 2063
imp 2064 86
* 363 17
* 2066 1
= 2067 585
imp 2068 86
all 2069
imp 2070 86
imp 248 2071
* 528 1
= 2073 542
imp 2074 86
all 2075
imp 2076 86
imp 248 2077
all 2078
spec 897 114 950
spec 2079 1 2080
spec 2072 129 2081
= 56 523
imp 2083 86
all 2084
imp 2085 86
imp 2086 910
imp 1178 2087
= 731 499
imp 2089 86
all 2090
imp 2091 86
all 2088
imp 2093 86
imp 2092 2094
= 731 523
imp 2096 86
all 2097
imp 2098 86
imp 2095 86
imp 2100 86
imp 2099 2101
mp 2100 950 950
intro 2103
intro 2104
mp 2102 950 2105
intro 2106
dne 2107
mp 2093 950 950
intro 2109
intro 2110
mp 2095 2108 2111
intro 2112
dne 2113
spec 2088 1 2114
* 399 1
= 2116 1916
imp 2117 86
all 2118
imp 2119 86
imp 493 86
imp 2071 248
imp 2121 2122
imp 517 86
imp 2077 248
imp 2124 2125
all 2126
spec 616 114 950
spec 2127 1 2128
spec 2123 499 2129
mp 1315 2130 950
= 1 399
refl 437
law 2133
subst 2132 437 5 950 2134
mp 2041 950 950
intro 2136
intro 2137
mp 2044 950 2138
intro 2139
dne 2140
subst 1941 5 437 2135 2141
mp 2120 2131 2142
mp 2086 2115 2143
= 2116 1921
imp 2145 86
all 2146
imp 2147 86
spec 2123 363 2129
mp 1315 2149 950
mp 2034 950 950
intro 2151
intro 2152
mp 2037 2050 2153
intro 2154
dne 2155
subst 2028 5 437 2135 2156
mp 2148 2150 2157
mp 910 2144 2158
mp 801 2082 2159
subst 2065 437 5 950 2160
mp 2004 2060 2161
mp 2000 950 2162
intro 2163
gen 2164
mp 460 1995 2165
intro 2166
dne 2167
mp 1960 950 2168
intro 2169
gen 2170
mp 1936 1956 2171
intro 2172
dne 2173
mp 934 950 2174
intro 2175
= 1 930
= 1381 0
refl 5
law 2179
subst 652 5 0 950 2180
spec 49 17 950
subst 2178 0 5 2181 2182
refl 1380
law 2184
subst 2177 1380 0 2183 2185
spec 94 1 950
subst 248 0 1380 2186 2187
mp 934 950 2188
intro 2189
mp 1310 2176 2190
intro 2191
dne 2192
intro 2193
intro 2194
intro 2195
gen 2196
gen 2197
gen 2198
gen 2199
gen 2200
mp 942 1905 2201
intro 2202
* 389 1
= 2204 148
imp 2205 86
all 2206
imp 2207 86
spec 2206 1 950
* 389 5
= 2210 1
* 114 67
* 129 150
= 2213 763
refl 2212
law 2215
subst 2214 67 5 950 2216
* 1 930
= 1 2213
= 2213 1
* 1 17
* 114 2221
* 129 1953
= 2223 1
* 1 322
* 5 389
= 2226 56
= 763 1729
spec 63 114 950
spec 2228 17 2229
refl 2225
law 2231
subst 2227 322 930 2230 2232
* 1381 17
* 1954 1
* 5 763
= 2235 2236
spec 82 114 1591
spec 2237 17 2238
* 437 17
* 399 114
= 2241 1381
spec 2228 1 2229
refl 2240
law 2244
subst 2242 437 1381 2243 2245
= 1 2241
* 129 56
= 2116 2248
all 1753
spec 83 114 950
spec 2250 1 2251
spec 2249 17 2252
subst 2247 2240 2222 2253 2245
subst 2224 2240 2234 2246 2254
subst 2224 2234 2225 2239 2255
subst 2224 2225 2218 2233 2256
spec 1382 1 1383
subst 2214 67 2221 2258 2216
subst 2220 2222 2218 2257 2259
subst 2219 2212 2218 2260 2216
* 930 1
* 1328 5
= 2263 1
* 17 1381
* 114 1954
= 2266 1
* 2221 114
* 1953 1
* 5 437
= 2269 2270
spec 82 17 1591
spec 2271 114 2272
* 67 114
* 150 129
= 2275 1729
refl 2274
law 2277
subst 2276 67 2221 2258 2278
= 1 2275
* 150 1
* 114 56
= 2281 2282
all 2249
spec 83 17 950
spec 2284 1 2285
spec 2283 114 2286
subst 2280 2274 2265 2287 2278
subst 2267 2274 2268 2279 2288
subst 2267 2268 2218 2273 2289
* 17 437
* 114 399
= 2292 437
refl 2291
law 2294
subst 2293 437 1381 2243 2295
* 1328 1
* 114 763
= 2297 2298
spec 2284 114 2285
spec 2299 1 2300
subst 2264 2291 2265 2296 2301
subst 2264 2265 2218 2290 2302
= 2210 61
refl 608
law 2305
subst 2304 322 930 2230 2306
subst 2211 2262 2218 2303 2307
subst 2211 2218 2212 2261 2308
subst 2211 2212 150 2217 2309
mp 609 2209 2310
intro 2311
mp 2208 950 2312
intro 2313
gen 2314
mp 247 950 2315
intro 2316
dne 2317
intro 2318
gen 2319
gen 2320
gen 2321
mp 898 2203 2322
intro 2323
= 25 17
imp 2325 86
all 2326
imp 2327 86
= 115 114
imp 2329 86
all 2330
imp 2331 86
imp 801 682
all 2333
imp 2334 86
imp 262 2335
imp 2336 86
imp 2337 86
imp 681 2338
imp 2339 86
imp 2340 86
all 2341
imp 2342 86
imp 2332 2343
= 25 129
imp 2345 86
all 2346
imp 2347 86
imp 2348 888
all 2349
spec 891 5 950
spec 2350 5 2351
spec 2344 1 2352
spec 99 5 950
mp 2328 2353 2354
gen 2355
gen 2356
mp 894 2324 2357
intro 2358
= 25 274
imp 2360 86
all 2361
imp 2362 86
imp 2363 888
all 2364
all 2365
imp 891 2366
all 2367
= 25 0
imp 2369 86
all 2370
imp 2371 86
imp 2372 888
all 2373
all 2374
ind 891
imp 677 623
all 2377
imp 2378 86
imp 89 2379
imp 2380 86
imp 2381 86
imp 262 2382
imp 2383 86
spec 886 1 950
= 67 17
imp 2386 86
all 2387
imp 2388 86
imp 677 677
imp 262 2390
all 2391
imp 2392 86
imp 2389 2393
imp 2394 86
imp 2395 86
imp 248 2396
imp 2397 86
spec 621 5 950
mp 2372 2399 950
subst 652 5 0 2400 2180
spec 631 1 950
subst 2398 0 5 2401 2402
mp 2384 2385 2403
intro 2404
intro 2405
gen 2406
gen 2407
mp 2375 2376 2408
imp 311 1801
= 635 17
imp 2411 86
all 2412
imp 2413 86
imp 2414 86
imp 296 2415
imp 2416 86
imp 317 2417
imp 2418 86
imp 2410 2419
imp 2420 86
imp 2421 86
all 2422
spec 669 1 950
spec 668 5 2424
imp 875 86
all 2426
imp 2427 86
imp 818 86
all 2429
= 8 129
imp 2431 86
all 2432
imp 2433 86
= 25 363
imp 2435 86
all 2436
imp 2437 86
imp 2438 888
= 25 499
imp 2440 86
all 2441
imp 2442 86
imp 2443 888
all 2444
spec 2445 1 950
spec 2439 17 2446
= 7 361
imp 2448 86
all 2449
imp 2450 86
spec 672 1 950
spec 671 114 2452
= 115 361
imp 2454 86
all 2455
imp 2456 86
= 130 5
imp 2458 86
all 2459
imp 2460 86
imp 2461 188
imp 855 2462
= 384 17
imp 2464 86
all 2465
imp 2466 86
= 384 5
imp 2468 86
all 2469
imp 2470 86
imp 110 2471
imp 2467 2472
all 2473
spec 127 195 950
spec 2474 17 2475
spec 2463 274 2476
mp 2418 950 950
intro 2478
intro 2479
mp 2420 950 2480
intro 2481
dne 2482
= 0 17
imp 2484 86
= 2 114
imp 2486 86
all 2487
imp 2488 86
= 0 1
imp 2490 86
imp 2491 237
imp 104 2492
spec 212 0 950
spec 2493 17 2494
spec 104 17 950
mp 2489 2495 2496
refl 0
law 2498
subst 193 0 17 950 2499
mp 311 950 2500
intro 2501
mp 2485 2497 2502
mp 317 2483 2503
mp 296 950 950
intro 2505
intro 2506
mp 2416 2504 2507
intro 2508
dne 2509
mp 296 2477 2510
mp 2457 2511 950
mp 2451 2453 2512
mp 2434 2447 2513
imp 910 802
all 2515
imp 2516 86
imp 681 2517
imp 2518 86
imp 2519 86
imp 801 2520
imp 2521 86
imp 2522 86
all 2523
imp 2524 86
spec 2523 1 950
= 17 114
imp 493 2527
+ 731 114
= 2529 129
imp 2530 86
all 2531
imp 2532 86
imp 2533 86
imp 388 2534
imp 2535 86
imp 498 2536
imp 2537 86
imp 2528 2538
imp 2539 86
imp 910 262
imp 681 2541
all 2542
imp 2543 86
imp 801 2544
imp 2545 86
imp 2546 86
imp 677 2547
imp 2548 86
imp 2549 2522
imp 2540 2550
= 5 129
imp 517 2552
= 171 499
imp 2554 86
all 2555
imp 2556 86
+ 957 17
= 2558 363
imp 2559 86
all 2560
imp 2561 86
imp 2562 86
imp 2557 2563
imp 2564 86
imp 522 2565
imp 2566 86
imp 2553 2567
imp 2568 86
imp 2086 262
imp 677 2570
all 2571
imp 2572 86
imp 910 2573
imp 2574 86
imp 2575 86
imp 262 2576
imp 2577 86
imp 2086 2541
all 2579
imp 2580 86
imp 801 2581
imp 2582 86
imp 2583 86
imp 910 2584
imp 2585 86
imp 2578 2586
imp 2569 2587
all 2588
imp 998 850
= 171 523
imp 2591 86
all 2592
imp 2593 86
+ 1102 17
= 2595 114
imp 2596 86
all 2597
imp 2598 86
imp 2599 86
imp 2594 2600
imp 2601 86
imp 1003 2602
imp 2603 86
imp 2590 2604
imp 2605 86
imp 1178 262
imp 677 2607
all 2608
imp 2609 86
imp 2086 2610
imp 2611 86
imp 2612 86
imp 262 2613
imp 2614 86
imp 1178 691
all 2616
imp 2617 86
imp 677 2618
imp 2619 86
imp 2620 86
imp 2086 2621
imp 2622 86
imp 2615 2623
imp 2606 2624
all 2625
all 2626
spec 880 114 950
spec 2627 17 2628
spec 2589 5 2629
spec 2551 1 2630
mp 867 2631 950
mp 818 2632 950
mp 875 2526 2633
intro 2634
mp 2525 950 2635
intro 2636
gen 2637
mp 2430 2514 2638
intro 2639
dne 2640
mp 2428 950 2641
intro 2642
gen 2643
mp 2423 2425 2644
intro 2645
dne 2646
mp 888 950 2647
intro 2648
subst 2398 0 5 2181 2402
mp 2384 2385 2650
intro 2651
mp 888 950 2652
intro 2653
mp 1310 2649 2654
intro 2655
dne 2656
intro 2657
gen 2658
gen 2659
intro 2660
gen 2661
mp 2368 2409 2662
mp 892 2359 2663
intro 2664
imp 801 2541
all 2666
imp 2667 86
imp 801 2668
imp 2669 86
imp 2670 86
imp 681 2671
imp 2672 86
imp 2673 2522
imp 910 682
all 2675
imp 2676 86
imp 262 2677
imp 2678 86
imp 2679 86
imp 801 2680
imp 2681 86
imp 677 2541
all 2683
imp 2684 86
imp 801 2685
imp 2686 86
imp 2687 86
imp 262 2688
imp 2689 86
imp 2682 2690
all 2691
spec 702 17 950
spec 2692 114 2693
spec 2674 1 2694
+ 129 731
= 740 2696
imp 2697 86
all 2698
imp 2699 86
imp 2700 86
all 2701
imp 2702 86
+ 129 542
+ 363 957
= 2704 2705
imp 2706 86
all 2707
imp 2708 86
imp 2709 86
all 2710
imp 2711 86
imp 2549 2673
imp 2712 2713
+ 363 1613
+ 114 1102
= 2715 2716
imp 2717 86
all 2718
imp 2719 86
imp 2720 86
all 2721
imp 2722 86
imp 801 2570
all 2724
imp 2725 86
imp 910 2726
imp 2727 86
imp 2728 86
imp 681 2729
imp 2730 86
imp 2731 2578
imp 2723 2732
all 2733
+ 129 1517
+ 114 1107
= 2735 2736
imp 2737 86
all 2738
imp 2739 86
imp 2740 86
all 2741
imp 2742 86
imp 681 2607
all 2744
imp 2745 86
imp 2086 2746
imp 2747 86
imp 2748 86
imp 677 2749
imp 2750 86
imp 2751 2615
imp 2743 2752
all 2753
all 2754
spec 823 114 950
spec 2755 5 2756
spec 2734 17 2757
spec 2714 1 2758
imp 493 633
+ 731 5
= 2761 129
imp 2762 86
all 2763
imp 2764 86
imp 2765 86
imp 398 2766
imp 2767 86
imp 498 2768
imp 2769 86
imp 2760 2770
imp 2771 86
+ 17 542
= 2773 2705
imp 2774 86
all 2775
imp 2776 86
imp 2777 86
all 2778
imp 2779 86
imp 2772 2780
= 1 129
imp 312 2782
= 654 363
imp 2784 86
all 2785
imp 2786 86
imp 2787 86
imp 357 2788
imp 2789 86
imp 344 2790
imp 2791 86
imp 2783 2792
imp 2793 86
+ 499 437
= 718 2795
imp 2796 86
all 2797
imp 2798 86
imp 2799 86
all 2800
imp 2801 86
imp 2794 2802
all 2803
spec 848 17 950
spec 2804 114 2805
spec 2781 5 2806
mp 867 2807 950
mp 2703 2759 2808
mp 818 2809 950
mp 810 2695 2810
intro 2811
intro 2812
gen 2813
gen 2814
gen 2815
gen 2816
mp 881 2665 2817
intro 2818
imp 430 86
all 2820
= 297 363
imp 2822 86
imp 296 2823
imp 2824 86
imp 2825 86
all 2826
imp 2827 86
imp 344 2828
imp 2829 86
imp 340 2830
imp 2831 86
imp 2832 86
all 2833
imp 2834 86
spec 352 17 950
spec 2835 5 2836
+ 363 763
= 762 2838
imp 2839 86
all 2840
imp 2841 86
imp 2842 86
all 2843
imp 2844 86
spec 2843 1 950
+ 5 67
* 17 0
+ 114 2848
= 2847 2849
spec 840 0 950
= 718 1
+ 150 17
= 2853 1
* 114 0
+ 129 2855
= 1 2856
= 2856 1
+ 114 0
add0 114
law 2860
= 2856 130
mul0 17
law 2863
refl 2849
law 2865
subst 2862 2848 0 2864 2866
subst 2858 2859 114 2861 2867
subst 2857 2849 114 2868 2866
= 5 114
imp 311 2870
= 171 114
imp 2872 86
all 2873
imp 2874 86
+ 437 17
= 2876 129
imp 2877 86
all 2878
imp 2879 86
imp 2880 86
imp 2875 2881
imp 2882 86
imp 317 2883
imp 2884 86
imp 2871 2885
imp 2886 86
= 149 363
imp 2888 86
imp 398 2889
imp 2890 86
imp 2891 86
all 2892
imp 2893 86
imp 572 2894
imp 2895 86
imp 568 2896
imp 2897 86
imp 567 2782
+ 763 5
= 2900 363
imp 2901 86
all 2902
imp 2903 86
imp 2904 86
imp 321 2905
imp 2906 86
imp 572 2907
imp 2908 86
imp 2899 2909
imp 2910 86
imp 2911 420
imp 2898 2912
imp 493 312
+ 2066 1
= 2915 499
imp 2916 86
imp 503 2917
imp 2918 86
imp 2919 86
all 2920
imp 2921 86
imp 498 2922
imp 2923 86
imp 2914 2924
imp 2925 86
= 1 363
imp 493 2927
= 2761 499
imp 2929 86
all 2930
imp 2931 86
imp 2932 86
imp 398 2933
imp 2934 86
imp 498 2935
imp 2936 86
imp 2928 2937
imp 2938 86
imp 2939 401
imp 2926 2940
all 2941
= 323 523
imp 2943 86
imp 321 2944
imp 2945 86
imp 2946 86
all 2947
imp 2948 86
imp 317 2949
imp 2950 86
imp 313 2951
imp 2952 86
= 1 499
imp 311 2954
= 635 523
imp 2956 86
all 2957
imp 2958 86
imp 2959 86
imp 296 2960
imp 2961 86
imp 317 2962
imp 2963 86
imp 2955 2964
imp 2965 86
imp 2966 987
imp 2953 2967
all 2968
all 2969
spec 836 114 950
spec 2970 17 2971
spec 2942 1 2972
spec 2913 5 2973
mp 430 2974 950
mp 2887 2975 950
subst 2854 114 2849 2869 2976
+ 2221 5
= 1 2853
= 2853 42
refl 654
law 2981
subst 2980 67 2221 2258 2982
subst 2979 654 2978 2983 2982
+ 5 2221
= 25 42
spec 15 5 950
spec 2986 2221 2987
= 718 25
refl 2847
law 2990
subst 2989 67 2221 2258 2991
subst 2852 2985 2978 2988 2992
subst 2852 2978 654 2984 2993
subst 2852 654 2849 2977 2994
mp 2850 2851 2995
intro 2996
mp 842 2846 2997
intro 2998
mp 2845 950 2999
intro 3000
gen 3001
mp 2821 2837 3002
intro 3003
dne 3004
intro 3005
gen 3006
gen 3007
gen 3008
mp 849 2819 3009
intro 3010
imp 567 311
+ 389 1
= 3013 363
imp 3014 86
imp 398 3015
imp 3016 86
imp 3017 86
all 3018
imp 3019 86
imp 572 3020
imp 3021 86
imp 3012 3022
imp 3023 86
imp 2911 327
imp 3024 3025
imp 572 3026
imp 2939 404
imp 2926 3028
imp 498 3029
all 3030
imp 2966 990
imp 2953 3032
imp 317 3033
all 3034
all 3035
spec 830 114 950
spec 3036 17 3037
spec 3031 5 3038
spec 3027 1 3039
mp 317 3040 2503
mp 334 3041 950
mp 646 3042 950
mp 298 950 950
intro 3044
intro 3045
mp 300 3043 3046
intro 3047
dne 3048
mp 298 950 3049
intro 3050
+ 322 5
= 3052 1
mp 634 950 950
intro 3054
intro 3055
mp 645 950 3056
intro 3057
dne 3058
mp 311 3059 950
spec 3 1 950
= 3052 13
= 322 1
spec 49 5 950
= 322 2221
refl 66
law 3066
subst 3065 17 0 950 3067
subst 3063 477 0 3064 3068
refl 297
law 3070
subst 3062 66 0 3069 3071
subst 3053 2 1 3061 3072
subst 3053 1 114 3060 3073
mp 298 950 3074
intro 3075
mp 607 3051 3076
intro 3077
dne 3078
intro 3079
intro 3080
gen 3081
gen 3082
gen 3083
gen 3084
mp 837 3011 3085
intro 3086
mp 331 950 950
intro 3088
intro 3089
mp 333 950 3090
intro 3091
dne 3092
mp 317 3093 950
= 3052 129
imp 3095 86
imp 855 3096
imp 3097 86
= 856 363
imp 3099 86
all 3100
imp 3101 86
imp 3102 86
imp 855 3103
imp 3104 86
imp 388 3100
imp 3106 86
* 363 129
+ 3108 1
= 3109 499
imp 3110 86
imp 503 3111
imp 3112 86
imp 850 86
imp 947 3114
= 171 363
imp 3116 86
all 3117
imp 3118 86
+ 389 5
= 3120 363
imp 3121 86
imp 3119 3122
imp 3123 86
= 384 499
imp 3125 86
all 3126
imp 3127 86
+ 3108 17
= 3129 499
imp 3130 86
imp 3128 3131
imp 3132 86
= 586 499
imp 3134 86
imp 503 3135
imp 3136 86
= 129 5
imp 3138 407
imp 3139 86
imp 3137 3140
imp 3133 3141
= 362 523
imp 3143 86
all 3144
imp 3145 86
* 499 363
+ 3147 114
= 3148 523
imp 3149 86
imp 3146 3150
imp 3151 86
= 543 523
imp 3153 86
imp 527 3154
imp 3155 86
= 363 5
imp 947 86
imp 3157 3158
imp 3159 86
imp 3156 3160
imp 3152 3161
all 3162
= 384 1004
imp 3164 86
all 3165
imp 3166 86
* 523 499
+ 3168 17
= 3169 1004
imp 3170 86
imp 3167 3171
imp 3172 86
+ 1613 1
= 3174 1004
imp 3175 86
imp 1008 3176
imp 3177 86
= 499 5
imp 3179 407
imp 3180 86
imp 3178 3181
imp 3173 3182
all 3183
all 3184
= 384 1028
imp 3186 86
all 3187
imp 3188 86
* 1004 114
+ 3190 17
= 3191 1028
imp 3192 86
imp 3189 3193
imp 3194 86
= 1518 1028
imp 3196 86
imp 1032 3197
imp 3198 86
imp 3199 409
imp 3195 3200
all 3201
all 3202
all 3203
= 390 1065
imp 3205 86
imp 388 3206
imp 3207 86
= 400 1065
imp 3209 86
imp 398 3210
imp 3211 86
imp 3212 409
imp 3208 3213
all 3214
all 3215
all 3216
all 3217
spec 416 363 950
spec 3218 129 3219
spec 3204 114 3220
spec 3185 5 3221
spec 3163 1 3222
spec 3142 17 3223
mp 3124 3224 950
mp 3107 3225 950
mp 850 950 950
intro 3227
intro 3228
mp 3115 3226 3229
intro 3230
dne 3231
subst 3113 5 17 3232 950
intro 3233
mp 388 950 950
mp 3099 3235 950
intro 3236
mp 3107 3234 3237
mp 394 950 3238
intro 3239
gen 3240
mp 3101 950 3241
intro 3242
dne 3243
intro 3244
mp 3102 950 950
intro 3246
intro 3247
mp 3104 950 3248
intro 3249
dne 3250
mp 3102 3245 3251
intro 3252
mp 855 950 950
intro 3254
intro 3255
mp 3104 950 3256
intro 3257
dne 3258
mp 855 3253 3259
intro 3260
imp 567 2552
imp 572 3105
imp 3263 86
imp 3262 3264
mp 3263 950 950
intro 3266
intro 3267
mp 3265 950 3268
intro 3269
dne 3270
mp 572 3271 950
mp 3105 3261 3272
intro 3273
mp 324 950 950
intro 3275
intro 3276
mp 326 950 3277
intro 3278
dne 3279
mp 324 3274 3280
intro 3281
mp 321 950 950
intro 3283
intro 3284
mp 326 950 3285
intro 3286
dne 3287
mp 321 3282 3288
intro 3289
mp 327 3290 950
mp 3098 950 3291
intro 3292
gen 3293
mp 329 3094 3294
intro 3295
dne 3296
intro 3297
intro 3298
intro 3299
gen 3300
gen 3301
gen 3302
gen 3303
mp 831 3087 3304
intro 3305
+ 114 66
+ 0 67
= 3307 3308
imp 3309 86
all 3310
imp 3311 86
imp 3312 86
all 3313
imp 3314 86
spec 728 1 950
spec 727 5 3316
+ 129 66
= 3318 3308
imp 3319 86
all 3320
imp 3321 86
imp 3322 86
all 3323
imp 3324 86
+ 129 67
= 3307 3326
imp 3327 86
all 3328
imp 3329 86
imp 3330 86
all 3331
imp 3332 86
+ 129 150
+ 363 437
= 3334 3335
imp 3336 86
all 3337
imp 3338 86
imp 3339 86
all 3340
imp 3341 86
+ 363 150
+ 17 437
= 3343 3344
imp 3345 86
all 3346
imp 3347 86
imp 3348 86
all 3349
imp 3350 86
= 3334 3344
imp 3352 86
all 3353
imp 3354 86
imp 3355 86
all 3356
imp 3357 86
imp 3351 3358
imp 3342 3359
+ 363 399
= 3361 773
imp 3362 86
all 3363
imp 3364 86
imp 3365 86
all 3366
imp 3367 86
= 3361 764
imp 3369 86
all 3370
imp 3371 86
imp 3372 86
all 3373
imp 3374 86
imp 771 3375
imp 3368 3376
all 3377
spec 760 1 950
spec 759 5 3379
spec 3378 17 3380
spec 3360 0 3381
+ 114 67
= 3318 3383
imp 3384 86
all 3385
imp 3386 86
imp 3387 86
all 3388
imp 3389 86
= 718 3335
imp 3391 86
all 3392
imp 3393 86
imp 3394 86
all 3395
imp 3396 86
imp 3351 3397
spec 783 1 950
spec 782 17 3399
spec 3398 5 3400
= 67 363
imp 3402 86
all 3403
imp 3404 86
+ 363 542
+ 17 957
= 3406 3407
imp 3408 86
all 3409
imp 3410 86
imp 3411 86
all 3412
imp 3413 86
imp 3414 3351
imp 3405 3415
= 437 499
imp 3417 86
all 3418
imp 3419 86
+ 114 1613
+ 17 1102
= 3421 3422
imp 3423 86
all 3424
imp 3425 86
imp 3426 86
all 3427
imp 3428 86
imp 3429 771
imp 3420 3430
all 3431
spec 793 1 950
spec 792 114 3433
spec 3432 17 3434
spec 3416 5 3435
mp 807 950 950
intro 3437
intro 3438
mp 809 950 3439
intro 3440
dne 3441
mp 681 950 950
intro 3443
intro 3444
mp 806 3442 3445
intro 3446
dne 3447
mp 681 3436 3448
mp 739 3449 950
mp 3390 3401 3450
mp 3333 3382 3451
spec 796 1 950
spec 795 17 3453
mp 677 950 950
intro 3455
intro 3456
mp 809 950 3457
intro 3458
dne 3459
mp 677 3454 3460
mp 3325 3452 3461
mp 3315 3317 3462
mp 262 950 3463
mp 681 950 3448
imp 910 677
imp 801 3466
all 3467
imp 3468 86
imp 3405 3469
= 67 129
imp 3471 86
all 3472
imp 3473 86
imp 3470 86
imp 3475 86
imp 3474 3476
mp 3475 950 950
intro 3478
intro 3479
mp 3477 950 3480
intro 3481
dne 3482
mp 3468 950 950
intro 3484
intro 3485
mp 3470 3483 3486
intro 3487
dne 3488
spec 3467 1 3489
+ 363 66
= 3491 3308
imp 3492 86
all 3493
imp 3494 86
imp 3495 86
all 3496
imp 3497 86
spec 727 114 3316
= 3491 3326
imp 3500 86
all 3501
imp 3502 86
imp 3503 86
all 3504
imp 3505 86
+ 499 150
= 3507 3335
imp 3508 86
all 3509
imp 3510 86
imp 3511 86
all 3512
imp 3513 86
= 3507 3344
imp 3515 86
all 3516
imp 3517 86
imp 3518 86
all 3519
imp 3520 86
imp 3351 3521
imp 3514 3522
+ 523 399
= 3524 773
imp 3525 86
all 3526
imp 3527 86
imp 3528 86
all 3529
imp 3530 86
= 3524 764
imp 3532 86
all 3533
imp 3534 86
imp 3535 86
all 3536
imp 3537 86
imp 771 3538
imp 3531 3539
all 3540
spec 759 114 3379
spec 3541 17 3542
spec 3523 0 3543
+ 363 67
= 3318 3545
imp 3546 86
all 3547
imp 3548 86
imp 3549 86
all 3550
imp 3551 86
spec 3398 114 3400
= 2715 3422
imp 3554 86
all 3555
imp 3556 86
imp 3557 86
all 3558
imp 3559 86
imp 3560 3351
imp 1337 3561
+ 114 1517
+ 17 1107
= 3563 3564
imp 3565 86
all 3566
imp 3567 86
imp 3568 86
all 3569
imp 3570 86
imp 3571 771
imp 1341 3572
all 3573
spec 792 129 3433
spec 3574 17 3575
spec 3562 114 3576
mp 801 3577 950
+ 129 957
= 3406 3579
imp 3580 86
all 3581
imp 3582 86
imp 3583 86
all 3584
imp 3585 86
+ 499 1613
= 3587 3422
imp 3588 86
all 3589
imp 3590 86
imp 3591 86
all 3592
imp 3593 86
+ 17 1613
+ 499 1102
= 3595 3596
imp 3597 86
all 3598
imp 3599 86
imp 3600 86
all 3601
imp 3602 86
imp 3594 3603
+ 17 1517
= 3605 2736
imp 3606 86
all 3607
imp 3608 86
imp 3609 86
all 3610
imp 3611 86
imp 3571 3612
all 3613
spec 783 129 950
spec 3614 114 3615
spec 3604 17 3616
mp 3586 3617 950
mp 2712 3578 3618
mp 3552 3553 3619
mp 3506 3544 3620
mp 677 3454 950
mp 3325 3621 3622
mp 3498 3499 3623
mp 681 3490 3624
mp 801 3625 950
intro 3626
intro 3627
gen 3628
mp 812 3465 3629
intro 3630
mp 815 3464 3631
intro 3632
intro 3633
intro 3634
gen 3635
gen 3636
gen 3637
gen 3638
mp 824 3306 3639
intro 3640
+ 0 763
= 762 3642
imp 3643 86
all 3644
imp 3645 86
imp 3646 86
all 3647
imp 3648 86
+ 17 2855
= 3650 719
imp 3651 86
all 3652
imp 3653 86
spec 3647 0 950
+ 5 2848
= 3656 3308
spec 3652 1 950
= 3650 1
= 150 1
+ 0 150
= 1 3661
= 3661 1
+ 0 2221
spec 3 2221 950
= 3661 2
refl 3308
law 3667
subst 3666 67 2221 2258 3668
subst 3663 3664 2221 3665 3669
subst 3662 3308 2221 3670 3668
subst 3660 2221 3308 3671 2258
= 1 150
refl 67
law 3674
subst 3673 67 5 950 3675
subst 406 67 3308 3672 3676
+ 5 0
add0 5
law 3679
= 3650 25
refl 3656
law 3682
subst 3681 2848 0 2864 3683
subst 3659 3678 5 3680 3684
subst 3659 5 3308 3677 3685
mp 3657 3658 3686
intro 3687
mp 3654 3655 3688
intro 3689
mp 3649 950 3690
intro 3691
gen 3692
mp 247 950 3693
intro 3694
dne 3695
intro 3696
gen 3697
gen 3698
mp 797 3641 3699
intro 3700
+ 114 957
= 2704 3702
imp 3703 86
all 3704
imp 3705 86
imp 3706 86
all 3707
imp 3708 86
+ 129 1102
= 2715 3710
imp 3711 86
all 3712
imp 3713 86
imp 3714 86
all 3715
imp 3716 86
+ 499 1517
+ 363 1107
= 3718 3719
imp 3720 86
all 3721
imp 3722 86
imp 3723 86
all 3724
imp 3725 86
* 523 322
+ 363 3727
= 3728 3710
imp 3729 86
all 3730
imp 3731 86
spec 3724 66 950
* 499 66
+ 129 3734
* 499 67
+ 114 3736
= 3735 3737
spec 3730 67 950
= 3728 1
* 528 5
+ 129 3741
* 1658 17
+ 363 3743
= 3744 1
+ 363 528
= 3746 1
= 2704 1
+ 114 2073
* 1658 5
+ 129 3750
= 3751 1
* 17 499
* 1 3753
+ 3754 114
* 523 150
+ 129 3756
= 1 3757
= 3757 1
+ 114 3754
+ 1 129
= 130 3761
spec 15 114 950
spec 3762 3754 3763
= 3757 130
= 3756 1
* 499 2221
* 523 1953
= 3768 1
* 1 528
* 5 1658
= 3771 56
= 1102 1605
spec 63 499 950
spec 3773 17 3774
refl 3770
law 3776
subst 3772 528 3753 3775 3777
* 1594 17
* 5 523
* 3780 1
* 5 1102
= 3781 3782
spec 82 499 1591
spec 3783 17 3784
* 957 17
* 1613 114
= 3787 1381
spec 3773 1 3774
refl 3786
law 3790
subst 3788 957 1594 3789 3791
= 1 3787
* 1517 1
* 1004 56
= 3794 3795
all 3796
spec 83 499 950
spec 3797 1 3798
spec 1616 17 3799
subst 3793 3786 3767 3800 3791
subst 3769 3786 3779 3792 3801
subst 3769 3779 3770 3785 3802
subst 3769 3770 3754 3778 3803
= 3756 1102
refl 3736
law 3806
subst 3805 67 2221 2258 3807
subst 3766 3767 3754 3804 3808
refl 3737
law 3810
subst 3765 3736 3754 3809 3811
subst 3759 3760 3755 3764 3812
subst 3758 3737 3755 3813 3811
= 3751 130
= 3750 1
* 3753 1
* 1390 5
= 3818 1
* 17 1594
* 114 3780
= 3821 1
* 2221 499
spec 2271 499 2272
* 67 499
* 150 523
= 3826 1605
refl 3825
law 3828
subst 3827 67 2221 2258 3829
= 1 3826
spec 2283 499 2286
subst 3831 3825 3820 3832 3829
subst 3822 3825 3823 3830 3833
subst 3822 3823 3754 3824 3834
* 17 957
* 114 1613
= 3837 437
refl 3836
law 3839
subst 3838 957 1594 3789 3840
* 1390 1
* 114 1102
= 3842 3843
spec 2284 499 2285
spec 3844 1 3845
subst 3819 3836 3820 3841 3846
subst 3819 3820 3754 3835 3847
= 3750 61
refl 2073
law 3850
subst 3849 528 3753 3775 3851
subst 3816 3817 3754 3848 3852
refl 3749
law 3854
subst 3815 2073 3754 3853 3855
subst 3752 3760 3755 3764 3856
subst 3752 3755 3737 3814 3857
+ 129 61
= 2704 3859
= 1 1658
refl 528
law 3862
subst 3861 528 363 950 3863
refl 732
law 3865
subst 3860 363 528 3864 3866
subst 3748 3749 3737 3858 3867
subst 3747 732 3737 3868 950
+ 363 2221
= 3744 3870
refl 3742
law 3872
subst 3871 528 363 950 3873
subst 3745 730 3737 3869 3874
* 5 3753
+ 3876 129
= 1 3744
+ 129 3876
+ 363 1
+ 1 363
= 3880 3881
spec 15 129 950
spec 3882 3876 3883
= 3744 3880
= 3743 1
* 3753 5
* 1390 17
= 3888 1
* 17 1587
* 17 523
* 114 3891
= 3892 1
* 1380 499
= 2262 2291
all 2283
spec 83 5 950
spec 3896 17 3897
spec 3895 499 3898
* 66 499
* 322 523
= 3901 1605
refl 3900
law 3903
subst 3902 66 1380 1384 3904
= 1 3901
= 608 2212
spec 2284 5 2285
spec 3907 499 3908
subst 3906 3900 3890 3909 3904
subst 3893 3900 3894 3905 3910
subst 3893 3894 3876 3899 3911
* 17 542
* 523 17
* 114 3914
= 3915 437
spec 3773 5 3774
refl 3913
law 3918
subst 3916 542 1587 3917 3919
spec 3844 5 3845
subst 3889 3913 3890 3920 3921
subst 3889 3890 3876 3912 3922
= 3743 2221
refl 3741
law 3925
subst 3924 528 3753 3775 3926
subst 3886 3887 3876 3923 3927
subst 3885 3741 3876 3928 3873
subst 3745 3879 3877 3884 3929
subst 3878 3742 3877 3930 3873
= 3728 3880
= 3727 1
* 499 1380
* 523 930
= 3935 1
* 5 528
* 17 1658
= 3938 67
refl 3937
law 3940
subst 3939 528 3753 3775 3941
* 1587 17
* 3891 1
* 17 1102
= 3944 3945
spec 3896 499 3897
spec 3946 17 3947
* 542 17
* 3914 114
= 3950 1381
refl 3949
law 3952
subst 3951 542 1587 3917 3953
= 1 3950
* 3914 1
* 523 67
= 3956 3957
spec 3797 5 3798
spec 3958 17 3959
subst 3955 3949 3934 3960 3953
subst 3936 3949 3943 3954 3961
subst 3936 3943 3937 3948 3962
subst 3936 3937 3876 3942 3963
= 3727 1102
refl 3734
law 3966
subst 3965 66 1380 1384 3967
subst 3933 3934 3876 3964 3968
refl 3735
law 3970
subst 3932 3734 3876 3969 3971
subst 3740 3879 3877 3884 3972
subst 3740 3877 3742 3931 3973
subst 3740 3742 3737 3875 3974
mp 3738 3739 3975
intro 3976
mp 3732 3733 3977
intro 3978
mp 3726 950 3979
intro 3980
gen 3981
mp 735 950 3982
intro 3983
dne 3984
mp 3717 950 3985
intro 3986
gen 3987
mp 738 950 3988
intro 3989
dne 3990
mp 3709 950 3991
intro 3992
gen 3993
mp 787 950 3994
intro 3995
dne 3996
intro 3997
intro 3998
gen 3999
gen 4000
gen 4001
gen 4002
mp 794 3701 4003
intro 4004
spec 2710 1 950
= 764 762
spec 2698 5 950
+ 129 2066
= 1 4009
refl 762
law 4011
subst 4010 762 764 950 4012
mp 4007 4008 4013
intro 4014
mp 2700 4006 4015
intro 4016
mp 2712 950 4017
intro 4018
gen 4019
mp 767 950 4020
intro 4021
dne 4022
mp 2703 950 4023
intro 4024
gen 4025
mp 770 950 4026
intro 4027
dne 4028
intro 4029
gen 4030
gen 4031
gen 4032
mp 784 4005 4033
intro 4034
= 3406 3702
imp 4036 86
all 4037
imp 4038 86
imp 4039 86
all 4040
imp 4041 86
= 3587 3710
imp 4043 86
all 4044
imp 4045 86
imp 4046 86
all 4047
imp 4048 86
+ 523 1517
= 4050 3719
imp 4051 86
all 4052
imp 4053 86
imp 4054 86
all 4055
imp 4056 86
+ 1004 1537
+ 499 1250
= 4058 4059
imp 4060 86
all 4061
imp 4062 86
imp 4063 86
all 4064
imp 4065 86
* 1004 135
+ 523 4067
= 4068 3719
imp 4069 86
all 4070
imp 4071 86
spec 4064 137 950
* 523 137
+ 499 4074
* 523 25
+ 129 4076
= 4075 4077
spec 4070 25 950
= 4068 1
+ 499 1658
+ 4081 1613
+ 523 1204
* 1004 17
+ 4083 4084
= 4085 1
+ 363 3914
+ 4087 1613
+ 499 3190
+ 4089 4084
= 4090 1
+ 2715 3914
+ 499 4084
+ 4093 3190
= 4094 1
+ 3710 3914
+ 363 1517
+ 4097 3190
= 4098 1
+ 3891 129
+ 1605 4100
* 1004 137
+ 363 4102
= 1 4103
= 4103 1
+ 1605 3891
+ 129 4106
+ 1607 1385
+ 363 4108
= 4109 1
+ 129 3891
+ 1605 4111
+ 363 1385
+ 1607 4113
+ 1607 1
= 4114 4115
spec 3882 3891 3883
refl 4112
law 4118
subst 4116 4111 4100 4117 4119
+ 363 4115
+ 1607 3880
= 4121 4122
+ 499 8
+ 499 1
+ 5 4125
= 4124 4126
all 4127
spec 34 129 950
spec 4128 1605 4129
spec 4123 3891 4130
subst 4110 4112 4101 4120 4131
= 4103 3880
= 4102 1
* 523 42
+ 5 114
* 1004 4136
= 4137 1
+ 1102 3914
+ 1517 3190
= 4140 1
+ 1605 3914
+ 1607 3190
= 4143 4115
spec 1627 17 1628
refl 4142
law 4146
subst 4144 3914 3891 4145 4147
+ 1 3190
= 4140 4149
refl 4139
law 4151
subst 4150 1102 1605 1629 4152
subst 4141 4142 4106 4148 4153
* 1004 8
+ 1517 1107
= 4155 4156
* 1028 8
+ 1537 1250
= 4158 4159
all 4160
spec 71 523 950
spec 4161 1 4162
spec 4157 17 4163
subst 4138 4139 4106 4154 4164
= 4102 1107
+ 1 114
= 115 4167
spec 15 17 950
spec 4168 1 4169
refl 4076
law 4171
subst 4166 25 42 4170 4172
subst 4134 4135 4106 4165 4173
refl 4077
law 4175
subst 4133 4076 4106 4174 4176
subst 4105 4107 4101 4132 4177
subst 4104 4077 4101 4178 4176
+ 1605 129
+ 4180 3891
+ 1607 363
+ 4182 1385
= 4183 1
+ 4182 1
= 4185 4122
+ 1447 5
+ 4187 1
+ 1447 8
= 4188 4189
all 4190
spec 23 1605 950
spec 4191 129 4192
spec 4186 3891 4193
subst 4184 4112 4101 4120 4194
+ 4180 3914
+ 4182 3190
= 4197 4185
refl 4196
law 4199
subst 4198 3914 3891 4145 4200
= 4098 4149
= 4097 1
+ 129 1605
spec 3882 1605 3883
= 4097 3880
refl 3710
law 4207
subst 4206 1102 1605 1629 4208
subst 4203 4204 4180 4205 4209
refl 4096
law 4211
subst 4202 3710 4180 4210 4212
subst 4099 4196 4181 4201 4213
subst 4099 4181 4101 4195 4214
subst 4099 4101 4077 4179 4215
= 4094 4149
refl 4092
law 4218
subst 4217 2715 3710 950 4219
subst 4095 4096 4077 4216 4220
+ 3891 363
+ 3780 4222
= 1 4094
+ 3780 363
+ 4225 3891
* 17 1004
+ 4227 499
+ 4228 1385
= 4229 1
+ 363 3891
+ 3780 4231
+ 499 1385
+ 4227 4233
+ 4227 1
= 4234 4235
+ 1 499
= 4125 4237
spec 15 363 950
spec 4238 3891 4239
refl 4232
law 4241
subst 4236 4231 4222 4240 4242
+ 4228 1
+ 4227 4125
= 4244 4245
* 114 1028
+ 4247 5
+ 4248 1
+ 4247 8
= 4249 4250
all 4251
spec 23 3780 950
spec 4252 363 4253
spec 4246 3891 4254
subst 4230 4232 4223 4243 4255
+ 4225 3914
+ 4228 3190
= 4258 4244
refl 4257
law 4260
subst 4259 3914 3891 4145 4261
= 4093 1
+ 363 3780
spec 4238 3780 4239
= 4093 4125
spec 1627 5 1628
refl 2715
law 4268
subst 4266 1613 3780 4267 4269
subst 4263 4264 4225 4265 4270
subst 4217 2715 4225 4271 4219
subst 4095 4257 4226 4262 4272
subst 4095 4226 4223 4256 4273
subst 4224 4092 4223 4274 4219
+ 4222 3780
+ 1385 499
+ 4277 4227
= 4278 1
+ 3891 4225
+ 1385 4235
+ 1385 1
+ 4227 4282
= 4281 4283
+ 1414 8
+ 1414 1
+ 5 4286
= 4285 4287
all 4288
spec 34 3891 950
spec 4289 3780 4290
spec 4284 363 4291
+ 3891 4264
+ 499 4227
+ 1385 4294
= 4295 4282
refl 4293
law 4297
subst 4296 4264 4225 4265 4298
+ 4277 1
+ 1385 4125
= 4300 4301
+ 1414 5
+ 4303 1
= 4304 4285
all 4305
spec 23 3891 950
spec 4306 363 4307
spec 4302 3780 4308
subst 4279 4293 4280 4299 4309
subst 4279 4280 4223 4292 4310
+ 4222 1613
+ 4277 4084
= 4313 4300
refl 4312
law 4315
subst 4314 1613 3780 4267 4316
+ 1 4084
= 4090 4318
= 4089 1
= 4089 4125
refl 4087
law 4322
subst 4321 3914 3891 4145 4323
subst 4320 4231 4222 4240 4324
refl 4088
law 4326
subst 4319 4087 4222 4325 4327
subst 4091 4312 4276 4317 4328
subst 4091 4276 4223 4311 4329
subst 4091 4223 4092 4275 4330
subst 4091 4092 4077 4221 4331
= 4085 4318
refl 4082
law 4334
subst 4333 4081 4087 950 4335
subst 4086 4088 4077 4332 4336
+ 1390 499
+ 3780 4338
= 1 4085
+ 4338 3780
+ 1409 523
+ 4342 4227
= 4343 1
+ 3780 499
+ 1390 4345
+ 1409 4235
+ 1409 1
+ 4227 4348
= 4347 4349
+ 1744 8
+ 1744 1
+ 5 4352
= 4351 4353
all 4354
spec 34 1390 950
spec 4355 3780 4356
spec 4350 499 4357
+ 499 3780
+ 1390 4359
+ 523 4227
+ 1409 4361
= 4362 4348
+ 523 1
+ 1 523
= 4364 4365
spec 15 499 950
spec 4366 3780 4367
refl 4360
law 4369
subst 4363 4359 4345 4368 4370
+ 4342 1
+ 1409 4364
= 4372 4373
+ 1744 5
+ 4375 1
= 4376 4351
all 4377
spec 23 1390 950
spec 4378 499 4379
spec 4374 3780 4380
subst 4344 4360 4346 4371 4381
subst 4344 4346 4339 4358 4382
+ 4338 1613
+ 4342 4084
= 4385 4372
refl 4384
law 4387
subst 4386 1613 3780 4267 4388
= 4083 1
+ 499 1390
spec 4366 1390 4367
= 4083 4364
spec 1627 114 1628
refl 4081
law 4395
subst 4393 1658 1390 4394 4396
subst 4390 4391 4338 4392 4397
subst 4333 4081 4338 4398 4335
subst 4086 4384 4341 4389 4399
subst 4086 4341 4339 4383 4400
subst 4340 4082 4339 4401 4335
+ 3780 1390
+ 499 4403
+ 4227 1409
+ 523 4405
= 4406 1
+ 3780 4391
+ 523 1409
+ 4227 4409
= 4410 4235
refl 4408
law 4412
subst 4411 4391 4338 4392 4413
+ 523 4235
+ 4227 4364
= 4415 4416
+ 1004 8
+ 1004 1
+ 5 4419
= 4418 4420
all 4421
spec 34 499 950
spec 4422 3780 4423
spec 4417 1390 4424
subst 4407 4408 4339 4414 4425
= 4068 4364
= 4067 1
* 523 4136
+ 17 129
* 1004 4430
= 4431 1
+ 1613 1658
+ 4084 1204
= 4434 1
+ 3780 1658
+ 4227 1204
= 4437 4235
refl 4436
law 4439
subst 4438 1658 1390 4394 4440
+ 1 1204
= 4434 4442
refl 4433
law 4444
subst 4443 1613 3780 4267 4445
subst 4435 4436 4403 4441 4446
* 1004 25
+ 4084 1107
= 4448 4449
spec 4161 5 4162
spec 4450 114 4451
subst 4432 4433 4403 4447 4452
= 4067 1107
spec 3762 5 3763
refl 4074
law 4456
subst 4454 137 4136 4455 4457
subst 4428 4429 4403 4453 4458
refl 4075
law 4460
subst 4427 4074 4403 4459 4461
subst 4080 4404 4339 4426 4462
subst 4080 4339 4082 4402 4463
subst 4080 4082 4077 4337 4464
mp 4078 4079 4465
intro 4466
mp 4072 4073 4467
intro 4468
mp 4066 950 4469
intro 4470
gen 4471
mp 3713 950 4472
intro 4473
dne 4474
mp 4057 950 4475
intro 4476
gen 4477
mp 3716 950 4478
intro 4479
dne 4480
mp 4049 950 4481
intro 4482
gen 4483
mp 735 950 4484
intro 4485
dne 4486
mp 4042 950 4487
intro 4488
gen 4489
mp 738 950 4490
intro 4491
dne 4492
intro 4493
intro 4494
gen 4495
gen 4496
gen 4497
gen 4498
mp 761 4035 4499
intro 4500
+ 114 148
= 763 4502
imp 4503 86
all 4504
imp 4505 86
= 763 148
imp 4507 86
all 4508
imp 4509 86
+ 129 5
= 731 4511
imp 4512 86
all 4513
imp 4514 86
= 731 129
imp 4516 86
all 4517
imp 4518 86
imp 4515 4519
imp 956 4520
= 957 18
imp 4522 86
all 4523
imp 4524 86
= 957 17
imp 4526 86
all 4527
imp 4528 86
imp 4525 4529
imp 961 4530
all 4531
spec 716 114 950
spec 4532 17 4533
spec 4521 150 4534
= 150 150
spec 4508 5 950
refl 150
law 4538
mp 4536 4537 4539
intro 4540
mp 4510 4535 4541
= 437 718
spec 4504 1 950
= 399 1
= 1 4502
refl 718
law 4547
subst 4546 718 719 950 4548
+ 0 399
= 1 4550
= 4550 1
+ 0 1381
spec 3 1381 950
= 4550 2
refl 719
law 4556
subst 4555 437 1381 2243 4557
subst 4552 4553 1381 4554 4558
subst 4551 719 1381 4559 4557
subst 4545 1381 719 4560 2243
subst 4545 719 718 4549 4561
mp 4543 4544 4562
intro 4563
mp 4506 4542 4564
mp 788 950 4565
intro 4566
gen 4567
mp 722 950 4568
intro 4569
dne 4570
mp 441 950 4571
intro 4572
gen 4573
mp 725 950 4574
intro 4575
dne 4576
intro 4577
gen 4578
gen 4579
mp 729 4501 4580
intro 4581
+ 5 17
= 437 4583
imp 4584 86
all 4585
imp 4586 86
= 763 18
imp 4588 86
all 4589
imp 4590 86
imp 4591 946
imp 1148 4592
= 731 18
imp 4594 86
all 4595
imp 4596 86
imp 4597 956
imp 2010 4598
all 4599
spec 711 17 950
spec 4600 1 4601
spec 4593 5 4602
mp 461 4603 950
spec 2986 1 2987
subst 946 8 13 4605 950
mp 4587 4604 4606
intro 4607
intro 4608
gen 4609
gen 4610
gen 4611
mp 717 4582 4612
intro 4613
+ 114 17
= 763 4615
imp 4616 86
all 4617
+ 129 114
+ 4619 1
= 4620 129
imp 4621 86
all 4622
imp 4623 86
refl 17
law 4625
subst 633 17 0 950 4626
spec 94 129 950
subst 961 0 17 4627 4628
intro 4629
= 115 0
imp 4631 86
all 4632
imp 4633 86
spec 621 17 950
+ 114 129
+ 4636 1
+ 0 129
= 4637 4638
imp 4639 86
all 4640
imp 4641 86
+ 4511 1
+ 0 5
= 4643 4644
imp 4645 86
all 4646
imp 4647 86
= 130 0
imp 4649 86
all 4650
imp 4651 86
imp 4648 4652
+ 363 5
+ 4654 1
= 4655 18
imp 4656 86
all 4657
imp 4658 86
= 3880 17
imp 4660 86
all 4661
imp 4662 86
imp 4659 4663
all 4664
spec 168 17 950
spec 4665 0 4666
spec 4653 114 4667
= 4620 4638
imp 4669 86
all 4670
imp 4671 86
= 4637 4619
imp 4673 86
all 4674
imp 4675 86
+ 129 363
+ 4677 1
+ 363 129
= 4678 4679
imp 4680 86
all 4681
imp 4682 86
+ 4679 1
= 4684 5
imp 4685 86
all 4686
imp 4687 86
= 4678 5
imp 4689 86
all 4690
imp 4691 86
imp 4688 4692
imp 4683 4693
+ 0 114
+ 363 499
+ 4696 1
= 4697 17
imp 4698 86
all 4699
imp 4700 86
= 4697 5
imp 4702 86
all 4703
imp 4704 86
imp 110 4705
imp 4701 4706
all 4707
+ 17 114
spec 127 4709 950
spec 4708 4615 4710
spec 4694 4695 4711
= 4709 4615
= 4636 1
imp 4714 4692
spec 112 4709 950
spec 4715 4615 4716
= 1 4619
spec 3762 17 3763
refl 4615
law 4720
subst 4718 4615 4709 4719 4721
mp 4713 4717 4722
mp 4676 4712 4723
= 130 4638
imp 4725 86
all 4726
imp 4727 86
= 4684 363
imp 4729 86
all 4730
imp 4731 86
= 3880 5
imp 4733 86
all 4734
imp 4735 86
imp 4736 4688
imp 4732 4737
+ 499 363
+ 4739 1
= 4740 17
imp 4741 86
all 4742
imp 4743 86
= 4740 5
imp 4745 86
all 4746
imp 4747 86
imp 110 4748
imp 4744 4749
all 4750
spec 127 4615 950
spec 4751 114 4752
spec 4738 4695 4753
mp 4624 4754 950
= 114 4695
= 129 1
imp 4757 4736
spec 112 114 950
spec 4758 4695 4759
= 1 4638
spec 3 114 950
refl 4695
law 4763
subst 4761 4695 114 4762 4764
mp 4756 4760 4765
mp 4728 4755 4766
mp 4672 4724 4767
mp 4642 4668 4768
mp 4634 4635 4769
mp 311 4630 4770
intro 4771
= 586 129
imp 4773 86
all 4774
imp 4775 86
= 4620 585
imp 4777 86
all 4778
imp 4779 86
= 4684 528
imp 4781 86
all 4782
imp 4783 86
= 529 5
imp 4785 86
all 4786
imp 4787 86
imp 4788 4688
imp 4784 4789
spec 4751 763 4752
spec 4790 114 4791
= 4615 763
= 4619 1
imp 4794 4688
spec 112 4615 950
spec 4795 763 4796
= 1 585
refl 763
law 4799
subst 4798 763 4615 950 4800
mp 4793 4797 4801
mp 4780 4792 4802
= 2915 129
imp 4804 86
all 4805
imp 4806 86
= 586 2066
imp 4808 86
all 4809
imp 4810 86
* 499 114
= 529 4812
imp 4813 86
all 4814
imp 4815 86
+ 4812 1
= 4817 5
imp 4818 86
all 4819
imp 4820 86
imp 4821 4788
imp 4816 4822
+ 1658 1
= 4824 17
imp 4825 86
all 4826
imp 4827 86
= 4824 5
imp 4829 86
all 4830
imp 4831 86
imp 110 4832
imp 4828 4833
all 4834
spec 127 763 950
spec 4835 399 4836
spec 4823 114 4837
= 3880 363
imp 4839 86
all 4840
imp 4841 86
= 4125 499
imp 4843 86
all 4844
imp 4845 86
= 529 542
imp 4847 86
all 4848
imp 4849 86
imp 110 4850
imp 4846 4851
= 4364 523
imp 4853 86
all 4854
imp 4855 86
+ 3914 1
= 4857 1613
imp 4858 86
all 4859
imp 4860 86
imp 110 4861
imp 4856 4862
all 4863
= 4419 114
imp 4865 86
all 4866
imp 4867 86
+ 4084 1
= 4869 150
imp 4870 86
all 4871
imp 4872 86
imp 110 4873
imp 4868 4874
all 4875
all 4876
spec 159 129 950
spec 4877 129 4878
spec 4864 1 4879
spec 4852 5 4880
spec 99 129 950
mp 4842 4881 4882
imp 123 86
= 8 114
imp 4885 86
all 4886
imp 4887 86
imp 4884 4888
spec 208 5 950
spec 4889 1 4890
mp 202 4891 950
mp 206 4883 4892
mp 4811 4838 4893
= 399 114
= 2066 1
imp 4896 4821
spec 112 399 950
spec 4897 114 4898
mp 4895 4899 950
mp 4807 4894 4900
mp 4776 4803 4901
mp 4624 4772 4902
mp 970 950 4903
intro 4904
= 957 129
imp 4906 86
all 4907
imp 4908 86
spec 4907 1 950
= 2696 4619
+ 1 542
= 4912 3761
= 542 129
imp 4913 4914
+ 1 3914
= 4916 13
= 3914 5
imp 4917 4918
all 4919
spec 46 731 950
spec 4920 114 4921
spec 4915 129 4922
= 3406 1
+ 2066 731
+ 4812 542
= 4926 1
* 363 25
* 499 137
= 4929 1
= 4929 957
refl 4928
law 4932
subst 4931 25 5 950 4933
subst 4930 585 4619 950 4934
= 1 4929
* 499 115
+ 4812 957
= 4937 4938
* 523 8
+ 1613 1102
= 4940 4941
all 4942
spec 71 363 950
spec 4943 17 4944
spec 4939 1 4945
subst 4936 4928 4925 4946 4933
subst 4927 4928 4619 4935 4947
= 3406 4912
= 1 4812
refl 2066
law 4951
subst 4950 2066 129 950 4952
refl 2696
law 4954
subst 4949 129 2066 4953 4955
subst 4924 4925 4619 4948 4956
mp 4911 4923 4957
mp 967 4910 4958
intro 4959
mp 4909 950 4960
intro 4961
gen 4962
mp 109 950 4963
intro 4964
dne 4965
mp 970 950 4966
intro 4967
mp 202 4905 4968
intro 4969
dne 4970
mp 970 950 4971
intro 4972
gen 4973
mp 4618 950 4974
intro 4975
dne 4976
mp 1148 950 4977
intro 4978
gen 4979
mp 440 950 4980
intro 4981
dne 4982
intro 4983
intro 4984
gen 4985
gen 4986
gen 4987
mp 712 4614 4988
intro 4989
mp 687 950 950
intro 4991
intro 4992
mp 689 950 4993
intro 4994
dne 4995
mp 262 950 950
intro 4997
intro 4998
mp 686 4996 4999
intro 5000
dne 5001
mp 262 950 5002
mp 689 950 3457
intro 5004
dne 5005
mp 677 950 5006
imp 681 677
imp 801 5008
= 67 114
imp 5010 86
all 5011
imp 5012 86
all 5009
imp 5014 86
imp 5013 5015
imp 5016 86
imp 5017 86
imp 3474 5018
mp 5017 950 950
intro 5020
intro 5021
mp 5019 950 5022
intro 5023
dne 5024
mp 5014 950 950
intro 5026
intro 5027
mp 5016 5025 5028
intro 5029
dne 5030
spec 5009 1 5031
mp 681 5032 950
mp 677 5033 950
intro 5034
intro 5035
gen 5036
mp 693 5007 5037
intro 5038
mp 696 5003 5039
intro 5040
intro 5041
gen 5042
gen 5043
gen 5044
mp 703 4990 5045
intro 5046
+ 17 51
+ 5048 1
+ 5 51
= 5049 5050
imp 5051 86
all 5052
imp 5053 86
= 4643 18
imp 5055 86
all 5056
imp 5057 86
= 130 17
imp 5059 86
all 5060
imp 5061 86
imp 5058 5062
all 5063
spec 168 5 950
spec 5064 1 5065
spec 166 51 5066
= 171 5050
imp 5068 86
all 5069
imp 5070 86
= 5049 170
imp 5072 86
all 5073
imp 5074 86
+ 114 51
+ 5076 1
= 5077 274
imp 5078 86
all 5079
imp 5080 86
= 5077 5
imp 5082 86
all 5083
imp 5084 86
imp 2471 5085
imp 5081 5086
+ 1 51
+ 129 51
+ 5089 1
= 5090 17
imp 5091 86
all 5092
imp 5093 86
= 5090 5
imp 5095 86
all 5096
imp 5097 86
imp 110 5098
imp 5094 5099
all 5100
spec 127 5050 950
spec 5101 6 5102
spec 5087 5088 5103
= 5050 6
= 5048 1
imp 5106 5085
spec 112 5050 950
spec 5107 6 5108
+ 51 5
= 1 170
= 170 1
spec 2986 51 2987
= 1 5048
s 3678
+ 17 0
s 5116
= 5117 195
refl 5115
law 5119
subst 5118 3678 5 3680 5120
addS 5 0
law 5122
subst 5106 5115 6 5121 5123
refl 5050
law 5125
subst 5114 5050 6 5124 5126
subst 5112 5050 5110 5113 5127
refl 6
law 5129
subst 5111 6 5110 5128 5130
subst 5106 5110 6 5131 5113
mp 5105 5109 5132
mp 5075 5104 5133
= 7 5050
imp 5135 86
all 5136
imp 5137 86
= 384 170
imp 5139 86
all 5140
imp 5141 86
imp 188 2471
imp 5142 5143
= 362 17
imp 5145 86
all 5146
imp 5147 86
= 362 5
imp 5149 86
all 5150
imp 5151 86
imp 110 5152
imp 5148 5153
all 5154
spec 127 6 950
spec 5155 195 5156
spec 5144 5088 5157
mp 175 5158 950
= 195 5088
= 6 1
imp 5161 188
spec 112 195 950
spec 5162 5088 5163
= 1 5050
spec 15 1 950
spec 14 51 5166
refl 5088
law 5168
subst 5165 5088 233 5167 5169
= 5050 1
+ 1 0
s 5172
= 5115 195
add0 1
law 5175
refl 5173
law 5177
subst 5174 5172 1 5176 5178
addS 1 0
law 5180
subst 5171 5173 195 5179 5181
subst 5165 5088 195 5182 5169
subst 5161 5088 233 5167 5183
subst 5161 233 5088 5170 5184
mp 5160 5164 5185
mp 5138 5159 5186
mp 5071 5134 5187
mp 5054 5067 5188
intro 5189
gen 5190
gen 5191
mp 673 5047 5192
intro 5193
= 297 129
imp 5195 86
imp 296 5196
imp 5197 86
imp 5198 86
all 5199
imp 5200 86
imp 5201 86
all 5202
imp 5203 86
imp 237 5204
spec 309 5 950
spec 5205 1 5206
spec 2493 1 2494
spec 104 1 950
mp 104 5208 5209
subst 193 0 1 950 2499
mp 193 950 5211
intro 5212
mp 2491 5210 5213
mp 237 5207 5214
imp 646 86
all 5216
imp 5217 86
imp 2911 86
all 5219
imp 5220 86
spec 5219 1 950
imp 327 2911
imp 404 2939
all 5224
imp 990 2966
all 5226
all 5227
spec 650 114 950
spec 5228 17 5229
spec 5225 5 5230
spec 5223 1 5231
mp 301 5232 950
mp 646 5222 5233
intro 5234
mp 5221 950 5235
intro 5236
gen 5237
mp 303 950 5238
intro 5239
dne 5240
mp 5218 950 5241
intro 5242
gen 5243
mp 306 5215 5244
intro 5245
dne 5246
mp 668 950 5247
intro 5248
= 5 5
imp 193 5250
+ 56 17
= 5252 17
imp 5253 86
all 5254
imp 5255 86
imp 5256 86
imp 188 5257
imp 5258 86
imp 237 5259
imp 5260 86
imp 5251 5261
imp 5262 86
spec 666 5 950
intro 2180
mp 5251 950 5265
imp 237 2491
spec 191 0 950
spec 5267 1 5268
mp 237 5269 950
subst 1801 1 0 950 1843
mp 2490 5270 5271
intro 5272
dne 5273
intro 5274
mp 5260 5266 5275
intro 5276
mp 5263 5264 5277
intro 5278
mp 668 950 5279
intro 5280
mp 194 5249 5281
intro 5282
dne 5283
gen 5284
gen 5285
mp 670 5194 5286
intro 5287
spec 5267 17 5268
= 233 170
imp 5290 86
all 5291
imp 5292 86
imp 188 237
imp 5293 5294
imp 110 237
imp 344 5296
all 5297
spec 127 51 950
spec 5298 195 5299
spec 5295 17 5300
imp 104 272
spec 177 0 950
spec 5302 1 5303
mp 104 5304 5209
mp 272 5301 5305
mp 300 950 2507
intro 5307
dne 5308
mp 296 5306 5309
mp 317 5289 5310
mp 2484 5311 4627
intro 5312
dne 5313
intro 5314
mp 634 950 5315
mp 296 950 5309
spec 637 5 950
mp 300 950 3046
intro 5319
dne 5320
mp 298 5318 5321
intro 5322
mp 639 5317 5323
intro 5324
intro 5325
mp 643 5316 5326
intro 5327
intro 5328
gen 5329
gen 5330
gen 5331
gen 5332
mp 651 5288 5333
intro 5334
mp 94 950 2187
spec 89 1 950
mp 89 950 5337
intro 950
intro 5339
gen 5340
mp 625 5338 5341
intro 5342
mp 628 5336 5343
intro 5344
gen 5345
mp 632 5335 5346
intro 5347
spec 216 1 950
spec 215 0 5349
mp 620 5350 950
mp 104 5351 5209
intro 5352
gen 5353
mp 622 5348 5354
intro 5355
spec 439 1 950
= 129 195
imp 5358 86
all 5359
spec 200 114 950
mp 1315 5361 950
= 150 17
* 150 195
= 5364 222
* 148 195
* 114 195
= 5366 5367
= 148 114
imp 5368 5369
* 504 195
= 5371 223
= 504 5
imp 5372 5373
all 5374
spec 231 150 950
spec 5375 17 5376
spec 5370 1 5377
= 1316 437
* 148 363
= 5380 1
* 3108 17
= 5382 1
spec 1737 17 1738
subst 5383 148 925 5384 950
* 5 1328
= 1 5382
* 1996 17
= 5388 1
* 129 920
= 5390 1
* 1953 129
* 925 1
* 17 763
= 5393 5394
spec 3896 114 3897
spec 5395 129 5396
= 5380 1585
spec 2228 5 2229
refl 2275
law 5400
subst 5398 150 1953 5399 5401
= 1 5380
* 129 67
= 1316 5404
spec 2250 5 2251
spec 5405 129 5406
subst 5403 2275 2266 5407 5401
subst 5391 2275 5392 5402 5408
subst 5391 5392 5386 5397 5409
* 129 2066
= 5411 763
spec 1737 5 1738
refl 2292
law 5414
subst 5412 399 1954 5413 5415
* 1996 1
* 129 731
= 5417 5418
spec 2250 129 2251
spec 5419 5 5420
subst 5389 2292 2266 5416 5421
subst 5389 2266 5386 5410 5422
= 5382 2221
spec 1737 114 1738
refl 2210
law 5426
subst 5424 389 1328 5425 5427
subst 5383 2263 5386 5423 5428
subst 5387 2210 5386 5429 5427
subst 5381 5392 5386 5397 5402
subst 5381 5386 2210 5430 5431
subst 5381 2210 925 5385 5432
subst 5379 129 195 950 5433
mp 5365 5378 5434
mp 5363 950 5435
intro 5436
gen 5437
mp 5360 5362 5438
intro 5439
dne 5440
mp 245 5357 5441
intro 5442
mp 441 950 5443
intro 5444
gen 5445
mp 611 950 5446
intro 5447
dne 5448
intro 5449
intro 5450
gen 5451
gen 5452
gen 5453
mp 617 5356 5454
intro 5455
= 543 363
imp 5457 86
imp 527 5458
imp 5459 86
imp 5460 86
all 5461
imp 5462 86
imp 522 5463
imp 5464 86
imp 541 5465
imp 5466 86
imp 5467 86
all 5468
imp 997 86
all 5470
imp 5471 86
spec 352 114 950
spec 5472 129 5473
= 529 129
imp 5475 86
imp 527 5476
imp 5477 86
imp 5478 86
all 5479
imp 5480 86
imp 522 5481
imp 5482 86
imp 518 5483
imp 5484 86
imp 517 567
+ 1511 1
= 5487 363
imp 5488 86
imp 527 5489
imp 5490 86
imp 5491 86
all 5492
imp 5493 86
imp 522 5494
imp 5495 86
imp 5486 5496
imp 5497 86
imp 998 312
= 4857 499
imp 5500 86
imp 1008 5501
imp 5502 86
imp 5503 86
all 5504
imp 5505 86
imp 1003 5506
imp 5507 86
imp 5499 5508
imp 5509 86
imp 998 193
= 3174 363
imp 5512 86
imp 1008 5513
imp 5514 86
imp 5515 86
all 5516
imp 5517 86
imp 1003 5518
imp 5519 86
imp 5511 5520
imp 5521 86
imp 5522 3660
imp 5510 5523
imp 5498 5524
imp 1022 312
= 4869 523
imp 5527 86
imp 1032 5528
imp 5529 86
imp 5530 86
all 5531
imp 5532 86
imp 1027 5533
imp 5534 86
imp 5526 5535
imp 5536 86
= 1518 499
imp 5538 86
imp 1032 5539
imp 5540 86
imp 5541 86
all 5542
imp 5543 86
imp 1027 5544
imp 5545 86
imp 1516 5546
imp 5547 86
imp 5548 4545
imp 5537 5549
imp 1021 5550
all 5551
imp 1022 311
+ 3190 1
= 5554 523
imp 5555 86
imp 1032 5556
imp 5557 86
imp 5558 86
all 5559
imp 5560 86
imp 1027 5561
imp 5562 86
imp 5553 5563
imp 5564 86
imp 1673 555
imp 1082 5566
imp 5565 5567
all 5568
all 5569
= 957 363
imp 5571 86
all 5572
imp 5573 86
imp 1059 311
* 1028 114
+ 5576 1
= 5577 129
imp 5578 86
imp 1069 5579
imp 5580 86
imp 5581 86
all 5582
imp 5583 86
imp 1064 5584
imp 5585 86
imp 5575 5586
imp 5587 86
= 1128 1028
imp 5589 86
imp 1126 5590
imp 5591 86
imp 5592 86
all 5593
imp 5594 86
imp 1121 5595
imp 5596 86
imp 1117 5597
imp 5598 86
= 1683 129
imp 5600 86
imp 1126 5601
imp 5602 86
imp 5603 86
all 5604
imp 5605 86
imp 1121 5606
imp 5607 86
imp 1681 5608
imp 5609 86
imp 5610 555
imp 5599 5611
imp 5588 5612
all 5613
all 5614
all 5615
imp 1106 5616
imp 961 5617
= 1107 17
imp 5619 86
all 5620
imp 5621 86
= 1271 363
imp 5623 86
imp 1269 5624
imp 5625 86
imp 5626 86
all 5627
imp 5628 86
imp 1264 5629
imp 5630 86
imp 1260 5631
imp 5632 86
imp 1259 193
* 1122 5
+ 5635 1
= 5636 129
imp 5637 86
imp 1269 5638
imp 5639 86
imp 5640 86
all 5641
imp 5642 86
imp 1264 5643
imp 5644 86
imp 5634 5645
imp 5646 86
imp 5647 555
imp 5633 5648
imp 516 5649
all 5650
all 5651
all 5652
imp 5622 5653
imp 248 5654
all 5655
spec 565 363 950
spec 5656 129 5657
spec 5618 114 5658
mp 4519 5659 950
mp 5574 5660 950
spec 5570 17 5661
spec 5552 1 5662
spec 5525 5 5663
mp 516 5664 950
mp 5467 5665 950
mp 5485 5666 950
mp 245 5357 5667
intro 5668
mp 441 950 5669
intro 5670
gen 5671
mp 5469 5474 5672
intro 5673
dne 5674
intro 5675
intro 5676
gen 5677
gen 5678
intro 5679
intro 5680
gen 5681
gen 5682
gen 5683
mp 606 5456 5684
intro 5685
= 499 195
imp 5687 86
all 5688
spec 200 363 950
mp 2124 5690 950
= 322 5
* 322 195
= 5693 223
* 389 195
= 5695 222
= 389 17
imp 5696 5697
* 3108 195
= 5699 223
= 3108 5
imp 5700 5701
all 5702
spec 231 322 950
spec 5703 5 5704
spec 5698 1 5705
= 2204 67
* 389 523
= 5708 1
* 528 114
* 1658 129
= 5711 1
= 1511 1
= 1 3914
= 4857 363
imp 5715 86
imp 1008 5716
imp 5717 86
imp 5718 86
all 5719
imp 5720 86
imp 1003 5721
imp 5722 86
imp 5499 5723
imp 5724 86
= 1102 363
imp 5726 86
all 5727
imp 5728 86
imp 5548 5726
imp 1249 5730
spec 1552 129 1553
spec 5731 5 5732
imp 1379 1111
imp 1515 5734
imp 248 1254
imp 1535 5736
all 5737
spec 465 499 950
spec 5738 363 5739
spec 5735 129 5740
mp 1106 5741 950
mp 5574 5742 950
mp 5729 5733 5743
mp 5725 5744 950
refl 542
law 5746
subst 5714 542 129 5745 5747
subst 1800 542 1587 3917 5748
= 3174 499
imp 5750 86
imp 1008 5751
imp 5752 86
imp 5753 86
all 5754
imp 5755 86
imp 1003 5756
imp 5757 86
imp 5511 5758
imp 5759 86
imp 5760 5571
imp 1106 5761
= 1518 17
imp 5763 86
imp 1032 5764
imp 5765 86
imp 5766 86
all 5767
imp 5768 86
imp 1027 5769
imp 5770 86
imp 1516 5771
imp 5772 86
imp 5773 1376
imp 5622 5774
all 5775
spec 456 363 950
spec 5776 129 5777
spec 5762 114 5778
mp 5574 5779 950
mp 5498 5780 950
subst 5713 129 1587 5749 5781
= 5711 1729
imp 998 311
= 4824 499
imp 5785 86
imp 1008 5786
imp 5787 86
imp 5788 86
all 5789
imp 5790 86
imp 1003 5791
imp 5792 86
imp 5784 5793
imp 5794 86
spec 1531 17 1554
mp 1106 5796 950
mp 5795 5797 950
refl 5710
law 5799
subst 5783 528 363 5798 5800
subst 5712 504 1587 5782 5801
* 17 1906
= 1 5711
* 3753 114
* 1390 129
= 5806 1
* 17 4812
* 523 129
* 114 5809
= 5810 437
spec 3773 114 3774
refl 5808
law 5813
subst 5811 4812 1906 5812 5814
spec 3844 114 3845
subst 5807 5808 5803 5815 5816
subst 5783 528 3753 3775 5800
subst 5712 5805 5803 5817 5818
subst 5804 5710 5803 5819 5800
* 930 499
spec 2299 499 2300
= 5708 1605
* 322 499
refl 5824
law 5825
subst 5823 322 930 2230 5826
subst 5709 5821 5803 5822 5827
subst 5709 5803 5710 5820 5828
subst 5709 5710 1587 5802 5829
subst 5707 499 195 950 5830
mp 5694 5706 5831
mp 5692 950 5832
intro 5833
gen 5834
mp 5689 5691 5835
intro 5836
dne 5837
mp 555 950 5838
intro 5839
= 2855 1
= 478 129
imp 5842 86
imp 476 5843
imp 5844 86
imp 5845 86
all 5846
imp 5847 86
imp 472 5848
imp 5849 86
imp 468 5850
imp 5851 86
= 478 363
imp 5853 86
imp 476 5854
imp 5855 86
imp 5856 86
all 5857
imp 5858 86
imp 472 5859
imp 5860 86
imp 468 5861
imp 5862 86
imp 5863 193
spec 491 114 950
spec 5864 1 5865
= 1828 363
imp 5867 86
imp 357 5868
imp 5869 86
imp 5870 86
all 5871
imp 5872 86
imp 237 5873
imp 5874 86
imp 1827 5875
imp 5876 86
subst 5877 363 0 950 950
mp 5852 5866 5878
subst 1801 1 0 5879 1843
subst 5841 0 1 5880 2864
= 322 437
imp 467 312
* 0 17
+ 5884 1
= 5885 363
imp 5886 86
imp 476 5887
imp 5888 86
imp 5889 86
all 5890
imp 5891 86
imp 472 5892
imp 5893 86
imp 5883 5894
imp 5895 86
imp 1812 193
spec 491 129 950
spec 5897 5 5898
imp 193 311
+ 1953 1
= 5901 499
imp 5902 86
imp 357 5903
imp 5904 86
imp 5905 86
all 5906
imp 5907 86
imp 237 5908
imp 5909 86
imp 5900 5910
imp 5911 86
subst 5912 363 0 950 950
mp 5896 5899 5913
subst 5882 5 0 5914 3067
subst 3063 2848 1 5881 5915
mp 555 950 5916
intro 5917
mp 2124 5840 5918
intro 5919
dne 5920
intro 5921
intro 5922
intro 5923
gen 5924
gen 5925
gen 5926
intro 5927
intro 5928
gen 5929
gen 5930
gen 5931
mp 566 5686 5932
intro 5933
mp 468 950 950
intro 5935
intro 5936
mp 488 950 5937
intro 5938
dne 5939
mp 467 5940 2499
intro 5941
gen 5942
gen 5943
mp 492 5934 5944
intro 5945
= 2248 17
spec 968 56 950
* 363 66
= 5949 1
* 2066 5
= 5951 1
= 5951 61
refl 2116
law 5954
subst 5953 399 114 950 5955
subst 5952 437 17 950 5956
= 1 5951
* 363 67
= 2067 5959
spec 1754 5 1755
spec 5960 1 5961
subst 5958 2116 2248 5962 5955
subst 5950 2116 17 5957 5963
mp 5947 5948 5964
intro 5965
mp 970 950 5966
intro 5967
gen 5968
mp 440 950 5969
intro 5970
dne 5971
mp 1148 950 5972
intro 5973
gen 5974
mp 440 950 5975
intro 5976
dne 5977
intro 5978
intro 5979
gen 5980
gen 5981
gen 5982
mp 466 5946 5983
intro 5984
= 148 1
= 148 763
= 400 114
imp 5988 86
imp 398 5989
imp 5990 86
imp 5991 86
all 5992
imp 5993 86
imp 572 5994
imp 5995 86
imp 1083 5996
imp 5997 86
imp 503 4774
imp 5999 86
imp 6000 86
all 6001
imp 6002 86
imp 498 6003
imp 6004 86
imp 584 6005
imp 6006 86
imp 6007 406
imp 516 6008
imp 5467 106
imp 540 6010
all 6011
= 323 499
imp 6013 86
imp 321 6014
imp 6015 86
imp 6016 86
all 6017
imp 6018 86
imp 317 6019
imp 6020 86
imp 313 6021
imp 6022 86
= 419 499
imp 6024 86
imp 321 6025
imp 6026 86
imp 6027 86
all 6028
imp 6029 86
imp 317 6030
imp 6031 86
imp 418 6032
imp 6033 86
imp 6034 106
imp 6023 6035
all 6036
all 6037
spec 435 17 950
spec 6038 114 6039
spec 6012 5 6040
spec 6009 1 6041
mp 583 6042 950
+ 437 0
= 6044 17
imp 6045 86
imp 572 6046
imp 6047 86
imp 503 4805
imp 6049 86
imp 6050 86
all 6051
imp 6052 86
imp 498 6053
imp 6054 86
imp 2914 6055
imp 6056 86
imp 5991 6057
imp 6000 540
all 6059
imp 2825 6023
all 6061
all 6062
spec 338 17 950
spec 6063 114 6064
spec 6060 1 6065
spec 6058 0 6066
= 0 114
imp 6068 86
= 2 129
imp 6070 86
all 6071
imp 6072 86
spec 2493 114 2494
spec 104 114 950
mp 6073 6074 6075
subst 193 0 114 950 2499
mp 567 950 6077
intro 6078
mp 6069 6076 6079
mp 572 950 6080
+ 399 0
= 6082 1
subst 2132 437 1381 2243 2134
+ 1381 0
add0 1381
law 6086
= 6082 5172
refl 6044
law 6089
subst 6088 437 1381 2243 6090
subst 6083 6085 1381 6087 6091
subst 6083 1381 437 6084 6092
subst 6083 437 17 950 6093
mp 6045 6081 6094
intro 6095
mp 6048 6067 6096
mp 5998 6043 6097
subst 5987 5 1 6098 4539
subst 5986 437 17 950 6099
mp 5363 950 6100
intro 6101
= 5884 1
= 477 1
= 477 61
refl 114
law 6106
subst 2782 114 0 950 6107
refl 48
law 6109
subst 6105 0 114 6108 6110
subst 6104 437 17 950 6111
= 1 477
spec 49 1 950
subst 6113 48 0 6114 6110
subst 6103 0 48 6115 3064
subst 6103 48 17 6112 6116
= 148 2221
subst 6118 114 0 950 4539
subst 5986 477 17 6117 6119
mp 5363 950 6120
intro 6121
mp 1315 6102 6122
intro 6123
dne 6124
mp 5363 950 6125
intro 6126
gen 6127
mp 440 950 6128
intro 6129
dne 6130
intro 6131
intro 6132
gen 6133
gen 6134
gen 6135
mp 457 5985 6136
intro 6137
mp 317 3093 2503
mp 2895 950 950
intro 6140
intro 6141
mp 2897 950 6142
intro 6143
dne 6144
mp 572 6145 6080
= 114 17
imp 6147 189
= 505 499
imp 6149 86
imp 503 6150
imp 6151 86
= 129 114
imp 6153 407
imp 6154 86
imp 6152 6155
imp 3133 6156
spec 3163 17 3222
spec 6157 1 6158
mp 3124 6159 950
mp 2891 6160 950
mp 6147 950 950
intro 6162
intro 6163
mp 6148 6161 6164
intro 6165
dne 6166
intro 6167
mp 2888 950 950
intro 6169
intro 6170
mp 2890 950 6171
intro 6172
dne 6173
mp 2888 6168 6174
intro 6175
mp 398 950 950
intro 6177
intro 6178
mp 2890 950 6179
intro 6180
dne 6181
mp 398 6176 6182
intro 6183
mp 2891 6184 950
mp 6147 950 6185
intro 6186
gen 6187
mp 2893 6146 6188
intro 6189
dne 6190
intro 6191
mp 324 6192 3280
intro 6193
mp 321 6194 3288
intro 6195
mp 327 6196 950
mp 37 950 6197
intro 6198
gen 6199
mp 329 6139 6200
intro 6201
dne 6202
mp 106 950 6203
intro 6204
mp 418 950 950
intro 6206
intro 6207
mp 429 950 6208
intro 6209
dne 6210
mp 311 6211 950
subst 1801 1 0 6212 1843
mp 313 950 950
intro 6214
intro 6215
mp 333 950 6216
intro 6217
dne 6218
mp 311 6219 950
subst 406 0 1 6213 6220
mp 106 950 6221
intro 6222
mp 607 6205 6223
intro 6224
dne 6225
intro 6226
intro 6227
gen 6228
gen 6229
gen 6230
gen 6231
mp 436 6138 6232
intro 6233
= 363 195
imp 6235 86
all 6236
spec 267 129 950
= 233 274
imp 6239 86
all 6240
imp 6241 86
= 233 361
imp 6243 86
all 6244
imp 6245 86
imp 5152 237
imp 6246 6247
spec 5298 170 5299
spec 6248 129 6249
spec 5302 17 5303
mp 2489 6251 2496
mp 6242 6250 6252
intro 3235
intro 6254
mp 393 950 6255
intro 6256
dne 6257
mp 388 6253 6258
mp 498 6238 6259
= 129 17
imp 405 86
imp 6261 6262
imp 6263 86
= 362 6
imp 6265 86
all 6266
imp 6267 86
* 195 129
+ 6269 114
= 6270 499
imp 6271 86
imp 6268 6272
imp 6273 86
* 195 17
+ 6275 5
= 6276 499
imp 6277 86
imp 175 6278
imp 6279 86
= 115 363
imp 6281 86
all 6282
imp 6283 86
= 3880 114
imp 6285 86
all 6286
imp 6287 86
= 4125 5
imp 6289 86
all 6290
imp 6291 86
= 8 499
imp 6293 86
all 6294
imp 6295 86
imp 6296 1800
imp 6292 6297
spec 216 129 950
spec 6298 17 6299
* 6 114
+ 6301 17
= 6302 523
+ 55 129
= 6304 523
imp 6305 2434
imp 6303 6306
imp 5142 6307
= 362 274
imp 6309 86
all 6310
imp 6311 86
* 170 5
+ 6313 114
= 6314 1004
* 170 1
+ 6316 363
= 6317 1004
imp 6318 206
imp 6315 6319
imp 6312 6320
all 6321
+ 364 1
= 6323 361
imp 6324 86
all 6325
imp 6326 86
* 274 5
+ 6328 129
= 6329 1028
+ 279 17
= 6331 1028
imp 6332 206
imp 6330 6333
imp 6327 6334
all 6335
all 6336
= 370 1065
= 373 1065
imp 6339 206
imp 6338 6340
imp 368 6341
all 6342
all 6343
all 6344
= 370 1122
= 373 1122
imp 6347 206
imp 6346 6348
imp 368 6349
all 6350
all 6351
all 6352
all 6353
spec 382 499 950
spec 6354 1 6355
spec 6345 5 6356
spec 6337 114 6357
spec 6322 17 6358
spec 6308 129 6359
mp 175 6360 950
mp 6277 6361 950
mp 6271 6362 950
mp 6288 6300 6363
= 6323 170
imp 6365 86
all 6366
imp 6367 86
* 6 363
+ 6369 129
= 6370 523
+ 55 17
= 6372 523
imp 6373 6296
imp 6371 6374
imp 6368 6375
s 499
+ 6377 1
= 6378 274
imp 6379 86
all 6380
imp 6381 86
+ 6313 363
= 6383 1004
+ 6316 114
= 6385 1004
imp 6386 206
imp 6384 6387
imp 6382 6388
all 6389
s 523
+ 6391 1
= 6392 361
imp 6393 86
all 6394
imp 6395 86
+ 6328 499
= 6397 1028
imp 6398 6333
imp 6396 6399
all 6400
all 6401
spec 6345 114 6356
spec 6402 5 6403
spec 6390 129 6404
spec 6376 17 6405
mp 6268 6406 950
mp 6271 6407 950
mp 6277 6408 950
mp 6284 6364 6409
mp 6261 950 6410
+ 6269 5
= 6270 6412
= 3761 42
imp 6414 6261
= 3881 13
imp 6416 3157
all 6417
spec 46 114 950
spec 6418 5 6419
spec 6415 6269 6420
= 6370 1
= 523 1
= 6302 6372
refl 129
law 6425
subst 2927 129 17 6410 6426
refl 6276
law 6428
subst 6424 17 129 6427 6429
= 1 6302
subst 6431 6276 499 950 6429
subst 6423 6276 6412 6430 6432
subst 6422 499 6412 6433 950
mp 6413 6421 6434
mp 405 6411 6435
intro 6436
intro 6437
mp 6277 950 950
intro 6439
intro 6440
mp 6279 950 6441
intro 6442
dne 6443
mp 6277 6438 6444
intro 6445
mp 175 950 950
intro 6447
intro 6448
mp 6279 950 6449
intro 6450
dne 6451
mp 175 6446 6452
intro 6453
+ 1381 17
= 6455 523
imp 6456 86
imp 2471 6457
imp 6458 86
subst 6459 363 195 950 950
mp 6280 6454 6460
intro 6461
mp 6271 950 950
intro 6463
intro 6464
mp 6273 950 6465
intro 6466
dne 6467
mp 6271 6462 6468
intro 6469
mp 6268 950 950
intro 6471
intro 6472
mp 6273 950 6473
intro 6474
dne 6475
mp 6268 6470 6476
intro 6477
= 6323 5
imp 6479 86
all 6480
imp 6481 86
+ 1585 129
= 6483 523
imp 6484 86
imp 6482 6485
imp 6486 86
subst 6487 363 195 950 950
mp 6274 6478 6488
mp 6264 950 6489
intro 6490
gen 6491
mp 6237 6260 6492
intro 6493
dne 6494
intro 6495
intro 6496
gen 6497
gen 6498
gen 6499
gen 6500
gen 6501
gen 6502
mp 417 6234 6503
intro 6504
* 364 17
+ 6506 129
s 6507
+ 6508 1
= 6509 6507
imp 6510 86
all 6511
imp 6512 86
spec 183 370 950
* 364 5
+ 6515 114
+ 6516 1
= 6517 6507
imp 6518 86
all 6519
imp 6520 86
= 6509 6516
imp 6522 86
all 6523
imp 6524 86
* 6377 114
+ 6526 363
s 6527
+ 6528 1
* 6377 17
+ 6530 129
= 6529 6531
imp 6532 86
all 6533
imp 6534 86
+ 6531 1
= 6536 5
imp 6537 86
all 6538
imp 6539 86
= 6529 5
imp 6541 86
all 6542
imp 6543 86
imp 6540 6544
imp 6535 6545
* 6391 129
+ 6547 499
s 6548
+ 6549 1
= 6550 17
imp 6551 86
all 6552
imp 6553 86
= 6550 5
imp 6555 86
all 6556
imp 6557 86
imp 110 6558
imp 6554 6559
all 6560
s 370
spec 127 6562 950
spec 6561 373 6563
spec 6546 370 6564
+ 6506 364
+ 6566 1
= 6567 6516
imp 6568 86
all 6569
imp 6570 86
= 6509 6566
imp 6572 86
all 6573
imp 6574 86
+ 6526 6377
= 6529 6576
imp 6577 86
all 6578
imp 6579 86
+ 6576 1
= 6581 5
imp 6582 86
all 6583
imp 6584 86
imp 6585 6544
imp 6580 6586
+ 369 361
spec 6561 6588 6563
spec 6587 373 6589
+ 6506 361
+ 6591 1
= 6592 6566
imp 6593 86
all 6594
imp 6595 86
= 6509 6591
imp 6597 86
all 6598
imp 6599 86
+ 6526 364
= 6529 6601
imp 6602 86
all 6603
imp 6604 86
+ 6601 1
= 6606 5
imp 6607 86
all 6608
imp 6609 86
imp 6610 6544
imp 6605 6611
+ 369 274
spec 6561 6613 6563
spec 6612 6588 6614
= 6562 6613
= 6508 1
imp 6617 6544
spec 112 6562 950
spec 6618 6613 6619
= 1 6591
addS 369 114
law 6622
refl 6613
law 6624
subst 6621 6613 6562 6623 6625
mp 6616 6620 6626
mp 6600 6615 6627
+ 6506 1
= 6629 6506
imp 6630 86
all 6631
imp 6632 86
+ 6526 1
= 6634 6526
imp 6635 86
all 6636
imp 6637 86
+ 6526 5
= 6606 6639
imp 6640 86
all 6641
imp 6642 86
imp 6482 6643
imp 6638 6644
+ 6547 1
= 6646 6547
imp 6647 86
all 6648
imp 6649 86
+ 6547 17
+ 6651 1
+ 6547 5
= 6652 6653
imp 6654 86
all 6655
imp 6656 86
imp 110 6657
imp 6650 6658
all 6659
s 1004
* 6661 363
+ 6662 1
= 6663 114
imp 6664 86
all 6665
imp 6666 86
+ 6662 17
+ 6668 1
= 6669 137
imp 6670 86
all 6671
imp 6672 86
imp 110 6673
imp 6667 6674
all 6675
all 6676
spec 146 369 950
spec 6677 369 6678
spec 6660 274 6679
spec 6645 361 6680
spec 99 369 950
mp 6633 6681 6682
mp 368 6683 950
mp 6596 6628 6684
mp 6575 6590 6685
+ 6515 1
= 6687 6516
imp 6688 86
all 6689
imp 6690 86
= 6567 6515
imp 6692 86
all 6693
imp 6694 86
= 6581 6530
imp 6696 86
all 6697
imp 6698 86
+ 6530 1
= 6700 5
imp 6701 86
all 6702
imp 6703 86
imp 6704 6585
imp 6699 6705
+ 6547 6391
+ 6707 1
= 6708 17
imp 6709 86
all 6710
imp 6711 86
= 6708 5
imp 6713 86
all 6714
imp 6715 86
imp 110 6716
imp 6712 6717
all 6718
spec 127 6588 950
spec 6719 372 6720
spec 6706 373 6721
* 364 170
+ 6723 1
= 6724 6515
imp 6725 86
all 6726
imp 6727 86
= 6567 6723
imp 6729 86
all 6730
imp 6731 86
* 6377 274
= 6581 6733
imp 6734 86
all 6735
imp 6736 86
+ 6733 1
= 6738 5
imp 6739 86
all 6740
imp 6741 86
imp 6742 6585
imp 6737 6743
* 361 6
spec 6719 6745 6720
spec 6744 372 6746
= 6588 6745
= 6566 1
imp 6749 6585
spec 112 6588 950
spec 6750 6745 6751
= 1 6723
mulS 361 5
law 6754
refl 6745
law 6756
subst 6753 6745 6588 6755 6757
mp 6748 6752 6758
mp 6732 6747 6759
= 6323 364
imp 6761 86
all 6762
imp 6763 86
= 6378 6377
imp 6765 86
all 6766
imp 6767 86
* 6377 5
= 6738 6769
imp 6770 86
all 6771
imp 6772 86
imp 2471 6773
imp 6768 6774
= 6392 6391
imp 6776 86
all 6777
imp 6778 86
* 6391 17
+ 6780 1
* 6391 5
= 6781 6782
imp 6783 86
all 6784
imp 6785 86
imp 110 6786
imp 6779 6787
all 6788
+ 6661 1
= 6790 114
imp 6791 86
all 6792
imp 6793 86
* 6661 17
+ 6795 1
= 6796 150
imp 6797 86
all 6798
imp 6799 86
imp 110 6800
imp 6794 6801
all 6802
all 6803
spec 159 361 950
spec 6804 361 6805
spec 6789 6 6806
spec 6775 1 6807
spec 99 361 950
mp 6764 6808 6809
mp 188 6810 950
mp 6728 6760 6811
mp 6695 6722 6812
= 373 373
spec 6689 17 950
refl 373
law 6816
mp 6814 6815 6817
intro 6818
mp 6691 6813 6819
mp 6571 6686 6820
mp 6525 6565 6821
= 373 370
= 6516 1
imp 6824 6540
spec 112 373 950
spec 6825 370 6826
= 1 6507
refl 370
law 6829
subst 6828 370 363 950 6830
subst 6824 363 370 6831 950
mp 6823 6827 6832
mp 6521 6822 6833
mp 6513 6514 6834
intro 6835
imp 206 86
spec 359 1 950
spec 358 5 6838
mp 6837 6839 950
mp 188 6836 6840
intro 6841
dne 6842
intro 6843
intro 6844
intro 6845
gen 6846
gen 6847
gen 6848
gen 6849
gen 6850
gen 6851
mp 383 6505 6852
intro 6853
imp 1801 86
spec 212 1 950
spec 211 5 6856
mp 206 6857 4892
imp 406 123
spec 112 5 950
spec 6859 1 6860
subst 1801 1 5 950 1843
mp 106 6861 6862
mp 110 950 6863
intro 6864
mp 6855 6858 6865
intro 6866
gen 6867
gen 6868
mp 360 6854 6869
intro 6870
imp 2821 86
imp 404 86
all 6873
imp 6874 86
imp 572 6875
imp 6876 86
imp 1083 6877
imp 6878 86
imp 6879 86
all 6880
imp 6881 86
spec 6880 5 950
imp 327 3024
imp 404 2926
all 6885
imp 990 2953
all 6887
all 6888
spec 338 114 950
spec 6889 17 6890
spec 6886 5 6891
spec 6884 1 6892
mp 301 6893 950
mp 334 6883 6894
intro 6895
mp 6882 950 6896
intro 6897
gen 6898
mp 303 950 6899
intro 6900
dne 6901
mp 6872 950 6902
intro 6903
gen 6904
mp 306 5215 6905
intro 6906
dne 6907
mp 351 950 6908
intro 6909
imp 193 467
* 5 0
+ 6912 1
= 6913 17
imp 6914 86
imp 357 6915
imp 6916 86
imp 6917 86
all 6918
imp 6919 86
imp 237 6920
imp 6921 86
imp 6911 6922
imp 6923 86
spec 349 0 950
intro 2499
mp 6911 950 6926
mp 6921 6927 5275
intro 6928
mp 6924 6925 6929
intro 6930
mp 351 950 6931
intro 6932
mp 194 6910 6933
intro 6934
dne 6935
gen 6936
gen 6937
mp 353 6871 6938
intro 6939
mp 313 950 5315
spec 328 1 950
mp 301 6942 950
intro 6943
intro 6944
mp 331 6941 6945
intro 6946
intro 6947
gen 6948
gen 6949
gen 6950
gen 6951
mp 339 6940 6952
intro 6953
spec 267 1 950
mp 237 6955 950
imp 426 86
all 6957
imp 6958 86
imp 2828 86
all 6960
imp 6961 86
subst 652 5 195 950 2180
= 7 170
imp 6964 86
all 6965
imp 6966 86
+ 6316 5
= 6968 129
imp 6969 86
all 6970
imp 6971 86
imp 6972 86
imp 6967 6973
imp 6974 86
imp 6975 86
all 6976
spec 291 1 950
spec 290 17 6978
+ 6328 1
= 6980 363
imp 6981 86
imp 2451 6982
imp 6983 86
imp 6984 86
all 6985
imp 6986 86
imp 6987 86
all 6988
imp 6989 86
= 7 364
imp 6991 86
all 6992
imp 6993 86
+ 369 1
= 6995 499
imp 6996 86
imp 6994 6997
imp 6998 86
imp 6999 86
all 7000
imp 7001 86
imp 7002 86
all 7003
imp 7004 86
spec 7003 1 950
= 171 274
imp 7007 86
all 7008
imp 7009 86
imp 7010 6970
imp 7011 86
spec 6985 5 950
mp 7010 950 950
mp 6969 7014 950
intro 7015
mp 7012 7013 7016
intro 7017
mp 6987 7006 7018
intro 7019
mp 7005 950 7020
intro 7021
gen 7022
mp 6971 950 7023
intro 7024
dne 7025
intro 7026
mp 6972 950 950
intro 7028
intro 7029
mp 6974 950 7030
intro 7031
dne 7032
mp 6972 7027 7033
intro 7034
mp 6967 950 950
intro 7036
intro 7037
mp 6974 950 7038
intro 7039
dne 7040
mp 6967 7035 7041
intro 7042
mp 6975 7043 950
mp 6990 950 7044
intro 7045
gen 7046
mp 6977 6979 7047
intro 7048
dne 7049
subst 6962 195 5 6963 7050
mp 6959 950 7051
intro 7052
gen 7053
mp 198 6956 7054
intro 7055
dne 7056
intro 7057
gen 7058
gen 7059
mp 310 6954 7060
intro 7061
= 280 170
imp 7063 86
all 7064
imp 7065 86
imp 7066 86
imp 278 7067
imp 7068 86
imp 7069 86
all 7070
imp 7071 86
imp 290 7072
all 7073
= 6968 0
imp 7075 86
all 7076
imp 7077 86
imp 7078 86
imp 6967 7079
imp 7080 86
imp 7081 86
all 7082
imp 7083 86
ind 290
+ 55 0
= 7086 0
imp 7087 86
all 7088
imp 7089 86
imp 7090 86
imp 272 7091
imp 7092 86
spec 7082 0 950
spec 272 1 950
mp 272 950 7095
* 195 0
+ 7097 0
= 7098 0
spec 7088 0 950
* 6 0
+ 7101 0
= 7102 1
mul0 195
law 7104
add0 7097
law 7106
subst 7103 7097 0 7105 7107
mp 7099 7100 7108
intro 7109
mp 7090 7096 7110
intro 7111
mp 7093 7094 7112
intro 7113
mp 7084 7085 7114
+ 372 5
= 7116 274
imp 7117 86
all 7118
imp 7119 86
imp 7120 86
imp 2451 7121
imp 7122 86
imp 7123 86
all 7124
imp 7125 86
mp 284 950 950
intro 7127
intro 7128
mp 286 950 7129
intro 7130
dne 7131
* 364 1
+ 7133 5
= 7134 361
imp 7135 86
all 7136
imp 7137 86
imp 7138 86
imp 6994 7139
imp 7140 86
imp 7141 86
all 7142
imp 7143 86
= 6 274
imp 7145 86
s 170
+ 7147 1
= 7148 361
imp 7149 86
all 7150
imp 7151 86
+ 372 170
= 7153 274
imp 7154 86
all 7155
imp 7156 86
imp 7157 86
imp 7152 7158
imp 7159 86
spec 7142 6 950
= 171 361
imp 7162 86
all 7163
imp 7164 86
imp 5112 86
s 274
+ 7167 1
= 7168 5
imp 7169 86
all 7170
imp 7171 86
imp 7166 7172
imp 2471 7173
spec 212 6 950
spec 7174 274 7175
mp 7165 7176 950
mp 7146 7177 950
mp 7152 950 7178
+ 279 6
= 7180 170
spec 7155 1 950
+ 369 170
= 7183 1
s 280
+ 369 17
s 7186
= 7187 195
refl 7185
law 7189
subst 7188 280 17 950 7190
addS 279 5
law 7192
subst 7184 7185 170 7191 7193
mp 7181 7182 7194
intro 7195
mp 7157 7179 7196
intro 7197
mp 7160 7161 7198
intro 7199
mp 7144 950 7200
intro 7201
+ 372 0
= 7203 274
imp 7204 86
all 7205
imp 7206 86
imp 7207 86
imp 6246 7208
imp 7209 86
spec 7142 0 950
spec 272 114 950
mp 6246 950 7212
* 274 195
+ 7214 0
= 7215 170
spec 7205 195 950
+ 6745 0
= 7218 1
+ 279 274
= 6588 1
+ 61 1
+ 61 170
= 7222 7223
= 1 361
subst 5111 6 274 950 5130
refl 274
law 7227
subst 7225 274 6 7226 7228
+ 55 6
refl 7230
law 7231
subst 7224 6 274 7229 7232
subst 7221 7180 170 7194 7233
mulS 274 1
law 7235
add0 7214
law 7237
subst 7219 7214 7220 7236 7238
subst 7219 7220 170 7234 7239
mp 7216 7217 7240
intro 7241
mp 7207 7213 7242
intro 7243
mp 7210 7211 7244
intro 7245
mp 7144 950 7246
intro 7247
mp 7146 7202 7248
intro 7249
dne 7250
mp 7144 950 7251
intro 7252
gen 7253
mp 283 7132 7254
intro 7255
dne 7256
intro 7257
mp 278 950 950
intro 7259
intro 7260
mp 286 950 7261
intro 7262
dne 7263
mp 278 7258 7264
mp 7126 950 7265
intro 7266
gen 7267
mp 289 950 7268
intro 7269
dne 7270
intro 7271
gen 7272
mp 7074 7115 7273
gen 7274
mp 292 7062 7275
intro 7276
gen 5305
mp 273 7277 7278
intro 7279
spec 200 1 950
mp 194 7281 5273
intro 7282
gen 7283
mp 268 7280 7284
intro 7285
imp 4888 406
imp 123 7287
spec 216 5 950
spec 7288 1 7289
imp 194 123
imp 461 7291
spec 251 5 950
spec 7292 1 7293
mp 248 7294 950
mp 194 7295 950
mp 110 7290 7296
spec 251 1 950
spec 250 5 7298
mp 262 7299 950
mp 1310 7300 950
mp 206 7297 7301
mp 106 950 7302
intro 7303
subst 106 0 5 2181 950
intro 7305
= 48 17
imp 7307 86
all 7308
imp 7309 86
spec 257 5 950
subst 677 1 0 950 950
mp 7310 7311 7312
mp 312 7306 7313
subst 1801 1 5 7314 1843
mp 106 950 7315
intro 7316
mp 194 7304 7317
intro 7318
dne 7319
mp 106 950 7320
intro 7321
subst 406 0 1 5271 950
intro 7323
spec 257 1 950
subst 262 5 0 950 950
mp 256 7325 7326
mp 193 7324 7327
mp 106 950 7328
intro 7329
mp 1310 7322 7330
intro 7331
dne 7332
intro 7333
intro 7334
gen 7335
gen 7336
mp 266 7286 7337
intro 7338
subst 6113 48 5 950 6110
subst 406 48 0 6114 7340
mp 312 950 7341
intro 7342
gen 7343
mp 255 950 7344
intro 7345
dne 7346
intro 7347
gen 7348
mp 258 7339 7349
intro 7350
all 443
imp 7352 86
= 115 150
imp 7354 86
all 7355
imp 7356 86
= 130 148
imp 7358 86
all 7359
imp 7360 86
= 149 5
imp 7362 86
all 7363
imp 7364 86
imp 7365 2461
imp 7361 7366
imp 110 4736
imp 4663 7368
all 7369
spec 127 17 950
spec 7370 67 7371
spec 7367 5 7372
= 130 399
imp 7374 86
all 7375
imp 7376 86
imp 237 7377
spec 243 17 950
spec 7378 1 7379
mp 237 7380 5214
mp 7357 7373 7381
imp 3660 7365
spec 112 67 950
spec 7383 5 7384
mp 245 7385 950
mp 7353 7382 7386
intro 7387
= 150 437
subst 7389 1 0 950 3675
subst 3660 2848 0 2864 7390
subst 406 67 0 7391 3676
mp 312 950 7392
intro 7393
mp 194 7388 7394
mp 119 950 7395
intro 7396
gen 7397
mp 247 950 7398
intro 7399
dne 7400
intro 7401
intro 7402
gen 7403
gen 7404
mp 252 7351 7405
intro 7406
* 17 51
+ 7408 1
= 7409 66
imp 7410 86
all 7411
imp 7412 86
= 25 7408
imp 7414 86
all 7415
imp 7416 86
* 114 51
= 115 7418
imp 7419 86
all 7420
imp 7421 86
+ 7418 1
= 7423 5
imp 7424 86
all 7425
imp 7426 86
imp 7427 123
imp 7422 7428
imp 110 2461
imp 5062 7430
all 7431
* 5 51
spec 127 5 950
spec 7432 7433 7434
spec 7429 56 7435
= 5 7433
spec 6859 7433 6860
= 1 7408
spec 53 5 950
refl 7433
law 7441
subst 7439 7433 5 7440 7442
mp 7437 7438 7443
mp 7417 7436 7444
= 7423 150
imp 7446 86
all 7447
imp 7448 86
imp 237 7449
imp 2332 7450
= 130 129
imp 7452 86
all 7453
imp 7454 86
= 149 399
imp 7456 86
all 7457
imp 7458 86
imp 110 7459
imp 7455 7460
all 7461
= 2915 150
imp 7463 86
all 7464
imp 7465 86
imp 110 7466
imp 6288 7467
all 7468
all 7469
spec 159 5 950
spec 7470 5 7471
spec 7462 51 7472
spec 7451 1 7473
mp 2328 7474 2354
mp 237 7475 950
mp 7413 7445 7476
intro 7477
gen 7478
gen 7479
mp 244 7407 7480
intro 7481
imp 119 86
= 223 222
= 115 129
imp 7485 86
all 7486
imp 7487 86
= 222 5367
imp 7489 2527
imp 7488 7490
= 5367 223
imp 7492 405
imp 5062 7493
all 7494
spec 228 5 950
spec 7495 17 7496
spec 7491 1 7497
imp 2461 86
imp 7499 2434
spec 208 17 950
spec 7500 5 7501
mp 7483 7502 950
mp 885 7498 7503
* 114 6
= 1 7505
refl 222
law 7507
subst 7506 222 223 950 7508
mp 7484 7504 7509
subst 652 5 17 7510 2180
mp 37 950 7511
intro 7512
= 5367 222
imp 7514 6147
imp 134 7515
* 129 195
= 7517 223
imp 7518 3138
imp 4663 7519
all 7520
spec 228 17 950
spec 7521 5 7522
spec 7516 1 7523
mp 119 7524 950
mp 224 7525 950
mp 37 950 7526
intro 7527
mp 7483 7513 7528
intro 7529
dne 7530
intro 7531
gen 7532
gen 7533
gen 7534
mp 232 7482 7535
intro 7536
* 1 6
= 7538 0
= 129 130
+ 129 0
= 1 7541
refl 2859
law 7543
subst 7542 2859 114 2861 7544
subst 7540 0 1 5271 7545
subst 4757 115 17 950 7546
intro 7547
= 7222 0
= 1828 0
imp 7550 193
spec 220 61 950
spec 7551 1 7552
+ 1380 5
= 7554 1
* 5 170
= 1 7556
mulS 1 5
law 7558
refl 7538
law 7560
subst 7557 7538 7222 7559 7561
subst 7555 7538 0 950 7562
mp 7549 7553 7563
mp 193 7548 7564
intro 7565
+ 7505 7538
+ 7505 0
= 7567 7568
+ 1 7556
= 7570 5172
= 7556 0
imp 7571 7572
* 17 274
+ 1 7574
= 7575 13
= 7574 5
imp 7576 7577
all 7578
spec 46 7538 950
spec 7579 0 7580
spec 7573 7505 7581
* 129 170
+ 7583 7556
= 7584 1
* 115 6
* 4511 170
= 7587 1
* 17 6
* 114 170
= 7590 1
+ 7583 0
= 1 7592
add0 7505
law 7594
refl 7568
law 7596
subst 7593 7568 7505 7595 7597
= 1 7583
refl 7505
law 7600
subst 7599 7505 7589 950 7601
subst 7591 7505 7568 7598 7602
* 1 170
= 7587 7604
refl 7586
law 7606
subst 7605 115 17 950 7607
subst 7588 7589 7568 7603 7608
+ 1953 114
+ 61 7610
+ 1 7611
= 1 7587
* 4167 5110
+ 5 129
+ 51 17
* 7615 7616
= 7617 1
+ 1 61
+ 7619 7610
+ 5 1380
+ 7621 1
+ 5 1828
= 7622 7623
spec 23 1 950
spec 22 61 7625
spec 7624 7610 7626
* 1 5110
* 114 5110
+ 7628 7629
* 5 7616
* 129 7616
+ 7631 7632
= 7633 1
+ 7619 7629
+ 7621 7632
= 7636 7622
= 7632 1
+ 114 1953
spec 3762 1953 3763
+ 7418 150
* 129 51
+ 7642 148
= 7643 1
+ 114 150
+ 129 148
= 7646 130
refl 7645
law 7648
subst 7647 150 1953 5399 7649
+ 1 148
= 7643 7651
spec 53 114 950
refl 7641
law 7654
subst 7652 7418 114 7653 7655
subst 7644 7645 7639 7650 7656
* 129 233
+ 7642 763
= 7658 7659
* 363 8
+ 585 731
= 7661 7662
all 7663
spec 71 114 950
spec 7664 51 7665
spec 7660 5 7666
subst 7638 7641 7639 7657 7667
subst 7638 7639 7610 7640 7668
refl 7635
law 7670
subst 7637 7629 7610 7669 7671
+ 1 7632
= 7633 7673
= 7631 1
+ 52 61
+ 7433 1380
+ 1 1380
= 7677 7678
spec 53 1 950
refl 7676
law 7681
subst 7679 52 1 7680 7682
* 5 233
+ 7433 56
= 7684 7685
spec 71 1 950
spec 70 51 7687
spec 7686 5 7688
subst 7675 7676 7619 7683 7689
refl 7630
law 7691
subst 7674 7628 7619 7690 7692
subst 7634 7635 7620 7672 7693
* 7615 1
+ 56 763
= 7695 7696
spec 77 1 950
spec 76 114 7698
spec 7697 5110 7699
subst 7618 7630 7620 7694 7700
subst 7618 7620 7612 7627 7701
* 4167 6
* 7615 170
= 7704 7695
refl 7703
law 7706
subst 7705 6 5110 5128 7707
spec 3762 1 3763
subst 7605 115 4167 7709 7607
subst 7588 7703 7614 7708 7710
subst 7588 7614 7612 7702 7711
subst 7613 7586 7612 7712 7607
+ 7610 7619
+ 925 129
+ 7715 7621
= 7716 1
+ 61 114
+ 1 7718
+ 1953 7719
+ 1380 129
+ 5 7721
+ 925 7722
= 7723 1
+ 1953 7718
+ 1 7725
+ 925 7721
+ 5 7727
= 7728 8
+ 925 1828
+ 925 1
+ 1380 7731
= 7730 7732
+ 1911 8
+ 1911 1
+ 5 7735
= 7734 7736
all 7737
spec 34 1953 950
spec 7738 61 7739
spec 7733 114 7740
refl 7726
law 7742
subst 7729 7725 7611 7741 7743
+ 925 8
+ 5 7731
= 7745 7746
spec 7738 1 7739
spec 7747 7718 7748
subst 7724 7726 7612 7744 7749
+ 114 7619
+ 1953 7751
+ 129 7621
+ 925 7753
= 7754 7731
= 7753 1
+ 114 61
+ 1 7757
+ 129 1380
+ 5 7759
= 7760 8
spec 3762 61 3763
refl 7758
law 7763
subst 7761 7757 7718 7762 7764
+ 129 8
+ 5 130
= 7766 7767
+ 363 8
+ 5 3880
= 7769 7770
all 7771
spec 34 114 950
spec 7772 1 7773
spec 7768 61 7774
subst 7756 7758 7719 7765 7775
refl 7752
law 7777
subst 7755 7751 7719 7776 7778
+ 7715 1
+ 925 130
= 7780 7781
+ 1911 5
+ 7783 1
= 7784 7734
all 7785
spec 23 1953 950
spec 7786 114 7787
spec 7782 7619 7788
subst 7717 7752 7720 7779 7789
subst 7717 7720 7612 7750 7790
+ 7610 7538
+ 7715 7556
= 7793 7780
= 7556 1
= 7556 56
subst 7796 6 5110 5128 7561
subst 7795 7628 7619 7690 7797
refl 7792
law 7799
subst 7794 7538 7619 7798 7800
= 7584 7570
= 7583 1
= 7583 763
subst 7804 6 5110 5128 7601
subst 7803 7629 7610 7669 7805
refl 7567
law 7807
subst 7802 7505 7610 7806 7808
subst 7585 7792 7714 7801 7809
subst 7585 7714 7612 7791 7810
subst 7585 7612 7586 7713 7811
subst 7585 7586 7568 7609 7812
mp 7569 7582 7813
mp 7539 7566 7814
mp 6147 950 7815
intro 7816
gen 7817
mp 118 950 7818
intro 7819
dne 7820
intro 7821
intro 7822
gen 7823
gen 7824
gen 7825
mp 229 7537 7826
intro 7827
+ 5 195
= 7829 0
= 195 0
imp 7830 7831
imp 219 7832
all 7833
= 5172 0
imp 7835 467
ind 219
mp 7836 7837 6926
= 9 0
nz 8
law 7840
s 18
= 7842 1
+ 17 6
= 1 7844
addS 5 1
law 7846
refl 7829
law 7848
subst 7845 7829 9 7847 7849
subst 7843 7829 0 950 7850
mp 7839 7841 7851
intro 7852
dne 7853
intro 7854
intro 7855
gen 7856
mp 7834 7838 7857
gen 7858
mp 221 7828 7859
intro 7860
= 171 17
imp 7862 86
all 7863
imp 7864 86
spec 183 5 950
spec 5155 1 5156
spec 2473 5 7867
imp 407 2471
imp 123 7869
spec 212 5 950
spec 7870 1 7871
mp 110 7872 950
mp 189 7873 950
mp 188 7868 7874
mp 206 7875 950
mp 7865 7866 7876
intro 7877
dne 7878
intro 7879
intro 7880
gen 7881
gen 7882
mp 217 7861 7883
intro 7884
mp 194 7281 950
= 362 114
imp 7887 86
all 7888
imp 7889 86
spec 7888 1 950
+ 361 5
= 7892 1
= 1 135
refl 137
law 7895
subst 7894 137 17 950 7896
subst 633 17 137 7897 4626
= 7892 130
+ 51 4167
+ 114 195
+ 129 6
= 1 7902
= 7902 1
+ 114 233
+ 129 5110
= 7906 1
+ 51 115
+ 51 4511
= 7909 233
refl 7908
law 7911
subst 7910 115 4167 7709 7912
+ 129 233
+ 51 130
= 7914 7915
spec 7772 51 7773
spec 7916 1 7917
subst 7907 7908 7900 7913 7918
= 7902 130
refl 7901
law 7921
subst 7920 195 233 5184 7922
subst 7904 7905 7900 7919 7923
subst 7903 7901 7900 7924 7922
+ 51 114
+ 7926 1
+ 51 129
+ 7928 5
= 7929 1
+ 7928 1
= 7931 7915
+ 5110 1
+ 51 8
= 7933 7934
all 7935
spec 23 51 950
spec 7936 114 7937
spec 7932 1 7938
subst 7930 7908 7900 7913 7939
= 7892 13
= 361 1
spec 3762 51 3763
= 1 5089
= 5089 1
s 2859
s 7541
= 7947 195
refl 7946
law 7949
subst 7948 2859 114 2861 7950
addS 114 0
law 7952
subst 7945 7946 274 7951 7953
refl 5076
law 7955
subst 7944 5076 274 7954 7956
subst 7942 5076 7926 7943 7957
refl 384
law 7959
subst 7941 274 7926 7958 7960
subst 7893 7927 7900 7940 7961
subst 7893 7900 7901 7925 7962
subst 7899 195 5 6963 7963
subst 7893 137 17 7898 7964
mp 2464 7891 7965
intro 7966
mp 7890 950 7967
intro 7968
gen 7969
mp 198 7886 7970
intro 7971
dne 7972
mp 2467 950 7973
intro 7974
= 114 115
= 1 2859
add0 17
law 7978
refl 5116
law 7980
subst 7977 5116 17 7979 7981
subst 7976 0 1 5271 7982
subst 947 25 5 950 7983
mp 37 950 7984
intro 7985
dne 7986
mp 2467 950 7987
intro 7988
mp 194 7975 7989
intro 7990
dne 7991
mp 2467 950 7992
intro 7993
gen 7994
mp 109 950 7995
intro 7996
dne 7997
intro 7998
intro 7999
gen 8000
gen 8001
mp 213 7885 8002
intro 8003
imp 188 86
= 8 170
imp 8006 86
all 8007
imp 8008 86
imp 8005 8009
all 8010
imp 208 8011
all 8012
imp 104 86
imp 8014 620
all 8015
ind 208
mp 104 950 5209
intro 8018
dne 8019
intro 8020
gen 8021
mp 8016 8017 8022
= 8 361
imp 8024 86
all 8025
imp 8026 86
spec 177 1 950
spec 176 17 8028
spec 7500 1 950
imp 2461 6268
spec 177 17 950
spec 8031 1 8032
mp 123 8033 950
subst 5152 195 5 6963 8034
mp 2467 950 8035
intro 8036
mp 4884 8030 8037
mp 4888 8029 8038
subst 8027 195 5 6963 8039
mp 2363 950 8040
intro 8041
gen 8042
mp 198 7886 8043
intro 8044
dne 8045
mp 8009 950 8046
intro 8047
= 8 274
imp 8049 86
all 8050
imp 8051 86
spec 104 6 950
subst 8052 0 1 5271 8053
mp 8009 950 8054
intro 8055
mp 194 8048 8056
intro 8057
dne 8058
intro 8059
gen 8060
intro 8061
gen 8062
mp 8013 8023 8063
mp 209 8004 8064
intro 8065
imp 7831 86
= 6 195
imp 8068 86
all 8069
imp 8070 86
imp 8067 8071
imp 200 8072
all 8073
imp 467 86
= 0 195
imp 8076 86
all 8077
imp 8078 86
imp 8075 8079
ind 200
mp 467 950 2499
intro 8082
dne 8083
intro 8084
mp 8080 8081 8085
= 195 195
spec 8069 1 950
refl 195
law 8089
mp 8087 8088 8090
intro 8091
intro 8092
intro 8093
gen 8094
mp 8074 8086 8095
mp 201 8066 8096
intro 8097
mp 188 7868 950
spec 112 1 950
spec 111 5 8100
subst 652 5 1 950 2180
mp 1801 8101 8102
mp 206 8099 8103
mp 7865 7866 8104
intro 8105
intro 8106
gen 8107
gen 8108
mp 192 8098 8109
intro 8110
nz 1
law 8112
= 7829 3678
+ 1 6
= 8115 5172
= 6 0
imp 8116 8117
+ 1 170
= 8119 13
= 170 5
imp 8120 8121
all 8122
spec 46 195 950
spec 8123 0 8124
spec 8118 5 8125
= 7844 1
+ 170 5
= 8128 1
= 1 5116
refl 3678
law 8131
subst 8130 3678 5 3680 8132
subst 8129 5 3678 8133 950
+ 51 13
= 1 8128
+ 7616 5
= 8137 1
+ 51 18
= 8139 233
refl 7934
law 8141
subst 8140 8 13 4605 8142
+ 7616 1
+ 51 25
= 8144 8145
spec 7936 5 7937
spec 8146 1 8147
subst 8138 7934 8135 8143 8148
= 8128 13
refl 7
law 8151
subst 8150 6 5110 5128 8152
subst 8129 7933 8135 8149 8153
subst 8136 7 8135 8154 8152
+ 5 233
+ 17 5110
= 8157 1
+ 17 233
= 8159 8145
+ 114 8
+ 5 115
= 8161 8162
all 8163
spec 34 5 950
spec 8164 51 8165
spec 8160 1 8166
subst 8158 7934 8135 8143 8167
= 7844 25
subst 8169 195 233 5184 7849
subst 8127 8156 8135 8168 8170
subst 8127 8135 7 8155 8171
subst 8127 7 3678 8134 8172
mp 8114 8126 8173
mp 7831 8113 8174
mp 86 950 8175
intro 8176
gen 8177
mp 181 950 8178
intro 8179
dne 8180
intro 8181
gen 8182
mp 184 8111 8183
intro 8184
spec 5140 1 950
+ 274 5
= 8187 195
= 1 137
refl 25
law 8190
subst 8189 25 5 950 8191
subst 652 5 25 8192 2180
= 8187 1
+ 51 42
s 25
s 137
= 1 8197
= 8197 1
+ 42 51
+ 4136 51
= 8201 1
+ 1 7616
= 8156 7934
spec 34 1 950
spec 33 51 8205
spec 8204 17 8206
+ 1 5048
+ 5 5076
= 8209 8
spec 4168 51 4169
refl 8208
law 8212
subst 8210 5048 7616 8211 8213
+ 4136 1
= 8215 8162
spec 22 17 7625
spec 8216 51 8217
subst 8202 8208 8203 8214 8218
subst 8202 8203 8195 8207 8219
s 42
= 1 8201
+ 42 0
s 8223
+ 4136 0
s 8225
= 8226 195
add0 42
law 8228
refl 8224
law 8230
subst 8227 8223 42 8229 8231
addS 42 0
law 8233
subst 8202 8224 8221 8232 8234
refl 8200
law 8236
subst 8222 8200 8221 8235 8237
= 8197 195
refl 8196
law 8240
subst 8239 25 42 4170 8241
subst 8199 8221 8200 8238 8242
subst 8199 8200 8195 8220 8243
subst 8198 8196 8195 8244 8241
+ 7926 5
= 8246 1
+ 51 137
= 8248 233
refl 8145
law 8250
subst 8249 25 42 4170 8251
= 7927 7908
spec 7936 17 7937
spec 8253 1 8254
subst 8247 8145 8195 8252 8255
= 8187 13
= 274 1
= 1 5076
= 5076 1
= 7946 195
refl 5117
law 8262
subst 8261 5116 17 7979 8263
addS 17 0
law 8265
subst 8260 5117 170 8264 8266
refl 5048
law 8268
subst 8259 5048 170 8267 8269
subst 8258 5048 7616 8211 8270
refl 171
law 8272
subst 8257 170 7616 8271 8273
subst 8194 8144 8195 8256 8274
subst 8194 8195 8196 8245 8275
subst 8188 25 5 8193 8276
mp 172 8186 8277
intro 8278
mp 5142 950 8279
intro 8280
gen 8281
mp 109 950 8282
intro 8283
dne 8284
intro 8285
gen 8286
gen 8287
mp 178 8185 8288
intro 8289
spec 132 1 950
+ 115 5
= 8292 18
= 4643 115
= 4511 114
imp 8294 8295
+ 363 17
+ 8297 1
= 8298 8
= 8297 5
imp 8299 8300
all 8301
spec 40 115 950
spec 8302 17 8303
spec 8296 5 8304
+ 4511 17
= 8306 1
+ 1 4136
+ 135 5
= 1 8309
= 8309 1
+ 4430 5
= 8312 1
+ 5 4167
spec 8164 1 8165
spec 32 114 8315
+ 17 4511
= 8317 25
refl 8162
law 8319
subst 8318 115 4167 7709 8320
+ 4430 1
+ 17 130
= 8322 8323
= 161 8161
all 8325
spec 23 5 950
spec 8326 114 8327
spec 8324 1 8328
subst 8313 8162 8314 8321 8329
subst 8313 8314 8308 8316 8330
= 8309 13
refl 161
law 8333
subst 8332 137 4136 4455 8334
subst 8311 8215 8308 8331 8335
subst 8310 161 8308 8336 8334
+ 4167 5
+ 7615 17
= 8339 1
+ 1 137
+ 5 135
= 8342 8
refl 8341
law 8344
subst 8343 137 4136 4455 8345
+ 7615 1
= 8347 7767
spec 22 114 7625
spec 8348 5 8349
subst 8340 8341 8308 8346 8350
= 8306 42
refl 8292
law 8353
subst 8352 115 4167 7709 8354
subst 8307 8338 8308 8351 8355
subst 8307 8308 161 8337 8356
subst 8307 161 18 950 8357
mp 8293 8305 8358
mp 116 8291 8359
intro 8360
mp 134 950 8361
intro 8362
gen 8363
mp 164 950 8364
intro 8365
dne 8366
intro 8367
gen 8368
gen 8369
gen 8370
mp 169 8290 8371
intro 8372
= 505 148
imp 8374 86
all 8375
imp 8376 86
= 5487 504
imp 8378 86
all 8379
imp 8380 86
+ 1953 763
+ 504 8382
= 8383 148
spec 8379 8382 950
+ 925 61
+ 1511 8386
= 8387 1381
+ 499 17
= 1 8389
refl 4654
law 8391
subst 8390 4654 129 950 8392
subst 2927 129 4654 8393 6426
* 8389 5
+ 925 8395
+ 1511 8396
* 8389 1
= 8397 8398
= 1 4511
refl 115
law 8401
subst 8400 115 17 950 8402
subst 633 17 115 8403 4626
= 8397 1
+ 1953 1911
+ 1585 8406
+ 61 8407
* 4654 115
* 8389 4511
= 1 8410
= 8410 1
+ 5 363
* 8413 4167
+ 17 499
* 8415 7615
= 8416 1
+ 61 1953
+ 1585 1911
+ 8418 8419
+ 1380 925
+ 1587 1921
+ 8421 8422
= 8423 1
+ 1953 8419
+ 61 8425
+ 925 8422
+ 1380 8427
= 8428 1828
+ 925 1861
+ 1587 7731
= 8430 8431
spec 7738 1585 7739
spec 8432 1911 8433
refl 8426
law 8435
subst 8429 8425 8407 8434 8436
+ 8421 1
= 8438 7732
+ 930 5
+ 8440 1
+ 930 8
= 8441 8442
all 8443
spec 23 61 950
spec 8444 1953 8445
spec 8439 8419 8446
subst 8424 8426 8408 8437 8447
* 5 4167
* 363 4167
+ 8449 8450
* 17 7615
* 499 7615
+ 8452 8453
= 8454 1
+ 8418 8450
+ 8421 8453
= 8457 8438
= 8453 1
+ 731 504
+ 542 1511
= 8461 1
+ 1585 504
+ 1587 1511
= 8464 1861
spec 1595 114 1596
refl 8463
law 8467
subst 8465 504 1911 8466 8468
+ 1 1511
= 8461 8470
refl 8460
law 8472
subst 8471 731 1585 1597 8473
subst 8462 8463 8419 8469 8474
* 499 8
+ 542 957
= 8476 8477
spec 4943 1 4944
spec 8478 114 8479
subst 8459 8460 8419 8475 8480
refl 8456
law 8482
subst 8458 8450 8419 8481 8483
+ 1 8453
= 8454 8485
= 8452 1
+ 56 1953
+ 66 925
+ 1 925
= 8489 8490
= 67 2221
spec 63 5 950
spec 8492 1 8493
refl 8488
law 8495
subst 8491 56 61 8494 8496
* 114 8
+ 150 437
= 8498 8499
all 8500
spec 71 5 950
spec 8501 1 8502
spec 69 114 8503
subst 8487 8488 8418 8497 8504
refl 8451
law 8506
subst 8486 8449 8418 8505 8507
subst 8455 8456 8420 8484 8508
* 8415 1
+ 67 957
= 8510 8511
* 137 1
+ 437 56
= 8513 8514
all 8515
spec 77 5 950
spec 8516 363 8517
spec 8512 4167 8518
subst 8417 8451 8420 8509 8519
subst 8417 8420 8408 8448 8520
* 8413 115
* 8415 4511
= 8523 8510
refl 8522
law 8525
subst 8524 115 4167 7709 8526
* 1 4511
= 8410 8528
spec 4238 5 4239
refl 8409
law 8531
subst 8529 4654 8413 8530 8532
subst 8412 8522 8414 8527 8533
subst 8412 8414 8408 8521 8534
subst 8411 8409 8408 8535 8532
+ 1585 1953
+ 61 8537
+ 1911 8538
+ 1587 925
+ 1380 8540
+ 1921 8541
= 8542 1
+ 1911 8537
+ 61 8544
+ 1921 8540
+ 1380 8546
= 8547 1828
= 8546 1
+ 1911 1953
+ 1585 8550
+ 1921 925
+ 1587 8552
= 8553 1861
+ 1921 1
+ 1 1921
= 8555 8556
spec 15 1911 950
spec 8557 1953 8558
refl 8551
law 8560
subst 8554 8550 8406 8559 8561
+ 1921 1861
+ 1587 8555
= 8563 8564
+ 1581 8
+ 1581 1
+ 5 8567
= 8566 8568
all 8569
spec 34 1911 950
spec 8570 1585 8571
spec 8565 1953 8572
subst 8549 8551 8407 8562 8573
refl 8545
law 8575
subst 8548 8544 8407 8574 8576
+ 1921 1828
+ 1380 8555
= 8578 8579
spec 8570 61 8571
spec 8580 8537 8581
subst 8543 8545 8408 8577 8582
* 4654 1
+ 1953 8584
+ 1911 8585
+ 1921 8396
= 8587 8555
= 8396 1
+ 61 1585
+ 1953 8590
+ 1380 1587
+ 925 8592
= 8593 1
+ 1953 1585
+ 61 8595
+ 925 1587
+ 1380 8597
= 8598 1828
= 7731 8490
spec 15 1953 950
spec 8600 1585 8601
refl 8596
law 8603
subst 8599 8595 8537 8602 8604
spec 7733 1585 7740
subst 8594 8596 8538 8605 8606
= 8396 7731
= 8395 1
* 8413 1
* 8415 5
= 8611 1
+ 56 731
+ 66 542
= 8614 1
+ 61 731
+ 1380 542
= 8617 1828
refl 8616
law 8619
subst 8618 731 1585 1597 8620
= 8614 4912
refl 8613
law 8623
subst 8622 56 61 8494 8624
subst 8615 8616 8590 8621 8625
spec 8512 1 8518
subst 8612 8613 8590 8626 8627
= 8395 61
refl 8584
law 8630
subst 8629 4654 8413 8530 8631
subst 8609 8610 8590 8628 8632
refl 8585
law 8634
subst 8608 8584 8590 8633 8635
subst 8589 8591 8538 8607 8636
refl 8586
law 8638
subst 8588 8585 8538 8637 8639
+ 1 8396
= 8397 8641
+ 504 8585
refl 8643
law 8644
subst 8642 504 1911 8466 8645
subst 8405 8586 8539 8640 8646
subst 8405 8539 8408 8583 8647
subst 8405 8408 8409 8536 8648
subst 8399 115 17 8404 8649
subst 8388 4654 129 8394 8650
mp 8384 8385 8651
intro 8652
mp 8381 950 8653
intro 8654
gen 8655
mp 118 950 8656
intro 8657
dne 8658
mp 8377 950 8659
intro 8660
gen 8661
mp 133 950 8662
intro 8663
dne 8664
intro 8665
intro 8666
gen 8667
gen 8668
gen 8669
gen 8670
mp 160 8373 8671
intro 8672
+ 363 114
+ 8674 1
= 8675 135
imp 8676 86
all 8677
imp 8678 86
+ 499 129
+ 8680 1
= 8681 8674
imp 8682 86
all 8683
imp 8684 86
+ 8674 8
= 8686 135
spec 8683 8 950
+ 8680 18
= 8689 4167
+ 8389 1
= 8689 8691
= 8689 1
+ 114 363
+ 5 8694
+ 1 8695
+ 4654 115
+ 8389 4511
= 1 8698
= 8698 1
+ 8413 4167
+ 8415 7615
= 8702 1
+ 1 8694
+ 5 8704
spec 32 8694 8315
+ 363 4167
+ 5 8707
+ 499 7615
+ 17 8709
= 8710 25
= 8709 1
+ 1 8674
+ 5 8680
= 8714 8
spec 4238 114 4239
refl 8713
law 8717
subst 8715 8674 8694 8716 8718
+ 523 8
+ 5 4364
= 8720 8721
all 8722
spec 34 363 950
spec 8723 1 8724
spec 4127 114 8725
subst 8712 8713 8704 8719 8726
refl 8708
law 8728
subst 8711 8707 8704 8727 8729
+ 8415 1
+ 17 4125
= 8731 8732
spec 8326 363 8327
spec 8733 4167 8734
subst 8703 8708 8705 8730 8735
subst 8703 8705 8696 8706 8736
+ 8413 115
+ 8415 4511
= 8739 8731
refl 8738
law 8741
subst 8740 115 4167 7709 8742
+ 1 4511
= 8698 8744
refl 8697
law 8746
subst 8745 4654 8413 8530 8747
subst 8700 8738 8701 8743 8748
subst 8700 8701 8696 8737 8749
subst 8699 8697 8696 8750 8747
+ 8694 13
+ 129 499
+ 8753 4583
= 8754 1
+ 1 8413
+ 114 8756
+ 5 8415
+ 129 8758
= 8759 1
+ 114 8413
+ 1 8761
+ 129 8415
+ 5 8763
= 8764 8
+ 129 25
= 8766 8323
spec 7772 5 7773
spec 8767 363 8768
refl 8762
law 8770
subst 8765 8761 8695 8769 8771
spec 7768 8413 7774
subst 8760 8762 8696 8772 8773
+ 363 13
+ 114 8775
+ 499 4583
+ 129 8777
= 8778 130
= 8777 1
+ 1 4654
+ 5 8389
= 8782 8
refl 8781
law 8784
subst 8783 4654 8413 8530 8785
spec 4127 5 8725
subst 8780 8781 8756 8786 8787
refl 8776
law 8789
subst 8779 8775 8756 8788 8790
+ 8753 1
+ 129 4125
= 8792 8793
= 4655 7769
all 8795
spec 23 114 950
spec 8796 363 8797
spec 8794 13 8798
subst 8755 8776 8757 8791 8799
subst 8755 8757 8696 8774 8800
+ 8694 8
+ 8753 18
= 8803 8792
refl 8802
law 8805
subst 8804 8 13 4605 8806
+ 1 18
= 8689 8808
refl 8686
law 8810
subst 8809 8674 8694 8716 8811
subst 8693 8802 8752 8807 8812
subst 8693 8752 8696 8801 8813
subst 8693 8696 8697 8751 8814
subst 8692 115 17 8404 8815
subst 8690 4654 129 8394 8816
mp 8687 8688 8817
intro 8818
mp 8685 950 8819
intro 8820
gen 8821
mp 118 950 8822
intro 8823
dne 8824
mp 8679 950 8825
intro 8826
gen 8827
mp 133 950 8828
intro 8829
dne 8830
intro 8831
intro 8832
gen 8833
gen 8834
gen 8835
gen 8836
mp 147 8673 8837
intro 8838
= 7766 17
spec 6286 8 950
+ 363 18
= 8842 1
= 8842 13
= 1 8297
refl 4511
law 8846
subst 8845 4511 114 950 8847
subst 2782 114 4511 8848 6107
+ 1 7615
+ 8297 5
= 1 8851
= 8851 1
+ 17 363
+ 8854 5
= 8855 1
+ 5 3761
spec 32 129 8315
+ 17 4654
= 8859 25
spec 3882 1 3883
refl 7767
law 8862
subst 8860 130 3761 8861 8863
+ 8854 1
+ 17 3880
= 8865 8866
spec 8326 129 8327
spec 8867 1 8868
subst 8856 7767 8857 8864 8869
subst 8856 8857 8850 8858 8870
= 8851 13
spec 3882 5 3883
refl 4643
law 8874
subst 8872 4511 7615 8873 8875
subst 8853 8347 8850 8871 8876
subst 8852 4643 8850 8877 8875
+ 129 13
+ 363 4583
= 8880 1
+ 5 8297
= 8882 8
refl 8744
law 8884
subst 8883 4511 7615 8873 8885
spec 4128 1 4129
spec 7771 5 8887
subst 8881 8744 8850 8886 8888
= 8842 3880
refl 7766
law 8891
subst 8890 8 13 4605 8892
subst 8843 8879 8850 8889 8893
subst 8843 8850 4643 8878 8894
subst 8844 4511 114 8849 8895
subst 8843 115 17 8404 8896
mp 8840 8841 8897
intro 8898
mp 6288 950 8899
intro 8900
gen 8901
mp 118 950 8902
intro 8903
dne 8904
mp 5062 950 8905
intro 8906
gen 8907
mp 118 950 8908
intro 8909
dne 8910
intro 8911
intro 8912
gen 8913
gen 8914
gen 8915
mp 128 8839 8916
intro 8917
= 3678 1
spec 108 0 950
= 5116 1
subst 8921 5 1 950 3680
mp 8919 8920 8922
intro 8923
intro 8924
gen 8925
gen 8926
mp 113 8918 8927
intro 8928
spec 102 1 950
mp 3 8930 3061
intro 8931
gen 8932
mp 105 8929 8933
intro 8934
= 5172 1
spec 97 0 950
mp 8936 8937 5176
intro 8938
gen 8939
mp 100 8935 8940
intro 8941
* 1 0
= 8943 0
spec 92 0 950
mul0 1
law 8946
mp 8944 8945 8947
intro 8948
gen 8949
mp 95 8942 8950
intro 8951
spec 87 51 950
mp 53 8953 7680
intro 8954
gen 8955
mp 90 8952 8956
intro 8957
* 66 195
* 17 223
= 8959 8960
imp 81 8961
all 8962
* 56 0
* 5 8943
= 8964 8965
ind 81
* 66 0
= 8968 1
= 2848 67
= 1 6912
refl 8943
law 8972
subst 8971 8943 0 8947 8973
refl 6912
law 8975
subst 8970 0 8943 8974 8976
= 1 2848
mul0 5
law 8979
subst 8978 6912 0 8980 8976
subst 2490 6912 8965 8977 8981
mul0 56
law 8983
subst 8969 0 8965 8982 8984
mp 8966 8967 8985
* 322 6
= 8987 1
+ 79 66
* 322 5
+ 8990 322
= 8991 1
+ 80 66
* 114 66
+ 8994 322
= 8995 1
+ 56 5
* 17 8997
+ 66 17
* 114 8999
= 9000 437
= 1 7589
mulS 5 1
law 9003
refl 223
law 9005
subst 9002 223 8997 9004 9006
refl 8998
law 9008
subst 9001 8997 223 9007 9009
= 1 9000
* 114 297
+ 8994 437
= 9012 9013
* 129 8
+ 399 763
= 9015 9016
all 9017
spec 71 17 950
spec 9018 56 9019
spec 9014 5 9020
subst 9011 8998 8993 9021 9009
subst 8996 8998 8960 9010 9022
+ 1 322
= 8991 9024
refl 8989
law 9026
subst 9025 79 80 950 9027
subst 8992 8993 8960 9023 9028
mulS 66 1
law 9030
subst 8988 8989 8960 9029 9031
intro 9032
gen 9033
mp 8963 8986 9034
gen 9035
gen 9036
mp 84 8958 9037
intro 9038
* 4615 5
= 9040 1
* 1 18
* 5 4615
= 9043 1
+ 2221 61
+ 1953 1380
= 9046 1
+ 67 61
+ 150 1380
= 9049 419
spec 63 1 950
spec 62 5 9051
refl 9048
law 9053
subst 9050 61 56 9052 9054
= 9046 7678
spec 62 17 9051
refl 9045
law 9058
subst 9056 2221 67 9057 9059
subst 9047 9048 74 9055 9060
* 5 115
+ 1953 56
= 9062 9063
spec 70 17 7687
spec 9064 5 9065
subst 9044 9045 74 9061 9066
* 4615 1
* 1 4615
= 9068 9069
spec 63 18 950
spec 9070 1 9071
subst 9041 9042 74 9067 9072
gen 9073
gen 9074
gen 9075
mp 78 9039 9076
intro 9077
* 17 7829
+ 66 222
= 9079 9080
imp 69 9081
all 9082
* 5 5172
+ 56 6912
= 9084 9085
ind 69
* 17 3678
= 9088 1
+ 56 0
+ 66 0
= 9091 297
refl 9090
law 9093
subst 9092 0 6912 8981 9094
= 1 9091
add0 56
law 9097
subst 9096 9090 56 9098 9094
subst 555 9090 9085 9095 9099
= 9088 67
refl 9084
law 9102
subst 9101 5172 1 5176 9103
subst 9089 56 9085 9100 9104
mp 9086 9087 9105
* 114 7844
= 9107 1
* 17 9
* 114 7842
= 9110 1
+ 65 17
* 114 18
+ 9113 114
= 9114 1
+ 68 17
+ 322 150
+ 9117 114
= 9118 1
+ 67 17
+ 66 9120
+ 150 114
+ 322 9122
= 9123 323
mulS 17 1
law 9125
subst 7506 222 9120 9126 7508
refl 9121
law 9128
subst 9124 9120 222 9127 9129
+ 9117 1
+ 322 419
= 9131 9132
+ 3120 1
+ 389 8
= 9134 9135
all 9136
spec 23 66 950
spec 9137 67 9138
spec 9133 17 9139
subst 9119 9121 9080 9130 9140
= 9114 4167
refl 9112
law 9143
subst 9142 65 68 950 9144
subst 9115 9116 9080 9141 9145
mulS 17 8
law 9147
subst 9111 9112 9080 9146 9148
= 9107 437
refl 9079
law 9151
subst 9150 7829 9 7847 9152
subst 9108 9109 9080 9149 9153
intro 9154
gen 9155
mp 9083 9106 9156
gen 9157
gen 9158
mp 72 9078 9159
intro 9160
* 195 5
= 223 9162
imp 62 9163
all 9164
= 8943 48
ind 62
= 6912 1
subst 9168 0 48 6115 8947
mp 9166 9167 9169
= 7589 1
= 8999 1
+ 61 5
* 6 17
= 1 9174
spec 59 1 950
spec 58 5 9176
refl 9162
law 9178
subst 9175 9162 9173 9177 9179
= 8999 42
refl 8997
law 9182
subst 9181 56 61 950 9183
subst 9172 9173 9162 9180 9184
subst 9171 8997 9162 9185 9004
intro 9186
gen 9187
mp 9165 9170 9188
gen 9189
mp 64 9161 9190
intro 9191
* 6 195
+ 223 195
= 9193 9194
imp 58 9195
all 9196
+ 8943 0
= 7097 9198
ind 58
= 7101 1
+ 6912 0
= 1 9202
add0 8943
law 9204
refl 9198
law 9206
subst 9203 9198 8943 9205 9207
subst 2490 8943 9198 9208 8974
subst 9201 0 9198 9209 7105
mp 9199 9200 9210
* 170 6
= 9212 1
+ 6313 170
= 9214 1
+ 57 6
+ 66 5
+ 9217 170
= 9218 1
+ 57 5
s 9220
+ 9217 17
s 9222
= 9223 1
+ 8997 1
s 9225
+ 8999 5
s 9227
= 9228 1
+ 8997 195
+ 8999 6
= 9231 8115
refl 9230
law 9233
subst 9232 8997 223 9007 9234
= 1 9231
addS 8997 1
law 9237
subst 9236 9230 9226 9238 9234
subst 9229 9230 9194 9235 9239
= 9223 195
+ 9217 1
+ 297 5
= 9242 9243
+ 3052 1
+ 323 5
= 9245 9246
all 9247
spec 29 56 950
spec 9248 1 9249
spec 9244 5 9250
refl 9221
law 9252
subst 9241 9220 9225 9251 9253
subst 9224 9226 9194 9240 9254
addS 57 5
law 9256
subst 9219 9221 9194 9255 9257
= 9214 8119
subst 9259 55 57 950 7232
subst 9215 9216 9194 9258 9260
mulS 6 1
law 9262
subst 9213 7230 9194 9261 9263
intro 9264
gen 9265
mp 9197 9211 9266
gen 9267
mp 60 9192 9268
intro 9269
= 7433 1
+ 8943 1
+ 6912 5
= 9273 1
= 9273 13
refl 9272
law 9276
subst 9275 8943 0 8947 9277
subst 9274 2 1 3061 9278
mulS 1 0
law 9280
subst 9271 9272 1 9279 9281
gen 9282
mp 54 9270 9283
intro 9284
* 0 195
= 9286 0
imp 49 9287
all 9288
* 0 0
= 9290 0
ind 49
mul0 0
law 9293
mp 9291 9292 9294
* 0 6
= 9296 1
+ 48 0
+ 477 0
= 9299 1
add0 48
law 9301
subst 9300 48 0 950 9302
mulS 0 1
law 9304
subst 9297 9298 0 9303 9305
intro 9306
gen 9307
mp 9289 9295 9308
mp 50 9285 9309
intro 9310
= 115 25
imp 9312 6147
= 130 8
imp 9314 3138
all 9315
spec 40 17 950
spec 9316 5 9317
spec 9313 1 9318
= 137 1
= 4136 1
spec 14 5 5166
subst 9321 13 8 9322 950
subst 9320 42 8 9323 4170
mp 36 9319 9324
intro 9325
gen 9326
gen 9327
gen 9328
mp 47 9311 9329
intro 9330
+ 17 195
= 9332 7829
imp 9333 37
imp 38 9334
all 9335
= 3678 5172
imp 9337 106
ind 38
subst 8921 5172 1 5176 950
subst 406 3678 1 9340 8133
intro 9341
mp 9338 9339 9342
= 8196 9
inj 25 8
law 9345
+ 114 6
= 9347 1
subst 9348 7829 9 7847 950
= 1 9347
addS 17 1
law 9351
refl 9332
law 9353
subst 9350 9332 8196 9352 9354
subst 8199 9332 9 9349 9355
mp 9344 9346 9356
mp 36 950 9357
intro 9358
intro 9359
gen 9360
mp 9336 9343 9361
gen 9362
gen 9363
mp 41 9331 9364
intro 9365
+ 114 18
= 9367 1
+ 4615 5
= 9369 1
+ 4583 1
+ 4709 1
+ 17 115
= 9372 9373
spec 8326 17 8327
spec 9374 1 9375
= 9369 13
spec 4168 5 4169
refl 19
law 9379
subst 9377 18 4583 9378 9380
subst 9370 9371 31 9376 9381
= 1 9369
+ 4615 1
+ 114 25
= 9384 9385
= 4643 7766
all 9387
spec 23 17 950
spec 9388 5 9389
spec 9386 1 9390
subst 9383 19 20 9391 9380
subst 9368 19 31 9382 9392
gen 9393
gen 9394
gen 9395
mp 35 9366 9396
intro 9397
+ 17 13
+ 137 17
= 1 9400
spec 9388 1 9389
spec 8325 5 9402
refl 26
law 9404
subst 9401 26 9399 9403 9405
= 9367 115
refl 20
law 9408
subst 9407 8 13 4605 9409
subst 9368 9399 26 9406 9410
subst 9370 20 26 9411 9391
gen 9412
gen 9413
gen 9414
mp 30 9398 9415
intro 9416
+ 18 195
+ 17 7829
= 9418 9419
imp 21 9420
all 9421
+ 8 0
+ 5 5172
= 9423 9424
ind 21
+ 18 0
= 9427 1
= 18 25
= 1 3678
refl 5172
law 9431
subst 9430 5172 1 5176 9432
refl 8
law 9434
subst 9429 1 5172 9433 9435
add0 8
law 9437
subst 9428 8 9424 9436 9438
mp 9425 9426 9439
+ 4615 6
= 9441 1
s 19
s 9369
= 9444 1
s 20
s 9367
= 9447 1
+ 17 9
+ 114 7842
= 9450 115
refl 9449
law 9452
subst 9451 9 7829 7850 9453
= 1 9450
addS 17 8
law 9456
subst 9455 9449 9446 9457 9453
subst 9448 9449 9419 9454 9458
= 9444 195
refl 9443
law 9461
subst 9460 19 20 950 9462
subst 9445 9446 9419 9459 9463
addS 18 1
law 9465
subst 9442 9443 9419 9464 9466
intro 9467
gen 9468
mp 9422 9440 9469
gen 9470
gen 9471
mp 24 9417 9472
intro 9473
+ 195 5
= 7829 9475
imp 14 9476
all 9477
= 5172 2
ind 14
= 1 4644
refl 2
law 9482
subst 9481 2 1 3061 9483
subst 8919 1 2 9484 5176
mp 9479 9480 9485
s 13
+ 6 17
= 1 9488
spec 11 1 950
spec 10 5 9490
refl 9475
law 9492
subst 9489 9475 9487 9491 9493
= 7842 195
refl 9
law 9496
subst 9495 8 13 950 9497
subst 7843 9487 9475 9494 9498
subst 8127 9 9475 9499 7847
intro 9500
gen 9501
mp 9478 9486 9502
gen 9503
mp 16 9474 9504
intro 9505
+ 6 195
s 7829
= 9507 9508
imp 10 9509
all 9510
+ 195 0
= 9512 5173
ind 10
+ 6 0
= 9515 1
subst 8068 1 5172 9433 8090
add0 195
law 9518
subst 9516 195 5173 9517 9519
mp 9513 9514 9520
+ 170 6
= 9522 1
s 7
s 8128
= 9525 1
s 9
s 7842
= 9528 195
refl 9527
law 9530
subst 9529 9 7829 7850 9531
= 9525 195
refl 9524
law 9534
subst 9533 7 9 950 9535
subst 9526 9527 9508 9532 9536
addS 6 1
law 9538
subst 9523 9524 9508 9537 9539
intro 9540
gen 9541
mp 9511 9521 9542
gen 9543
mp 12 9506 9544
intro 9545
+ 0 195
= 9547 195
imp 3 9548
all 9549
+ 0 0
= 9551 0
ind 3
add0 0
law 9554
mp 9552 9553 9555
+ 0 6
= 9557 1
s 2
s 4644
= 9560 195
refl 9559
law 9562
subst 9561 2 1 950 9563
addS 0 1
law 9565
subst 9558 9559 195 9564 9566
intro 9567
gen 9568
mp 9550 9556 9569
mp 4 9546 9570"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 9
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 9 result5
    (link Peanis.Theory.pa target part5.rest 2 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((n1 = 0) → (n3 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → ((((n1 * n3) + n8) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → ((((n0 * n4) + n8) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n8 : Nat, (((n3 * n8) = n5) → False)) → False) → (((((∀ n8 : Nat, (((n4 * n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n3 * n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((n4 * n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((n5 * n9) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n1) → False)) → False) → (((((∀ n8 : Nat, (((n6 * n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False)))) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n6) → False)) → False) → ((((n6 * n7) + n8) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n5 = n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → ((∃ n3 : Nat, ((n0 * n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) ∧ (((n1 * n3) + n8) = n2))))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n0)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ (((n0 * n4) + n8) = n2))))) → (((∃ n8 : Nat, ((n3 * n8) = n5)) ∧ ((∃ n8 : Nat, ((n4 * n8) = n5)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n3 * n9) = n8)) → ((∃ n9 : Nat, ((n4 * n9) = n8)) → (∃ n9 : Nat, ((n5 * n9) = n8))))))) → (((∃ n8 : Nat, ((n6 * n8) = n1)) ∧ ((∃ n8 : Nat, ((n6 * n8) = n0)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n0)) → (∃ n9 : Nat, ((n8 * n9) = n6))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n6)) ∧ (((n6 * n7) + n8) = n2))))) → (n5 = n7)))))))))))))))) :=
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
