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
z
s 1
s 2
+ 0 3
= 4 1
v n0
= 6 1
imp 5 7
+ 2 6
v n2
+ 10 3
= 9 11
bot
imp 12 13
all 14
imp 15 13
s 0
+ 17 6
v n3
+ 19 3
= 18 20
imp 21 13
all 22
imp 23 13
* 11 0
+ 25 6
+ 19 2
= 26 27
imp 28 13
imp 24 29
imp 30 13
imp 31 13
all 32
imp 33 13
imp 16 34
imp 35 13
imp 8 36
imp 37 13
= 18 27
imp 39 13
all 40
imp 41 13
imp 38 42
all 43
all 44
all 45"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
= 7 17
imp 196 83
all 197
imp 198 83
imp 180 199
all 200
all 201
s 116
+ 203 1
= 204 101
imp 205 83
all 206
imp 207 83
+ 51 1
= 209 17
imp 210 83
all 211
imp 212 83
s 135
+ 214 1
= 215 137
imp 216 83
all 217
imp 218 83
imp 97 219
imp 213 220
imp 208 221
all 222
all 223
all 224
all 225
= 209 5
imp 227 83
all 228
imp 229 83
imp 230 177
all 231
= 209 6
imp 233 83
all 234
imp 235 83
all 236
s 101
= 7 238
imp 239 83
all 240
imp 241 83
* 238 1
+ 243 5
= 244 17
imp 245 83
all 246
imp 247 83
imp 248 83
imp 242 249
imp 250 83
imp 251 83
all 252
imp 253 83
all 254
all 255
= 7 101
imp 257 83
all 258
imp 259 83
+ 69 1
= 261 101
imp 262 83
imp 260 263
imp 264 83
imp 265 83
all 266
imp 267 83
imp 268 83
all 269
imp 270 83
imp 230 271
all 272
all 273
= 17 0
= 1 101
imp 275 276
= 209 101
imp 278 83
all 279
imp 280 83
* 101 1
+ 282 5
= 283 116
imp 284 83
all 285
imp 286 83
imp 287 83
imp 260 288
imp 289 83
imp 281 290
imp 291 83
imp 277 292
imp 293 83
imp 265 294
all 295
all 296
all 297
all 298
= 5 0
= 1 17
imp 300 301
+ 70 5
= 303 101
imp 304 83
all 305
imp 306 83
imp 307 83
imp 199 308
imp 309 83
imp 213 310
imp 311 83
imp 302 312
imp 313 83
imp 314 83
all 315
imp 316 83
all 317
all 318
v n5
s 320
= 204 321
imp 322 83
all 323
imp 324 83
* 203 5
+ 326 101
= 327 320
* 203 1
+ 329 17
= 330 320
imp 331 184
imp 328 332
imp 325 333
all 334
all 335
all 336
all 337
all 338
all 339
+ 238 1
= 341 320
imp 342 83
all 343
imp 344 83
* 116 101
+ 346 17
= 347 320
imp 348 83
imp 345 349
imp 350 83
= 7 320
imp 352 83
all 353
imp 354 83
* 116 5
+ 356 1
= 357 320
imp 358 83
imp 355 359
imp 360 83
= 101 5
= 17 1
imp 363 83
imp 362 364
imp 365 83
imp 361 366
imp 351 367
all 368
all 369
all 370
all 371
all 372
all 373
imp 275 300
= 7 116
imp 376 83
all 377
imp 378 83
* 101 17
+ 380 1
= 381 116
imp 382 83
imp 379 383
imp 384 83
imp 385 83
all 386
imp 387 83
imp 281 388
imp 389 83
imp 375 390
imp 391 83
imp 294 265
imp 392 393
imp 281 394
all 395
all 396
all 397
all 398
imp 294 262
imp 392 400
all 401
all 402
all 403
all 404
imp 300 171
imp 213 268
imp 407 83
imp 406 408
imp 409 83
all 263
imp 411 83
imp 410 412
all 413
all 414
all 415
s 122
+ 417 1
= 418 124
imp 419 83
all 420
imp 421 83
imp 97 422
imp 208 423
all 424
all 425
all 426
all 427
* 17 6
= 341 429
imp 430 83
all 431
imp 432 83
imp 410 433
imp 213 434
all 435
all 436
all 437
+ 137 1
= 439 116
imp 440 83
all 441
imp 442 83
imp 184 443
imp 443 184
imp 445 83
imp 444 446
imp 447 83
imp 392 448
imp 281 449
all 450
all 451
all 452
all 453
+ 101 51
+ 455 1
= 456 5
imp 457 83
all 458
imp 459 83
imp 460 83
+ 116 51
+ 462 1
= 463 5
imp 464 83
all 465
imp 466 83
imp 467 83
= 7 462
imp 469 83
all 470
imp 471 83
imp 468 472
+ 17 51
hyp
spec 201 474 475
spec 473 1 476
s 455
+ 478 1
= 479 455
imp 480 83
all 481
imp 482 83
spec 161 474 475
s 51
+ 17 485
* 486 455
+ 487 1
= 488 455
imp 489 83
all 490
imp 491 83
= 479 487
imp 493 83
all 494
imp 495 83
s 462
+ 497 1
+ 101 485
* 499 462
= 498 500
imp 501 83
all 502
imp 503 83
+ 500 1
= 505 5
imp 506 83
all 507
imp 508 83
= 498 5
imp 510 83
all 511
imp 512 83
imp 509 513
imp 504 514
+ 320 51
s 516
+ 517 1
= 518 17
imp 519 83
all 520
imp 521 83
= 518 5
imp 523 83
all 524
imp 525 83
imp 97 526
imp 522 527
all 528
+ 5 485
* 530 474
s 474
spec 114 532 475
spec 529 531 533
spec 515 474 534
* 51 455
s 536
+ 537 1
= 538 487
imp 539 83
all 540
imp 541 83
= 479 537
imp 543 83
all 544
imp 545 83
* 51 462
s 547
= 498 548
imp 549 83
all 550
imp 551 83
+ 548 1
= 553 5
imp 554 83
all 555
imp 556 83
imp 557 513
imp 552 558
* 51 474
s 560
spec 529 561 533
spec 559 531 562
= 532 561
= 478 1
imp 565 513
spec 99 532 475
spec 566 561 567
+ 51 17
+ 51 569
= 1 537
= 537 1
+ 569 51
+ 51 101
+ 574 51
= 575 1
+ 51 474
+ 51 455
= 578 209
+ 1 101
= 102 580
spec 15 17 475
spec 581 51 582
refl 577
law 584
subst 579 474 569 583 585
+ 574 1
+ 51 102
= 587 588
+ 51 5
+ 590 1
+ 51 8
= 591 592
all 593
spec 23 51 475
spec 594 17 595
spec 589 51 596
subst 576 577 570 586 597
s 569
= 1 575
+ 569 0
s 601
+ 574 0
s 603
= 604 173
add0 569
law 606
refl 602
law 608
subst 605 601 569 607 609
addS 569 0
law 611
subst 576 602 599 610 612
refl 573
law 614
subst 600 573 599 613 615
= 537 173
= 536 1
* 51 569
* 51 574
= 620 1
* 51 51
* 51 17
+ 622 623
* 51 101
+ 622 625
= 626 1
+ 51 623
+ 51 625
= 629 209
spec 56 17 475
refl 628
law 632
subst 630 623 17 631 633
+ 1 625
= 626 635
spec 56 51 475
refl 624
law 638
subst 636 622 51 637 639
subst 627 628 569 634 640
* 51 209
+ 622 55
= 642 643
* 51 8
* 51 5
+ 646 55
= 645 647
all 648
spec 74 51 475
spec 649 51 650
spec 644 17 651
subst 621 624 569 641 652
= 536 55
refl 560
law 655
subst 654 474 569 583 656
subst 618 619 569 653 657
refl 561
law 659
subst 617 560 569 658 660
subst 572 599 573 616 661
subst 572 573 570 598 662
subst 571 561 570 663 660
= 478 173
refl 532
law 666
subst 665 474 569 583 667
subst 565 599 573 616 668
subst 565 573 570 598 669
subst 565 570 561 664 670
mp 564 568 671
mp 546 563 672
= 488 487
imp 674 83
all 675
imp 676 83
= 553 500
imp 678 83
all 679
imp 680 83
imp 509 557
imp 681 682
* 51 516
s 684
+ 685 1
= 686 17
imp 687 83
all 688
imp 689 83
= 686 5
imp 691 83
all 692
imp 693 83
imp 97 694
imp 690 695
all 696
spec 114 561 475
spec 697 531 698
spec 683 531 699
= 456 455
imp 701 83
all 702
imp 703 83
= 209 455
imp 705 83
all 706
imp 707 83
+ 485 1
= 709 486
imp 710 83
all 711
imp 712 83
= 709 499
imp 714 83
all 715
imp 716 83
= 209 462
imp 718 83
all 719
imp 720 83
* 499 5
= 553 722
imp 723 83
all 724
imp 725 83
imp 467 726
imp 721 727
imp 717 728
+ 116 485
= 709 730
imp 731 83
all 732
imp 733 83
s 623
+ 735 1
* 730 5
= 736 737
imp 738 83
all 739
imp 740 83
imp 97 741
imp 213 742
imp 734 743
all 744
= 709 101
imp 746 83
all 747
imp 748 83
= 736 137
imp 750 83
all 751
imp 752 83
imp 97 753
imp 213 754
imp 749 755
all 756
all 757
spec 225 51 475
spec 758 530 759
spec 745 474 760
spec 729 474 761
+ 485 5
= 763 530
spec 711 5 475
+ 485 17
= 766 1
+ 51 590
= 1 486
= 486 1
+ 51 51
+ 5 771
+ 17 771
= 773 1
+ 5 51
+ 51 775
= 577 209
= 25 42
spec 15 5 475
spec 778 51 779
refl 776
law 781
subst 777 775 590 780 782
+ 17 209
+ 51 25
= 784 785
+ 101 8
+ 5 102
= 787 788
all 789
spec 34 5 475
spec 790 51 791
spec 786 51 792
subst 774 776 768 783 793
= 486 25
= 1 771
= 771 1
+ 51 0
s 798
= 799 173
add0 51
law 801
refl 799
law 803
subst 800 798 51 802 804
addS 51 0
law 806
subst 797 799 485 805 807
refl 771
law 809
subst 796 771 485 808 810
refl 530
law 812
subst 795 485 771 811 813
subst 770 772 768 794 814
subst 769 530 768 815 813
+ 771 5
+ 771 1
+ 51 209
= 818 819
spec 594 51 595
spec 820 5 821
= 766 42
refl 763
law 824
subst 823 485 771 811 825
subst 767 817 768 822 826
subst 767 768 530 816 827
mp 764 765 828
intro 829
mp 713 762 830
= 569 474
spec 706 17 475
= 1 455
refl 474
law 835
subst 834 474 569 583 836
mp 832 833 837
intro 838
mp 708 831 839
spec 86 474 475
mp 704 840 841
mp 542 700 842
= 531 531
= 487 1
imp 845 509
spec 99 531 475
spec 846 531 847
refl 531
law 849
mp 844 848 850
mp 677 843 851
mp 542 673 852
mp 496 535 853
imp 460 492
imp 492 460
imp 856 83
imp 855 857
= 530 0
imp 859 171
= 209 486
imp 861 83
all 862
imp 863 83
= 7 499
imp 865 83
all 866
imp 867 83
* 486 5
+ 869 1
= 870 455
imp 871 83
imp 868 872
imp 873 83
imp 874 83
all 875
imp 876 83
imp 864 877
imp 878 83
imp 860 879
imp 880 83
= 209 499
imp 882 83
all 883
imp 884 83
= 486 0
imp 886 300
= 7 730
imp 888 83
all 889
imp 890 83
* 499 17
+ 892 1
= 893 462
imp 894 83
imp 891 895
imp 896 83
imp 897 83
all 898
imp 899 83
imp 885 900
imp 901 83
imp 887 902
imp 903 83
+ 722 1
= 905 462
imp 906 83
all 907
imp 908 83
imp 184 909
imp 909 184
imp 911 83
imp 910 912
imp 913 83
imp 904 914
imp 885 915
= 209 730
imp 917 83
all 918
imp 919 83
= 499 0
imp 921 300
+ 320 485
= 7 923
imp 924 83
all 925
imp 926 83
* 730 17
+ 928 1
= 929 516
imp 930 83
imp 927 931
imp 932 83
imp 933 83
all 934
imp 935 83
imp 920 936
imp 937 83
imp 922 938
imp 939 83
+ 737 1
= 941 516
imp 942 83
all 943
imp 944 83
imp 184 945
imp 945 184
imp 947 83
imp 946 948
imp 949 83
imp 940 950
imp 920 951
all 952
v n6
+ 954 51
= 381 955
imp 956 83
imp 379 957
imp 958 83
imp 959 83
all 960
imp 961 83
imp 281 962
imp 963 83
imp 375 964
imp 965 83
= 439 955
imp 967 83
all 968
imp 969 83
imp 184 970
imp 970 184
imp 972 83
imp 971 973
imp 974 83
imp 966 975
imp 281 976
all 977
all 978
spec 453 474 475
spec 979 530 980
spec 953 1 981
spec 916 474 982
+ 51 6
= 984 530
spec 862 6 475
+ 51 148
= 987 1
= 987 209
= 148 1
= 1 474
= 474 1
+ 5 0
s 993
+ 17 0
s 995
= 996 173
add0 5
law 998
refl 994
law 1000
subst 997 993 5 999 1001
addS 5 0
law 1003
subst 992 994 6 1002 1004
refl 775
law 1006
subst 991 775 6 1005 1007
subst 990 775 590 780 1008
refl 984
law 1010
subst 989 6 590 1009 1011
subst 988 768 530 816 1012
mp 985 986 1013
intro 1014
mp 864 983 1015
mp 881 1016 475
mp 855 475 475
intro 1018
intro 1019
mp 858 1017 1020
intro 1021
dne 1022
mp 460 1023 475
mp 492 854 1024
mp 483 484 1025
intro 1026
mp 461 477 1027
intro 1028
gen 1029
gen 1030
gen 1031
intro 1032
all 383
imp 1034 83
= 439 380
imp 1036 83
all 1037
imp 1038 83
= 136 346
imp 1040 83
all 1041
imp 1042 83
+ 346 1
= 1044 5
imp 1045 83
all 1046
imp 1047 83
= 136 5
imp 1049 83
all 1050
imp 1051 83
imp 1048 1052
imp 1043 1053
* 320 101
+ 1055 1
= 1056 17
imp 1057 83
all 1058
imp 1059 83
= 1056 5
imp 1061 83
all 1062
imp 1063 83
imp 97 1064
imp 1060 1065
all 1066
spec 114 70 475
spec 1067 69 1068
spec 1054 101 1069
= 102 101
imp 1071 83
all 1072
imp 1073 83
= 117 116
imp 1075 83
all 1076
imp 1077 83
= 136 356
imp 1079 83
all 1080
imp 1081 83
imp 97 1082
imp 1078 1083
+ 320 1
= 1085 320
imp 1086 83
all 1087
imp 1088 83
* 320 17
+ 1090 1
* 320 5
= 1091 1092
imp 1093 83
all 1094
imp 1095 83
imp 97 1096
imp 1089 1097
all 1098
+ 954 1
= 1100 101
imp 1101 83
all 1102
imp 1103 83
* 954 17
+ 1105 1
= 1106 137
imp 1107 83
all 1108
imp 1109 83
imp 97 1110
imp 1104 1111
all 1112
all 1113
spec 146 17 475
spec 1114 17 1115
spec 1099 1 1116
spec 1084 5 1117
spec 86 17 475
mp 1074 1118 1119
mp 184 1120 475
mp 1039 1070 1121
= 101 0
imp 1123 171
= 209 116
imp 1125 83
all 1126
imp 1127 83
imp 361 83
all 1129
imp 1130 83
imp 1128 1131
imp 1132 83
imp 1124 1133
imp 1134 83
all 359
imp 1136 83
imp 1135 1137
= 261 954
imp 1139 83
imp 260 1140
imp 1141 83
imp 1142 83
all 1143
imp 1144 83
imp 213 1145
imp 1146 83
imp 406 1147
imp 1148 83
all 1140
imp 1150 83
imp 1149 1151
all 1152
spec 415 101 475
spec 1153 17 1154
spec 1138 5 1155
mp 392 1156 475
mp 1035 1122 1157
intro 1158
mp 444 475 1159
= 204 116
imp 1161 83
all 1162
imp 1163 83
spec 161 101 475
= 204 137
imp 1166 83
all 1167
imp 1168 83
+ 321 1
= 1170 135
imp 1171 83
all 1172
imp 1173 83
= 1170 5
imp 1175 83
all 1176
imp 1177 83
imp 1052 1178
imp 1174 1179
s 954
+ 1181 1
= 1182 17
imp 1183 83
all 1184
imp 1185 83
= 1182 5
imp 1187 83
all 1188
imp 1189 83
imp 97 1190
imp 1186 1191
all 1192
spec 114 238 475
spec 1193 70 1194
spec 1180 101 1195
* 101 148
+ 1197 1
= 1198 137
imp 1199 83
all 1200
imp 1201 83
= 204 1197
imp 1203 83
all 1204
imp 1205 83
* 116 238
= 1170 1207
imp 1208 83
all 1209
imp 1210 83
+ 1207 1
= 1212 5
imp 1213 83
all 1214
imp 1215 83
imp 1216 1178
imp 1211 1217
spec 1193 429 1194
spec 1218 70 1219
* 116 6
= 1170 1221
imp 1222 83
all 1223
imp 1224 83
imp 1135 1225
imp 1128 1226
= 1182 429
imp 1228 83
all 1229
imp 1230 83
imp 1149 1231
imp 213 1232
all 1233
spec 437 101 475
spec 1234 17 1235
spec 1227 5 1236
mp 281 1237 475
mp 392 1238 475
mp 1206 1220 1239
= 341 5
imp 1241 83
all 1242
imp 1243 83
= 1212 356
imp 1245 83
all 1246
imp 1247 83
imp 1244 1248
imp 1078 1249
spec 1099 6 1116
spec 1250 1 1251
mp 1074 1252 1119
imp 184 83
spec 201 1 475
spec 200 5 1255
mp 1254 1256 475
mp 166 1253 1257
mp 1202 1240 1258
mp 1169 1196 1259
mp 443 1260 475
mp 1164 1165 1261
intro 1262
dne 1263
intro 1264
mp 445 1160 1265
intro 1266
intro 1267
intro 1268
gen 1269
gen 1270
gen 1271
gen 1272
mp 454 1033 1273
intro 1274
mp 407 475 475
intro 1276
intro 1277
mp 409 475 1278
intro 1279
dne 1280
mp 213 1281 475
+ 5 380
s 1283
+ 1284 1
= 1285 1197
imp 1286 83
all 1287
imp 1288 83
= 204 1284
imp 1290 83
all 1291
imp 1292 83
+ 17 346
s 1294
= 1170 1295
imp 1296 83
all 1297
imp 1298 83
+ 1295 1
= 1300 5
imp 1301 83
all 1302
imp 1303 83
imp 1304 1178
imp 1299 1305
+ 1 69
s 1307
spec 1193 1308 1194
spec 1306 429 1309
= 238 1308
= 203 1
imp 1312 1178
spec 99 238 475
spec 1313 1308 1314
= 203 173
= 116 1
+ 380 5
= 1318 1
* 5 17
+ 1 1320
= 1 1283
= 1283 8
* 1 101
= 282 1324
spec 66 17 475
spec 1325 5 1326
refl 1307
law 1328
subst 1323 69 1320 1327 1329
subst 1322 1307 1321 1330 1329
+ 1320 1
* 17 101
+ 1333 1
+ 1 1333
= 1334 1335
spec 15 1320 475
spec 1336 1 1337
= 1318 13
refl 261
law 1340
subst 1339 69 1320 1327 1341
subst 1319 1332 1321 1338 1342
subst 1319 1321 1307 1331 1343
= 1 1318
subst 1345 261 101 475 1341
subst 1317 261 1307 1344 1346
refl 238
law 1348
subst 1316 101 1307 1347 1349
mp 1311 1315 1350
mp 1293 1310 1351
+ 101 380
+ 1353 1
= 1354 1197
imp 1355 83
all 1356
imp 1357 83
= 1285 1353
imp 1359 83
all 1360
imp 1361 83
+ 116 346
= 1300 1363
imp 1364 83
all 1365
imp 1366 83
+ 1363 1
= 1368 5
imp 1369 83
all 1370
imp 1371 83
imp 1372 1304
imp 1367 1373
* 320 116
+ 101 1375
s 1376
+ 1377 1
= 1378 17
imp 1379 83
all 1380
imp 1381 83
= 1378 5
imp 1383 83
all 1384
imp 1385 83
imp 97 1386
imp 1382 1387
all 1388
+ 17 69
spec 114 1308 475
spec 1389 1390 1391
spec 1374 429 1392
= 381 380
imp 1394 83
all 1395
imp 1396 83
= 149 116
imp 1398 83
all 1399
imp 1400 83
+ 116 5
= 1300 1402
imp 1403 83
all 1404
imp 1405 83
imp 1048 1406
imp 1401 1407
+ 101 17
s 1409
+ 1410 1
+ 320 5
= 1411 1412
imp 1413 83
all 1414
imp 1415 83
imp 97 1416
imp 345 1417
all 1418
spec 427 1 475
spec 426 17 1420
spec 1419 69 1421
spec 1408 69 1422
mp 260 1423 475
spec 86 69 475
mp 1397 1424 1425
mp 1362 1393 1426
= 1390 429
= 1353 1
imp 1429 1372
spec 99 1390 475
spec 1430 429 1431
+ 1320 17
= 1 1197
= 1197 1
* 17 590
* 101 569
= 1437 1
+ 17 1320
spec 581 1320 582
* 17 51
+ 1441 69
* 101 51
+ 1443 380
= 1444 1
= 1353 102
refl 1390
law 1447
subst 1446 69 1320 1327 1448
+ 1 380
= 1444 1450
spec 53 17 475
refl 1442
law 1453
subst 1451 1441 17 1452 1454
subst 1445 1390 1439 1449 1455
* 101 209
+ 1443 282
= 1457 1458
* 116 8
* 116 1
+ 356 1461
= 1460 1462
all 1463
spec 74 17 475
spec 1464 51 1465
spec 1459 5 1466
subst 1438 1442 1439 1456 1467
subst 1438 1439 1433 1440 1468
= 1197 282
refl 429
law 1471
subst 1470 6 590 1009 1472
subst 1435 1436 1433 1469 1473
subst 1434 429 1433 1474 1472
subst 1429 1439 1433 1440 1449
subst 1429 1433 429 1475 1476
mp 1428 1432 1477
mp 1358 1427 1478
mp 1289 1352 1479
intro 1480
mp 262 475 475
intro 1482
intro 1483
mp 264 475 1484
intro 1485
dne 1486
mp 262 1481 1487
intro 1488
mp 260 475 475
intro 1490
intro 1491
mp 264 475 1492
intro 1493
dne 1494
mp 260 1489 1495
intro 1496
mp 265 1497 475
mp 1206 475 1498
intro 1499
gen 1500
mp 267 1282 1501
intro 1502
dne 1503
intro 1504
intro 1505
gen 1506
gen 1507
gen 1508
mp 438 1275 1509
intro 1510
+ 203 17
+ 1512 1
= 1513 124
imp 1514 83
all 1515
imp 1516 83
= 418 1512
imp 1518 83
all 1519
imp 1520 83
+ 320 101
s 1522
+ 1523 1
+ 321 101
= 1524 1525
imp 1526 83
all 1527
imp 1528 83
+ 1525 1
= 1530 5
imp 1531 83
all 1532
imp 1533 83
= 1524 5
imp 1535 83
all 1536
imp 1537 83
imp 1534 1538
imp 1529 1539
+ 954 116
s 1541
+ 1542 1
= 1543 17
imp 1544 83
all 1545
imp 1546 83
= 1543 5
imp 1548 83
all 1549
imp 1550 83
imp 97 1551
imp 1547 1552
all 1553
+ 238 5
s 124
spec 114 1556 475
spec 1554 1555 1557
spec 1540 25 1558
= 1556 1555
= 417 1
imp 1561 1538
spec 99 1556 475
spec 1562 1555 1563
= 1 1512
s 117
= 204 1566
spec 11 101 475
spec 1567 5 1568
refl 1555
law 1570
subst 1565 1555 1556 1569 1571
mp 1560 1564 1572
mp 1521 1559 1573
= 1170 116
imp 1575 83
all 1576
imp 1577 83
= 1530 1402
imp 1579 83
all 1580
imp 1581 83
imp 110 1582
imp 1578 1583
= 1182 320
imp 1585 83
all 1586
imp 1587 83
+ 1181 17
+ 1589 1
= 1590 1412
imp 1591 83
all 1592
imp 1593 83
imp 97 1594
imp 1588 1595
all 1596
v n7
s 1598
+ 1599 1
= 1600 101
imp 1601 83
all 1602
imp 1603 83
+ 1599 17
+ 1605 1
= 1606 124
imp 1607 83
all 1608
imp 1609 83
imp 97 1610
imp 1604 1611
all 1612
all 1613
spec 133 238 475
spec 1614 17 1615
spec 1597 5 1616
spec 1584 1 1617
mp 208 1618 475
mp 97 1619 475
mp 1517 1574 1620
intro 1621
intro 1622
gen 1623
gen 1624
gen 1625
gen 1626
mp 428 1511 1627
intro 1628
imp 294 83
all 1630
= 1 116
imp 300 1632
= 303 320
imp 1634 83
all 1635
imp 1636 83
imp 1637 83
imp 199 1638
imp 1639 83
imp 213 1640
imp 1641 83
imp 1633 1642
imp 1643 83
imp 1644 83
all 1645
imp 1646 83
spec 318 17 475
spec 1647 5 1648
spec 383 1 475
imp 1123 275
= 1044 320
imp 1652 83
imp 355 1653
imp 1654 83
imp 1655 83
all 1656
imp 1657 83
imp 1128 1658
imp 1659 83
imp 1651 1660
imp 1661 83
imp 1123 1632
+ 1461 5
= 1664 320
imp 1665 83
all 1666
imp 1667 83
imp 1668 83
imp 379 1669
imp 1670 83
imp 1128 1671
imp 1672 83
imp 1663 1673
imp 1674 83
imp 1675 382
imp 1662 1676
= 116 0
imp 1678 300
= 209 320
imp 1680 83
all 1681
imp 1682 83
= 7 954
imp 1684 83
all 1685
imp 1686 83
= 1091 954
imp 1688 83
imp 1687 1689
imp 1690 83
imp 1691 83
all 1692
imp 1693 83
imp 1683 1694
imp 1695 83
imp 1679 1696
imp 1697 83
= 1 320
imp 1678 1699
* 320 1
+ 1701 5
= 1702 954
imp 1703 83
all 1704
imp 1705 83
imp 1706 83
imp 355 1707
imp 1708 83
imp 1683 1709
imp 1710 83
imp 1700 1711
imp 1712 83
imp 1713 358
imp 1698 1714
all 1715
= 381 1598
imp 1717 83
imp 379 1718
imp 1719 83
imp 1720 83
all 1721
imp 1722 83
imp 281 1723
imp 1724 83
imp 375 1725
imp 1726 83
= 1 954
imp 275 1728
= 283 1598
imp 1730 83
all 1731
imp 1732 83
imp 1733 83
imp 260 1734
imp 1735 83
imp 281 1736
imp 1737 83
imp 1729 1738
imp 1739 83
imp 1740 1139
imp 1727 1741
all 1742
all 1743
spec 404 101 475
spec 1744 17 1745
spec 1716 5 1746
spec 1677 1 1747
mp 392 1748 475
mp 294 1749 475
mp 262 1650 1750
intro 1751
mp 1035 475 1752
intro 1753
gen 1754
mp 1631 1649 1755
intro 1756
dne 1757
intro 1758
gen 1759
gen 1760
gen 1761
mp 416 1629 1762
intro 1763
imp 275 83
imp 1675 385
imp 1662 1766
imp 1128 1767
imp 1713 361
imp 1698 1769
imp 1683 1770
all 1771
imp 1740 1142
imp 1727 1773
imp 281 1774
all 1775
all 1776
spec 398 101 475
spec 1777 17 1778
spec 1772 5 1779
spec 1768 1 1780
= 0 17
imp 1782 83
= 2 101
imp 1784 83
all 1785
imp 1786 83
= 0 1
imp 1788 83
imp 1789 230
imp 91 1790
spec 190 0 475
spec 1791 17 1792
spec 91 17 475
mp 1787 1793 1794
refl 0
law 1796
subst 171 0 17 475 1797
mp 275 475 1798
intro 1799
mp 1783 1795 1800
mp 281 1781 1801
mp 392 1802 475
mp 294 1803 475
mp 264 1804 1484
intro 1805
dne 1806
mp 262 475 1807
intro 1808
mp 277 475 475
intro 1810
intro 1811
mp 293 475 1812
intro 1813
dne 1814
mp 275 1815 475
spec 3 1 475
= 380 1
* 0 5
spec 49 5 475
* 1 17
= 380 1821
refl 69
law 1823
subst 1822 17 0 475 1824
subst 1818 1819 0 1820 1825
subst 1339 69 0 1826 1341
subst 1319 2 1 1817 1827
subst 1319 1 101 1816 1828
mp 262 475 1829
intro 1830
mp 1765 1809 1831
intro 1832
dne 1833
intro 1834
intro 1835
gen 1836
gen 1837
gen 1838
gen 1839
mp 405 1764 1840
intro 1841
mp 389 475 475
intro 1843
intro 1844
mp 391 475 1845
intro 1846
dne 1847
mp 281 1848 475
= 1318 116
imp 1850 83
imp 1401 1851
imp 1852 83
+ 1461 17
= 1854 320
imp 1855 83
all 1856
imp 1857 83
imp 1858 83
imp 1401 1859
imp 1860 83
imp 345 1856
imp 1862 83
+ 1375 1
= 1864 954
imp 1865 83
imp 1687 1866
imp 1867 83
= 101 1
= 5 17
imp 1870 83
imp 1869 1871
= 149 320
imp 1873 83
all 1874
imp 1875 83
+ 346 5
= 1877 320
imp 1878 83
imp 1876 1879
imp 1880 83
= 341 954
imp 1882 83
all 1883
imp 1884 83
+ 1375 17
= 1886 954
imp 1887 83
imp 1885 1888
imp 1889 83
+ 1092 1
= 1891 954
imp 1892 83
imp 1687 1893
imp 1894 83
= 116 5
imp 1896 364
imp 1897 83
imp 1895 1898
imp 1890 1899
= 204 1598
imp 1901 83
all 1902
imp 1903 83
* 954 320
+ 1905 101
= 1906 1598
imp 1907 83
imp 1904 1908
imp 1909 83
= 7 1598
imp 1911 83
all 1912
imp 1913 83
* 954 5
+ 1915 1
= 1916 1598
imp 1917 83
imp 1914 1918
imp 1919 83
= 320 5
imp 1869 83
imp 1921 1922
imp 1923 83
imp 1920 1924
imp 1910 1925
all 1926
v n8
= 341 1928
imp 1929 83
all 1930
imp 1931 83
* 1598 954
+ 1933 17
= 1934 1928
imp 1935 83
imp 1932 1936
imp 1937 83
= 7 1928
imp 1939 83
all 1940
imp 1941 83
* 1598 5
+ 1943 1
= 1944 1928
imp 1945 83
imp 1942 1946
imp 1947 83
= 954 5
imp 1949 364
imp 1950 83
imp 1948 1951
imp 1938 1952
all 1953
all 1954
v n9
= 341 1956
imp 1957 83
all 1958
imp 1959 83
* 1928 101
+ 1961 17
= 1962 1956
imp 1963 83
imp 1960 1964
imp 1965 83
= 7 1956
imp 1967 83
all 1968
imp 1969 83
* 1928 5
+ 1971 1
= 1972 1956
imp 1973 83
imp 1970 1974
imp 1975 83
imp 1976 366
imp 1966 1977
all 1978
all 1979
all 1980
v n10
= 347 1982
imp 1983 83
imp 345 1984
imp 1985 83
= 357 1982
imp 1987 83
imp 355 1988
imp 1989 83
imp 1990 366
imp 1986 1991
all 1992
all 1993
all 1994
all 1995
spec 373 320 475
spec 1996 116 1997
spec 1981 101 1998
spec 1955 5 1999
spec 1927 1 2000
spec 1900 17 2001
mp 1881 2002 475
mp 1863 2003 475
mp 1870 475 475
intro 2005
intro 2006
mp 1872 2004 2007
intro 2008
dne 2009
subst 1868 5 17 2010 475
intro 2011
mp 345 475 475
mp 1855 2013 475
intro 2014
mp 1863 2012 2015
mp 351 475 2016
intro 2017
gen 2018
mp 1857 475 2019
intro 2020
dne 2021
intro 2022
mp 1858 475 475
intro 2024
intro 2025
mp 1860 475 2026
intro 2027
dne 2028
mp 1858 2023 2029
intro 2030
mp 1401 475 475
intro 2032
intro 2033
mp 1860 475 2034
intro 2035
dne 2036
mp 1401 2031 2037
intro 2038
= 5 116
imp 1123 2040
imp 1128 1861
imp 2042 83
imp 2041 2043
mp 2042 475 475
intro 2045
intro 2046
mp 2044 475 2047
intro 2048
dne 2049
mp 1128 2050 475
mp 1861 2039 2051
intro 2052
mp 382 475 475
intro 2054
intro 2055
mp 384 475 2056
intro 2057
dne 2058
mp 382 2053 2059
intro 2060
mp 379 475 475
intro 2062
intro 2063
mp 384 475 2064
intro 2065
dne 2066
mp 379 2061 2067
intro 2068
mp 385 2069 475
mp 1853 475 2070
intro 2071
gen 2072
mp 387 1849 2073
intro 2074
dne 2075
intro 2076
intro 2077
intro 2078
gen 2079
gen 2080
gen 2081
gen 2082
mp 399 1842 2083
intro 2084
= 320 173
imp 2086 83
all 2087
spec 231 116 475
= 209 238
imp 2090 83
all 2091
imp 2092 83
= 209 203
imp 2094 83
all 2095
imp 2096 83
= 204 5
imp 2098 83
all 2099
imp 2100 83
imp 2101 230
imp 2097 2102
imp 97 230
imp 213 2104
all 2105
spec 114 51 475
spec 2106 148 2107
spec 2103 116 2108
imp 91 236
spec 155 0 475
spec 2110 17 2111
mp 1787 2112 1794
mp 2093 2109 2113
intro 2013
intro 2115
mp 350 475 2116
intro 2117
dne 2118
mp 345 2114 2119
mp 1683 2089 2120
= 116 17
imp 362 83
imp 2122 2123
imp 2124 83
= 204 6
imp 2126 83
all 2127
imp 2128 83
* 173 116
+ 2130 101
= 2131 954
imp 2132 83
imp 2129 2133
imp 2134 83
* 173 17
+ 2136 5
= 2137 954
imp 2138 83
imp 153 2139
imp 2140 83
= 102 320
imp 2142 83
all 2143
imp 2144 83
= 1085 101
imp 2146 83
all 2147
imp 2148 83
= 1100 5
imp 2150 83
all 2151
imp 2152 83
= 8 954
imp 2154 83
all 2155
imp 2156 83
= 320 1
imp 2157 2158
imp 2153 2159
spec 194 116 475
spec 2160 17 2161
= 341 148
imp 2163 83
all 2164
imp 2165 83
* 6 101
+ 2167 17
= 2168 1598
+ 58 116
= 2170 1598
= 8 116
imp 2172 83
all 2173
imp 2174 83
imp 2171 2175
imp 2169 2176
imp 2166 2177
= 204 238
imp 2179 83
all 2180
imp 2181 83
* 148 5
+ 2183 101
= 2184 1928
* 148 1
+ 2186 320
= 2187 1928
imp 2188 184
imp 2185 2189
imp 2182 2190
all 2191
= 1170 203
imp 2193 83
all 2194
imp 2195 83
* 238 5
+ 2197 116
= 2198 1956
+ 243 17
= 2200 1956
imp 2201 184
imp 2199 2202
imp 2196 2203
all 2204
all 2205
= 327 1982
= 330 1982
imp 2208 184
imp 2207 2209
imp 325 2210
all 2211
all 2212
all 2213
v n11
= 327 2215
= 330 2215
imp 2217 184
imp 2216 2218
imp 325 2219
all 2220
all 2221
all 2222
all 2223
spec 339 954 475
spec 2224 1 2225
spec 2214 5 2226
spec 2206 101 2227
spec 2192 17 2228
spec 2178 116 2229
mp 153 2230 475
mp 2138 2231 475
mp 2132 2232 475
mp 2149 2162 2233
= 1170 148
imp 2235 83
all 2236
imp 2237 83
* 6 320
+ 2239 116
= 2240 1598
+ 58 17
= 2242 1598
imp 2243 2157
imp 2241 2244
imp 2238 2245
= 1182 238
imp 2247 83
all 2248
imp 2249 83
+ 2183 320
= 2251 1928
+ 2186 101
= 2253 1928
imp 2254 184
imp 2252 2255
imp 2250 2256
all 2257
= 1600 203
imp 2259 83
all 2260
imp 2261 83
+ 2197 954
= 2263 1956
imp 2264 2202
imp 2262 2265
all 2266
all 2267
spec 2214 101 2226
spec 2268 5 2269
spec 2258 116 2270
spec 2246 17 2271
mp 2129 2272 475
mp 2132 2273 475
mp 2138 2274 475
mp 2145 2234 2275
mp 2122 475 2276
+ 2130 5
= 2131 2278
+ 1 116
= 2280 42
imp 2281 2122
+ 1 320
= 2283 13
imp 2284 1921
all 2285
spec 46 101 475
spec 2286 5 2287
spec 2282 2130 2288
= 2240 1
= 1598 1
= 2168 2242
refl 116
law 2293
subst 1699 116 17 2276 2294
refl 2137
law 2296
subst 2292 17 116 2295 2297
= 1 2168
subst 2299 2137 954 475 2297
subst 2291 2137 2278 2298 2300
subst 2290 954 2278 2301 475
mp 2279 2289 2302
mp 362 2277 2303
intro 2304
intro 2305
mp 2138 475 475
intro 2307
intro 2308
mp 2140 475 2309
intro 2310
dne 2311
mp 2138 2306 2312
intro 2313
mp 153 475 475
intro 2315
intro 2316
mp 2140 475 2317
intro 2318
dne 2319
mp 153 2314 2320
intro 2321
+ 1324 17
= 2323 1598
imp 2324 83
imp 1244 2325
imp 2326 83
subst 2327 320 173 475 475
mp 2141 2322 2328
intro 2329
mp 2132 475 475
intro 2331
intro 2332
mp 2134 475 2333
intro 2334
dne 2335
mp 2132 2330 2336
intro 2337
mp 2129 475 475
intro 2339
intro 2340
mp 2134 475 2341
intro 2342
dne 2343
mp 2129 2338 2344
intro 2345
* 1 320
+ 2347 116
= 2348 1598
imp 2349 83
imp 1178 2350
imp 2351 83
subst 2352 320 173 475 475
mp 2135 2346 2353
mp 2125 475 2354
intro 2355
gen 2356
mp 2088 2121 2357
intro 2358
dne 2359
intro 2360
intro 2361
gen 2362
gen 2363
gen 2364
gen 2365
gen 2366
gen 2367
mp 374 2085 2368
intro 2369
* 321 17
+ 2371 116
s 2372
+ 2373 1
= 2374 2372
imp 2375 83
all 2376
imp 2377 83
spec 161 327 475
* 321 5
+ 2380 101
+ 2381 1
= 2382 2372
imp 2383 83
all 2384
imp 2385 83
= 2374 2381
imp 2387 83
all 2388
imp 2389 83
* 1181 101
+ 2391 320
s 2392
+ 2393 1
* 1181 17
+ 2395 116
= 2394 2396
imp 2397 83
all 2398
imp 2399 83
+ 2396 1
= 2401 5
imp 2402 83
all 2403
imp 2404 83
= 2394 5
imp 2406 83
all 2407
imp 2408 83
imp 2405 2409
imp 2400 2410
* 1599 116
+ 2412 954
s 2413
+ 2414 1
= 2415 17
imp 2416 83
all 2417
imp 2418 83
= 2415 5
imp 2420 83
all 2421
imp 2422 83
imp 97 2423
imp 2419 2424
all 2425
s 327
spec 114 2427 475
spec 2426 330 2428
spec 2411 327 2429
+ 2371 321
+ 2431 1
= 2432 2381
imp 2433 83
all 2434
imp 2435 83
= 2374 2431
imp 2437 83
all 2438
imp 2439 83
+ 2391 1181
= 2394 2441
imp 2442 83
all 2443
imp 2444 83
+ 2441 1
= 2446 5
imp 2447 83
all 2448
imp 2449 83
imp 2450 2409
imp 2445 2451
+ 326 203
spec 2426 2453 2428
spec 2452 330 2454
+ 2371 203
+ 2456 1
= 2457 2431
imp 2458 83
all 2459
imp 2460 83
= 2374 2456
imp 2462 83
all 2463
imp 2464 83
+ 2391 321
= 2394 2466
imp 2467 83
all 2468
imp 2469 83
+ 2466 1
= 2471 5
imp 2472 83
all 2473
imp 2474 83
imp 2475 2409
imp 2470 2476
+ 326 238
spec 2426 2478 2428
spec 2477 2453 2479
= 2427 2478
= 2373 1
imp 2482 2409
spec 99 2427 475
spec 2483 2478 2484
= 1 2456
addS 326 101
law 2487
refl 2478
law 2489
subst 2486 2478 2427 2488 2490
mp 2481 2485 2491
mp 2465 2480 2492
+ 2371 1
= 2494 2371
imp 2495 83
all 2496
imp 2497 83
+ 2391 1
= 2499 2391
imp 2500 83
all 2501
imp 2502 83
+ 2391 5
= 2471 2504
imp 2505 83
all 2506
imp 2507 83
imp 1178 2508
imp 2503 2509
+ 2412 1
= 2511 2412
imp 2512 83
all 2513
imp 2514 83
+ 2412 17
+ 2516 1
+ 2412 5
= 2517 2518
imp 2519 83
all 2520
imp 2521 83
imp 97 2522
imp 2515 2523
all 2524
s 1928
* 2526 320
+ 2527 1
= 2528 101
imp 2529 83
all 2530
imp 2531 83
+ 2527 17
+ 2533 1
= 2534 124
imp 2535 83
all 2536
imp 2537 83
imp 97 2538
imp 2532 2539
all 2540
all 2541
spec 133 326 475
spec 2542 326 2543
spec 2525 238 2544
spec 2510 203 2545
spec 86 326 475
mp 2498 2546 2547
mp 325 2548 475
mp 2461 2493 2549
mp 2440 2455 2550
+ 2380 1
= 2552 2381
imp 2553 83
all 2554
imp 2555 83
= 2432 2380
imp 2557 83
all 2558
imp 2559 83
= 2446 2395
imp 2561 83
all 2562
imp 2563 83
+ 2395 1
= 2565 5
imp 2566 83
all 2567
imp 2568 83
imp 2569 2450
imp 2564 2570
+ 2412 1599
+ 2572 1
= 2573 17
imp 2574 83
all 2575
imp 2576 83
= 2573 5
imp 2578 83
all 2579
imp 2580 83
imp 97 2581
imp 2577 2582
all 2583
spec 114 2453 475
spec 2584 329 2585
spec 2571 330 2586
* 321 148
+ 2588 1
= 2589 2380
imp 2590 83
all 2591
imp 2592 83
= 2432 2588
imp 2594 83
all 2595
imp 2596 83
* 1181 238
= 2446 2598
imp 2599 83
all 2600
imp 2601 83
+ 2598 1
= 2603 5
imp 2604 83
all 2605
imp 2606 83
imp 2607 2450
imp 2602 2608
* 203 6
spec 2584 2610 2585
spec 2609 329 2611
= 2453 2610
= 2431 1
imp 2614 2450
spec 99 2453 475
spec 2615 2610 2616
= 1 2588
mulS 203 5
law 2619
refl 2610
law 2621
subst 2618 2610 2453 2620 2622
mp 2613 2617 2623
mp 2597 2612 2624
= 1170 321
imp 2626 83
all 2627
imp 2628 83
= 1182 1181
imp 2630 83
all 2631
imp 2632 83
* 1181 5
= 2603 2634
imp 2635 83
all 2636
imp 2637 83
imp 1244 2638
imp 2633 2639
= 1600 1599
imp 2641 83
all 2642
imp 2643 83
* 1599 17
+ 2645 1
* 1599 5
= 2646 2647
imp 2648 83
all 2649
imp 2650 83
imp 97 2651
imp 2644 2652
all 2653
+ 2526 1
= 2655 101
imp 2656 83
all 2657
imp 2658 83
* 2526 17
+ 2660 1
= 2661 137
imp 2662 83
all 2663
imp 2664 83
imp 97 2665
imp 2659 2666
all 2667
all 2668
spec 146 203 475
spec 2669 203 2670
spec 2654 6 2671
spec 2640 1 2672
spec 86 203 475
mp 2629 2673 2674
mp 166 2675 475
mp 2593 2625 2676
mp 2560 2587 2677
= 330 330
spec 2554 17 475
refl 330
law 2681
mp 2679 2680 2682
intro 2683
mp 2556 2678 2684
mp 2436 2551 2685
mp 2390 2430 2686
= 330 327
= 2381 1
imp 2689 2405
spec 99 330 475
spec 2690 327 2691
= 1 2372
refl 327
law 2694
subst 2693 327 320 475 2695
subst 2689 320 327 2696 475
mp 2688 2692 2697
mp 2386 2687 2698
mp 2378 2379 2699
intro 2700
mp 166 2701 1257
intro 2702
dne 2703
intro 2704
intro 2705
intro 2706
gen 2707
gen 2708
gen 2709
gen 2710
gen 2711
gen 2712
mp 340 2370 2713
intro 2714
= 261 116
imp 2716 83
imp 260 2717
imp 2718 83
imp 2719 83
all 2720
imp 2721 83
imp 2722 83
all 2723
imp 2724 83
imp 230 2725
spec 273 5 475
spec 2726 1 2727
spec 1791 1 1792
spec 91 1 475
mp 91 2729 2730
subst 171 0 1 475 1797
mp 171 475 2732
intro 2733
mp 1789 2731 2734
mp 230 2728 2735
imp 1631 83
imp 1675 83
all 2738
imp 2739 83
spec 2738 1 475
imp 385 1675
imp 361 1713
all 2743
imp 1142 1740
all 2745
all 2746
spec 298 101 475
spec 2747 17 2748
spec 2744 5 2749
spec 2742 1 2750
mp 265 2751 475
mp 294 2741 2752
intro 2753
mp 2740 475 2754
intro 2755
gen 2756
mp 267 475 2757
intro 2758
dne 2759
mp 2737 475 2760
intro 2761
gen 2762
mp 270 2736 2763
intro 2764
dne 2765
mp 317 475 2766
intro 2767
= 5 5
imp 171 2769
+ 59 17
= 2771 17
imp 2772 83
all 2773
imp 2774 83
imp 2775 83
imp 166 2776
imp 2777 83
imp 230 2778
imp 2779 83
imp 2770 2780
imp 2781 83
spec 315 5 475
refl 5
law 2784
intro 2785
mp 2770 475 2786
imp 230 1789
spec 169 0 475
spec 2788 1 2789
mp 230 2790 475
= 1 5
refl 1
law 2793
subst 2792 1 0 475 2794
mp 1788 2791 2795
intro 2796
dne 2797
intro 2798
mp 2779 2787 2799
intro 2800
mp 2782 2783 2801
intro 2802
mp 317 475 2803
intro 2804
mp 172 2768 2805
intro 2806
dne 2807
gen 2808
gen 2809
mp 319 2715 2810
intro 2811
spec 2788 17 2789
= 209 148
imp 2814 83
all 2815
imp 2816 83
imp 166 230
imp 2817 2818
spec 2106 173 2107
spec 2819 17 2820
spec 2110 1 2111
mp 91 2822 2730
mp 236 2821 2823
mp 260 2824 1495
mp 281 2813 2825
refl 17
law 2827
subst 276 17 0 475 2828
mp 1782 2826 2829
intro 2830
dne 2831
intro 2832
mp 277 475 2833
mp 260 475 1495
spec 285 5 475
mp 262 2836 1487
intro 2837
mp 287 2835 2838
intro 2839
intro 2840
mp 291 2834 2841
intro 2842
intro 2843
gen 2844
gen 2845
gen 2846
gen 2847
mp 299 2812 2848
intro 2849
spec 231 1 475
mp 230 2851 475
imp 379 441
imp 2853 83
imp 2854 83
all 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
= 261 320
imp 2861 83
imp 260 2862
imp 2863 83
imp 2864 83
all 2865
imp 2866 83
imp 2867 83
all 2868
imp 2869 83
subst 301 5 173 475 2785
= 7 148
imp 2872 83
all 2873
imp 2874 83
+ 2186 5
= 2876 116
imp 2877 83
all 2878
imp 2879 83
imp 2880 83
imp 2875 2881
imp 2882 83
imp 2883 83
all 2884
spec 255 1 475
spec 254 17 2886
= 7 203
imp 2888 83
all 2889
imp 2890 83
+ 2197 1
= 2892 320
imp 2893 83
imp 2891 2894
imp 2895 83
imp 2896 83
all 2897
imp 2898 83
imp 2899 83
all 2900
imp 2901 83
= 7 321
imp 2903 83
all 2904
imp 2905 83
+ 326 1
= 2907 954
imp 2908 83
imp 2906 2909
imp 2910 83
imp 2911 83
all 2912
imp 2913 83
imp 2914 83
all 2915
imp 2916 83
spec 2915 1 475
= 149 238
imp 2919 83
all 2920
imp 2921 83
imp 2922 2878
imp 2923 83
spec 2897 5 475
mp 2922 475 475
mp 2877 2926 475
intro 2927
mp 2924 2925 2928
intro 2929
mp 2899 2918 2930
intro 2931
mp 2917 475 2932
intro 2933
gen 2934
mp 2879 475 2935
intro 2936
dne 2937
intro 2938
mp 2880 475 475
intro 2940
intro 2941
mp 2882 475 2942
intro 2943
dne 2944
mp 2880 2939 2945
intro 2946
mp 2875 475 475
intro 2948
intro 2949
mp 2882 475 2950
intro 2951
dne 2952
mp 2875 2947 2953
intro 2954
mp 2883 2955 475
mp 2902 475 2956
intro 2957
gen 2958
mp 2885 2887 2959
intro 2960
dne 2961
subst 2870 173 5 2871 2962
mp 2860 475 2963
intro 2964
gen 2965
mp 176 2852 2966
intro 2967
dne 2968
intro 2969
gen 2970
gen 2971
mp 274 2850 2972
intro 2973
= 244 148
imp 2975 83
all 2976
imp 2977 83
imp 2978 83
imp 242 2979
imp 2980 83
imp 2981 83
all 2982
imp 2983 83
imp 254 2984
all 2985
= 2876 0
imp 2987 83
all 2988
imp 2989 83
imp 2990 83
imp 2875 2991
imp 2992 83
imp 2993 83
all 2994
imp 2995 83
ind 254
+ 58 0
= 2998 0
imp 2999 83
all 3000
imp 3001 83
imp 3002 83
imp 236 3003
imp 3004 83
spec 2994 0 475
spec 236 1 475
mp 236 475 3007
* 173 0
+ 3009 0
= 3010 0
spec 3000 0 475
* 6 0
+ 3013 0
= 3014 1
mul0 173
law 3016
add0 3009
law 3018
subst 3015 3009 0 3017 3019
mp 3011 3012 3020
intro 3021
mp 3002 3008 3022
intro 3023
mp 3005 3006 3024
intro 3025
mp 2996 2997 3026
+ 329 5
= 3028 238
imp 3029 83
all 3030
imp 3031 83
imp 3032 83
imp 2891 3033
imp 3034 83
imp 3035 83
all 3036
imp 3037 83
mp 248 475 475
intro 3039
intro 3040
mp 250 475 3041
intro 3042
dne 3043
* 321 1
+ 3045 5
= 3046 203
imp 3047 83
all 3048
imp 3049 83
imp 3050 83
imp 2906 3051
imp 3052 83
imp 3053 83
all 3054
imp 3055 83
= 6 238
imp 3057 83
s 148
+ 3059 1
= 3060 203
imp 3061 83
all 3062
imp 3063 83
+ 329 148
= 3065 238
imp 3066 83
all 3067
imp 3068 83
imp 3069 83
imp 3064 3070
imp 3071 83
spec 3054 6 475
= 149 203
imp 3074 83
all 3075
imp 3076 83
imp 990 83
s 238
+ 3079 1
= 3080 5
imp 3081 83
all 3082
imp 3083 83
imp 3078 3084
imp 1244 3085
spec 190 6 475
spec 3086 238 3087
mp 3077 3088 475
mp 3058 3089 475
mp 3064 475 3090
+ 243 6
= 3092 148
spec 3067 1 475
+ 326 148
= 3095 1
s 244
+ 326 17
s 3098
= 3099 173
refl 3097
law 3101
subst 3100 244 17 475 3102
addS 243 5
law 3104
subst 3096 3097 148 3103 3105
mp 3093 3094 3106
intro 3107
mp 3069 3091 3108
intro 3109
mp 3072 3073 3110
intro 3111
mp 3056 475 3112
intro 3113
+ 329 0
= 3115 238
imp 3116 83
all 3117
imp 3118 83
imp 3119 83
imp 2097 3120
imp 3121 83
spec 3054 0 475
spec 236 101 475
mp 2097 475 3124
* 238 173
+ 3126 0
= 3127 148
spec 3117 173 475
+ 2610 0
= 3130 1
+ 243 238
= 2453 1
+ 64 1
+ 64 148
= 3134 3135
= 1 203
= 1 148
refl 6
law 3139
subst 3138 6 238 475 3140
subst 3137 238 6 3141 1349
+ 58 6
refl 3143
law 3144
subst 3136 6 238 3142 3145
subst 3133 3092 148 3106 3146
mulS 238 1
law 3148
add0 3126
law 3150
subst 3131 3126 3132 3149 3151
subst 3131 3132 148 3147 3152
mp 3128 3129 3153
intro 3154
mp 3119 3125 3155
intro 3156
mp 3122 3123 3157
intro 3158
mp 3056 475 3159
intro 3160
mp 3058 3114 3161
intro 3162
dne 3163
mp 3056 475 3164
intro 3165
gen 3166
mp 247 3044 3167
intro 3168
dne 3169
intro 3170
mp 242 475 475
intro 3172
intro 3173
mp 250 475 3174
intro 3175
dne 3176
mp 242 3171 3177
mp 3038 475 3178
intro 3179
gen 3180
mp 253 475 3181
intro 3182
dne 3183
intro 3184
gen 3185
mp 2986 3027 3186
gen 3187
mp 256 2974 3188
intro 3189
gen 2823
mp 237 3190 3191
intro 3192
spec 178 1 475
mp 172 3194 2797
intro 3195
gen 3196
mp 232 3193 3197
intro 3198
* 203 17
+ 3200 1
= 3201 137
imp 3202 83
all 3203
imp 3204 83
= 215 3200
imp 3206 83
all 3207
imp 3208 83
s 1055
+ 3210 1
* 321 101
= 3211 3212
imp 3213 83
all 3214
imp 3215 83
+ 3212 1
= 3217 5
imp 3218 83
all 3219
imp 3220 83
= 3211 5
imp 3222 83
all 3223
imp 3224 83
imp 3221 3225
imp 3216 3226
* 954 116
s 3228
+ 3229 1
= 3230 17
imp 3231 83
all 3232
imp 3233 83
= 3230 5
imp 3235 83
all 3236
imp 3237 83
imp 97 3238
imp 3234 3239
all 3240
s 137
spec 114 3242 475
spec 3241 2197 3243
spec 3227 70 3244
+ 135 51
+ 3246 1
= 3247 3200
imp 3248 83
all 3249
imp 3250 83
= 215 3246
imp 3252 83
all 3253
imp 3254 83
+ 1055 51
= 3211 3256
imp 3257 83
all 3258
imp 3259 83
+ 3256 1
= 3261 5
imp 3262 83
all 3263
imp 3264 83
imp 3265 3225
imp 3260 3266
+ 137 51
spec 3241 3268 3243
spec 3267 2197 3269
= 3242 3268
= 214 1
imp 3272 3225
spec 99 3242 475
spec 3273 3268 3274
* 5 101
+ 51 3276
= 1 3246
= 3246 1
+ 3276 51
* 17 116
+ 3281 1
+ 1 3281
= 3282 3283
spec 15 3276 475
spec 3284 51 3285
+ 1 51
= 3246 3287
* 1 116
= 1461 3289
spec 66 101 475
spec 3290 5 3291
refl 3268
law 3293
subst 3288 137 3276 3292 3294
subst 3279 3280 3277 3286 3295
subst 3278 3268 3277 3296 3294
s 3276
+ 3281 51
= 1 3299
= 3299 1
+ 3276 0
s 3302
+ 3281 0
s 3304
= 3305 173
add0 3276
law 3307
refl 3303
law 3309
subst 3306 3302 3276 3308 3310
addS 3276 0
law 3312
subst 3301 3303 3298 3311 3313
refl 3280
law 3315
subst 3300 3280 3298 3314 3316
= 214 173
refl 3242
law 3319
subst 3318 137 3276 3292 3320
subst 3272 3298 3280 3317 3321
subst 3272 3280 3277 3286 3322
subst 3272 3277 3268 3297 3323
mp 3271 3275 3324
mp 3255 3270 3325
+ 135 17
+ 3327 1
= 3328 3200
imp 3329 83
all 3330
imp 3331 83
= 3247 3327
imp 3333 83
all 3334
imp 3335 83
+ 1055 101
= 3261 3337
imp 3338 83
all 3339
imp 3340 83
+ 3337 1
= 3342 5
imp 3343 83
all 3344
imp 3345 83
imp 3346 3265
imp 3341 3347
+ 3228 51
+ 3349 1
= 3350 17
imp 3351 83
all 3352
imp 3353 83
= 3350 5
imp 3355 83
all 3356
imp 3357 83
imp 97 3358
imp 3354 3359
all 3360
+ 137 5
spec 114 3268 475
spec 3361 3362 3363
spec 3348 2197 3364
= 136 135
imp 3366 83
all 3367
imp 3368 83
= 1056 1055
imp 3370 83
all 3371
imp 3372 83
+ 1055 5
= 3261 3374
imp 3375 83
all 3376
imp 3377 83
imp 230 3378
imp 3373 3379
+ 3228 1
= 3381 3228
imp 3382 83
all 3383
imp 3384 83
+ 3228 17
+ 3386 1
+ 3228 5
= 3387 3388
imp 3389 83
all 3390
imp 3391 83
imp 97 3392
imp 3385 3393
all 3394
* 1598 320
+ 3396 1
= 3397 101
imp 3398 83
all 3399
imp 3400 83
+ 3396 17
+ 3402 1
= 3403 124
imp 3404 83
all 3405
imp 3406 83
imp 97 3407
imp 3401 3408
all 3409
all 3410
spec 133 137 475
spec 3411 137 3412
spec 3395 51 3413
spec 3380 5 3414
spec 86 137 475
mp 3369 3415 3416
mp 213 3417 475
mp 3336 3365 3418
= 3362 2197
= 3327 1
imp 3421 3346
spec 99 3362 475
spec 3422 2197 3423
+ 5 3276
= 1 3200
= 3200 1
* 574 5
+ 51 116
* 3429 17
= 3430 1
+ 646 137
+ 623 135
= 3433 1
+ 5 137
+ 17 135
= 3436 25
refl 3435
law 3438
subst 3437 137 3276 3292 3439
+ 1 135
= 3433 3441
spec 56 5 475
refl 3432
law 3444
subst 3442 646 5 3443 3445
subst 3434 3435 3425 3440 3446
* 3429 1
+ 55 1461
= 3448 3449
* 590 1
+ 55 59
= 3451 3452
all 3453
spec 80 51 475
spec 3454 101 3455
spec 3450 5 3456
subst 3431 3432 3425 3447 3457
= 3200 1821
= 117 2280
spec 15 101 475
spec 3460 51 3461
= 1 462
= 462 1
+ 101 0
s 3465
+ 116 0
s 3467
= 3468 173
add0 101
law 3470
refl 3466
law 3472
subst 3469 3465 101 3471 3473
addS 101 0
law 3475
subst 3464 3466 238 3474 3476
refl 455
law 3478
subst 3463 455 238 3477 3479
subst 1312 455 574 3462 3480
refl 2197
law 3482
subst 3459 238 574 3481 3483
subst 3427 3428 3425 3458 3484
subst 3426 2197 3425 3485 3483
+ 3276 5
spec 3284 5 3285
= 3327 42
refl 3362
law 3490
subst 3489 137 3276 3292 3491
subst 3421 3487 3425 3488 3492
subst 3421 3425 2197 3486 3493
mp 3420 3424 3494
mp 3332 3419 3495
mp 3251 3326 3496
mp 3209 3245 3497
= 3217 356
imp 3499 83
all 3500
imp 3501 83
imp 110 3502
imp 1578 3503
= 2565 1092
imp 3505 83
all 3506
imp 3507 83
imp 97 3508
imp 1588 3509
all 3510
= 2646 137
imp 3512 83
all 3513
imp 3514 83
imp 97 3515
imp 1604 3516
all 3517
all 3518
spec 146 238 475
spec 3519 17 3520
spec 3511 5 3521
spec 3504 1 3522
mp 208 3523 475
mp 97 3524 475
mp 3205 3498 3525
intro 3526
intro 3527
intro 3528
gen 3529
gen 3530
gen 3531
gen 3532
mp 226 3199 3533
intro 3534
imp 2792 83
spec 190 1 475
spec 189 5 3537
imp 110 83
= 8 101
imp 3540 83
all 3541
imp 3542 83
imp 3539 3543
spec 186 5 475
spec 3544 1 3545
mp 180 3546 475
mp 184 3538 3547
imp 363 110
spec 99 5 475
spec 3549 1 3550
subst 2792 1 5 475 2794
mp 93 3551 3552
mp 97 475 3553
intro 3554
mp 3536 3548 3555
intro 3556
gen 3557
gen 3558
mp 202 3535 3559
intro 3560
= 149 17
imp 3562 83
all 3563
imp 3564 83
spec 161 5 475
= 341 17
imp 3567 83
all 3568
imp 3569 83
imp 97 1244
imp 3570 3571
= 204 17
imp 3573 83
all 3574
imp 3575 83
imp 97 2101
imp 3576 3577
all 3578
spec 114 6 475
spec 3579 1 3580
spec 3572 5 3581
imp 364 1244
imp 110 3583
spec 190 5 475
spec 3584 1 3585
mp 97 3586 475
mp 167 3587 475
mp 166 3582 3588
mp 184 3589 475
mp 3565 3566 3590
intro 3591
dne 3592
intro 3593
intro 3594
gen 3595
gen 3596
mp 195 3561 3597
intro 3598
mp 172 3194 475
spec 206 1 475
+ 203 5
= 3602 1
= 1 122
refl 124
law 3605
subst 3604 124 17 475 3606
subst 276 17 124 3607 2828
= 3602 117
+ 51 580
+ 101 173
+ 116 6
= 1 3612
= 3612 1
+ 101 209
+ 116 590
= 3616 1
+ 51 1402
= 3618 209
spec 3460 1 3461
refl 588
law 3621
subst 3619 102 580 3620 3622
+ 116 209
+ 51 117
= 3624 3625
+ 320 8
+ 5 1085
= 3627 3628
all 3629
spec 34 101 475
spec 3630 51 3631
spec 3626 1 3632
subst 3617 588 3610 3623 3633
= 3612 117
= 6 1
spec 15 1 475
spec 14 51 3637
= 1 775
= 775 1
+ 1 0
s 3641
= 994 173
add0 1
law 3644
refl 3642
law 3646
subst 3643 3641 1 3645 3647
addS 1 0
law 3649
subst 3640 3642 173 3648 3650
refl 3287
law 3652
subst 3639 3287 173 3651 3653
subst 3636 3287 209 3638 3654
refl 3611
law 3656
subst 3635 173 209 3655 3657
subst 3614 3615 3610 3634 3658
subst 3613 3611 3610 3659 3657
+ 3429 5
= 3661 1
+ 3429 1
= 3663 3625
spec 594 101 595
spec 3664 1 3665
subst 3662 588 3610 3623 3666
= 3602 13
refl 341
law 3669
subst 3668 238 574 3481 3670
subst 3603 587 3610 3667 3671
subst 3603 3610 3611 3660 3672
subst 3609 173 5 2871 3673
subst 3603 124 17 3608 3674
mp 3567 3601 3675
intro 3676
mp 208 475 3677
intro 3678
gen 3679
mp 176 3600 3680
intro 3681
dne 3682
mp 3570 475 3683
intro 3684
= 101 102
= 1 3465
add0 17
law 3688
refl 995
law 3690
subst 3687 995 17 3689 3691
subst 3686 0 1 2795 3692
subst 1869 25 5 475 3693
mp 37 475 3694
intro 3695
dne 3696
mp 3570 475 3697
intro 3698
mp 172 3685 3699
intro 3700
dne 3701
mp 3570 475 3702
intro 3703
gen 3704
mp 96 475 3705
intro 3706
dne 3707
intro 3708
intro 3709
gen 3710
gen 3711
mp 191 3599 3712
intro 3713
imp 166 83
= 8 148
imp 3716 83
all 3717
imp 3718 83
imp 3715 3719
all 3720
imp 186 3721
all 3722
imp 91 83
= 8 0
imp 3725 83
all 3726
imp 3727 83
imp 3724 3728
all 3729
ind 186
mp 91 475 2730
intro 3732
dne 3733
intro 3734
gen 3735
mp 3730 3731 3736
= 25 238
imp 3738 83
all 3739
imp 3740 83
= 8 203
imp 3742 83
all 3743
imp 3744 83
spec 155 1 475
spec 154 17 3746
= 117 5
imp 3748 83
all 3749
imp 3750 83
imp 3751 83
imp 3752 2175
spec 3753 1 475
imp 3751 2129
spec 155 17 475
spec 3755 1 3756
mp 110 3757 475
subst 2101 173 5 2871 3758
mp 3570 475 3759
intro 3760
mp 3539 3754 3761
mp 3543 3747 3762
subst 3745 173 5 2871 3763
mp 3741 475 3764
intro 3765
gen 3766
mp 176 3600 3767
intro 3768
dne 3769
mp 3719 475 3770
intro 3771
= 8 238
imp 3773 83
all 3774
imp 3775 83
spec 91 6 475
subst 3776 0 1 2795 3777
mp 3719 475 3778
intro 3779
mp 172 3772 3780
intro 3781
dne 3782
intro 3783
gen 3784
intro 3785
gen 3786
mp 3723 3737 3787
mp 187 3714 3788
intro 3789
= 173 0
imp 3791 83
= 6 173
imp 3793 83
all 3794
imp 3795 83
imp 3792 3796
imp 178 3797
all 3798
= 0 0
imp 3800 83
= 0 173
imp 3802 83
all 3803
imp 3804 83
imp 3801 3805
ind 178
mp 3800 475 1797
intro 3808
dne 3809
intro 3810
mp 3806 3807 3811
= 173 173
spec 3794 1 475
refl 173
law 3815
mp 3813 3814 3816
intro 3817
intro 3818
intro 3819
gen 3820
mp 3799 3812 3821
mp 179 3790 3822
intro 3823
mp 166 3582 475
spec 99 1 475
spec 98 5 3826
subst 301 5 1 475 2785
mp 2792 3827 3828
mp 184 3825 3829
mp 3565 3566 3830
intro 3831
intro 3832
gen 3833
gen 3834
mp 170 3824 3835
intro 3836
nz 1
law 3838
+ 5 173
= 3840 993
+ 1 6
= 3842 3641
= 6 0
imp 3843 3844
+ 1 148
= 3846 13
= 148 5
imp 3847 3848
all 3849
spec 46 173 475
spec 3850 0 3851
spec 3845 5 3852
+ 17 6
= 3854 1
+ 148 5
= 3856 1
= 1 995
refl 993
law 3859
subst 3858 993 5 999 3860
subst 3857 5 993 3861 475
+ 51 13
= 1 3856
+ 569 5
= 3865 1
+ 51 18
= 3867 209
spec 778 1 779
refl 592
law 3870
subst 3868 8 13 3869 3871
+ 569 1
= 3873 785
spec 594 5 595
spec 3874 1 3875
subst 3866 592 3863 3872 3876
= 3856 13
refl 7
law 3879
subst 3878 6 590 1009 3880
subst 3857 591 3863 3877 3881
subst 3864 7 3863 3882 3880
+ 5 209
+ 17 590
= 3885 1
spec 786 1 792
subst 3886 592 3863 3872 3887
= 3854 25
refl 3840
law 3890
subst 3889 173 209 3655 3891
subst 3855 3884 3863 3888 3892
subst 3855 3863 7 3883 3893
subst 3855 7 993 3862 3894
mp 3841 3853 3895
mp 3791 3839 3896
mp 83 475 3897
intro 3898
gen 3899
mp 159 475 3900
intro 3901
dne 3902
intro 3903
gen 3904
mp 162 3837 3905
intro 3906
spec 2164 1 475
= 1555 173
= 1 124
refl 25
law 3911
subst 3910 25 5 475 3912
subst 301 5 25 3913 2785
= 1555 1
+ 51 42
s 25
= 1 1556
= 1556 1
+ 42 51
+ 5 101
+ 3921 51
= 3922 1
+ 1 569
= 3884 592
spec 34 1 475
spec 33 51 3926
spec 3925 17 3927
+ 1 474
+ 5 455
= 3930 8
refl 3929
law 3932
subst 3931 474 569 583 3933
+ 3921 1
= 3935 788
spec 23 1 475
spec 22 17 3937
spec 3936 51 3938
subst 3923 3929 3924 3934 3939
subst 3923 3924 3916 3928 3940
s 42
= 1 3922
+ 42 0
s 3944
+ 3921 0
s 3946
= 3947 173
add0 42
law 3949
refl 3945
law 3951
subst 3948 3944 42 3950 3952
addS 42 0
law 3954
subst 3923 3945 3942 3953 3955
refl 3920
law 3957
subst 3943 3920 3942 3956 3958
= 1556 173
spec 581 1 582
refl 3917
law 3962
subst 3960 25 42 3961 3963
subst 3919 3942 3920 3959 3964
subst 3919 3920 3916 3941 3965
subst 3918 3917 3916 3966 3963
+ 574 5
= 3968 1
+ 51 124
= 3970 209
refl 785
law 3972
subst 3971 25 42 3961 3973
spec 589 1 596
subst 3969 785 3916 3974 3975
= 1555 13
= 238 1
= 455 1
= 3466 173
refl 996
law 3981
subst 3980 995 17 3689 3982
addS 17 0
law 3984
subst 3979 996 148 3983 3985
subst 834 474 148 3986 836
subst 3978 474 569 583 3987
refl 149
law 3989
subst 3977 148 569 3988 3990
subst 3915 3873 3916 3976 3991
subst 3915 3916 3917 3967 3992
subst 3909 25 5 3914 3993
mp 150 3908 3994
intro 3995
mp 2166 475 3996
intro 3997
gen 3998
mp 96 475 3999
intro 4000
dne 4001
intro 4002
gen 4003
gen 4004
mp 156 3907 4005
intro 4006
= 1056 135
imp 4008 83
all 4009
imp 4010 83
= 3381 1055
imp 4012 83
all 4013
imp 4014 83
+ 3276 1461
+ 1055 4016
= 4017 135
spec 4013 4016 475
+ 3281 64
+ 3228 4020
= 4021 1324
+ 954 17
= 1 4023
refl 1412
law 4025
subst 4024 1412 116 475 4026
subst 1699 116 1412 4027 2294
* 4023 5
+ 3281 4029
+ 3228 4030
* 4023 1
= 4031 4032
= 1 1402
refl 102
law 4035
subst 4034 102 17 475 4036
subst 276 17 102 4037 2828
= 4031 1
* 101 320
+ 3276 4040
+ 2347 4041
+ 64 4042
* 1412 102
* 4023 1402
= 1 4045
= 4045 1
+ 5 320
* 4048 580
+ 17 954
+ 5 116
* 4050 4051
= 4052 1
+ 64 3276
+ 2347 4040
+ 4054 4055
+ 1320 3281
* 5 954
* 116 954
+ 4058 4059
+ 4057 4060
= 4061 1
+ 3276 4055
+ 64 4063
+ 3281 4060
+ 1320 4065
= 4066 1332
+ 4058 1
+ 3281 4068
+ 4058 3282
= 4069 4070
+ 4040 8
+ 4040 1
+ 5 4073
= 4072 4074
all 4075
spec 34 3276 475
spec 4076 2347 4077
spec 4071 4040 4078
refl 4064
law 4080
subst 4067 4063 4042 4079 4081
+ 4057 1
+ 1320 3282
= 4083 4084
+ 1333 5
+ 4086 1
+ 1333 8
= 4087 4088
all 4089
spec 23 64 475
spec 4090 3276 4091
spec 4085 4055 4092
subst 4062 4064 4043 4082 4093
* 5 580
* 320 580
+ 4095 4096
* 17 4051
* 954 4051
+ 4098 4099
= 4100 1
+ 4054 4096
+ 4057 4099
= 4103 4083
= 4099 1
+ 1701 1055
+ 1915 3228
= 4107 1
+ 2347 1055
+ 4058 3228
= 4110 4068
* 954 1
* 1 954
= 4112 4113
spec 66 320 475
spec 4114 101 4115
refl 4109
law 4117
subst 4111 1055 4040 4116 4118
+ 1 3228
= 4107 4120
spec 4114 1 4115
refl 4106
law 4123
subst 4121 1701 2347 4122 4124
subst 4108 4109 4055 4119 4125
* 954 8
+ 1915 4112
= 4127 4128
* 1598 8
* 1598 1
+ 1943 4131
= 4130 4132
all 4133
spec 74 320 475
spec 4134 1 4135
spec 4129 101 4136
subst 4105 4106 4055 4126 4137
refl 4102
law 4139
subst 4104 4096 4055 4138 4140
+ 1 4099
= 4100 4142
= 4098 1
+ 59 3276
+ 69 3281
= 4146 3283
= 70 1821
spec 66 5 475
spec 4148 1 4149
refl 4145
law 4151
subst 4147 59 64 4150 4152
* 101 8
+ 137 282
= 4154 4155
all 4156
spec 74 5 475
spec 4157 1 4158
spec 72 101 4159
subst 4144 4145 4054 4153 4160
refl 4097
law 4162
subst 4143 4095 4054 4161 4163
subst 4101 4102 4056 4141 4164
* 4050 1
+ 70 4112
= 4166 4167
* 124 1
+ 282 59
= 4169 4170
all 4171
spec 80 5 475
spec 4172 320 4173
spec 4168 580 4174
subst 4053 4097 4056 4165 4175
subst 4053 4056 4043 4094 4176
* 4048 102
* 4050 1402
= 4179 4166
refl 4178
law 4181
subst 4180 102 580 3620 4182
* 1 1402
= 4045 4184
+ 1 954
= 1100 4186
spec 15 320 475
spec 4187 5 4188
refl 4044
law 4190
subst 4185 1412 4048 4189 4191
subst 4047 4178 4049 4183 4192
subst 4047 4049 4043 4177 4193
subst 4046 4044 4043 4194 4191
+ 2347 3276
+ 64 4196
+ 4040 4197
+ 4058 3281
+ 1320 4199
+ 4059 4200
= 4201 1
+ 4040 4196
+ 64 4203
+ 4059 4199
+ 1320 4205
= 4206 1332
= 4205 1
+ 4040 3276
+ 2347 4209
+ 4059 3281
+ 4058 4211
= 4212 4068
+ 4059 1
+ 1 4059
= 4214 4215
spec 15 4040 475
spec 4216 3276 4217
refl 4210
law 4219
subst 4213 4209 4041 4218 4220
+ 4059 4068
+ 4058 4214
= 4222 4223
* 320 1598
+ 4225 8
+ 4225 1
+ 5 4227
= 4226 4228
all 4229
spec 34 4040 475
spec 4230 2347 4231
spec 4224 3276 4232
subst 4208 4210 4042 4221 4233
refl 4204
law 4235
subst 4207 4203 4042 4234 4236
+ 4059 1332
+ 1320 4214
= 4238 4239
spec 4230 64 4231
spec 4240 4196 4241
subst 4202 4204 4043 4237 4242
* 1412 1
+ 3276 4244
+ 4040 4245
+ 4059 4030
= 4247 4214
= 4030 1
+ 64 2347
+ 3276 4250
+ 1320 4058
+ 3281 4252
= 4253 1
+ 3276 2347
+ 64 4255
+ 3281 4058
+ 1320 4257
= 4258 1332
spec 3284 2347 3285
refl 4256
law 4261
subst 4259 4255 4196 4260 4262
+ 3281 1332
= 4264 4084
spec 4076 64 4077
spec 4265 2347 4266
subst 4254 4256 4197 4263 4267
= 4030 3282
= 4029 1
* 4048 1
* 4050 5
= 4272 1
+ 59 1701
+ 69 1915
= 4275 1
+ 64 1701
+ 1320 1915
= 4278 1332
refl 4277
law 4280
subst 4279 1701 2347 4122 4281
+ 1 1915
= 4275 4283
refl 4274
law 4285
subst 4284 59 64 4150 4286
subst 4276 4277 4250 4282 4287
spec 4168 1 4174
subst 4273 4274 4250 4288 4289
= 4029 64
refl 4244
law 4292
subst 4291 1412 4048 4189 4293
subst 4270 4271 4250 4290 4294
refl 4245
law 4296
subst 4269 4244 4250 4295 4297
subst 4249 4251 4197 4268 4298
refl 4246
law 4300
subst 4248 4245 4197 4299 4301
+ 1 4030
= 4031 4303
+ 1055 4245
refl 4305
law 4306
subst 4304 1055 4040 4116 4307
subst 4039 4246 4198 4302 4308
subst 4039 4198 4043 4243 4309
subst 4039 4043 4044 4195 4310
subst 4033 102 17 4038 4311
subst 4022 1412 116 4028 4312
mp 4018 4019 4313
intro 4314
mp 4015 475 4315
intro 4316
gen 4317
mp 105 475 4318
intro 4319
dne 4320
mp 4011 475 4321
intro 4322
gen 4323
mp 120 475 4324
intro 4325
dne 4326
intro 4327
intro 4328
gen 4329
gen 4330
gen 4331
gen 4332
mp 147 4007 4333
intro 4334
+ 1522 1
= 4336 122
imp 4337 83
all 4338
imp 4339 83
+ 1541 1
= 4341 1522
imp 4342 83
all 4343
imp 4344 83
+ 1522 8
= 4346 122
spec 4343 8 475
+ 1541 18
= 4349 580
+ 4023 1
= 4349 4351
= 4349 1
+ 101 320
+ 5 4354
+ 1 4355
+ 1412 102
+ 4023 1402
= 1 4358
= 4358 1
+ 4048 580
+ 4050 4051
= 4362 1
+ 1 4354
+ 5 4364
spec 790 1 791
spec 32 4354 4366
+ 320 580
+ 5 4368
+ 954 4051
+ 17 4370
= 4371 25
= 4370 1
+ 1 1522
+ 5 1541
= 4375 8
spec 4187 101 4188
refl 4374
law 4378
subst 4376 1522 4354 4377 4379
+ 954 8
+ 5 1100
= 4381 4382
+ 1598 8
+ 1598 1
+ 5 4385
= 4384 4386
all 4387
spec 34 320 475
spec 4388 1 4389
spec 4383 101 4390
subst 4373 4374 4364 4380 4391
refl 4369
law 4393
subst 4372 4368 4364 4392 4394
+ 4050 1
+ 17 1100
= 4396 4397
+ 124 1
= 4399 787
all 4400
spec 23 5 475
spec 4401 320 4402
spec 4398 580 4403
subst 4363 4369 4365 4395 4404
subst 4363 4365 4356 4367 4405
+ 4048 102
+ 4050 1402
= 4408 4396
refl 4407
law 4410
subst 4409 102 580 3620 4411
+ 1 1402
= 4358 4413
refl 4357
law 4415
subst 4414 1412 4048 4189 4416
subst 4360 4407 4361 4412 4417
subst 4360 4361 4356 4406 4418
subst 4359 4357 4356 4419 4416
+ 4354 13
+ 116 954
+ 5 17
+ 4422 4423
= 4424 1
+ 1 4048
+ 101 4426
+ 5 4050
+ 116 4428
= 4429 1
+ 101 4048
+ 1 4431
+ 116 4050
+ 5 4433
= 4434 8
+ 116 25
+ 17 117
= 4436 4437
spec 3630 5 3631
spec 4438 320 4439
refl 4432
law 4441
subst 4435 4431 4355 4440 4442
+ 116 8
+ 5 117
= 4444 4445
spec 3630 1 3631
spec 4446 4048 4447
subst 4430 4432 4356 4443 4448
+ 320 13
+ 101 4450
+ 954 4423
+ 116 4452
= 4453 117
= 4452 1
+ 1 1412
+ 5 4023
= 4457 8
refl 4456
law 4459
subst 4458 1412 4048 4189 4460
spec 4383 5 4390
subst 4455 4456 4426 4461 4462
refl 4451
law 4464
subst 4454 4450 4426 4463 4465
+ 4422 1
+ 116 1100
= 4467 4468
+ 1412 1
= 4470 3627
all 4471
spec 23 101 475
spec 4472 320 4473
spec 4469 13 4474
subst 4425 4451 4427 4466 4475
subst 4425 4427 4356 4449 4476
+ 4354 8
+ 4422 18
= 4479 4467
refl 4478
law 4481
subst 4480 8 13 3869 4482
+ 1 18
= 4349 4484
refl 4346
law 4486
subst 4485 1522 4354 4377 4487
subst 4353 4478 4421 4483 4488
subst 4353 4421 4356 4477 4489
subst 4353 4356 4357 4420 4490
subst 4352 102 17 4038 4491
subst 4350 1412 116 4028 4492
mp 4347 4348 4493
intro 4494
mp 4345 475 4495
intro 4496
gen 4497
mp 105 475 4498
intro 4499
dne 4500
mp 4340 475 4501
intro 4502
gen 4503
mp 120 475 4504
intro 4505
dne 4506
intro 4507
intro 4508
gen 4509
gen 4510
gen 4511
gen 4512
mp 134 4335 4513
intro 4514
= 117 17
imp 4516 83
all 4517
imp 4518 83
= 4444 17
spec 2147 8 475
+ 320 18
= 4522 1
= 4522 13
+ 320 17
= 1 4525
refl 1402
law 4527
subst 4526 1402 101 475 4528
refl 101
law 4530
subst 1632 101 1402 4529 4531
+ 1 4051
+ 1402 1
+ 4525 5
= 1 4535
= 4535 1
+ 4051 1
+ 17 320
+ 4539 5
= 4540 1
+ 5 2280
spec 32 116 4366
+ 17 1412
= 4544 25
= 1085 2283
spec 15 116 475
spec 4546 1 4547
refl 4445
law 4549
subst 4545 117 2280 4548 4550
+ 4539 1
+ 17 1085
= 4552 4553
spec 4401 116 4402
spec 4554 1 4555
subst 4541 4445 4542 4551 4556
subst 4541 4542 4533 4543 4557
= 4535 13
spec 4546 5 4547
refl 4534
law 4561
subst 4559 1402 4051 4560 4562
subst 4537 4538 4533 4558 4563
subst 4536 4534 4533 4564 4562
+ 116 13
+ 320 4423
= 4567 1
+ 5 4525
= 4569 8
refl 4413
law 4571
subst 4570 1402 4051 4560 4572
all 4383
spec 34 116 475
spec 4574 1 4575
spec 3629 5 4576
subst 4568 4413 4533 4573 4577
= 4522 1085
refl 4444
law 4580
subst 4579 8 13 3869 4581
subst 4523 4566 4533 4578 4582
subst 4523 4533 4534 4565 4583
subst 4524 1402 101 4532 4584
subst 4523 102 17 4038 4585
mp 4520 4521 4586
intro 4587
mp 2149 475 4588
intro 4589
gen 4590
mp 105 475 4591
intro 4592
dne 4593
mp 4519 475 4594
intro 4595
gen 4596
mp 105 475 4597
intro 4598
dne 4599
intro 4600
intro 4601
gen 4602
gen 4603
gen 4604
mp 115 4515 4605
intro 4606
= 993 1
spec 95 0 475
= 995 1
subst 4610 5 1 475 999
mp 4608 4609 4611
intro 4612
intro 4613
gen 4614
gen 4615
mp 100 4607 4616
intro 4617
spec 89 1 475
mp 3 4619 1817
intro 4620
gen 4621
mp 92 4618 4622
intro 4623
= 3641 1
spec 84 0 475
mp 4625 4626 3645
intro 4627
gen 4628
mp 87 4624 4629
intro 4630
* 1409 5
= 4632 1
* 1 18
* 5 1409
= 4635 1
+ 1821 64
+ 3276 1320
= 4638 1
+ 70 64
+ 137 1320
= 4641 439
spec 66 1 475
spec 65 5 4643
refl 4640
law 4645
subst 4642 64 59 4644 4646
= 4638 1321
spec 65 17 4643
refl 4637
law 4650
subst 4648 1821 70 4649 4651
subst 4639 4640 77 4647 4652
* 5 102
+ 3276 59
= 4654 4655
spec 74 1 475
spec 73 17 4657
spec 4656 5 4658
subst 4636 4637 77 4653 4659
* 1409 1
* 1 1409
= 4661 4662
spec 66 18 475
spec 4663 1 4664
subst 4633 4634 77 4660 4665
gen 4666
gen 4667
gen 4668
mp 81 4631 4669
intro 4670
* 17 3840
* 17 173
+ 69 4673
= 4672 4674
imp 72 4675
all 4676
* 5 3641
* 5 0
+ 59 4679
= 4678 4680
ind 72
* 17 993
= 4683 1
= 69 1
+ 59 0
+ 69 0
= 4687 261
* 17 0
= 1 4689
mul0 5
law 4691
refl 4679
law 4693
subst 4690 4679 0 4692 4694
refl 4686
law 4696
subst 4688 0 4679 4695 4697
= 1 4687
add0 59
law 4700
subst 4699 4686 59 4701 4697
subst 4685 4686 4680 4698 4702
= 4683 70
refl 4678
law 4705
subst 4704 3641 1 3645 4706
subst 4684 59 4680 4703 4707
mp 4681 4682 4708
* 101 3854
= 4710 1
* 17 9
s 18
* 101 4713
= 4714 1
+ 68 17
* 101 18
+ 4717 101
= 4718 1
+ 71 17
+ 380 137
+ 4721 101
= 4722 1
+ 70 17
+ 69 4724
+ 137 101
+ 380 4726
= 4727 381
* 101 6
= 1 4729
mulS 17 1
law 4731
refl 4673
law 4733
subst 4730 4673 4724 4732 4734
refl 4725
law 4736
subst 4728 4724 4673 4735 4737
+ 4721 1
+ 380 439
= 4739 4740
+ 1877 1
+ 346 8
= 4742 4743
all 4744
spec 23 69 475
spec 4745 70 4746
spec 4741 17 4747
subst 4723 4725 4674 4738 4748
= 4718 580
refl 4716
law 4751
subst 4750 68 71 475 4752
subst 4719 4720 4674 4749 4753
mulS 17 8
law 4755
subst 4715 4716 4674 4754 4756
= 4710 282
addS 5 1
law 4759
refl 4672
law 4761
subst 4758 3840 9 4760 4762
subst 4711 4712 4674 4757 4763
intro 4764
gen 4765
mp 4677 4709 4766
gen 4767
gen 4768
mp 75 4671 4769
intro 4770
* 5 173
* 173 5
= 4772 4773
imp 65 4774
all 4775
* 1 0
= 4777 48
ind 65
= 4679 1
= 1 1819
spec 49 1 475
refl 48
law 4783
subst 4781 48 0 4782 4784
mul0 1
law 4786
subst 4780 0 48 4785 4787
mp 4778 4779 4788
= 429 1
+ 59 5
+ 69 17
= 4792 1
+ 64 5
* 6 17
= 1 4795
spec 62 1 475
spec 61 5 4797
refl 4773
law 4799
subst 4796 4773 4794 4798 4800
= 4792 42
refl 4791
law 4803
subst 4802 59 64 475 4804
subst 4793 4794 4773 4801 4805
mulS 5 1
law 4807
subst 4790 4791 4773 4806 4808
intro 4809
gen 4810
mp 4776 4789 4811
gen 4812
mp 67 4771 4813
intro 4814
* 6 173
+ 4772 173
= 4816 4817
imp 61 4818
all 4819
+ 4777 0
= 3009 4821
ind 61
= 3013 1
+ 4679 0
= 1 4825
add0 4777
law 4827
refl 4821
law 4829
subst 4826 4821 4777 4828 4830
= 1 4679
refl 4777
law 4833
subst 4832 4777 0 4787 4834
subst 1788 4777 4821 4831 4835
subst 4824 0 4821 4836 3017
mp 4822 4823 4837
* 148 6
= 4839 1
+ 2183 148
= 4841 1
+ 60 6
+ 69 5
+ 4844 148
= 4845 1
+ 60 5
s 4847
+ 4844 17
s 4849
= 4850 1
+ 4791 1
s 4852
+ 4792 5
s 4854
= 4855 1
+ 4791 173
+ 4792 6
= 4858 3842
= 1 429
refl 4772
law 4861
subst 4860 4772 4791 4808 4862
refl 4857
law 4864
subst 4859 4791 4772 4863 4865
= 1 4858
addS 4791 1
law 4868
subst 4867 4857 4853 4869 4865
subst 4856 4857 4817 4866 4870
= 4850 173
+ 4844 1
+ 261 5
= 4873 4874
+ 1318 1
+ 381 5
= 4876 4877
all 4878
spec 29 59 475
spec 4879 1 4880
spec 4875 5 4881
refl 4848
law 4883
subst 4872 4847 4852 4882 4884
subst 4851 4853 4817 4871 4885
addS 60 5
law 4887
subst 4846 4848 4817 4886 4888
= 4841 3846
subst 4890 58 60 475 3145
subst 4842 4843 4817 4889 4891
mulS 6 1
law 4893
subst 4840 3143 4817 4892 4894
intro 4895
gen 4896
mp 4820 4838 4897
gen 4898
mp 63 4815 4899
intro 4900
* 51 173
= 4902 173
imp 56 4903
all 4904
* 51 0
= 4906 0
ind 56
mul0 51
law 4909
mp 4907 4908 4910
* 51 6
= 4912 1
+ 55 51
+ 646 51
= 4915 1
+ 55 0
s 4917
+ 646 0
s 4919
= 4920 1
s 55
s 646
= 4923 173
refl 4922
law 4925
subst 4924 55 1 475 4926
= 4920 173
add0 55
law 4929
refl 4918
law 4931
subst 4928 4917 55 4930 4932
subst 4921 4922 173 4927 4933
addS 55 0
law 4935
subst 4916 4918 173 4934 4936
mulS 51 1
law 4938
subst 4913 4914 173 4937 4939
intro 4940
gen 4941
mp 4905 4911 4942
mp 57 4901 4943
intro 4944
* 5 51
= 4946 1
+ 4777 1
+ 4679 5
= 4949 1
= 4949 13
refl 4948
law 4952
subst 4951 4777 0 4787 4953
subst 4950 2 1 1817 4954
mulS 1 0
law 4956
subst 4947 4948 1 4955 4957
gen 4958
mp 54 4945 4959
intro 4960
* 0 173
= 4962 0
imp 49 4963
all 4964
* 0 0
= 4966 0
ind 49
mul0 0
law 4969
mp 4967 4968 4970
* 0 6
= 4972 1
+ 48 0
+ 1819 0
= 4975 1
add0 48
law 4977
subst 4976 48 0 475 4978
mulS 0 1
law 4980
subst 4973 4974 0 4979 4981
intro 4982
gen 4983
mp 4965 4971 4984
mp 50 4961 4985
intro 4986
= 102 25
= 101 17
imp 4988 4989
= 117 8
imp 4991 1896
all 4992
spec 40 17 475
spec 4993 5 4994
spec 4990 1 4995
= 124 1
= 3921 1
spec 14 5 3637
subst 4998 13 8 4999 475
subst 4997 42 8 5000 3961
mp 36 4996 5001
intro 5002
gen 5003
gen 5004
gen 5005
mp 47 4987 5006
intro 5007
+ 17 173
= 5009 3840
imp 5010 37
imp 38 5011
all 5012
= 993 3641
imp 5014 93
ind 38
subst 4610 3641 1 3645 475
subst 363 993 1 5017 3861
intro 5018
mp 5015 5016 5019
= 3917 9
inj 25 8
law 5022
+ 101 6
= 5024 1
subst 5025 3840 9 4760 475
= 1 5024
addS 17 1
law 5028
refl 5009
law 5030
subst 5027 5009 3917 5029 5031
subst 3919 5009 9 5026 5032
mp 5021 5023 5033
mp 36 475 5034
intro 5035
intro 5036
gen 5037
mp 5013 5020 5038
gen 5039
gen 5040
mp 41 5008 5041
intro 5042
+ 101 18
= 5044 1
+ 1409 5
= 5046 1
+ 4423 1
+ 17 101
+ 5049 1
+ 17 102
= 5050 5051
spec 4401 17 4402
spec 5052 1 5053
= 5046 13
spec 581 5 582
refl 19
law 5057
subst 5055 18 4423 5056 5058
subst 5047 5048 31 5054 5059
= 1 5046
+ 1409 1
+ 101 25
= 5062 5063
= 4534 4444
all 5065
spec 23 17 475
spec 5066 5 5067
spec 5064 1 5068
subst 5061 19 20 5069 5058
subst 5045 19 31 5060 5070
gen 5071
gen 5072
gen 5073
mp 35 5043 5074
intro 5075
+ 17 13
+ 124 17
= 1 5078
spec 5066 1 5067
spec 4400 5 5080
refl 26
law 5082
subst 5079 26 5077 5081 5083
= 5044 102
refl 20
law 5086
subst 5085 8 13 3869 5087
subst 5045 5077 26 5084 5088
subst 5047 20 26 5089 5069
gen 5090
gen 5091
gen 5092
mp 30 5076 5093
intro 5094
+ 18 173
+ 17 3840
= 5096 5097
imp 21 5098
all 5099
+ 8 0
+ 5 3641
= 5101 5102
ind 21
+ 18 0
= 5105 1
= 18 25
= 1 993
refl 3641
law 5109
subst 5108 3641 1 3645 5110
refl 8
law 5112
subst 5107 1 3641 5111 5113
add0 8
law 5115
subst 5106 8 5102 5114 5116
mp 5103 5104 5117
+ 1409 6
= 5119 1
s 19
s 5046
= 5122 1
s 20
s 5044
= 5125 1
+ 17 9
+ 101 4713
= 5128 102
= 1 3854
subst 5130 3840 9 4760 3891
refl 5127
law 5132
subst 5129 9 3840 5131 5133
= 1 5128
addS 17 8
law 5136
subst 5135 5127 5124 5137 5133
subst 5126 5127 5097 5134 5138
= 5122 173
refl 5121
law 5141
subst 5140 19 20 475 5142
subst 5123 5124 5097 5139 5143
addS 18 1
law 5145
subst 5120 5121 5097 5144 5146
intro 5147
gen 5148
mp 5100 5118 5149
gen 5150
gen 5151
mp 24 5095 5152
intro 5153
+ 173 5
= 3840 5155
imp 14 5156
all 5157
= 3641 2
ind 14
+ 0 5
= 1 5161
refl 2
law 5163
subst 5162 2 1 1817 5164
subst 4608 1 2 5165 3645
mp 5159 5160 5166
= 4713 1
s 13
+ 6 17
= 1 5170
spec 11 1 475
spec 10 5 5172
refl 5155
law 5174
subst 5171 5155 5169 5173 5175
= 4713 173
refl 9
law 5178
subst 5177 8 13 475 5179
subst 5168 5169 5155 5176 5180
subst 3855 9 5155 5181 4760
intro 5182
gen 5183
mp 5158 5167 5184
gen 5185
mp 16 5154 5186
intro 5187
+ 6 173
s 3840
= 5189 5190
imp 10 5191
all 5192
+ 173 0
= 5194 3642
ind 10
+ 6 0
= 5197 1
subst 3793 1 3641 5111 3816
add0 173
law 5200
subst 5198 173 3642 5199 5201
mp 5195 5196 5202
+ 148 6
= 5204 1
s 7
s 3856
= 5207 1
s 9
s 4713
= 5210 173
refl 5209
law 5212
subst 5211 9 3840 5131 5213
= 5207 173
refl 5206
law 5216
subst 5215 7 9 475 5217
subst 5208 5209 5190 5214 5218
addS 6 1
law 5220
subst 5205 5206 5190 5219 5221
intro 5222
gen 5223
mp 5193 5203 5224
gen 5225
mp 12 5188 5226
intro 5227
+ 0 173
= 5229 173
imp 3 5230
all 5231
+ 0 0
= 5233 0
ind 3
add0 0
law 5236
mp 5234 5235 5237
+ 0 6
= 5239 1
s 2
s 5161
= 5242 173
refl 5241
law 5244
subst 5243 2 1 475 5245
addS 0 1
law 5247
subst 5240 5241 173 5246 5248
intro 5249
gen 5250
mp 5232 5238 5251
mp 4 5228 5252"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((n1 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n1 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((n1 + (Nat.succ (Nat.succ 0))) * n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (n0 + (Nat.succ 0))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 + (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (n1 + (Nat.succ (Nat.succ 0))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n1 + (Nat.succ (Nat.succ 0))))) ∧ ((((n1 + (Nat.succ (Nat.succ 0))) * n2) + n3) = (n0 + (Nat.succ 0))))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (n0 + (Nat.succ 0)))))))) :=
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
