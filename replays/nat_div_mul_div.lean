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
v n4
z
= 15 16
= 0 16
imp 17 18
s 16
+ 20 1
v n5
= 21 22
imp 23 5
all 24
imp 25 5
s 3
+ 27 1
v n6
= 28 29
imp 30 5
all 31
imp 32 5
* 22 9
+ 34 1
= 35 15
imp 36 5
imp 33 37
imp 38 5
imp 39 5
all 40
imp 41 5
imp 26 42
imp 43 5
imp 19 44
imp 45 5
= 22 16
= 3 16
imp 47 48
= 21 29
imp 50 5
all 51
imp 52 5
v n7
= 28 54
imp 55 5
all 56
imp 57 5
* 29 0
+ 59 1
= 60 22
imp 61 5
imp 58 62
imp 63 5
imp 64 5
all 65
imp 66 5
imp 53 67
imp 68 5
imp 49 69
imp 70 5
= 1 16
imp 47 72
* 29 3
+ 74 1
= 75 15
imp 76 5
imp 58 77
imp 78 5
imp 79 5
all 80
imp 81 5
imp 53 82
imp 83 5
imp 73 84
imp 85 5
* 0 3
= 87 1
imp 86 88
imp 71 89
imp 46 90
all 91
all 92
all 93
imp 14 94
imp 8 95
all 96
all 97
all 98"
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
= 7 17
imp 221 86
all 222
imp 223 86
imp 183 224
all 225
all 226
s 119
+ 228 1
v n5
s 230
= 229 231
imp 232 86
all 233
imp 234 86
* 228 5
+ 236 104
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 187
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 104
+ 251 1
= 252 230
imp 253 86
all 254
imp 255 86
* 119 104
+ 257 17
= 258 230
imp 259 86
imp 256 260
imp 261 86
= 7 230
imp 263 86
all 264
imp 265 86
* 119 5
+ 267 1
= 268 230
imp 269 86
imp 266 270
imp 271 86
= 104 5
= 17 1
imp 274 86
imp 273 275
imp 276 86
imp 272 277
imp 262 278
all 279
all 280
all 281
all 282
all 283
all 284
= 17 0
= 5 0
imp 286 287
= 214 104
imp 289 86
all 290
imp 291 86
= 7 119
imp 293 86
all 294
imp 295 86
* 104 17
+ 297 1
= 298 119
imp 299 86
imp 296 300
imp 301 86
imp 302 86
all 303
imp 304 86
imp 292 305
imp 306 86
imp 288 307
imp 308 86
imp 286 174
+ 140 1
= 311 119
imp 312 86
imp 296 313
imp 314 86
imp 315 86
all 316
imp 317 86
imp 292 318
imp 319 86
imp 310 320
imp 321 86
imp 322 96
imp 309 323
all 324
all 325
all 326
all 327
= 7 104
imp 329 86
all 330
imp 331 86
+ 66 1
= 333 104
imp 334 86
imp 332 335
imp 336 86
imp 337 309
all 338
all 339
all 340
all 341
* 104 1
= 343 17
imp 344 86
all 345
imp 346 86
= 311 17
imp 348 86
imp 296 349
imp 350 86
imp 351 86
all 352
imp 353 86
imp 292 354
imp 355 86
imp 310 356
imp 357 86
= 67 5
imp 358 359
imp 347 360
all 361
all 362
all 363
imp 359 86
all 365
imp 366 86
= 343 5
imp 368 86
all 369
imp 370 86
imp 367 371
imp 347 372
all 373
all 374
all 375
= 0 0
imp 377 174
= 214 0
imp 379 86
all 380
imp 381 86
= 7 0
imp 383 86
all 384
imp 385 86
* 0 5
+ 387 1
= 388 17
imp 389 86
imp 386 390
imp 391 86
imp 392 86
all 393
imp 394 86
imp 382 395
imp 396 86
imp 378 397
imp 398 86
imp 399 174
all 400
all 401
= 230 0
imp 403 86
= 66 1
hyp
v n6
= 407 176
imp 408 86
all 409
spec 181 230 406
mp 404 411 406
= 297 5
* 297 176
= 414 204
* 257 176
= 416 203
= 257 17
imp 417 418
* 230 119
* 420 176
= 421 204
= 420 5
imp 422 423
all 424
spec 212 297 406
spec 425 5 426
spec 419 1 427
* 257 1
= 429 67
v n7
* 257 431
= 432 1
* 407 17
* 434 104
* 5 407
* 431 104
* 437 119
= 438 1
* 230 104
* 407 119
= 441 1
= 230 1
* 407 5
* 431 1
* 1 431
= 445 446
spec 63 407 406
spec 447 5 448
* 431 17
= 1 450
= 407 0
imp 452 287
= 214 431
imp 454 86
all 455
imp 456 86
v n8
= 7 458
imp 459 86
all 460
imp 461 86
+ 450 1
= 463 230
imp 464 86
imp 462 465
imp 466 86
imp 467 86
all 468
imp 469 86
imp 457 470
imp 471 86
imp 453 472
imp 473 86
= 445 230
imp 475 86
all 476
imp 477 86
* 458 1
= 479 407
imp 480 86
all 481
imp 482 86
= 431 0
imp 484 174
= 214 458
imp 486 86
all 487
imp 488 86
v n9
= 7 490
imp 491 86
all 492
imp 493 86
* 458 5
+ 495 1
= 496 407
imp 497 86
imp 494 498
imp 499 86
imp 500 86
all 501
imp 502 86
imp 489 503
imp 504 86
imp 485 505
imp 506 86
imp 507 475
imp 483 508
* 490 1
= 510 17
imp 511 86
all 512
imp 513 86
= 458 0
imp 515 174
= 214 490
imp 517 86
all 518
imp 519 86
v n10
= 7 521
imp 522 86
all 523
imp 524 86
* 490 5
+ 526 1
= 527 17
imp 528 86
imp 525 529
imp 530 86
imp 531 86
all 532
imp 533 86
imp 520 534
imp 535 86
imp 516 536
imp 537 86
= 479 5
imp 538 539
imp 514 540
all 541
spec 363 407 406
spec 542 119 543
spec 509 5 544
* 407 1
= 546 230
imp 547 86
all 548
imp 549 86
= 445 407
imp 551 86
all 552
imp 553 86
= 479 431
imp 555 86
all 556
imp 557 86
= 445 5
imp 559 86
all 560
imp 561 86
imp 539 86
all 563
imp 564 86
imp 562 565
imp 558 566
= 510 5
imp 568 86
all 569
imp 570 86
imp 367 571
imp 514 572
all 573
spec 375 407 406
spec 574 230 575
spec 567 119 576
mp 554 577 406
mp 550 578 406
mp 478 545 579
mp 474 580 406
refl 444
law 582
subst 451 444 119 581 583
subst 443 444 436 449 584
= 104 0
imp 403 586
= 214 407
imp 588 86
all 589
imp 590 86
= 7 431
imp 592 86
all 593
imp 594 86
+ 441 1
= 596 230
imp 597 86
imp 595 598
imp 599 86
imp 600 86
all 601
imp 602 86
imp 591 603
imp 604 86
imp 587 605
imp 606 86
imp 452 174
* 431 5
+ 609 1
= 610 407
imp 611 86
imp 462 612
imp 613 86
imp 614 86
all 615
imp 616 86
imp 457 617
imp 618 86
imp 608 619
imp 620 86
imp 621 547
imp 554 622
= 479 17
imp 624 86
all 625
imp 626 86
= 496 17
imp 628 86
imp 494 629
imp 630 86
imp 631 86
all 632
imp 633 86
imp 489 634
imp 635 86
imp 485 636
imp 637 86
imp 638 559
imp 627 639
all 640
spec 363 230 406
spec 641 119 642
spec 623 104 643
mp 550 644 406
mp 607 645 406
subst 442 119 436 585 646
* 1 119
= 438 648
imp 452 286
+ 437 1
= 651 407
imp 652 86
imp 462 653
imp 654 86
imp 655 86
all 656
imp 657 86
imp 457 658
imp 659 86
imp 650 660
imp 661 86
= 496 431
imp 663 86
imp 494 664
imp 665 86
imp 666 86
all 667
imp 668 86
imp 489 669
imp 670 86
imp 485 671
imp 672 86
imp 673 551
imp 558 674
spec 542 230 543
spec 675 17 676
mp 554 677 406
mp 662 678 406
refl 435
law 680
subst 649 434 230 679 681
subst 439 440 436 647 682
* 104 407
* 17 684
= 1 438
* 17 407
* 687 104
* 104 431
* 689 119
= 690 1
* 407 104
* 17 692
* 431 119
* 104 694
= 695 343
spec 447 104 448
refl 693
law 698
subst 696 692 684 697 699
* 689 1
* 104 445
= 701 702
* 267 1
* 119 56
= 704 705
all 706
spec 83 17 406
spec 707 407 708
spec 703 104 709
subst 691 693 685 700 710
spec 447 17 448
subst 649 434 687 712 681
subst 439 688 685 711 713
subst 686 435 685 714 681
* 17 104
* 716 407
* 104 119
* 718 1
* 119 1
* 104 720
= 719 721
spec 707 104 708
spec 722 407 723
= 432 446
= 720 648
spec 63 104 406
spec 726 17 727
* 297 407
refl 729
law 730
subst 725 297 716 728 731
subst 433 717 685 724 732
subst 433 685 435 715 733
subst 433 435 436 683 734
subst 430 407 176 406 735
mp 415 428 736
mp 413 406 737
intro 738
gen 739
mp 410 412 740
intro 741
dne 742
mp 405 406 743
intro 744
= 297 1
* 17 0
* 104 0
= 748 1
= 1 5
= 388 119
imp 751 86
imp 386 752
imp 753 86
imp 754 86
all 755
imp 756 86
imp 382 757
imp 758 86
imp 378 759
imp 760 86
= 388 230
imp 762 86
imp 386 763
imp 764 86
imp 765 86
all 766
imp 767 86
imp 382 768
imp 769 86
imp 378 770
imp 771 86
imp 772 174
spec 401 104 406
spec 773 1 774
imp 174 287
* 5 17
+ 777 1
= 778 230
imp 779 86
imp 224 780
imp 781 86
imp 782 86
all 783
imp 784 86
imp 218 785
imp 786 86
imp 776 787
imp 788 86
subst 789 230 0 406 406
mp 761 775 790
refl 1
law 792
subst 750 1 0 791 793
mul0 17
law 795
subst 749 0 1 794 796
= 297 343
imp 377 287
* 0 17
+ 800 1
= 801 230
imp 802 86
imp 386 803
imp 804 86
imp 805 86
all 806
imp 807 86
imp 382 808
imp 809 86
imp 799 810
imp 811 86
= 388 407
imp 813 86
imp 386 814
imp 815 86
imp 816 86
all 817
imp 818 86
imp 382 819
imp 820 86
imp 378 821
imp 822 86
imp 823 174
spec 401 119 406
spec 824 5 825
imp 174 286
* 5 104
+ 828 1
= 829 407
imp 830 86
imp 224 831
imp 832 86
imp 833 86
all 834
imp 835 86
imp 218 836
imp 837 86
imp 827 838
imp 839 86
subst 840 230 0 406 406
mp 812 826 841
refl 66
law 843
subst 798 5 0 842 844
subst 746 747 1 797 845
mp 405 406 846
intro 847
mp 404 745 848
intro 849
dne 850
intro 851
intro 852
intro 853
gen 854
gen 855
gen 856
intro 857
intro 858
gen 859
gen 860
gen 861
intro 862
mp 378 406 406
intro 864
intro 865
mp 398 406 866
intro 867
dne 868
refl 0
law 870
mp 377 869 871
intro 872
gen 873
gen 874
mp 402 863 875
intro 876
= 720 17
imp 878 86
all 879
imp 880 86
* 230 1
= 882 104
imp 883 86
all 884
imp 885 86
= 705 17
spec 884 56 406
* 230 66
= 889 1
* 230 17
* 891 5
= 892 1
= 892 61
refl 704
law 895
subst 894 267 104 406 896
subst 893 343 17 406 897
= 1 892
* 891 1
* 230 67
= 900 901
* 444 1
* 407 56
= 903 904
all 905
spec 83 119 406
spec 906 5 907
spec 902 1 908
subst 899 704 705 909 896
subst 890 704 17 898 910
mp 887 888 911
intro 912
mp 886 406 913
intro 914
gen 915
mp 346 406 916
intro 917
dne 918
mp 881 406 919
intro 920
gen 921
mp 346 406 922
intro 923
dne 924
intro 925
intro 926
gen 927
gen 928
gen 929
mp 376 877 930
intro 931
= 140 17
imp 586 86
= 138 1
= 138 720
imp 586 174
= 214 119
imp 938 86
all 939
imp 940 86
= 268 104
imp 942 86
imp 266 943
imp 944 86
imp 945 86
all 946
imp 947 86
imp 941 948
imp 949 86
imp 937 950
imp 951 86
imp 586 287
= 139 104
imp 954 86
imp 266 955
imp 956 86
imp 957 86
all 958
imp 959 86
imp 941 960
imp 961 86
imp 953 962
imp 963 86
= 119 0
imp 965 286
= 214 230
imp 967 86
all 968
imp 969 86
= 7 407
imp 971 86
all 972
imp 973 86
+ 440 1
= 975 119
imp 976 86
imp 974 977
imp 978 86
imp 979 86
all 980
imp 981 86
imp 970 982
imp 983 86
imp 966 984
imp 985 86
imp 965 174
* 230 5
+ 988 1
= 989 119
imp 990 86
imp 974 991
imp 992 86
imp 993 86
all 994
imp 995 86
imp 970 996
imp 997 86
imp 987 998
imp 999 86
imp 1000 274
imp 986 1001
imp 403 287
+ 434 1
= 1004 230
imp 1005 86
imp 595 1006
imp 1007 86
imp 1008 86
all 1009
imp 1010 86
imp 591 1011
imp 1012 86
imp 1003 1013
imp 1014 86
imp 403 174
+ 444 1
= 1017 230
imp 1018 86
imp 595 1019
imp 1020 86
imp 1021 86
all 1022
imp 1023 86
imp 591 1024
imp 1025 86
imp 1016 1026
imp 1027 86
imp 1028 96
imp 1015 1029
all 1030
= 298 407
imp 1032 86
imp 296 1033
imp 1034 86
imp 1035 86
all 1036
imp 1037 86
imp 292 1038
imp 1039 86
imp 288 1040
imp 1041 86
= 311 407
imp 1043 86
imp 296 1044
imp 1045 86
imp 1046 86
all 1047
imp 1048 86
imp 292 1049
imp 1050 86
imp 310 1051
imp 1052 86
imp 1053 96
imp 1042 1054
all 1055
all 1056
spec 327 17 406
spec 1057 104 1058
spec 1031 5 1059
spec 1002 1 1060
mp 964 1061 406
+ 343 0
= 1063 17
imp 1064 86
imp 941 1065
imp 1066 86
imp 965 287
+ 891 1
= 1069 119
imp 1070 86
imp 974 1071
imp 1072 86
imp 1073 86
all 1074
imp 1075 86
imp 970 1076
imp 1077 86
imp 1068 1078
imp 1079 86
imp 945 1080
imp 993 1015
all 1082
= 333 230
imp 1084 86
imp 332 1085
imp 1086 86
imp 1087 1042
all 1088
all 1089
spec 341 17 406
spec 1090 104 1091
spec 1083 1 1092
spec 1081 0 1093
= 0 104
imp 1095 86
= 2 119
imp 1097 86
all 1098
imp 1099 86
= 0 1
imp 1101 86
imp 1102 218
imp 94 1103
spec 193 0 406
spec 1104 104 1105
spec 94 104 406
mp 1100 1106 1107
subst 174 0 104 406 871
mp 586 406 1109
intro 1110
mp 1096 1108 1111
mp 941 406 1112
+ 267 0
= 1114 1
* 1 104
= 1 267
spec 726 1 727
refl 343
law 1119
subst 1117 343 1116 1118 1120
+ 1116 0
add0 1116
law 1123
+ 1 0
= 1114 1125
refl 1063
law 1127
subst 1126 343 1116 1118 1128
subst 1115 1122 1116 1124 1129
subst 1115 1116 343 1121 1130
subst 1115 343 17 406 1131
mp 1064 1113 1132
intro 1133
mp 1067 1094 1134
mp 952 1062 1135
refl 140
law 1137
subst 936 5 1 1136 1138
subst 935 343 17 406 1139
mp 933 406 1140
intro 1141
= 800 1
= 387 1
= 387 61
= 1 119
refl 104
law 1147
subst 1146 104 0 406 1148
refl 48
law 1150
subst 1145 0 104 1149 1151
subst 1144 343 17 406 1152
= 1 387
spec 49 1 406
subst 1154 48 0 1155 1151
spec 49 5 406
subst 1143 0 48 1156 1157
subst 1143 48 17 1153 1158
* 1 17
= 138 1160
subst 1161 104 0 406 1138
subst 935 387 17 1159 1162
mp 933 406 1163
intro 1164
mp 934 1142 1165
intro 1166
dne 1167
mp 933 406 1168
intro 1169
gen 1170
mp 346 406 1171
intro 1172
dne 1173
intro 1174
intro 1175
gen 1176
gen 1177
gen 1178
mp 364 932 1179
intro 1180
= 0 17
imp 218 1102
spec 172 0 406
spec 1183 17 1184
= 214 6
imp 1186 86
all 1187
imp 1188 86
= 214 151
imp 1190 86
all 1191
imp 1192 86
imp 169 218
imp 1193 1194
= 214 17
imp 1196 86
all 1197
imp 1198 86
imp 100 218
imp 1199 1200
all 1201
spec 117 51 406
spec 1202 176 1203
spec 1195 17 1204
imp 94 1189
spec 158 0 406
spec 1206 1 1207
spec 94 1 406
mp 94 1208 1209
mp 1189 1205 1210
mp 332 406 406
intro 1212
intro 1213
mp 336 406 1214
intro 1215
dne 1216
mp 332 1211 1217
mp 292 1185 1218
= 1 104
refl 17
law 1221
subst 1220 17 0 406 1222
mp 1182 1219 1223
intro 1224
dne 1225
intro 1226
mp 288 406 1227
spec 303 1 406
mp 337 1229 406
intro 1230
intro 1231
mp 306 1228 1232
intro 1233
intro 1234
gen 1235
gen 1236
gen 1237
gen 1238
mp 342 1181 1239
intro 1240
imp 286 86
mp 306 406 406
intro 1243
intro 1244
mp 308 406 1245
intro 1246
dne 1247
imp 1182 86
= 2 104
imp 1250 86
all 1251
imp 1252 86
spec 1104 17 1105
spec 94 17 406
mp 1253 1254 1255
subst 174 0 17 406 871
mp 286 406 1257
intro 1258
mp 1249 1256 1259
mp 292 1248 1260
= 139 230
imp 1262 86
imp 266 1263
imp 1264 86
imp 1265 86
all 1266
imp 1267 86
imp 941 1268
imp 1269 86
imp 953 1270
mp 1269 406 406
intro 1272
intro 1273
mp 1271 406 1274
intro 1275
dne 1276
mp 941 1277 1112
= 104 17
imp 1279 170
= 152 230
imp 1281 86
all 1282
imp 1283 86
+ 257 5
= 1285 230
imp 1286 86
imp 1284 1287
imp 1288 86
= 252 407
imp 1290 86
all 1291
imp 1292 86
+ 420 17
= 1294 407
imp 1295 86
imp 1293 1296
imp 1297 86
= 975 407
imp 1299 86
imp 974 1300
imp 1301 86
= 119 104
imp 1303 275
imp 1304 86
imp 1302 1305
imp 1298 1306
= 229 431
imp 1308 86
all 1309
imp 1310 86
* 407 230
+ 1312 104
= 1313 431
imp 1314 86
imp 1311 1315
imp 1316 86
= 1017 431
imp 1318 86
imp 595 1319
imp 1320 86
= 230 5
= 104 1
imp 1323 86
imp 1322 1324
imp 1325 86
imp 1321 1326
imp 1317 1327
all 1328
= 252 458
imp 1330 86
all 1331
imp 1332 86
* 431 407
+ 1334 17
= 1335 458
imp 1336 86
imp 1333 1337
imp 1338 86
= 610 458
imp 1340 86
imp 462 1341
imp 1342 86
= 407 5
imp 1344 275
imp 1345 86
imp 1343 1346
imp 1339 1347
all 1348
all 1349
= 252 490
imp 1351 86
all 1352
imp 1353 86
* 458 104
+ 1355 17
= 1356 490
imp 1357 86
imp 1354 1358
imp 1359 86
= 496 490
imp 1361 86
imp 494 1362
imp 1363 86
imp 1364 277
imp 1360 1365
all 1366
all 1367
all 1368
= 258 521
imp 1370 86
imp 256 1371
imp 1372 86
= 268 521
imp 1374 86
imp 266 1375
imp 1376 86
imp 1377 277
imp 1373 1378
all 1379
all 1380
all 1381
all 1382
spec 284 230 406
spec 1383 119 1384
spec 1369 104 1385
spec 1350 5 1386
spec 1329 17 1387
spec 1307 1 1388
mp 1289 1389 406
mp 1265 1390 406
mp 1279 406 406
intro 1392
intro 1393
mp 1280 1391 1394
intro 1395
dne 1396
intro 1397
mp 1262 406 406
intro 1399
intro 1400
mp 1264 406 1401
intro 1402
dne 1403
mp 1262 1398 1404
intro 1405
mp 266 406 406
intro 1407
intro 1408
mp 1264 406 1409
intro 1410
dne 1411
mp 266 1406 1412
intro 1413
mp 1265 1414 406
mp 1279 406 1415
intro 1416
gen 1417
mp 1267 1278 1418
intro 1419
dne 1420
intro 1421
mp 299 406 406
intro 1423
intro 1424
mp 301 406 1425
intro 1426
dne 1427
mp 299 1422 1428
intro 1429
mp 296 406 406
intro 1431
intro 1432
mp 301 406 1433
intro 1434
dne 1435
mp 296 1430 1436
intro 1437
mp 302 1438 406
mp 37 406 1439
intro 1440
gen 1441
mp 304 1261 1442
intro 1443
dne 1444
mp 96 406 1445
intro 1446
mp 310 406 406
intro 1448
intro 1449
mp 321 406 1450
intro 1451
dne 1452
mp 286 1453 406
subst 750 1 0 1454 793
mp 288 406 406
intro 1456
intro 1457
mp 308 406 1458
intro 1459
dne 1460
mp 286 1461 406
subst 274 0 1 1455 1462
mp 96 406 1463
intro 1464
mp 1242 1447 1465
intro 1466
dne 1467
intro 1468
intro 1469
gen 1470
gen 1471
gen 1472
gen 1473
mp 328 1241 1474
intro 1475
= 230 176
imp 1477 86
all 1478
spec 219 119 406
= 214 251
imp 1481 86
all 1482
imp 1483 86
= 214 228
imp 1485 86
all 1486
imp 1487 86
= 229 5
imp 1489 86
all 1490
imp 1491 86
imp 1492 218
imp 1488 1493
spec 1202 151 1203
spec 1494 119 1495
spec 1206 17 1207
mp 1253 1497 1255
mp 1484 1496 1498
mp 256 406 406
intro 1500
intro 1501
mp 261 406 1502
intro 1503
dne 1504
mp 256 1499 1505
mp 970 1480 1506
= 119 17
imp 273 86
imp 1508 1509
imp 1510 86
= 229 6
imp 1512 86
all 1513
imp 1514 86
* 176 119
+ 1516 104
= 1517 407
imp 1518 86
imp 1515 1519
imp 1520 86
* 176 17
+ 1522 5
= 1523 407
imp 1524 86
imp 156 1525
imp 1526 86
= 105 230
imp 1528 86
all 1529
imp 1530 86
+ 230 1
= 1532 104
imp 1533 86
all 1534
imp 1535 86
+ 407 1
= 1537 5
imp 1538 86
all 1539
imp 1540 86
= 8 407
imp 1542 86
all 1543
imp 1544 86
imp 1545 443
imp 1541 1546
spec 197 119 406
spec 1547 17 1548
= 252 151
imp 1550 86
all 1551
imp 1552 86
* 6 104
+ 1554 17
= 1555 431
+ 55 119
= 1557 431
= 8 119
imp 1559 86
all 1560
imp 1561 86
imp 1558 1562
imp 1556 1563
imp 1553 1564
= 229 251
imp 1566 86
all 1567
imp 1568 86
* 151 5
+ 1570 104
= 1571 458
* 151 1
+ 1573 230
= 1574 458
imp 1575 187
imp 1572 1576
imp 1569 1577
all 1578
+ 231 1
= 1580 228
imp 1581 86
all 1582
imp 1583 86
* 251 5
+ 1585 119
= 1586 490
* 251 1
+ 1588 17
= 1589 490
imp 1590 187
imp 1587 1591
imp 1584 1592
all 1593
all 1594
= 237 521
= 240 521
imp 1597 187
imp 1596 1598
imp 235 1599
all 1600
all 1601
all 1602
v n11
= 237 1604
= 240 1604
imp 1606 187
imp 1605 1607
imp 235 1608
all 1609
all 1610
all 1611
all 1612
spec 249 407 406
spec 1613 1 1614
spec 1603 5 1615
spec 1595 104 1616
spec 1579 17 1617
spec 1565 119 1618
mp 156 1619 406
mp 1524 1620 406
mp 1518 1621 406
mp 1536 1549 1622
= 1580 151
imp 1624 86
all 1625
imp 1626 86
* 6 230
+ 1628 119
= 1629 431
+ 55 17
= 1631 431
imp 1632 1545
imp 1630 1633
imp 1627 1634
s 407
+ 1636 1
= 1637 251
imp 1638 86
all 1639
imp 1640 86
+ 1570 230
= 1642 458
+ 1573 104
= 1644 458
imp 1645 187
imp 1643 1646
imp 1641 1647
all 1648
s 431
+ 1650 1
= 1651 228
imp 1652 86
all 1653
imp 1654 86
+ 1585 407
= 1656 490
imp 1657 1591
imp 1655 1658
all 1659
all 1660
spec 1603 104 1615
spec 1661 5 1662
spec 1649 119 1663
spec 1635 17 1664
mp 1515 1665 406
mp 1518 1666 406
mp 1524 1667 406
mp 1531 1623 1668
mp 1508 406 1669
+ 1516 5
= 1517 1671
+ 1 119
= 1673 42
imp 1674 1508
+ 1 230
= 1676 13
imp 1677 1322
all 1678
spec 46 104 406
spec 1679 5 1680
spec 1675 1516 1681
= 1629 1
= 431 1
= 1555 1631
= 1 230
refl 119
law 1687
subst 1686 119 17 1669 1688
refl 1523
law 1690
subst 1685 17 119 1689 1691
= 1 1555
subst 1693 1523 407 406 1691
subst 1684 1523 1671 1692 1694
subst 1683 407 1671 1695 406
mp 1672 1682 1696
mp 273 1670 1697
intro 1698
intro 1699
mp 1524 406 406
intro 1701
intro 1702
mp 1526 406 1703
intro 1704
dne 1705
mp 1524 1700 1706
intro 1707
mp 156 406 406
intro 1709
intro 1710
mp 1526 406 1711
intro 1712
dne 1713
mp 156 1708 1714
intro 1715
= 252 5
imp 1717 86
all 1718
imp 1719 86
+ 1116 17
= 1721 431
imp 1722 86
imp 1720 1723
imp 1724 86
subst 1725 230 176 406 406
mp 1527 1716 1726
intro 1727
mp 1518 406 406
intro 1729
intro 1730
mp 1520 406 1731
intro 1732
dne 1733
mp 1518 1728 1734
intro 1735
mp 1515 406 406
intro 1737
intro 1738
mp 1520 406 1739
intro 1740
dne 1741
mp 1515 1736 1742
intro 1743
= 1580 5
imp 1745 86
all 1746
imp 1747 86
* 1 230
+ 1749 119
= 1750 431
imp 1751 86
imp 1748 1752
imp 1753 86
subst 1754 230 176 406 406
mp 1521 1744 1755
mp 1511 406 1756
intro 1757
gen 1758
mp 1479 1507 1759
intro 1760
dne 1761
intro 1762
intro 1763
gen 1764
gen 1765
gen 1766
gen 1767
gen 1768
gen 1769
mp 285 1476 1770
intro 1771
* 231 17
+ 1773 119
s 1774
+ 1775 1
= 1776 1774
imp 1777 86
all 1778
imp 1779 86
spec 164 237 406
* 231 5
+ 1782 104
+ 1783 1
= 1784 1774
imp 1785 86
all 1786
imp 1787 86
= 1776 1783
imp 1789 86
all 1790
imp 1791 86
* 1636 104
+ 1793 230
s 1794
+ 1795 1
* 1636 17
+ 1797 119
= 1796 1798
imp 1799 86
all 1800
imp 1801 86
+ 1798 1
= 1803 5
imp 1804 86
all 1805
imp 1806 86
= 1796 5
imp 1808 86
all 1809
imp 1810 86
imp 1807 1811
imp 1802 1812
* 1650 119
+ 1814 407
s 1815
+ 1816 1
= 1817 17
imp 1818 86
all 1819
imp 1820 86
= 1817 5
imp 1822 86
all 1823
imp 1824 86
imp 100 1825
imp 1821 1826
all 1827
s 237
spec 117 1829 406
spec 1828 240 1830
spec 1813 237 1831
+ 1773 231
+ 1833 1
= 1834 1783
imp 1835 86
all 1836
imp 1837 86
= 1776 1833
imp 1839 86
all 1840
imp 1841 86
+ 1793 1636
= 1796 1843
imp 1844 86
all 1845
imp 1846 86
+ 1843 1
= 1848 5
imp 1849 86
all 1850
imp 1851 86
imp 1852 1811
imp 1847 1853
+ 236 228
spec 1828 1855 1830
spec 1854 240 1856
+ 1773 228
+ 1858 1
= 1859 1833
imp 1860 86
all 1861
imp 1862 86
= 1776 1858
imp 1864 86
all 1865
imp 1866 86
+ 1793 231
= 1796 1868
imp 1869 86
all 1870
imp 1871 86
+ 1868 1
= 1873 5
imp 1874 86
all 1875
imp 1876 86
imp 1877 1811
imp 1872 1878
+ 236 251
spec 1828 1880 1830
spec 1879 1855 1881
= 1829 1880
= 1775 1
imp 1884 1811
spec 102 1829 406
spec 1885 1880 1886
= 1 1858
addS 236 104
law 1889
refl 1880
law 1891
subst 1888 1880 1829 1890 1892
mp 1883 1887 1893
mp 1867 1882 1894
+ 1773 1
= 1896 1773
imp 1897 86
all 1898
imp 1899 86
+ 1793 1
= 1901 1793
imp 1902 86
all 1903
imp 1904 86
+ 1793 5
= 1873 1906
imp 1907 86
all 1908
imp 1909 86
imp 1748 1910
imp 1905 1911
+ 1814 1
= 1913 1814
imp 1914 86
all 1915
imp 1916 86
+ 1814 17
+ 1918 1
+ 1814 5
= 1919 1920
imp 1921 86
all 1922
imp 1923 86
imp 100 1924
imp 1917 1925
all 1926
s 458
* 1928 230
+ 1929 1
= 1930 104
imp 1931 86
all 1932
imp 1933 86
+ 1929 17
+ 1935 1
= 1936 127
imp 1937 86
all 1938
imp 1939 86
imp 100 1940
imp 1934 1941
all 1942
all 1943
spec 136 236 406
spec 1944 236 1945
spec 1927 251 1946
spec 1912 228 1947
spec 89 236 406
mp 1900 1948 1949
mp 235 1950 406
mp 1863 1895 1951
mp 1842 1857 1952
+ 1782 1
= 1954 1783
imp 1955 86
all 1956
imp 1957 86
= 1834 1782
imp 1959 86
all 1960
imp 1961 86
= 1848 1797
imp 1963 86
all 1964
imp 1965 86
+ 1797 1
= 1967 5
imp 1968 86
all 1969
imp 1970 86
imp 1971 1852
imp 1966 1972
+ 1814 1650
+ 1974 1
= 1975 17
imp 1976 86
all 1977
imp 1978 86
= 1975 5
imp 1980 86
all 1981
imp 1982 86
imp 100 1983
imp 1979 1984
all 1985
spec 117 1855 406
spec 1986 239 1987
spec 1973 240 1988
* 231 151
+ 1990 1
= 1991 1782
imp 1992 86
all 1993
imp 1994 86
= 1834 1990
imp 1996 86
all 1997
imp 1998 86
* 1636 251
= 1848 2000
imp 2001 86
all 2002
imp 2003 86
+ 2000 1
= 2005 5
imp 2006 86
all 2007
imp 2008 86
imp 2009 1852
imp 2004 2010
* 228 6
spec 1986 2012 1987
spec 2011 239 2013
= 1855 2012
= 1833 1
imp 2016 1852
spec 102 1855 406
spec 2017 2012 2018
= 1 1990
mulS 228 5
law 2021
refl 2012
law 2023
subst 2020 2012 1855 2022 2024
mp 2015 2019 2025
mp 1999 2014 2026
= 1580 231
imp 2028 86
all 2029
imp 2030 86
= 1637 1636
imp 2032 86
all 2033
imp 2034 86
* 1636 5
= 2005 2036
imp 2037 86
all 2038
imp 2039 86
imp 1720 2040
imp 2035 2041
= 1651 1650
imp 2043 86
all 2044
imp 2045 86
* 1650 17
+ 2047 1
* 1650 5
= 2048 2049
imp 2050 86
all 2051
imp 2052 86
imp 100 2053
imp 2046 2054
all 2055
+ 1928 1
= 2057 104
imp 2058 86
all 2059
imp 2060 86
* 1928 17
+ 2062 1
= 2063 140
imp 2064 86
all 2065
imp 2066 86
imp 100 2067
imp 2061 2068
all 2069
all 2070
spec 149 228 406
spec 2071 228 2072
spec 2056 6 2073
spec 2042 1 2074
spec 89 228 406
mp 2031 2075 2076
mp 169 2077 406
mp 1995 2027 2078
mp 1962 1989 2079
= 240 240
spec 1956 17 406
refl 240
law 2083
mp 2081 2082 2084
intro 2085
mp 1958 2080 2086
mp 1838 1953 2087
mp 1792 1832 2088
= 240 237
= 1783 1
imp 2091 1807
spec 102 240 406
spec 2092 237 2093
= 1 1774
refl 237
law 2096
subst 2095 237 230 406 2097
subst 2091 230 237 2098 406
mp 2090 2094 2099
mp 1788 2089 2100
mp 1780 1781 2101
intro 2102
imp 187 86
spec 226 1 406
spec 225 5 2105
mp 2104 2106 406
mp 169 2103 2107
intro 2108
dne 2109
intro 2110
intro 2111
intro 2112
gen 2113
gen 2114
gen 2115
gen 2116
gen 2117
gen 2118
mp 250 1772 2119
intro 2120
imp 750 86
spec 193 1 406
spec 192 5 2123
imp 113 86
= 8 104
imp 2126 86
all 2127
imp 2128 86
imp 2125 2129
spec 189 5 406
spec 2130 1 2131
mp 183 2132 406
mp 187 2124 2133
imp 274 113
spec 102 5 406
spec 2135 1 2136
subst 750 1 5 406 793
mp 96 2137 2138
mp 100 406 2139
intro 2140
mp 2122 2134 2141
intro 2142
gen 2143
gen 2144
mp 227 2121 2145
intro 2146
spec 181 1 406
spec 1183 1 1184
mp 218 2149 406
subst 750 1 0 406 793
mp 1101 2150 2151
intro 2152
mp 175 2148 2153
intro 2154
gen 2155
mp 220 2147 2156
intro 2157
imp 109 86
= 1 17
= 204 203
= 25 104
imp 2162 86
all 2163
imp 2164 86
= 105 119
imp 2166 86
all 2167
imp 2168 86
* 104 176
= 203 2170
= 17 104
imp 2171 2172
imp 2169 2173
= 120 17
imp 2175 86
all 2176
imp 2177 86
= 2170 204
imp 2179 273
imp 2178 2180
all 2181
spec 209 5 406
spec 2182 17 2183
spec 2174 1 2184
= 120 5
imp 2186 86
all 2187
imp 2188 86
imp 2189 86
imp 2190 1562
spec 189 17 406
spec 2191 5 2192
mp 2159 2193 406
mp 2165 2185 2194
* 104 6
= 1 2196
refl 203
law 2198
subst 2197 203 204 406 2199
mp 2161 2195 2200
refl 5
law 2202
subst 2160 5 17 2201 2203
mp 37 406 2204
intro 2205
= 2170 203
imp 2207 1279
imp 124 2208
= 1532 17
imp 2210 86
all 2211
imp 2212 86
* 119 176
= 2214 204
= 119 5
imp 2215 2216
imp 2213 2217
all 2218
spec 209 17 406
spec 2219 5 2220
spec 2209 1 2221
mp 109 2222 406
mp 205 2223 406
mp 37 406 2224
intro 2225
mp 2159 2206 2226
intro 2227
dne 2228
intro 2229
gen 2230
gen 2231
gen 2232
mp 213 2158 2233
intro 2234
* 1 6
= 2236 0
= 119 1
= 119 120
+ 119 0
= 1 2240
+ 104 0
add0 104
law 2243
refl 2242
law 2245
subst 2241 2242 104 2244 2246
subst 2239 0 1 2151 2247
subst 2238 105 17 406 2248
intro 2249
+ 61 1
= 2251 0
= 778 0
imp 2253 174
spec 201 61 406
spec 2254 1 2255
+ 777 5
= 2257 1
* 5 151
= 1 2259
mulS 1 5
law 2261
refl 2236
law 2263
subst 2260 2236 2251 2262 2264
subst 2258 2236 0 406 2265
mp 2252 2256 2266
mp 174 2250 2267
intro 2268
+ 2196 2236
+ 2196 0
= 2270 2271
+ 1 2259
= 2273 1125
= 2259 0
imp 2274 2275
* 17 251
+ 1 2277
= 2278 13
= 2277 5
imp 2279 2280
all 2281
spec 46 2236 406
spec 2282 0 2283
spec 2276 2196 2284
* 119 151
+ 2286 2259
= 2287 1
* 105 6
+ 119 5
* 2290 151
= 2291 1
* 17 6
* 104 151
= 2294 1
+ 2286 0
= 1 2296
add0 2196
law 2298
refl 2271
law 2300
subst 2297 2271 2196 2299 2301
= 1 2286
refl 2196
law 2304
subst 2303 2196 2293 406 2305
subst 2295 2196 2271 2302 2306
* 1 151
= 2291 2308
refl 2289
law 2310
subst 2309 105 17 406 2311
subst 2292 2293 2271 2307 2312
+ 828 104
+ 61 2314
+ 1 2315
= 1 2291
+ 1 104
+ 51 5
* 2318 2319
+ 5 119
+ 51 17
* 2321 2322
= 2323 1
+ 1 61
+ 2325 2314
+ 5 777
+ 2327 1
+ 5 778
= 2328 2329
spec 23 1 406
spec 22 61 2331
spec 2330 2314 2332
* 1 2319
* 104 2319
+ 2334 2335
* 5 2322
* 119 2322
+ 2337 2338
= 2339 1
+ 2325 2335
+ 2327 2338
= 2342 2328
= 2338 1
+ 104 828
= 120 1673
spec 15 104 406
spec 2346 828 2347
* 104 51
+ 2349 140
* 119 51
+ 2351 138
= 2352 1
+ 104 140
+ 119 138
= 2355 120
spec 726 5 727
refl 2354
law 2358
subst 2356 140 828 2357 2359
+ 1 138
= 2352 2361
spec 53 104 406
refl 2350
law 2364
subst 2362 2349 104 2363 2365
subst 2353 2354 2345 2360 2366
* 119 214
+ 2351 720
= 2368 2369
* 230 8
+ 988 882
= 2371 2372
all 2373
spec 71 104 406
spec 2374 51 2375
spec 2370 5 2376
subst 2344 2350 2345 2367 2377
subst 2344 2345 2314 2348 2378
refl 2341
law 2380
subst 2343 2335 2314 2379 2381
+ 1 2338
= 2339 2383
= 2337 1
+ 52 61
* 5 51
+ 2387 777
+ 1 777
= 2388 2389
spec 53 1 406
refl 2386
law 2392
subst 2390 52 1 2391 2393
* 5 214
+ 2387 56
= 2395 2396
spec 71 1 406
spec 70 51 2398
spec 2397 5 2399
subst 2385 2386 2325 2394 2400
refl 2336
law 2402
subst 2384 2334 2325 2401 2403
subst 2340 2341 2326 2382 2404
* 2321 1
+ 56 720
= 2406 2407
spec 77 1 406
spec 76 104 2409
spec 2408 2319 2410
subst 2324 2336 2326 2405 2411
subst 2324 2326 2316 2333 2412
* 2318 6
* 2321 151
= 2415 2406
= 151 1
+ 5 51
= 25 42
spec 15 5 406
spec 2419 51 2420
+ 17 51
= 1 2422
= 2422 1
+ 5 0
s 2425
+ 17 0
s 2427
= 2428 176
add0 5
law 2430
refl 2426
law 2432
subst 2429 2425 5 2431 2433
addS 5 0
law 2435
subst 2424 2426 6 2434 2436
refl 2418
law 2438
subst 2423 2418 6 2437 2439
subst 2417 2418 2319 2421 2440
refl 2414
law 2442
subst 2416 6 2319 2441 2443
spec 2346 1 2347
subst 2309 105 2318 2445 2311
subst 2292 2414 2320 2444 2446
subst 2292 2320 2316 2413 2447
subst 2317 2289 2316 2448 2311
+ 2314 2325
* 17 119
+ 2451 119
+ 2452 2327
= 2453 1
+ 61 104
+ 1 2455
+ 828 2456
+ 777 119
+ 5 2458
+ 2451 2459
= 2460 1
+ 828 2455
+ 1 2462
+ 2451 2458
+ 5 2464
= 2465 8
+ 2451 778
+ 2451 1
+ 777 2468
= 2467 2469
* 104 230
+ 2471 8
+ 2471 1
+ 5 2473
= 2472 2474
all 2475
spec 34 828 406
spec 2476 61 2477
spec 2470 104 2478
refl 2463
law 2480
subst 2466 2462 2315 2479 2481
+ 2451 8
+ 5 2468
= 2483 2484
spec 2476 1 2477
spec 2485 2455 2486
subst 2461 2463 2316 2482 2487
+ 104 2325
+ 828 2489
+ 119 2327
+ 2451 2491
= 2492 2468
= 2491 1
+ 104 61
+ 1 2495
+ 119 777
+ 5 2497
= 2498 8
spec 2346 61 2347
refl 2496
law 2501
subst 2499 2495 2455 2500 2502
+ 119 8
+ 5 120
= 2504 2505
+ 230 8
+ 5 1532
= 2507 2508
all 2509
spec 34 104 406
spec 2510 1 2511
spec 2506 61 2512
subst 2494 2496 2456 2503 2513
refl 2490
law 2515
subst 2493 2489 2456 2514 2516
+ 2452 1
+ 2451 120
= 2518 2519
+ 2471 5
+ 2521 1
= 2522 2472
all 2523
spec 23 828 406
spec 2524 104 2525
spec 2520 2325 2526
subst 2454 2490 2457 2517 2527
subst 2454 2457 2316 2488 2528
+ 2314 2236
+ 2452 2259
= 2531 2518
= 2259 1
= 2259 56
subst 2534 6 2319 2441 2264
subst 2533 2334 2325 2401 2535
refl 2530
law 2537
subst 2532 2236 2325 2536 2538
= 2287 2273
= 2286 1
= 2286 720
subst 2542 6 2319 2441 2305
subst 2541 2335 2314 2379 2543
refl 2270
law 2545
subst 2540 2196 2314 2544 2546
subst 2288 2530 2450 2539 2547
subst 2288 2450 2316 2529 2548
subst 2288 2316 2289 2449 2549
subst 2288 2289 2271 2313 2550
mp 2272 2285 2551
mp 2237 2269 2552
mp 1279 406 2553
intro 2554
gen 2555
mp 108 406 2556
intro 2557
dne 2558
intro 2559
intro 2560
gen 2561
gen 2562
gen 2563
mp 210 2235 2564
intro 2565
+ 5 176
= 2567 0
= 176 0
imp 2568 2569
imp 200 2570
all 2571
= 1125 0
imp 2573 377
ind 200
intro 871
mp 2574 2575 2576
= 9 0
nz 8
law 2579
s 18
= 2581 1
+ 17 6
= 1 2583
addS 5 1
law 2585
refl 2567
law 2587
subst 2584 2567 9 2586 2588
subst 2582 2567 0 406 2589
mp 2578 2580 2590
intro 2591
dne 2592
intro 2593
intro 2594
gen 2595
mp 2572 2577 2596
gen 2597
mp 202 2566 2598
intro 2599
= 152 17
imp 2601 86
all 2602
imp 2603 86
spec 164 5 406
= 252 17
imp 2606 86
all 2607
imp 2608 86
imp 100 1720
imp 2609 2610
= 229 17
imp 2612 86
all 2613
imp 2614 86
imp 100 1492
imp 2615 2616
all 2617
spec 117 6 406
spec 2618 1 2619
spec 2611 5 2620
imp 275 1720
imp 113 2622
spec 193 5 406
spec 2623 1 2624
mp 100 2625 406
mp 170 2626 406
mp 169 2621 2627
mp 187 2628 406
mp 2604 2605 2629
intro 2630
dne 2631
intro 2632
intro 2633
gen 2634
gen 2635
mp 198 2600 2636
intro 2637
mp 175 2148 406
= 229 104
imp 2640 86
all 2641
imp 2642 86
spec 2641 1 406
+ 228 5
= 2645 1
= 1 125
refl 127
law 2648
subst 2647 127 17 406 2649
subst 1220 17 127 2650 1222
= 2645 120
subst 2160 5 176 406 2203
+ 51 2318
+ 104 176
+ 119 6
= 1 2656
= 2656 1
+ 104 214
+ 119 2319
= 2660 1
+ 51 105
+ 51 2290
= 2663 214
refl 2662
law 2665
subst 2664 105 2318 2445 2666
+ 119 214
+ 51 120
= 2668 2669
spec 2510 51 2511
spec 2670 1 2671
subst 2661 2662 2654 2667 2672
= 2656 120
= 6 1
+ 1 51
spec 15 1 406
spec 14 51 2677
= 1 2418
= 2418 1
s 1125
= 2426 176
add0 1
law 2683
refl 2681
law 2685
subst 2682 1125 1 2684 2686
addS 1 0
law 2688
subst 2680 2681 176 2687 2689
refl 2676
law 2691
subst 2679 2676 176 2690 2692
subst 2675 2676 214 2678 2693
refl 2655
law 2695
subst 2674 176 214 2694 2696
subst 2658 2659 2654 2673 2697
subst 2657 2655 2654 2698 2696
+ 51 104
+ 2700 1
+ 51 119
+ 2702 5
= 2703 1
+ 2702 1
= 2705 2669
+ 2319 1
+ 51 8
= 2707 2708
all 2709
spec 23 51 406
spec 2710 104 2711
spec 2706 1 2712
subst 2704 2662 2654 2667 2713
= 2645 13
= 228 1
+ 104 51
spec 2346 51 2347
+ 119 51
= 1 2719
= 2719 1
s 2242
s 2240
= 2723 176
refl 2722
law 2725
subst 2724 2242 104 2244 2726
addS 104 0
law 2728
subst 2721 2722 251 2727 2729
refl 2717
law 2731
subst 2720 2717 251 2730 2732
subst 2716 2717 2700 2718 2733
refl 252
law 2735
subst 2715 251 2700 2734 2736
subst 2646 2701 2654 2714 2737
subst 2646 2654 2655 2699 2738
subst 2652 176 5 2653 2739
subst 2646 127 17 2651 2740
mp 2606 2644 2741
intro 2742
mp 2643 406 2743
intro 2744
gen 2745
mp 179 2639 2746
intro 2747
dne 2748
mp 2609 406 2749
intro 2750
= 104 105
= 1 2242
add0 17
law 2754
refl 2427
law 2756
subst 2753 2427 17 2755 2757
subst 2752 0 1 2151 2758
subst 1323 25 5 406 2759
mp 37 406 2760
intro 2761
dne 2762
mp 2609 406 2763
intro 2764
mp 175 2751 2765
intro 2766
dne 2767
mp 2609 406 2768
intro 2769
gen 2770
mp 99 406 2771
intro 2772
dne 2773
intro 2774
intro 2775
gen 2776
gen 2777
mp 194 2638 2778
intro 2779
imp 169 86
= 8 151
imp 2782 86
all 2783
imp 2784 86
imp 2781 2785
all 2786
imp 189 2787
all 2788
imp 94 86
imp 199 86
all 2791
imp 2792 86
imp 2790 2793
all 2794
ind 189
mp 94 406 1209
intro 2797
dne 2798
intro 2799
gen 2800
mp 2795 2796 2801
= 25 251
imp 2803 86
all 2804
imp 2805 86
= 8 228
imp 2807 86
all 2808
imp 2809 86
spec 158 1 406
spec 157 17 2811
spec 2191 1 406
imp 2189 1515
spec 158 17 406
spec 2814 1 2815
mp 113 2816 406
subst 1492 176 5 2653 2817
mp 2609 406 2818
intro 2819
mp 2125 2813 2820
mp 2129 2812 2821
subst 2810 176 5 2653 2822
mp 2806 406 2823
intro 2824
gen 2825
mp 179 2639 2826
intro 2827
dne 2828
mp 2785 406 2829
intro 2830
= 8 251
imp 2832 86
all 2833
imp 2834 86
spec 94 6 406
subst 2835 0 1 2151 2836
mp 2785 406 2837
intro 2838
mp 175 2831 2839
intro 2840
dne 2841
intro 2842
gen 2843
intro 2844
gen 2845
mp 2789 2802 2846
mp 190 2780 2847
intro 2848
imp 2569 86
= 6 176
imp 2851 86
all 2852
imp 2853 86
imp 2850 2854
imp 181 2855
all 2856
imp 377 86
= 0 176
imp 2859 86
all 2860
imp 2861 86
imp 2858 2862
ind 181
mp 377 406 871
intro 2865
dne 2866
intro 2867
mp 2863 2864 2868
= 176 176
spec 2852 1 406
refl 176
law 2872
mp 2870 2871 2873
intro 2874
intro 2875
intro 2876
gen 2877
mp 2857 2869 2878
mp 182 2849 2879
intro 2880
mp 169 2621 406
spec 102 1 406
spec 101 5 2883
subst 2160 5 1 406 2203
mp 750 2884 2885
mp 187 2882 2886
mp 2604 2605 2887
intro 2888
intro 2889
gen 2890
gen 2891
mp 173 2881 2892
intro 2893
nz 1
law 2895
= 2567 2425
+ 1 6
= 2898 1125
= 6 0
imp 2899 2900
+ 1 151
= 2902 13
= 151 5
imp 2903 2904
all 2905
spec 46 176 406
spec 2906 0 2907
spec 2901 5 2908
= 2583 1
+ 151 5
= 2911 1
= 1 2427
refl 2425
law 2914
subst 2913 2425 5 2431 2915
subst 2912 5 2425 2916 406
+ 51 13
= 1 2911
+ 2322 5
= 2920 1
+ 51 18
= 2922 214
spec 2419 1 2420
refl 2708
law 2925
subst 2923 8 13 2924 2926
+ 2322 1
+ 51 25
= 2928 2929
spec 2710 5 2711
spec 2930 1 2931
subst 2921 2708 2918 2927 2932
= 2911 13
refl 7
law 2935
subst 2934 6 2319 2441 2936
subst 2912 2707 2918 2933 2937
subst 2919 7 2918 2938 2936
+ 5 214
+ 17 2319
= 2941 1
+ 17 214
= 2943 2929
+ 104 8
+ 5 105
= 2945 2946
all 2947
spec 34 5 406
spec 2948 51 2949
spec 2944 1 2950
subst 2942 2708 2918 2927 2951
= 2583 25
subst 2953 176 214 2694 2588
subst 2910 2940 2918 2952 2954
subst 2910 2918 7 2939 2955
subst 2910 7 2425 2917 2956
mp 2897 2909 2957
mp 2569 2896 2958
mp 86 406 2959
intro 2960
gen 2961
mp 162 406 2962
intro 2963
dne 2964
intro 2965
gen 2966
mp 165 2894 2967
intro 2968
spec 1551 1 406
+ 251 5
= 2971 176
= 1 127
refl 25
law 2974
subst 2973 25 5 406 2975
subst 2160 5 25 2976 2203
= 2971 1
+ 51 42
s 25
s 127
= 1 2981
= 2981 1
+ 42 51
+ 5 104
+ 2985 51
= 2986 1
+ 1 2322
= 2940 2708
spec 34 1 406
spec 33 51 2990
spec 2989 17 2991
+ 1 2422
+ 5 2717
= 2994 8
= 105 2318
spec 15 17 406
spec 2996 51 2997
refl 2993
law 2999
subst 2995 2422 2322 2998 3000
+ 2985 1
= 3002 2946
spec 22 17 2331
spec 3003 51 3004
subst 2987 2993 2988 3001 3005
subst 2987 2988 2979 2992 3006
s 42
= 1 2986
+ 42 0
s 3010
+ 2985 0
s 3012
= 3013 176
add0 42
law 3015
refl 3011
law 3017
subst 3014 3010 42 3016 3018
addS 42 0
law 3020
subst 2987 3011 3008 3019 3021
refl 2984
law 3023
subst 3009 2984 3008 3022 3024
= 2981 176
spec 2996 1 2997
refl 2980
law 3028
subst 3026 25 42 3027 3029
subst 2983 3008 2984 3025 3030
subst 2983 2984 2979 3007 3031
subst 2982 2980 2979 3032 3029
+ 2700 5
= 3034 1
+ 51 127
= 3036 214
refl 2929
law 3038
subst 3037 25 42 3027 3039
= 2701 2662
spec 2710 17 2711
spec 3041 1 3042
subst 3035 2929 2979 3040 3043
= 2971 13
= 251 1
= 1 2717
= 2717 1
= 2722 176
refl 2428
law 3050
subst 3049 2427 17 2755 3051
addS 17 0
law 3053
subst 3048 2428 151 3052 3054
refl 2422
law 3056
subst 3047 2422 151 3055 3057
subst 3046 2422 2322 2998 3058
refl 152
law 3060
subst 3045 151 2322 3059 3061
subst 2978 2928 2979 3044 3062
subst 2978 2979 2980 3033 3063
subst 2972 25 5 2977 3064
mp 153 2970 3065
intro 3066
mp 1553 406 3067
intro 3068
gen 3069
mp 99 406 3070
intro 3071
dne 3072
intro 3073
gen 3074
gen 3075
mp 159 2969 3076
intro 3077
= 975 138
imp 3079 86
all 3080
imp 3081 86
= 596 440
imp 3083 86
all 3084
imp 3085 86
+ 828 720
+ 440 3087
= 3088 138
spec 3084 3087 406
+ 2451 61
+ 441 3091
= 3092 1116
+ 230 5
+ 407 17
= 1 3095
refl 3094
law 3097
subst 3096 3094 119 406 3098
subst 1686 119 3094 3099 1688
* 3095 5
+ 2451 3101
+ 441 3102
* 3095 1
= 3103 3104
= 1 2290
refl 105
law 3107
subst 3106 105 17 406 3108
subst 1220 17 105 3109 1222
= 3103 1
+ 828 2471
+ 1749 3112
+ 61 3113
* 3094 105
* 3095 2290
= 1 3116
= 3116 1
+ 5 230
* 3119 2318
+ 17 407
* 3121 2321
= 3122 1
+ 61 828
+ 1749 2471
+ 3124 3125
+ 777 2451
* 119 407
+ 436 3128
+ 3127 3129
= 3130 1
+ 828 3125
+ 61 3132
+ 2451 3129
+ 777 3134
= 3135 778
+ 436 1
+ 2451 3137
+ 436 2468
= 3138 3139
spec 2476 1749 2477
spec 3140 2471 3141
refl 3133
law 3143
subst 3136 3132 3113 3142 3144
+ 3127 1
= 3146 2469
+ 716 5
+ 3148 1
+ 716 8
= 3149 3150
all 3151
spec 23 61 406
spec 3152 828 3153
spec 3147 3125 3154
subst 3131 3133 3114 3145 3155
* 5 2318
* 230 2318
+ 3157 3158
* 17 2321
* 407 2321
+ 3160 3161
= 3162 1
+ 3124 3158
+ 3127 3161
= 3165 3146
= 3161 1
+ 882 440
+ 444 441
= 3169 1
+ 1749 440
+ 436 441
= 3172 3137
* 1 407
= 546 3174
spec 63 230 406
spec 3175 104 3176
refl 3171
law 3178
subst 3173 440 2471 3177 3179
+ 1 441
= 3169 3181
spec 3175 1 3176
refl 3168
law 3184
subst 3182 882 1749 3183 3185
subst 3170 3171 3125 3180 3186
* 407 8
+ 444 546
= 3188 3189
* 431 8
+ 609 445
= 3191 3192
all 3193
spec 71 230 406
spec 3194 1 3195
spec 3190 104 3196
subst 3167 3168 3125 3187 3197
refl 3164
law 3199
subst 3166 3158 3125 3198 3200
+ 1 3161
= 3162 3202
= 3160 1
+ 56 828
+ 66 2451
+ 1 2451
= 3206 3207
= 67 1160
spec 63 5 406
spec 3209 1 3210
refl 3205
law 3212
subst 3208 56 61 3211 3213
* 104 8
+ 140 343
= 3215 3216
all 3217
spec 71 5 406
spec 3218 1 3219
spec 69 104 3220
subst 3204 3205 3124 3214 3221
refl 3159
law 3223
subst 3203 3157 3124 3222 3224
subst 3163 3164 3126 3201 3225
* 3121 1
+ 67 546
= 3227 3228
* 127 1
+ 343 56
= 3230 3231
all 3232
spec 77 5 406
spec 3233 230 3234
spec 3229 2318 3235
subst 3123 3159 3126 3226 3236
subst 3123 3126 3114 3156 3237
* 3119 105
* 3121 2290
= 3240 3227
refl 3239
law 3242
subst 3241 105 2318 2445 3243
* 1 2290
= 3116 3245
+ 1 407
= 1537 3247
spec 15 230 406
spec 3248 5 3249
refl 3115
law 3251
subst 3246 3094 3119 3250 3252
subst 3118 3239 3120 3244 3253
subst 3118 3120 3114 3238 3254
subst 3117 3115 3114 3255 3252
+ 1749 828
+ 61 3257
+ 2471 3258
+ 436 2451
+ 777 3260
+ 3128 3261
= 3262 1
+ 2471 3257
+ 61 3264
+ 3128 3260
+ 777 3266
= 3267 778
= 3266 1
+ 2471 828
+ 1749 3270
+ 3128 2451
+ 436 3272
= 3273 3137
+ 3128 1
+ 1 3128
= 3275 3276
spec 15 2471 406
spec 3277 828 3278
refl 3271
law 3280
subst 3274 3270 3112 3279 3281
+ 3128 3137
+ 436 3275
= 3283 3284
* 230 431
+ 3286 8
+ 3286 1
+ 5 3288
= 3287 3289
all 3290
spec 34 2471 406
spec 3291 1749 3292
spec 3285 828 3293
subst 3269 3271 3113 3282 3294
refl 3265
law 3296
subst 3268 3264 3113 3295 3297
+ 3128 778
+ 777 3275
= 3299 3300
spec 3291 61 3292
spec 3301 3257 3302
subst 3263 3265 3114 3298 3303
* 3094 1
+ 828 3305
+ 2471 3306
+ 3128 3102
= 3308 3275
= 3102 1
+ 61 1749
+ 828 3311
+ 777 436
+ 2451 3313
= 3314 1
+ 828 1749
+ 61 3316
+ 2451 436
+ 777 3318
= 3319 778
= 2468 3207
spec 15 828 406
spec 3321 1749 3322
refl 3317
law 3324
subst 3320 3316 3257 3323 3325
spec 2470 1749 2478
subst 3315 3317 3258 3326 3327
= 3102 2468
= 3101 1
* 3119 1
* 3121 5
= 3332 1
+ 56 882
+ 66 444
= 3335 1
+ 61 882
+ 777 444
= 3338 778
refl 3337
law 3340
subst 3339 882 1749 3183 3341
+ 1 444
= 3335 3343
refl 3334
law 3345
subst 3344 56 61 3211 3346
subst 3336 3337 3311 3342 3347
spec 3229 1 3235
subst 3333 3334 3311 3348 3349
= 3101 61
refl 3305
law 3352
subst 3351 3094 3119 3250 3353
subst 3330 3331 3311 3350 3354
refl 3306
law 3356
subst 3329 3305 3311 3355 3357
subst 3310 3312 3258 3328 3358
refl 3307
law 3360
subst 3309 3306 3258 3359 3361
+ 1 3102
= 3103 3363
+ 440 3306
refl 3365
law 3366
subst 3364 440 2471 3177 3367
subst 3111 3307 3259 3362 3368
subst 3111 3259 3114 3304 3369
subst 3111 3114 3115 3256 3370
subst 3105 105 17 3110 3371
subst 3093 3094 119 3100 3372
mp 3089 3090 3373
intro 3374
mp 3086 406 3375
intro 3376
gen 3377
mp 108 406 3378
intro 3379
dne 3380
mp 3082 406 3381
intro 3382
gen 3383
mp 123 406 3384
intro 3385
dne 3386
intro 3387
intro 3388
gen 3389
gen 3390
gen 3391
gen 3392
mp 150 3078 3393
intro 3394
+ 230 104
+ 3396 1
= 3397 125
imp 3398 86
all 3399
imp 3400 86
+ 407 119
+ 3402 1
= 3403 3396
imp 3404 86
all 3405
imp 3406 86
+ 3396 8
= 3408 125
spec 3405 8 406
+ 3402 18
= 3411 2318
+ 3095 1
= 3411 3413
= 3411 1
+ 104 230
+ 5 3416
+ 1 3417
+ 3094 105
+ 3095 2290
= 1 3420
= 3420 1
+ 3119 2318
+ 3121 2321
= 3424 1
+ 1 3416
+ 5 3426
spec 2948 1 2949
spec 32 3416 3428
+ 230 2318
+ 5 3430
+ 407 2321
+ 17 3432
= 3433 25
= 3432 1
+ 1 3396
+ 5 3402
= 3437 8
spec 3248 104 3249
refl 3436
law 3440
subst 3438 3396 3416 3439 3441
+ 407 8
+ 5 1537
= 3443 3444
+ 431 8
+ 431 1
+ 5 3447
= 3446 3448
all 3449
spec 34 230 406
spec 3450 1 3451
spec 3445 104 3452
subst 3435 3436 3426 3442 3453
refl 3431
law 3455
subst 3434 3430 3426 3454 3456
+ 3121 1
+ 17 1537
= 3458 3459
+ 127 1
= 3461 2945
all 3462
spec 23 5 406
spec 3463 230 3464
spec 3460 2318 3465
subst 3425 3431 3427 3457 3466
subst 3425 3427 3418 3429 3467
+ 3119 105
+ 3121 2290
= 3470 3458
refl 3469
law 3472
subst 3471 105 2318 2445 3473
+ 1 2290
= 3420 3475
refl 3419
law 3477
subst 3476 3094 3119 3250 3478
subst 3422 3469 3423 3474 3479
subst 3422 3423 3418 3468 3480
subst 3421 3419 3418 3481 3478
+ 3416 13
+ 119 407
+ 5 17
+ 3484 3485
= 3486 1
+ 1 3119
+ 104 3488
+ 5 3121
+ 119 3490
= 3491 1
+ 104 3119
+ 1 3493
+ 119 3121
+ 5 3495
= 3496 8
+ 119 25
+ 17 120
= 3498 3499
spec 2510 5 2511
spec 3500 230 3501
refl 3494
law 3503
subst 3497 3493 3417 3502 3504
spec 2506 3119 2512
subst 3492 3494 3418 3505 3506
+ 230 13
+ 104 3508
+ 407 3485
+ 119 3510
= 3511 120
= 3510 1
+ 1 3094
+ 5 3095
= 3515 8
refl 3514
law 3517
subst 3516 3094 3119 3250 3518
spec 3445 5 3452
subst 3513 3514 3488 3519 3520
refl 3509
law 3522
subst 3512 3508 3488 3521 3523
+ 3484 1
+ 119 1537
= 3525 3526
+ 3094 1
= 3528 2507
all 3529
spec 23 104 406
spec 3530 230 3531
spec 3527 13 3532
subst 3487 3509 3489 3524 3533
subst 3487 3489 3418 3507 3534
+ 3416 8
+ 3484 18
= 3537 3525
refl 3536
law 3539
subst 3538 8 13 2924 3540
+ 1 18
= 3411 3542
refl 3408
law 3544
subst 3543 3396 3416 3439 3545
subst 3415 3536 3483 3541 3546
subst 3415 3483 3418 3535 3547
subst 3415 3418 3419 3482 3548
subst 3414 105 17 3110 3549
subst 3412 3094 119 3100 3550
mp 3409 3410 3551
intro 3552
mp 3407 406 3553
intro 3554
gen 3555
mp 108 406 3556
intro 3557
dne 3558
mp 3401 406 3559
intro 3560
gen 3561
mp 123 406 3562
intro 3563
dne 3564
intro 3565
intro 3566
gen 3567
gen 3568
gen 3569
gen 3570
mp 137 3395 3571
intro 3572
= 2504 17
spec 1534 8 406
+ 230 18
= 3576 1
= 3576 13
+ 230 17
= 1 3579
refl 2290
law 3581
subst 3580 2290 104 406 3582
subst 1146 104 2290 3583 1148
+ 1 2321
+ 2290 1
+ 3579 5
= 1 3587
= 3587 1
+ 2321 1
+ 17 230
+ 3591 5
= 3592 1
+ 5 1673
spec 32 119 3428
+ 17 3094
= 3596 25
= 1532 1676
spec 15 119 406
spec 3598 1 3599
refl 2505
law 3601
subst 3597 120 1673 3600 3602
+ 3591 1
+ 17 1532
= 3604 3605
spec 3463 119 3464
spec 3606 1 3607
subst 3593 2505 3594 3603 3608
subst 3593 3594 3585 3595 3609
= 3587 13
spec 3598 5 3599
refl 3586
law 3613
subst 3611 2290 2321 3612 3614
subst 3589 3590 3585 3610 3615
subst 3588 3586 3585 3616 3614
+ 119 13
+ 230 3485
= 3619 1
+ 5 3579
= 3621 8
refl 3475
law 3623
subst 3622 2290 2321 3612 3624
all 3445
spec 34 119 406
spec 3626 1 3627
spec 2509 5 3628
subst 3620 3475 3585 3625 3629
= 3576 1532
refl 2504
law 3632
subst 3631 8 13 2924 3633
subst 3577 3618 3585 3630 3634
subst 3577 3585 3586 3617 3635
subst 3578 2290 104 3584 3636
subst 3577 105 17 3110 3637
mp 3574 3575 3638
intro 3639
mp 1536 406 3640
intro 3641
gen 3642
mp 108 406 3643
intro 3644
dne 3645
mp 2178 406 3646
intro 3647
gen 3648
mp 108 406 3649
intro 3650
dne 3651
intro 3652
intro 3653
gen 3654
gen 3655
gen 3656
mp 118 3573 3657
intro 3658
= 2425 1
spec 98 0 406
= 2427 1
subst 3662 5 1 406 2431
mp 3660 3661 3663
intro 3664
intro 3665
gen 3666
gen 3667
mp 103 3659 3668
intro 3669
spec 92 1 406
spec 3 1 406
mp 3 3671 3672
intro 3673
gen 3674
mp 95 3670 3675
intro 3676
= 1125 1
spec 87 0 406
mp 3678 3679 2684
intro 3680
gen 3681
mp 90 3677 3682
intro 3683
* 66 176
* 17 204
= 3685 3686
imp 81 3687
all 3688
* 56 0
* 1 0
* 5 3691
= 3690 3692
ind 81
* 66 0
= 3695 1
* 5 0
= 747 67
= 1 3697
mul0 1
law 3700
refl 3691
law 3702
subst 3699 3691 0 3701 3703
refl 3697
law 3705
subst 3698 0 3691 3704 3706
= 1 747
mul0 5
law 3709
subst 3708 3697 0 3710 3706
subst 1101 3697 3692 3707 3711
mul0 56
law 3713
subst 3696 0 3692 3712 3714
mp 3693 3694 3715
* 297 6
= 3717 1
+ 79 66
* 297 5
+ 3720 297
= 3721 1
+ 80 66
* 104 66
+ 3724 297
= 3725 1
+ 56 5
* 17 3727
+ 66 17
* 104 3729
= 3730 343
= 1 2293
mulS 5 1
law 3733
refl 204
law 3735
subst 3732 204 3727 3734 3736
refl 3728
law 3738
subst 3731 3727 204 3737 3739
= 1 3730
* 104 333
+ 3724 343
= 3742 3743
* 119 8
+ 267 720
= 3745 3746
all 3747
spec 71 17 406
spec 3748 56 3749
spec 3744 5 3750
subst 3741 3728 3723 3751 3739
subst 3726 3728 3686 3740 3752
+ 1 297
= 3721 3754
refl 3719
law 3756
subst 3755 79 80 406 3757
subst 3722 3723 3686 3753 3758
mulS 66 1
law 3760
subst 3718 3719 3686 3759 3761
intro 3762
gen 3763
mp 3689 3716 3764
gen 3765
gen 3766
mp 84 3684 3767
intro 3768
+ 104 17
* 3770 5
= 3771 1
* 1 18
* 5 3770
= 3774 1
+ 1160 61
+ 828 777
= 3777 1
+ 67 61
+ 140 777
= 3780 311
spec 63 1 406
spec 62 5 3782
refl 3779
law 3784
subst 3781 61 56 3783 3785
= 3777 2389
spec 62 17 3782
refl 3776
law 3789
subst 3787 1160 67 3788 3790
subst 3778 3779 74 3786 3791
* 5 105
+ 828 56
= 3793 3794
spec 70 17 2398
spec 3795 5 3796
subst 3775 3776 74 3792 3797
* 3770 1
* 1 3770
= 3799 3800
spec 63 18 406
spec 3801 1 3802
subst 3772 3773 74 3798 3803
gen 3804
gen 3805
gen 3806
mp 78 3769 3807
intro 3808
* 17 2567
+ 66 203
= 3810 3811
imp 69 3812
all 3813
* 5 1125
+ 56 3697
= 3815 3816
ind 69
* 17 2425
= 3819 1
+ 56 0
+ 66 0
= 3822 333
refl 3821
law 3824
subst 3823 0 3697 3711 3825
= 1 3822
add0 56
law 3828
subst 3827 3821 56 3829 3825
subst 405 3821 3816 3826 3830
= 3819 67
refl 3815
law 3833
subst 3832 1125 1 2684 3834
subst 3820 56 3816 3831 3835
mp 3817 3818 3836
* 104 2583
= 3838 1
* 17 9
* 104 2581
= 3841 1
+ 65 17
* 104 18
+ 3844 104
= 3845 1
+ 68 17
+ 297 140
+ 3848 104
= 3849 1
+ 67 17
+ 66 3851
+ 140 104
+ 297 3853
= 3854 298
mulS 17 1
law 3856
subst 2197 203 3851 3857 2199
refl 3852
law 3859
subst 3855 3851 203 3858 3860
+ 3848 1
+ 297 311
= 3862 3863
+ 1285 1
+ 257 8
= 3865 3866
all 3867
spec 23 66 406
spec 3868 67 3869
spec 3864 17 3870
subst 3850 3852 3811 3861 3871
= 3845 2318
refl 3843
law 3874
subst 3873 65 68 406 3875
subst 3846 3847 3811 3872 3876
mulS 17 8
law 3878
subst 3842 3843 3811 3877 3879
= 3838 343
refl 3810
law 3882
subst 3881 2567 9 2586 3883
subst 3839 3840 3811 3880 3884
intro 3885
gen 3886
mp 3814 3837 3887
gen 3888
gen 3889
mp 72 3809 3890
intro 3891
* 176 5
= 204 3893
imp 62 3894
all 3895
= 3691 48
ind 62
= 3697 1
subst 3899 0 48 1156 3701
mp 3897 3898 3900
= 2293 1
= 3729 1
+ 61 5
* 6 17
= 1 3905
spec 59 1 406
spec 58 5 3907
refl 3893
law 3909
subst 3906 3893 3904 3908 3910
= 3729 42
refl 3727
law 3913
subst 3912 56 61 406 3914
subst 3903 3904 3893 3911 3915
subst 3902 3727 3893 3916 3734
intro 3917
gen 3918
mp 3896 3901 3919
gen 3920
mp 64 3892 3921
intro 3922
* 6 176
+ 204 176
= 3924 3925
imp 58 3926
all 3927
* 176 0
+ 3691 0
= 3929 3930
ind 58
* 6 0
= 3933 1
+ 3697 0
= 1 3935
add0 3691
law 3937
refl 3930
law 3939
subst 3936 3930 3691 3938 3940
subst 1101 3691 3930 3941 3704
mul0 176
law 3943
subst 3934 0 3930 3942 3944
mp 3931 3932 3945
* 151 6
= 3947 1
+ 55 6
+ 1570 151
= 3950 1
+ 57 6
+ 66 5
+ 3953 151
= 3954 1
+ 57 5
s 3956
+ 3953 17
s 3958
= 3959 1
+ 3727 1
s 3961
+ 3729 5
s 3963
= 3964 1
+ 3727 176
+ 3729 6
= 3967 2898
refl 3966
law 3969
subst 3968 3727 204 3737 3970
= 1 3967
addS 3727 1
law 3973
subst 3972 3966 3962 3974 3970
subst 3965 3966 3925 3971 3975
= 3959 176
+ 3953 1
+ 333 5
= 3978 3979
+ 297 5
+ 3981 1
+ 298 5
= 3982 3983
all 3984
spec 29 56 406
spec 3985 1 3986
spec 3980 5 3987
refl 3957
law 3989
subst 3977 3956 3961 3988 3990
subst 3960 3962 3925 3976 3991
addS 57 5
law 3993
subst 3955 3957 3925 3992 3994
= 3950 2902
refl 3949
law 3997
subst 3996 55 57 406 3998
subst 3951 3952 3925 3995 3999
mulS 6 1
law 4001
subst 3948 3949 3925 4000 4002
intro 4003
gen 4004
mp 3928 3946 4005
gen 4006
mp 60 3923 4007
intro 4008
= 2387 1
+ 3691 1
+ 3697 5
= 4012 1
= 4012 13
refl 4011
law 4015
subst 4014 3691 0 3701 4016
subst 4013 2 1 3672 4017
mulS 1 0
law 4019
subst 4010 4011 1 4018 4020
gen 4021
mp 54 4009 4022
intro 4023
* 0 176
= 4025 0
imp 49 4026
all 4027
* 0 0
= 4029 0
ind 49
mul0 0
law 4032
mp 4030 4031 4033
* 0 6
= 4035 1
+ 48 0
+ 387 0
= 4038 1
add0 48
law 4040
subst 4039 48 0 406 4041
mulS 0 1
law 4043
subst 4036 4037 0 4042 4044
intro 4045
gen 4046
mp 4028 4034 4047
mp 50 4024 4048
intro 4049
= 105 25
imp 4051 1279
= 120 8
imp 4053 2216
all 4054
spec 40 17 406
spec 4055 5 4056
spec 4052 1 4057
= 127 1
= 2985 1
spec 14 5 2677
subst 4060 13 8 4061 406
subst 4059 42 8 4062 3027
mp 36 4058 4063
intro 4064
gen 4065
gen 4066
gen 4067
mp 47 4050 4068
intro 4069
+ 17 176
= 4071 2567
imp 4072 37
imp 38 4073
all 4074
= 2425 1125
imp 4076 96
ind 38
subst 3662 1125 1 2684 406
subst 274 2425 1 4079 2916
intro 4080
mp 4077 4078 4081
= 2980 9
inj 25 8
law 4084
+ 104 6
= 4086 1
subst 4087 2567 9 2586 406
= 1 4086
addS 17 1
law 4090
refl 4071
law 4092
subst 4089 4071 2980 4091 4093
subst 2983 4071 9 4088 4094
mp 4083 4085 4095
mp 36 406 4096
intro 4097
intro 4098
gen 4099
mp 4075 4082 4100
gen 4101
gen 4102
mp 41 4070 4103
intro 4104
+ 104 18
= 4106 1
+ 3770 5
= 4108 1
+ 3485 1
+ 17 104
+ 4111 1
+ 17 105
= 4112 4113
spec 3463 17 3464
spec 4114 1 4115
= 4108 13
spec 2996 5 2997
refl 19
law 4119
subst 4117 18 3485 4118 4120
subst 4109 4110 31 4116 4121
= 1 4108
+ 3770 1
+ 104 25
= 4124 4125
= 3586 2504
all 4127
spec 23 17 406
spec 4128 5 4129
spec 4126 1 4130
subst 4123 19 20 4131 4120
subst 4107 19 31 4122 4132
gen 4133
gen 4134
gen 4135
mp 35 4105 4136
intro 4137
+ 17 13
+ 127 17
= 1 4140
spec 4128 1 4129
spec 3462 5 4142
refl 26
law 4144
subst 4141 26 4139 4143 4145
= 4106 105
refl 20
law 4148
subst 4147 8 13 2924 4149
subst 4107 4139 26 4146 4150
subst 4109 20 26 4151 4131
gen 4152
gen 4153
gen 4154
mp 30 4138 4155
intro 4156
+ 18 176
+ 17 2567
= 4158 4159
imp 21 4160
all 4161
+ 8 0
+ 5 1125
= 4163 4164
ind 21
+ 18 0
= 4167 1
= 18 25
= 1 2425
refl 1125
law 4171
subst 4170 1125 1 2684 4172
refl 8
law 4174
subst 4169 1 1125 4173 4175
add0 8
law 4177
subst 4168 8 4164 4176 4178
mp 4165 4166 4179
+ 3770 6
= 4181 1
s 19
s 4108
= 4184 1
s 20
s 4106
= 4187 1
+ 17 9
+ 104 2581
= 4190 105
refl 4189
law 4192
subst 4191 9 2567 2589 4193
= 1 4190
addS 17 8
law 4196
subst 4195 4189 4186 4197 4193
subst 4188 4189 4159 4194 4198
= 4184 176
refl 4183
law 4201
subst 4200 19 20 406 4202
subst 4185 4186 4159 4199 4203
addS 18 1
law 4205
subst 4182 4183 4159 4204 4206
intro 4207
gen 4208
mp 4162 4180 4209
gen 4210
gen 4211
mp 24 4157 4212
intro 4213
+ 176 5
= 2567 4215
imp 14 4216
all 4217
= 1125 2
ind 14
+ 0 5
= 1 4221
refl 2
law 4223
subst 4222 2 1 3672 4224
subst 3660 1 2 4225 2684
mp 4219 4220 4226
s 13
+ 6 17
= 1 4229
spec 11 1 406
spec 10 5 4231
refl 4215
law 4233
subst 4230 4215 4228 4232 4234
= 2581 176
refl 9
law 4237
subst 4236 8 13 406 4238
subst 2582 4228 4215 4235 4239
subst 2910 9 4215 4240 2586
intro 4241
gen 4242
mp 4218 4227 4243
gen 4244
mp 16 4214 4245
intro 4246
+ 6 176
s 2567
= 4248 4249
imp 10 4250
all 4251
+ 176 0
= 4253 2681
ind 10
+ 6 0
= 4256 1
subst 2851 1 1125 4173 2873
add0 176
law 4259
subst 4257 176 2681 4258 4260
mp 4254 4255 4261
+ 151 6
= 4263 1
s 7
s 2911
= 4266 1
s 9
s 2581
= 4269 176
refl 4268
law 4271
subst 4270 9 2567 2589 4272
= 4266 176
refl 4265
law 4275
subst 4274 7 9 406 4276
subst 4267 4268 4249 4273 4277
addS 6 1
law 4279
subst 4264 4265 4249 4278 4280
intro 4281
gen 4282
mp 4252 4262 4283
gen 4284
mp 12 4247 4285
intro 4286
+ 0 176
= 4288 176
imp 3 4289
all 4290
+ 0 0
= 4292 0
ind 3
add0 0
law 4295
mp 4293 4294 4296
+ 0 6
= 4298 1
s 2
s 4221
= 4301 176
refl 4300
law 4303
subst 4302 2 1 406 4304
addS 0 1
law 4306
subst 4299 4300 176 4305 4307
intro 4308
gen 4309
mp 4291 4297 4310
mp 4 4287 4311"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((n1 * n3) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n4) + n6) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n5) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((n3 * n4) = n5)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 * n3) = n2)) → ((∃ n3 : Nat, ((n0 * n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (((n1 * n3) + n6) = n2))))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n4) + n6) = n1))))) → ((((n0 = 0) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n5) + n6) = n2))))) → ((n3 * n4) = n5)))))))))))) :=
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
