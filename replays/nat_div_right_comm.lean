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
  peanis_table% "v n5
z
= 0 1
v n3
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n6
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
s 15
+ 16 7
v n7
= 17 18
imp 19 11
all 20
imp 21 11
v n4
* 9 23
+ 24 7
= 25 18
imp 26 11
imp 22 27
imp 28 11
imp 29 11
all 30
imp 31 11
imp 14 32
imp 33 11
imp 5 34
imp 35 11
= 23 1
v n2
= 38 1
imp 37 39
= 8 0
imp 41 11
all 42
imp 43 11
= 17 9
imp 45 11
all 46
imp 47 11
* 0 3
+ 49 7
= 50 23
imp 51 11
imp 48 52
imp 53 11
imp 54 11
all 55
imp 56 11
imp 44 57
imp 58 11
imp 40 59
imp 60 11
= 15 1
imp 37 62
* 0 38
+ 64 7
= 65 18
imp 66 11
imp 48 67
imp 68 11
imp 69 11
all 70
imp 71 11
imp 44 72
imp 73 11
imp 63 74
imp 75 11
= 7 1
imp 2 77
* 9 15
+ 79 7
= 80 38
imp 81 11
imp 22 82
imp 83 11
imp 84 11
all 85
imp 86 11
imp 14 87
imp 88 11
imp 78 89
imp 90 11
= 38 7
imp 91 92
imp 76 93
imp 61 94
imp 36 95
all 96
all 97
all 98
all 99
all 100
all 101
all 102"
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
+ 51 1
= 199 5
imp 200 86
all 201
imp 202 86
imp 203 180
all 204
= 199 6
imp 206 86
all 207
imp 208 86
all 209
s 104
= 7 211
imp 212 86
all 213
imp 214 86
* 211 1
+ 216 5
= 217 17
imp 218 86
all 219
imp 220 86
imp 221 86
imp 215 222
imp 223 86
imp 224 86
all 225
imp 226 86
all 227
all 228
= 7 104
imp 230 86
all 231
imp 232 86
+ 66 1
= 234 104
imp 235 86
imp 233 236
imp 237 86
imp 238 86
all 239
imp 240 86
imp 241 86
all 242
imp 243 86
imp 203 244
all 245
all 246
= 17 0
= 1 104
imp 248 249
= 199 104
imp 251 86
all 252
imp 253 86
* 104 1
+ 255 5
= 256 119
imp 257 86
all 258
imp 259 86
imp 260 86
imp 233 261
imp 262 86
imp 254 263
imp 264 86
imp 250 265
imp 266 86
imp 238 267
all 268
all 269
all 270
all 271
= 5 0
= 1 17
imp 273 274
= 199 17
imp 276 86
all 277
imp 278 86
= 7 17
imp 280 86
all 281
imp 282 86
+ 67 5
= 284 104
imp 285 86
all 286
imp 287 86
imp 288 86
imp 283 289
imp 290 86
imp 279 291
imp 292 86
imp 275 293
imp 294 86
imp 295 86
all 296
imp 297 86
all 298
all 299
imp 183 283
all 301
all 302
s 119
+ 304 1
v n5
s 306
= 305 307
imp 308 86
all 309
imp 310 86
* 304 5
+ 312 104
= 313 306
* 304 1
+ 315 17
= 316 306
imp 317 187
imp 314 318
imp 311 319
all 320
all 321
all 322
all 323
all 324
all 325
+ 211 1
= 327 306
imp 328 86
all 329
imp 330 86
* 119 104
+ 332 17
= 333 306
imp 334 86
imp 331 335
imp 336 86
= 7 306
imp 338 86
all 339
imp 340 86
* 119 5
+ 342 1
= 343 306
imp 344 86
imp 341 345
imp 346 86
= 104 5
= 17 1
imp 349 86
imp 348 350
imp 351 86
imp 347 352
imp 337 353
all 354
all 355
all 356
all 357
all 358
all 359
imp 248 273
= 7 119
imp 362 86
all 363
imp 364 86
* 104 17
+ 366 1
= 367 119
imp 368 86
imp 365 369
imp 370 86
imp 371 86
all 372
imp 373 86
imp 254 374
imp 375 86
imp 361 376
imp 377 86
imp 267 238
imp 378 379
imp 254 380
all 381
all 382
all 383
all 384
imp 267 235
imp 378 386
all 387
all 388
all 389
all 390
imp 273 174
imp 279 241
imp 393 86
imp 392 394
imp 395 86
all 236
imp 397 86
imp 396 398
all 399
all 400
all 401
= 305 104
imp 403 86
all 404
imp 405 86
s 125
+ 407 1
= 408 127
imp 409 86
all 410
imp 411 86
imp 100 412
imp 406 413
all 414
all 415
all 416
all 417
* 17 6
= 327 419
imp 420 86
all 421
imp 422 86
imp 396 423
imp 279 424
all 425
all 426
all 427
+ 140 1
= 429 119
imp 430 86
all 431
imp 432 86
imp 187 433
imp 433 187
imp 435 86
imp 434 436
imp 437 86
imp 378 438
imp 254 439
all 440
all 441
all 442
all 443
imp 248 174
imp 365 431
imp 446 86
imp 447 86
all 448
imp 449 86
imp 254 450
imp 451 86
imp 445 452
imp 453 86
imp 454 96
imp 378 455
all 456
all 457
all 458
all 459
= 234 0
imp 461 86
imp 233 462
imp 463 86
imp 464 86
all 465
imp 466 86
imp 279 467
imp 468 86
imp 392 469
imp 470 86
imp 471 174
all 472
all 473
= 306 0
imp 475 86
hyp
= 119 0
imp 478 86
= 8 104
imp 480 86
all 481
imp 482 86
= 120 5
imp 484 86
all 485
imp 486 86
= 8 119
imp 488 86
all 489
imp 490 86
= 104 1
imp 491 492
imp 487 493
spec 197 17 477
spec 494 1 495
v n6
* 497 104
+ 498 1
= 499 17
imp 500 86
all 501
imp 502 86
imp 113 503
imp 503 113
imp 505 86
imp 504 506
imp 475 174
= 199 497
imp 509 86
all 510
imp 511 86
v n7
= 7 513
imp 514 86
all 515
imp 516 86
* 497 5
+ 518 1
= 519 17
imp 520 86
imp 517 521
imp 522 86
imp 523 86
all 524
imp 525 86
imp 512 526
imp 527 86
imp 508 528
imp 529 86
= 199 513
imp 531 86
all 532
imp 533 86
= 497 0
imp 535 273
v n8
= 7 537
imp 538 86
all 539
imp 540 86
* 513 17
+ 542 1
= 543 104
imp 544 86
imp 541 545
imp 546 86
imp 547 86
all 548
imp 549 86
imp 534 550
imp 551 86
imp 536 552
imp 553 86
* 513 5
+ 555 1
= 556 104
imp 557 86
all 558
imp 559 86
imp 187 560
imp 560 187
imp 562 86
imp 561 563
imp 564 86
imp 554 565
imp 534 566
= 199 537
imp 568 86
all 569
imp 570 86
= 513 0
imp 572 273
v n9
= 7 574
imp 575 86
all 576
imp 577 86
* 537 17
+ 579 1
= 580 119
imp 581 86
imp 578 582
imp 583 86
imp 584 86
all 585
imp 586 86
imp 571 587
imp 588 86
imp 573 589
imp 590 86
* 537 5
+ 592 1
= 593 119
imp 594 86
all 595
imp 596 86
imp 187 597
imp 597 187
imp 599 86
imp 598 600
imp 601 86
imp 591 602
imp 571 603
all 604
= 367 306
imp 606 86
imp 365 607
imp 608 86
imp 609 86
all 610
imp 611 86
imp 254 612
imp 613 86
imp 361 614
imp 615 86
= 429 306
imp 617 86
all 618
imp 619 86
imp 187 620
imp 620 187
imp 622 86
imp 621 623
imp 624 86
imp 616 625
imp 254 626
all 627
all 628
spec 443 5 477
spec 629 306 630
spec 605 1 631
spec 567 17 632
= 0 306
imp 634 86
= 2 497
imp 636 86
all 637
imp 638 86
= 0 1
imp 640 86
imp 641 203
imp 94 642
spec 193 0 477
spec 643 306 644
spec 94 306 477
mp 639 645 646
refl 0
law 648
subst 174 0 306 477 649
mp 475 477 650
intro 651
mp 635 647 652
mp 512 633 653
mp 530 654 477
mp 505 477 477
intro 656
intro 657
mp 507 655 658
intro 659
dne 660
* 306 498
+ 662 1
= 663 513
imp 664 86
all 665
imp 666 86
imp 503 667
imp 667 503
imp 669 86
imp 668 670
imp 478 273
= 199 306
imp 673 86
all 674
imp 675 86
= 7 497
imp 677 86
all 678
imp 679 86
* 306 17
+ 681 1
= 682 513
imp 683 86
imp 680 684
imp 685 86
imp 686 86
all 687
imp 688 86
imp 676 689
imp 690 86
imp 672 691
imp 692 86
imp 475 248
= 499 537
imp 695 86
imp 517 696
imp 697 86
imp 698 86
all 699
imp 700 86
imp 512 701
imp 702 86
imp 694 703
imp 704 86
= 519 537
imp 706 86
all 707
imp 708 86
imp 483 709
imp 709 483
imp 711 86
imp 710 712
imp 713 86
imp 705 714
imp 512 715
= 543 574
imp 717 86
imp 541 718
imp 719 86
imp 720 86
all 721
imp 722 86
imp 534 723
imp 724 86
imp 536 725
imp 726 86
= 556 574
imp 728 86
all 729
imp 730 86
imp 187 731
imp 731 187
imp 733 86
imp 732 734
imp 735 86
imp 727 736
imp 534 737
all 738
v n10
= 367 740
imp 741 86
imp 365 742
imp 743 86
imp 744 86
all 745
imp 746 86
imp 254 747
imp 748 86
imp 361 749
imp 750 86
= 429 740
imp 752 86
all 753
imp 754 86
imp 187 755
imp 755 187
imp 757 86
imp 756 758
imp 759 86
imp 751 760
imp 254 761
all 762
all 763
spec 443 497 477
spec 764 119 765
spec 739 5 766
spec 716 681 767
= 0 119
imp 769 86
= 2 306
imp 771 86
all 772
imp 773 86
spec 643 119 644
spec 94 119 477
mp 774 775 776
subst 174 0 119 477 649
mp 478 477 778
intro 779
mp 770 777 780
mp 676 768 781
mp 693 782 477
mp 669 477 477
intro 784
intro 785
mp 671 783 786
intro 787
dne 788
* 306 104
* 497 790
+ 791 1
= 792 513
imp 793 86
all 794
imp 795 86
= 663 791
imp 797 86
all 798
imp 799 86
* 513 119
* 497 801
+ 802 1
* 497 119
* 513 804
= 803 805
imp 806 86
all 807
imp 808 86
+ 805 1
= 810 5
imp 811 86
all 812
imp 813 86
= 803 5
imp 815 86
all 816
imp 817 86
imp 814 818
imp 809 819
* 537 306
* 513 821
+ 822 1
= 823 17
imp 824 86
all 825
imp 826 86
= 823 5
imp 828 86
all 829
imp 830 86
imp 100 831
imp 827 832
all 833
* 306 138
* 119 681
spec 117 836 477
spec 834 835 837
spec 820 497 838
= 836 835
= 662 1
imp 841 818
spec 102 836 477
spec 842 835 843
* 119 306
* 17 845
= 1 791
= 791 1
* 17 119
* 306 849
* 104 306
* 497 851
= 852 1
* 306 119
* 17 854
* 497 306
* 104 856
= 857 255
* 497 1
* 1 497
= 859 860
spec 63 306 477
spec 861 119 862
refl 855
law 864
subst 858 854 845 863 865
* 17 306
* 867 119
* 104 497
* 869 1
* 104 859
= 870 871
* 342 1
* 119 56
= 873 874
all 875
spec 83 17 477
spec 876 306 877
spec 872 119 878
* 681 119
* 498 306
* 1 306
= 881 882
spec 861 17 862
refl 880
law 885
subst 883 681 867 884 886
= 1 881
* 498 1
* 497 255
= 889 890
* 555 1
* 513 56
= 892 893
all 894
spec 83 306 477
spec 895 17 896
spec 891 119 897
subst 888 880 850 898 886
subst 853 880 868 887 899
subst 853 868 855 879 900
subst 853 855 846 866 901
= 791 859
* 306 1
= 904 882
spec 63 119 477
spec 905 17 906
refl 835
law 908
subst 903 138 849 907 909
subst 848 850 846 902 910
subst 847 835 846 911 909
* 119 867
* 306 869
= 914 1
* 849 306
* 851 1
* 104 904
= 917 918
spec 876 119 877
spec 919 306 920
* 138 306
* 790 497
= 923 860
refl 922
law 925
subst 924 138 849 907 926
= 1 923
* 790 1
* 306 255
= 929 930
* 518 1
* 497 56
= 932 933
all 934
spec 83 119 477
spec 935 17 936
spec 931 306 937
subst 928 922 913 938 926
subst 915 922 916 927 939
subst 915 916 846 921 940
= 662 904
refl 836
law 943
subst 942 681 867 884 944
subst 841 913 846 941 945
subst 841 846 835 912 946
mp 840 844 947
mp 800 839 948
+ 513 1
= 950 513
imp 951 86
all 952
imp 953 86
= 810 537
imp 955 86
all 956
imp 957 86
+ 537 1
= 959 5
imp 960 86
all 961
imp 962 86
imp 963 814
imp 958 964
* 513 306
* 537 966
+ 967 1
= 968 17
imp 969 86
all 970
imp 971 86
= 968 5
imp 973 86
all 974
imp 975 86
imp 100 976
imp 972 977
all 978
spec 117 835 477
spec 979 497 980
spec 965 497 981
+ 790 1
= 983 119
imp 984 86
all 985
imp 986 86
imp 987 796
imp 796 987
imp 989 86
imp 988 990
= 104 0
imp 475 992
+ 804 1
= 994 513
imp 995 86
imp 517 996
imp 997 86
imp 998 86
all 999
imp 1000 86
imp 512 1001
imp 1002 86
imp 993 1003
imp 1004 86
imp 535 478
+ 966 1
= 1007 537
imp 1008 86
imp 541 1009
imp 1010 86
imp 1011 86
all 1012
imp 1013 86
imp 534 1014
imp 1015 86
imp 1006 1016
imp 1017 86
= 8 306
imp 1019 86
all 1020
imp 1021 86
= 556 537
imp 1023 86
all 1024
imp 1025 86
imp 1022 1026
imp 1026 1022
imp 1028 86
imp 1027 1029
imp 1030 86
imp 1018 1031
imp 534 1032
= 580 574
imp 1034 86
imp 578 1035
imp 1036 86
imp 1037 86
all 1038
imp 1039 86
imp 571 1040
imp 1041 86
imp 573 1042
imp 1043 86
= 593 574
imp 1045 86
all 1046
imp 1047 86
imp 187 1048
imp 1048 187
imp 1050 86
imp 1049 1051
imp 1052 86
imp 1044 1053
imp 571 1054
all 1055
spec 764 306 765
spec 1056 104 1057
spec 1033 138 1058
mp 512 1059 653
mp 1005 1060 477
mp 988 477 477
intro 1062
intro 1063
mp 991 1061 1064
intro 1065
dne 1066
imp 478 248
imp 680 985
imp 1069 86
imp 1070 86
all 1071
imp 1072 86
imp 676 1073
imp 1074 86
imp 1068 1075
imp 1076 86
= 519 306
imp 1078 86
imp 517 1079
imp 1080 86
imp 1081 86
all 1082
imp 1083 86
imp 512 1084
imp 1085 86
imp 508 1086
imp 1087 86
all 1079
imp 1089 86
imp 1088 1090
= 234 497
imp 1092 86
imp 233 1093
imp 1094 86
imp 1095 86
all 1096
imp 1097 86
imp 279 1098
imp 1099 86
imp 392 1100
imp 1101 86
all 1093
imp 1103 86
imp 1102 1104
all 1105
spec 401 104 477
spec 1106 119 1107
spec 1091 17 1108
mp 1077 1109 477
mp 987 1067 1110
mp 796 982 1111
= 497 497
= 513 1
imp 1114 963
spec 102 497 477
spec 1115 497 1116
refl 497
law 1118
mp 1113 1117 1119
mp 954 1112 1120
mp 796 949 1121
mp 667 789 1122
mp 503 661 1123
mp 113 496 1124
* 306 5
+ 1126 1
= 1127 119
imp 1128 86
all 1129
imp 1130 86
imp 483 1131
imp 1131 483
imp 1133 86
imp 1132 1134
= 994 306
imp 1136 86
imp 517 1137
imp 1138 86
imp 1139 86
all 1140
imp 1141 86
imp 512 1142
imp 1143 86
imp 993 1144
imp 1145 86
imp 491 1090
imp 1090 491
imp 1148 86
imp 1147 1149
imp 1150 86
imp 1146 1151
imp 512 1152
= 543 497
imp 1154 86
imp 541 1155
imp 1156 86
imp 1157 86
all 1158
imp 1159 86
imp 534 1160
imp 1161 86
imp 536 1162
imp 1163 86
= 556 497
imp 1165 86
all 1166
imp 1167 86
imp 187 1168
imp 1168 187
imp 1170 86
imp 1169 1171
imp 1172 86
imp 1164 1173
imp 534 1174
all 1175
= 367 513
imp 1177 86
imp 365 1178
imp 1179 86
imp 1180 86
all 1181
imp 1182 86
imp 254 1183
imp 1184 86
imp 361 1185
imp 1186 86
= 429 513
imp 1188 86
all 1189
imp 1190 86
imp 187 1191
imp 1191 187
imp 1193 86
imp 1192 1194
imp 1195 86
imp 1187 1196
imp 254 1197
all 1198
all 1199
spec 443 104 477
spec 1200 119 1201
spec 1176 17 1202
spec 1153 1 1203
mp 676 1204 781
mp 1077 1205 477
mp 1133 477 477
intro 1207
intro 1208
mp 1135 1206 1209
intro 1210
dne 1211
* 497 1126
+ 1213 1
= 1214 513
imp 1215 86
all 1216
imp 1217 86
imp 1131 1218
imp 1218 1131
imp 1220 86
imp 1219 1221
* 119 1
spec 1033 1223 1058
mp 512 1224 653
mp 1005 1225 477
mp 1220 477 477
intro 1227
intro 1228
mp 1222 1226 1229
intro 1230
dne 1231
* 306 518
+ 1233 1
= 1234 513
imp 1235 86
all 1236
imp 1237 86
= 1214 1233
imp 1239 86
all 1240
imp 1241 86
* 497 17
* 513 1243
+ 1244 1
* 497 542
= 1245 1246
imp 1247 86
all 1248
imp 1249 86
+ 1246 1
= 1251 5
imp 1252 86
all 1253
imp 1254 86
= 1245 5
imp 1256 86
all 1257
imp 1258 86
imp 1255 1259
imp 1250 1260
* 513 104
* 537 1262
+ 1263 1
= 1264 17
imp 1265 86
all 1266
imp 1267 86
= 1264 5
imp 1269 86
all 1270
imp 1271 86
imp 100 1272
imp 1268 1273
all 1274
* 119 904
* 306 1223
spec 117 1277 477
spec 1275 1276 1278
spec 1261 497 1279
= 1277 1276
= 1213 1
imp 1282 1259
spec 102 1277 477
spec 1283 1276 1284
* 1 845
= 1 1233
= 1233 1
* 119 882
* 5 497
* 306 1290
= 1291 1
* 1 119
* 1293 306
* 5 306
* 1295 1
* 5 904
= 1296 1297
spec 83 1 477
spec 82 119 1299
spec 1298 306 1300
* 1223 306
* 1126 497
= 1303 860
spec 905 1 906
refl 1302
law 1306
subst 1304 1223 1293 1305 1307
= 1 1303
* 1126 1
* 306 56
= 1310 1311
spec 935 1 936
spec 1312 306 1313
subst 1309 1302 1289 1314 1307
subst 1292 1302 1294 1308 1315
subst 1292 1294 1286 1301 1316
= 1233 904
spec 861 1 862
refl 1276
law 1320
subst 1318 904 882 1319 1321
subst 1288 1289 1286 1317 1322
subst 1287 1276 1286 1323 1321
* 306 1293
* 497 1295
= 1326 1
* 1 854
* 5 856
= 1329 56
refl 1328
law 1331
subst 1330 854 845 863 1332
* 882 119
* 1290 1
* 5 859
= 1335 1336
spec 82 306 1299
spec 1337 119 1338
* 904 119
* 518 306
= 1341 882
refl 1340
law 1343
subst 1342 904 882 1319 1344
= 1 1341
spec 895 1 896
spec 934 119 1347
subst 1346 1340 1325 1348 1344
subst 1327 1340 1334 1345 1349
subst 1327 1334 1328 1339 1350
subst 1327 1328 1286 1333 1351
= 1213 859
refl 1277
law 1354
subst 1353 1223 1293 1305 1355
subst 1282 1325 1286 1352 1356
subst 1282 1286 1276 1324 1357
mp 1281 1285 1358
mp 1242 1280 1359
= 1251 537
imp 1361 86
all 1362
imp 1363 86
imp 963 1255
imp 1364 1365
* 537 104
* 513 1367
+ 1368 1
= 1369 17
imp 1370 86
all 1371
imp 1372 86
= 1369 5
imp 1374 86
all 1375
imp 1376 86
imp 100 1377
imp 1373 1378
all 1379
spec 117 1276 477
spec 1380 497 1381
spec 1366 497 1382
all 521
imp 1384 86
imp 1385 1238
imp 1238 1385
imp 1387 86
imp 1386 1388
spec 716 904 767
mp 676 1390 781
mp 693 1391 477
mp 1386 477 477
intro 1393
intro 1394
mp 1389 1392 1395
intro 1396
dne 1397
imp 535 174
imp 541 558
imp 1400 86
imp 1401 86
all 1402
imp 1403 86
imp 534 1404
imp 1405 86
imp 1399 1406
imp 1407 86
imp 1408 560
= 234 119
imp 1410 86
imp 233 1411
imp 1412 86
imp 1413 86
all 1414
imp 1415 86
imp 279 1416
imp 1417 86
imp 392 1418
imp 1419 86
all 1411
imp 1421 86
imp 1420 1422
all 1423
spec 401 5 477
spec 1424 306 1425
spec 1409 1 1426
mp 530 1427 477
mp 1385 1398 1428
mp 1238 1383 1429
mp 954 1430 1120
mp 1238 1360 1431
mp 1218 1232 1432
mp 1131 1212 1433
mp 483 1125 1434
mp 349 477 1435
intro 1436
= 1 5
mp 1068 477 477
intro 1439
intro 1440
mp 1076 477 1441
intro 1442
dne 1443
mp 478 1444 477
refl 17
law 1446
subst 249 17 0 1445 1447
= 519 0
imp 1449 86
imp 517 1450
imp 1451 86
imp 1452 86
all 1453
imp 1454 86
imp 512 1455
imp 1456 86
imp 508 1457
imp 1458 86
= 556 0
imp 1460 86
imp 541 1461
imp 1462 86
imp 1463 86
all 1464
imp 1465 86
imp 534 1466
imp 1467 86
imp 1399 1468
imp 1469 86
imp 1470 174
spec 473 306 477
spec 1471 1 1472
= 543 5
imp 1474 86
imp 541 1475
imp 1476 86
imp 1477 86
all 1478
imp 1479 86
imp 534 1480
imp 1481 86
imp 536 1482
imp 1483 86
mp 672 477 477
intro 1485
intro 1486
mp 692 477 1487
intro 1488
dne 1489
mp 478 1490 477
subst 1484 5 0 1491 477
mp 1459 1473 1492
subst 96 0 17 1448 1493
refl 1
law 1495
subst 1438 1 17 1494 1496
mp 349 477 1497
intro 1498
mp 479 1437 1499
intro 1500
dne 1501
mp 349 477 1502
intro 1503
mp 508 477 477
intro 1505
intro 1506
mp 529 477 1507
intro 1508
dne 1509
mp 475 1510 477
subst 1438 1 0 1511 1496
= 983 0
imp 1513 86
imp 680 1514
imp 1515 86
imp 1516 86
all 1517
imp 1518 86
imp 676 1519
imp 1520 86
imp 1068 1521
imp 1522 86
imp 1459 174
spec 473 119 477
spec 1524 17 1525
= 994 5
imp 1527 86
imp 517 1528
imp 1529 86
imp 1530 86
all 1531
imp 1532 86
imp 512 1533
imp 1534 86
imp 993 1535
imp 1536 86
mp 993 477 477
intro 1538
intro 1539
mp 1004 477 1540
intro 1541
dne 1542
mp 475 1543 477
subst 1537 104 0 1544 477
mp 1523 1526 1545
subst 492 0 1 1512 1546
mp 349 477 1547
intro 1548
mp 476 1504 1549
intro 1550
dne 1551
intro 1552
intro 1553
intro 1554
intro 1555
gen 1556
gen 1557
gen 1558
gen 1559
gen 1560
gen 1561
gen 1562
intro 1563
= 0 0
imp 273 1565
* 17 0
+ 1567 1
= 1568 0
imp 1569 86
imp 233 1570
imp 1571 86
imp 1572 86
all 1573
imp 1574 86
imp 279 1575
imp 1576 86
imp 1566 1577
imp 1578 86
= 367 0
imp 1580 86
imp 365 1581
imp 1582 86
imp 1583 86
all 1584
imp 1585 86
imp 254 1586
imp 1587 86
imp 361 1588
imp 1589 86
= 429 0
imp 1591 86
imp 365 1592
imp 1593 86
imp 1594 86
all 1595
imp 1596 86
imp 254 1597
imp 1598 86
imp 445 1599
imp 1600 86
imp 1601 96
imp 1590 1602
imp 992 273
= 199 119
imp 1605 86
all 1606
imp 1607 86
= 139 0
imp 1609 86
imp 341 1610
imp 1611 86
imp 1612 86
all 1613
imp 1614 86
imp 1608 1615
imp 1616 86
imp 1604 1617
imp 1618 86
imp 992 174
= 343 0
imp 1621 86
imp 341 1622
imp 1623 86
imp 1624 86
all 1625
imp 1626 86
imp 1608 1627
imp 1628 86
imp 1620 1629
imp 1630 86
imp 1631 96
imp 1619 1632
all 1633
all 1603
all 1635
spec 459 0 477
spec 1636 5 1637
spec 1634 1 1638
spec 1603 0 1639
mp 471 1640 477
intro 649
mp 1566 477 1642
* 5 0
+ 1644 0
= 1645 0
imp 1646 86
imp 279 1647
imp 1648 86
spec 1573 0 477
mp 279 477 477
+ 1567 0
= 1652 1
+ 0 0
add0 0
law 1655
+ 1 0
= 1652 1657
mul0 5
law 1659
refl 1645
law 1661
subst 1658 1644 0 1660 1662
subst 1653 1654 0 1656 1663
mp 1646 1651 1664
intro 1665
mp 1649 1650 1666
intro 1667
intro 1668
mp 1576 1643 1669
intro 1670
mp 1579 1641 1671
intro 1672
gen 1673
gen 1674
mp 474 1564 1675
intro 1676
imp 248 86
mp 375 477 477
intro 1679
intro 1680
mp 377 477 1681
intro 1682
dne 1683
= 0 17
imp 1685 86
= 2 104
imp 1687 86
all 1688
imp 1689 86
spec 643 17 644
spec 94 17 477
mp 1690 1691 1692
subst 174 0 17 477 649
mp 248 477 1694
intro 1695
mp 1686 1693 1696
mp 254 1684 1697
= 139 306
imp 1699 86
imp 341 1700
imp 1701 86
imp 1702 86
all 1703
imp 1704 86
imp 1608 1705
imp 1706 86
imp 1604 1707
mp 1706 477 477
intro 1709
intro 1710
mp 1708 477 1711
intro 1712
dne 1713
= 0 104
imp 1715 86
= 2 119
imp 1717 86
all 1718
imp 1719 86
spec 643 104 644
spec 94 104 477
mp 1720 1721 1722
subst 174 0 104 477 649
mp 992 477 1724
intro 1725
mp 1716 1723 1726
mp 1608 1714 1727
= 104 17
imp 1729 170
= 152 306
imp 1731 86
all 1732
imp 1733 86
+ 332 5
= 1735 306
imp 1736 86
imp 1734 1737
imp 1738 86
= 327 497
imp 1740 86
all 1741
imp 1742 86
+ 854 17
= 1744 497
imp 1745 86
imp 1743 1746
imp 1747 86
= 983 497
imp 1749 86
imp 680 1750
imp 1751 86
= 119 104
imp 1753 350
imp 1754 86
imp 1752 1755
imp 1748 1756
= 305 513
imp 1758 86
all 1759
imp 1760 86
+ 856 104
= 1762 513
imp 1763 86
imp 1761 1764
imp 1765 86
= 519 513
imp 1767 86
imp 517 1768
imp 1769 86
= 306 5
imp 492 86
imp 1771 1772
imp 1773 86
imp 1770 1774
imp 1766 1775
all 1776
= 327 537
imp 1778 86
all 1779
imp 1780 86
* 513 497
+ 1782 17
= 1783 537
imp 1784 86
imp 1781 1785
imp 1786 86
imp 541 1024
imp 1788 86
= 497 5
imp 1790 350
imp 1791 86
imp 1789 1792
imp 1787 1793
all 1794
all 1795
= 327 574
imp 1797 86
all 1798
imp 1799 86
+ 1367 17
= 1801 574
imp 1802 86
imp 1800 1803
imp 1804 86
imp 578 1046
imp 1806 86
imp 1807 352
imp 1805 1808
all 1809
all 1810
all 1811
= 333 740
imp 1813 86
imp 331 1814
imp 1815 86
= 343 740
imp 1817 86
imp 341 1818
imp 1819 86
imp 1820 352
imp 1816 1821
all 1822
all 1823
all 1824
all 1825
spec 359 306 477
spec 1826 119 1827
spec 1812 104 1828
spec 1796 5 1829
spec 1777 17 1830
spec 1757 1 1831
mp 1739 1832 477
mp 1702 1833 477
mp 1729 477 477
intro 1835
intro 1836
mp 1730 1834 1837
intro 1838
dne 1839
intro 1840
mp 1699 477 477
intro 1842
intro 1843
mp 1701 477 1844
intro 1845
dne 1846
mp 1699 1841 1847
intro 1848
mp 341 477 477
intro 1850
intro 1851
mp 1701 477 1852
intro 1853
dne 1854
mp 341 1849 1855
intro 1856
mp 1702 1857 477
mp 1729 477 1858
intro 1859
gen 1860
mp 1704 1728 1861
intro 1862
dne 1863
intro 1864
mp 368 477 477
intro 1866
intro 1867
mp 370 477 1868
intro 1869
dne 1870
mp 368 1865 1871
intro 1872
mp 365 477 477
intro 1874
intro 1875
mp 370 477 1876
intro 1877
dne 1878
mp 365 1873 1879
intro 1880
mp 371 1881 477
mp 37 477 1882
intro 1883
gen 1884
mp 373 1698 1885
intro 1886
dne 1887
mp 96 477 1888
intro 1889
mp 445 477 477
intro 1891
intro 1892
mp 453 477 1893
intro 1894
dne 1895
mp 248 1896 477
subst 1438 1 0 1897 1496
mp 361 477 477
intro 1899
intro 1900
mp 377 477 1901
intro 1902
dne 1903
mp 248 1904 477
subst 349 0 1 1898 1905
mp 96 477 1906
intro 1907
mp 1678 1890 1908
intro 1909
dne 1910
intro 1911
intro 1912
gen 1913
gen 1914
gen 1915
gen 1916
mp 460 1677 1917
intro 1918
all 369
imp 1920 86
= 429 366
imp 1922 86
all 1923
imp 1924 86
= 139 332
imp 1926 86
all 1927
imp 1928 86
+ 332 1
= 1930 5
imp 1931 86
all 1932
imp 1933 86
= 139 5
imp 1935 86
all 1936
imp 1937 86
imp 1934 1938
imp 1929 1939
= 983 17
imp 1941 86
all 1942
imp 1943 86
= 983 5
imp 1945 86
all 1946
imp 1947 86
imp 100 1948
imp 1944 1949
all 1950
spec 117 67 477
spec 1951 66 1952
spec 1940 104 1953
= 105 104
imp 1955 86
all 1956
imp 1957 86
= 120 119
imp 1959 86
all 1960
imp 1961 86
= 139 342
imp 1963 86
all 1964
imp 1965 86
imp 100 1966
imp 1962 1967
+ 306 1
= 1969 306
imp 1970 86
all 1971
imp 1972 86
= 682 1126
imp 1974 86
all 1975
imp 1976 86
imp 100 1977
imp 1973 1978
all 1979
+ 497 1
= 1981 104
imp 1982 86
all 1983
imp 1984 86
+ 1243 1
= 1986 140
imp 1987 86
all 1988
imp 1989 86
imp 100 1990
imp 1985 1991
all 1992
all 1993
spec 149 17 477
spec 1994 17 1995
spec 1980 1 1996
spec 1968 5 1997
spec 89 17 477
mp 1958 1998 1999
mp 187 2000 477
mp 1925 1954 2001
imp 347 86
all 2003
imp 2004 86
imp 1608 2005
imp 2006 86
imp 1620 2007
imp 2008 86
all 345
imp 2010 86
imp 2009 2011
spec 1106 17 1107
spec 2012 5 2013
mp 378 2014 477
mp 1921 2002 2015
intro 2016
mp 434 477 2017
= 305 119
imp 2019 86
all 2020
imp 2021 86
spec 164 104 477
= 305 140
imp 2024 86
all 2025
imp 2026 86
+ 307 1
= 2028 138
imp 2029 86
all 2030
imp 2031 86
= 2028 5
imp 2033 86
all 2034
imp 2035 86
imp 1938 2036
imp 2032 2037
s 497
+ 2039 1
= 2040 17
imp 2041 86
all 2042
imp 2043 86
= 2040 5
imp 2045 86
all 2046
imp 2047 86
imp 100 2048
imp 2044 2049
all 2050
spec 117 211 477
spec 2051 67 2052
spec 2038 104 2053
* 104 151
+ 2055 1
= 2056 140
imp 2057 86
all 2058
imp 2059 86
= 305 2055
imp 2061 86
all 2062
imp 2063 86
* 119 211
= 2028 2065
imp 2066 86
all 2067
imp 2068 86
+ 2065 1
= 2070 5
imp 2071 86
all 2072
imp 2073 86
imp 2074 2036
imp 2069 2075
spec 2051 419 2052
spec 2076 67 2077
* 119 6
= 2028 2079
imp 2080 86
all 2081
imp 2082 86
imp 2009 2083
imp 1608 2084
= 2040 419
imp 2086 86
all 2087
imp 2088 86
imp 1102 2089
imp 279 2090
all 2091
spec 427 104 477
spec 2092 17 2093
spec 2085 5 2094
mp 254 2095 477
mp 378 2096 477
mp 2064 2078 2097
= 327 5
imp 2099 86
all 2100
imp 2101 86
= 2070 342
imp 2103 86
all 2104
imp 2105 86
imp 2102 2106
imp 1962 2107
spec 1980 6 1996
spec 2108 1 2109
mp 1958 2110 1999
imp 187 86
spec 302 1 477
spec 301 5 2113
mp 2112 2114 477
mp 169 2111 2115
mp 2060 2098 2116
mp 2027 2054 2117
mp 433 2118 477
mp 2022 2023 2119
intro 2120
dne 2121
intro 2122
mp 435 2018 2123
intro 2124
intro 2125
intro 2126
gen 2127
gen 2128
gen 2129
gen 2130
mp 444 1919 2131
intro 2132
mp 393 477 477
intro 2134
intro 2135
mp 395 477 2136
intro 2137
dne 2138
mp 279 2139 477
+ 5 366
s 2141
+ 2142 1
= 2143 2055
imp 2144 86
all 2145
imp 2146 86
= 305 2142
imp 2148 86
all 2149
imp 2150 86
+ 17 332
s 2152
= 2028 2153
imp 2154 86
all 2155
imp 2156 86
+ 2153 1
= 2158 5
imp 2159 86
all 2160
imp 2161 86
imp 2162 2036
imp 2157 2163
+ 1 66
s 2165
spec 2051 2166 2052
spec 2164 419 2167
= 211 2166
= 304 1
imp 2170 2036
spec 102 211 477
spec 2171 2166 2172
= 304 176
= 119 1
+ 366 5
= 2176 1
* 5 17
+ 1 2178
= 1 2141
= 2141 8
* 1 104
= 255 2182
spec 63 17 477
spec 2183 5 2184
refl 2165
law 2186
subst 2181 66 2178 2185 2187
subst 2180 2165 2179 2188 2187
+ 2178 1
* 17 104
+ 2191 1
+ 1 2191
= 2192 2193
spec 15 2178 477
spec 2194 1 2195
= 2176 13
refl 234
law 2198
subst 2197 66 2178 2185 2199
subst 2177 2190 2179 2196 2200
subst 2177 2179 2165 2189 2201
= 1 2176
subst 2203 234 104 477 2199
subst 2175 234 2165 2202 2204
refl 211
law 2206
subst 2174 104 2165 2205 2207
mp 2169 2173 2208
mp 2151 2168 2209
+ 104 366
+ 2211 1
= 2212 2055
imp 2213 86
all 2214
imp 2215 86
= 2143 2211
imp 2217 86
all 2218
imp 2219 86
+ 119 332
= 2158 2221
imp 2222 86
all 2223
imp 2224 86
+ 2221 1
= 2226 5
imp 2227 86
all 2228
imp 2229 86
imp 2230 2162
imp 2225 2231
+ 104 854
s 2233
+ 2234 1
= 2235 17
imp 2236 86
all 2237
imp 2238 86
= 2235 5
imp 2240 86
all 2241
imp 2242 86
imp 100 2243
imp 2239 2244
all 2245
+ 17 66
spec 117 2166 477
spec 2246 2247 2248
spec 2232 419 2249
= 367 366
imp 2251 86
all 2252
imp 2253 86
= 152 119
imp 2255 86
all 2256
imp 2257 86
+ 119 5
= 2158 2259
imp 2260 86
all 2261
imp 2262 86
imp 1934 2263
imp 2258 2264
+ 104 17
s 2266
+ 2267 1
+ 306 5
= 2268 2269
imp 2270 86
all 2271
imp 2272 86
imp 100 2273
imp 331 2274
all 2275
spec 417 1 477
spec 416 17 2277
spec 2276 66 2278
spec 2265 66 2279
mp 233 2280 477
spec 89 66 477
mp 2254 2281 2282
mp 2220 2250 2283
= 2247 419
= 2211 1
imp 2286 2230
spec 102 2247 477
spec 2287 419 2288
+ 2178 17
= 1 2055
= 2055 1
+ 51 5
* 17 2293
+ 51 17
* 104 2295
= 2296 1
+ 17 2178
+ 1 104
= 105 2299
spec 15 17 477
spec 2300 2178 2301
* 17 51
+ 2303 66
* 104 51
+ 2305 366
= 2306 1
= 2211 105
refl 2247
law 2309
subst 2308 66 2178 2185 2310
+ 1 366
= 2306 2312
spec 53 17 477
refl 2304
law 2315
subst 2313 2303 17 2314 2316
subst 2307 2247 2298 2311 2317
* 104 199
+ 2305 255
= 2319 2320
* 119 8
+ 342 1223
= 2322 2323
all 2324
spec 71 17 477
spec 2325 51 2326
spec 2321 5 2327
subst 2297 2304 2298 2318 2328
subst 2297 2298 2290 2302 2329
= 2055 255
= 151 1
+ 5 51
= 25 42
spec 15 5 477
spec 2334 51 2335
+ 17 51
= 1 2337
= 2337 1
+ 5 0
s 2340
+ 17 0
s 2342
= 2343 176
add0 5
law 2345
refl 2341
law 2347
subst 2344 2340 5 2346 2348
addS 5 0
law 2350
subst 2339 2341 6 2349 2351
refl 2333
law 2353
subst 2338 2333 6 2352 2354
subst 2332 2333 2293 2336 2355
refl 419
law 2357
subst 2331 6 2293 2356 2358
subst 2292 2294 2290 2330 2359
subst 2291 419 2290 2360 2358
subst 2286 2298 2290 2302 2311
subst 2286 2290 419 2361 2362
mp 2285 2289 2363
mp 2216 2284 2364
mp 2147 2210 2365
intro 2366
mp 235 477 477
intro 2368
intro 2369
mp 237 477 2370
intro 2371
dne 2372
mp 235 2367 2373
intro 2374
mp 233 477 477
intro 2376
intro 2377
mp 237 477 2378
intro 2379
dne 2380
mp 233 2375 2381
intro 2382
mp 238 2383 477
mp 2064 477 2384
intro 2385
gen 2386
mp 240 2140 2387
intro 2388
dne 2389
intro 2390
intro 2391
gen 2392
gen 2393
gen 2394
mp 428 2133 2395
intro 2396
+ 304 17
+ 2398 1
= 2399 127
imp 2400 86
all 2401
imp 2402 86
= 408 2398
imp 2404 86
all 2405
imp 2406 86
+ 306 104
s 2408
+ 2409 1
+ 307 104
= 2410 2411
imp 2412 86
all 2413
imp 2414 86
+ 2411 1
= 2416 5
imp 2417 86
all 2418
imp 2419 86
= 2410 5
imp 2421 86
all 2422
imp 2423 86
imp 2420 2424
imp 2415 2425
+ 497 119
s 2427
+ 2428 1
= 2429 17
imp 2430 86
all 2431
imp 2432 86
= 2429 5
imp 2434 86
all 2435
imp 2436 86
imp 100 2437
imp 2433 2438
all 2439
+ 211 5
s 127
spec 117 2442 477
spec 2440 2441 2443
spec 2426 25 2444
= 2442 2441
= 407 1
imp 2447 2424
spec 102 2442 477
spec 2448 2441 2449
= 1 2398
s 120
= 305 2452
spec 11 104 477
spec 2453 5 2454
refl 2441
law 2456
subst 2451 2441 2442 2455 2457
mp 2446 2450 2458
mp 2407 2445 2459
= 2028 119
imp 2461 86
all 2462
imp 2463 86
= 2416 2259
imp 2465 86
all 2466
imp 2467 86
imp 113 2468
imp 2464 2469
= 2040 306
imp 2471 86
all 2472
imp 2473 86
+ 2039 17
+ 2475 1
= 2476 2269
imp 2477 86
all 2478
imp 2479 86
imp 100 2480
imp 2474 2481
all 2482
s 513
+ 2484 1
= 2485 104
imp 2486 86
all 2487
imp 2488 86
+ 2484 17
+ 2490 1
= 2491 127
imp 2492 86
all 2493
imp 2494 86
imp 100 2495
imp 2489 2496
all 2497
all 2498
spec 136 211 477
spec 2499 17 2500
spec 2483 5 2501
spec 2470 1 2502
mp 406 2503 477
mp 100 2504 477
mp 2403 2460 2505
intro 2506
intro 2507
gen 2508
gen 2509
gen 2510
gen 2511
mp 418 2397 2512
intro 2513
imp 267 86
all 2515
= 1 119
imp 273 2517
= 284 306
imp 2519 86
all 2520
imp 2521 86
imp 2522 86
imp 283 2523
imp 2524 86
imp 279 2525
imp 2526 86
imp 2518 2527
imp 2528 86
imp 2529 86
all 2530
imp 2531 86
spec 299 17 477
spec 2532 5 2533
spec 369 1 477
imp 992 248
= 1930 306
imp 2537 86
imp 341 2538
imp 2539 86
imp 2540 86
all 2541
imp 2542 86
imp 1608 2543
imp 2544 86
imp 2536 2545
imp 2546 86
imp 992 2517
+ 1223 5
= 2549 306
imp 2550 86
all 2551
imp 2552 86
imp 2553 86
imp 365 2554
imp 2555 86
imp 1608 2556
imp 2557 86
imp 2548 2558
imp 2559 86
imp 2560 368
imp 2547 2561
= 682 497
imp 2563 86
imp 680 2564
imp 2565 86
imp 2566 86
all 2567
imp 2568 86
imp 676 2569
imp 2570 86
imp 672 2571
imp 2572 86
= 1 306
imp 478 2574
+ 904 5
= 2576 497
imp 2577 86
all 2578
imp 2579 86
imp 2580 86
imp 341 2581
imp 2582 86
imp 676 2583
imp 2584 86
imp 2575 2585
imp 2586 86
imp 2587 344
imp 2573 2588
all 2589
= 1 497
imp 248 2591
= 256 513
imp 2593 86
all 2594
imp 2595 86
imp 2596 86
imp 233 2597
imp 2598 86
imp 254 2599
imp 2600 86
imp 2592 2601
imp 2602 86
imp 2603 1092
imp 1187 2604
all 2605
all 2606
spec 390 104 477
spec 2607 17 2608
spec 2590 5 2609
spec 2562 1 2610
mp 378 2611 477
mp 267 2612 477
mp 235 2535 2613
intro 2614
mp 1921 477 2615
intro 2616
gen 2617
mp 2516 2534 2618
intro 2619
dne 2620
intro 2621
gen 2622
gen 2623
gen 2624
mp 402 2514 2625
intro 2626
imp 2560 371
imp 2547 2628
imp 1608 2629
imp 2587 347
imp 2573 2631
imp 676 2632
all 2633
imp 2603 1095
imp 1187 2635
imp 254 2636
all 2637
all 2638
spec 384 104 477
spec 2639 17 2640
spec 2634 5 2641
spec 2630 1 2642
mp 254 2643 1697
mp 378 2644 477
mp 267 2645 477
mp 237 2646 2370
intro 2647
dne 2648
mp 235 477 2649
intro 2650
mp 250 477 477
intro 2652
intro 2653
mp 266 477 2654
intro 2655
dne 2656
mp 248 2657 477
spec 3 1 477
= 366 1
* 0 5
spec 49 5 477
* 1 17
= 366 2663
refl 66
law 2665
subst 2664 17 0 477 2666
subst 2660 2661 0 2662 2667
subst 2197 66 0 2668 2199
subst 2177 2 1 2659 2669
subst 2177 1 104 2658 2670
mp 235 477 2671
intro 2672
mp 1678 2651 2673
intro 2674
dne 2675
intro 2676
intro 2677
gen 2678
gen 2679
gen 2680
gen 2681
mp 391 2627 2682
intro 2683
mp 254 1684 477
= 2176 119
imp 2686 86
imp 2258 2687
imp 2688 86
+ 1223 17
= 2690 306
imp 2691 86
all 2692
imp 2693 86
imp 2694 86
imp 2258 2695
imp 2696 86
imp 331 2692
imp 2698 86
+ 854 1
= 2700 497
imp 2701 86
imp 680 2702
imp 2703 86
= 5 17
imp 2705 86
imp 492 2706
= 1127 497
imp 2708 86
imp 680 2709
imp 2710 86
= 119 5
imp 2712 350
imp 2713 86
imp 2711 2714
imp 1748 2715
spec 1777 1 1830
spec 2716 17 2717
mp 1739 2718 477
mp 2699 2719 477
mp 2705 477 477
intro 2721
intro 2722
mp 2707 2720 2723
intro 2724
dne 2725
subst 2704 5 17 2726 477
intro 2727
mp 331 477 477
mp 2691 2729 477
intro 2730
mp 2699 2728 2731
mp 337 477 2732
intro 2733
gen 2734
mp 2693 477 2735
intro 2736
dne 2737
intro 2738
mp 2694 477 477
intro 2740
intro 2741
mp 2696 477 2742
intro 2743
dne 2744
mp 2694 2739 2745
intro 2746
mp 2258 477 477
intro 2748
intro 2749
mp 2696 477 2750
intro 2751
dne 2752
mp 2258 2747 2753
intro 2754
= 5 119
imp 992 2756
imp 1608 2697
imp 2758 86
imp 2757 2759
mp 2758 477 477
intro 2761
intro 2762
mp 2760 477 2763
intro 2764
dne 2765
mp 1608 2766 477
mp 2697 2755 2767
intro 2768
mp 368 2769 1871
intro 2770
mp 365 2771 1879
intro 2772
mp 371 2773 477
mp 2689 477 2774
intro 2775
gen 2776
mp 373 2685 2777
intro 2778
dne 2779
intro 2780
intro 2781
intro 2782
gen 2783
gen 2784
gen 2785
gen 2786
mp 385 2684 2787
intro 2788
= 306 176
imp 2790 86
all 2791
spec 204 119 477
= 199 211
imp 2794 86
all 2795
imp 2796 86
= 199 304
imp 2798 86
all 2799
imp 2800 86
= 305 5
imp 2802 86
all 2803
imp 2804 86
imp 2805 203
imp 2801 2806
imp 100 203
imp 279 2808
all 2809
spec 117 51 477
spec 2810 151 2811
spec 2807 119 2812
imp 94 209
spec 158 0 477
spec 2814 17 2815
mp 1690 2816 1692
mp 2797 2813 2817
intro 2729
intro 2819
mp 336 477 2820
intro 2821
dne 2822
mp 331 2818 2823
mp 676 2793 2824
= 119 17
imp 348 86
imp 2826 2827
imp 2828 86
= 305 6
imp 2830 86
all 2831
imp 2832 86
* 176 119
+ 2834 104
= 2835 497
imp 2836 86
imp 2833 2837
imp 2838 86
* 176 17
+ 2840 5
= 2841 497
imp 2842 86
imp 156 2843
imp 2844 86
= 105 306
imp 2846 86
all 2847
imp 2848 86
= 1969 104
imp 2850 86
all 2851
imp 2852 86
= 1981 5
imp 2854 86
all 2855
imp 2856 86
= 8 497
imp 2858 86
all 2859
imp 2860 86
= 306 1
imp 2861 2862
imp 2857 2863
spec 197 119 477
spec 2864 17 2865
= 327 151
imp 2867 86
all 2868
imp 2869 86
* 6 104
+ 2871 17
= 2872 513
+ 55 119
= 2874 513
imp 2875 491
imp 2873 2876
imp 2870 2877
= 305 211
imp 2879 86
all 2880
imp 2881 86
* 151 5
+ 2883 104
= 2884 537
* 151 1
+ 2886 306
= 2887 537
imp 2888 187
imp 2885 2889
imp 2882 2890
all 2891
= 2028 304
imp 2893 86
all 2894
imp 2895 86
* 211 5
+ 2897 119
= 2898 574
+ 216 17
= 2900 574
imp 2901 187
imp 2899 2902
imp 2896 2903
all 2904
all 2905
= 313 740
= 316 740
imp 2908 187
imp 2907 2909
imp 311 2910
all 2911
all 2912
all 2913
v n11
= 313 2915
= 316 2915
imp 2917 187
imp 2916 2918
imp 311 2919
all 2920
all 2921
all 2922
all 2923
spec 325 497 477
spec 2924 1 2925
spec 2914 5 2926
spec 2906 104 2927
spec 2892 17 2928
spec 2878 119 2929
mp 156 2930 477
mp 2842 2931 477
mp 2836 2932 477
mp 2853 2866 2933
= 2028 151
imp 2935 86
all 2936
imp 2937 86
* 6 306
+ 2939 119
= 2940 513
+ 55 17
= 2942 513
imp 2943 2861
imp 2941 2944
imp 2938 2945
= 2040 211
imp 2947 86
all 2948
imp 2949 86
+ 2883 306
= 2951 537
+ 2886 104
= 2953 537
imp 2954 187
imp 2952 2955
imp 2950 2956
all 2957
= 2485 304
imp 2959 86
all 2960
imp 2961 86
+ 2897 497
= 2963 574
imp 2964 2902
imp 2962 2965
all 2966
all 2967
spec 2914 104 2926
spec 2968 5 2969
spec 2958 119 2970
spec 2946 17 2971
mp 2833 2972 477
mp 2836 2973 477
mp 2842 2974 477
mp 2849 2934 2975
mp 2826 477 2976
+ 2834 5
= 2835 2978
+ 1 119
= 2980 42
imp 2981 2826
+ 1 306
= 2983 13
imp 2984 1771
all 2985
spec 46 104 477
spec 2986 5 2987
spec 2982 2834 2988
= 2940 1
= 2872 2942
refl 119
law 2992
subst 2574 119 17 2976 2993
refl 2841
law 2995
subst 2991 17 119 2994 2996
= 1 2872
subst 2998 2841 497 477 2996
subst 1114 2841 2978 2997 2999
subst 2990 497 2978 3000 477
mp 2979 2989 3001
mp 348 2977 3002
intro 3003
intro 3004
mp 2842 477 477
intro 3006
intro 3007
mp 2844 477 3008
intro 3009
dne 3010
mp 2842 3005 3011
intro 3012
mp 156 477 477
intro 3014
intro 3015
mp 2844 477 3016
intro 3017
dne 3018
mp 156 3013 3019
intro 3020
+ 2182 17
= 3022 513
imp 3023 86
imp 2102 3024
imp 3025 86
subst 3026 306 176 477 477
mp 2845 3021 3027
intro 3028
mp 2836 477 477
intro 3030
intro 3031
mp 2838 477 3032
intro 3033
dne 3034
mp 2836 3029 3035
intro 3036
mp 2833 477 477
intro 3038
intro 3039
mp 2838 477 3040
intro 3041
dne 3042
mp 2833 3037 3043
intro 3044
+ 882 119
= 3046 513
imp 3047 86
imp 2036 3048
imp 3049 86
subst 3050 306 176 477 477
mp 2839 3045 3051
mp 2829 477 3052
intro 3053
gen 3054
mp 2792 2825 3055
intro 3056
dne 3057
intro 3058
intro 3059
gen 3060
gen 3061
gen 3062
gen 3063
gen 3064
gen 3065
mp 360 2789 3066
intro 3067
* 307 17
+ 3069 119
s 3070
+ 3071 1
= 3072 3070
imp 3073 86
all 3074
imp 3075 86
spec 164 313 477
* 307 5
+ 3078 104
+ 3079 1
= 3080 3070
imp 3081 86
all 3082
imp 3083 86
= 3072 3079
imp 3085 86
all 3086
imp 3087 86
* 2039 104
+ 3089 306
s 3090
+ 3091 1
* 2039 17
+ 3093 119
= 3092 3094
imp 3095 86
all 3096
imp 3097 86
+ 3094 1
= 3099 5
imp 3100 86
all 3101
imp 3102 86
= 3092 5
imp 3104 86
all 3105
imp 3106 86
imp 3103 3107
imp 3098 3108
* 2484 119
+ 3110 497
s 3111
+ 3112 1
= 3113 17
imp 3114 86
all 3115
imp 3116 86
= 3113 5
imp 3118 86
all 3119
imp 3120 86
imp 100 3121
imp 3117 3122
all 3123
s 313
spec 117 3125 477
spec 3124 316 3126
spec 3109 313 3127
+ 3069 307
+ 3129 1
= 3130 3079
imp 3131 86
all 3132
imp 3133 86
= 3072 3129
imp 3135 86
all 3136
imp 3137 86
+ 3089 2039
= 3092 3139
imp 3140 86
all 3141
imp 3142 86
+ 3139 1
= 3144 5
imp 3145 86
all 3146
imp 3147 86
imp 3148 3107
imp 3143 3149
+ 312 304
spec 3124 3151 3126
spec 3150 316 3152
+ 3069 304
+ 3154 1
= 3155 3129
imp 3156 86
all 3157
imp 3158 86
= 3072 3154
imp 3160 86
all 3161
imp 3162 86
+ 3089 307
= 3092 3164
imp 3165 86
all 3166
imp 3167 86
+ 3164 1
= 3169 5
imp 3170 86
all 3171
imp 3172 86
imp 3173 3107
imp 3168 3174
+ 312 211
spec 3124 3176 3126
spec 3175 3151 3177
= 3125 3176
= 3071 1
imp 3180 3107
spec 102 3125 477
spec 3181 3176 3182
= 1 3154
addS 312 104
law 3185
refl 3176
law 3187
subst 3184 3176 3125 3186 3188
mp 3179 3183 3189
mp 3163 3178 3190
+ 3069 1
= 3192 3069
imp 3193 86
all 3194
imp 3195 86
+ 3089 1
= 3197 3089
imp 3198 86
all 3199
imp 3200 86
+ 3089 5
= 3169 3202
imp 3203 86
all 3204
imp 3205 86
imp 2036 3206
imp 3201 3207
+ 3110 1
= 3209 3110
imp 3210 86
all 3211
imp 3212 86
+ 3110 17
+ 3214 1
+ 3110 5
= 3215 3216
imp 3217 86
all 3218
imp 3219 86
imp 100 3220
imp 3213 3221
all 3222
s 537
* 3224 306
+ 3225 1
= 3226 104
imp 3227 86
all 3228
imp 3229 86
+ 3225 17
+ 3231 1
= 3232 127
imp 3233 86
all 3234
imp 3235 86
imp 100 3236
imp 3230 3237
all 3238
all 3239
spec 136 312 477
spec 3240 312 3241
spec 3223 211 3242
spec 3208 304 3243
spec 89 312 477
mp 3196 3244 3245
mp 311 3246 477
mp 3159 3191 3247
mp 3138 3153 3248
+ 3078 1
= 3250 3079
imp 3251 86
all 3252
imp 3253 86
= 3130 3078
imp 3255 86
all 3256
imp 3257 86
= 3144 3093
imp 3259 86
all 3260
imp 3261 86
+ 3093 1
= 3263 5
imp 3264 86
all 3265
imp 3266 86
imp 3267 3148
imp 3262 3268
+ 3110 2484
+ 3270 1
= 3271 17
imp 3272 86
all 3273
imp 3274 86
= 3271 5
imp 3276 86
all 3277
imp 3278 86
imp 100 3279
imp 3275 3280
all 3281
spec 117 3151 477
spec 3282 315 3283
spec 3269 316 3284
* 307 151
+ 3286 1
= 3287 3078
imp 3288 86
all 3289
imp 3290 86
= 3130 3286
imp 3292 86
all 3293
imp 3294 86
* 2039 211
= 3144 3296
imp 3297 86
all 3298
imp 3299 86
+ 3296 1
= 3301 5
imp 3302 86
all 3303
imp 3304 86
imp 3305 3148
imp 3300 3306
* 304 6
spec 3282 3308 3283
spec 3307 315 3309
= 3151 3308
= 3129 1
imp 3312 3148
spec 102 3151 477
spec 3313 3308 3314
= 1 3286
mulS 304 5
law 3317
refl 3308
law 3319
subst 3316 3308 3151 3318 3320
mp 3311 3315 3321
mp 3295 3310 3322
= 2028 307
imp 3324 86
all 3325
imp 3326 86
= 2040 2039
imp 3328 86
all 3329
imp 3330 86
* 2039 5
= 3301 3332
imp 3333 86
all 3334
imp 3335 86
imp 2102 3336
imp 3331 3337
= 2485 2484
imp 3339 86
all 3340
imp 3341 86
* 2484 17
+ 3343 1
* 2484 5
= 3344 3345
imp 3346 86
all 3347
imp 3348 86
imp 100 3349
imp 3342 3350
all 3351
+ 3224 1
= 3353 104
imp 3354 86
all 3355
imp 3356 86
* 3224 17
+ 3358 1
= 3359 140
imp 3360 86
all 3361
imp 3362 86
imp 100 3363
imp 3357 3364
all 3365
all 3366
spec 149 304 477
spec 3367 304 3368
spec 3352 6 3369
spec 3338 1 3370
spec 89 304 477
mp 3327 3371 3372
mp 169 3373 477
mp 3291 3323 3374
mp 3258 3285 3375
= 316 316
spec 3252 17 477
refl 316
law 3379
mp 3377 3378 3380
intro 3381
mp 3254 3376 3382
mp 3134 3249 3383
mp 3088 3128 3384
= 316 313
= 3079 1
imp 3387 3103
spec 102 316 477
spec 3388 313 3389
= 1 3070
refl 313
law 3392
subst 3391 313 306 477 3393
subst 3387 306 313 3394 477
mp 3386 3390 3395
mp 3084 3385 3396
mp 3076 3077 3397
intro 3398
mp 169 3399 2115
intro 3400
dne 3401
intro 3402
intro 3403
intro 3404
gen 3405
gen 3406
gen 3407
gen 3408
gen 3409
gen 3410
mp 326 3068 3411
intro 3412
imp 1438 86
spec 193 1 477
spec 192 5 3415
imp 113 86
imp 3417 483
spec 189 5 477
spec 3418 1 3419
mp 183 3420 477
mp 187 3416 3421
imp 349 113
spec 102 5 477
spec 3423 1 3424
subst 1438 1 5 477 1496
mp 96 3425 3426
mp 100 477 3427
intro 3428
mp 3414 3422 3429
intro 3430
gen 3431
gen 3432
mp 303 3413 3433
intro 3434
imp 1416 86
all 3436
imp 3437 86
imp 203 3438
spec 246 5 477
spec 3439 1 3440
spec 643 1 644
spec 94 1 477
mp 94 3442 3443
subst 174 0 1 477 649
mp 174 477 3445
intro 3446
mp 641 3444 3447
mp 203 3441 3448
imp 2516 86
imp 2560 86
all 3451
imp 3452 86
spec 3451 1 477
imp 371 2560
imp 347 2587
all 3456
imp 1095 2603
all 3458
all 3459
spec 271 104 477
spec 3460 17 3461
spec 3457 5 3462
spec 3455 1 3463
mp 238 3464 477
mp 267 3454 3465
intro 3466
mp 3453 477 3467
intro 3468
gen 3469
mp 240 477 3470
intro 3471
dne 3472
mp 3450 477 3473
intro 3474
gen 3475
mp 243 3449 3476
intro 3477
dne 3478
mp 298 477 3479
intro 3480
= 5 5
imp 174 3482
+ 56 17
= 3484 17
imp 3485 86
all 3486
imp 3487 86
imp 3488 86
imp 169 3489
imp 3490 86
imp 203 3491
imp 3492 86
imp 3483 3493
imp 3494 86
spec 296 5 477
refl 5
law 3497
intro 3498
mp 3483 477 3499
imp 203 641
spec 172 0 477
spec 3501 1 3502
mp 203 3503 477
subst 1438 1 0 477 1496
mp 640 3504 3505
intro 3506
dne 3507
intro 3508
mp 3492 3500 3509
intro 3510
mp 3495 3496 3511
intro 3512
mp 298 477 3513
intro 3514
mp 175 3481 3515
intro 3516
dne 3517
gen 3518
gen 3519
mp 300 3435 3520
intro 3521
spec 3501 17 3502
= 199 151
imp 3524 86
all 3525
imp 3526 86
imp 169 203
imp 3527 3528
spec 2810 176 2811
spec 3529 17 3530
spec 2814 1 2815
mp 94 3532 3443
mp 209 3531 3533
mp 233 3534 2381
mp 254 3523 3535
subst 249 17 0 477 1447
mp 1685 3536 3537
intro 3538
dne 3539
intro 3540
mp 250 477 3541
mp 233 477 2381
spec 258 5 477
mp 235 3544 2373
intro 3545
mp 260 3543 3546
intro 3547
intro 3548
mp 264 3542 3549
intro 3550
intro 3551
gen 3552
gen 3553
gen 3554
gen 3555
mp 272 3522 3556
intro 3557
spec 204 1 477
mp 203 3559 477
imp 450 86
all 3561
imp 3562 86
= 234 306
imp 3564 86
imp 233 3565
imp 3566 86
imp 3567 86
all 3568
imp 3569 86
imp 3570 86
all 3571
imp 3572 86
subst 274 5 176 477 3498
= 7 151
imp 3575 86
all 3576
imp 3577 86
+ 2886 5
= 3579 119
imp 3580 86
all 3581
imp 3582 86
imp 3583 86
imp 3578 3584
imp 3585 86
imp 3586 86
all 3587
spec 228 1 477
spec 227 17 3589
= 7 304
imp 3591 86
all 3592
imp 3593 86
+ 2897 1
= 3595 306
imp 3596 86
imp 3594 3597
imp 3598 86
imp 3599 86
all 3600
imp 3601 86
imp 3602 86
all 3603
imp 3604 86
= 7 307
imp 3606 86
all 3607
imp 3608 86
+ 312 1
= 3610 497
imp 3611 86
imp 3609 3612
imp 3613 86
imp 3614 86
all 3615
imp 3616 86
imp 3617 86
all 3618
imp 3619 86
spec 3618 1 477
= 152 211
imp 3622 86
all 3623
imp 3624 86
imp 3625 3581
imp 3626 86
spec 3600 5 477
mp 3625 477 477
mp 3580 3629 477
intro 3630
mp 3627 3628 3631
intro 3632
mp 3602 3621 3633
intro 3634
mp 3620 477 3635
intro 3636
gen 3637
mp 3582 477 3638
intro 3639
dne 3640
intro 3641
mp 3583 477 477
intro 3643
intro 3644
mp 3585 477 3645
intro 3646
dne 3647
mp 3583 3642 3648
intro 3649
mp 3578 477 477
intro 3651
intro 3652
mp 3585 477 3653
intro 3654
dne 3655
mp 3578 3650 3656
intro 3657
mp 3586 3658 477
mp 3605 477 3659
intro 3660
gen 3661
mp 3588 3590 3662
intro 3663
dne 3664
subst 3573 176 5 3574 3665
mp 3563 477 3666
intro 3667
gen 3668
mp 179 3560 3669
intro 3670
dne 3671
intro 3672
gen 3673
gen 3674
mp 247 3558 3675
intro 3676
= 217 151
imp 3678 86
all 3679
imp 3680 86
imp 3681 86
imp 215 3682
imp 3683 86
imp 3684 86
all 3685
imp 3686 86
imp 227 3687
all 3688
= 3579 0
imp 3690 86
all 3691
imp 3692 86
imp 3693 86
imp 3578 3694
imp 3695 86
imp 3696 86
all 3697
imp 3698 86
ind 227
+ 55 0
= 3701 0
imp 3702 86
all 3703
imp 3704 86
imp 3705 86
imp 209 3706
imp 3707 86
spec 3697 0 477
spec 209 1 477
mp 209 477 3710
* 176 0
+ 3712 0
= 3713 0
spec 3703 0 477
* 6 0
+ 3716 0
= 3717 1
mul0 176
law 3719
add0 3712
law 3721
subst 3718 3712 0 3720 3722
mp 3714 3715 3723
intro 3724
mp 3705 3711 3725
intro 3726
mp 3708 3709 3727
intro 3728
mp 3699 3700 3729
+ 315 5
= 3731 211
imp 3732 86
all 3733
imp 3734 86
imp 3735 86
imp 3594 3736
imp 3737 86
imp 3738 86
all 3739
imp 3740 86
mp 221 477 477
intro 3742
intro 3743
mp 223 477 3744
intro 3745
dne 3746
* 307 1
+ 3748 5
= 3749 304
imp 3750 86
all 3751
imp 3752 86
imp 3753 86
imp 3609 3754
imp 3755 86
imp 3756 86
all 3757
imp 3758 86
= 6 211
imp 3760 86
s 151
+ 3762 1
= 3763 304
imp 3764 86
all 3765
imp 3766 86
+ 315 151
= 3768 211
imp 3769 86
all 3770
imp 3771 86
imp 3772 86
imp 3767 3773
imp 3774 86
spec 3757 6 477
= 152 304
imp 3777 86
all 3778
imp 3779 86
imp 2332 86
s 211
+ 3782 1
= 3783 5
imp 3784 86
all 3785
imp 3786 86
imp 3781 3787
imp 2102 3788
spec 193 6 477
spec 3789 211 3790
mp 3780 3791 477
mp 3761 3792 477
mp 3767 477 3793
+ 216 6
= 3795 151
spec 3770 1 477
+ 312 151
= 3798 1
s 217
+ 312 17
s 3801
= 3802 176
refl 3800
law 3804
subst 3803 217 17 477 3805
addS 216 5
law 3807
subst 3799 3800 151 3806 3808
mp 3796 3797 3809
intro 3810
mp 3772 3794 3811
intro 3812
mp 3775 3776 3813
intro 3814
mp 3759 477 3815
intro 3816
+ 315 0
= 3818 211
imp 3819 86
all 3820
imp 3821 86
imp 3822 86
imp 2801 3823
imp 3824 86
spec 3757 0 477
spec 209 104 477
mp 2801 477 3827
* 211 176
+ 3829 0
= 3830 151
spec 3820 176 477
+ 3308 0
= 3833 1
+ 216 211
= 3151 1
+ 61 1
+ 61 151
= 3837 3838
= 1 304
= 1 151
refl 6
law 3842
subst 3841 6 211 477 3843
subst 3840 211 6 3844 2207
+ 55 6
refl 3846
law 3847
subst 3839 6 211 3845 3848
subst 3836 3795 151 3809 3849
mulS 211 1
law 3851
add0 3829
law 3853
subst 3834 3829 3835 3852 3854
subst 3834 3835 151 3850 3855
mp 3831 3832 3856
intro 3857
mp 3822 3828 3858
intro 3859
mp 3825 3826 3860
intro 3861
mp 3759 477 3862
intro 3863
mp 3761 3817 3864
intro 3865
dne 3866
mp 3759 477 3867
intro 3868
gen 3869
mp 220 3747 3870
intro 3871
dne 3872
intro 3873
mp 215 477 477
intro 3875
intro 3876
mp 223 477 3877
intro 3878
dne 3879
mp 215 3874 3880
mp 3741 477 3881
intro 3882
gen 3883
mp 226 477 3884
intro 3885
dne 3886
intro 3887
gen 3888
mp 3689 3730 3889
gen 3890
mp 229 3677 3891
intro 3892
gen 3533
mp 210 3893 3894
intro 3895
spec 181 1 477
mp 175 3897 3507
intro 3898
gen 3899
mp 205 3896 3900
intro 3901
= 152 17
imp 3903 86
all 3904
imp 3905 86
spec 164 5 477
= 327 17
imp 3908 86
all 3909
imp 3910 86
imp 100 2102
imp 3911 3912
= 305 17
imp 3914 86
all 3915
imp 3916 86
imp 100 2805
imp 3917 3918
all 3919
spec 117 6 477
spec 3920 1 3921
spec 3913 5 3922
imp 350 2102
imp 113 3924
spec 193 5 477
spec 3925 1 3926
mp 100 3927 477
mp 170 3928 477
mp 169 3923 3929
mp 187 3930 477
mp 3906 3907 3931
intro 3932
dne 3933
intro 3934
intro 3935
gen 3936
gen 3937
mp 198 3902 3938
intro 3939
mp 175 3897 477
spec 404 1 477
+ 304 5
= 3943 1
= 1 125
refl 127
law 3946
subst 3945 127 17 477 3947
subst 249 17 127 3948 1447
= 3943 120
+ 51 2299
+ 104 176
+ 119 6
= 1 3953
= 3953 1
+ 104 199
+ 119 2293
= 3957 1
+ 51 105
+ 51 2259
= 3960 199
= 120 2980
spec 15 104 477
spec 3962 1 3963
refl 3959
law 3965
subst 3961 105 2299 3964 3966
+ 119 199
+ 51 120
= 3968 3969
+ 306 8
+ 5 1969
= 3971 3972
all 3973
spec 34 104 477
spec 3974 51 3975
spec 3970 1 3976
subst 3958 3959 3951 3967 3977
= 3953 120
= 6 1
+ 1 51
spec 15 1 477
spec 14 51 3982
= 1 2333
= 2333 1
s 1657
= 2341 176
add0 1
law 3988
refl 3986
law 3990
subst 3987 1657 1 3989 3991
addS 1 0
law 3993
subst 3985 3986 176 3992 3994
refl 3981
law 3996
subst 3984 3981 176 3995 3997
subst 3980 3981 199 3983 3998
refl 3952
law 4000
subst 3979 176 199 3999 4001
subst 3955 3956 3951 3978 4002
subst 3954 3952 3951 4003 4001
+ 51 104
+ 4005 1
+ 51 119
+ 4007 5
= 4008 1
+ 4007 1
= 4010 3969
+ 2293 1
+ 51 8
= 4012 4013
all 4014
spec 23 51 477
spec 4015 104 4016
spec 4011 1 4017
subst 4009 3959 3951 3967 4018
= 3943 13
+ 104 51
spec 3962 51 3963
+ 119 51
= 1 4023
= 4023 1
+ 104 0
s 4026
+ 119 0
s 4028
= 4029 176
add0 104
law 4031
refl 4027
law 4033
subst 4030 4026 104 4032 4034
addS 104 0
law 4036
subst 4025 4027 211 4035 4037
refl 4021
law 4039
subst 4024 4021 211 4038 4040
subst 2170 4021 4005 4022 4041
refl 327
law 4043
subst 4020 211 4005 4042 4044
subst 3944 4006 3951 4019 4045
subst 3944 3951 3952 4004 4046
subst 3950 176 5 3574 4047
subst 3944 127 17 3949 4048
mp 3908 3942 4049
intro 4050
mp 406 477 4051
intro 4052
gen 4053
mp 179 3941 4054
intro 4055
dne 4056
mp 3911 477 4057
intro 4058
= 104 105
= 1 4026
add0 17
law 4062
refl 2342
law 4064
subst 4061 2342 17 4063 4065
subst 4060 0 1 3505 4066
subst 492 25 5 477 4067
mp 37 477 4068
intro 4069
dne 4070
mp 3911 477 4071
intro 4072
mp 175 4059 4073
intro 4074
dne 4075
mp 3911 477 4076
intro 4077
gen 4078
mp 99 477 4079
intro 4080
dne 4081
intro 4082
intro 4083
gen 4084
gen 4085
mp 194 3940 4086
intro 4087
imp 169 86
= 8 151
imp 4090 86
all 4091
imp 4092 86
imp 4089 4093
all 4094
imp 189 4095
all 4096
imp 94 86
= 8 0
imp 4099 86
all 4100
imp 4101 86
imp 4098 4102
all 4103
ind 189
mp 94 477 3443
intro 4106
dne 4107
intro 4108
gen 4109
mp 4104 4105 4110
= 25 211
imp 4112 86
all 4113
imp 4114 86
= 8 304
imp 4116 86
all 4117
imp 4118 86
spec 158 1 477
spec 157 17 4120
imp 487 86
imp 4122 491
spec 4123 1 477
imp 487 2833
spec 158 17 477
spec 4125 1 4126
mp 113 4127 477
subst 2805 176 5 3574 4128
mp 3911 477 4129
intro 4130
mp 3417 4124 4131
mp 483 4121 4132
subst 4119 176 5 3574 4133
mp 4115 477 4134
intro 4135
gen 4136
mp 179 3941 4137
intro 4138
dne 4139
mp 4093 477 4140
intro 4141
= 8 211
imp 4143 86
all 4144
imp 4145 86
spec 94 6 477
subst 4146 0 1 3505 4147
mp 4093 477 4148
intro 4149
mp 175 4142 4150
intro 4151
dne 4152
intro 4153
gen 4154
intro 4155
gen 4156
mp 4097 4111 4157
mp 190 4088 4158
intro 4159
= 176 0
imp 4161 86
= 6 176
imp 4163 86
all 4164
imp 4165 86
imp 4162 4166
imp 181 4167
all 4168
imp 1565 86
= 0 176
imp 4171 86
all 4172
imp 4173 86
imp 4170 4174
ind 181
mp 1565 477 649
intro 4177
dne 4178
intro 4179
mp 4175 4176 4180
= 176 176
spec 4164 1 477
refl 176
law 4184
mp 4182 4183 4185
intro 4186
intro 4187
intro 4188
gen 4189
mp 4169 4181 4190
mp 182 4160 4191
intro 4192
mp 169 3923 477
spec 102 1 477
spec 101 5 4195
subst 274 5 1 477 3498
mp 1438 4196 4197
mp 187 4194 4198
mp 3906 3907 4199
intro 4200
intro 4201
gen 4202
gen 4203
mp 173 4193 4204
intro 4205
nz 1
law 4207
+ 5 176
= 4209 2340
+ 1 6
= 4211 1657
= 6 0
imp 4212 4213
+ 1 151
= 4215 13
= 151 5
imp 4216 4217
all 4218
spec 46 176 477
spec 4219 0 4220
spec 4214 5 4221
+ 17 6
= 4223 1
+ 151 5
= 4225 1
= 1 2342
refl 2340
law 4228
subst 4227 2340 5 2346 4229
subst 4226 5 2340 4230 477
+ 51 13
= 1 4225
+ 2295 5
= 4234 1
+ 51 18
= 4236 199
spec 2334 1 2335
refl 4013
law 4239
subst 4237 8 13 4238 4240
+ 2295 1
+ 51 25
= 4242 4243
spec 4015 5 4016
spec 4244 1 4245
subst 4235 4013 4232 4241 4246
= 4225 13
refl 7
law 4249
subst 4248 6 2293 2356 4250
subst 4226 4012 4232 4247 4251
subst 4233 7 4232 4252 4250
+ 5 199
+ 17 2293
= 4255 1
+ 17 199
= 4257 4243
+ 104 8
+ 5 105
= 4259 4260
all 4261
spec 34 5 477
spec 4262 51 4263
spec 4258 1 4264
subst 4256 4013 4232 4241 4265
= 4223 25
refl 4209
law 4268
subst 4267 176 199 3999 4269
subst 4224 4254 4232 4266 4270
subst 4224 4232 7 4253 4271
subst 4224 7 2340 4231 4272
mp 4210 4222 4273
mp 4161 4208 4274
mp 86 477 4275
intro 4276
gen 4277
mp 162 477 4278
intro 4279
dne 4280
intro 4281
gen 4282
mp 165 4206 4283
intro 4284
spec 2868 1 477
= 2441 176
= 1 127
refl 25
law 4289
subst 4288 25 5 477 4290
subst 274 5 25 4291 3498
= 2441 1
+ 51 42
s 25
= 1 2442
= 2442 1
+ 42 51
+ 5 104
+ 4299 51
= 4300 1
+ 1 2295
= 4254 4013
spec 34 1 477
spec 33 51 4304
spec 4303 17 4305
+ 1 2337
+ 5 4021
= 4308 8
spec 2300 51 2301
refl 4307
law 4311
subst 4309 2337 2295 4310 4312
+ 4299 1
= 4314 4260
spec 23 1 477
spec 22 17 4316
spec 4315 51 4317
subst 4301 4307 4302 4313 4318
subst 4301 4302 4294 4306 4319
s 42
= 1 4300
+ 42 0
s 4323
+ 4299 0
s 4325
= 4326 176
add0 42
law 4328
refl 4324
law 4330
subst 4327 4323 42 4329 4331
addS 42 0
law 4333
subst 4301 4324 4321 4332 4334
refl 4298
law 4336
subst 4322 4298 4321 4335 4337
= 2442 176
spec 2300 1 2301
refl 4295
law 4341
subst 4339 25 42 4340 4342
subst 4297 4321 4298 4338 4343
subst 4297 4298 4294 4320 4344
subst 4296 4295 4294 4345 4342
+ 4005 5
= 4347 1
+ 51 127
= 4349 199
refl 4243
law 4351
subst 4350 25 42 4340 4352
= 4006 3959
spec 4015 17 4016
spec 4354 1 4355
subst 4348 4243 4294 4353 4356
= 2441 13
= 211 1
= 1 4021
= 4021 1
= 4027 176
refl 2343
law 4363
subst 4362 2342 17 4063 4364
addS 17 0
law 4366
subst 4361 2343 151 4365 4367
refl 2337
law 4369
subst 4360 2337 151 4368 4370
subst 4359 2337 2295 4310 4371
refl 152
law 4373
subst 4358 151 2295 4372 4374
subst 4293 4242 4294 4357 4375
subst 4293 4294 4295 4346 4376
subst 4287 25 5 4292 4377
mp 153 4286 4378
intro 4379
mp 2870 477 4380
intro 4381
gen 4382
mp 99 477 4383
intro 4384
dne 4385
intro 4386
gen 4387
gen 4388
mp 159 4285 4389
intro 4390
= 983 138
imp 4392 86
all 4393
imp 4394 86
= 994 790
imp 4396 86
all 4397
imp 4398 86
* 5 104
+ 4400 1223
+ 790 4401
= 4402 138
spec 4397 4401 477
+ 849 61
+ 804 4405
= 4406 2182
+ 497 17
= 1 4408
refl 2269
law 4410
subst 4409 2269 119 477 4411
subst 2574 119 2269 4412 2993
* 4408 5
+ 849 4414
+ 804 4415
* 4408 1
= 4416 4417
= 1 2259
refl 105
law 4420
subst 4419 105 17 477 4421
subst 249 17 105 4422 1447
= 4416 1
+ 4400 851
+ 882 4425
+ 61 4426
* 2269 105
* 4408 2259
= 1 4429
= 4429 1
+ 5 306
* 4432 2299
+ 17 497
+ 5 119
* 4434 4435
= 4436 1
+ 61 4400
+ 882 851
+ 4438 4439
+ 2178 849
* 119 497
+ 1290 4442
+ 4441 4443
= 4444 1
+ 4400 4439
+ 61 4446
+ 849 4443
+ 2178 4448
= 4449 2190
+ 1290 1
+ 849 4451
+ 849 1
+ 1290 4453
= 4452 4454
+ 851 8
+ 851 1
+ 5 4457
= 4456 4458
all 4459
spec 34 4400 477
spec 4460 882 4461
spec 4455 851 4462
refl 4447
law 4464
subst 4450 4446 4426 4463 4465
+ 4441 1
+ 2178 4453
= 4467 4468
+ 2191 5
+ 4470 1
+ 2191 8
= 4471 4472
all 4473
spec 23 61 477
spec 4474 4400 4475
spec 4469 4439 4476
subst 4445 4447 4427 4466 4477
* 5 2299
* 306 2299
+ 4479 4480
* 17 4435
* 497 4435
+ 4482 4483
= 4484 1
+ 4438 4480
+ 4441 4483
= 4487 4467
= 4483 1
+ 904 790
+ 518 804
= 4491 1
+ 882 790
+ 1290 804
= 4494 4451
spec 861 104 862
refl 4493
law 4497
subst 4495 790 851 4496 4498
+ 1 804
= 4491 4500
refl 4490
law 4502
subst 4501 904 882 1319 4503
subst 4492 4493 4439 4499 4504
* 497 8
+ 518 859
= 4506 4507
* 513 8
* 513 1
+ 555 4510
= 4509 4511
all 4512
spec 71 306 477
spec 4513 1 4514
spec 4508 104 4515
subst 4489 4490 4439 4505 4516
refl 4486
law 4518
subst 4488 4480 4439 4517 4519
+ 1 4483
= 4484 4521
= 4482 1
+ 56 4400
+ 66 849
+ 1 849
= 4525 4526
= 67 2663
spec 63 5 477
spec 4528 1 4529
refl 4524
law 4531
subst 4527 56 61 4530 4532
* 104 8
+ 140 255
= 4534 4535
all 4536
spec 71 5 477
spec 4537 1 4538
spec 69 104 4539
subst 4523 4524 4438 4533 4540
refl 4481
law 4542
subst 4522 4479 4438 4541 4543
subst 4485 4486 4440 4520 4544
* 4434 1
+ 67 859
= 4546 4547
* 127 1
+ 255 56
= 4549 4550
all 4551
spec 77 5 477
spec 4552 306 4553
spec 4548 2299 4554
subst 4437 4481 4440 4545 4555
subst 4437 4440 4427 4478 4556
* 4432 105
* 4434 2259
= 4559 4546
refl 4558
law 4561
subst 4560 105 2299 3964 4562
* 1 2259
= 4429 4564
+ 1 497
= 1981 4566
spec 15 306 477
spec 4567 5 4568
refl 4428
law 4570
subst 4565 2269 4432 4569 4571
subst 4431 4558 4433 4563 4572
subst 4431 4433 4427 4557 4573
subst 4430 4428 4427 4574 4571
+ 882 4400
+ 61 4576
+ 851 4577
+ 1290 849
+ 2178 4579
+ 4442 4580
= 4581 1
+ 851 4576
+ 61 4583
+ 4442 4579
+ 2178 4585
= 4586 2190
= 4585 1
+ 851 4400
+ 882 4589
+ 4442 849
+ 1290 4591
= 4592 4451
+ 4442 1
+ 1 4442
= 4594 4595
spec 15 851 477
spec 4596 4400 4597
refl 4590
law 4599
subst 4593 4589 4425 4598 4600
+ 4442 4451
+ 1290 4594
= 4602 4603
* 306 513
+ 4605 8
+ 4605 1
+ 5 4607
= 4606 4608
all 4609
spec 34 851 477
spec 4610 882 4611
spec 4604 4400 4612
subst 4588 4590 4426 4601 4613
refl 4584
law 4615
subst 4587 4583 4426 4614 4616
+ 4442 2190
+ 2178 4594
= 4618 4619
spec 4610 61 4611
spec 4620 4576 4621
subst 4582 4584 4427 4617 4622
* 2269 1
+ 4400 4624
+ 851 4625
+ 4442 4415
= 4627 4594
= 4415 1
+ 61 882
+ 4400 4630
+ 2178 1290
+ 849 4632
= 4633 1
+ 4400 882
+ 61 4635
+ 849 1290
+ 2178 4637
= 4638 2190
= 4453 4526
spec 15 4400 477
spec 4640 882 4641
refl 4636
law 4643
subst 4639 4635 4576 4642 4644
+ 849 2190
= 4646 4468
spec 4460 61 4461
spec 4647 882 4648
subst 4634 4636 4577 4645 4649
= 4415 4453
= 4414 1
* 4432 1
* 4434 5
= 4654 1
+ 56 904
+ 66 518
= 4657 1
+ 61 904
+ 2178 518
= 4660 2190
refl 4659
law 4662
subst 4661 904 882 1319 4663
+ 1 518
= 4657 4665
refl 4656
law 4667
subst 4666 56 61 4530 4668
subst 4658 4659 4630 4664 4669
spec 4548 1 4554
subst 4655 4656 4630 4670 4671
= 4414 61
refl 4624
law 4674
subst 4673 2269 4432 4569 4675
subst 4652 4653 4630 4672 4676
refl 4625
law 4678
subst 4651 4624 4630 4677 4679
subst 4629 4631 4577 4650 4680
refl 4626
law 4682
subst 4628 4625 4577 4681 4683
+ 1 4415
= 4416 4685
+ 790 4625
refl 4687
law 4688
subst 4686 790 851 4496 4689
subst 4424 4626 4578 4684 4690
subst 4424 4578 4427 4623 4691
subst 4424 4427 4428 4575 4692
subst 4418 105 17 4423 4693
subst 4407 2269 119 4413 4694
mp 4403 4404 4695
intro 4696
mp 4399 477 4697
intro 4698
gen 4699
mp 108 477 4700
intro 4701
dne 4702
mp 4395 477 4703
intro 4704
gen 4705
mp 123 477 4706
intro 4707
dne 4708
intro 4709
intro 4710
gen 4711
gen 4712
gen 4713
gen 4714
mp 150 4391 4715
intro 4716
+ 2408 1
= 4718 125
imp 4719 86
all 4720
imp 4721 86
+ 2427 1
= 4723 2408
imp 4724 86
all 4725
imp 4726 86
+ 2408 8
= 4728 125
spec 4725 8 477
+ 2427 18
= 4731 2299
+ 4408 1
= 4731 4733
= 4731 1
+ 104 306
+ 5 4736
+ 1 4737
+ 2269 105
+ 4408 2259
= 1 4740
= 4740 1
+ 4432 2299
+ 4434 4435
= 4744 1
+ 1 4736
+ 5 4746
spec 4262 1 4263
spec 32 4736 4748
+ 306 2299
+ 5 4750
+ 497 4435
+ 17 4752
= 4753 25
= 4752 1
+ 1 2408
+ 5 2427
= 4757 8
spec 4567 104 4568
refl 4756
law 4760
subst 4758 2408 4736 4759 4761
+ 497 8
+ 5 1981
= 4763 4764
+ 513 8
+ 5 950
= 4766 4767
all 4768
spec 34 306 477
spec 4769 1 4770
spec 4765 104 4771
subst 4755 4756 4746 4762 4772
refl 4751
law 4774
subst 4754 4750 4746 4773 4775
+ 4434 1
+ 17 1981
= 4777 4778
+ 127 1
= 4780 4259
all 4781
spec 23 5 477
spec 4782 306 4783
spec 4779 2299 4784
subst 4745 4751 4747 4776 4785
subst 4745 4747 4738 4749 4786
+ 4432 105
+ 4434 2259
= 4789 4777
refl 4788
law 4791
subst 4790 105 2299 3964 4792
+ 1 2259
= 4740 4794
refl 4739
law 4796
subst 4795 2269 4432 4569 4797
subst 4742 4788 4743 4793 4798
subst 4742 4743 4738 4787 4799
subst 4741 4739 4738 4800 4797
+ 4736 13
+ 119 497
+ 5 17
+ 4803 4804
= 4805 1
+ 1 4432
+ 104 4807
+ 5 4434
+ 119 4809
= 4810 1
+ 104 4432
+ 1 4812
+ 119 4434
+ 5 4814
= 4815 8
+ 119 25
+ 17 120
= 4817 4818
spec 3974 5 3975
spec 4819 306 4820
refl 4813
law 4822
subst 4816 4812 4737 4821 4823
+ 119 8
+ 5 120
= 4825 4826
spec 3974 1 3975
spec 4827 4432 4828
subst 4811 4813 4738 4824 4829
+ 306 13
+ 104 4831
+ 497 4804
+ 119 4833
= 4834 120
= 4833 1
+ 1 2269
+ 5 4408
= 4838 8
refl 4837
law 4840
subst 4839 2269 4432 4569 4841
spec 4765 5 4771
subst 4836 4837 4807 4842 4843
refl 4832
law 4845
subst 4835 4831 4807 4844 4846
+ 4803 1
+ 119 1981
= 4848 4849
+ 2269 1
= 4851 3971
all 4852
spec 23 104 477
spec 4853 306 4854
spec 4850 13 4855
subst 4806 4832 4808 4847 4856
subst 4806 4808 4738 4830 4857
+ 4736 8
+ 4803 18
= 4860 4848
refl 4859
law 4862
subst 4861 8 13 4238 4863
+ 1 18
= 4731 4865
refl 4728
law 4867
subst 4866 2408 4736 4759 4868
subst 4735 4859 4802 4864 4869
subst 4735 4802 4738 4858 4870
subst 4735 4738 4739 4801 4871
subst 4734 105 17 4423 4872
subst 4732 2269 119 4413 4873
mp 4729 4730 4874
intro 4875
mp 4727 477 4876
intro 4877
gen 4878
mp 108 477 4879
intro 4880
dne 4881
mp 4722 477 4882
intro 4883
gen 4884
mp 123 477 4885
intro 4886
dne 4887
intro 4888
intro 4889
gen 4890
gen 4891
gen 4892
gen 4893
mp 137 4717 4894
intro 4895
= 120 17
imp 4897 86
all 4898
imp 4899 86
= 4825 17
spec 2851 8 477
+ 306 18
= 4903 1
= 4903 13
+ 306 17
= 1 4906
refl 2259
law 4908
subst 4907 2259 104 477 4909
refl 104
law 4911
subst 2517 104 2259 4910 4912
+ 1 4435
+ 2259 1
+ 4906 5
= 1 4916
= 4916 1
+ 4435 1
+ 17 306
+ 4920 5
= 4921 1
+ 5 2980
spec 32 119 4748
+ 17 2269
= 4925 25
= 1969 2983
spec 15 119 477
spec 4927 1 4928
refl 4826
law 4930
subst 4926 120 2980 4929 4931
+ 4920 1
+ 17 1969
= 4933 4934
spec 4782 119 4783
spec 4935 1 4936
subst 4922 4826 4923 4932 4937
subst 4922 4923 4914 4924 4938
= 4916 13
spec 4927 5 4928
refl 4915
law 4942
subst 4940 2259 4435 4941 4943
subst 4918 4919 4914 4939 4944
subst 4917 4915 4914 4945 4943
+ 119 13
+ 306 4804
= 4948 1
+ 5 4906
= 4950 8
refl 4794
law 4952
subst 4951 2259 4435 4941 4953
all 4765
spec 34 119 477
spec 4955 1 4956
spec 3973 5 4957
subst 4949 4794 4914 4954 4958
= 4903 1969
refl 4825
law 4961
subst 4960 8 13 4238 4962
subst 4904 4947 4914 4959 4963
subst 4904 4914 4915 4946 4964
subst 4905 2259 104 4913 4965
subst 4904 105 17 4423 4966
mp 4901 4902 4967
intro 4968
mp 2853 477 4969
intro 4970
gen 4971
mp 108 477 4972
intro 4973
dne 4974
mp 4900 477 4975
intro 4976
gen 4977
mp 108 477 4978
intro 4979
dne 4980
intro 4981
intro 4982
gen 4983
gen 4984
gen 4985
mp 118 4896 4986
intro 4987
= 2340 1
spec 98 0 477
= 2342 1
subst 4991 5 1 477 2346
mp 4989 4990 4992
intro 4993
intro 4994
gen 4995
gen 4996
mp 103 4988 4997
intro 4998
spec 92 1 477
mp 3 5000 2659
intro 5001
gen 5002
mp 95 4999 5003
intro 5004
= 1657 1
spec 87 0 477
mp 5006 5007 3989
intro 5008
gen 5009
mp 90 5005 5010
intro 5011
* 66 176
* 5 176
* 17 5014
= 5013 5015
imp 81 5016
all 5017
* 56 0
* 1 0
* 5 5020
= 5019 5021
ind 81
* 66 0
= 5024 1
= 1567 67
= 1 1644
mul0 1
law 5028
refl 5020
law 5030
subst 5027 5020 0 5029 5031
refl 1644
law 5033
subst 5026 0 5020 5032 5034
= 1 1567
subst 5036 1644 0 1660 5034
subst 640 1644 5021 5035 5037
mul0 56
law 5039
subst 5025 0 5021 5038 5040
mp 5022 5023 5041
* 366 6
= 5043 1
+ 79 66
* 366 5
+ 5046 366
= 5047 1
+ 80 66
* 104 66
+ 5050 366
= 5051 1
+ 56 5
* 17 5053
+ 66 17
* 104 5055
= 5056 255
= 1 419
mulS 5 1
law 5059
refl 5014
law 5061
subst 5058 5014 5053 5060 5062
refl 5054
law 5064
subst 5057 5053 5014 5063 5065
= 1 5056
* 104 234
+ 5050 255
= 5068 5069
spec 2325 56 2326
spec 5070 5 5071
subst 5067 5054 5049 5072 5065
subst 5052 5054 5015 5066 5073
= 5047 2312
refl 5045
law 5076
subst 5075 79 80 477 5077
subst 5048 5049 5015 5074 5078
mulS 66 1
law 5080
subst 5044 5045 5015 5079 5081
intro 5082
gen 5083
mp 5018 5042 5084
gen 5085
gen 5086
mp 84 5012 5087
intro 5088
* 2266 5
= 5090 1
* 1 18
* 5 2266
= 5093 1
+ 2663 61
+ 4400 2178
= 5096 1
+ 67 61
+ 140 2178
= 5099 429
spec 63 1 477
spec 62 5 5101
refl 5098
law 5103
subst 5100 61 56 5102 5104
= 5096 2179
spec 62 17 5101
refl 5095
law 5108
subst 5106 2663 67 5107 5109
subst 5097 5098 74 5105 5110
* 5 105
+ 4400 56
= 5112 5113
spec 71 1 477
spec 70 17 5115
spec 5114 5 5116
subst 5094 5095 74 5111 5117
* 2266 1
* 1 2266
= 5119 5120
spec 63 18 477
spec 5121 1 5122
subst 5091 5092 74 5118 5123
gen 5124
gen 5125
gen 5126
mp 78 5089 5127
intro 5128
* 17 4209
* 17 176
+ 66 5131
= 5130 5132
imp 69 5133
all 5134
* 5 1657
+ 56 1644
= 5136 5137
ind 69
* 17 2340
= 5140 1
= 66 1
+ 56 0
+ 66 0
= 5144 234
refl 5143
law 5146
subst 5145 0 1644 5037 5147
= 1 5144
add0 56
law 5150
subst 5149 5143 56 5151 5147
subst 5142 5143 5137 5148 5152
= 5140 67
refl 5136
law 5155
subst 5154 1657 1 3989 5156
subst 5141 56 5137 5153 5157
mp 5138 5139 5158
* 104 4223
= 5160 1
* 17 9
s 18
* 104 5163
= 5164 1
+ 65 17
* 104 18
+ 5167 104
= 5168 1
+ 68 17
+ 366 140
+ 5171 104
= 5172 1
+ 67 17
+ 66 5174
+ 140 104
+ 366 5176
= 5177 367
* 104 6
= 1 5179
mulS 17 1
law 5181
refl 5131
law 5183
subst 5180 5131 5174 5182 5184
refl 5175
law 5186
subst 5178 5174 5131 5185 5187
+ 5171 1
+ 366 429
= 5189 5190
+ 1735 1
+ 332 8
= 5192 5193
all 5194
spec 23 66 477
spec 5195 67 5196
spec 5191 17 5197
subst 5173 5175 5132 5188 5198
= 5168 2299
refl 5166
law 5201
subst 5200 65 68 477 5202
subst 5169 5170 5132 5199 5203
mulS 17 8
law 5205
subst 5165 5166 5132 5204 5206
= 5160 255
addS 5 1
law 5209
refl 5130
law 5211
subst 5208 4209 9 5210 5212
subst 5161 5162 5132 5207 5213
intro 5214
gen 5215
mp 5135 5159 5216
gen 5217
gen 5218
mp 72 5129 5219
intro 5220
* 176 5
= 5014 5222
imp 62 5223
all 5224
= 5020 48
ind 62
= 1644 1
= 1 2661
spec 49 1 477
refl 48
law 5231
subst 5229 48 0 5230 5232
subst 5228 0 48 5233 5029
mp 5226 5227 5234
= 419 1
= 5055 1
+ 61 5
* 6 17
= 1 5239
spec 59 1 477
spec 58 5 5241
refl 5222
law 5243
subst 5240 5222 5238 5242 5244
= 5055 42
refl 5053
law 5247
subst 5246 56 61 477 5248
subst 5237 5238 5222 5245 5249
subst 5236 5053 5222 5250 5060
intro 5251
gen 5252
mp 5225 5235 5253
gen 5254
mp 64 5221 5255
intro 5256
* 6 176
+ 5014 176
= 5258 5259
imp 58 5260
all 5261
+ 5020 0
= 3712 5263
ind 58
= 3716 1
= 1 1645
add0 5020
law 5268
refl 5263
law 5270
subst 5267 5263 5020 5269 5271
subst 640 5020 5263 5272 5032
subst 5266 0 5263 5273 3720
mp 5264 5265 5274
* 151 6
= 5276 1
+ 2883 151
= 5278 1
+ 57 6
+ 66 5
+ 5281 151
= 5282 1
+ 57 5
s 5284
+ 5281 17
s 5286
= 5287 1
+ 5053 1
s 5289
+ 5055 5
s 5291
= 5292 1
+ 5053 176
+ 5055 6
= 5295 4211
refl 5294
law 5297
subst 5296 5053 5014 5063 5298
= 1 5295
addS 5053 1
law 5301
subst 5300 5294 5290 5302 5298
subst 5293 5294 5259 5299 5303
= 5287 176
+ 5281 1
+ 234 5
= 5306 5307
+ 2176 1
+ 367 5
= 5309 5310
all 5311
spec 29 56 477
spec 5312 1 5313
spec 5308 5 5314
refl 5285
law 5316
subst 5305 5284 5289 5315 5317
subst 5288 5290 5259 5304 5318
addS 57 5
law 5320
subst 5283 5285 5259 5319 5321
= 5278 4215
subst 5323 55 57 477 3848
subst 5279 5280 5259 5322 5324
mulS 6 1
law 5326
subst 5277 3846 5259 5325 5327
intro 5328
gen 5329
mp 5262 5275 5330
gen 5331
mp 60 5257 5332
intro 5333
* 5 51
= 5335 1
+ 5020 1
+ 1644 5
= 5338 1
= 5338 13
refl 5337
law 5341
subst 5340 5020 0 5029 5342
subst 5339 2 1 2659 5343
mulS 1 0
law 5345
subst 5336 5337 1 5344 5346
gen 5347
mp 54 5334 5348
intro 5349
* 0 176
= 5351 0
imp 49 5352
all 5353
* 0 0
= 5355 0
ind 49
mul0 0
law 5358
mp 5356 5357 5359
* 0 6
= 5361 1
+ 48 0
+ 2661 0
= 5364 1
add0 48
law 5366
subst 5365 48 0 477 5367
mulS 0 1
law 5369
subst 5362 5363 0 5368 5370
intro 5371
gen 5372
mp 5354 5360 5373
mp 50 5350 5374
intro 5375
= 105 25
imp 5377 1729
= 120 8
imp 5379 2712
all 5380
spec 40 17 477
spec 5381 5 5382
spec 5378 1 5383
= 127 1
= 4299 1
spec 14 5 3982
subst 5386 13 8 5387 477
subst 5385 42 8 5388 4340
mp 36 5384 5389
intro 5390
gen 5391
gen 5392
gen 5393
mp 47 5376 5394
intro 5395
+ 17 176
= 5397 4209
imp 5398 37
imp 38 5399
all 5400
= 2340 1657
imp 5402 96
ind 38
subst 4991 1657 1 3989 477
subst 349 2340 1 5405 4230
intro 5406
mp 5403 5404 5407
= 4295 9
inj 25 8
law 5410
+ 104 6
= 5412 1
subst 5413 4209 9 5210 477
= 1 5412
addS 17 1
law 5416
refl 5397
law 5418
subst 5415 5397 4295 5417 5419
subst 4297 5397 9 5414 5420
mp 5409 5411 5421
mp 36 477 5422
intro 5423
intro 5424
gen 5425
mp 5401 5408 5426
gen 5427
gen 5428
mp 41 5396 5429
intro 5430
+ 104 18
= 5432 1
+ 2266 5
= 5434 1
+ 4804 1
+ 17 104
+ 5437 1
+ 17 105
= 5438 5439
spec 4782 17 4783
spec 5440 1 5441
= 5434 13
spec 2300 5 2301
refl 19
law 5445
subst 5443 18 4804 5444 5446
subst 5435 5436 31 5442 5447
= 1 5434
+ 2266 1
+ 104 25
= 5450 5451
= 4915 4825
all 5453
spec 23 17 477
spec 5454 5 5455
spec 5452 1 5456
subst 5449 19 20 5457 5446
subst 5433 19 31 5448 5458
gen 5459
gen 5460
gen 5461
mp 35 5431 5462
intro 5463
+ 17 13
+ 127 17
= 1 5466
spec 5454 1 5455
spec 4781 5 5468
refl 26
law 5470
subst 5467 26 5465 5469 5471
= 5432 105
refl 20
law 5474
subst 5473 8 13 4238 5475
subst 5433 5465 26 5472 5476
subst 5435 20 26 5477 5457
gen 5478
gen 5479
gen 5480
mp 30 5464 5481
intro 5482
+ 18 176
+ 17 4209
= 5484 5485
imp 21 5486
all 5487
+ 8 0
+ 5 1657
= 5489 5490
ind 21
+ 18 0
= 5493 1
= 18 25
= 1 2340
refl 1657
law 5497
subst 5496 1657 1 3989 5498
refl 8
law 5500
subst 5495 1 1657 5499 5501
add0 8
law 5503
subst 5494 8 5490 5502 5504
mp 5491 5492 5505
+ 2266 6
= 5507 1
s 19
s 5434
= 5510 1
s 20
s 5432
= 5513 1
+ 17 9
+ 104 5163
= 5516 105
= 1 4223
subst 5518 4209 9 5210 4269
refl 5515
law 5520
subst 5517 9 4209 5519 5521
= 1 5516
addS 17 8
law 5524
subst 5523 5515 5512 5525 5521
subst 5514 5515 5485 5522 5526
= 5510 176
refl 5509
law 5529
subst 5528 19 20 477 5530
subst 5511 5512 5485 5527 5531
addS 18 1
law 5533
subst 5508 5509 5485 5532 5534
intro 5535
gen 5536
mp 5488 5506 5537
gen 5538
gen 5539
mp 24 5483 5540
intro 5541
+ 176 5
= 4209 5543
imp 14 5544
all 5545
= 1657 2
ind 14
+ 0 5
= 1 5549
refl 2
law 5551
subst 5550 2 1 2659 5552
subst 4989 1 2 5553 3989
mp 5547 5548 5554
= 5163 1
s 13
+ 6 17
= 1 5558
spec 11 1 477
spec 10 5 5560
refl 5543
law 5562
subst 5559 5543 5557 5561 5563
= 5163 176
refl 9
law 5566
subst 5565 8 13 477 5567
subst 5556 5557 5543 5564 5568
subst 4224 9 5543 5569 5210
intro 5570
gen 5571
mp 5546 5555 5572
gen 5573
mp 16 5542 5574
intro 5575
+ 6 176
s 4209
= 5577 5578
imp 10 5579
all 5580
+ 176 0
= 5582 3986
ind 10
+ 6 0
= 5585 1
subst 4163 1 1657 5499 4185
add0 176
law 5588
subst 5586 176 3986 5587 5589
mp 5583 5584 5590
+ 151 6
= 5592 1
s 7
s 4225
= 5595 1
s 9
s 5163
= 5598 176
refl 5597
law 5600
subst 5599 9 4209 5519 5601
= 5595 176
refl 5594
law 5604
subst 5603 7 9 477 5605
subst 5596 5597 5578 5602 5606
addS 6 1
law 5608
subst 5593 5594 5578 5607 5609
intro 5610
gen 5611
mp 5581 5591 5612
gen 5613
mp 12 5576 5614
intro 5615
+ 0 176
= 5617 176
imp 3 5618
all 5619
= 1654 0
ind 3
mp 5621 5622 1656
+ 0 6
= 5624 1
s 2
s 5549
= 5627 176
refl 5626
law 5629
subst 5628 2 1 477 5630
addS 0 1
law 5632
subst 5625 5626 176 5631 5633
intro 5634
gen 5635
mp 5620 5623 5636
mp 4 5616 5637"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 2 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n1 = 0) → (n3 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((((n1 * n3) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n4 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((((n2 * n4) + n7) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((((n2 = 0) → (n5 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((((n2 * n5) + n7) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n6 = 0)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((((n1 * n6) + n7) = n5) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n6)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (((n1 * n3) + n7) = n0))))) → ((((n2 = 0) → (n4 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) ∧ (((n2 * n4) + n7) = n3))))) → ((((n2 = 0) → (n5 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n2)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) ∧ (((n2 * n5) + n7) = n0))))) → ((((n1 = 0) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n1)) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (((n1 * n6) + n7) = n5))))) → (n4 = n6)))))))))))) :=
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
