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
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
= 3 1
= 4 1
imp 12 13
+ 2 4
= 15 3
imp 16 8
all 17
imp 18 8
s 0
+ 20 4
= 21 3
imp 22 8
all 23
imp 24 8
* 3 0
+ 26 4
v n2
= 27 28
imp 29 8
imp 25 30
imp 31 8
imp 32 8
all 33
imp 34 8
imp 19 35
imp 36 8
imp 14 37
imp 38 8
* 4 3
+ 40 2
= 41 0
imp 39 42
all 43
imp 11 44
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
+ 51 1
= 215 5
imp 216 83
all 217
imp 218 83
imp 219 196
all 220
= 215 6
imp 222 83
all 223
imp 224 83
all 225
s 111
= 7 227
imp 228 83
all 229
imp 230 83
* 227 1
+ 232 5
= 233 17
imp 234 83
all 235
imp 236 83
imp 237 83
imp 231 238
imp 239 83
imp 240 83
all 241
imp 242 83
all 243
all 244
= 7 111
imp 246 83
all 247
imp 248 83
+ 69 1
= 250 111
imp 251 83
imp 249 252
imp 253 83
imp 254 83
all 255
imp 256 83
imp 257 83
all 258
imp 259 83
imp 219 260
all 261
all 262
= 17 0
= 1 111
imp 264 265
= 215 111
imp 267 83
all 268
imp 269 83
* 111 1
+ 271 5
= 272 126
imp 273 83
all 274
imp 275 83
imp 276 83
imp 249 277
imp 278 83
imp 270 279
imp 280 83
imp 266 281
imp 282 83
imp 254 283
all 284
all 285
all 286
all 287
= 5 0
= 1 17
imp 289 290
= 215 17
imp 292 83
all 293
imp 294 83
= 7 17
imp 296 83
all 297
imp 298 83
+ 70 5
= 300 111
imp 301 83
all 302
imp 303 83
imp 304 83
imp 299 305
imp 306 83
imp 295 307
imp 308 83
imp 291 309
imp 310 83
imp 311 83
all 312
imp 313 83
all 314
all 315
imp 172 107
all 317
all 318
s 51
= 320 0
= 1 5
imp 321 322
= 215 320
imp 324 83
all 325
imp 326 83
= 7 320
imp 328 83
all 329
imp 330 83
* 320 1
+ 332 5
= 333 17
imp 334 83
all 335
imp 336 83
imp 337 83
imp 331 338
imp 339 83
imp 327 340
imp 341 83
imp 323 342
imp 343 83
= 1 51
imp 191 345
imp 344 346
all 347
all 348
+ 1 1
= 5 350
imp 351 83
all 352
imp 353 83
= 332 5
imp 355 83
all 356
imp 357 83
imp 354 358
imp 358 354
imp 360 83
imp 359 361
imp 362 83
all 363
= 8 0
imp 365 83
all 366
imp 367 83
imp 368 190
all 369
= 271 17
imp 371 83
all 372
imp 373 83
= 271 18
imp 375 83
all 376
imp 377 83
= 271 5
imp 379 83
all 380
imp 381 83
imp 378 382
imp 374 383
all 384
all 385
all 386
imp 378 374
imp 382 388
all 389
all 390
all 391
+ 17 147
+ 0 271
= 393 394
imp 395 83
all 396
imp 397 83
imp 398 83
all 399
imp 400 83
= 70 5
imp 402 83
all 403
imp 404 83
imp 401 405
all 406
all 407
* 126 5
+ 111 409
* 126 1
+ 17 411
= 410 412
imp 413 83
all 414
imp 415 83
imp 416 83
all 417
imp 418 83
+ 17 409
+ 111 411
= 420 421
imp 422 83
all 423
imp 424 83
imp 425 83
all 426
imp 427 83
imp 419 428
all 429
all 430
all 431
imp 264 289
= 7 126
imp 434 83
all 435
imp 436 83
* 111 17
+ 438 1
= 439 126
imp 440 83
imp 437 441
imp 442 83
imp 443 83
all 444
imp 445 83
imp 270 446
imp 447 83
imp 433 448
imp 449 83
imp 254 450
all 451
all 452
all 453
all 454
imp 289 190
imp 295 257
imp 457 83
imp 456 458
imp 459 83
imp 460 83
all 461
imp 462 83
all 463
all 464
imp 199 299
all 466
all 467
s 126
+ 469 1
v n5
s 471
= 470 472
imp 473 83
all 474
imp 475 83
* 469 5
+ 477 111
= 478 471
* 469 1
+ 480 17
= 481 471
imp 482 203
imp 479 483
imp 476 484
all 485
all 486
all 487
all 488
all 489
all 490
+ 227 1
= 492 471
imp 493 83
all 494
imp 495 83
* 126 111
+ 497 17
= 498 471
imp 499 83
imp 496 500
imp 501 83
= 7 471
imp 503 83
all 504
imp 505 83
+ 409 1
= 507 471
imp 508 83
imp 506 509
imp 510 83
= 111 5
= 17 1
imp 513 83
imp 512 514
imp 515 83
imp 511 516
imp 502 517
all 518
all 519
all 520
all 521
all 522
all 523
imp 283 254
imp 450 525
imp 270 526
all 527
all 528
all 529
all 530
imp 283 251
imp 450 532
all 533
all 534
all 535
all 536
+ 126 271
= 393 538
imp 539 83
all 540
imp 541 83
imp 542 83
all 543
imp 544 83
imp 311 545
all 546
all 547
all 548
= 25 69
imp 550 83
all 551
imp 552 83
imp 219 553
all 554
all 555
imp 191 107
imp 405 557
all 558
all 559
+ 17 126
* 471 5
+ 561 562
+ 17 111
* 471 1
+ 564 565
= 563 566
imp 567 83
all 568
imp 569 83
imp 570 83
all 571
imp 572 83
+ 126 562
+ 111 565
= 574 575
imp 576 83
all 577
imp 578 83
imp 579 83
all 580
imp 581 83
imp 573 582
all 583
all 584
all 585
all 586
imp 582 573
all 588
all 589
all 590
all 591
imp 405 401
all 593
all 594
+ 111 17
+ 596 411
= 410 597
imp 598 83
all 599
imp 600 83
imp 601 83
all 602
imp 603 83
imp 604 382
imp 382 604
imp 606 83
imp 605 607
imp 608 83
all 609
all 610
all 611
+ 564 1
= 613 5
imp 614 83
all 615
imp 616 83
imp 185 617
imp 419 618
all 619
all 620
all 621
+ 5 111
= 168 623
imp 624 83
all 625
imp 626 83
imp 627 107
imp 419 628
all 629
all 630
all 631
= 168 111
imp 633 83
all 634
imp 635 83
imp 249 103
imp 636 637
imp 419 638
all 639
all 640
all 641
+ 111 562
+ 17 565
= 643 644
imp 645 83
all 646
imp 647 83
imp 648 83
all 649
imp 650 83
= 574 644
imp 652 83
all 653
imp 654 83
imp 655 83
all 656
imp 657 83
imp 651 658
imp 582 659
all 660
all 661
all 662
all 663
+ 17 271
= 393 665
imp 666 83
all 667
imp 668 83
imp 669 83
all 670
imp 671 83
all 672
all 673
* 0 5
+ 111 675
+ 17 48
= 676 677
imp 678 83
all 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 684 103
imp 103 684
imp 686 83
imp 685 687
imp 688 83
all 689
all 690
= 126 0
= 5 111
imp 692 693
= 215 471
imp 695 83
all 696
imp 697 83
= 168 471
imp 699 83
all 700
imp 701 83
+ 565 17
= 703 126
imp 704 83
all 705
imp 706 83
imp 707 83
imp 702 708
imp 709 83
imp 698 710
imp 711 83
imp 694 712
imp 713 83
imp 692 290
+ 565 5
= 716 111
imp 717 83
all 718
imp 719 83
imp 720 83
imp 506 721
imp 722 83
imp 698 723
imp 724 83
imp 715 725
imp 726 83
v n6
* 728 5
+ 471 729
* 728 1
+ 126 731
= 730 732
imp 733 83
all 734
imp 735 83
imp 736 83
all 737
imp 738 83
imp 739 103
imp 103 739
imp 741 83
imp 740 742
imp 743 83
imp 727 744
imp 714 745
all 746
all 747
all 748
all 749
all 750
imp 264 693
+ 271 17
= 753 126
imp 754 83
all 755
imp 756 83
imp 757 83
imp 636 758
imp 759 83
imp 270 760
imp 761 83
imp 752 762
imp 763 83
imp 283 103
imp 764 765
all 766
all 767
all 768
all 769
= 300 0
imp 771 83
all 772
imp 773 83
imp 774 83
imp 299 775
imp 776 83
imp 295 777
imp 778 83
imp 456 779
imp 780 83
imp 781 190
all 782
all 783
= 70 111
imp 785 83
all 786
imp 787 83
imp 190 788
imp 788 190
imp 790 83
imp 789 791
imp 792 83
imp 311 793
all 794
all 795
all 796
+ 126 69
+ 111 70
= 798 799
imp 800 83
all 801
imp 802 83
imp 803 83
all 804
imp 805 83
imp 289 265
= 300 126
imp 808 83
all 809
imp 810 83
imp 811 83
imp 299 812
imp 813 83
imp 295 814
imp 815 83
imp 807 816
imp 817 83
imp 818 290
all 819
imp 185 820
imp 806 821
all 822
all 823
all 824
imp 344 190
all 826
imp 354 827
imp 827 354
imp 829 83
imp 828 830
imp 831 83
all 832
imp 354 83
imp 344 345
all 835
imp 834 836
imp 836 834
imp 838 83
imp 837 839
imp 840 83
all 841
* 320 5
+ 843 51
= 332 844
imp 845 83
all 846
all 847
imp 847 83
imp 849 83
all 850
= 844 350
imp 852 83
all 853
imp 854 83
imp 855 83
all 856
+ 332 51
= 5 858
imp 859 83
all 860
imp 861 83
imp 834 862
imp 862 834
imp 864 83
imp 863 865
imp 866 83
all 867
* 5 320
+ 869 51
= 870 1
imp 321 290
= 333 111
imp 873 83
all 874
imp 875 83
imp 876 83
imp 331 877
imp 878 83
imp 327 879
imp 880 83
imp 872 881
imp 882 83
imp 883 83
all 884
imp 818 83
all 886
imp 887 83
hyp
spec 315 5 889
spec 888 320 890
= 844 17
* 320 17
+ 893 51
= 894 1
+ 843 1
imp 321 289
+ 893 1
= 898 111
imp 899 83
imp 331 900
imp 901 83
imp 902 83
all 903
imp 904 83
imp 327 905
imp 906 83
imp 897 907
imp 908 83
imp 321 264
* 320 111
+ 911 1
= 912 126
imp 913 83
imp 331 914
imp 915 83
imp 916 83
all 917
imp 918 83
imp 327 919
imp 920 83
imp 910 921
imp 922 83
imp 321 265
= 333 126
imp 925 83
all 926
imp 927 83
imp 928 83
imp 331 929
imp 930 83
imp 327 931
imp 932 83
imp 924 933
imp 934 83
imp 935 899
imp 923 936
= 898 471
imp 938 83
imp 331 939
imp 940 83
imp 941 83
all 942
imp 943 83
imp 327 944
imp 945 83
imp 897 946
imp 947 83
= 1 126
imp 321 949
= 333 471
imp 951 83
all 952
imp 953 83
imp 954 83
imp 331 955
imp 956 83
imp 327 957
imp 958 83
imp 950 959
imp 960 83
= 896 126
imp 961 962
imp 948 963
all 964
= 439 728
imp 966 83
imp 437 967
imp 968 83
imp 969 83
all 970
imp 971 83
imp 270 972
imp 973 83
imp 433 974
imp 975 83
= 1 471
imp 264 977
= 272 728
imp 979 83
all 980
imp 981 83
imp 982 83
imp 249 983
imp 984 83
imp 270 985
imp 986 83
imp 978 987
imp 988 83
= 250 471
imp 989 990
imp 976 991
all 992
all 993
spec 536 17 889
spec 994 320 995
spec 965 5 996
spec 937 1 997
mp 909 998 889
mp 883 999 889
= 894 898
imp 935 345
= 111 350
imp 1003 83
all 1004
imp 1005 83
imp 1006 83
all 1002
imp 1007 1008
imp 1008 1007
imp 1010 83
imp 1009 1011
spec 841 17 889
mp 1009 889 889
intro 1014
intro 1015
mp 1012 1013 1016
intro 1017
dne 1018
= 111 858
imp 1020 83
all 1021
imp 1022 83
imp 1007 1023
imp 1023 1007
imp 1025 83
imp 1024 1026
spec 867 17 889
mp 1025 889 889
intro 1029
intro 1030
mp 1027 1028 1031
intro 1032
dne 1033
mp 1023 1034 889
mp 1007 1019 1035
spec 1002 1 1036
mp 883 1037 889
refl 1
law 1039
subst 322 1 51 1038 1040
refl 844
law 1042
subst 1001 51 1 1041 1043
subst 895 896 17 1000 1044
mp 892 889 1045
intro 1046
gen 1047
mp 885 891 1048
intro 1049
dne 1050
+ 51 350
= 1 844
= 844 1
+ 350 51
+ 5 5
+ 1056 51
= 1057 1
+ 1 215
+ 5 215
+ 51 8
= 1060 1061
spec 34 1 889
spec 33 51 1063
spec 1062 1 1064
+ 1 51
+ 1 1066
+ 5 51
+ 5 1068
= 1069 8
spec 15 1 889
spec 14 51 1071
refl 1067
law 1073
subst 1070 1066 215 1072 1074
+ 1056 1
+ 5 8
= 1076 1077
spec 23 1 889
spec 22 1 1079
spec 1078 51 1080
subst 1058 1067 1059 1075 1081
subst 1058 1059 1052 1065 1082
= 844 1066
= 843 1
+ 51 51
* 1086 1
* 1086 5
= 1088 1
+ 55 55
* 51 5
+ 1091 1091
= 1092 1
+ 1 55
+ 5 1091
= 1095 8
spec 56 1 889
refl 1094
law 1098
subst 1096 55 1 1097 1099
+ 1 1091
= 1092 1101
refl 1090
law 1103
subst 1102 55 1 1097 1104
subst 1093 1094 350 1100 1105
= 1087 1090
+ 51 5
* 1108 1
+ 55 59
= 1109 1110
all 1111
spec 80 51 889
spec 1112 51 1113
spec 1107 1 1114
subst 1089 1090 350 1106 1115
= 843 64
= 1 1086
= 1086 1
+ 51 0
s 1120
= 1121 192
add0 51
law 1123
refl 1121
law 1125
subst 1122 1120 51 1124 1126
addS 51 0
law 1128
subst 1119 1121 320 1127 1129
refl 1086
law 1131
subst 1118 1086 320 1130 1132
refl 332
law 1134
subst 1117 320 1086 1133 1135
subst 1085 1087 350 1116 1136
refl 858
law 1138
subst 1084 332 350 1137 1139
subst 1054 1055 1052 1083 1140
subst 1053 858 1052 1141 1139
= 870 1066
* 1 320
= 869 1
* 1 1086
* 5 1086
= 1147 1
+ 52 52
* 5 51
+ 1150 1150
= 1151 1
+ 1 52
+ 5 1150
= 1154 8
spec 53 1 889
refl 1153
law 1157
subst 1155 52 1 1156 1158
+ 1 1150
= 1151 1160
refl 1149
law 1162
subst 1161 52 1 1156 1163
subst 1152 1153 350 1159 1164
* 5 215
+ 1150 59
= 1166 1167
spec 74 1 889
spec 73 51 1169
spec 1168 51 1170
subst 1148 1149 350 1165 1171
= 869 59
refl 1144
law 1174
subst 1173 320 1086 1133 1175
subst 1145 1146 350 1172 1176
+ 1144 51
refl 1178
law 1179
subst 1143 1144 350 1177 1180
subst 871 1055 1052 1083 1181
subst 871 1052 858 1142 1182
subst 871 858 5 1051 1183
intro 1184
gen 1185
intro 1186
gen 1187
intro 1188
imp 321 190
= 896 17
imp 1191 83
imp 331 1192
imp 1193 83
imp 1194 83
all 1195
imp 1196 83
imp 327 1197
imp 1198 83
imp 1190 1199
imp 1200 83
imp 1201 83
all 1202
spec 464 1 889
spec 463 320 1204
= 17 858
imp 1206 83
all 1207
imp 1208 83
= 17 844
spec 1021 5 889
= 1 894
mp 1007 1019 889
spec 1002 1 1213
mp 883 1214 889
subst 322 1 51 1215 1040
subst 1001 51 1 1216 1043
subst 895 896 17 1000 1217
subst 1212 844 17 1218 1043
mp 1210 1211 1219
intro 1220
mp 1023 889 1221
intro 1222
gen 1223
mp 885 891 1224
intro 1225
dne 1226
mp 1209 889 1227
intro 1228
gen 1229
mp 1203 1205 1230
intro 1231
dne 1232
intro 1233
mp 863 889 1234
= 17 350
imp 1236 83
all 1237
imp 1238 83
imp 1239 83
refl 5
law 1241
subst 290 5 858 889 1242
spec 856 1 889
subst 834 858 5 1243 1244
mp 1240 889 1245
intro 1246
gen 1247
mp 861 889 1248
intro 1249
dne 1250
intro 1251
mp 864 1235 1252
intro 1253
gen 1254
mp 868 1189 1255
intro 1256
spec 850 1 889
imp 855 849
imp 849 855
imp 1260 83
imp 1259 1261
spec 363 858 889
mp 1259 889 889
intro 1264
intro 1265
mp 1262 1263 1266
intro 1267
dne 1268
mp 855 1269 889
mp 849 1258 1270
intro 1271
gen 1272
mp 857 1257 1273
intro 1274
= 332 894
imp 1276 83
spec 847 5 889
spec 1277 1 1278
mp 845 1279 889
mp 83 889 1280
intro 1281
gen 1282
mp 847 889 1283
intro 1284
dne 1285
intro 1286
gen 1287
mp 851 1275 1288
intro 1289
imp 203 83
s 894
+ 1292 1
= 1293 894
imp 1294 83
all 1295
imp 1296 83
spec 180 844 889
+ 894 1
= 1299 894
imp 1300 83
all 1301
imp 1302 83
+ 911 51
s 1304
+ 1305 1
= 1306 1304
imp 1307 83
all 1308
imp 1309 83
+ 1304 1
= 1311 5
imp 1312 83
all 1313
imp 1314 83
= 1306 5
imp 1316 83
all 1317
imp 1318 83
imp 1315 1319
imp 1310 1320
* 320 126
+ 1322 51
s 1323
+ 1324 1
= 1325 17
imp 1326 83
all 1327
imp 1328 83
= 1325 5
imp 1330 83
all 1331
imp 1332 83
imp 107 1333
imp 1329 1334
all 1335
s 844
spec 124 1337 889
spec 1336 844 1338
spec 1321 844 1339
* 320 167
+ 1341 1
= 1342 894
imp 1343 83
all 1344
imp 1345 83
= 1293 1341
imp 1347 83
all 1348
imp 1349 83
* 320 227
= 1306 1351
imp 1352 83
all 1353
imp 1354 83
+ 1351 1
= 1356 5
imp 1357 83
all 1358
imp 1359 83
imp 1360 1319
imp 1355 1361
* 320 6
spec 1336 1363 1338
spec 1362 844 1364
= 1337 1363
= 1292 1
imp 1367 1319
spec 109 1337 889
spec 1368 1363 1369
+ 51 1056
+ 51 1371
= 1 1341
= 1341 1
* 1086 1108
+ 51 17
* 1086 1376
= 1377 1
+ 1108 1108
+ 1376 1376
= 1380 1
+ 5 1108
+ 51 1382
+ 17 1376
+ 51 1384
= 1385 215
+ 17 215
+ 51 25
= 1387 1388
+ 111 8
+ 5 112
= 1390 1391
all 1392
spec 34 5 889
spec 1393 51 1394
spec 1389 5 1395
refl 1383
law 1397
subst 1386 1382 1371 1396 1398
+ 1376 1
= 1400 1388
+ 1108 1
= 1402 1061
all 1403
spec 23 51 889
spec 1404 5 1405
spec 1401 1108 1406
subst 1381 1383 1372 1399 1407
* 51 1108
+ 1409 1409
* 51 1376
+ 1411 1411
= 1412 1
+ 1108 1409
+ 1376 1411
= 1415 1400
= 1411 1
* 51 51
+ 1418 1091
* 51 17
+ 1418 1420
= 1421 1
+ 51 1091
+ 51 1420
= 1424 215
spec 56 5 889
refl 1423
law 1427
subst 1425 1091 5 1426 1428
+ 1 1420
= 1421 1430
spec 56 51 889
refl 1419
law 1433
subst 1431 1418 51 1432 1434
subst 1422 1423 1108 1429 1435
* 51 215
+ 1418 55
= 1437 1438
* 51 8
+ 1091 55
= 1440 1441
all 1442
spec 74 51 889
spec 1443 51 1444
spec 1439 5 1445
subst 1417 1419 1108 1436 1446
refl 1414
law 1448
subst 1416 1409 1108 1447 1449
+ 1 1411
= 1412 1451
refl 1410
law 1453
subst 1452 1409 1108 1447 1454
subst 1413 1414 1379 1450 1455
spec 1107 1108 1114
subst 1378 1410 1379 1456 1457
subst 1378 1379 1372 1408 1458
* 1086 6
* 1086 167
= 1461 1087
= 167 1
= 25 42
spec 15 5 889
spec 1464 51 1465
+ 17 51
= 1 1467
= 1467 1
+ 5 0
s 1470
+ 17 0
s 1472
= 1473 192
add0 5
law 1475
refl 1471
law 1477
subst 1474 1470 5 1476 1478
addS 5 0
law 1480
subst 1469 1471 6 1479 1481
refl 1068
law 1483
subst 1468 1068 6 1482 1484
subst 1463 1068 1108 1466 1485
refl 1460
law 1487
subst 1462 6 1108 1486 1488
* 1 167
= 1341 1490
refl 1363
law 1492
subst 1491 320 1086 1133 1493
subst 1374 1460 1375 1489 1494
subst 1374 1375 1372 1459 1495
subst 1373 1363 1372 1496 1493
+ 1371 51
+ 17 17
+ 51 1499
+ 1500 51
= 1501 1
+ 51 1057
+ 1499 51
+ 51 1504
= 1505 215
= 1504 1
+ 17 1467
= 1508 25
refl 1069
law 1510
subst 1509 1068 1108 1466 1511
+ 1499 1
+ 17 25
= 1513 1514
= 158 1390
all 1516
spec 23 5 889
spec 1517 5 1518
spec 1515 51 1519
subst 1507 1069 1382 1512 1520
subst 1507 1382 1371 1396 1521
refl 1503
law 1523
subst 1506 1057 1371 1522 1524
+ 1500 1
+ 51 1513
= 1526 1527
spec 1404 1056 1405
spec 1528 51 1529
subst 1502 1503 1372 1525 1530
s 1371
= 1 1501
+ 1371 0
s 1534
+ 1500 0
s 1536
= 1537 192
add0 1371
law 1539
refl 1535
law 1541
subst 1538 1534 1371 1540 1542
addS 1371 0
law 1544
subst 1502 1535 1532 1543 1545
refl 1498
law 1547
subst 1533 1498 1532 1546 1548
= 1292 192
= 894 1066
= 893 1
* 1086 17
= 1553 1
+ 1420 1420
= 1555 1
+ 17 1420
= 1557 25
refl 1095
law 1559
subst 1558 1091 5 1426 1560
= 1555 1430
refl 1092
law 1563
subst 1562 1091 5 1426 1564
subst 1556 1095 1056 1561 1565
spec 1107 5 1114
subst 1554 1092 1056 1566 1567
* 1 17
= 893 1569
refl 843
law 1571
subst 1570 320 1086 1133 1572
subst 1552 1088 1056 1568 1573
subst 1551 843 1056 1574 1043
subst 895 1057 1371 1522 1575
refl 1337
law 1577
subst 1550 844 1371 1576 1578
subst 1367 1532 1498 1549 1579
subst 1367 1498 1372 1531 1580
subst 1367 1372 1363 1497 1581
mp 1366 1370 1582
mp 1350 1365 1583
= 896 894
imp 1585 83
all 1586
imp 1587 83
= 1342 843
imp 1589 83
all 1590
imp 1591 83
= 1356 893
imp 1593 83
all 1594
imp 1595 83
= 898 5
imp 1597 83
all 1598
imp 1599 83
imp 1600 1360
imp 1596 1601
* 320 469
+ 1603 1
= 1604 17
imp 1605 83
all 1606
imp 1607 83
= 1604 5
imp 1609 83
all 1610
imp 1611 83
imp 107 1612
imp 1608 1613
all 1614
spec 124 1363 889
spec 1615 332 1616
spec 1602 844 1617
+ 320 1
= 1619 320
imp 1620 83
all 1621
imp 1622 83
= 492 5
imp 1624 83
all 1625
imp 1626 83
= 1356 843
imp 1628 83
all 1629
imp 1630 83
imp 1627 1631
imp 1623 1632
= 898 843
imp 1634 83
all 1635
imp 1636 83
imp 107 1637
imp 1623 1638
all 1639
= 1619 111
imp 1641 83
all 1642
imp 1643 83
= 898 147
imp 1645 83
all 1646
imp 1647 83
imp 107 1648
imp 1644 1649
all 1650
all 1651
spec 156 320 889
spec 1652 320 1653
spec 1640 6 1654
spec 1633 1 1655
spec 91 320 889
mp 1623 1656 1657
spec 467 1 889
spec 466 5 1659
mp 1291 1660 889
mp 185 1658 1661
mp 1592 1618 1662
imp 1085 1600
spec 109 332 889
spec 1664 844 1665
mp 845 1666 889
mp 1588 1663 1667
mp 1346 1584 1668
mp 1297 1340 1669
spec 91 844 889
mp 1303 1670 1671
mp 1297 1298 1672
mp 83 889 1673
intro 1674
s 893
+ 1676 1
= 1677 893
imp 1678 83
all 1679
imp 1680 83
spec 180 843 889
= 898 893
imp 1683 83
all 1684
imp 1685 83
s 911
+ 1687 1
= 1688 911
imp 1689 83
all 1690
imp 1691 83
= 912 5
imp 1693 83
all 1694
imp 1695 83
= 1688 5
imp 1697 83
all 1698
imp 1699 83
imp 1696 1700
imp 1692 1701
s 1322
+ 1703 1
= 1704 17
imp 1705 83
all 1706
imp 1707 83
= 1704 5
imp 1709 83
all 1710
imp 1711 83
imp 107 1712
imp 1708 1713
all 1714
s 843
spec 124 1716 889
spec 1715 843 1717
spec 1702 843 1718
= 896 893
imp 1720 83
all 1721
imp 1722 83
= 1677 843
imp 1724 83
all 1725
imp 1726 83
= 1688 893
imp 1728 83
all 1729
imp 1730 83
imp 1600 1700
imp 1731 1732
spec 1715 332 1717
spec 1733 843 1734
= 1716 332
= 1676 1
imp 1737 1700
spec 109 1716 889
spec 1738 332 1739
= 1 843
subst 1741 332 844 889 1135
subst 1212 844 1371 1576 1043
s 1056
= 1 1504
+ 1056 0
s 1746
+ 1499 0
s 1748
= 1749 192
add0 1056
law 1751
refl 1747
law 1753
subst 1750 1746 1056 1752 1754
addS 1056 0
law 1756
subst 1507 1747 1744 1755 1757
refl 1057
law 1759
subst 1745 1057 1744 1758 1760
= 1676 192
refl 1716
law 1763
subst 1762 843 1056 1574 1764
subst 1737 1744 1057 1761 1765
subst 1737 1057 1371 1522 1766
subst 1737 1371 844 1743 1767
subst 1737 844 332 1742 1768
mp 1736 1740 1769
mp 1727 1735 1770
spec 1640 1 1654
spec 1639 5 1772
mp 1623 1773 1657
mp 203 1774 889
mp 1723 1771 1775
mp 1681 1719 1776
spec 91 843 889
mp 1686 1777 1778
mp 1681 1682 1779
mp 83 889 1780
intro 1781
mp 1291 1675 1782
intro 1783
dne 1784
intro 1785
gen 1786
gen 1787
mp 848 1290 1788
intro 1789
imp 883 346
spec 348 5 889
spec 1791 1 1792
mp 344 1793 889
= 332 17
imp 1795 83
all 1796
imp 1797 83
imp 1239 1798
imp 1798 1239
imp 1800 83
imp 1799 1801
spec 363 5 889
mp 1800 889 889
intro 1804
intro 1805
mp 1802 1803 1806
intro 1807
dne 1808
imp 190 1798
imp 1798 190
imp 1811 83
imp 1810 1812
= 332 111
imp 1814 83
all 1815
imp 1816 83
imp 190 1817
imp 1817 190
imp 1819 83
imp 1818 1820
imp 1821 83
imp 883 1822
= 70 126
imp 1824 83
all 1825
imp 1826 83
imp 190 1827
imp 1827 190
imp 1829 83
imp 1828 1830
imp 1831 83
imp 818 1832
all 1833
spec 796 5 889
spec 1834 320 1835
spec 1823 1 1836
mp 344 1837 889
mp 1810 889 889
intro 1839
intro 1840
mp 1813 1838 1841
intro 1842
dne 1843
mp 190 1844 889
mp 1798 1809 1845
mp 1239 889 1846
intro 1847
mp 191 1794 1848
intro 1849
gen 1850
intro 1851
mp 837 889 1852
imp 344 83
all 1854
spec 315 1 889
spec 314 320 1856
= 0 51
= 215 51
imp 1859 83
all 1860
imp 1861 83
= 0 1
imp 1863 83
imp 219 1864
spec 188 0 889
spec 1865 51 1866
spec 225 0 889
mp 1862 1867 1868
imp 883 345
spec 1870 1 889
mp 344 1871 889
imp 883 190
all 1873
imp 1239 1874
imp 1874 1239
imp 1876 83
imp 1875 1877
spec 832 5 889
mp 1875 889 889
intro 1880
intro 1881
mp 1878 1879 1882
intro 1883
dne 1884
mp 1239 1885 889
spec 1873 1 1886
mp 344 1887 889
subst 322 1 0 1888 1040
subst 1863 1 51 1872 1889
mp 1858 1869 1890
mp 83 889 1891
intro 1892
gen 1893
mp 1855 1857 1894
intro 1895
dne 1896
intro 1897
intro 1898
mp 838 1853 1899
intro 1900
gen 1901
mp 842 1790 1902
intro 1903
+ 17 843
+ 0 332
= 1905 1906
imp 1907 83
all 1908
imp 1909 83
imp 1910 83
all 1911
imp 1912 83
+ 111 69
+ 0 70
= 1914 1915
imp 1916 83
all 1917
imp 1918 83
imp 1919 83
all 1920
imp 1921 83
imp 311 190
all 1923
imp 219 1924
imp 1922 1925
spec 824 1 889
spec 823 0 1927
spec 1926 320 1928
imp 358 1913
spec 594 320 889
spec 1930 1 1931
spec 363 1 889
mp 359 889 889
intro 1934
intro 1935
mp 362 1933 1936
intro 1937
dne 1938
mp 354 1939 889
mp 358 1932 1940
mp 1913 1929 1941
= 1086 320
spec 325 51 889
= 1 320
refl 320
law 1946
subst 1945 320 1086 1133 1947
mp 1943 1944 1948
intro 1949
mp 327 1942 1950
intro 1951
mp 828 889 1952
mp 360 889 889
intro 1954
intro 1955
mp 362 1933 1956
intro 1957
dne 1958
imp 1913 358
spec 407 320 889
spec 1960 1 1961
+ 111 843
= 1963 1906
imp 1964 83
all 1965
imp 1966 83
imp 1967 83
all 1968
imp 1969 83
+ 126 843
+ 17 332
= 1971 1972
imp 1973 83
all 1974
imp 1975 83
imp 1976 83
all 1977
imp 1978 83
spec 1873 1 889
mp 344 1980 889
+ 111 332
= 1905 1982
imp 1983 83
all 1984
imp 1985 83
imp 1986 83
all 1987
imp 1988 83
= 1963 1972
imp 1990 83
all 1991
imp 1992 83
imp 1993 83
all 1994
imp 1995 83
imp 1996 1989
all 1997
spec 431 320 889
spec 1998 1 1999
spec 1997 5 2000
+ 126 332
= 1905 2002
imp 2003 83
all 2004
imp 2005 83
imp 2006 83
all 2007
imp 2008 83
imp 883 2009
+ 471 271
= 393 2011
imp 2012 83
all 2013
imp 2014 83
imp 2015 83
all 2016
imp 2017 83
imp 818 2018
all 2019
spec 548 5 889
spec 2020 320 2021
spec 2010 1 2022
mp 344 2023 889
mp 1989 2001 2024
subst 1979 1 0 1981 2025
mp 1970 889 2026
intro 2027
gen 2028
mp 1855 1857 2029
intro 2030
dne 2031
mp 1913 1962 2032
mp 358 1959 2033
intro 2034
mp 829 1953 2035
intro 2036
gen 2037
mp 833 1904 2038
intro 2039
= 492 17
imp 2041 83
all 2042
imp 2043 83
= 168 126
imp 2045 83
all 2046
imp 2047 83
imp 437 103
imp 2048 2049
imp 651 2050
all 2051
spec 641 5 889
spec 2052 1 2053
spec 639 17 2054
+ 471 147
= 2056 538
imp 2057 83
all 2058
imp 2059 83
imp 2060 83
all 2061
imp 2062 83
+ 728 411
= 410 2064
imp 2065 83
all 2066
imp 2067 83
imp 2068 83
all 2069
imp 2070 83
+ 728 409
= 2072 412
imp 2073 83
all 2074
imp 2075 83
imp 2076 83
all 2077
imp 2078 83
imp 2079 419
imp 2071 2080
+ 126 729
+ 111 731
= 2082 2083
imp 2084 83
all 2085
imp 2086 83
imp 2087 83
all 2088
imp 2089 83
+ 111 729
+ 17 731
= 2091 2092
imp 2093 83
all 2094
imp 2095 83
imp 2096 83
all 2097
imp 2098 83
= 2082 2092
imp 2100 83
all 2101
imp 2102 83
imp 2103 83
all 2104
imp 2105 83
imp 2099 2106
imp 2090 2107
all 2108
all 2109
spec 663 5 889
spec 2110 1 2111
spec 661 111 2112
spec 2081 17 2113
imp 264 949
= 272 471
imp 2116 83
all 2117
imp 2118 83
imp 2119 83
imp 249 2120
imp 2121 83
imp 270 2122
imp 2123 83
imp 2115 2124
imp 2125 83
= 420 2064
imp 2127 83
all 2128
imp 2129 83
imp 2130 83
all 2131
imp 2132 83
imp 2126 2133
imp 289 977
= 300 728
imp 2136 83
all 2137
imp 2138 83
imp 2139 83
imp 299 2140
imp 2141 83
imp 295 2142
imp 2143 83
imp 2135 2144
imp 2145 83
v n7
+ 2147 271
= 393 2148
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
all 2153
imp 2154 83
imp 2146 2155
all 2156
spec 548 111 889
spec 2157 5 2158
spec 2134 1 2159
mp 818 2160 889
mp 2018 2114 2161
mp 2063 2162 889
mp 545 2055 2163
mp 815 889 889
intro 2165
intro 2166
mp 817 889 2167
intro 2168
dne 2169
= 215 227
imp 2171 83
all 2172
imp 2173 83
= 215 469
imp 2175 83
all 2176
imp 2177 83
= 470 5
imp 2179 83
all 2180
imp 2181 83
imp 2182 219
imp 2178 2183
imp 107 219
imp 295 2185
all 2186
spec 124 51 889
spec 2187 167 2188
spec 2184 5 2189
= 2 111
imp 2191 83
all 2192
imp 2193 83
imp 96 225
spec 174 0 889
spec 2195 17 2196
spec 96 17 889
mp 2194 2197 2198
mp 2174 2190 2199
mp 2044 2200 889
mp 295 2170 2201
mp 299 889 889
intro 2203
intro 2204
mp 813 2202 2205
intro 2206
dne 2207
mp 299 2164 2208
mp 2044 2209 889
intro 2210
gen 2211
intro 2212
intro 2213
gen 2214
gen 2215
gen 2216
mp 825 2040 2217
intro 2218
+ 126 147
= 2220 394
imp 2221 83
all 2222
imp 2223 83
imp 2224 83
all 2225
imp 2226 83
+ 0 411
= 420 2228
imp 2229 83
all 2230
imp 2231 83
imp 2232 83
all 2233
imp 2234 83
imp 2235 382
spec 407 5 889
spec 2236 17 2237
+ 471 409
= 2239 412
imp 2240 83
all 2241
imp 2242 83
imp 2243 83
all 2244
imp 2245 83
+ 17 562
= 2247 575
imp 2248 83
all 2249
imp 2250 83
imp 2251 83
all 2252
imp 2253 83
imp 651 2254
all 2255
spec 431 5 889
spec 2256 1 2257
spec 429 17 2258
+ 471 411
= 420 2260
imp 2261 83
all 2262
imp 2263 83
imp 2264 83
all 2265
imp 2266 83
imp 283 2267
imp 289 949
= 300 471
imp 2270 83
all 2271
imp 2272 83
imp 2273 83
imp 299 2274
imp 2275 83
imp 295 2276
imp 2277 83
imp 2269 2278
imp 2279 83
+ 728 271
= 393 2281
imp 2282 83
all 2283
imp 2284 83
imp 2285 83
all 2286
imp 2287 83
imp 2280 2288
all 2289
spec 548 17 889
spec 2290 5 2291
spec 2268 1 2292
mp 311 2293 889
mp 545 2259 2294
subst 2246 1 0 889 2295
mp 2227 2238 2296
intro 2297
mp 789 889 2298
imp 264 190
= 272 0
imp 2301 83
all 2302
imp 2303 83
imp 2304 83
imp 249 2305
imp 2306 83
imp 270 2307
imp 2308 83
imp 2300 2309
imp 2310 83
imp 2311 83
all 2312
imp 781 83
all 2314
imp 2315 83
spec 315 0 889
spec 2316 5 2317
= 111 0
imp 2319 190
= 215 126
imp 2321 83
all 2322
imp 2323 83
+ 411 5
= 2325 0
imp 2326 83
all 2327
imp 2328 83
imp 2329 83
imp 437 2330
imp 2331 83
imp 2324 2332
imp 2333 83
imp 2320 2334
imp 2335 83
imp 2336 190
spec 783 17 889
spec 2337 1 2338
mp 2311 2339 889
= 2239 2228
imp 2341 83
all 2342
imp 2343 83
imp 2344 83
all 2345
imp 2346 83
imp 2347 103
imp 103 2347
imp 2349 83
imp 2348 2350
= 17 126
imp 2319 2352
= 492 126
imp 2354 83
all 2355
imp 2356 83
+ 411 111
= 2358 471
imp 2359 83
all 2360
imp 2361 83
imp 2362 83
imp 2357 2363
imp 2364 83
imp 2324 2365
imp 2366 83
imp 2353 2367
imp 2368 83
+ 728 562
+ 0 565
= 2370 2371
imp 2372 83
all 2373
imp 2374 83
imp 2375 83
all 2376
imp 2377 83
imp 2378 513
imp 513 2378
imp 2380 83
imp 2379 2381
imp 2382 83
imp 2336 2383
imp 2369 2384
= 5 471
imp 692 2386
= 703 728
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
imp 702 2392
imp 2393 83
imp 698 2394
imp 2395 83
imp 2387 2396
imp 2397 83
imp 692 190
= 716 0
imp 2400 83
all 2401
imp 2402 83
imp 2403 83
imp 506 2404
imp 2405 83
imp 698 2406
imp 2407 83
imp 2399 2408
imp 2409 83
+ 2147 729
+ 0 731
= 2411 2412
imp 2413 83
all 2414
imp 2415 83
imp 2416 83
all 2417
imp 2418 83
imp 2419 103
imp 103 2419
imp 2421 83
imp 2420 2422
imp 2423 83
imp 2410 2424
imp 2398 2425
all 2426
= 471 0
= 5 728
imp 2428 2429
= 215 728
imp 2431 83
all 2432
imp 2433 83
= 168 728
imp 2435 83
all 2436
imp 2437 83
+ 731 17
= 2439 2147
imp 2440 83
all 2441
imp 2442 83
imp 2443 83
imp 2438 2444
imp 2445 83
imp 2434 2446
imp 2447 83
imp 2430 2448
imp 2449 83
imp 2428 290
= 7 728
imp 2452 83
all 2453
imp 2454 83
+ 731 5
= 2456 111
imp 2457 83
all 2458
imp 2459 83
imp 2460 83
imp 2455 2461
imp 2462 83
imp 2434 2463
imp 2464 83
imp 2451 2465
imp 2466 83
v n8
* 2147 5
+ 2468 2469
* 2147 1
+ 126 2471
= 2470 2472
imp 2473 83
all 2474
imp 2475 83
imp 2476 83
all 2477
imp 2478 83
imp 2479 103
imp 103 2479
imp 2481 83
imp 2480 2482
imp 2483 83
imp 2467 2484
imp 2450 2485
all 2486
all 2487
= 728 0
imp 2489 693
= 215 2147
imp 2491 83
all 2492
imp 2493 83
= 168 2147
imp 2495 83
all 2496
imp 2497 83
+ 2471 17
= 2499 126
imp 2500 83
all 2501
imp 2502 83
imp 2503 83
imp 2498 2504
imp 2505 83
imp 2494 2506
imp 2507 83
imp 2490 2508
imp 2509 83
imp 2489 290
= 7 2147
imp 2512 83
all 2513
imp 2514 83
+ 2471 5
= 2516 111
imp 2517 83
all 2518
imp 2519 83
imp 2520 83
imp 2515 2521
imp 2522 83
imp 2494 2523
imp 2524 83
imp 2511 2525
imp 2526 83
* 2468 5
+ 471 2528
* 2468 1
+ 126 2530
= 2529 2531
imp 2532 83
all 2533
imp 2534 83
imp 2535 83
all 2536
imp 2537 83
imp 2538 103
imp 103 2538
imp 2540 83
imp 2539 2541
imp 2542 83
imp 2527 2543
imp 2510 2544
all 2545
all 2546
all 2547
spec 750 17 889
spec 2548 111 2549
spec 2488 0 2550
spec 2427 5 2551
spec 2385 1 2552
mp 764 2553 889
mp 2311 2554 889
mp 2348 889 889
intro 2556
intro 2557
mp 2351 2555 2558
intro 2559
dne 2560
= 271 126
imp 2562 83
all 2563
imp 2564 83
= 411 5
imp 2566 83
all 2567
imp 2568 83
= 2247 2371
imp 2570 83
all 2571
imp 2572 83
imp 2573 83
all 2574
imp 2575 83
imp 2569 2576
spec 594 17 889
spec 2577 111 2578
mp 2565 2579 889
mp 2347 2561 2580
subst 513 1 0 2340 2581
mp 289 889 2582
intro 2583
gen 2584
mp 2313 2318 2585
intro 2586
dne 2587
intro 2588
mp 790 2299 2589
intro 2590
intro 2591
gen 2592
gen 2593
gen 2594
mp 797 2219 2595
intro 2596
= 0 0
imp 289 2598
+ 70 0
= 2600 0
imp 2601 83
all 2602
imp 2603 83
imp 2604 83
imp 295 2605
imp 2606 83
imp 295 2607
imp 2608 83
imp 2599 2609
imp 2610 83
= 753 0
imp 2612 83
all 2613
imp 2614 83
imp 2615 83
imp 636 2616
imp 2617 83
imp 270 2618
imp 2619 83
imp 433 2620
imp 2621 83
imp 2311 103
imp 2622 2623
imp 2319 289
+ 411 17
= 2626 0
imp 2627 83
all 2628
imp 2629 83
imp 2630 83
imp 2048 2631
imp 2632 83
imp 2324 2633
imp 2634 83
imp 2625 2635
imp 2636 83
imp 2336 103
imp 2637 2638
all 2639
all 2624
all 2641
spec 769 0 889
spec 2642 5 2643
spec 2640 1 2644
spec 2624 0 2645
mp 781 2646 889
refl 0
law 2648
intro 2649
mp 2599 889 2650
mp 295 889 889
* 5 0
+ 2653 0
= 2654 0
spec 2602 0 889
* 17 0
+ 2657 0
= 2658 1
+ 0 0
add0 0
law 2661
+ 1 0
= 2658 2663
mul0 5
law 2665
refl 2654
law 2667
subst 2664 2653 0 2666 2668
subst 2659 2660 0 2662 2669
mp 2655 2656 2670
intro 2671
mp 2604 2652 2672
intro 2673
intro 2674
mp 2608 2651 2675
intro 2676
mp 2611 2647 2677
intro 2678
gen 2679
gen 2680
mp 784 2597 2681
intro 2682
imp 264 83
imp 2357 755
imp 2685 83
= 2626 471
imp 2687 83
all 2688
imp 2689 83
imp 2690 83
imp 2048 2691
imp 2692 83
= 111 17
imp 496 2688
imp 2695 83
imp 2694 83
imp 103 2697
= 470 471
imp 2699 83
all 2700
imp 2701 83
+ 409 111
= 2703 471
imp 2704 83
imp 2702 2705
imp 2706 83
+ 472 1
= 2708 728
imp 2709 83
all 2710
imp 2711 83
* 471 17
+ 2713 126
= 2714 728
imp 2715 83
imp 2712 2716
imp 2717 83
+ 562 1
= 2719 728
imp 2720 83
imp 2455 2721
imp 2722 83
= 126 1
imp 2724 83
imp 37 2725
imp 2726 83
imp 2723 2727
imp 2718 2728
s 728
+ 2730 1
= 2731 2147
imp 2732 83
all 2733
imp 2734 83
* 728 111
+ 2736 471
= 2737 2147
imp 2738 83
imp 2735 2739
imp 2740 83
+ 729 1
= 2742 2147
imp 2743 83
imp 2515 2744
imp 2745 83
= 471 1
imp 2747 83
imp 512 2748
imp 2749 83
imp 2746 2750
imp 2741 2751
all 2752
= 492 2468
imp 2754 83
all 2755
imp 2756 83
* 2147 126
+ 2758 17
= 2759 2468
imp 2760 83
imp 2757 2761
imp 2762 83
= 7 2468
imp 2764 83
all 2765
imp 2766 83
+ 2469 1
= 2768 2468
imp 2769 83
imp 2767 2770
imp 2771 83
= 126 5
imp 2773 514
imp 2774 83
imp 2772 2775
imp 2763 2776
all 2777
all 2778
v n9
= 492 2780
imp 2781 83
all 2782
imp 2783 83
* 2468 111
+ 2785 17
= 2786 2780
imp 2787 83
imp 2784 2788
imp 2789 83
= 7 2780
imp 2791 83
all 2792
imp 2793 83
+ 2528 1
= 2795 2780
imp 2796 83
imp 2794 2797
imp 2798 83
imp 2799 516
imp 2790 2800
all 2801
all 2802
all 2803
v n10
= 498 2805
imp 2806 83
imp 496 2807
imp 2808 83
= 507 2805
imp 2810 83
imp 506 2811
imp 2812 83
imp 2813 516
imp 2809 2814
all 2815
all 2816
all 2817
all 2818
spec 523 471 889
spec 2819 126 2820
spec 2804 5 2821
spec 2779 111 2822
spec 2753 1 2823
spec 2729 17 2824
mp 2707 2825 889
mp 2696 2826 889
mp 2694 889 889
intro 2828
intro 2829
mp 2698 2827 2830
intro 2831
dne 2832
intro 2833
mp 496 889 889
mp 2687 2835 889
intro 2836
mp 2696 2834 2837
mp 2694 889 2838
intro 2839
gen 2840
mp 2689 889 2841
intro 2842
dne 2843
intro 2844
mp 2690 889 889
intro 2846
intro 2847
mp 2692 889 2848
intro 2849
dne 2850
mp 2690 2845 2851
intro 2852
mp 2048 889 889
intro 2854
intro 2855
mp 2692 889 2856
intro 2857
dne 2858
mp 2048 2853 2859
intro 2860
= 5 126
imp 2319 2862
imp 2324 2693
imp 2864 83
imp 2863 2865
mp 2864 889 889
intro 2867
intro 2868
mp 2866 889 2869
intro 2870
dne 2871
= 0 111
imp 2873 83
= 2 126
imp 2875 83
all 2876
imp 2877 83
imp 1864 219
imp 96 2879
spec 209 0 889
spec 2880 111 2881
spec 96 111 889
mp 2878 2882 2883
subst 190 0 111 889 2649
mp 2319 889 2885
intro 2886
mp 2874 2884 2887
mp 2324 2872 2888
mp 2693 2861 2889
intro 2890
mp 2357 889 889
mp 754 2892 889
intro 2893
mp 2686 2891 2894
mp 37 889 2895
intro 2896
gen 2897
mp 756 889 2898
intro 2899
dne 2900
intro 2901
mp 757 889 889
intro 2903
intro 2904
mp 759 889 2905
intro 2906
dne 2907
mp 757 2902 2908
intro 2909
mp 636 889 889
intro 2911
intro 2912
mp 759 889 2913
intro 2914
dne 2915
mp 636 2910 2916
intro 2917
mp 761 889 889
intro 2919
intro 2920
mp 763 889 2921
intro 2922
dne 2923
= 0 17
imp 2925 83
spec 2880 17 2881
mp 2194 2927 2198
subst 190 0 17 889 2649
mp 264 889 2929
intro 2930
mp 2926 2928 2931
mp 270 2924 2932
mp 760 2918 2933
mp 103 889 2934
intro 2935
mp 266 889 889
intro 2937
intro 2938
mp 282 889 2939
intro 2940
dne 2941
mp 264 2942 889
subst 322 1 111 2943 1040
mp 752 889 889
intro 2945
intro 2946
mp 763 889 2947
intro 2948
dne 2949
mp 264 2950 889
subst 513 111 1 2944 2951
mp 103 889 2952
intro 2953
mp 2684 2936 2954
intro 2955
dne 2956
intro 2957
intro 2958
gen 2959
gen 2960
gen 2961
gen 2962
mp 770 2683 2963
intro 2964
imp 692 83
+ 126 2469
+ 17 2471
= 2967 2968
imp 2969 83
all 2970
imp 2971 83
imp 2972 83
all 2973
imp 2974 83
= 492 728
imp 2976 83
all 2977
imp 2978 83
imp 2455 513
imp 2979 2980
imp 2975 2981
+ 111 2528
+ 17 2530
= 2983 2984
imp 2985 83
all 2986
imp 2987 83
imp 2988 83
all 2989
imp 2990 83
imp 2515 103
imp 2498 2992
imp 2991 2993
all 2994
spec 641 126 889
spec 2995 5 2996
spec 2982 1 2997
= 730 2092
imp 2999 83
all 3000
imp 3001 83
imp 3002 83
all 3003
imp 3004 83
+ 471 731
= 2091 3006
imp 3007 83
all 3008
imp 3009 83
imp 3010 83
all 3011
imp 3012 83
+ 728 2471
= 2967 3014
imp 3015 83
all 3016
imp 3017 83
imp 3018 83
all 3019
imp 3020 83
+ 728 2469
= 3022 2968
imp 3023 83
all 3024
imp 3025 83
imp 3026 83
all 3027
imp 3028 83
imp 3029 2975
imp 3021 3030
+ 111 2530
= 2529 3032
imp 3033 83
all 3034
imp 3035 83
imp 3036 83
all 3037
imp 3038 83
= 2529 2984
imp 3040 83
all 3041
imp 3042 83
imp 3043 83
all 3044
imp 3045 83
imp 2991 3046
imp 3039 3047
all 3048
* 2780 5
+ 126 3050
* 2780 1
+ 111 3052
= 3051 3053
imp 3054 83
all 3055
imp 3056 83
imp 3057 83
all 3058
imp 3059 83
+ 111 3050
+ 17 3052
= 3061 3062
imp 3063 83
all 3064
imp 3065 83
imp 3066 83
all 3067
imp 3068 83
= 3051 3062
imp 3070 83
all 3071
imp 3072 83
imp 3073 83
all 3074
imp 3075 83
imp 3069 3076
imp 3060 3077
all 3078
all 3079
spec 663 126 889
spec 3080 5 3081
spec 3049 111 3082
spec 3031 1 3083
imp 2428 949
= 2456 471
imp 3086 83
all 3087
imp 3088 83
imp 3089 83
imp 2455 3090
imp 3091 83
imp 2434 3092
imp 3093 83
imp 3085 3094
imp 3095 83
+ 17 2469
= 3097 3014
imp 3098 83
all 3099
imp 3100 83
imp 3101 83
all 3102
imp 3103 83
imp 3096 3104
spec 2157 126 2158
spec 3105 5 3106
mp 714 3107 889
mp 3013 3084 3108
+ 471 2471
= 3022 3110
imp 3111 83
all 3112
imp 3113 83
imp 3114 83
all 3115
imp 3116 83
+ 471 2469
= 3118 2968
imp 3119 83
all 3120
imp 3121 83
imp 3122 83
all 3123
imp 3124 83
imp 3125 3029
imp 3117 3126
+ 2147 2528
= 3128 3032
imp 3129 83
all 3130
imp 3131 83
imp 3132 83
all 3133
imp 3134 83
= 3128 2984
imp 3136 83
all 3137
imp 3138 83
imp 3139 83
all 3140
imp 3141 83
imp 2991 3142
imp 3135 3143
all 3144
spec 3080 111 3081
spec 3145 17 3146
spec 3127 1 3147
mp 739 3148 889
+ 17 729
= 3150 732
imp 3151 83
all 3152
imp 3153 83
imp 3154 83
all 3155
imp 3156 83
+ 111 2469
= 3158 2968
imp 3159 83
all 3160
imp 3161 83
imp 3162 83
all 3163
imp 3164 83
+ 111 2471
= 3097 3166
imp 3167 83
all 3168
imp 3169 83
imp 3170 83
all 3171
imp 3172 83
imp 3165 3173
+ 17 2528
= 3175 3032
imp 3176 83
all 3177
imp 3178 83
imp 3179 83
all 3180
imp 3181 83
imp 2991 3182
all 3183
spec 431 126 889
spec 3184 1 3185
spec 3174 17 3186
imp 2428 265
= 2456 126
imp 3189 83
all 3190
imp 3191 83
imp 3192 83
imp 2455 3193
imp 3194 83
imp 2434 3195
imp 3196 83
imp 3188 3197
imp 3198 83
= 3097 3110
imp 3200 83
all 3201
imp 3202 83
imp 3203 83
all 3204
imp 3205 83
imp 3199 3206
spec 2290 126 2291
spec 3207 1 3208
mp 727 3209 889
mp 3157 3187 3210
mp 2106 3149 3211
mp 3005 3109 3212
mp 2099 2998 3213
mp 711 889 889
intro 3215
intro 3216
mp 713 889 3217
intro 3218
dne 3219
= 0 126
imp 3221 83
= 2 471
imp 3223 83
all 3224
imp 3225 83
spec 2880 126 2881
spec 96 126 889
mp 3226 3227 3228
subst 190 0 126 889 2649
mp 692 889 3230
intro 3231
mp 3222 3229 3232
mp 698 3220 3233
mp 702 889 889
intro 3235
intro 3236
mp 709 3234 3237
intro 3238
dne 3239
mp 702 3214 3240
mp 724 889 889
intro 3242
intro 3243
mp 726 889 3244
intro 3245
dne 3246
mp 698 3247 3233
mp 506 889 889
intro 3249
intro 3250
mp 722 3248 3251
intro 3252
dne 3253
mp 506 3241 3254
mp 103 889 3255
intro 3256
mp 715 889 889
intro 3258
intro 3259
mp 726 889 3260
intro 3261
dne 3262
mp 692 3263 889
subst 322 1 17 3264 1040
+ 471 675
+ 126 48
= 3266 3267
imp 3268 83
all 3269
imp 3270 83
imp 3271 83
all 3272
imp 3273 83
imp 3274 2694
imp 2694 3274
imp 3276 83
imp 3275 3277
+ 728 675
= 3279 677
imp 3280 83
all 3281
imp 3282 83
imp 3283 83
all 3284
imp 3285 83
imp 3286 2724
imp 2724 3286
imp 3288 83
imp 3287 3289
imp 3290 83
spec 690 111 889
spec 3291 17 3292
mp 3275 889 889
intro 3294
intro 3295
mp 3278 3293 3296
intro 3297
dne 3298
+ 728 69
+ 471 70
= 3300 3301
imp 3302 83
all 3303
imp 3304 83
imp 3305 83
all 3306
imp 3307 83
subst 3308 126 0 889 889
mp 3274 3299 3309
subst 2724 17 1 3265 3310
mp 694 889 889
intro 3312
intro 3313
mp 713 889 3314
intro 3315
dne 3316
mp 692 3317 889
subst 513 111 1 3311 3318
mp 103 889 3319
intro 3320
mp 2966 3257 3321
intro 3322
dne 3323
intro 3324
mp 740 889 3325
= 2091 732
imp 3327 83
all 3328
imp 3329 83
imp 3330 83
all 3331
imp 3332 83
= 730 2083
imp 3334 83
all 3335
imp 3336 83
imp 3337 83
all 3338
imp 3339 83
= 3022 2472
imp 3341 83
all 3342
imp 3343 83
imp 3344 83
all 3345
imp 3346 83
imp 2975 3029
imp 3347 3348
spec 3145 5 3146
spec 3349 17 3350
= 3097 2472
imp 3352 83
all 3353
imp 3354 83
imp 3355 83
all 3356
imp 3357 83
imp 2975 3358
spec 3184 5 3185
spec 3359 111 3360
mp 3013 3361 3108
mp 3340 3351 3362
subst 290 5 1 889 1242
subst 3206 1 5 3364 3210
mp 3333 3363 3365
intro 3366
mp 741 3326 3367
intro 3368
intro 3369
intro 3370
gen 3371
gen 3372
gen 3373
gen 3374
gen 3375
mp 751 2965 3376
intro 3377
* 0 17
+ 126 3379
= 3380 1
= 676 1
add0 17
law 3383
= 676 112
spec 49 1 889
refl 677
law 3387
subst 3385 48 0 3386 3388
subst 3382 1472 17 3384 3389
subst 3381 677 17 3390 889
= 1 3380
+ 111 0
add0 111
law 3394
= 3380 127
spec 49 5 889
refl 676
law 3398
subst 3396 675 0 3397 3399
subst 3381 3393 111 3395 3400
subst 3392 676 111 3401 3399
subst 2724 676 17 3391 3402
mp 2694 889 3403
intro 3404
gen 3405
mp 680 889 3406
intro 3407
dne 3408
mp 37 889 3409
intro 3410
gen 3411
mp 683 889 3412
intro 3413
dne 3414
intro 3415
mp 685 889 3416
+ 126 675
= 3418 677
imp 3419 83
all 3420
imp 3421 83
imp 3422 83
all 3423
imp 3424 83
+ 17 675
= 3426 677
imp 3427 83
all 3428
imp 3429 83
imp 3430 83
all 3431
imp 3432 83
spec 673 0 889
spec 3433 5 3434
subst 3425 5 1 889 3435
intro 3436
mp 686 3417 3437
intro 3438
gen 3439
gen 3440
mp 691 3378 3441
intro 3442
+ 5 2657
+ 5 70
= 3444 3445
imp 3446 83
all 3447
imp 3448 83
spec 670 0 889
+ 1 2653
= 3451 3451
spec 3447 0 889
refl 3451
law 3454
mp 3452 3453 3455
intro 3456
mp 3449 3450 3457
intro 3458
gen 3459
gen 3460
mp 674 3443 3461
intro 3462
= 3118 2472
imp 3464 83
all 3465
imp 3466 83
imp 3467 83
all 3468
+ 471 2530
= 3128 3470
imp 3471 83
all 3472
imp 3473 83
imp 3474 83
all 3475
imp 3476 83
+ 2468 3050
+ 728 3052
= 3478 3479
imp 3480 83
all 3481
imp 3482 83
imp 3483 83
all 3484
imp 3485 83
* 2468 132
+ 2147 3487
= 3488 3470
imp 3489 83
all 3490
imp 3491 83
spec 3484 134 889
* 2147 134
+ 728 3494
* 2147 25
+ 126 3496
= 3495 3497
spec 3490 25 889
= 3488 1
* 2147 111
+ 728 3501
+ 3502 2469
* 2468 126
+ 2147 3504
* 2468 17
+ 3505 3506
= 3507 1
* 2147 17
+ 471 3509
+ 3510 2469
+ 728 2785
+ 3512 3506
= 3513 1
+ 3118 3509
+ 728 3506
+ 3516 2785
= 3517 1
+ 2472 3509
+ 2529 2785
= 3520 1
* 1 2147
* 17 2147
+ 3523 126
+ 3522 3524
* 2468 134
+ 471 3526
= 1 3527
= 3527 1
+ 3522 3523
+ 126 3530
* 5 2468
* 111 2468
+ 3532 3533
+ 471 3534
= 3535 1
+ 126 3523
+ 3522 3537
+ 471 3533
+ 3532 3539
+ 3532 1
= 3540 3541
+ 471 1
+ 1 471
= 3543 3544
spec 15 126 889
spec 3545 3523 3546
refl 3538
law 3548
subst 3542 3537 3524 3547 3549
+ 471 3541
+ 3532 3543
= 3551 3552
+ 728 8
+ 728 1
+ 5 3555
= 3554 3556
all 3557
spec 34 126 889
spec 3558 3522 3559
spec 3553 3523 3560
subst 3536 3538 3525 3550 3561
= 3527 3543
= 3526 1
* 2147 42
* 2468 623
= 3566 1
+ 2471 3509
+ 2528 2785
= 3569 1
+ 3522 3509
+ 3532 2785
= 3572 3541
* 1 2468
= 2530 3574
spec 66 2147 889
spec 3575 17 3576
refl 3571
law 3578
subst 3573 3509 3523 3577 3579
+ 1 2785
= 3569 3581
spec 3575 1 3576
refl 3568
law 3584
subst 3582 2471 3522 3583 3585
subst 3570 3571 3530 3580 3586
* 2468 8
+ 2528 2530
= 3588 3589
* 2780 8
+ 3050 3052
= 3591 3592
all 3593
spec 74 2147 889
spec 3594 1 3595
spec 3590 17 3596
subst 3567 3568 3530 3587 3597
= 3526 2530
+ 1 111
= 112 3600
spec 15 17 889
spec 3601 1 3602
refl 3496
law 3604
subst 3599 25 42 3603 3605
subst 3564 3565 3530 3598 3606
refl 3497
law 3608
subst 3563 3496 3530 3607 3609
subst 3529 3531 3525 3562 3610
subst 3528 3497 3525 3611 3609
+ 3522 126
+ 3613 3523
+ 3532 471
+ 3615 3533
= 3616 1
+ 3615 1
= 3618 3552
* 17 2780
+ 3620 5
+ 3621 1
+ 3620 8
= 3622 3623
all 3624
spec 23 3522 889
spec 3625 126 3626
spec 3619 3523 3627
subst 3617 3538 3525 3550 3628
+ 3613 3509
+ 3615 2785
= 3631 3618
refl 3630
law 3633
subst 3632 3509 3523 3577 3634
= 3520 3581
= 2529 1
+ 126 3522
spec 3545 3522 3546
= 2529 3543
refl 2472
law 3641
subst 3640 2471 3522 3583 3642
subst 3637 3638 3613 3639 3643
refl 3519
law 3645
subst 3636 2472 3613 3644 3646
subst 3521 3630 3614 3635 3647
subst 3521 3614 3525 3629 3648
subst 3521 3525 3497 3612 3649
= 3517 3581
refl 3515
law 3652
subst 3651 3118 2472 889 3653
subst 3518 3519 3497 3650 3654
* 5 2147
+ 3523 471
+ 3656 3657
= 1 3517
+ 3656 471
+ 3660 3523
* 17 2468
+ 3662 728
+ 3663 3533
= 3664 1
+ 471 3523
+ 3656 3666
+ 728 3533
+ 3662 3668
+ 3662 1
= 3669 3670
+ 1 728
= 3555 3672
spec 15 471 889
spec 3673 3523 3674
refl 3667
law 3676
subst 3671 3666 3657 3675 3677
+ 3663 1
+ 3662 3555
= 3679 3680
* 111 2780
+ 3682 5
+ 3683 1
+ 3682 8
= 3684 3685
all 3686
spec 23 3656 889
spec 3687 471 3688
spec 3681 3523 3689
subst 3665 3667 3658 3678 3690
+ 3660 3509
+ 3663 2785
= 3693 3679
refl 3692
law 3695
subst 3694 3509 3523 3577 3696
= 3516 1
+ 471 3656
spec 3673 3656 3674
= 3516 3555
spec 3575 5 3576
refl 3118
law 3703
subst 3701 2469 3656 3702 3704
subst 3698 3699 3660 3700 3705
subst 3651 3118 3660 3706 3653
subst 3518 3692 3661 3697 3707
subst 3518 3661 3658 3691 3708
subst 3659 3515 3658 3709 3653
+ 3657 3656
+ 3533 728
+ 3712 3662
= 3713 1
+ 3523 3660
+ 3533 3670
+ 3533 1
+ 3662 3717
= 3716 3718
* 126 2780
+ 3720 8
+ 3720 1
+ 5 3722
= 3721 3723
all 3724
spec 34 3523 889
spec 3725 3656 3726
spec 3719 471 3727
+ 3523 3699
+ 728 3662
+ 3533 3730
= 3731 3717
refl 3729
law 3733
subst 3732 3699 3660 3700 3734
+ 3712 1
+ 3533 3555
= 3736 3737
+ 3720 5
+ 3739 1
= 3740 3721
all 3741
spec 23 3523 889
spec 3742 471 3743
spec 3738 3656 3744
subst 3714 3729 3715 3735 3745
subst 3714 3715 3658 3728 3746
+ 3657 2469
+ 3712 3506
= 3749 3736
refl 3748
law 3751
subst 3750 2469 3656 3702 3752
+ 1 3506
= 3513 3754
= 3512 1
= 3512 3555
refl 3510
law 3758
subst 3757 3509 3523 3577 3759
subst 3756 3666 3657 3675 3760
refl 3511
law 3762
subst 3755 3510 3657 3761 3763
subst 3514 3748 3711 3753 3764
subst 3514 3711 3658 3747 3765
subst 3514 3658 3515 3710 3766
subst 3514 3515 3497 3655 3767
= 3507 3754
refl 3503
law 3770
subst 3769 3502 3510 889 3771
subst 3508 3511 3497 3768 3772
* 111 2147
+ 3774 728
+ 3656 3775
= 1 3507
+ 3775 3656
* 126 2468
+ 3779 2147
+ 3780 3662
= 3781 1
+ 3656 728
+ 3774 3783
+ 3779 3670
+ 3779 1
+ 3662 3786
= 3785 3787
* 471 2780
+ 3789 8
+ 3789 1
+ 5 3791
= 3790 3792
all 3793
spec 34 3774 889
spec 3794 3656 3795
spec 3788 728 3796
+ 728 3656
+ 3774 3798
+ 2147 3662
+ 3779 3800
= 3801 3786
+ 2147 1
+ 1 2147
= 3803 3804
spec 15 728 889
spec 3805 3656 3806
refl 3799
law 3808
subst 3802 3798 3783 3807 3809
+ 3780 1
+ 3779 3803
= 3811 3812
+ 3789 5
+ 3814 1
= 3815 3790
all 3816
spec 23 3774 889
spec 3817 728 3818
spec 3813 3656 3819
subst 3782 3799 3784 3810 3820
subst 3782 3784 3776 3797 3821
+ 3775 2469
+ 3780 3506
= 3824 3811
refl 3823
law 3826
subst 3825 2469 3656 3702 3827
= 3505 1
+ 728 3774
spec 3805 3774 3806
= 3505 3803
spec 3575 111 3576
refl 3502
law 3834
subst 3832 3501 3774 3833 3835
subst 3829 3830 3775 3831 3836
subst 3769 3502 3775 3837 3771
subst 3508 3823 3778 3828 3838
subst 3508 3778 3776 3822 3839
subst 3777 3503 3776 3840 3771
+ 3656 3774
+ 728 3842
+ 3662 3779
+ 2147 3844
= 3845 1
+ 3656 3830
+ 2147 3779
+ 3662 3848
= 3849 3670
refl 3847
law 3851
subst 3850 3830 3775 3831 3852
+ 2147 3670
+ 3662 3803
= 3854 3855
+ 2468 8
+ 2468 1
+ 5 3858
= 3857 3859
all 3860
spec 34 728 889
spec 3861 3656 3862
spec 3856 3774 3863
subst 3846 3847 3776 3853 3864
= 3488 3803
= 3487 1
* 2147 623
* 2468 561
= 3869 1
+ 2469 3501
+ 3506 3504
= 3872 1
+ 3656 3501
+ 3662 3504
= 3875 3670
refl 3874
law 3877
subst 3876 3501 3774 3833 3878
+ 1 3504
= 3872 3880
refl 3871
law 3882
subst 3881 2469 3656 3702 3883
subst 3873 3874 3842 3879 3884
* 2468 25
+ 3506 2530
= 3886 3887
spec 3594 5 3595
spec 3888 111 3889
subst 3870 3871 3842 3885 3890
= 3487 2530
+ 1 126
= 127 3893
spec 15 111 889
spec 3894 5 3895
refl 3494
law 3897
subst 3892 134 623 3896 3898
subst 3867 3868 3842 3891 3899
refl 3495
law 3901
subst 3866 3494 3842 3900 3902
subst 3500 3843 3776 3865 3903
subst 3500 3776 3503 3841 3904
subst 3500 3503 3497 3773 3905
mp 3498 3499 3906
intro 3907
mp 3492 3493 3908
intro 3909
mp 3486 889 3910
intro 3911
gen 3912
mp 3466 889 3913
intro 3914
dne 3915
mp 3477 889 3916
intro 3917
gen 3918
mp 3469 889 3919
intro 3920
dne 3921
mp 3347 889 3922
intro 3923
gen 3924
mp 578 889 3925
intro 3926
dne 3927
mp 3340 889 3928
intro 3929
gen 3930
mp 581 889 3931
intro 3932
dne 3933
intro 3934
intro 3935
gen 3936
gen 3937
gen 3938
gen 3939
mp 664 3463 3940
intro 3941
= 8 111
imp 3943 83
all 3944
imp 3945 83
imp 3946 513
imp 120 3947
spec 213 5 889
spec 3948 1 3949
+ 5 126
= 492 3951
imp 3952 83
all 3953
imp 3954 83
imp 3955 120
imp 658 3956
+ 5 471
= 168 3958
imp 3959 83
all 3960
imp 3961 83
imp 3962 107
imp 2099 3963
all 3964
spec 631 17 889
spec 3965 5 3966
spec 3957 1 3967
mp 419 3968 889
= 112 623
imp 3970 83
all 3971
imp 3972 83
= 127 5
imp 3974 83
all 3975
imp 3976 83
imp 3977 1627
imp 2357 3978
= 470 17
imp 3980 83
all 3981
imp 3982 83
imp 107 2182
imp 3983 3984
all 3985
spec 124 6 889
spec 3986 17 3987
spec 3979 42 3988
mp 636 3989 889
spec 3971 1 889
mp 1464 3991 3603
intro 3992
mp 3973 3990 3993
mp 627 3969 3994
mp 107 3950 3995
= 7 564
imp 3997 83
all 3998
imp 3999 83
= 168 3951
imp 4001 83
all 4002
imp 4003 83
imp 4004 107
imp 651 4005
spec 3965 1 3966
spec 4006 5 4007
+ 126 565
= 2247 4009
imp 4010 83
all 4011
imp 4012 83
imp 4013 83
all 4014
imp 4015 83
imp 658 4016
= 3150 2083
imp 4018 83
all 4019
imp 4020 83
imp 4021 83
all 4022
imp 4023 83
imp 2099 4024
all 4025
spec 431 17 889
spec 4026 5 4027
spec 4017 1 4028
mp 419 4029 889
mp 428 4008 4030
= 112 564
imp 4032 83
all 4033
imp 4034 83
imp 3977 185
imp 2048 4036
+ 5 17
imp 107 1627
imp 2044 4039
all 4040
spec 124 192 889
spec 4041 17 4042
spec 4037 4038 4043
mp 249 4044 889
= 18 4038
spec 4033 5 889
spec 3601 5 3602
mp 4046 4047 4048
intro 4049
mp 4035 4045 4050
mp 4000 4031 4051
mp 203 3996 4052
intro 4053
intro 4054
intro 4055
gen 4056
gen 4057
gen 4058
mp 642 3942 4059
intro 4060
= 168 17
imp 4062 83
all 4063
imp 4064 83
spec 180 5 889
+ 623 1
= 4067 17
imp 4068 83
all 4069
imp 4070 83
= 492 561
imp 4072 83
all 4073
imp 4074 83
+ 561 1
= 4076 5
imp 4077 83
all 4078
imp 4079 83
imp 4080 1627
imp 4075 4081
spec 3986 42 3987
spec 4082 5 4083
mp 627 4084 889
imp 185 4080
imp 651 4086
+ 17 471
+ 4088 1
= 4089 5
imp 4090 83
all 4091
imp 4092 83
imp 185 4093
imp 2099 4094
all 4095
spec 621 17 889
spec 4096 1 4097
spec 4087 5 4098
mp 428 4099 4030
imp 120 83
imp 4101 249
spec 467 5 889
spec 4102 1 4103
mp 199 4104 889
mp 299 4100 4105
mp 4071 4085 4106
mp 4065 4066 4107
intro 4108
dne 4109
intro 4110
intro 4111
gen 4112
gen 4113
gen 4114
mp 632 4061 4115
intro 4116
= 25 167
imp 4118 83
all 4119
imp 4120 83
= 112 227
imp 4122 83
all 4123
imp 4124 83
imp 1627 120
imp 4125 4126
= 127 17
imp 4128 83
all 4129
imp 4130 83
imp 107 3977
imp 4131 4132
all 4133
spec 124 5 889
spec 4134 6 4135
spec 4127 1 4136
spec 101 5 889
mp 4121 4137 4138
mp 185 4139 889
+ 111 126
+ 4141 1
= 4142 17
imp 4143 83
all 4144
imp 4145 83
= 158 17
imp 4147 83
all 4148
imp 4149 83
= 4142 134
imp 4151 83
all 4152
imp 4153 83
+ 126 471
+ 4155 1
= 4156 132
imp 4157 83
all 4158
imp 4159 83
= 133 5
imp 4161 83
all 4162
imp 4163 83
= 4156 5
imp 4165 83
all 4166
imp 4167 83
imp 4164 4168
imp 4160 4169
+ 471 728
+ 4171 1
= 4172 17
imp 4173 83
all 4174
imp 4175 83
= 4172 5
imp 4177 83
all 4178
imp 4179 83
imp 107 4180
imp 4176 4181
all 4182
spec 124 564 889
spec 4183 25 4184
spec 4170 5 4185
= 112 111
imp 4187 83
all 4188
imp 4189 83
= 127 126
imp 4191 83
all 4192
imp 4193 83
= 3543 5
imp 4195 83
all 4196
imp 4197 83
+ 126 5
= 4156 4199
imp 4200 83
all 4201
imp 4202 83
imp 4198 4203
imp 4194 4204
= 3543 471
imp 4206 83
all 4207
imp 4208 83
+ 471 17
+ 4210 1
+ 471 5
= 4211 4212
imp 4213 83
all 4214
imp 4215 83
imp 107 4216
imp 4209 4217
all 4218
= 3555 111
imp 4220 83
all 4221
imp 4222 83
+ 728 17
+ 4224 1
= 4225 134
imp 4226 83
all 4227
imp 4228 83
imp 107 4229
imp 4223 4230
all 4231
all 4232
spec 143 17 889
spec 4233 17 4234
spec 4219 111 4235
spec 4205 1 4236
spec 91 17 889
mp 4190 4237 4238
= 565 5
imp 4240 83
all 4241
imp 4242 83
imp 191 4198
imp 4243 4244
spec 559 111 889
spec 4245 1 4246
+ 132 565
= 574 4248
imp 4249 83
all 4250
imp 4251 83
imp 4252 83
all 4253
imp 4254 83
imp 4255 2569
imp 2569 4255
imp 4257 83
imp 4256 4258
+ 4210 731
= 730 4260
imp 4261 83
all 4262
imp 4263 83
imp 4264 83
all 4265
imp 4266 83
imp 4267 4243
imp 4243 4267
imp 4269 83
imp 4268 4270
imp 4271 83
+ 596 2471
= 3158 4273
imp 4274 83
all 4275
imp 4276 83
imp 4277 83
all 4278
imp 4279 83
= 731 5
imp 4281 83
all 4282
imp 4283 83
imp 4280 4284
imp 4284 4280
imp 4286 83
imp 4285 4287
imp 4288 83
all 4289
spec 611 111 889
spec 4290 17 4291
spec 4272 1 4292
mp 4256 889 889
intro 4294
intro 4295
mp 4259 4293 4296
intro 4297
dne 4298
= 1 134
refl 25
law 4301
subst 4300 25 5 889 4302
subst 3005 5 25 4303 889
mp 4255 4299 4304
mp 2569 4247 4305
mp 191 4306 889
mp 3977 4239 4307
mp 4154 4186 4308
= 134 1
imp 4310 4164
spec 109 25 889
spec 4311 5 4312
mp 104 4313 889
mp 4150 4309 4314
intro 4315
= 111 1
imp 4317 83
imp 2182 4318
spec 188 17 889
spec 4319 5 4320
mp 2044 4321 889
= 3393 1
= 3393 112
subst 322 1 0 889 1040
refl 1472
law 4326
subst 4324 0 1 4325 4327
subst 4323 25 5 889 4328
= 1 3393
subst 4330 1472 17 3384 4327
subst 4317 1472 5 4329 4331
mp 37 4322 4332
intro 4333
mp 191 4316 4334
mp 4146 889 4335
intro 4336
gen 4337
mp 106 4140 4338
intro 4339
dne 4340
intro 4341
intro 4342
gen 4343
gen 4344
gen 4345
mp 622 4117 4346
intro 4347
imp 2576 2569
spec 407 17 889
spec 4349 1 4350
+ 596 409
+ 3393 411
= 4352 4353
imp 4354 83
all 4355
imp 4356 83
imp 4357 83
all 4358
imp 4359 83
+ 564 562
+ 1472 565
= 4361 4362
imp 4363 83
all 4364
imp 4365 83
imp 4366 83
all 4367
imp 4368 83
= 643 2371
imp 4370 83
all 4371
imp 4372 83
imp 4373 83
all 4374
imp 4375 83
imp 4369 4376
+ 561 729
+ 564 731
= 4378 4379
imp 4380 83
all 4381
imp 4382 83
imp 4383 83
all 4384
imp 4385 83
imp 4386 2090
all 4387
+ 561 2469
+ 564 2471
= 4389 4390
imp 4391 83
all 4392
imp 4393 83
imp 4394 83
all 4395
imp 4396 83
= 2967 3166
imp 4398 83
all 4399
imp 4400 83
imp 4401 83
all 4402
imp 4403 83
imp 4397 4404
all 4405
all 4406
spec 586 17 889
spec 4407 1 4408
spec 4388 0 4409
spec 4377 5 4410
+ 126 111
+ 4412 562
= 4413 644
imp 4414 83
all 4415
imp 4416 83
imp 4417 83
all 4418
imp 4419 83
= 1 1472
refl 1470
law 4422
subst 4421 1470 5 1476 4423
refl 8
law 4425
spec 4017 8 4028
mp 604 4427 889
subst 4016 8 8 4426 4428
subst 4420 5 1470 4424 4429
mp 4360 4411 4430
mp 2235 4351 4431
intro 4432
mp 605 889 4433
= 4352 421
imp 4435 83
all 4436
imp 4437 83
imp 4438 83
all 4439
imp 4440 83
+ 4412 565
= 2247 4442
imp 4443 83
all 4444
imp 4445 83
imp 4446 83
all 4447
imp 4448 83
imp 4420 4449
spec 4026 8 4027
spec 4450 5 4451
+ 126 0
+ 4453 565
= 2247 4454
imp 4455 83
all 4456
imp 4457 83
imp 4458 83
all 4459
imp 4460 83
imp 4376 4369
imp 2090 4386
all 4463
imp 4404 4397
all 4465
all 4466
spec 591 17 889
spec 4467 1 4468
spec 4464 0 4469
spec 4462 5 4470
spec 2577 1 2578
mp 382 4472 889
mp 2235 4471 4473
subst 4461 8 8 4426 4474
subst 4420 1470 5 1476 4475
mp 4441 4452 4476
intro 4477
mp 606 4434 4478
intro 4479
gen 4480
gen 4481
gen 4482
mp 612 4348 4483
intro 4484
= 410 2228
imp 4486 83
all 4487
imp 4488 83
imp 4489 83
all 4490
imp 4491 83
* 111 0
+ 17 4493
= 4494 394
imp 4495 83
all 4496
imp 4497 83
spec 4490 0 889
= 3444 1915
spec 4496 1 889
= 4494 1
= 147 1
+ 0 147
= 1 4504
= 4504 1
+ 0 1569
spec 3 1569 889
= 4504 2
* 1 111
= 271 4510
spec 66 17 889
spec 4511 1 4512
refl 1915
law 4514
subst 4509 70 1569 4513 4515
subst 4506 4507 1569 4508 4516
subst 4505 1915 1569 4517 4515
subst 4503 1569 1915 4518 4513
= 1 147
refl 70
law 4521
subst 4520 70 5 889 4522
subst 513 70 1915 4519 4523
= 4494 25
mul0 17
law 4526
refl 3444
law 4528
subst 4525 2657 0 4527 4529
subst 4502 1470 5 1476 4530
subst 4502 5 1915 4524 4531
mp 4500 4501 4532
intro 4533
mp 4498 4499 4534
intro 4535
mp 4492 889 4536
intro 4537
gen 4538
mp 404 889 4539
intro 4540
dne 4541
intro 4542
gen 4543
gen 4544
mp 595 4485 4545
intro 4546
+ 111 471
+ 4548 729
+ 4141 731
= 4549 4550
imp 4551 83
all 4552
imp 4553 83
imp 4554 83
all 4555
imp 4556 83
+ 126 728
+ 4558 2469
+ 4155 2471
= 4559 4560
imp 4561 83
all 4562
imp 4563 83
imp 4564 83
all 4565
imp 4566 83
* 728 17
+ 4548 4568
= 4569 4550
imp 4570 83
all 4571
imp 4572 83
spec 4565 5 889
spec 4571 1 889
= 4569 1
+ 17 574
+ 471 4568
+ 111 4578
= 4579 1
+ 17 575
+ 111 2082
= 4582 1
* 1 471
+ 4584 564
+ 4141 729
= 1 4586
= 4586 1
+ 564 4584
* 5 728
+ 4141 4590
= 4591 1
+ 4584 111
+ 17 4593
+ 4590 1
+ 111 4595
+ 4590 112
= 4596 4597
+ 126 8
+ 5 127
= 4599 4600
all 4601
spec 34 17 889
spec 4602 4584 4603
spec 4598 111 4604
+ 111 4584
+ 17 4606
+ 126 4590
+ 111 4608
= 4609 112
spec 3894 4584 3895
refl 4607
law 4612
subst 4610 4606 4593 4611 4613
+ 111 127
= 4142 4615
+ 4199 1
= 4617 4599
all 4618
spec 23 17 889
spec 4619 111 4620
spec 4616 4584 4621
subst 4592 4607 4594 4614 4622
subst 4592 4594 4585 4605 4623
= 4586 4142
* 1 728
= 731 4626
spec 66 471 889
spec 4627 1 4628
refl 566
law 4630
subst 4625 565 4584 4629 4631
subst 4588 4589 4585 4624 4632
subst 4587 566 4585 4633 4631
= 4582 112
= 2082 1
= 2082 127
refl 575
law 4638
subst 4637 565 4584 4629 4639
subst 4636 4606 4593 4611 4640
refl 4581
law 4642
subst 4635 575 4593 4641 4643
subst 4583 4594 4585 4605 4644
subst 4583 4585 566 4634 4645
= 4579 112
refl 4577
law 4648
subst 4647 574 575 889 4649
subst 4580 4581 566 4646 4650
* 5 471
+ 4652 561
= 1 4579
+ 4652 126
+ 17 4655
* 17 728
+ 4657 1
+ 111 4658
+ 4657 112
= 4659 4660
spec 4602 4652 4603
spec 4661 126 4662
= 4578 1
+ 126 4652
spec 3545 4652 3546
= 4578 3543
spec 4627 5 4628
refl 574
law 4669
subst 4667 562 4652 4668 4670
subst 4664 4665 4655 4666 4671
subst 4647 574 4655 4672 4649
subst 4580 4656 4653 4663 4673
subst 4654 4577 4653 4674 4649
+ 561 4652
+ 4548 4657
= 4677 1
+ 17 4665
+ 471 4657
+ 111 4680
= 4681 112
refl 4679
law 4683
subst 4682 4665 4655 4666 4684
+ 4548 1
+ 111 3543
= 4686 4687
spec 4619 126 4620
spec 4688 4652 4689
subst 4678 4679 4656 4685 4690
subst 4678 4656 4653 4663 4691
= 4569 4686
refl 563
law 4694
subst 4693 562 4652 4668 4695
subst 4576 4676 4653 4692 4696
subst 4576 4653 4577 4675 4697
subst 4576 4577 566 4651 4698
mp 567 4575 4699
intro 4700
mp 4573 4574 4701
intro 4702
mp 4567 889 4703
intro 4704
gen 4705
mp 578 889 4706
intro 4707
dne 4708
mp 4557 889 4709
intro 4710
gen 4711
mp 581 889 4712
intro 4713
dne 4714
intro 4715
gen 4716
gen 4717
gen 4718
gen 4719
mp 592 4547 4720
intro 4721
= 4578 732
imp 4723 83
all 4724
imp 4725 83
spec 3115 5 889
spec 4724 1 889
= 4577 4581
+ 1 4578
+ 1 2082
= 4730 4731
= 4578 2082
imp 4732 4733
+ 1 3502
= 4735 13
= 3502 5
imp 4736 4737
all 4738
spec 46 574 889
spec 4739 575 4740
spec 4734 17 4741
= 1 4582
subst 4743 4581 4585 4645 4643
subst 4588 4585 4581 4744 4633
subst 4576 566 4581 4745 889
= 1 4569
subst 4747 563 4653 4697 4695
subst 4580 4653 563 4748 4674
subst 4580 563 4581 4746 4749
mp 4729 4742 4750
mp 576 4728 4751
intro 4752
mp 4726 4727 4753
intro 4754
mp 3117 889 4755
intro 4756
gen 4757
mp 569 889 4758
intro 4759
dne 4760
mp 739 889 4761
intro 4762
gen 4763
mp 572 889 4764
intro 4765
dne 4766
intro 4767
gen 4768
gen 4769
gen 4770
gen 4771
mp 587 4722 4772
intro 4773
+ 147 1
= 4775 17
imp 4776 83
all 4777
imp 4778 83
= 112 147
imp 4780 83
all 4781
imp 4782 83
= 127 145
imp 4784 83
all 4785
imp 4786 83
= 146 5
imp 4788 83
all 4789
imp 4790 83
imp 4791 3977
imp 4787 4792
= 3543 17
imp 4794 83
all 4795
imp 4796 83
imp 107 4198
imp 4797 4798
all 4799
spec 124 17 889
spec 4800 70 4801
spec 4793 5 4802
= 127 409
imp 4804 83
all 4805
imp 4806 83
imp 219 4807
spec 555 17 889
spec 4808 1 4809
spec 2880 1 2881
spec 96 1 889
mp 96 4811 4812
subst 190 0 1 889 2649
mp 190 889 4814
intro 4815
mp 1864 4813 4816
mp 219 4810 4817
mp 4783 4803 4818
imp 4503 4791
spec 109 70 889
spec 4820 5 4821
mp 402 4822 889
mp 4779 4819 4823
intro 4824
= 147 271
subst 4826 1 0 889 4522
subst 4503 2657 0 4527 4827
subst 513 70 0 4828 4523
mp 289 889 4829
intro 4830
mp 191 4825 4831
mp 116 889 4832
intro 4833
gen 4834
mp 404 889 4835
intro 4836
dne 4837
intro 4838
intro 4839
gen 4840
gen 4841
mp 560 4774 4842
intro 4843
* 17 51
+ 4845 1
= 4846 69
imp 4847 83
all 4848
imp 4849 83
= 25 4845
imp 4851 83
all 4852
imp 4853 83
* 111 51
= 112 4855
imp 4856 83
all 4857
imp 4858 83
+ 4855 1
= 4860 5
imp 4861 83
all 4862
imp 4863 83
imp 4864 120
imp 4859 4865
spec 4134 1150 4135
spec 4866 59 4867
= 5 1150
imp 513 120
spec 109 5 889
spec 4870 1150 4871
= 1 4845
spec 53 5 889
refl 1150
law 4875
subst 4873 1150 5 4874 4876
mp 4869 4872 4877
mp 4854 4868 4878
= 25 17
imp 4880 83
all 4881
imp 4882 83
= 4860 147
imp 4884 83
all 4885
imp 4886 83
imp 219 4887
imp 4190 4888
= 146 409
imp 4890 83
all 4891
imp 4892 83
imp 107 4893
imp 4194 4894
all 4895
= 3543 111
imp 4897 83
all 4898
imp 4899 83
+ 2713 1
= 4901 147
imp 4902 83
all 4903
imp 4904 83
imp 107 4905
imp 4900 4906
all 4907
all 4908
spec 156 5 889
spec 4909 5 4910
spec 4896 51 4911
spec 4889 1 4912
spec 91 5 889
mp 4883 4913 4914
mp 219 4915 889
mp 4850 4879 4916
intro 4917
gen 4918
gen 4919
mp 556 4844 4920
intro 4921
= 4775 126
imp 4923 83
imp 437 4924
imp 4925 83
imp 4926 83
all 4927
imp 4928 83
imp 270 4929
imp 4930 83
imp 2300 4931
imp 4932 83
imp 4933 83
all 4934
imp 990 83
imp 249 4936
imp 4937 83
imp 4938 83
all 4939
imp 4940 83
imp 295 4941
imp 4942 83
imp 456 4943
imp 4944 83
imp 4945 83
all 4946
imp 4947 83
spec 464 17 889
spec 4948 5 4949
= 410 2260
imp 4951 83
all 4952
imp 4953 83
imp 4954 83
all 4955
imp 4956 83
spec 4955 1 889
+ 111 2657
= 3445 4959
spec 540 0 889
= 393 1
+ 147 17
= 4963 1
+ 126 4493
= 1 4965
= 4965 1
= 4965 127
refl 4959
law 4969
subst 4968 2657 0 4527 4970
subst 4967 3393 111 3395 4971
subst 4966 4959 111 4972 4970
= 146 471
imp 4974 83
imp 506 4975
imp 4976 83
imp 4977 83
all 4978
imp 4979 83
imp 2324 4980
imp 4981 83
imp 2625 4982
imp 4983 83
imp 2319 949
= 2325 471
imp 4986 83
all 4987
imp 4988 83
imp 4989 83
imp 437 4990
imp 4991 83
imp 2324 4992
imp 4993 83
imp 4985 4994
imp 4995 83
imp 4996 4923
imp 4984 4997
imp 692 289
= 4901 728
imp 5000 83
imp 2455 5001
imp 5002 83
imp 5003 83
all 5004
imp 5005 83
imp 698 5006
imp 5007 83
imp 4999 5008
imp 5009 83
imp 692 977
= 716 728
imp 5012 83
all 5013
imp 5014 83
imp 5015 83
imp 506 5016
imp 5017 83
imp 698 5018
imp 5019 83
imp 5011 5020
imp 5021 83
imp 5022 508
imp 5010 5023
all 5024
= 439 2147
imp 5026 83
imp 437 5027
imp 5028 83
imp 5029 83
all 5030
imp 5031 83
imp 270 5032
imp 5033 83
imp 433 5034
imp 5035 83
= 1 728
imp 264 5037
= 272 2147
imp 5039 83
all 5040
imp 5041 83
imp 5042 83
imp 249 5043
imp 5044 83
imp 270 5045
imp 5046 83
imp 5038 5047
imp 5048 83
= 250 728
imp 5049 5050
imp 5036 5051
all 5052
all 5053
spec 536 111 889
spec 5054 17 5055
spec 5025 1 5056
spec 4998 5 5057
mp 4933 5058 889
mp 764 5059 889
subst 4964 111 4959 4973 5060
+ 1569 5
= 1 4963
= 4963 42
refl 300
law 5065
subst 5064 70 1569 4513 5066
subst 5063 300 5062 5067 5066
+ 5 1569
spec 1464 1569 1465
= 393 25
refl 3445
law 5072
subst 5071 70 1569 4513 5073
subst 4962 5069 5062 5070 5074
subst 4962 5062 300 5068 5075
subst 4962 300 4959 5061 5076
mp 4960 4961 5077
intro 5078
mp 542 4958 5079
intro 5080
mp 4957 889 5081
intro 5082
gen 5083
mp 4935 4950 5084
intro 5085
dne 5086
intro 5087
gen 5088
gen 5089
gen 5090
mp 549 4922 5091
intro 5092
imp 2319 264
+ 497 1
= 5095 471
imp 5096 83
imp 506 5097
imp 5098 83
imp 5099 83
all 5100
imp 5101 83
imp 2324 5102
imp 5103 83
imp 5094 5104
imp 5105 83
imp 4996 443
imp 5106 5107
imp 2324 5108
imp 5022 511
imp 5010 5110
imp 698 5111
all 5112
imp 5050 83
imp 249 5114
imp 5115 83
imp 5049 5116
imp 5036 5117
imp 270 5118
all 5119
all 5120
spec 530 111 889
spec 5121 17 5122
spec 5113 5 5123
spec 5109 1 5124
mp 270 5125 2932
mp 450 5126 889
mp 283 5127 889
mp 251 889 889
intro 5129
intro 5130
mp 253 5128 5131
intro 5132
dne 5133
mp 251 889 5134
intro 5135
+ 438 5
= 5137 1
spec 3 1 889
= 5137 13
= 438 1
= 438 1569
refl 69
law 5143
subst 5142 17 0 889 5144
subst 5141 675 0 3397 5145
refl 250
law 5147
subst 5140 69 0 5146 5148
subst 5138 2 1 5139 5149
subst 5138 1 111 2943 5150
mp 251 889 5151
intro 5152
mp 2684 5136 5153
intro 5154
dne 5155
intro 5156
intro 5157
gen 5158
gen 5159
gen 5160
gen 5161
mp 537 5093 5162
intro 5163
mp 447 889 889
intro 5165
intro 5166
mp 449 889 5167
intro 5168
dne 5169
mp 270 5170 889
= 5137 126
imp 5172 83
imp 2048 5173
imp 5174 83
* 471 126
+ 5176 1
= 5177 728
imp 5178 83
imp 2455 5179
imp 5180 83
= 5 17
imp 5182 83
imp 4317 5183
+ 497 5
= 5185 471
imp 5186 83
imp 702 5187
imp 5188 83
+ 5176 17
= 5190 728
imp 5191 83
imp 2979 5192
imp 5193 83
imp 2723 2775
imp 5194 5195
= 470 2147
imp 5197 83
all 5198
imp 5199 83
* 728 471
+ 5201 111
= 5202 2147
imp 5203 83
imp 5200 5204
imp 5205 83
= 471 5
imp 5207 4318
imp 5208 83
imp 2746 5209
imp 5206 5210
all 5211
* 2147 728
+ 5213 17
= 5214 2468
imp 5215 83
imp 2757 5216
imp 5217 83
= 728 5
imp 5219 514
imp 5220 83
imp 2772 5221
imp 5218 5222
all 5223
all 5224
spec 2804 111 2821
spec 5225 5 5226
spec 5212 1 5227
spec 5196 17 5228
mp 5189 5229 889
mp 2696 5230 889
mp 5182 889 889
intro 5232
intro 5233
mp 5184 5231 5234
intro 5235
dne 5236
subst 5181 5 17 5237 889
intro 5238
mp 2696 5239 2837
mp 502 889 5240
intro 5241
gen 5242
mp 2689 889 5243
intro 5244
dne 5245
intro 5246
mp 2690 5247 2851
intro 5248
mp 2048 5249 2859
intro 5250
mp 2324 2872 889
mp 2693 5251 5252
intro 5253
mp 440 889 889
intro 5255
intro 5256
mp 442 889 5257
intro 5258
dne 5259
mp 440 5254 5260
intro 5261
mp 437 889 889
intro 5263
intro 5264
mp 442 889 5265
intro 5266
dne 5267
mp 437 5262 5268
intro 5269
mp 443 5270 889
mp 5175 889 5271
intro 5272
gen 5273
mp 445 5171 5274
intro 5275
dne 5276
intro 5277
intro 5278
intro 5279
gen 5280
gen 5281
gen 5282
gen 5283
mp 531 5164 5284
intro 5285
= 471 192
imp 5287 83
all 5288
spec 220 126 889
spec 2184 126 2189
mp 2174 5291 2199
intro 2835
intro 5293
mp 501 889 5294
intro 5295
dne 5296
mp 496 5292 5297
mp 698 5290 5298
= 126 17
imp 512 83
imp 5300 5301
imp 5302 83
= 470 6
imp 5304 83
all 5305
imp 5306 83
* 192 126
+ 5308 111
= 5309 728
imp 5310 83
imp 5307 5311
imp 5312 83
* 192 17
+ 5314 5
= 5315 728
imp 5316 83
imp 172 5317
imp 5318 83
= 112 471
imp 5320 83
all 5321
imp 5322 83
= 3555 5
imp 5324 83
all 5325
imp 5326 83
= 8 728
imp 5328 83
all 5329
imp 5330 83
imp 5331 2747
imp 5327 5332
spec 213 126 889
spec 5333 17 5334
= 492 167
imp 5336 83
all 5337
imp 5338 83
* 6 111
+ 5340 17
= 5341 2147
+ 58 126
= 5343 2147
= 8 126
imp 5345 83
all 5346
imp 5347 83
imp 5344 5348
imp 5342 5349
imp 5339 5350
= 470 227
imp 5352 83
all 5353
imp 5354 83
* 167 5
+ 5356 111
= 5357 2468
* 167 1
+ 5359 471
= 5360 2468
imp 5361 203
imp 5358 5362
imp 5355 5363
all 5364
= 2708 469
imp 5366 83
all 5367
imp 5368 83
* 227 5
+ 5370 126
= 5371 2780
+ 232 17
= 5373 2780
imp 5374 203
imp 5372 5375
imp 5369 5376
all 5377
all 5378
= 478 2805
= 481 2805
imp 5381 203
imp 5380 5382
imp 476 5383
all 5384
all 5385
all 5386
v n11
= 478 5388
= 481 5388
imp 5390 203
imp 5389 5391
imp 476 5392
all 5393
all 5394
all 5395
all 5396
spec 490 728 889
spec 5397 1 5398
spec 5387 5 5399
spec 5379 111 5400
spec 5365 17 5401
spec 5351 126 5402
mp 172 5403 889
mp 5316 5404 889
mp 5310 5405 889
mp 4900 5335 5406
= 2708 167
imp 5408 83
all 5409
imp 5410 83
* 6 471
+ 5412 126
= 5413 2147
+ 58 17
= 5415 2147
imp 5416 5331
imp 5414 5417
imp 5411 5418
= 2731 227
imp 5420 83
all 5421
imp 5422 83
+ 5356 471
= 5424 2468
+ 5359 111
= 5426 2468
imp 5427 203
imp 5425 5428
imp 5423 5429
all 5430
s 2147
+ 5432 1
= 5433 469
imp 5434 83
all 5435
imp 5436 83
+ 5370 728
= 5438 2780
imp 5439 5375
imp 5437 5440
all 5441
all 5442
spec 5387 111 5399
spec 5443 5 5444
spec 5431 126 5445
spec 5419 17 5446
mp 5307 5447 889
mp 5310 5448 889
mp 5316 5449 889
mp 5323 5407 5450
mp 5300 889 5451
+ 5308 5
= 5309 5453
= 3893 42
imp 5455 5300
= 3544 13
imp 5457 5207
all 5458
spec 46 111 889
spec 5459 5 5460
spec 5456 5308 5461
= 5413 1
= 2147 1
= 5341 5415
refl 126
law 5466
subst 977 126 17 5451 5467
refl 5315
law 5469
subst 5465 17 126 5468 5470
= 1 5341
subst 5472 5315 728 889 5470
subst 5464 5315 5453 5471 5473
subst 5463 728 5453 5474 889
mp 5454 5462 5475
mp 512 5452 5476
intro 5477
intro 5478
mp 5316 889 889
intro 5480
intro 5481
mp 5318 889 5482
intro 5483
dne 5484
mp 5316 5479 5485
intro 5486
mp 172 889 889
intro 5488
intro 5489
mp 5318 889 5490
intro 5491
dne 5492
mp 172 5487 5493
intro 5494
+ 4510 17
= 5496 2147
imp 5497 83
imp 1627 5498
imp 5499 83
subst 5500 471 192 889 889
mp 5319 5495 5501
intro 5502
mp 5310 889 889
intro 5504
intro 5505
mp 5312 889 5506
intro 5507
dne 5508
mp 5310 5503 5509
intro 5510
mp 5307 889 889
intro 5512
intro 5513
mp 5312 889 5514
intro 5515
dne 5516
mp 5307 5511 5517
intro 5518
= 2708 5
imp 5520 83
all 5521
imp 5522 83
+ 4584 126
= 5524 2147
imp 5525 83
imp 5523 5526
imp 5527 83
subst 5528 471 192 889 889
mp 5313 5519 5529
mp 5303 889 5530
intro 5531
gen 5532
mp 5289 5299 5533
intro 5534
dne 5535
intro 5536
intro 5537
gen 5538
gen 5539
gen 5540
gen 5541
gen 5542
gen 5543
mp 524 5286 5544
intro 5545
* 472 17
+ 5547 126
s 5548
+ 5549 1
= 5550 5548
imp 5551 83
all 5552
imp 5553 83
spec 180 478 889
* 472 5
+ 5556 111
+ 5557 1
= 5558 5548
imp 5559 83
all 5560
imp 5561 83
= 5550 5557
imp 5563 83
all 5564
imp 5565 83
* 2730 111
+ 5567 471
s 5568
+ 5569 1
* 2730 17
+ 5571 126
= 5570 5572
imp 5573 83
all 5574
imp 5575 83
+ 5572 1
= 5577 5
imp 5578 83
all 5579
imp 5580 83
= 5570 5
imp 5582 83
all 5583
imp 5584 83
imp 5581 5585
imp 5576 5586
* 5432 126
+ 5588 728
s 5589
+ 5590 1
= 5591 17
imp 5592 83
all 5593
imp 5594 83
= 5591 5
imp 5596 83
all 5597
imp 5598 83
imp 107 5599
imp 5595 5600
all 5601
s 478
spec 124 5603 889
spec 5602 481 5604
spec 5587 478 5605
+ 5547 472
+ 5607 1
= 5608 5557
imp 5609 83
all 5610
imp 5611 83
= 5550 5607
imp 5613 83
all 5614
imp 5615 83
+ 5567 2730
= 5570 5617
imp 5618 83
all 5619
imp 5620 83
+ 5617 1
= 5622 5
imp 5623 83
all 5624
imp 5625 83
imp 5626 5585
imp 5621 5627
+ 477 469
spec 5602 5629 5604
spec 5628 481 5630
+ 5547 469
+ 5632 1
= 5633 5607
imp 5634 83
all 5635
imp 5636 83
= 5550 5632
imp 5638 83
all 5639
imp 5640 83
+ 5567 472
= 5570 5642
imp 5643 83
all 5644
imp 5645 83
+ 5642 1
= 5647 5
imp 5648 83
all 5649
imp 5650 83
imp 5651 5585
imp 5646 5652
+ 477 227
spec 5602 5654 5604
spec 5653 5629 5655
= 5603 5654
= 5549 1
imp 5658 5585
spec 109 5603 889
spec 5659 5654 5660
= 1 5632
addS 477 111
law 5663
refl 5654
law 5665
subst 5662 5654 5603 5664 5666
mp 5657 5661 5667
mp 5641 5656 5668
+ 5547 1
= 5670 5547
imp 5671 83
all 5672
imp 5673 83
+ 5567 1
= 5675 5567
imp 5676 83
all 5677
imp 5678 83
+ 5567 5
= 5647 5680
imp 5681 83
all 5682
imp 5683 83
imp 5523 5684
imp 5679 5685
+ 5588 1
= 5687 5588
imp 5688 83
all 5689
imp 5690 83
+ 5588 17
+ 5692 1
+ 5588 5
= 5693 5694
imp 5695 83
all 5696
imp 5697 83
imp 107 5698
imp 5691 5699
all 5700
s 2468
* 5702 471
+ 5703 1
= 5704 111
imp 5705 83
all 5706
imp 5707 83
+ 5703 17
+ 5709 1
= 5710 134
imp 5711 83
all 5712
imp 5713 83
imp 107 5714
imp 5708 5715
all 5716
all 5717
spec 143 477 889
spec 5718 477 5719
spec 5701 227 5720
spec 5686 469 5721
spec 91 477 889
mp 5674 5722 5723
mp 476 5724 889
mp 5637 5669 5725
mp 5616 5631 5726
+ 5556 1
= 5728 5557
imp 5729 83
all 5730
imp 5731 83
= 5608 5556
imp 5733 83
all 5734
imp 5735 83
= 5622 5571
imp 5737 83
all 5738
imp 5739 83
+ 5571 1
= 5741 5
imp 5742 83
all 5743
imp 5744 83
imp 5745 5626
imp 5740 5746
+ 5588 5432
+ 5748 1
= 5749 17
imp 5750 83
all 5751
imp 5752 83
= 5749 5
imp 5754 83
all 5755
imp 5756 83
imp 107 5757
imp 5753 5758
all 5759
spec 124 5629 889
spec 5760 480 5761
spec 5747 481 5762
* 472 167
+ 5764 1
= 5765 5556
imp 5766 83
all 5767
imp 5768 83
= 5608 5764
imp 5770 83
all 5771
imp 5772 83
* 2730 227
= 5622 5774
imp 5775 83
all 5776
imp 5777 83
+ 5774 1
= 5779 5
imp 5780 83
all 5781
imp 5782 83
imp 5783 5626
imp 5778 5784
* 469 6
spec 5760 5786 5761
spec 5785 480 5787
= 5629 5786
= 5607 1
imp 5790 5626
spec 109 5629 889
spec 5791 5786 5792
= 1 5764
mulS 469 5
law 5795
refl 5786
law 5797
subst 5794 5786 5629 5796 5798
mp 5789 5793 5799
mp 5773 5788 5800
= 2708 472
imp 5802 83
all 5803
imp 5804 83
= 2731 2730
imp 5806 83
all 5807
imp 5808 83
* 2730 5
= 5779 5810
imp 5811 83
all 5812
imp 5813 83
imp 1627 5814
imp 5809 5815
= 5433 5432
imp 5817 83
all 5818
imp 5819 83
* 5432 17
+ 5821 1
* 5432 5
= 5822 5823
imp 5824 83
all 5825
imp 5826 83
imp 107 5827
imp 5820 5828
all 5829
+ 5702 1
= 5831 111
imp 5832 83
all 5833
imp 5834 83
* 5702 17
+ 5836 1
= 5837 147
imp 5838 83
all 5839
imp 5840 83
imp 107 5841
imp 5835 5842
all 5843
all 5844
spec 156 469 889
spec 5845 469 5846
spec 5830 6 5847
spec 5816 1 5848
spec 91 469 889
mp 5805 5849 5850
mp 185 5851 889
mp 5769 5801 5852
mp 5736 5763 5853
= 481 481
spec 5730 17 889
refl 481
law 5857
mp 5855 5856 5858
intro 5859
mp 5732 5854 5860
mp 5612 5727 5861
mp 5566 5606 5862
= 481 478
= 5557 1
imp 5865 5581
spec 109 481 889
spec 5866 478 5867
= 1 5548
refl 478
law 5870
subst 5869 478 471 889 5871
subst 5865 471 478 5872 889
mp 5864 5868 5873
mp 5562 5863 5874
mp 5554 5555 5875
intro 5876
mp 185 5877 1661
intro 5878
dne 5879
intro 5880
intro 5881
intro 5882
gen 5883
gen 5884
gen 5885
gen 5886
gen 5887
gen 5888
mp 491 5546 5889
intro 5890
imp 322 83
spec 209 1 889
spec 208 5 5893
imp 4101 3946
spec 205 5 889
spec 5895 1 5896
mp 199 5897 889
mp 203 5894 5898
spec 4870 1 4871
subst 322 1 5 889 1040
mp 103 5900 5901
mp 107 889 5902
intro 5903
mp 5892 5899 5904
intro 5905
gen 5906
gen 5907
mp 468 5891 5908
intro 5909
= 250 126
imp 5911 83
imp 249 5912
imp 5913 83
imp 5914 83
all 5915
imp 5916 83
imp 5917 83
all 5918
imp 5919 83
imp 219 5920
spec 262 5 889
spec 5921 1 5922
mp 219 5923 4817
imp 4935 83
imp 511 83
all 5926
imp 5927 83
imp 2324 5928
imp 5929 83
imp 2320 5930
imp 5931 83
imp 5932 83
all 5933
imp 5934 83
spec 5933 5 889
imp 443 5106
imp 511 5010
all 5938
imp 5116 5036
all 5940
all 5941
spec 454 111 889
spec 5942 17 5943
spec 5939 5 5944
spec 5937 1 5945
mp 254 5946 889
mp 450 5936 5947
intro 5948
mp 5935 889 5949
intro 5950
gen 5951
mp 256 889 5952
intro 5953
dne 5954
mp 5925 889 5955
intro 5956
gen 5957
mp 259 5924 5958
intro 5959
dne 5960
mp 463 889 5961
intro 5962
imp 190 2598
+ 2653 1
= 5965 17
imp 5966 83
imp 299 5967
imp 5968 83
imp 5969 83
all 5970
imp 5971 83
imp 219 5972
imp 5973 83
imp 5964 5974
imp 5975 83
spec 461 0 889
mp 5964 889 2650
spec 1865 1 1866
mp 219 5979 889
mp 1863 5980 4325
intro 5981
dne 5982
intro 5983
mp 5973 5978 5984
intro 5985
mp 5976 5977 5986
intro 5987
mp 463 889 5988
intro 5989
mp 191 5963 5990
intro 5991
dne 5992
gen 5993
gen 5994
mp 465 5910 5995
intro 5996
spec 1865 17 1866
= 215 167
imp 5999 83
all 6000
imp 6001 83
imp 185 219
imp 6002 6003
spec 2187 192 2188
spec 6004 17 6005
spec 2195 1 2196
mp 96 6007 4812
mp 225 6006 6008
mp 249 889 889
intro 6010
intro 6011
mp 253 889 6012
intro 6013
dne 6014
mp 249 6009 6015
mp 270 5998 6016
refl 17
law 6018
subst 265 17 0 889 6019
mp 2925 6017 6020
intro 6021
dne 6022
intro 6023
mp 433 889 6024
spec 444 1 889
mp 254 6026 889
intro 6027
intro 6028
mp 447 6025 6029
intro 6030
intro 6031
gen 6032
gen 6033
gen 6034
gen 6035
mp 455 5997 6036
intro 6037
= 643 4009
imp 6039 83
all 6040
imp 6041 83
imp 6042 83
all 6043
imp 6044 83
= 2082 3006
imp 6046 83
all 6047
imp 6048 83
imp 6049 83
all 6050
imp 6051 83
spec 6050 1 889
= 412 410
spec 6040 5 889
+ 126 2713
= 1 6056
refl 410
law 6058
subst 6057 410 412 889 6059
mp 6054 6055 6060
intro 6061
mp 6042 6053 6062
intro 6063
mp 6052 889 6064
intro 6065
gen 6066
mp 415 889 6067
intro 6068
dne 6069
mp 6045 889 6070
intro 6071
gen 6072
mp 418 889 6073
intro 6074
dne 6075
intro 6076
gen 6077
gen 6078
gen 6079
mp 432 6038 6080
intro 6081
= 411 111
imp 6083 83
all 6084
imp 6085 83
+ 111 145
= 411 6087
imp 6088 83
all 6089
imp 6090 83
= 411 145
imp 6092 83
all 6093
imp 6094 83
= 565 4199
imp 6096 83
all 6097
imp 6098 83
= 565 126
imp 6100 83
all 6101
imp 6102 83
imp 6099 6103
imp 4243 6104
= 731 18
imp 6106 83
all 6107
imp 6108 83
= 731 17
imp 6110 83
all 6111
imp 6112 83
imp 6109 6113
imp 4284 6114
all 6115
spec 391 111 889
spec 6116 17 6117
spec 6105 147 6118
= 147 147
spec 6093 5 889
refl 147
law 6122
mp 6120 6121 6123
intro 6124
mp 6095 6119 6125
= 271 393
spec 6089 1 889
= 409 1
= 1 6087
refl 393
law 6131
subst 6130 393 394 889 6132
+ 0 409
= 1 6134
= 6134 1
+ 0 4510
spec 3 4510 889
= 6134 2
* 1 126
= 411 6140
spec 66 111 889
spec 6141 1 6142
refl 394
law 6144
subst 6139 271 4510 6143 6145
subst 6136 6137 4510 6138 6146
subst 6135 394 4510 6147 6145
subst 6129 4510 394 6148 6143
subst 6129 394 393 6133 6149
mp 6127 6128 6150
intro 6151
mp 6091 6126 6152
mp 6086 889 6153
intro 6154
gen 6155
mp 397 889 6156
intro 6157
dne 6158
mp 374 889 6159
intro 6160
gen 6161
mp 400 889 6162
intro 6163
dne 6164
intro 6165
gen 6166
gen 6167
mp 408 6082 6168
intro 6169
= 271 4038
imp 6171 83
all 6172
imp 6173 83
= 411 17
imp 6175 83
all 6176
imp 6177 83
= 411 18
imp 6179 83
all 6180
imp 6181 83
imp 6182 2569
imp 6178 6183
= 565 17
imp 6185 83
all 6186
imp 6187 83
= 565 18
imp 6189 83
all 6190
imp 6191 83
imp 6192 4243
imp 6188 6193
all 6194
spec 386 17 889
spec 6195 1 6196
spec 6184 5 6197
mp 382 6198 889
spec 1464 1 1465
subst 2569 8 13 6200 889
mp 6174 6199 6201
intro 6202
intro 6203
gen 6204
gen 6205
gen 6206
mp 392 6170 6207
intro 6208
= 411 596
imp 6210 83
all 6211
= 565 111
imp 6213 83
all 6214
imp 6215 83
+ 4412 1
= 6217 126
imp 6218 83
all 6219
imp 6220 83
spec 86 126 889
subst 4284 0 17 6020 6222
intro 6223
= 112 0
imp 6225 83
all 6226
imp 6227 83
spec 369 17 889
+ 0 126
= 4142 6230
imp 6231 83
all 6232
imp 6233 83
+ 0 5
= 4617 6235
imp 6236 83
all 6237
imp 6238 83
= 127 0
imp 6240 83
all 6241
imp 6242 83
imp 6239 6243
+ 4212 1
= 6245 18
imp 6246 83
all 6247
imp 6248 83
imp 6249 4797
all 6250
spec 165 17 889
spec 6251 0 6252
spec 6244 111 6253
= 6217 6230
imp 6255 83
all 6256
imp 6257 83
= 4142 4412
imp 6259 83
all 6260
imp 6261 83
+ 471 126
= 4156 6263
imp 6264 83
all 6265
imp 6266 83
+ 6263 1
= 6268 5
imp 6269 83
all 6270
imp 6271 83
imp 6272 4168
imp 6267 6273
+ 0 111
spec 4183 596 4184
spec 6274 6275 6276
= 564 596
= 4141 1
imp 6279 4168
spec 109 564 889
spec 6280 596 6281
= 1 4412
spec 3894 17 3895
refl 596
law 6285
subst 6283 596 564 6284 6286
mp 6278 6282 6287
mp 6262 6277 6288
= 127 6230
imp 6290 83
all 6291
imp 6292 83
= 6268 471
imp 6294 83
all 6295
imp 6296 83
imp 4198 6272
imp 6297 6298
+ 728 471
+ 6300 1
= 6301 17
imp 6302 83
all 6303
imp 6304 83
= 6301 5
imp 6306 83
all 6307
imp 6308 83
imp 107 6309
imp 6305 6310
all 6311
spec 124 596 889
spec 6312 111 6313
spec 6299 6275 6314
mp 6221 6315 889
= 111 6275
imp 2724 4198
spec 109 111 889
spec 6318 6275 6319
= 1 6230
spec 3 111 889
refl 6275
law 6323
subst 6321 6275 111 6322 6324
mp 6317 6320 6325
mp 6293 6316 6326
mp 6258 6289 6327
mp 6234 6254 6328
mp 6228 6229 6329
mp 264 6224 6330
intro 6331
= 2719 126
imp 6333 83
all 6334
imp 6335 83
= 6217 562
imp 6337 83
all 6338
imp 6339 83
= 6268 4568
imp 6341 83
all 6342
imp 6343 83
+ 4568 1
= 6345 5
imp 6346 83
all 6347
imp 6348 83
imp 6349 6272
imp 6344 6350
spec 6312 411 6313
spec 6351 111 6352
= 596 411
= 4412 1
imp 6355 6272
spec 109 596 889
spec 6356 411 6357
= 1 562
refl 411
law 6360
subst 6359 411 596 889 6361
mp 6354 6358 6362
mp 6340 6353 6363
= 4901 126
imp 6365 83
all 6366
imp 6367 83
= 2719 2713
imp 6369 83
all 6370
imp 6371 83
= 6345 2736
imp 6373 83
all 6374
imp 6375 83
+ 2736 1
= 6377 5
imp 6378 83
all 6379
imp 6380 83
imp 6381 6349
imp 6376 6382
+ 3501 1
= 6384 17
imp 6385 83
all 6386
imp 6387 83
= 6384 5
imp 6389 83
all 6390
imp 6391 83
imp 107 6392
imp 6388 6393
all 6394
spec 124 411 889
spec 6395 409 6396
spec 6383 111 6397
= 3555 728
imp 6399 83
all 6400
imp 6401 83
= 6345 729
imp 6403 83
all 6404
imp 6405 83
imp 107 6406
imp 6402 6407
= 3803 2147
imp 6409 83
all 6410
imp 6411 83
+ 3509 1
= 6413 2469
imp 6414 83
all 6415
imp 6416 83
imp 107 6417
imp 6412 6418
all 6419
= 3858 111
imp 6421 83
all 6422
imp 6423 83
+ 3506 1
= 6425 147
imp 6426 83
all 6427
imp 6428 83
imp 107 6429
imp 6424 6430
all 6431
all 6432
spec 156 126 889
spec 6433 126 6434
spec 6420 1 6435
spec 6408 5 6436
spec 91 126 889
mp 4209 6437 6438
mp 203 6439 5898
mp 6372 6398 6440
= 409 111
= 2713 1
imp 6443 6381
spec 109 409 889
spec 6444 111 6445
mp 6442 6446 889
mp 6368 6441 6447
mp 6336 6364 6448
mp 6221 6332 6449
mp 6216 889 6450
intro 6451
= 731 126
imp 6453 83
all 6454
imp 6455 83
spec 6454 1 889
= 4009 4412
+ 1 729
= 6459 3893
= 729 126
imp 6460 6461
+ 1 3509
= 6463 13
= 3509 5
imp 6464 6465
all 6466
spec 46 565 889
spec 6467 111 6468
spec 6462 126 6469
= 730 1
+ 2713 565
+ 2736 729
= 6473 1
* 471 25
* 728 134
= 6476 1
= 6476 731
refl 6475
law 6479
subst 6478 25 5 889 6480
subst 6477 562 4412 889 6481
= 1 6476
* 728 112
+ 2736 731
= 6484 6485
* 2147 8
+ 2469 2471
= 6487 6488
all 6489
spec 74 471 889
spec 6490 17 6491
spec 6486 1 6492
subst 6483 6475 6472 6493 6480
subst 6474 6475 4412 6482 6494
= 730 6459
= 1 2736
refl 2713
law 6498
subst 6497 2713 126 889 6499
refl 4009
law 6501
subst 6496 126 2713 6500 6502
subst 6471 6472 4412 6495 6503
mp 6458 6470 6504
mp 6213 6457 6505
intro 6506
mp 6456 889 6507
intro 6508
gen 6509
mp 106 889 6510
intro 6511
dne 6512
mp 6216 889 6513
intro 6514
mp 199 6452 6515
intro 6516
dne 6517
mp 6216 889 6518
intro 6519
gen 6520
mp 6212 889 6521
intro 6522
dne 6523
mp 6178 889 6524
intro 6525
gen 6526
mp 373 889 6527
intro 6528
dne 6529
intro 6530
intro 6531
gen 6532
gen 6533
gen 6534
mp 387 6209 6535
intro 6536
spec 213 1 889
spec 212 0 6538
mp 368 6539 889
mp 96 6540 4812
intro 6541
gen 6542
mp 370 6537 6543
intro 6544
spec 1796 1 889
subst 290 5 350 889 1242
subst 1085 350 5 6547 1137
mp 355 6546 6548
intro 6549
mp 1798 889 6550
intro 6551
gen 6552
mp 353 889 6553
intro 6554
dne 6555
intro 6556
mp 359 889 6557
spec 1237 1 889
subst 1741 332 5 889 1135
subst 513 332 350 1137 6560
mp 351 6559 6561
intro 6562
mp 1239 889 6563
intro 6564
gen 6565
mp 357 889 6566
intro 6567
dne 6568
intro 6569
mp 360 6558 6570
intro 6571
gen 6572
mp 364 6545 6573
intro 6574
= 8 51
imp 6576 83
all 6577
imp 6578 83
spec 212 51 6538
spec 318 1 889
spec 317 51 6581
mp 341 889 889
intro 6583
intro 6584
mp 343 889 6585
intro 6586
dne 6587
spec 225 51 889
mp 327 6588 6589
mp 331 889 889
intro 6591
intro 6592
mp 339 6590 6593
intro 6594
dne 6595
mp 331 6582 6596
mp 6579 6580 6597
mp 219 6598 4817
intro 6599
intro 6600
gen 6601
gen 6602
mp 349 6575 6603
intro 6604
+ 1467 1
= 6606 1068
imp 6607 83
all 6608
imp 6609 83
= 4617 18
imp 6611 83
all 6612
imp 6613 83
imp 6614 4131
all 6615
spec 165 5 889
spec 6616 1 6617
spec 163 51 6618
= 168 1068
imp 6620 83
all 6621
imp 6622 83
= 6606 167
imp 6624 83
all 6625
imp 6626 83
+ 111 51
+ 6628 1
= 6629 227
imp 6630 83
all 6631
imp 6632 83
= 6629 5
imp 6634 83
all 6635
imp 6636 83
imp 1627 6637
imp 6633 6638
+ 126 51
+ 6640 1
= 6641 17
imp 6642 83
all 6643
imp 6644 83
= 6641 5
imp 6646 83
all 6647
imp 6648 83
imp 107 6649
imp 6645 6650
all 6651
spec 124 1068 889
spec 6652 6 6653
spec 6639 1066 6654
= 1068 6
imp 1469 6637
spec 109 1068 889
spec 6657 6 6658
= 1 167
refl 6
law 6661
subst 6660 6 1108 1486 6662
subst 1469 1108 6 6663 1466
mp 6656 6659 6664
mp 6627 6655 6665
= 7 1068
imp 6667 83
all 6668
imp 6669 83
imp 185 1627
imp 5339 6671
spec 3986 192 3987
spec 6672 1066 6673
mp 172 6674 889
= 192 1066
= 6 1
imp 6677 185
spec 109 192 889
spec 6678 1066 6679
= 1 1068
refl 1066
law 6682
subst 6681 1066 215 1072 6683
= 1068 1
s 2663
= 1471 192
add0 1
law 6688
refl 6686
law 6690
subst 6687 2663 1 6689 6691
addS 1 0
law 6693
subst 6685 6686 192 6692 6694
subst 6681 1066 192 6695 6683
subst 6677 1066 215 1072 6696
subst 6677 215 1066 6684 6697
mp 6676 6680 6698
mp 6670 6675 6699
mp 6623 6666 6700
mp 6610 6619 6701
intro 6702
gen 6703
gen 6704
mp 319 6605 6705
intro 6706
imp 283 83
all 6708
imp 6709 83
imp 4996 83
all 6711
imp 6712 83
spec 6711 1 889
imp 443 4996
imp 511 5022
all 6716
imp 5116 5049
all 6718
all 6719
spec 287 111 889
spec 6720 17 6721
spec 6717 5 6722
spec 6715 1 6723
mp 254 6724 889
mp 283 6714 6725
intro 6726
mp 6713 889 6727
intro 6728
gen 6729
mp 256 889 6730
intro 6731
dne 6732
mp 6710 889 6733
intro 6734
gen 6735
mp 259 5924 6736
intro 6737
dne 6738
mp 314 889 6739
intro 6740
= 5 5
imp 190 6742
+ 59 17
= 6744 17
imp 6745 83
all 6746
imp 6747 83
imp 6748 83
imp 185 6749
imp 6750 83
imp 219 6751
imp 6752 83
imp 6743 6753
imp 6754 83
spec 312 5 889
intro 1242
mp 6743 889 6757
mp 6752 6758 5984
intro 6759
mp 6755 6756 6760
intro 6761
mp 314 889 6762
intro 6763
mp 191 6741 6764
intro 6765
dne 6766
gen 6767
gen 6768
mp 316 6707 6769
intro 6770
mp 266 889 6024
mp 249 889 6015
spec 274 5 889
mp 253 889 5131
intro 6775
dne 6776
mp 251 6774 6777
intro 6778
mp 276 6773 6779
intro 6780
intro 6781
mp 280 6772 6782
intro 6783
intro 6784
gen 6785
gen 6786
gen 6787
gen 6788
mp 288 6771 6789
intro 6790
spec 220 1 889
mp 219 6792 889
imp 4929 83
all 6794
imp 6795 83
imp 4941 83
all 6797
imp 6798 83
subst 290 5 192 889 1242
= 7 167
imp 6801 83
all 6802
imp 6803 83
+ 5359 5
= 6805 126
imp 6806 83
all 6807
imp 6808 83
imp 6809 83
imp 6804 6810
imp 6811 83
imp 6812 83
all 6813
spec 244 1 889
spec 243 17 6815
= 7 469
imp 6817 83
all 6818
imp 6819 83
+ 5370 1
= 6821 471
imp 6822 83
imp 6820 6823
imp 6824 83
imp 6825 83
all 6826
imp 6827 83
imp 6828 83
all 6829
imp 6830 83
= 7 472
imp 6832 83
all 6833
imp 6834 83
+ 477 1
= 6836 728
imp 6837 83
imp 6835 6838
imp 6839 83
imp 6840 83
all 6841
imp 6842 83
imp 6843 83
all 6844
imp 6845 83
spec 6844 1 889
= 168 227
imp 6848 83
all 6849
imp 6850 83
imp 6851 6807
imp 6852 83
spec 6826 5 889
mp 6851 889 889
mp 6806 6855 889
intro 6856
mp 6853 6854 6857
intro 6858
mp 6828 6847 6859
intro 6860
mp 6846 889 6861
intro 6862
gen 6863
mp 6808 889 6864
intro 6865
dne 6866
intro 6867
mp 6809 889 889
intro 6869
intro 6870
mp 6811 889 6871
intro 6872
dne 6873
mp 6809 6868 6874
intro 6875
mp 6804 889 889
intro 6877
intro 6878
mp 6811 889 6879
intro 6880
dne 6881
mp 6804 6876 6882
intro 6883
mp 6812 6884 889
mp 6831 889 6885
intro 6886
gen 6887
mp 6814 6816 6888
intro 6889
dne 6890
subst 6799 192 5 6800 6891
mp 6796 889 6892
intro 6893
gen 6894
mp 195 6793 6895
intro 6896
dne 6897
intro 6898
gen 6899
gen 6900
mp 263 6791 6901
intro 6902
= 233 167
imp 6904 83
all 6905
imp 6906 83
imp 6907 83
imp 231 6908
imp 6909 83
imp 6910 83
all 6911
imp 6912 83
imp 243 6913
all 6914
= 6805 0
imp 6916 83
all 6917
imp 6918 83
imp 6919 83
imp 6804 6920
imp 6921 83
imp 6922 83
all 6923
imp 6924 83
ind 243
+ 58 0
= 6927 0
imp 6928 83
all 6929
imp 6930 83
imp 6931 83
imp 225 6932
imp 6933 83
spec 6923 0 889
spec 225 1 889
mp 225 889 6936
* 192 0
+ 6938 0
= 6939 0
spec 6929 0 889
* 6 0
+ 6942 0
= 6943 1
mul0 192
law 6945
add0 6938
law 6947
subst 6944 6938 0 6946 6948
mp 6940 6941 6949
intro 6950
mp 6931 6937 6951
intro 6952
mp 6934 6935 6953
intro 6954
mp 6925 6926 6955
+ 480 5
= 6957 227
imp 6958 83
all 6959
imp 6960 83
imp 6961 83
imp 6820 6962
imp 6963 83
imp 6964 83
all 6965
imp 6966 83
mp 237 889 889
intro 6968
intro 6969
mp 239 889 6970
intro 6971
dne 6972
* 472 1
+ 6974 5
= 6975 469
imp 6976 83
all 6977
imp 6978 83
imp 6979 83
imp 6835 6980
imp 6981 83
imp 6982 83
all 6983
imp 6984 83
= 6 227
imp 6986 83
s 167
+ 6988 1
= 6989 469
imp 6990 83
all 6991
imp 6992 83
+ 480 167
= 6994 227
imp 6995 83
all 6996
imp 6997 83
imp 6998 83
imp 6993 6999
imp 7000 83
spec 6983 6 889
= 168 469
imp 7003 83
all 7004
imp 7005 83
imp 1463 83
s 227
+ 7008 1
= 7009 5
imp 7010 83
all 7011
imp 7012 83
imp 7007 7013
imp 1627 7014
spec 209 6 889
spec 7015 227 7016
mp 7006 7017 889
mp 6987 7018 889
mp 6993 889 7019
+ 232 6
= 7021 167
spec 6996 1 889
+ 477 167
= 7024 1
s 233
+ 477 17
s 7027
= 7028 192
refl 7026
law 7030
subst 7029 233 17 889 7031
addS 232 5
law 7033
subst 7025 7026 167 7032 7034
mp 7022 7023 7035
intro 7036
mp 6998 7020 7037
intro 7038
mp 7001 7002 7039
intro 7040
mp 6985 889 7041
intro 7042
+ 480 0
= 7044 227
imp 7045 83
all 7046
imp 7047 83
imp 7048 83
imp 2178 7049
imp 7050 83
spec 6983 0 889
spec 225 111 889
mp 2178 889 7053
* 227 192
+ 7055 0
= 7056 167
spec 7046 192 889
+ 5786 0
= 7059 1
+ 232 227
= 5629 1
+ 64 1
+ 64 167
= 7063 7064
= 1 469
subst 6660 6 227 889 6662
refl 227
law 7068
subst 7066 227 6 7067 7069
+ 58 6
refl 7071
law 7072
subst 7065 6 227 7070 7073
subst 7062 7021 167 7035 7074
mulS 227 1
law 7076
add0 7055
law 7078
subst 7060 7055 7061 7077 7079
subst 7060 7061 167 7075 7080
mp 7057 7058 7081
intro 7082
mp 7048 7054 7083
intro 7084
mp 7051 7052 7085
intro 7086
mp 6985 889 7087
intro 7088
mp 6987 7043 7089
intro 7090
dne 7091
mp 6985 889 7092
intro 7093
gen 7094
mp 236 6973 7095
intro 7096
dne 7097
intro 7098
mp 231 889 889
intro 7100
intro 7101
mp 239 889 7102
intro 7103
dne 7104
mp 231 7099 7105
mp 6967 889 7106
intro 7107
gen 7108
mp 242 889 7109
intro 7110
dne 7111
intro 7112
gen 7113
mp 6915 6956 7114
gen 7115
mp 245 6903 7116
intro 7117
gen 6008
mp 226 7118 7119
intro 7120
spec 197 1 889
mp 191 7122 5982
intro 7123
gen 7124
mp 221 7121 7125
intro 7126
spec 3986 1 3987
spec 4040 5 7128
imp 514 1627
imp 120 7130
spec 209 5 889
spec 7131 1 7132
mp 107 7133 889
mp 186 7134 889
mp 185 7129 7135
mp 203 7136 889
mp 4065 4066 7137
intro 7138
dne 7139
intro 7140
intro 7141
gen 7142
gen 7143
mp 214 7127 7144
intro 7145
mp 191 7122 889
= 470 111
imp 7148 83
all 7149
imp 7150 83
spec 7149 1 889
+ 469 5
= 7153 1
= 1 132
refl 134
law 7156
subst 7155 134 17 889 7157
subst 265 17 134 7158 6019
= 7153 127
+ 51 3600
+ 111 192
+ 126 6
= 1 7163
= 7163 1
+ 111 215
+ 126 1108
= 7167 1
+ 51 112
+ 51 4199
= 7170 215
spec 3894 1 3895
refl 7169
law 7173
subst 7171 112 3600 7172 7174
+ 126 215
+ 51 127
= 7176 7177
+ 471 8
+ 5 3543
= 7179 7180
all 7181
spec 34 111 889
spec 7182 51 7183
spec 7178 1 7184
subst 7168 7169 7161 7175 7185
= 7163 127
refl 7162
law 7188
subst 7187 192 215 6697 7189
subst 7165 7166 7161 7186 7190
subst 7164 7162 7161 7191 7189
+ 51 111
+ 7193 1
+ 51 126
+ 7195 5
= 7196 1
+ 7195 1
= 7198 7177
spec 1404 111 1405
spec 7199 1 7200
subst 7197 7169 7161 7175 7201
= 7153 13
= 469 1
spec 3894 51 3895
= 1 6640
= 6640 1
s 3393
s 4453
= 7209 192
refl 7208
law 7211
subst 7210 3393 111 3395 7212
addS 111 0
law 7214
subst 7207 7208 227 7213 7215
refl 6628
law 7217
subst 7206 6628 227 7216 7218
subst 7204 6628 7193 7205 7219
refl 492
law 7221
subst 7203 227 7193 7220 7222
subst 7154 7194 7161 7202 7223
subst 7154 7161 7162 7192 7224
subst 7160 192 5 6800 7225
subst 7154 134 17 7159 7226
mp 2041 7152 7227
intro 7228
mp 7151 889 7229
intro 7230
gen 7231
mp 195 7147 7232
intro 7233
dne 7234
mp 2044 889 7235
intro 7236
= 111 112
subst 7238 0 1 4325 4331
subst 4317 25 5 889 7239
mp 37 889 7240
intro 7241
dne 7242
mp 2044 889 7243
intro 7244
mp 191 7237 7245
intro 7246
dne 7247
mp 2044 889 7248
intro 7249
gen 7250
mp 106 889 7251
intro 7252
dne 7253
intro 7254
intro 7255
gen 7256
gen 7257
mp 210 7146 7258
intro 7259
imp 185 83
= 8 167
imp 7262 83
all 7263
imp 7264 83
imp 7261 7265
all 7266
imp 205 7267
all 7268
imp 96 83
imp 7270 368
all 7271
ind 205
mp 96 889 4812
intro 7274
dne 7275
intro 7276
gen 7277
mp 7272 7273 7278
= 25 227
imp 7280 83
all 7281
imp 7282 83
= 8 469
imp 7284 83
all 7285
imp 7286 83
spec 174 1 889
spec 173 17 7288
imp 3977 83
imp 7290 5348
spec 7291 1 889
imp 3977 5307
spec 174 17 889
spec 7293 1 7294
mp 120 7295 889
subst 2182 192 5 6800 7296
mp 2044 889 7297
intro 7298
mp 4101 7292 7299
mp 3946 7289 7300
subst 7287 192 5 6800 7301
mp 7283 889 7302
intro 7303
gen 7304
mp 195 7147 7305
intro 7306
dne 7307
mp 7265 889 7308
intro 7309
= 8 227
imp 7311 83
all 7312
imp 7313 83
spec 96 6 889
subst 7314 0 1 4325 7315
mp 7265 889 7316
intro 7317
mp 191 7310 7318
intro 7319
dne 7320
intro 7321
gen 7322
intro 7323
gen 7324
mp 7269 7279 7325
mp 206 7260 7326
intro 7327
= 192 0
imp 7329 83
= 6 192
imp 7331 83
all 7332
imp 7333 83
imp 7330 7334
imp 197 7335
all 7336
imp 2598 83
= 0 192
imp 7339 83
all 7340
imp 7341 83
imp 7338 7342
ind 197
mp 2598 889 2649
intro 7345
dne 7346
intro 7347
mp 7343 7344 7348
= 192 192
spec 7332 1 889
refl 192
law 7352
mp 7350 7351 7353
intro 7354
intro 7355
intro 7356
gen 7357
mp 7337 7349 7358
mp 198 7328 7359
intro 7360
mp 185 7129 889
spec 109 1 889
spec 108 5 7363
mp 322 7364 3364
mp 203 7362 7365
mp 4065 4066 7366
intro 7367
intro 7368
gen 7369
gen 7370
mp 189 7361 7371
intro 7372
nz 1
law 7374
+ 5 192
= 7376 1470
+ 1 6
= 7378 2663
= 6 0
imp 7379 7380
+ 1 167
= 7382 13
= 167 5
imp 7383 7384
all 7385
spec 46 192 889
spec 7386 0 7387
spec 7381 5 7388
+ 17 6
= 7390 1
+ 167 5
= 7392 1
subst 7393 5 1470 4424 889
+ 51 13
= 1 7392
+ 1376 5
= 7397 1
+ 51 18
= 7399 215
refl 1061
law 7401
subst 7400 8 13 6200 7402
spec 1401 1 1406
subst 7398 1061 7395 7403 7404
= 7392 13
refl 7
law 7407
subst 7406 6 1108 1486 7408
subst 7393 1402 7395 7405 7409
subst 7396 7 7395 7410 7408
+ 17 1108
= 7412 1
spec 1389 1 1395
subst 7413 1061 7395 7403 7414
= 7390 25
refl 7376
law 7417
subst 7416 192 215 6697 7418
subst 7391 1060 7395 7415 7419
subst 7391 7395 7 7411 7420
subst 7391 7 1470 7394 7421
mp 7377 7389 7422
mp 7329 7375 7423
mp 83 889 7424
intro 7425
gen 7426
mp 178 889 7427
intro 7428
dne 7429
intro 7430
gen 7431
mp 181 7373 7432
intro 7433
spec 5337 1 889
+ 227 5
= 7436 192
subst 290 5 25 4303 1242
= 7436 1
+ 51 42
s 25
s 134
= 1 7442
= 7442 1
+ 42 51
+ 623 51
= 7446 1
+ 1 1376
spec 1062 17 1064
+ 1 1467
+ 5 6628
= 7451 8
spec 3601 51 3602
refl 7450
law 7454
subst 7452 1467 1376 7453 7455
= 4067 1391
spec 22 17 1079
spec 7457 51 7458
subst 7447 7450 7448 7456 7459
subst 7447 7448 7440 7449 7460
s 42
= 1 7446
+ 42 0
s 7464
+ 623 0
s 7466
= 7467 192
add0 42
law 7469
refl 7465
law 7471
subst 7468 7464 42 7470 7472
addS 42 0
law 7474
subst 7447 7465 7462 7473 7475
refl 7445
law 7477
subst 7463 7445 7462 7476 7478
= 7442 192
refl 7441
law 7481
subst 7480 25 42 3603 7482
subst 7444 7462 7445 7479 7483
subst 7444 7445 7440 7461 7484
subst 7443 7441 7440 7485 7482
+ 7193 5
= 7487 1
+ 51 134
= 7489 215
refl 1388
law 7491
subst 7490 25 42 3603 7492
= 7194 7169
spec 1404 17 1405
spec 7494 1 7495
subst 7488 1388 7440 7493 7496
= 7436 13
= 227 1
= 1 6628
= 6628 1
= 7208 192
refl 1473
law 7503
subst 7502 1472 17 3384 7504
addS 17 0
law 7506
subst 7501 1473 167 7505 7507
refl 1467
law 7509
subst 7500 1467 167 7508 7510
subst 7499 1467 1376 7453 7511
refl 168
law 7513
subst 7498 167 1376 7512 7514
subst 7439 1400 7440 7497 7515
subst 7439 7440 7441 7486 7516
subst 7437 25 5 7438 7517
mp 169 7435 7518
intro 7519
mp 5339 889 7520
intro 7521
gen 7522
mp 106 889 7523
intro 7524
dne 7525
intro 7526
gen 7527
gen 7528
mp 175 7434 7529
intro 7530
spec 129 1 889
+ 112 5
= 7533 18
= 4617 112
= 4199 111
imp 7535 7536
= 4211 8
= 4210 5
imp 7538 7539
all 7540
spec 40 112 889
spec 7541 17 7542
spec 7537 5 7543
+ 4199 17
= 7545 1
+ 1 623
+ 132 5
= 1 7548
= 7548 1
+ 561 5
= 7551 1
+ 5 3600
spec 1393 1 1394
spec 32 111 7554
+ 17 4199
= 7556 25
refl 1391
law 7558
subst 7557 112 3600 7172 7559
+ 17 127
= 4076 7561
spec 1517 111 1518
spec 7562 1 7563
subst 7552 1391 7553 7560 7564
subst 7552 7553 7547 7555 7565
= 7548 13
refl 158
law 7568
subst 7567 134 623 3896 7569
subst 7550 4067 7547 7566 7570
subst 7549 158 7547 7571 7569
+ 3600 5
+ 3951 17
= 7574 1
+ 1 134
+ 5 132
= 7577 8
refl 7576
law 7579
subst 7578 134 623 3896 7580
+ 3951 1
= 7582 4600
spec 22 111 1079
spec 7583 5 7584
subst 7575 7576 7547 7581 7585
= 7545 42
refl 7533
law 7588
subst 7587 112 3600 7172 7589
subst 7546 7573 7547 7586 7590
subst 7546 7547 158 7572 7591
subst 7546 158 18 889 7592
mp 7534 7544 7593
mp 113 7532 7594
intro 7595
mp 131 889 7596
intro 7597
gen 7598
mp 161 889 7599
intro 7600
dne 7601
intro 7602
gen 7603
gen 7604
gen 7605
mp 166 7531 7606
intro 7607
* 471 111
+ 7609 1
= 7610 145
imp 7611 83
all 7612
imp 7613 83
* 728 126
+ 7615 1
= 7616 7609
imp 7617 83
all 7618
imp 7619 83
* 5 111
+ 7621 411
+ 7609 7622
= 7623 145
spec 7618 7622 889
* 17 126
+ 7626 64
+ 7615 7627
= 7628 4510
= 1 4224
refl 4212
law 7631
subst 7630 4212 126 889 7632
subst 977 126 4212 7633 5467
* 4224 5
+ 7626 7635
+ 7615 7636
* 4224 1
= 7637 7638
= 1 4199
refl 112
law 7641
subst 7640 112 17 889 7642
subst 265 17 112 7643 6019
= 7637 1
* 111 471
+ 7621 7646
+ 4584 7647
+ 64 7648
* 4212 112
* 4224 4199
= 1 7651
= 7651 1
* 3958 3600
+ 17 728
* 7655 3951
= 7656 1
+ 64 7621
+ 4584 7646
+ 7658 7659
* 5 17
+ 7661 7626
* 126 728
+ 4590 7663
+ 7662 7664
= 7665 1
+ 7621 7659
+ 64 7667
+ 7626 7664
+ 7661 7669
+ 7661 1
= 7670 7671
+ 7626 4595
+ 7626 1
+ 4590 7674
= 7673 7675
+ 7646 8
+ 7646 1
+ 5 7678
= 7677 7679
all 7680
spec 34 7621 889
spec 7681 4584 7682
spec 7676 7646 7683
refl 7668
law 7685
subst 7672 7667 7648 7684 7686
+ 7662 1
+ 7661 7674
= 7688 7689
* 17 111
+ 7691 5
+ 7692 1
+ 7691 8
= 7693 7694
all 7695
spec 23 64 889
spec 7696 7621 7697
spec 7690 7659 7698
subst 7666 7668 7649 7687 7699
* 5 3600
* 471 3600
+ 7701 7702
* 17 3951
* 728 3951
+ 7704 7705
= 7706 1
+ 7658 7702
+ 7662 7705
= 7709 7688
= 7705 1
+ 565 7609
+ 729 7615
= 7713 1
+ 4584 7609
+ 4590 7615
= 7716 4595
spec 4627 111 4628
refl 7715
law 7719
subst 7717 7609 7646 7718 7720
+ 1 7615
= 7713 7722
refl 7712
law 7724
subst 7723 565 4584 4629 7725
subst 7714 7715 7659 7721 7726
* 728 8
+ 729 731
= 7728 7729
spec 6490 1 6491
spec 7730 111 7731
subst 7711 7712 7659 7727 7732
refl 7708
law 7734
subst 7710 7702 7659 7733 7735
+ 1 7705
= 7706 7737
= 7704 1
+ 59 7621
+ 69 7626
+ 1 7626
= 7741 7742
= 70 1569
spec 66 5 889
spec 7744 1 7745
refl 7740
law 7747
subst 7743 59 64 7746 7748
* 111 8
+ 147 271
= 7750 7751
all 7752
spec 74 5 889
spec 7753 1 7754
spec 72 111 7755
subst 7739 7740 7658 7749 7756
refl 7703
law 7758
subst 7738 7701 7658 7757 7759
subst 7707 7708 7660 7736 7760
* 7655 1
+ 70 731
= 7762 7763
* 134 1
+ 271 59
= 7765 7766
all 7767
spec 80 5 889
spec 7768 471 7769
spec 7764 3600 7770
subst 7657 7703 7660 7761 7771
subst 7657 7660 7649 7700 7772
* 3958 112
* 7655 4199
= 7775 7762
refl 7774
law 7777
subst 7776 112 3600 7172 7778
* 1 4199
= 7651 7780
spec 3673 5 3674
refl 7650
law 7783
subst 7781 4212 3958 7782 7784
subst 7653 7774 7654 7779 7785
subst 7653 7654 7649 7773 7786
subst 7652 7650 7649 7787 7784
+ 4584 7621
+ 64 7789
+ 7646 7790
+ 4590 7626
+ 7661 7792
+ 7663 7793
= 7794 1
+ 7646 7789
+ 64 7796
+ 7663 7792
+ 7661 7798
= 7799 7671
= 7798 1
+ 7646 7621
+ 4584 7802
+ 7663 7626
+ 4590 7804
= 7805 4595
+ 7663 1
+ 1 7663
= 7807 7808
spec 15 7646 889
spec 7809 7621 7810
refl 7803
law 7812
subst 7806 7802 7647 7811 7813
+ 7663 4595
+ 4590 7807
= 7815 7816
* 471 2147
+ 7818 8
+ 7818 1
+ 5 7820
= 7819 7821
all 7822
spec 34 7646 889
spec 7823 4584 7824
spec 7817 7621 7825
subst 7801 7803 7648 7814 7826
refl 7797
law 7828
subst 7800 7796 7648 7827 7829
+ 7663 7671
+ 7661 7807
= 7831 7832
spec 7823 64 7824
spec 7833 7789 7834
subst 7795 7797 7649 7830 7835
* 4212 1
+ 7621 7837
+ 7646 7838
+ 7663 7636
= 7840 7807
= 7636 1
+ 64 4584
+ 7621 7843
+ 7661 4590
+ 7626 7845
= 7846 1
+ 7621 4584
+ 64 7848
+ 7626 4590
+ 7661 7850
= 7851 7671
= 7674 7742
spec 15 7621 889
spec 7853 4584 7854
refl 7849
law 7856
subst 7852 7848 7789 7855 7857
+ 7626 7671
= 7859 7689
spec 7681 64 7682
spec 7860 4584 7861
subst 7847 7849 7790 7858 7862
= 7636 7674
= 7635 1
* 3958 1
* 7655 5
= 7867 1
+ 59 565
+ 69 729
= 7870 1
+ 64 565
+ 7661 729
= 7873 7671
refl 7872
law 7875
subst 7874 565 4584 4629 7876
= 7870 6459
refl 7869
law 7879
subst 7878 59 64 7746 7880
subst 7871 7872 7843 7877 7881
spec 7764 1 7770
subst 7868 7869 7843 7882 7883
= 7635 64
refl 7837
law 7886
subst 7885 4212 3958 7782 7887
subst 7865 7866 7843 7884 7888
refl 7838
law 7890
subst 7864 7837 7843 7889 7891
subst 7842 7844 7790 7863 7892
refl 7839
law 7894
subst 7841 7838 7790 7893 7895
+ 1 7636
= 7637 7897
+ 7609 7838
refl 7899
law 7900
subst 7898 7609 7646 7718 7901
subst 7645 7839 7791 7896 7902
subst 7645 7791 7649 7836 7903
subst 7645 7649 7650 7788 7904
subst 7639 112 17 7644 7905
subst 7629 4212 126 7634 7906
mp 7624 7625 7907
intro 7908
mp 7620 889 7909
intro 7910
gen 7911
mp 115 889 7912
intro 7913
dne 7914
mp 7614 889 7915
intro 7916
gen 7917
mp 130 889 7918
intro 7919
dne 7920
intro 7921
intro 7922
gen 7923
gen 7924
gen 7925
gen 7926
mp 157 7608 7927
intro 7928
+ 471 111
+ 7930 1
= 7931 132
imp 7932 83
all 7933
imp 7934 83
+ 728 126
+ 7936 1
= 7937 7930
imp 7938 83
all 7939
imp 7940 83
+ 7930 8
= 7942 132
spec 7939 8 889
+ 7936 18
= 7945 3600
= 7945 4225
= 7945 1
+ 5 4548
+ 1 7949
+ 4212 112
+ 4224 4199
= 1 7952
= 7952 1
+ 3958 3600
+ 7655 3951
= 7956 1
+ 1 4548
+ 5 7958
spec 32 4548 7554
+ 471 3600
+ 5 7961
+ 728 3951
+ 17 7963
= 7964 25
= 7963 1
+ 1 7930
+ 5 7936
= 7968 8
spec 3673 111 3674
refl 7967
law 7971
subst 7969 7930 4548 7970 7972
+ 2147 8
+ 5 3803
= 7974 7975
all 7976
spec 34 471 889
spec 7977 1 7978
spec 3557 111 7979
subst 7966 7967 7958 7973 7980
refl 7962
law 7982
subst 7965 7961 7958 7981 7983
+ 7655 1
+ 17 3555
= 7985 7986
spec 1517 471 1518
spec 7987 3600 7988
subst 7957 7962 7959 7984 7989
subst 7957 7959 7950 7960 7990
+ 3958 112
+ 7655 4199
= 7993 7985
refl 7992
law 7995
subst 7994 112 3600 7172 7996
+ 1 4199
= 7952 7998
refl 7951
law 8000
subst 7999 4212 3958 7782 8001
subst 7954 7992 7955 7997 8002
subst 7954 7955 7950 7991 8003
subst 7953 7951 7950 8004 8001
+ 4548 13
+ 4558 4038
= 8007 1
+ 1 3958
+ 111 8009
+ 5 7655
+ 126 8011
= 8012 1
+ 111 3958
+ 1 8014
+ 126 7655
+ 5 8016
= 8017 8
+ 126 25
= 8019 7561
spec 7182 5 7183
spec 8020 471 8021
refl 8015
law 8023
subst 8018 8014 7949 8022 8024
spec 7182 1 7183
spec 4601 3958 8026
subst 8013 8015 7950 8025 8027
+ 471 13
+ 111 8029
+ 728 4038
+ 126 8031
= 8032 127
= 8031 1
+ 1 4212
+ 5 4224
= 8036 8
refl 8035
law 8038
subst 8037 4212 3958 7782 8039
spec 3557 5 7979
subst 8034 8035 8009 8040 8041
refl 8030
law 8043
subst 8033 8029 8009 8042 8044
+ 4558 1
+ 126 3555
= 8046 8047
= 6245 7179
all 8049
spec 23 111 889
spec 8050 471 8051
spec 8048 13 8052
subst 8008 8030 8010 8045 8053
subst 8008 8010 7950 8028 8054
+ 4548 8
+ 4558 18
= 8057 8046
refl 8056
law 8059
subst 8058 8 13 6200 8060
+ 1 18
= 7945 8062
refl 7942
law 8064
subst 8063 7930 4548 7970 8065
subst 7948 8056 8006 8061 8066
subst 7948 8006 7950 8055 8067
subst 7948 7950 7951 8005 8068
subst 7947 112 17 7644 8069
subst 7946 4212 126 7634 8070
mp 7943 7944 8071
intro 8072
mp 7941 889 8073
intro 8074
gen 8075
mp 115 889 8076
intro 8077
dne 8078
mp 7935 889 8079
intro 8080
gen 8081
mp 130 889 8082
intro 8083
dne 8084
intro 8085
intro 8086
gen 8087
gen 8088
gen 8089
gen 8090
mp 144 7929 8091
intro 8092
= 4599 17
spec 4898 8 889
+ 471 18
= 8096 1
= 8096 13
= 1 4210
refl 4199
law 8100
subst 8099 4199 111 889 8101
refl 111
law 8103
subst 949 111 4199 8102 8104
+ 1 3951
+ 4210 5
= 1 8107
= 8107 1
+ 4088 5
= 8110 1
+ 5 3893
spec 32 126 7554
+ 17 4212
= 8114 25
spec 3545 1 3546
refl 4600
law 8117
subst 8115 127 3893 8116 8118
+ 17 3543
= 4089 8120
spec 1517 126 1518
spec 8121 1 8122
subst 8111 4600 8112 8119 8123
subst 8111 8112 8106 8113 8124
= 8107 13
spec 3545 5 3546
refl 4617
law 8128
subst 8126 4199 3951 8127 8129
subst 8109 7582 8106 8125 8130
subst 8108 4617 8106 8131 8129
+ 126 13
+ 471 4038
= 8134 1
+ 5 4210
= 8136 8
refl 7998
law 8138
subst 8137 4199 3951 8127 8139
spec 3558 1 3559
spec 7181 5 8141
subst 8135 7998 8106 8140 8142
= 8096 3543
refl 4599
law 8145
subst 8144 8 13 6200 8146
subst 8097 8133 8106 8143 8147
subst 8097 8106 4617 8132 8148
subst 8098 4199 111 8105 8149
subst 8097 112 17 7644 8150
mp 8094 8095 8151
intro 8152
mp 4900 889 8153
intro 8154
gen 8155
mp 115 889 8156
intro 8157
dne 8158
mp 4131 889 8159
intro 8160
gen 8161
mp 115 889 8162
intro 8163
dne 8164
intro 8165
intro 8166
gen 8167
gen 8168
gen 8169
mp 125 8093 8170
intro 8171
= 1470 1
spec 105 0 889
= 1472 1
subst 8175 5 1 889 1476
mp 8173 8174 8176
intro 8177
intro 8178
gen 8179
gen 8180
mp 110 8172 8181
intro 8182
= 1066 192
spec 99 51 889
= 1 6
subst 8186 192 215 6697 7353
subst 6685 215 192 8187 1072
mp 8184 8185 8188
intro 8189
gen 8190
mp 102 8183 8191
intro 8192
spec 94 1 889
mp 3 8194 5139
intro 8195
gen 8196
mp 97 8193 8197
intro 8198
= 2663 1
spec 89 0 889
mp 8200 8201 6689
intro 8202
gen 8203
mp 92 8199 8204
intro 8205
* 1 0
= 8207 0
spec 84 0 889
mul0 1
law 8210
mp 8208 8209 8211
intro 8212
gen 8213
mp 87 8206 8214
intro 8215
* 596 5
= 8217 1
* 1 18
* 5 596
= 8220 1
+ 1569 64
+ 7621 7661
= 8223 1
+ 70 64
+ 147 7661
= 8226 4775
spec 66 1 889
spec 65 5 8228
refl 8225
law 8230
subst 8227 64 59 8229 8231
+ 1 7661
= 8223 8233
spec 65 17 8228
refl 8222
law 8236
subst 8234 1569 70 8235 8237
subst 8224 8225 77 8232 8238
* 5 112
+ 7621 59
= 8240 8241
spec 73 17 1169
spec 8242 5 8243
subst 8221 8222 77 8239 8244
* 596 1
* 1 596
= 8246 8247
spec 66 18 889
spec 8248 1 8249
subst 8218 8219 77 8245 8250
gen 8251
gen 8252
gen 8253
mp 81 8216 8254
intro 8255
* 17 7376
* 17 192
+ 69 8258
= 8257 8259
imp 72 8260
all 8261
* 5 2663
+ 59 2653
= 8263 8264
ind 72
* 17 1470
= 8267 1
= 69 1
+ 59 0
+ 69 0
= 8271 250
= 1 2657
refl 2653
law 8274
subst 8273 2653 0 2666 8275
refl 8270
law 8277
subst 8272 0 2653 8276 8278
= 1 8271
add0 59
law 8281
subst 8280 8270 59 8282 8278
subst 8269 8270 8264 8279 8283
= 8267 70
refl 8263
law 8286
subst 8285 2663 1 6689 8287
subst 8268 59 8264 8284 8288
mp 8265 8266 8289
* 111 7390
= 8291 1
* 17 9
s 18
* 111 8294
= 8295 1
+ 68 17
* 111 18
+ 8298 111
= 8299 1
+ 71 17
+ 438 147
+ 8302 111
= 8303 1
+ 70 17
+ 69 8305
+ 147 111
+ 438 8307
= 8308 439
* 111 6
= 1 8310
mulS 17 1
law 8312
refl 8258
law 8314
subst 8311 8258 8305 8313 8315
refl 8306
law 8317
subst 8309 8305 8258 8316 8318
+ 8302 1
+ 438 4775
= 8320 8321
+ 5185 1
+ 497 8
= 8323 8324
all 8325
spec 23 69 889
spec 8326 70 8327
spec 8322 17 8328
subst 8304 8306 8259 8319 8329
= 8299 3600
refl 8297
law 8332
subst 8331 68 71 889 8333
subst 8300 8301 8259 8330 8334
mulS 17 8
law 8336
subst 8296 8297 8259 8335 8337
= 8291 271
addS 5 1
law 8340
refl 8257
law 8342
subst 8339 7376 9 8341 8343
subst 8292 8293 8259 8338 8344
intro 8345
gen 8346
mp 8262 8290 8347
gen 8348
gen 8349
mp 75 8256 8350
intro 8351
* 5 192
* 192 5
= 8353 8354
imp 65 8355
all 8356
= 8207 48
ind 65
= 2653 1
= 1 675
refl 48
law 8362
subst 8361 48 0 3386 8363
subst 8360 0 48 8364 8211
mp 8358 8359 8365
* 17 6
= 8367 1
+ 59 5
+ 69 17
= 8370 1
+ 64 5
* 6 17
= 1 8373
spec 62 1 889
spec 61 5 8375
refl 8354
law 8377
subst 8374 8354 8372 8376 8378
= 8370 42
refl 8369
law 8381
subst 8380 59 64 889 8382
subst 8371 8372 8354 8379 8383
mulS 5 1
law 8385
subst 8368 8369 8354 8384 8386
intro 8387
gen 8388
mp 8357 8366 8389
gen 8390
mp 67 8352 8391
intro 8392
* 6 192
+ 8353 192
= 8394 8395
imp 61 8396
all 8397
+ 8207 0
= 6938 8399
ind 61
= 6942 1
= 1 2654
add0 8207
law 8404
refl 8399
law 8406
subst 8403 8399 8207 8405 8407
= 1 2653
refl 8207
law 8410
subst 8409 8207 0 8211 8411
subst 1863 8207 8399 8408 8412
subst 8402 0 8399 8413 6946
mp 8400 8401 8414
* 167 6
= 8416 1
+ 5356 167
= 8418 1
+ 60 6
+ 69 5
+ 8421 167
= 8422 1
+ 60 5
s 8424
+ 8421 17
s 8426
= 8427 1
+ 8369 1
s 8429
+ 8370 5
s 8431
= 8432 1
+ 8369 192
+ 8370 6
= 8435 7378
= 1 8367
refl 8353
law 8438
subst 8437 8353 8369 8386 8439
refl 8434
law 8441
subst 8436 8369 8353 8440 8442
= 1 8435
addS 8369 1
law 8445
subst 8444 8434 8430 8446 8442
subst 8433 8434 8395 8443 8447
= 8427 192
+ 8421 1
+ 250 5
= 8450 8451
+ 5137 1
+ 439 5
= 8453 8454
all 8455
spec 29 59 889
spec 8456 1 8457
spec 8452 5 8458
refl 8425
law 8460
subst 8449 8424 8429 8459 8461
subst 8428 8430 8395 8448 8462
addS 60 5
law 8464
subst 8423 8425 8395 8463 8465
= 8418 7382
subst 8467 58 60 889 7073
subst 8419 8420 8395 8466 8468
mulS 6 1
law 8470
subst 8417 7071 8395 8469 8471
intro 8472
gen 8473
mp 8398 8415 8474
gen 8475
mp 63 8393 8476
intro 8477
* 51 192
= 8479 192
imp 56 8480
all 8481
* 51 0
= 8483 0
ind 56
mul0 51
law 8486
mp 8484 8485 8487
* 51 6
= 8489 1
+ 55 51
+ 1091 51
= 8492 1
+ 55 0
s 8494
+ 1091 0
s 8496
= 8497 1
s 55
s 1091
= 8500 192
refl 8499
law 8502
subst 8501 55 1 889 8503
= 8497 192
add0 55
law 8506
refl 8495
law 8508
subst 8505 8494 55 8507 8509
subst 8498 8499 192 8504 8510
addS 55 0
law 8512
subst 8493 8495 192 8511 8513
mulS 51 1
law 8515
subst 8490 8491 192 8514 8516
intro 8517
gen 8518
mp 8482 8488 8519
mp 57 8478 8520
intro 8521
= 1150 1
+ 8207 1
+ 2653 5
= 8525 1
= 8525 13
refl 8524
law 8528
subst 8527 8207 0 8211 8529
subst 8526 2 1 5139 8530
mulS 1 0
law 8532
subst 8523 8524 1 8531 8533
gen 8534
mp 54 8522 8535
intro 8536
* 0 192
= 8538 0
imp 49 8539
all 8540
* 0 0
= 8542 0
ind 49
mul0 0
law 8545
mp 8543 8544 8546
* 0 6
= 8548 1
+ 48 0
+ 675 0
= 8551 1
add0 48
law 8553
subst 8552 48 0 889 8554
mulS 0 1
law 8556
subst 8549 8550 0 8555 8557
intro 8558
gen 8559
mp 8541 8547 8560
mp 50 8537 8561
intro 8562
= 112 25
imp 8564 2694
= 127 8
imp 8566 2773
all 8567
spec 40 17 889
spec 8568 5 8569
spec 8565 1 8570
= 623 1
spec 14 5 1071
subst 8572 13 8 8573 889
subst 4310 42 8 8574 3603
mp 36 8571 8575
intro 8576
gen 8577
gen 8578
gen 8579
mp 47 8563 8580
intro 8581
+ 17 192
= 8583 7376
imp 8584 37
imp 38 8585
all 8586
= 1470 2663
imp 8588 103
ind 38
subst 8175 2663 1 6689 889
subst 513 1470 1 8591 4424
intro 8592
mp 8589 8590 8593
= 7441 9
inj 25 8
law 8596
+ 111 6
= 8598 1
subst 8599 7376 9 8341 889
= 1 8598
addS 17 1
law 8602
refl 8583
law 8604
subst 8601 8583 7441 8603 8605
subst 7444 8583 9 8600 8606
mp 8595 8597 8607
mp 36 889 8608
intro 8609
intro 8610
gen 8611
mp 8587 8594 8612
gen 8613
gen 8614
mp 41 8582 8615
intro 8616
+ 111 18
= 8618 1
+ 596 5
= 8620 1
+ 4038 1
+ 17 112
= 613 8623
spec 1517 17 1518
spec 8624 1 8625
= 8620 13
refl 19
law 8628
subst 8627 18 4038 4048 8629
subst 8621 8622 31 8626 8630
= 1 8620
+ 596 1
+ 111 25
= 8633 8634
spec 4619 5 4620
spec 8635 1 8636
subst 8632 19 20 8637 8629
subst 8619 19 31 8631 8638
gen 8639
gen 8640
gen 8641
mp 35 8617 8642
intro 8643
+ 17 13
+ 134 17
= 1 8646
spec 4619 1 4620
spec 1516 5 8648
refl 26
law 8650
subst 8647 26 8645 8649 8651
= 8618 112
refl 20
law 8654
subst 8653 8 13 6200 8655
subst 8619 8645 26 8652 8656
subst 8621 20 26 8657 8637
gen 8658
gen 8659
gen 8660
mp 30 8644 8661
intro 8662
+ 18 192
+ 17 7376
= 8664 8665
imp 21 8666
all 8667
+ 8 0
+ 5 2663
= 8669 8670
ind 21
+ 18 0
= 8673 1
= 18 25
= 1 1470
refl 2663
law 8677
subst 8676 2663 1 6689 8678
subst 8675 1 2663 8679 4426
add0 8
law 8681
subst 8674 8 8670 8680 8682
mp 8671 8672 8683
+ 596 6
= 8685 1
s 19
s 8620
= 8688 1
s 20
s 8618
= 8691 1
+ 17 9
+ 111 8294
= 8694 112
= 1 7390
subst 8696 7376 9 8341 7418
refl 8693
law 8698
subst 8695 9 7376 8697 8699
= 1 8694
addS 17 8
law 8702
subst 8701 8693 8690 8703 8699
subst 8692 8693 8665 8700 8704
= 8688 192
refl 8687
law 8707
subst 8706 19 20 889 8708
subst 8689 8690 8665 8705 8709
addS 18 1
law 8711
subst 8686 8687 8665 8710 8712
intro 8713
gen 8714
mp 8668 8684 8715
gen 8716
gen 8717
mp 24 8663 8718
intro 8719
+ 192 5
= 7376 8721
imp 14 8722
all 8723
= 2663 2
ind 14
= 1 6235
refl 2
law 8728
subst 8727 2 1 5139 8729
subst 8173 1 2 8730 6689
mp 8725 8726 8731
= 8294 1
s 13
+ 6 17
= 1 8735
spec 11 1 889
spec 10 5 8737
refl 8721
law 8739
subst 8736 8721 8734 8738 8740
= 8294 192
refl 9
law 8743
subst 8742 8 13 889 8744
subst 8733 8734 8721 8741 8745
subst 7391 9 8721 8746 8341
intro 8747
gen 8748
mp 8724 8732 8749
gen 8750
mp 16 8720 8751
intro 8752
+ 6 192
s 7376
= 8754 8755
imp 10 8756
all 8757
+ 192 0
= 8759 6686
ind 10
+ 6 0
= 8762 1
subst 7331 1 2663 8679 7353
add0 192
law 8765
subst 8763 192 6686 8764 8766
mp 8760 8761 8767
+ 167 6
= 8769 1
s 7
s 7392
= 8772 1
s 9
s 8294
= 8775 192
refl 8774
law 8777
subst 8776 9 7376 8697 8778
= 8772 192
refl 8771
law 8781
subst 8780 7 9 889 8782
subst 8773 8774 8755 8779 8783
addS 6 1
law 8785
subst 8770 8771 8755 8784 8786
intro 8787
gen 8788
mp 8758 8768 8789
gen 8790
mp 12 8753 8791
intro 8792
+ 0 192
= 8794 192
imp 3 8795
all 8796
= 2660 0
ind 3
mp 8798 8799 2662
+ 0 6
= 8801 1
s 2
s 6235
= 8804 192
refl 8803
law 8806
subst 8805 2 1 889 8807
addS 0 1
law 8809
subst 8802 8803 192 8808 8810
intro 8811
gen 8812
mp 8797 8800 8813
mp 4 8793 8814"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 6
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 6 result5
    (link Peanis.Theory.pa target part5.rest 4 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n1 * (Nat.succ (Nat.succ 0))) + (Nat.succ 0)) = n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0))))) → (((n1 * (Nat.succ (Nat.succ 0))) + (Nat.succ 0)) = n0))))) :=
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
