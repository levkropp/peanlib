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
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
s 9
= 10 8
= 1 8
imp 11 12
+ 9 1
= 14 10
imp 15 4
all 16
imp 17 4
s 0
+ 19 1
= 20 10
imp 21 4
all 22
imp 23 4
* 10 0
+ 25 1
v n2
= 26 27
imp 28 4
imp 24 29
imp 30 4
imp 31 4
all 32
imp 33 4
imp 18 34
imp 35 4
imp 13 36
imp 37 4
* 1 10
= 39 0
imp 38 40
all 41
imp 7 42
all 43"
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
+ 51 1
= 196 5
imp 197 83
all 198
imp 199 83
imp 200 177
all 201
= 7 17
imp 203 83
all 204
imp 205 83
imp 180 206
all 207
all 208
s 116
+ 210 1
v n5
s 212
= 211 213
imp 214 83
all 215
imp 216 83
* 210 5
+ 218 101
= 219 212
* 210 1
+ 221 17
= 222 212
imp 223 184
imp 220 224
imp 217 225
all 226
all 227
all 228
all 229
all 230
all 231
s 101
+ 233 1
= 234 212
imp 235 83
all 236
imp 237 83
* 116 101
+ 239 17
= 240 212
imp 241 83
imp 238 242
imp 243 83
= 7 212
imp 245 83
all 246
imp 247 83
* 116 5
+ 249 1
= 250 212
imp 251 83
imp 248 252
imp 253 83
= 101 5
= 17 1
imp 256 83
imp 255 257
imp 258 83
imp 254 259
imp 244 260
all 261
all 262
all 263
all 264
all 265
all 266
= 17 0
= 5 0
imp 268 269
= 196 101
imp 271 83
all 272
imp 273 83
= 7 116
imp 275 83
all 276
imp 277 83
* 101 17
+ 279 1
= 280 116
imp 281 83
imp 278 282
imp 283 83
imp 284 83
all 285
imp 286 83
imp 274 287
imp 288 83
imp 270 289
imp 290 83
imp 268 171
+ 137 1
= 293 116
imp 294 83
imp 278 295
imp 296 83
imp 297 83
all 298
imp 299 83
imp 274 300
imp 301 83
imp 292 302
imp 303 83
imp 304 93
imp 291 305
all 306
all 307
all 308
all 309
= 7 101
imp 311 83
all 312
imp 313 83
+ 69 1
= 315 101
imp 316 83
imp 314 317
imp 318 83
imp 319 291
all 320
all 321
all 322
all 323
* 101 1
= 325 17
imp 326 83
all 327
imp 328 83
= 293 17
imp 330 83
imp 278 331
imp 332 83
imp 333 83
all 334
imp 335 83
imp 274 336
imp 337 83
imp 292 338
imp 339 83
= 70 5
imp 340 341
imp 329 342
all 343
all 344
all 345
+ 1 1
= 5 347
imp 348 83
all 349
imp 350 83
s 51
* 352 1
= 353 5
imp 354 83
all 355
imp 356 83
imp 351 357
imp 357 351
imp 359 83
imp 358 360
imp 361 83
all 362
* 5 352
= 364 1
= 352 0
imp 366 171
= 196 352
imp 368 83
all 369
imp 370 83
= 7 352
imp 372 83
all 373
imp 374 83
* 352 5
+ 376 1
= 377 17
imp 378 83
imp 375 379
imp 380 83
imp 381 83
all 382
imp 383 83
imp 371 384
imp 385 83
imp 367 386
imp 387 83
= 353 17
imp 389 83
all 390
imp 391 83
= 353 101
imp 393 83
all 394
imp 395 83
= 377 101
imp 397 83
imp 375 398
imp 399 83
imp 400 83
all 401
imp 402 83
imp 371 403
imp 404 83
imp 367 405
imp 406 83
imp 407 389
imp 396 408
imp 388 354
imp 392 410
all 411
hyp
spec 345 352 413
spec 412 5 414
spec 409 1 415
= 17 347
imp 417 83
all 418
imp 419 83
imp 420 392
imp 392 420
imp 422 83
imp 421 423
spec 362 5 413
mp 421 413 413
intro 426
intro 427
mp 424 425 428
intro 429
dne 430
mp 420 431 413
mp 392 416 432
mp 388 433 413
= 1 376
= 376 1
+ 51 51
* 437 1
* 437 5
= 439 1
+ 55 55
* 51 5
+ 442 442
= 443 1
+ 1 55
+ 5 442
= 446 8
spec 56 1 413
refl 445
law 449
subst 447 55 1 448 450
+ 1 442
= 443 452
refl 441
law 454
subst 453 55 1 448 455
subst 444 445 347 451 456
= 438 441
+ 51 5
* 459 1
+ 55 59
= 460 461
all 462
spec 80 51 413
spec 463 51 464
spec 458 1 465
subst 440 441 347 457 466
= 376 64
= 1 437
= 437 1
+ 51 0
s 471
= 472 173
add0 51
law 474
refl 472
law 476
subst 473 471 51 475 477
addS 51 0
law 479
subst 470 472 352 478 480
refl 437
law 482
subst 469 437 352 481 483
refl 353
law 485
subst 468 352 437 484 486
subst 436 438 347 467 487
subst 435 353 347 488 486
* 1 437
* 5 437
= 491 1
+ 52 52
* 5 51
+ 494 494
= 495 1
+ 1 52
+ 5 494
= 498 8
spec 53 1 413
refl 497
law 501
subst 499 52 1 500 502
+ 1 494
= 495 504
refl 493
law 506
subst 505 52 1 500 507
subst 496 497 347 503 508
* 5 196
+ 494 59
= 510 511
spec 74 1 413
spec 73 51 513
spec 512 51 514
subst 492 493 347 509 515
= 364 59
* 1 352
refl 518
law 519
subst 517 352 437 484 520
subst 365 490 347 516 521
subst 365 347 353 489 522
subst 365 353 5 434 523
intro 524
gen 525
intro 526
gen 527
intro 528
spec 390 1 413
= 1 17
refl 5
law 532
subst 531 5 347 413 533
subst 436 347 5 534 488
mp 354 530 535
intro 536
mp 392 413 537
intro 538
gen 539
mp 350 413 540
intro 541
dne 542
intro 543
mp 358 413 544
spec 418 1 413
subst 435 353 5 413 486
subst 256 353 347 488 547
mp 348 546 548
intro 549
mp 420 413 550
intro 551
gen 552
mp 356 413 553
intro 554
dne 555
intro 556
mp 359 545 557
intro 558
gen 559
mp 363 529 560
intro 561
= 137 17
= 101 0
imp 564 83
= 135 1
* 116 1
= 135 567
imp 564 171
= 196 116
imp 570 83
all 571
imp 572 83
= 250 101
imp 574 83
imp 248 575
imp 576 83
imp 577 83
all 578
imp 579 83
imp 573 580
imp 581 83
imp 569 582
imp 583 83
imp 564 269
= 136 101
imp 586 83
imp 248 587
imp 588 83
imp 589 83
all 590
imp 591 83
imp 573 592
imp 593 83
imp 585 594
imp 595 83
= 116 0
imp 597 268
= 196 212
imp 599 83
all 600
imp 601 83
v n6
= 7 603
imp 604 83
all 605
imp 606 83
* 212 101
+ 608 1
= 609 116
imp 610 83
imp 607 611
imp 612 83
imp 613 83
all 614
imp 615 83
imp 602 616
imp 617 83
imp 598 618
imp 619 83
imp 597 171
* 212 5
+ 622 1
= 623 116
imp 624 83
imp 607 625
imp 626 83
imp 627 83
all 628
imp 629 83
imp 602 630
imp 631 83
imp 621 632
imp 633 83
imp 634 256
imp 620 635
= 212 0
imp 637 269
= 196 603
imp 639 83
all 640
imp 641 83
v n7
= 7 643
imp 644 83
all 645
imp 646 83
* 603 17
+ 648 1
= 649 212
imp 650 83
imp 647 651
imp 652 83
imp 653 83
all 654
imp 655 83
imp 642 656
imp 657 83
imp 638 658
imp 659 83
imp 637 171
* 603 5
+ 662 1
= 663 212
imp 664 83
imp 647 665
imp 666 83
imp 667 83
all 668
imp 669 83
imp 642 670
imp 671 83
imp 661 672
imp 673 83
imp 674 93
imp 660 675
all 676
= 280 603
imp 678 83
imp 278 679
imp 680 83
imp 681 83
all 682
imp 683 83
imp 274 684
imp 685 83
imp 270 686
imp 687 83
= 293 603
imp 689 83
imp 278 690
imp 691 83
imp 692 83
all 693
imp 694 83
imp 274 695
imp 696 83
imp 292 697
imp 698 83
imp 699 93
imp 688 700
all 701
all 702
spec 309 17 413
spec 703 101 704
spec 677 5 705
spec 636 1 706
mp 596 707 413
+ 325 0
= 709 17
imp 710 83
imp 573 711
imp 712 83
imp 597 269
* 212 17
+ 715 1
= 716 116
imp 717 83
imp 607 718
imp 719 83
imp 720 83
all 721
imp 722 83
imp 602 723
imp 724 83
imp 714 725
imp 726 83
imp 577 727
imp 627 660
all 729
= 315 212
imp 731 83
imp 314 732
imp 733 83
imp 734 688
all 735
all 736
spec 323 17 413
spec 737 101 738
spec 730 1 739
spec 728 0 740
= 0 101
imp 742 83
= 2 116
imp 744 83
all 745
imp 746 83
= 0 1
imp 748 83
imp 749 200
imp 91 750
spec 190 0 413
spec 751 101 752
spec 91 101 413
mp 747 753 754
refl 0
law 756
subst 171 0 101 413 757
mp 564 413 758
intro 759
mp 743 755 760
mp 573 413 761
+ 249 0
= 763 1
* 1 101
= 1 249
* 1 116
= 567 767
spec 66 101 413
spec 768 1 769
refl 325
law 771
subst 766 325 765 770 772
+ 765 0
add0 765
law 775
+ 1 0
= 763 777
refl 709
law 779
subst 778 325 765 770 780
subst 764 774 765 776 781
subst 764 765 325 773 782
subst 764 325 17 413 783
mp 710 762 784
intro 785
mp 713 741 786
mp 584 708 787
refl 137
law 789
subst 568 5 1 788 790
subst 566 325 17 413 791
mp 563 413 792
intro 793
* 0 5
* 0 17
= 796 1
= 795 1
= 795 64
= 1 116
refl 101
law 801
subst 800 101 0 413 802
refl 48
law 804
subst 799 0 101 803 805
subst 798 325 17 413 806
= 1 795
spec 49 1 413
subst 808 48 0 809 805
spec 49 5 413
subst 797 0 48 810 811
subst 797 48 17 807 812
* 1 17
= 135 814
subst 815 101 0 413 790
subst 566 795 17 813 816
mp 563 413 817
intro 818
mp 565 794 819
intro 820
dne 821
mp 563 413 822
intro 823
gen 824
mp 328 413 825
intro 826
dne 827
intro 828
intro 829
gen 830
gen 831
gen 832
mp 346 562 833
intro 834
= 0 17
imp 200 749
spec 169 0 413
spec 837 17 838
= 196 6
imp 840 83
all 841
imp 842 83
= 196 148
imp 844 83
all 845
imp 846 83
imp 166 200
imp 847 848
= 196 17
imp 850 83
all 851
imp 852 83
imp 97 200
imp 853 854
all 855
spec 114 51 413
spec 856 173 857
spec 849 17 858
imp 91 843
spec 155 0 413
spec 860 1 861
spec 91 1 413
mp 91 862 863
mp 843 859 864
mp 314 413 413
intro 866
intro 867
mp 318 413 868
intro 869
dne 870
mp 314 865 871
mp 274 839 872
= 1 101
refl 17
law 875
subst 874 17 0 413 876
mp 836 873 877
intro 878
dne 879
intro 880
mp 270 413 881
spec 285 1 413
mp 319 883 413
intro 884
intro 885
mp 288 882 886
intro 887
intro 888
gen 889
gen 890
gen 891
gen 892
mp 324 835 893
intro 894
imp 268 83
mp 288 413 413
intro 897
intro 898
mp 290 413 899
intro 900
dne 901
imp 836 83
= 2 101
imp 904 83
all 905
imp 906 83
spec 751 17 752
spec 91 17 413
mp 907 908 909
subst 171 0 17 413 757
mp 268 413 911
intro 912
mp 903 910 913
mp 274 902 914
= 136 212
imp 916 83
imp 248 917
imp 918 83
imp 919 83
all 920
imp 921 83
imp 573 922
imp 923 83
imp 585 924
mp 923 413 413
intro 926
intro 927
mp 925 413 928
intro 929
dne 930
mp 573 931 761
= 101 17
imp 933 167
= 149 212
imp 935 83
all 936
imp 937 83
+ 239 5
= 939 212
imp 940 83
imp 938 941
imp 942 83
= 234 603
imp 944 83
all 945
imp 946 83
* 212 116
+ 948 17
= 949 603
imp 950 83
imp 947 951
imp 952 83
= 609 603
imp 954 83
imp 607 955
imp 956 83
= 116 101
imp 958 257
imp 959 83
imp 957 960
imp 953 961
= 211 643
imp 963 83
all 964
imp 965 83
* 603 212
+ 967 101
= 968 643
imp 969 83
imp 966 970
imp 971 83
= 663 643
imp 973 83
imp 647 974
imp 975 83
= 212 5
= 101 1
imp 978 83
imp 977 979
imp 980 83
imp 976 981
imp 972 982
all 983
v n8
= 234 985
imp 986 83
all 987
imp 988 83
* 643 603
+ 990 17
= 991 985
imp 992 83
imp 989 993
imp 994 83
= 7 985
imp 996 83
all 997
imp 998 83
* 643 5
+ 1000 1
= 1001 985
imp 1002 83
imp 999 1003
imp 1004 83
= 603 5
imp 1006 257
imp 1007 83
imp 1005 1008
imp 995 1009
all 1010
all 1011
v n9
= 234 1013
imp 1014 83
all 1015
imp 1016 83
* 985 101
+ 1018 17
= 1019 1013
imp 1020 83
imp 1017 1021
imp 1022 83
= 7 1013
imp 1024 83
all 1025
imp 1026 83
* 985 5
+ 1028 1
= 1029 1013
imp 1030 83
imp 1027 1031
imp 1032 83
imp 1033 259
imp 1023 1034
all 1035
all 1036
all 1037
v n10
= 240 1039
imp 1040 83
imp 238 1041
imp 1042 83
= 250 1039
imp 1044 83
imp 248 1045
imp 1046 83
imp 1047 259
imp 1043 1048
all 1049
all 1050
all 1051
all 1052
spec 266 212 413
spec 1053 116 1054
spec 1038 101 1055
spec 1012 5 1056
spec 984 17 1057
spec 962 1 1058
mp 943 1059 413
mp 919 1060 413
mp 933 413 413
intro 1062
intro 1063
mp 934 1061 1064
intro 1065
dne 1066
intro 1067
mp 916 413 413
intro 1069
intro 1070
mp 918 413 1071
intro 1072
dne 1073
mp 916 1068 1074
intro 1075
mp 248 413 413
intro 1077
intro 1078
mp 918 413 1079
intro 1080
dne 1081
mp 248 1076 1082
intro 1083
mp 919 1084 413
mp 933 413 1085
intro 1086
gen 1087
mp 921 932 1088
intro 1089
dne 1090
intro 1091
mp 281 413 413
intro 1093
intro 1094
mp 283 413 1095
intro 1096
dne 1097
mp 281 1092 1098
intro 1099
mp 278 413 413
intro 1101
intro 1102
mp 283 413 1103
intro 1104
dne 1105
mp 278 1100 1106
intro 1107
mp 284 1108 413
mp 37 413 1109
intro 1110
gen 1111
mp 286 915 1112
intro 1113
dne 1114
mp 93 413 1115
intro 1116
= 1 5
mp 292 413 413
intro 1119
intro 1120
mp 303 413 1121
intro 1122
dne 1123
mp 268 1124 413
refl 1
law 1126
subst 1118 1 0 1125 1127
mp 270 413 413
intro 1129
intro 1130
mp 290 413 1131
intro 1132
dne 1133
mp 268 1134 413
subst 256 0 1 1128 1135
mp 93 413 1136
intro 1137
mp 896 1117 1138
intro 1139
dne 1140
intro 1141
intro 1142
gen 1143
gen 1144
gen 1145
gen 1146
mp 310 895 1147
intro 1148
= 212 173
imp 1150 83
all 1151
spec 201 116 413
= 196 233
imp 1154 83
all 1155
imp 1156 83
= 196 210
imp 1158 83
all 1159
imp 1160 83
= 211 5
imp 1162 83
all 1163
imp 1164 83
imp 1165 200
imp 1161 1166
spec 856 148 857
spec 1167 116 1168
spec 860 17 861
mp 907 1170 909
mp 1157 1169 1171
mp 238 413 413
intro 1173
intro 1174
mp 243 413 1175
intro 1176
dne 1177
mp 238 1172 1178
mp 602 1153 1179
= 116 17
imp 255 83
imp 1181 1182
imp 1183 83
= 211 6
imp 1185 83
all 1186
imp 1187 83
* 173 116
+ 1189 101
= 1190 603
imp 1191 83
imp 1188 1192
imp 1193 83
* 173 17
+ 1195 5
= 1196 603
imp 1197 83
imp 153 1198
imp 1199 83
= 102 212
imp 1201 83
all 1202
imp 1203 83
+ 212 1
= 1205 101
imp 1206 83
all 1207
imp 1208 83
+ 603 1
= 1210 5
imp 1211 83
all 1212
imp 1213 83
= 8 603
imp 1215 83
all 1216
imp 1217 83
= 212 1
imp 1218 1219
imp 1214 1220
spec 194 116 413
spec 1221 17 1222
= 234 148
imp 1224 83
all 1225
imp 1226 83
* 6 101
+ 1228 17
= 1229 643
+ 58 116
= 1231 643
= 8 116
imp 1233 83
all 1234
imp 1235 83
imp 1232 1236
imp 1230 1237
imp 1227 1238
= 211 233
imp 1240 83
all 1241
imp 1242 83
* 148 5
+ 1244 101
= 1245 985
* 148 1
+ 1247 212
= 1248 985
imp 1249 184
imp 1246 1250
imp 1243 1251
all 1252
+ 213 1
= 1254 210
imp 1255 83
all 1256
imp 1257 83
* 233 5
+ 1259 116
= 1260 1013
* 233 1
+ 1262 17
= 1263 1013
imp 1264 184
imp 1261 1265
imp 1258 1266
all 1267
all 1268
= 219 1039
= 222 1039
imp 1271 184
imp 1270 1272
imp 217 1273
all 1274
all 1275
all 1276
v n11
= 219 1278
= 222 1278
imp 1280 184
imp 1279 1281
imp 217 1282
all 1283
all 1284
all 1285
all 1286
spec 231 603 413
spec 1287 1 1288
spec 1277 5 1289
spec 1269 101 1290
spec 1253 17 1291
spec 1239 116 1292
mp 153 1293 413
mp 1197 1294 413
mp 1191 1295 413
mp 1209 1223 1296
= 1254 148
imp 1298 83
all 1299
imp 1300 83
* 6 212
+ 1302 116
= 1303 643
+ 58 17
= 1305 643
imp 1306 1218
imp 1304 1307
imp 1301 1308
s 603
+ 1310 1
= 1311 233
imp 1312 83
all 1313
imp 1314 83
+ 1244 212
= 1316 985
+ 1247 101
= 1318 985
imp 1319 184
imp 1317 1320
imp 1315 1321
all 1322
s 643
+ 1324 1
= 1325 210
imp 1326 83
all 1327
imp 1328 83
+ 1259 603
= 1330 1013
imp 1331 1265
imp 1329 1332
all 1333
all 1334
spec 1277 101 1289
spec 1335 5 1336
spec 1323 116 1337
spec 1309 17 1338
mp 1188 1339 413
mp 1191 1340 413
mp 1197 1341 413
mp 1204 1297 1342
mp 1181 413 1343
+ 1189 5
= 1190 1345
+ 1 116
= 1347 42
imp 1348 1181
+ 1 212
= 1350 13
imp 1351 977
all 1352
spec 46 101 413
spec 1353 5 1354
spec 1349 1189 1355
= 1303 1
= 643 1
= 1229 1305
= 1 212
refl 116
law 1361
subst 1360 116 17 1343 1362
refl 1196
law 1364
subst 1359 17 116 1363 1365
= 1 1229
subst 1367 1196 603 413 1365
subst 1358 1196 1345 1366 1368
subst 1357 603 1345 1369 413
mp 1346 1356 1370
mp 255 1344 1371
intro 1372
intro 1373
mp 1197 413 413
intro 1375
intro 1376
mp 1199 413 1377
intro 1378
dne 1379
mp 1197 1374 1380
intro 1381
mp 153 413 413
intro 1383
intro 1384
mp 1199 413 1385
intro 1386
dne 1387
mp 153 1382 1388
intro 1389
= 234 5
imp 1391 83
all 1392
imp 1393 83
+ 765 17
= 1395 643
imp 1396 83
imp 1394 1397
imp 1398 83
subst 1399 212 173 413 413
mp 1200 1390 1400
intro 1401
mp 1191 413 413
intro 1403
intro 1404
mp 1193 413 1405
intro 1406
dne 1407
mp 1191 1402 1408
intro 1409
mp 1188 413 413
intro 1411
intro 1412
mp 1193 413 1413
intro 1414
dne 1415
mp 1188 1410 1416
intro 1417
= 1254 5
imp 1419 83
all 1420
imp 1421 83
* 1 212
+ 1423 116
= 1424 643
imp 1425 83
imp 1422 1426
imp 1427 83
subst 1428 212 173 413 413
mp 1194 1418 1429
mp 1184 413 1430
intro 1431
gen 1432
mp 1152 1180 1433
intro 1434
dne 1435
intro 1436
intro 1437
gen 1438
gen 1439
gen 1440
gen 1441
gen 1442
gen 1443
mp 267 1149 1444
intro 1445
* 213 17
+ 1447 116
s 1448
+ 1449 1
= 1450 1448
imp 1451 83
all 1452
imp 1453 83
spec 161 219 413
* 213 5
+ 1456 101
+ 1457 1
= 1458 1448
imp 1459 83
all 1460
imp 1461 83
= 1450 1457
imp 1463 83
all 1464
imp 1465 83
* 1310 101
+ 1467 212
s 1468
+ 1469 1
* 1310 17
+ 1471 116
= 1470 1472
imp 1473 83
all 1474
imp 1475 83
+ 1472 1
= 1477 5
imp 1478 83
all 1479
imp 1480 83
= 1470 5
imp 1482 83
all 1483
imp 1484 83
imp 1481 1485
imp 1476 1486
* 1324 116
+ 1488 603
s 1489
+ 1490 1
= 1491 17
imp 1492 83
all 1493
imp 1494 83
= 1491 5
imp 1496 83
all 1497
imp 1498 83
imp 97 1499
imp 1495 1500
all 1501
s 219
spec 114 1503 413
spec 1502 222 1504
spec 1487 219 1505
+ 1447 213
+ 1507 1
= 1508 1457
imp 1509 83
all 1510
imp 1511 83
= 1450 1507
imp 1513 83
all 1514
imp 1515 83
+ 1467 1310
= 1470 1517
imp 1518 83
all 1519
imp 1520 83
+ 1517 1
= 1522 5
imp 1523 83
all 1524
imp 1525 83
imp 1526 1485
imp 1521 1527
+ 218 210
spec 1502 1529 1504
spec 1528 222 1530
+ 1447 210
+ 1532 1
= 1533 1507
imp 1534 83
all 1535
imp 1536 83
= 1450 1532
imp 1538 83
all 1539
imp 1540 83
+ 1467 213
= 1470 1542
imp 1543 83
all 1544
imp 1545 83
+ 1542 1
= 1547 5
imp 1548 83
all 1549
imp 1550 83
imp 1551 1485
imp 1546 1552
+ 218 233
spec 1502 1554 1504
spec 1553 1529 1555
= 1503 1554
= 1449 1
imp 1558 1485
spec 99 1503 413
spec 1559 1554 1560
= 1 1532
addS 218 101
law 1563
refl 1554
law 1565
subst 1562 1554 1503 1564 1566
mp 1557 1561 1567
mp 1541 1556 1568
+ 1447 1
= 1570 1447
imp 1571 83
all 1572
imp 1573 83
+ 1467 1
= 1575 1467
imp 1576 83
all 1577
imp 1578 83
+ 1467 5
= 1547 1580
imp 1581 83
all 1582
imp 1583 83
imp 1422 1584
imp 1579 1585
+ 1488 1
= 1587 1488
imp 1588 83
all 1589
imp 1590 83
+ 1488 17
+ 1592 1
+ 1488 5
= 1593 1594
imp 1595 83
all 1596
imp 1597 83
imp 97 1598
imp 1591 1599
all 1600
s 985
* 1602 212
+ 1603 1
= 1604 101
imp 1605 83
all 1606
imp 1607 83
+ 1603 17
+ 1609 1
= 1610 124
imp 1611 83
all 1612
imp 1613 83
imp 97 1614
imp 1608 1615
all 1616
all 1617
spec 133 218 413
spec 1618 218 1619
spec 1601 233 1620
spec 1586 210 1621
spec 86 218 413
mp 1574 1622 1623
mp 217 1624 413
mp 1537 1569 1625
mp 1516 1531 1626
+ 1456 1
= 1628 1457
imp 1629 83
all 1630
imp 1631 83
= 1508 1456
imp 1633 83
all 1634
imp 1635 83
= 1522 1471
imp 1637 83
all 1638
imp 1639 83
+ 1471 1
= 1641 5
imp 1642 83
all 1643
imp 1644 83
imp 1645 1526
imp 1640 1646
+ 1488 1324
+ 1648 1
= 1649 17
imp 1650 83
all 1651
imp 1652 83
= 1649 5
imp 1654 83
all 1655
imp 1656 83
imp 97 1657
imp 1653 1658
all 1659
spec 114 1529 413
spec 1660 221 1661
spec 1647 222 1662
* 213 148
+ 1664 1
= 1665 1456
imp 1666 83
all 1667
imp 1668 83
= 1508 1664
imp 1670 83
all 1671
imp 1672 83
* 1310 233
= 1522 1674
imp 1675 83
all 1676
imp 1677 83
+ 1674 1
= 1679 5
imp 1680 83
all 1681
imp 1682 83
imp 1683 1526
imp 1678 1684
* 210 6
spec 1660 1686 1661
spec 1685 221 1687
= 1529 1686
= 1507 1
imp 1690 1526
spec 99 1529 413
spec 1691 1686 1692
= 1 1664
mulS 210 5
law 1695
refl 1686
law 1697
subst 1694 1686 1529 1696 1698
mp 1689 1693 1699
mp 1673 1688 1700
= 1254 213
imp 1702 83
all 1703
imp 1704 83
= 1311 1310
imp 1706 83
all 1707
imp 1708 83
* 1310 5
= 1679 1710
imp 1711 83
all 1712
imp 1713 83
imp 1394 1714
imp 1709 1715
= 1325 1324
imp 1717 83
all 1718
imp 1719 83
* 1324 17
+ 1721 1
* 1324 5
= 1722 1723
imp 1724 83
all 1725
imp 1726 83
imp 97 1727
imp 1720 1728
all 1729
+ 1602 1
= 1731 101
imp 1732 83
all 1733
imp 1734 83
* 1602 17
+ 1736 1
= 1737 137
imp 1738 83
all 1739
imp 1740 83
imp 97 1741
imp 1735 1742
all 1743
all 1744
spec 146 210 413
spec 1745 210 1746
spec 1730 6 1747
spec 1716 1 1748
spec 86 210 413
mp 1705 1749 1750
mp 166 1751 413
mp 1669 1701 1752
mp 1636 1663 1753
= 222 222
spec 1630 17 413
refl 222
law 1757
mp 1755 1756 1758
intro 1759
mp 1632 1754 1760
mp 1512 1627 1761
mp 1466 1506 1762
= 222 219
= 1457 1
imp 1765 1481
spec 99 222 413
spec 1766 219 1767
= 1 1448
refl 219
law 1770
subst 1769 219 212 413 1771
subst 1765 212 219 1772 413
mp 1764 1768 1773
mp 1462 1763 1774
mp 1454 1455 1775
intro 1776
imp 184 83
spec 208 1 413
spec 207 5 1779
mp 1778 1780 413
mp 166 1777 1781
intro 1782
dne 1783
intro 1784
intro 1785
intro 1786
gen 1787
gen 1788
gen 1789
gen 1790
gen 1791
gen 1792
mp 232 1446 1793
intro 1794
imp 1118 83
spec 190 1 413
spec 189 5 1797
imp 110 83
= 8 101
imp 1800 83
all 1801
imp 1802 83
imp 1799 1803
spec 186 5 413
spec 1804 1 1805
mp 180 1806 413
mp 184 1798 1807
imp 256 110
spec 99 5 413
spec 1809 1 1810
subst 1118 1 5 413 1127
mp 93 1811 1812
mp 97 413 1813
intro 1814
mp 1796 1808 1815
intro 1816
gen 1817
gen 1818
mp 209 1795 1819
intro 1820
spec 178 1 413
spec 837 1 838
mp 200 1823 413
subst 1118 1 0 413 1127
mp 748 1824 1825
intro 1826
mp 172 1822 1827
intro 1828
gen 1829
mp 202 1821 1830
intro 1831
= 149 17
imp 1833 83
all 1834
imp 1835 83
spec 161 5 413
= 234 17
imp 1838 83
all 1839
imp 1840 83
imp 97 1394
imp 1841 1842
= 211 17
imp 1844 83
all 1845
imp 1846 83
imp 97 1165
imp 1847 1848
all 1849
spec 114 6 413
spec 1850 1 1851
spec 1843 5 1852
imp 257 1394
imp 110 1854
spec 190 5 413
spec 1855 1 1856
mp 97 1857 413
mp 167 1858 413
mp 166 1853 1859
mp 184 1860 413
mp 1836 1837 1861
intro 1862
dne 1863
intro 1864
intro 1865
gen 1866
gen 1867
mp 195 1832 1868
intro 1869
mp 172 1822 413
= 211 101
imp 1872 83
all 1873
imp 1874 83
spec 1873 1 413
+ 210 5
= 1877 1
= 1 122
refl 124
law 1880
subst 1879 124 17 413 1881
subst 874 17 124 1882 876
= 1877 117
subst 531 5 173 413 533
+ 1 101
+ 51 1886
+ 101 173
+ 116 6
= 1 1889
= 1889 1
+ 101 196
+ 116 459
= 1893 1
+ 51 102
+ 116 5
+ 51 1896
= 1897 196
= 117 1347
spec 15 101 413
spec 1899 1 1900
refl 1895
law 1902
subst 1898 102 1886 1901 1903
+ 116 196
+ 51 117
= 1905 1906
+ 212 8
+ 5 1205
= 1908 1909
all 1910
spec 34 101 413
spec 1911 51 1912
spec 1907 1 1913
subst 1894 1895 1887 1904 1914
= 1889 117
= 6 1
+ 1 51
spec 15 1 413
spec 14 51 1919
+ 5 51
= 1 1921
= 1921 1
s 777
+ 5 0
s 1925
= 1926 173
add0 1
law 1928
refl 1924
law 1930
subst 1927 777 1 1929 1931
addS 1 0
law 1933
subst 1923 1924 173 1932 1934
refl 1918
law 1936
subst 1922 1918 173 1935 1937
subst 1917 1918 196 1920 1938
refl 1888
law 1940
subst 1916 173 196 1939 1941
subst 1891 1892 1887 1915 1942
subst 1890 1888 1887 1943 1941
+ 51 101
+ 1945 1
+ 51 116
+ 1947 5
= 1948 1
+ 1947 1
= 1950 1906
+ 459 1
+ 51 8
= 1952 1953
all 1954
spec 23 51 413
spec 1955 101 1956
spec 1951 1 1957
subst 1949 1895 1887 1904 1958
= 1877 13
= 210 1
+ 101 51
spec 1899 51 1900
+ 116 51
= 1 1964
= 1964 1
+ 101 0
s 1967
+ 116 0
s 1969
= 1970 173
add0 101
law 1972
refl 1968
law 1974
subst 1971 1967 101 1973 1975
addS 101 0
law 1977
subst 1966 1968 233 1976 1978
refl 1962
law 1980
subst 1965 1962 233 1979 1981
subst 1961 1962 1945 1963 1982
refl 234
law 1984
subst 1960 233 1945 1983 1985
subst 1878 1946 1887 1959 1986
subst 1878 1887 1888 1944 1987
subst 1884 173 5 1885 1988
subst 1878 124 17 1883 1989
mp 1838 1876 1990
intro 1991
mp 1875 413 1992
intro 1993
gen 1994
mp 176 1871 1995
intro 1996
dne 1997
mp 1841 413 1998
intro 1999
= 101 102
= 1 1967
+ 17 0
add0 17
law 2004
refl 2003
law 2006
subst 2002 2003 17 2005 2007
subst 2001 0 1 1825 2008
subst 978 25 5 413 2009
mp 37 413 2010
intro 2011
dne 2012
mp 1841 413 2013
intro 2014
mp 172 2000 2015
intro 2016
dne 2017
mp 1841 413 2018
intro 2019
gen 2020
mp 96 413 2021
intro 2022
dne 2023
intro 2024
intro 2025
gen 2026
gen 2027
mp 191 1870 2028
intro 2029
imp 166 83
= 8 148
imp 2032 83
all 2033
imp 2034 83
imp 2031 2035
all 2036
imp 186 2037
all 2038
imp 91 83
= 8 0
imp 2041 83
all 2042
imp 2043 83
imp 2040 2044
all 2045
ind 186
mp 91 413 863
intro 2048
dne 2049
intro 2050
gen 2051
mp 2046 2047 2052
= 25 233
imp 2054 83
all 2055
imp 2056 83
= 8 210
imp 2058 83
all 2059
imp 2060 83
spec 155 1 413
spec 154 17 2062
= 117 5
imp 2064 83
all 2065
imp 2066 83
imp 2067 83
imp 2068 1236
spec 2069 1 413
imp 2067 1188
spec 155 17 413
spec 2071 1 2072
mp 110 2073 413
subst 1165 173 5 1885 2074
mp 1841 413 2075
intro 2076
mp 1799 2070 2077
mp 1803 2063 2078
subst 2061 173 5 1885 2079
mp 2057 413 2080
intro 2081
gen 2082
mp 176 1871 2083
intro 2084
dne 2085
mp 2035 413 2086
intro 2087
= 8 233
imp 2089 83
all 2090
imp 2091 83
spec 91 6 413
subst 2092 0 1 1825 2093
mp 2035 413 2094
intro 2095
mp 172 2088 2096
intro 2097
dne 2098
intro 2099
gen 2100
intro 2101
gen 2102
mp 2039 2053 2103
mp 187 2030 2104
intro 2105
= 173 0
imp 2107 83
= 6 173
imp 2109 83
all 2110
imp 2111 83
imp 2108 2112
imp 178 2113
all 2114
= 0 0
imp 2116 83
= 0 173
imp 2118 83
all 2119
imp 2120 83
imp 2117 2121
ind 178
mp 2116 413 757
intro 2124
dne 2125
intro 2126
mp 2122 2123 2127
= 173 173
spec 2110 1 413
refl 173
law 2131
mp 2129 2130 2132
intro 2133
intro 2134
intro 2135
gen 2136
mp 2115 2128 2137
mp 179 2106 2138
intro 2139
mp 166 1853 413
spec 99 1 413
spec 98 5 2142
subst 531 5 1 413 533
mp 1118 2143 2144
mp 184 2141 2145
mp 1836 1837 2146
intro 2147
intro 2148
gen 2149
gen 2150
mp 170 2140 2151
intro 2152
nz 1
law 2154
+ 5 173
= 2156 1925
+ 1 6
= 2158 777
= 6 0
imp 2159 2160
+ 1 148
= 2162 13
= 148 5
imp 2163 2164
all 2165
spec 46 173 413
spec 2166 0 2167
spec 2161 5 2168
+ 17 6
= 2170 1
+ 148 5
= 2172 1
= 1 2003
add0 5
law 2175
refl 1925
law 2177
subst 2174 1925 5 2176 2178
subst 2173 5 1925 2179 413
+ 51 13
= 1 2172
+ 51 17
+ 2183 5
= 2184 1
+ 51 18
= 2186 196
= 25 42
spec 15 5 413
spec 2188 1 2189
refl 1953
law 2191
subst 2187 8 13 2190 2192
+ 2183 1
+ 51 25
= 2194 2195
spec 1955 5 1956
spec 2196 1 2197
subst 2185 1953 2181 2193 2198
= 2172 13
= 148 1
spec 2188 51 2189
+ 17 51
= 1 2203
= 2203 1
s 2003
= 2206 173
refl 1926
law 2208
subst 2207 1925 5 2176 2209
addS 5 0
law 2211
subst 2205 1926 6 2210 2212
refl 1921
law 2214
subst 2204 1921 6 2213 2215
subst 2201 1921 459 2202 2216
refl 7
law 2218
subst 2200 6 459 2217 2219
subst 2173 1952 2181 2199 2220
subst 2182 7 2181 2221 2219
+ 5 196
+ 17 459
= 2224 1
+ 17 196
= 2226 2195
+ 101 8
+ 5 102
= 2228 2229
all 2230
spec 34 5 413
spec 2231 51 2232
spec 2227 1 2233
subst 2225 1953 2181 2193 2234
= 2170 25
refl 2156
law 2237
subst 2236 173 196 1939 2238
subst 2171 2223 2181 2235 2239
subst 2171 2181 7 2222 2240
subst 2171 7 1925 2180 2241
mp 2157 2169 2242
mp 2107 2155 2243
mp 83 413 2244
intro 2245
gen 2246
mp 159 413 2247
intro 2248
dne 2249
intro 2250
gen 2251
mp 162 2153 2252
intro 2253
spec 1225 1 413
+ 233 5
= 2256 173
= 1 124
refl 25
law 2259
subst 2258 25 5 413 2260
subst 531 5 25 2261 533
= 2256 1
+ 51 42
s 25
s 124
= 1 2266
= 2266 1
+ 42 51
+ 5 101
+ 2270 51
= 2271 1
+ 1 2183
= 2223 1953
spec 34 1 413
spec 33 51 2275
spec 2274 17 2276
+ 1 2203
+ 5 1962
= 2279 8
= 102 1886
spec 15 17 413
spec 2281 51 2282
refl 2278
law 2284
subst 2280 2203 2183 2283 2285
+ 2270 1
= 2287 2229
spec 23 1 413
spec 22 17 2289
spec 2288 51 2290
subst 2272 2278 2273 2286 2291
subst 2272 2273 2264 2277 2292
s 42
= 1 2271
+ 42 0
s 2296
+ 2270 0
s 2298
= 2299 173
add0 42
law 2301
refl 2297
law 2303
subst 2300 2296 42 2302 2304
addS 42 0
law 2306
subst 2272 2297 2294 2305 2307
refl 2269
law 2309
subst 2295 2269 2294 2308 2310
= 2266 173
spec 2281 1 2282
refl 2265
law 2314
subst 2312 25 42 2313 2315
subst 2268 2294 2269 2311 2316
subst 2268 2269 2264 2293 2317
subst 2267 2265 2264 2318 2315
+ 1945 5
= 2320 1
+ 51 124
= 2322 196
refl 2195
law 2324
subst 2323 25 42 2313 2325
= 1946 1895
spec 1955 17 1956
spec 2327 1 2328
subst 2321 2195 2264 2326 2329
= 2256 13
= 233 1
= 1 1962
= 1962 1
= 1968 173
refl 2206
law 2336
subst 2335 2003 17 2005 2337
addS 17 0
law 2339
subst 2334 2206 148 2338 2340
refl 2203
law 2342
subst 2333 2203 148 2341 2343
subst 2332 2203 2183 2283 2344
refl 149
law 2346
subst 2331 148 2183 2345 2347
subst 2263 2194 2264 2330 2348
subst 2263 2264 2265 2319 2349
subst 2257 25 5 2262 2350
mp 150 2255 2351
intro 2352
mp 1227 413 2353
intro 2354
gen 2355
mp 96 413 2356
intro 2357
dne 2358
intro 2359
gen 2360
gen 2361
mp 156 2254 2362
intro 2363
= 609 135
imp 2365 83
all 2366
imp 2367 83
* 603 116
+ 2369 1
= 2370 608
imp 2371 83
all 2372
imp 2373 83
* 5 101
+ 2375 567
+ 608 2376
= 2377 135
spec 2372 2376 413
* 17 116
+ 2380 64
+ 2369 2381
= 2382 765
+ 212 5
+ 603 17
= 1 2385
refl 2384
law 2387
subst 2386 2384 116 413 2388
subst 1360 116 2384 2389 1362
* 2385 5
+ 2380 2391
+ 2369 2392
* 2385 1
= 2393 2394
= 1 1896
refl 102
law 2397
subst 2396 102 17 413 2398
subst 874 17 102 2399 876
= 2393 1
* 101 212
+ 2375 2402
+ 1423 2403
+ 64 2404
* 2384 102
* 2385 1896
= 1 2407
= 2407 1
+ 5 212
* 2410 1886
+ 17 603
+ 5 116
* 2412 2413
= 2414 1
+ 64 2375
+ 1423 2402
+ 2416 2417
* 5 17
+ 2419 2380
* 5 603
* 116 603
+ 2421 2422
+ 2420 2423
= 2424 1
+ 2375 2417
+ 64 2426
+ 2380 2423
+ 2419 2428
+ 2419 1
= 2429 2430
+ 2421 1
+ 2380 2432
+ 2380 1
+ 2421 2434
= 2433 2435
+ 2402 8
+ 2402 1
+ 5 2438
= 2437 2439
all 2440
spec 34 2375 413
spec 2441 1423 2442
spec 2436 2402 2443
refl 2427
law 2445
subst 2431 2426 2404 2444 2446
+ 2420 1
+ 2419 2434
= 2448 2449
* 17 101
+ 2451 5
+ 2452 1
+ 2451 8
= 2453 2454
all 2455
spec 23 64 413
spec 2456 2375 2457
spec 2450 2417 2458
subst 2425 2427 2405 2447 2459
* 5 1886
* 212 1886
+ 2461 2462
* 17 2413
* 603 2413
+ 2464 2465
= 2466 1
+ 2416 2462
+ 2420 2465
= 2469 2448
= 2465 1
* 212 1
+ 2472 608
+ 662 2369
= 2474 1
+ 1423 608
+ 2421 2369
= 2477 2432
* 603 1
* 1 603
= 2479 2480
spec 66 212 413
spec 2481 101 2482
refl 2476
law 2484
subst 2478 608 2402 2483 2485
+ 1 2369
= 2474 2487
spec 2481 1 2482
refl 2473
law 2490
subst 2488 2472 1423 2489 2491
subst 2475 2476 2417 2486 2492
* 603 8
+ 662 2479
= 2494 2495
* 643 8
* 643 1
+ 1000 2498
= 2497 2499
all 2500
spec 74 212 413
spec 2501 1 2502
spec 2496 101 2503
subst 2471 2473 2417 2493 2504
refl 2468
law 2506
subst 2470 2462 2417 2505 2507
+ 1 2465
= 2466 2509
= 2464 1
+ 59 2375
+ 69 2380
+ 1 2380
= 2513 2514
= 70 814
spec 66 5 413
spec 2516 1 2517
refl 2512
law 2519
subst 2515 59 64 2518 2520
* 101 8
+ 137 325
= 2522 2523
all 2524
spec 74 5 413
spec 2525 1 2526
spec 72 101 2527
subst 2511 2512 2416 2521 2528
refl 2463
law 2530
subst 2510 2461 2416 2529 2531
subst 2467 2468 2418 2508 2532
* 2412 1
+ 70 2479
= 2534 2535
* 124 1
+ 325 59
= 2537 2538
all 2539
spec 80 5 413
spec 2540 212 2541
spec 2536 1886 2542
subst 2415 2463 2418 2533 2543
subst 2415 2418 2405 2460 2544
* 2410 102
* 2412 1896
= 2547 2534
refl 2546
law 2549
subst 2548 102 1886 1901 2550
* 1 1896
= 2407 2552
+ 1 603
= 1210 2554
spec 15 212 413
spec 2555 5 2556
refl 2406
law 2558
subst 2553 2384 2410 2557 2559
subst 2409 2546 2411 2551 2560
subst 2409 2411 2405 2545 2561
subst 2408 2406 2405 2562 2559
+ 1423 2375
+ 64 2564
+ 2402 2565
+ 2421 2380
+ 2419 2567
+ 2422 2568
= 2569 1
+ 2402 2564
+ 64 2571
+ 2422 2567
+ 2419 2573
= 2574 2430
= 2573 1
+ 2402 2375
+ 1423 2577
+ 2422 2380
+ 2421 2579
= 2580 2432
+ 2422 1
+ 1 2422
= 2582 2583
spec 15 2402 413
spec 2584 2375 2585
refl 2578
law 2587
subst 2581 2577 2403 2586 2588
+ 2422 2432
+ 2421 2582
= 2590 2591
* 212 643
+ 2593 8
+ 2593 1
+ 5 2595
= 2594 2596
all 2597
spec 34 2402 413
spec 2598 1423 2599
spec 2592 2375 2600
subst 2576 2578 2404 2589 2601
refl 2572
law 2603
subst 2575 2571 2404 2602 2604
+ 2422 2430
+ 2419 2582
= 2606 2607
spec 2598 64 2599
spec 2608 2564 2609
subst 2570 2572 2405 2605 2610
* 2384 1
+ 2375 2612
+ 2402 2613
+ 2422 2392
= 2615 2582
= 2392 1
+ 64 1423
+ 2375 2618
+ 2419 2421
+ 2380 2620
= 2621 1
+ 2375 1423
+ 64 2623
+ 2380 2421
+ 2419 2625
= 2626 2430
= 2434 2514
spec 15 2375 413
spec 2628 1423 2629
refl 2624
law 2631
subst 2627 2623 2564 2630 2632
+ 2380 2430
= 2634 2449
spec 2441 64 2442
spec 2635 1423 2636
subst 2622 2624 2565 2633 2637
= 2392 2434
= 2391 1
* 2410 1
* 2412 5
= 2642 1
+ 59 2472
+ 69 662
= 2645 1
+ 64 2472
+ 2419 662
= 2648 2430
refl 2647
law 2650
subst 2649 2472 1423 2489 2651
+ 1 662
= 2645 2653
refl 2644
law 2655
subst 2654 59 64 2518 2656
subst 2646 2647 2618 2652 2657
spec 2536 1 2542
subst 2643 2644 2618 2658 2659
= 2391 64
refl 2612
law 2662
subst 2661 2384 2410 2557 2663
subst 2640 2641 2618 2660 2664
refl 2613
law 2666
subst 2639 2612 2618 2665 2667
subst 2617 2619 2565 2638 2668
refl 2614
law 2670
subst 2616 2613 2565 2669 2671
+ 1 2392
= 2393 2673
+ 608 2613
refl 2675
law 2676
subst 2674 608 2402 2483 2677
subst 2401 2614 2566 2672 2678
subst 2401 2566 2405 2611 2679
subst 2401 2405 2406 2563 2680
subst 2395 102 17 2400 2681
subst 2383 2384 116 2390 2682
mp 2378 2379 2683
intro 2684
mp 2374 413 2685
intro 2686
gen 2687
mp 105 413 2688
intro 2689
dne 2690
mp 2368 413 2691
intro 2692
gen 2693
mp 120 413 2694
intro 2695
dne 2696
intro 2697
intro 2698
gen 2699
gen 2700
gen 2701
gen 2702
mp 147 2364 2703
intro 2704
+ 212 101
+ 2706 1
= 2707 122
imp 2708 83
all 2709
imp 2710 83
+ 603 116
+ 2712 1
= 2713 2706
imp 2714 83
all 2715
imp 2716 83
+ 2706 8
= 2718 122
spec 2715 8 413
+ 2712 18
= 2721 1886
+ 2385 1
= 2721 2723
= 2721 1
+ 101 212
+ 5 2726
+ 1 2727
+ 2384 102
+ 2385 1896
= 1 2730
= 2730 1
+ 2410 1886
+ 2412 2413
= 2734 1
+ 1 2726
+ 5 2736
spec 2231 1 2232
spec 32 2726 2738
+ 212 1886
+ 5 2740
+ 603 2413
+ 17 2742
= 2743 25
= 2742 1
+ 1 2706
+ 5 2712
= 2747 8
spec 2555 101 2556
refl 2746
law 2750
subst 2748 2706 2726 2749 2751
+ 603 8
+ 5 1210
= 2753 2754
+ 643 8
+ 643 1
+ 5 2757
= 2756 2758
all 2759
spec 34 212 413
spec 2760 1 2761
spec 2755 101 2762
subst 2745 2746 2736 2752 2763
refl 2741
law 2765
subst 2744 2740 2736 2764 2766
+ 2412 1
+ 17 1210
= 2768 2769
+ 124 1
= 2771 2228
all 2772
spec 23 5 413
spec 2773 212 2774
spec 2770 1886 2775
subst 2735 2741 2737 2767 2776
subst 2735 2737 2728 2739 2777
+ 2410 102
+ 2412 1896
= 2780 2768
refl 2779
law 2782
subst 2781 102 1886 1901 2783
+ 1 1896
= 2730 2785
refl 2729
law 2787
subst 2786 2384 2410 2557 2788
subst 2732 2779 2733 2784 2789
subst 2732 2733 2728 2778 2790
subst 2731 2729 2728 2791 2788
+ 2726 13
+ 116 603
+ 5 17
+ 2794 2795
= 2796 1
+ 1 2410
+ 101 2798
+ 5 2412
+ 116 2800
= 2801 1
+ 101 2410
+ 1 2803
+ 116 2412
+ 5 2805
= 2806 8
+ 116 25
+ 17 117
= 2808 2809
spec 1911 5 1912
spec 2810 212 2811
refl 2804
law 2813
subst 2807 2803 2727 2812 2814
+ 116 8
+ 5 117
= 2816 2817
spec 1911 1 1912
spec 2818 2410 2819
subst 2802 2804 2728 2815 2820
+ 212 13
+ 101 2822
+ 603 2795
+ 116 2824
= 2825 117
= 2824 1
+ 1 2384
+ 5 2385
= 2829 8
refl 2828
law 2831
subst 2830 2384 2410 2557 2832
spec 2755 5 2762
subst 2827 2828 2798 2833 2834
refl 2823
law 2836
subst 2826 2822 2798 2835 2837
+ 2794 1
+ 116 1210
= 2839 2840
+ 2384 1
= 2842 1908
all 2843
spec 23 101 413
spec 2844 212 2845
spec 2841 13 2846
subst 2797 2823 2799 2838 2847
subst 2797 2799 2728 2821 2848
+ 2726 8
+ 2794 18
= 2851 2839
refl 2850
law 2853
subst 2852 8 13 2190 2854
+ 1 18
= 2721 2856
refl 2718
law 2858
subst 2857 2706 2726 2749 2859
subst 2725 2850 2793 2855 2860
subst 2725 2793 2728 2849 2861
subst 2725 2728 2729 2792 2862
subst 2724 102 17 2400 2863
subst 2722 2384 116 2390 2864
mp 2719 2720 2865
intro 2866
mp 2717 413 2867
intro 2868
gen 2869
mp 105 413 2870
intro 2871
dne 2872
mp 2711 413 2873
intro 2874
gen 2875
mp 120 413 2876
intro 2877
dne 2878
intro 2879
intro 2880
gen 2881
gen 2882
gen 2883
gen 2884
mp 134 2705 2885
intro 2886
= 117 17
imp 2888 83
all 2889
imp 2890 83
= 2816 17
spec 1207 8 413
+ 212 18
= 2894 1
= 2894 13
+ 212 17
= 1 2897
refl 1896
law 2899
subst 2898 1896 101 413 2900
subst 800 101 1896 2901 802
+ 1 2413
+ 1896 1
+ 2897 5
= 1 2905
= 2905 1
+ 2413 1
+ 17 212
+ 2909 5
= 2910 1
+ 5 1347
spec 32 116 2738
+ 17 2384
= 2914 25
= 1205 1350
spec 15 116 413
spec 2916 1 2917
refl 2817
law 2919
subst 2915 117 1347 2918 2920
+ 2909 1
+ 17 1205
= 2922 2923
spec 2773 116 2774
spec 2924 1 2925
subst 2911 2817 2912 2921 2926
subst 2911 2912 2903 2913 2927
= 2905 13
spec 2916 5 2917
refl 2904
law 2931
subst 2929 1896 2413 2930 2932
subst 2907 2908 2903 2928 2933
subst 2906 2904 2903 2934 2932
+ 116 13
+ 212 2795
= 2937 1
+ 5 2897
= 2939 8
refl 2785
law 2941
subst 2940 1896 2413 2930 2942
all 2755
spec 34 116 413
spec 2944 1 2945
spec 1910 5 2946
subst 2938 2785 2903 2943 2947
= 2894 1205
refl 2816
law 2950
subst 2949 8 13 2190 2951
subst 2895 2936 2903 2948 2952
subst 2895 2903 2904 2935 2953
subst 2896 1896 101 2902 2954
subst 2895 102 17 2400 2955
mp 2892 2893 2956
intro 2957
mp 1209 413 2958
intro 2959
gen 2960
mp 105 413 2961
intro 2962
dne 2963
mp 2891 413 2964
intro 2965
gen 2966
mp 105 413 2967
intro 2968
dne 2969
intro 2970
intro 2971
gen 2972
gen 2973
gen 2974
mp 115 2887 2975
intro 2976
= 1925 1
spec 95 0 413
= 2003 1
subst 2980 5 1 413 2176
mp 2978 2979 2981
intro 2982
intro 2983
gen 2984
gen 2985
mp 100 2977 2986
intro 2987
spec 89 1 413
spec 3 1 413
mp 3 2989 2990
intro 2991
gen 2992
mp 92 2988 2993
intro 2994
= 777 1
spec 84 0 413
mp 2996 2997 1929
intro 2998
gen 2999
mp 87 2995 3000
intro 3001
+ 101 17
* 3003 5
= 3004 1
* 1 18
* 5 3003
= 3007 1
+ 814 64
+ 2375 2419
= 3010 1
+ 70 64
+ 137 2419
= 3013 293
spec 66 1 413
spec 65 5 3015
refl 3012
law 3017
subst 3014 64 59 3016 3018
+ 1 2419
= 3010 3020
spec 65 17 3015
refl 3009
law 3023
subst 3021 814 70 3022 3024
subst 3011 3012 77 3019 3025
* 5 102
+ 2375 59
= 3027 3028
spec 73 17 513
spec 3029 5 3030
subst 3008 3009 77 3026 3031
* 3003 1
* 1 3003
= 3033 3034
spec 66 18 413
spec 3035 1 3036
subst 3005 3006 77 3032 3037
gen 3038
gen 3039
gen 3040
mp 81 3002 3041
intro 3042
* 17 2156
* 17 173
+ 69 3045
= 3044 3046
imp 72 3047
all 3048
* 5 777
* 5 0
+ 59 3051
= 3050 3052
ind 72
* 17 1925
= 3055 1
= 69 1
+ 59 0
+ 69 0
= 3059 315
* 17 0
= 1 3061
mul0 5
law 3063
refl 3051
law 3065
subst 3062 3051 0 3064 3066
refl 3058
law 3068
subst 3060 0 3051 3067 3069
= 1 3059
add0 59
law 3072
subst 3071 3058 59 3073 3069
subst 3057 3058 3052 3070 3074
= 3055 70
refl 3050
law 3077
subst 3076 777 1 1929 3078
subst 3056 59 3052 3075 3079
mp 3053 3054 3080
* 101 2170
= 3082 1
* 17 9
s 18
* 101 3085
= 3086 1
+ 68 17
* 101 18
+ 3089 101
= 3090 1
+ 71 17
+ 279 137
+ 3093 101
= 3094 1
+ 70 17
+ 69 3096
+ 137 101
+ 279 3098
= 3099 280
* 101 6
= 1 3101
mulS 17 1
law 3103
refl 3045
law 3105
subst 3102 3045 3096 3104 3106
refl 3097
law 3108
subst 3100 3096 3045 3107 3109
+ 3093 1
+ 279 293
= 3111 3112
+ 939 1
+ 239 8
= 3114 3115
all 3116
spec 23 69 413
spec 3117 70 3118
spec 3113 17 3119
subst 3095 3097 3046 3110 3120
= 3090 1886
refl 3088
law 3123
subst 3122 68 71 413 3124
subst 3091 3092 3046 3121 3125
mulS 17 8
law 3127
subst 3087 3088 3046 3126 3128
= 3082 325
addS 5 1
law 3131
refl 3044
law 3133
subst 3130 2156 9 3132 3134
subst 3083 3084 3046 3129 3135
intro 3136
gen 3137
mp 3049 3081 3138
gen 3139
gen 3140
mp 75 3043 3141
intro 3142
* 5 173
* 173 5
= 3144 3145
imp 65 3146
all 3147
* 1 0
= 3149 48
ind 65
= 3051 1
mul0 1
law 3153
subst 3152 0 48 810 3154
mp 3150 3151 3155
* 17 6
= 3157 1
+ 59 5
+ 69 17
= 3160 1
+ 64 5
* 6 17
= 1 3163
spec 62 1 413
spec 61 5 3165
refl 3145
law 3167
subst 3164 3145 3162 3166 3168
= 3160 42
refl 3159
law 3171
subst 3170 59 64 413 3172
subst 3161 3162 3145 3169 3173
mulS 5 1
law 3175
subst 3158 3159 3145 3174 3176
intro 3177
gen 3178
mp 3148 3156 3179
gen 3180
mp 67 3143 3181
intro 3182
* 6 173
+ 3144 173
= 3184 3185
imp 61 3186
all 3187
* 173 0
+ 3149 0
= 3189 3190
ind 61
* 6 0
= 3193 1
+ 3051 0
= 1 3195
add0 3149
law 3197
refl 3190
law 3199
subst 3196 3190 3149 3198 3200
= 1 3051
refl 3149
law 3203
subst 3202 3149 0 3154 3204
subst 748 3149 3190 3201 3205
mul0 173
law 3207
subst 3194 0 3190 3206 3208
mp 3191 3192 3209
* 148 6
= 3211 1
+ 58 6
+ 1244 148
= 3214 1
+ 60 6
+ 69 5
+ 3217 148
= 3218 1
+ 60 5
s 3220
+ 3217 17
s 3222
= 3223 1
+ 3159 1
s 3225
+ 3160 5
s 3227
= 3228 1
+ 3159 173
+ 3160 6
= 3231 2158
= 1 3157
refl 3144
law 3234
subst 3233 3144 3159 3176 3235
refl 3230
law 3237
subst 3232 3159 3144 3236 3238
= 1 3231
addS 3159 1
law 3241
subst 3240 3230 3226 3242 3238
subst 3229 3230 3185 3239 3243
= 3223 173
+ 3217 1
+ 315 5
= 3246 3247
+ 279 5
+ 3249 1
+ 280 5
= 3250 3251
all 3252
spec 29 59 413
spec 3253 1 3254
spec 3248 5 3255
refl 3221
law 3257
subst 3245 3220 3225 3256 3258
subst 3224 3226 3185 3244 3259
addS 60 5
law 3261
subst 3219 3221 3185 3260 3262
= 3214 2162
refl 3213
law 3265
subst 3264 58 60 413 3266
subst 3215 3216 3185 3263 3267
mulS 6 1
law 3269
subst 3212 3213 3185 3268 3270
intro 3271
gen 3272
mp 3188 3210 3273
gen 3274
mp 63 3183 3275
intro 3276
* 51 173
= 3278 173
imp 56 3279
all 3280
* 51 0
= 3282 0
ind 56
mul0 51
law 3285
mp 3283 3284 3286
* 51 6
= 3288 1
+ 55 51
+ 442 51
= 3291 1
+ 55 0
s 3293
+ 442 0
s 3295
= 3296 1
s 55
s 442
= 3299 173
refl 3298
law 3301
subst 3300 55 1 413 3302
= 3296 173
add0 55
law 3305
refl 3294
law 3307
subst 3304 3293 55 3306 3308
subst 3297 3298 173 3303 3309
addS 55 0
law 3311
subst 3292 3294 173 3310 3312
mulS 51 1
law 3314
subst 3289 3290 173 3313 3315
intro 3316
gen 3317
mp 3281 3287 3318
mp 57 3277 3319
intro 3320
= 494 1
+ 3149 1
+ 3051 5
= 3324 1
= 3324 13
refl 3323
law 3327
subst 3326 3149 0 3154 3328
subst 3325 2 1 2990 3329
mulS 1 0
law 3331
subst 3322 3323 1 3330 3332
gen 3333
mp 54 3321 3334
intro 3335
* 0 173
= 3337 0
imp 49 3338
all 3339
* 0 0
= 3341 0
ind 49
mul0 0
law 3344
mp 3342 3343 3345
* 0 6
= 3347 1
+ 48 0
+ 795 0
= 3350 1
add0 48
law 3352
subst 3351 48 0 413 3353
mulS 0 1
law 3355
subst 3348 3349 0 3354 3356
intro 3357
gen 3358
mp 3340 3346 3359
mp 50 3336 3360
intro 3361
= 102 25
imp 3363 933
= 117 8
= 116 5
imp 3365 3366
all 3367
spec 40 17 413
spec 3368 5 3369
spec 3364 1 3370
= 124 1
= 2270 1
spec 14 5 1919
subst 3373 13 8 3374 413
subst 3372 42 8 3375 2313
mp 36 3371 3376
intro 3377
gen 3378
gen 3379
gen 3380
mp 47 3362 3381
intro 3382
+ 17 173
= 3384 2156
imp 3385 37
imp 38 3386
all 3387
= 1925 777
imp 3389 93
ind 38
subst 2980 777 1 1929 413
subst 256 1925 1 3392 2179
intro 3393
mp 3390 3391 3394
= 2265 9
inj 25 8
law 3397
+ 101 6
= 3399 1
subst 3400 2156 9 3132 413
= 1 3399
addS 17 1
law 3403
refl 3384
law 3405
subst 3402 3384 2265 3404 3406
subst 2268 3384 9 3401 3407
mp 3396 3398 3408
mp 36 413 3409
intro 3410
intro 3411
gen 3412
mp 3388 3395 3413
gen 3414
gen 3415
mp 41 3383 3416
intro 3417
+ 101 18
= 3419 1
+ 3003 5
= 3421 1
+ 2795 1
+ 17 101
+ 3424 1
+ 17 102
= 3425 3426
spec 2773 17 2774
spec 3427 1 3428
= 3421 13
spec 2281 5 2282
refl 19
law 3432
subst 3430 18 2795 3431 3433
subst 3422 3423 31 3429 3434
= 1 3421
+ 3003 1
+ 101 25
= 3437 3438
= 2904 2816
all 3440
spec 23 17 413
spec 3441 5 3442
spec 3439 1 3443
subst 3436 19 20 3444 3433
subst 3420 19 31 3435 3445
gen 3446
gen 3447
gen 3448
mp 35 3418 3449
intro 3450
+ 17 13
+ 124 17
= 1 3453
spec 3441 1 3442
spec 2772 5 3455
refl 26
law 3457
subst 3454 26 3452 3456 3458
= 3419 102
refl 20
law 3461
subst 3460 8 13 2190 3462
subst 3420 3452 26 3459 3463
subst 3422 20 26 3464 3444
gen 3465
gen 3466
gen 3467
mp 30 3451 3468
intro 3469
+ 18 173
+ 17 2156
= 3471 3472
imp 21 3473
all 3474
+ 8 0
+ 5 777
= 3476 3477
ind 21
+ 18 0
= 3480 1
= 18 25
= 1 1925
refl 777
law 3484
subst 3483 777 1 1929 3485
refl 8
law 3487
subst 3482 1 777 3486 3488
add0 8
law 3490
subst 3481 8 3477 3489 3491
mp 3478 3479 3492
+ 3003 6
= 3494 1
s 19
s 3421
= 3497 1
s 20
s 3419
= 3500 1
+ 17 9
+ 101 3085
= 3503 102
= 1 2170
subst 3505 2156 9 3132 2238
refl 3502
law 3507
subst 3504 9 2156 3506 3508
= 1 3503
addS 17 8
law 3511
subst 3510 3502 3499 3512 3508
subst 3501 3502 3472 3509 3513
= 3497 173
refl 3496
law 3516
subst 3515 19 20 413 3517
subst 3498 3499 3472 3514 3518
addS 18 1
law 3520
subst 3495 3496 3472 3519 3521
intro 3522
gen 3523
mp 3475 3493 3524
gen 3525
gen 3526
mp 24 3470 3527
intro 3528
+ 173 5
= 2156 3530
imp 14 3531
all 3532
= 777 2
ind 14
+ 0 5
= 1 3536
refl 2
law 3538
subst 3537 2 1 2990 3539
subst 2978 1 2 3540 1929
mp 3534 3535 3541
= 3085 1
s 13
+ 6 17
= 1 3545
spec 11 1 413
spec 10 5 3547
refl 3530
law 3549
subst 3546 3530 3544 3548 3550
= 3085 173
refl 9
law 3553
subst 3552 8 13 413 3554
subst 3543 3544 3530 3551 3555
subst 2171 9 3530 3556 3132
intro 3557
gen 3558
mp 3533 3542 3559
gen 3560
mp 16 3529 3561
intro 3562
+ 6 173
s 2156
= 3564 3565
imp 10 3566
all 3567
+ 173 0
= 3569 1924
ind 10
+ 6 0
= 3572 1
subst 2109 1 777 3486 2132
add0 173
law 3575
subst 3573 173 1924 3574 3576
mp 3570 3571 3577
+ 148 6
= 3579 1
s 7
s 2172
= 3582 1
s 9
s 3085
= 3585 173
refl 3584
law 3587
subst 3586 9 2156 3506 3588
= 3582 173
refl 3581
law 3591
subst 3590 7 9 413 3592
subst 3583 3584 3565 3589 3593
addS 6 1
law 3595
subst 3580 3581 3565 3594 3596
intro 3597
gen 3598
mp 3568 3578 3599
gen 3600
mp 12 3563 3601
intro 3602
+ 0 173
= 3604 173
imp 3 3605
all 3606
+ 0 0
= 3608 0
ind 3
add0 0
law 3611
mp 3609 3610 3612
+ 0 6
= 3614 1
s 2
s 3536
= 3617 173
refl 3616
law 3619
subst 3618 2 1 413 3620
addS 0 1
law 3622
subst 3615 3616 173 3621 3623
intro 3624
gen 3625
mp 3607 3613 3626
mp 4 3603 3627"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (n1 + n1)) → False)) → False) → (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 * (Nat.succ (Nat.succ 0))) = n0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (n1 + n1))) → (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0))))) → ((n1 * (Nat.succ (Nat.succ 0))) = n0))))) :=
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
