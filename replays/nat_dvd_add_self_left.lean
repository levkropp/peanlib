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
+ 0 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
= 2 3
imp 10 6
all 11
imp 12 6
imp 9 13
imp 13 9
imp 15 6
imp 14 16
imp 17 6
all 18
all 19"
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
= 56 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 56 0
imp 85 80
all 86
imp 87 80
all 88
= 8 5
imp 90 80
all 91
imp 92 80
all 93
= 2 5
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
* 123 17
+ 129 1
* 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
+ 108 5
+ 142 1
= 143 18
imp 144 80
all 145
imp 146 80
imp 147 113
all 148
all 149
all 150
s 17
+ 152 1
= 153 6
imp 154 80
all 155
imp 156 80
imp 104 157
all 158
all 159
= 7 5
imp 161 80
all 162
imp 163 80
imp 164 80
all 165
= 1 0
imp 167 80
s 1
= 5 169
imp 170 80
all 171
imp 172 80
imp 168 173
all 174
imp 104 80
= 8 17
imp 177 80
all 178
imp 179 80
imp 176 180
all 181
all 182
imp 100 80
= 153 5
imp 185 80
all 186
imp 187 80
imp 184 188
imp 104 189
all 190
all 191
imp 180 100
imp 104 193
all 194
all 195
= 8 0
imp 197 80
all 198
imp 199 80
imp 200 167
all 201
* 108 1
= 203 17
imp 204 80
all 205
imp 206 80
= 203 18
imp 208 80
all 209
imp 210 80
= 203 5
imp 212 80
all 213
imp 214 80
imp 211 215
imp 207 216
all 217
all 218
all 219
imp 215 211
imp 207 221
all 222
all 223
all 224
= 67 5
imp 226 80
all 227
imp 228 80
= 67 18
imp 230 80
all 231
imp 232 80
imp 229 233
imp 233 229
hyp
= 67 17
imp 237 80
all 238
imp 239 80
= 203 108
imp 241 80
all 242
imp 243 80
= 203 142
imp 245 80
all 246
imp 247 80
imp 248 215
imp 244 249
* 123 1
= 251 17
imp 252 80
all 253
imp 254 80
= 251 18
imp 256 80
all 257
imp 258 80
= 251 5
imp 260 80
all 261
imp 262 80
imp 259 263
imp 255 264
all 265
spec 219 5 236
spec 266 5 267
spec 250 1 268
spec 83 5 236
mp 240 269 270
mp 233 271 236
intro 272
mp 235 236 273
imp 215 248
imp 244 275
imp 263 259
imp 255 277
all 278
spec 224 5 236
spec 279 5 280
spec 276 1 281
mp 240 282 270
mp 229 283 236
intro 284
mp 234 274 285
intro 286
gen 287
gen 288
intro 289
+ 108 17
= 251 291
imp 292 80
all 293
imp 294 80
v n5
* 296 1
+ 123 108
= 297 298
imp 299 80
all 300
imp 301 80
* 123 8
= 303 291
spec 300 8 236
* 296 18
= 306 1
* 123 5
+ 308 251
* 296 17
* 296 5
+ 310 311
= 312 1
+ 108 251
+ 123 311
= 315 124
refl 314
law 317
subst 316 251 17 236 318
+ 1 311
= 312 320
refl 309
law 322
subst 321 308 108 236 323
subst 313 314 291 319 324
* 296 25
+ 310 297
= 326 327
v n6
* 329 8
* 329 5
* 329 1
+ 331 332
= 330 333
all 334
spec 71 123 236
spec 335 5 336
spec 328 1 337
subst 307 309 291 325 338
mp 304 305 339
intro 340
mp 302 236 341
intro 342
gen 343
mp 254 236 344
intro 345
dne 346
mp 295 236 347
intro 348
gen 349
mp 206 236 350
intro 351
dne 352
intro 353
intro 354
gen 355
gen 356
gen 357
mp 225 290 358
intro 359
= 297 108
imp 361 80
all 362
imp 363 80
+ 298 1
= 365 123
imp 366 80
all 367
imp 368 80
= 17 0
= 332 5
imp 371 80
all 372
imp 373 80
= 1 108
refl 17
law 376
subst 375 17 0 236 377
spec 88 123 236
subst 374 0 17 378 379
intro 380
= 109 0
imp 382 80
all 383
imp 384 80
spec 201 17 236
+ 108 123
+ 387 1
+ 0 123
= 388 389
imp 390 80
all 391
imp 392 80
+ 123 5
+ 394 1
+ 0 5
= 395 396
imp 397 80
all 398
imp 399 80
= 124 0
imp 401 80
all 402
imp 403 80
imp 400 404
+ 296 5
+ 406 1
= 407 18
imp 408 80
all 409
imp 410 80
+ 296 1
= 412 17
imp 413 80
all 414
imp 415 80
imp 411 416
all 417
spec 150 17 236
spec 418 0 419
spec 405 108 420
= 365 389
imp 422 80
all 423
imp 424 80
= 388 298
imp 426 80
all 427
imp 428 80
+ 123 296
+ 430 1
+ 296 123
= 431 432
imp 433 80
all 434
imp 435 80
+ 432 1
= 437 5
imp 438 80
all 439
imp 440 80
= 431 5
imp 442 80
all 443
imp 444 80
imp 441 445
imp 436 446
+ 0 108
+ 296 329
+ 449 1
= 450 17
imp 451 80
all 452
imp 453 80
= 450 5
imp 455 80
all 456
imp 457 80
imp 104 458
imp 454 459
all 460
+ 17 108
spec 121 462 236
spec 461 291 463
spec 447 448 464
= 462 291
= 387 1
imp 467 445
spec 106 462 236
spec 468 291 469
= 1 298
+ 1 123
= 124 472
spec 15 108 236
spec 473 17 474
refl 291
law 476
subst 471 291 462 475 477
mp 466 470 478
mp 429 465 479
= 124 389
imp 481 80
all 482
imp 483 80
= 437 296
imp 485 80
all 486
imp 487 80
= 412 5
imp 489 80
all 490
imp 491 80
imp 492 441
imp 488 493
+ 329 296
+ 495 1
= 496 17
imp 497 80
all 498
imp 499 80
= 496 5
imp 501 80
all 502
imp 503 80
imp 104 504
imp 500 505
all 506
spec 121 291 236
spec 507 108 508
spec 494 448 509
mp 369 510 236
= 108 448
= 123 1
imp 513 492
spec 106 108 236
spec 514 448 515
= 1 389
spec 3 108 236
refl 448
law 519
subst 517 448 108 518 520
mp 512 516 521
mp 484 511 522
mp 425 480 523
mp 393 421 524
mp 385 386 525
mp 370 381 526
intro 527
+ 311 1
= 529 123
imp 530 80
all 531
imp 532 80
= 365 311
imp 534 80
all 535
imp 536 80
* 329 17
= 437 538
imp 539 80
all 540
imp 541 80
+ 538 1
= 543 5
imp 544 80
all 545
imp 546 80
imp 547 441
imp 542 548
spec 507 251 508
spec 549 108 550
= 291 251
= 298 1
imp 553 441
spec 106 291 236
spec 554 251 555
= 1 311
refl 251
law 558
subst 557 251 291 236 559
mp 552 556 560
mp 537 551 561
+ 310 1
= 563 123
imp 564 80
all 565
imp 566 80
= 529 310
imp 568 80
all 569
imp 570 80
* 329 108
= 543 572
imp 573 80
all 574
imp 575 80
+ 572 1
= 577 5
imp 578 80
all 579
imp 580 80
imp 581 547
imp 576 582
v n7
* 584 108
+ 585 1
= 586 17
imp 587 80
all 588
imp 589 80
= 586 5
imp 591 80
all 592
imp 593 80
imp 104 594
imp 590 595
all 596
spec 121 251 236
spec 597 308 598
spec 583 108 599
= 412 296
imp 601 80
all 602
imp 603 80
+ 329 1
= 605 329
imp 606 80
all 607
imp 608 80
= 543 331
imp 610 80
all 611
imp 612 80
imp 104 613
imp 609 614
+ 584 1
= 616 584
imp 617 80
all 618
imp 619 80
* 584 17
+ 621 1
* 584 5
= 622 623
imp 624 80
all 625
imp 626 80
imp 104 627
imp 620 628
all 629
v n8
+ 631 1
= 632 108
imp 633 80
all 634
imp 635 80
* 631 17
+ 637 1
= 638 131
imp 639 80
all 640
imp 641 80
imp 104 642
imp 636 643
all 644
all 645
spec 140 123 236
spec 646 123 647
spec 630 1 648
spec 615 5 649
spec 93 123 236
mp 604 650 651
imp 117 80
= 8 108
imp 654 80
all 655
imp 656 80
imp 653 657
spec 182 5 236
spec 658 1 659
mp 176 660 236
mp 180 652 661
mp 571 600 662
= 308 108
= 310 1
imp 665 581
spec 106 308 236
spec 666 108 667
mp 664 668 236
mp 567 663 669
mp 533 562 670
mp 369 528 671
mp 364 236 672
intro 673
= 332 123
imp 675 80
all 676
imp 677 80
spec 676 1 236
+ 123 297
= 680 298
+ 1 331
= 682 472
= 331 123
imp 683 684
+ 1 621
= 686 13
= 621 5
imp 687 688
all 689
spec 46 297 236
spec 690 108 691
spec 685 123 692
+ 296 331
= 694 1
+ 572 331
= 696 1
* 329 142
= 698 1
= 698 332
refl 326
law 701
subst 700 25 5 236 702
subst 699 311 298 236 703
= 1 698
* 329 109
+ 572 332
= 706 707
* 584 8
* 584 1
+ 623 710
= 709 711
all 712
spec 71 296 236
spec 713 17 714
spec 708 1 715
subst 705 326 327 716 702
subst 697 326 298 704 717
= 694 682
= 1 572
refl 310
law 721
subst 720 310 123 236 722
refl 680
law 724
subst 719 123 310 723 725
subst 695 327 298 718 726
mp 681 693 727
mp 361 679 728
intro 729
mp 678 236 730
intro 731
gen 732
mp 103 236 733
intro 734
dne 735
mp 364 236 736
intro 737
mp 176 674 738
intro 739
dne 740
mp 364 236 741
intro 742
gen 743
mp 294 236 744
intro 745
dne 746
mp 255 236 747
intro 748
gen 749
mp 206 236 750
intro 751
dne 752
intro 753
intro 754
gen 755
gen 756
gen 757
mp 220 360 758
intro 759
spec 195 1 236
spec 194 0 761
mp 200 762 236
spec 98 1 236
mp 98 763 764
intro 765
gen 766
mp 202 760 767
intro 768
= 153 17
imp 770 80
all 771
imp 772 80
spec 165 5 236
s 108
+ 775 1
= 776 17
imp 777 80
all 778
imp 779 80
= 776 5
imp 781 80
all 782
imp 783 80
imp 104 784
imp 780 785
s 123
+ 787 1
= 788 17
imp 789 80
all 790
imp 791 80
= 788 5
imp 793 80
all 794
imp 795 80
imp 104 796
imp 792 797
all 798
spec 121 6 236
spec 799 1 800
spec 786 5 801
= 17 1
imp 803 80
imp 804 784
imp 117 805
spec 191 5 236
spec 806 1 807
mp 104 808 236
mp 184 809 236
mp 188 802 810
mp 180 811 236
mp 773 774 812
intro 813
dne 814
intro 815
intro 816
gen 817
gen 818
mp 196 769 819
intro 820
spec 174 1 236
mp 168 822 236
= 788 108
imp 824 80
all 825
imp 826 80
spec 825 1 236
+ 787 5
= 829 1
+ 123 17
= 1 831
refl 142
law 833
subst 832 142 17 236 834
subst 375 17 142 835 377
= 829 124
= 1 17
refl 5
law 839
subst 838 5 169 236 840
+ 1 108
+ 51 842
+ 108 169
+ 123 6
= 1 845
= 845 1
+ 51 1
+ 108 848
+ 51 5
+ 123 850
= 851 1
+ 51 109
+ 51 394
= 854 848
spec 473 1 474
refl 853
law 857
subst 855 109 842 856 858
+ 123 848
+ 51 124
= 860 861
+ 296 8
+ 5 412
= 863 864
all 865
spec 34 108 236
spec 866 51 867
spec 862 1 868
subst 852 853 843 859 869
= 845 124
= 6 1
+ 1 51
spec 15 1 236
spec 14 51 874
+ 5 51
= 1 876
= 876 1
+ 1 0
s 879
+ 5 0
s 881
= 882 169
add0 1
law 884
refl 880
law 886
subst 883 879 1 885 887
addS 1 0
law 889
subst 878 880 169 888 890
refl 873
law 892
subst 877 873 169 891 893
subst 872 873 848 875 894
refl 844
law 896
subst 871 169 848 895 897
subst 847 849 843 870 898
subst 846 844 843 899 897
+ 51 108
+ 901 1
+ 51 123
+ 903 5
= 904 1
+ 903 1
= 906 861
+ 850 1
+ 51 8
= 908 909
all 910
spec 23 51 236
spec 911 108 912
spec 907 1 913
subst 905 853 843 859 914
= 829 13
= 787 1
+ 108 51
spec 473 51 474
+ 123 51
= 1 920
= 920 1
+ 108 0
s 923
+ 123 0
s 925
= 926 169
add0 108
law 928
refl 924
law 930
subst 927 923 108 929 931
addS 108 0
law 933
subst 922 924 775 932 934
refl 918
law 936
subst 921 918 775 935 937
subst 917 918 901 919 938
refl 776
law 940
subst 916 775 901 939 941
subst 830 902 843 915 942
subst 830 843 844 900 943
subst 837 169 5 841 944
subst 830 142 17 836 945
mp 777 828 946
intro 947
mp 827 236 948
intro 949
gen 950
mp 172 823 951
intro 952
dne 953
mp 780 236 954
intro 955
= 108 1
= 108 109
= 1 5
refl 1
law 960
subst 959 1 0 236 961
= 1 923
+ 17 0
add0 17
law 965
refl 964
law 967
subst 963 964 17 966 968
subst 958 0 1 962 969
subst 957 25 5 236 970
mp 37 236 971
intro 972
dne 973
mp 780 236 974
intro 975
mp 168 956 976
intro 977
dne 978
mp 780 236 979
intro 980
gen 981
mp 103 236 982
intro 983
dne 984
intro 985
intro 986
gen 987
gen 988
mp 192 821 989
intro 990
imp 188 80
= 8 152
imp 993 80
all 994
imp 995 80
imp 992 996
all 997
imp 182 998
all 999
imp 98 80
imp 1001 200
all 1002
ind 182
mp 98 236 764
intro 1005
dne 1006
intro 1007
gen 1008
mp 1003 1004 1009
= 25 775
imp 1011 80
all 1012
imp 1013 80
= 8 787
imp 1015 80
all 1016
imp 1017 80
spec 159 1 236
spec 158 17 1019
= 124 5
imp 1021 80
all 1022
imp 1023 80
imp 1024 80
= 8 123
imp 1026 80
all 1027
imp 1028 80
imp 1025 1029
spec 1030 1 236
= 788 6
imp 1032 80
all 1033
imp 1034 80
imp 1024 1035
spec 159 17 236
spec 1036 1 1037
mp 117 1038 236
subst 796 169 5 841 1039
mp 780 236 1040
intro 1041
mp 653 1031 1042
mp 657 1020 1043
subst 1018 169 5 841 1044
mp 1014 236 1045
intro 1046
gen 1047
mp 172 823 1048
intro 1049
dne 1050
mp 996 236 1051
intro 1052
= 8 775
imp 1054 80
all 1055
imp 1056 80
spec 98 6 236
subst 1057 0 1 962 1058
mp 996 236 1059
intro 1060
mp 168 1053 1061
intro 1062
dne 1063
intro 1064
gen 1065
intro 1066
gen 1067
mp 1000 1010 1068
mp 183 991 1069
intro 1070
= 169 0
imp 1072 80
= 6 169
imp 1074 80
all 1075
imp 1076 80
imp 1073 1077
imp 174 1078
all 1079
= 0 0
imp 1081 80
= 0 169
imp 1083 80
all 1084
imp 1085 80
imp 1082 1086
ind 174
refl 0
law 1089
mp 1081 236 1090
intro 1091
dne 1092
intro 1093
mp 1087 1088 1094
= 169 169
spec 1075 1 236
refl 169
law 1098
mp 1096 1097 1099
intro 1100
intro 1101
intro 1102
gen 1103
mp 1080 1095 1104
mp 175 1071 1105
intro 1106
nz 1
law 1108
+ 5 169
= 1110 881
+ 1 6
= 1112 879
= 6 0
imp 1113 1114
+ 1 152
= 1116 13
= 152 5
imp 1117 1118
all 1119
spec 46 169 236
spec 1120 0 1121
spec 1115 5 1122
+ 17 6
= 1124 1
+ 152 5
= 1126 1
= 1 964
add0 5
law 1129
refl 881
law 1131
subst 1128 881 5 1130 1132
subst 1127 5 881 1133 236
+ 51 13
= 1 1126
+ 51 17
+ 1137 5
= 1138 1
+ 51 18
= 1140 848
= 25 42
spec 15 5 236
spec 1142 1 1143
refl 909
law 1145
subst 1141 8 13 1144 1146
+ 1137 1
+ 51 25
= 1148 1149
spec 911 5 912
spec 1150 1 1151
subst 1139 909 1135 1147 1152
= 1126 13
= 152 1
spec 1142 51 1143
+ 17 51
= 1 1157
= 1157 1
s 964
= 1160 169
refl 882
law 1162
subst 1161 881 5 1130 1163
addS 5 0
law 1165
subst 1159 882 6 1164 1166
refl 876
law 1168
subst 1158 876 6 1167 1169
subst 1155 876 850 1156 1170
refl 7
law 1172
subst 1154 6 850 1171 1173
subst 1127 908 1135 1153 1174
subst 1136 7 1135 1175 1173
+ 5 848
+ 17 850
= 1178 1
+ 17 848
= 1180 1149
+ 108 8
+ 5 109
= 1182 1183
all 1184
spec 34 5 236
spec 1185 51 1186
spec 1181 1 1187
subst 1179 909 1135 1147 1188
= 1124 25
refl 1110
law 1191
subst 1190 169 848 895 1192
subst 1125 1177 1135 1189 1193
subst 1125 1135 7 1176 1194
subst 1125 7 881 1134 1195
mp 1111 1123 1196
mp 1072 1109 1197
mp 80 236 1198
intro 1199
gen 1200
mp 163 236 1201
intro 1202
dne 1203
intro 1204
gen 1205
mp 166 1107 1206
intro 1207
= 776 152
imp 1209 80
all 1210
imp 1211 80
spec 1210 1 236
+ 775 5
= 1214 169
= 1 142
refl 25
law 1217
subst 1216 25 5 236 1218
subst 838 5 25 1219 840
= 1214 1
+ 51 42
s 25
s 142
= 1 1224
= 1224 1
+ 42 51
+ 5 108
+ 1228 51
= 1229 1
+ 1 1137
= 1177 909
spec 34 1 236
spec 33 51 1233
spec 1232 17 1234
+ 1 1157
+ 5 918
= 1237 8
= 109 842
spec 15 17 236
spec 1239 51 1240
refl 1236
law 1242
subst 1238 1157 1137 1241 1243
+ 1228 1
= 1245 1183
spec 23 1 236
spec 22 17 1247
spec 1246 51 1248
subst 1230 1236 1231 1244 1249
subst 1230 1231 1222 1235 1250
s 42
= 1 1229
+ 42 0
s 1254
+ 1228 0
s 1256
= 1257 169
add0 42
law 1259
refl 1255
law 1261
subst 1258 1254 42 1260 1262
addS 42 0
law 1264
subst 1230 1255 1252 1263 1265
refl 1227
law 1267
subst 1253 1227 1252 1266 1268
= 1224 169
spec 1239 1 1240
refl 1223
law 1272
subst 1270 25 42 1271 1273
subst 1226 1252 1227 1269 1274
subst 1226 1227 1222 1251 1275
subst 1225 1223 1222 1276 1273
+ 901 5
= 1278 1
+ 51 142
= 1280 848
refl 1149
law 1282
subst 1281 25 42 1271 1283
= 902 853
spec 911 17 912
spec 1285 1 1286
subst 1279 1149 1222 1284 1287
= 1214 13
= 775 1
= 1 918
= 918 1
= 924 169
refl 1160
law 1294
subst 1293 964 17 966 1295
addS 17 0
law 1297
subst 1292 1160 152 1296 1298
refl 1157
law 1300
subst 1291 1157 152 1299 1301
subst 1290 1157 1137 1241 1302
refl 153
law 1304
subst 1289 152 1137 1303 1305
subst 1221 1148 1222 1288 1306
subst 1221 1222 1223 1277 1307
subst 1215 25 5 1220 1308
mp 154 1213 1309
intro 1310
mp 1212 236 1311
intro 1312
gen 1313
mp 103 236 1314
intro 1315
dne 1316
intro 1317
gen 1318
gen 1319
mp 160 1208 1320
intro 1321
spec 126 1 236
+ 109 5
= 1324 18
= 395 109
= 394 108
imp 1326 1327
+ 296 17
+ 1329 1
= 1330 8
= 1329 5
imp 1331 1332
all 1333
spec 40 109 236
spec 1334 17 1335
spec 1328 5 1336
+ 394 17
= 1338 1
+ 1 1228
+ 831 5
= 1 1341
= 1341 1
+ 17 123
+ 1344 5
= 1345 1
+ 5 842
spec 1185 1 1186
spec 32 108 1348
+ 17 394
= 1350 25
refl 1183
law 1352
subst 1351 109 842 856 1353
+ 1344 1
+ 17 124
= 1355 1356
= 143 1182
all 1358
spec 23 5 236
spec 1359 108 1360
spec 1357 1 1361
subst 1346 1183 1347 1354 1362
subst 1346 1347 1340 1349 1363
= 1341 13
spec 473 5 474
refl 143
law 1367
subst 1365 142 1228 1366 1368
subst 1343 1245 1340 1364 1369
subst 1342 143 1340 1370 1368
+ 842 5
+ 5 123
+ 1373 17
= 1374 1
+ 1 142
+ 5 831
= 1377 8
refl 1376
law 1379
subst 1378 142 1228 1366 1380
+ 1373 1
+ 5 124
= 1382 1383
spec 22 108 1247
spec 1384 5 1385
subst 1375 1376 1340 1381 1386
= 1338 42
refl 1324
law 1389
subst 1388 109 842 856 1390
subst 1339 1372 1340 1387 1391
subst 1339 1340 143 1371 1392
subst 1339 143 18 236 1393
mp 1325 1337 1394
mp 110 1323 1395
intro 1396
mp 128 236 1397
intro 1398
gen 1399
mp 146 236 1400
intro 1401
dne 1402
intro 1403
gen 1404
gen 1405
gen 1406
mp 151 1322 1407
intro 1408
* 296 108
+ 1410 1
= 1411 129
imp 1412 80
all 1413
imp 1414 80
* 329 123
+ 1416 1
= 1417 1410
imp 1418 80
all 1419
imp 1420 80
* 5 108
+ 1422 251
+ 1410 1423
= 1424 129
spec 1419 1423 236
* 17 123
+ 1427 61
+ 1416 1428
* 1 108
= 1429 1430
= 1 296
+ 329 17
= 1 1433
refl 406
law 1435
subst 1434 406 123 236 1436
refl 123
law 1438
subst 1432 123 406 1437 1439
* 1433 5
+ 1427 1441
+ 1416 1442
* 1433 1
= 1443 1444
= 1 394
refl 109
law 1447
subst 1446 109 17 236 1448
subst 375 17 109 1449 377
= 1443 1
* 1 296
* 108 296
+ 1422 1453
+ 1452 1454
+ 61 1455
* 406 109
* 1433 394
= 1 1458
= 1458 1
+ 5 296
* 1461 842
+ 17 329
* 1463 1373
= 1464 1
+ 61 1422
+ 1452 1453
+ 1466 1467
* 5 17
+ 1469 1427
* 5 329
* 123 329
+ 1471 1472
+ 1470 1473
= 1474 1
+ 1422 1467
+ 61 1476
+ 1427 1473
+ 1469 1478
+ 1469 1
= 1479 1480
+ 1471 1
+ 1427 1482
+ 1427 1
+ 1471 1484
= 1483 1485
+ 1453 8
+ 1453 1
+ 5 1488
= 1487 1489
all 1490
spec 34 1422 236
spec 1491 1452 1492
spec 1486 1453 1493
refl 1477
law 1495
subst 1481 1476 1455 1494 1496
+ 1470 1
+ 1469 1484
= 1498 1499
* 17 108
+ 1501 5
+ 1502 1
+ 1501 8
= 1503 1504
all 1505
spec 23 61 236
spec 1506 1422 1507
spec 1500 1467 1508
subst 1475 1477 1456 1497 1509
* 5 842
* 296 842
+ 1511 1512
* 17 1373
* 329 1373
+ 1514 1515
= 1516 1
+ 1466 1512
+ 1470 1515
= 1519 1498
= 1515 1
+ 297 1410
+ 331 1416
= 1523 1
+ 1452 1410
+ 1471 1416
= 1526 1482
* 1 329
= 332 1528
spec 63 296 236
spec 1529 108 1530
refl 1525
law 1532
subst 1527 1410 1453 1531 1533
+ 1 1416
= 1523 1535
spec 1529 1 1530
refl 1522
law 1538
subst 1536 297 1452 1537 1539
subst 1524 1525 1467 1534 1540
spec 713 1 714
spec 334 108 1542
subst 1521 1522 1467 1541 1543
refl 1518
law 1545
subst 1520 1512 1467 1544 1546
+ 1 1515
= 1516 1548
= 1514 1
+ 56 1422
+ 66 1427
+ 1 1427
= 1552 1553
* 1 17
= 67 1555
spec 63 5 236
spec 1556 1 1557
refl 1551
law 1559
subst 1554 56 61 1558 1560
* 108 8
+ 131 203
= 1562 1563
all 1564
spec 71 5 236
spec 1565 1 1566
spec 69 108 1567
subst 1550 1551 1466 1561 1568
refl 1513
law 1570
subst 1549 1511 1466 1569 1571
subst 1517 1518 1468 1547 1572
* 1463 1
+ 67 332
= 1574 1575
* 142 1
+ 203 56
= 1577 1578
all 1579
spec 77 5 236
spec 1580 296 1581
spec 1576 842 1582
subst 1465 1513 1468 1573 1583
subst 1465 1468 1456 1510 1584
* 1461 109
* 1463 394
= 1587 1574
refl 1586
law 1589
subst 1588 109 842 856 1590
* 1 394
= 1458 1592
+ 1 329
= 605 1594
spec 15 296 236
spec 1595 5 1596
refl 1457
law 1598
subst 1593 406 1461 1597 1599
subst 1460 1586 1462 1591 1600
subst 1460 1462 1456 1585 1601
subst 1459 1457 1456 1602 1599
+ 1452 1422
+ 61 1604
+ 1453 1605
+ 1471 1427
+ 1469 1607
+ 1472 1608
= 1609 1
+ 1453 1604
+ 61 1611
+ 1472 1607
+ 1469 1613
= 1614 1480
= 1613 1
+ 1453 1422
+ 1452 1617
+ 1472 1427
+ 1471 1619
= 1620 1482
+ 1472 1
+ 1 1472
= 1622 1623
spec 15 1453 236
spec 1624 1422 1625
refl 1618
law 1627
subst 1621 1617 1454 1626 1628
+ 1472 1482
+ 1471 1622
= 1630 1631
* 296 584
+ 1633 8
+ 1633 1
+ 5 1635
= 1634 1636
all 1637
spec 34 1453 236
spec 1638 1452 1639
spec 1632 1422 1640
subst 1616 1618 1455 1629 1641
refl 1612
law 1643
subst 1615 1611 1455 1642 1644
+ 1472 1480
+ 1469 1622
= 1646 1647
spec 1638 61 1639
spec 1648 1604 1649
subst 1610 1612 1456 1645 1650
* 406 1
+ 1422 1652
+ 1453 1653
+ 1472 1442
= 1655 1622
= 1442 1
+ 61 1452
+ 1422 1658
+ 1469 1471
+ 1427 1660
= 1661 1
+ 1422 1452
+ 61 1663
+ 1427 1471
+ 1469 1665
= 1666 1480
= 1484 1553
spec 15 1422 236
spec 1668 1452 1669
refl 1664
law 1671
subst 1667 1663 1604 1670 1672
+ 1427 1480
= 1674 1499
spec 1491 61 1492
spec 1675 1452 1676
subst 1662 1664 1605 1673 1677
= 1442 1484
= 1441 1
* 1461 1
* 1463 5
= 1682 1
+ 56 297
+ 66 331
= 1685 1
+ 61 297
+ 1469 331
= 1688 1480
refl 1687
law 1690
subst 1689 297 1452 1537 1691
= 1685 682
refl 1684
law 1694
subst 1693 56 61 1558 1695
subst 1686 1687 1658 1692 1696
spec 1576 1 1582
subst 1683 1684 1658 1697 1698
= 1441 61
refl 1652
law 1701
subst 1700 406 1461 1597 1702
subst 1680 1681 1658 1699 1703
refl 1653
law 1705
subst 1679 1652 1658 1704 1706
subst 1657 1659 1605 1678 1707
refl 1654
law 1709
subst 1656 1653 1605 1708 1710
+ 1 1442
= 1443 1712
+ 1410 1653
refl 1714
law 1715
subst 1713 1410 1453 1531 1716
subst 1451 1654 1606 1711 1717
subst 1451 1606 1456 1651 1718
subst 1451 1456 1457 1603 1719
subst 1445 109 17 1450 1720
subst 1431 406 123 1440 1721
mp 1425 1426 1722
intro 1723
mp 1421 236 1724
intro 1725
gen 1726
mp 112 236 1727
intro 1728
dne 1729
mp 1415 236 1730
intro 1731
gen 1732
mp 127 236 1733
intro 1734
dne 1735
intro 1736
intro 1737
gen 1738
gen 1739
gen 1740
gen 1741
mp 141 1409 1742
intro 1743
= 124 17
imp 1745 80
all 1746
imp 1747 80
= 412 108
imp 1749 80
all 1750
imp 1751 80
+ 123 8
= 1753 17
spec 1750 8 236
+ 296 18
= 1756 1
= 1756 13
= 1 123
= 1 1329
refl 394
law 1761
subst 1760 394 108 236 1762
refl 108
law 1764
subst 1759 108 394 1763 1765
+ 1 1373
+ 1329 5
= 1 1768
= 1768 1
+ 17 296
+ 1771 5
= 1772 1
+ 5 472
spec 32 123 1348
+ 17 406
= 1776 25
+ 1 296
= 412 1778
spec 15 123 236
spec 1779 1 1780
refl 1383
law 1782
subst 1777 124 472 1781 1783
+ 1771 1
+ 17 412
= 1785 1786
spec 1359 123 1360
spec 1787 1 1788
subst 1773 1383 1774 1784 1789
subst 1773 1774 1767 1775 1790
= 1768 13
spec 1779 5 1780
refl 395
law 1794
subst 1792 394 1373 1793 1795
subst 1770 1382 1767 1791 1796
subst 1769 395 1767 1797 1795
+ 123 13
+ 5 17
+ 296 1800
= 1801 1
+ 1 394
+ 5 1329
= 1804 8
refl 1803
law 1806
subst 1805 394 1373 1793 1807
+ 329 8
+ 5 605
= 1809 1810
all 1811
spec 34 123 236
spec 1812 1 1813
spec 865 5 1814
subst 1802 1803 1767 1808 1815
= 1756 412
refl 1753
law 1818
subst 1817 8 13 1144 1819
subst 1757 1799 1767 1816 1820
subst 1757 1767 395 1798 1821
subst 1758 394 108 1766 1822
subst 1757 109 17 1450 1823
mp 1754 1755 1824
intro 1825
mp 1752 236 1826
intro 1827
gen 1828
mp 112 236 1829
intro 1830
dne 1831
mp 1748 236 1832
intro 1833
gen 1834
mp 112 236 1835
intro 1836
dne 1837
intro 1838
intro 1839
gen 1840
gen 1841
gen 1842
mp 122 1744 1843
intro 1844
= 881 1
spec 102 0 236
= 964 1
subst 1848 5 1 236 1130
mp 1846 1847 1849
intro 1850
intro 1851
gen 1852
gen 1853
mp 107 1845 1854
intro 1855
spec 96 1 236
spec 3 1 236
mp 3 1857 1858
intro 1859
gen 1860
mp 99 1856 1861
intro 1862
= 879 1
spec 91 0 236
mp 1864 1865 885
intro 1866
gen 1867
mp 94 1863 1868
intro 1869
* 1 0
= 1871 0
spec 86 0 236
mul0 1
law 1874
mp 1872 1873 1875
intro 1876
gen 1877
mp 89 1870 1878
intro 1879
spec 81 51 236
spec 53 1 236
mp 53 1881 1882
intro 1883
gen 1884
mp 84 1880 1885
intro 1886
* 291 5
= 1888 1
* 1 18
* 5 291
= 1891 1
+ 1555 61
+ 1422 1469
= 1894 1
+ 67 61
+ 131 1469
+ 131 1
= 1897 1898
spec 63 1 236
spec 62 5 1900
refl 1896
law 1902
subst 1899 61 56 1901 1903
+ 1 1469
= 1894 1905
spec 62 17 1900
refl 1893
law 1908
subst 1906 1555 67 1907 1909
subst 1895 1896 74 1904 1910
* 5 109
+ 1422 56
= 1912 1913
spec 71 1 236
spec 70 17 1915
spec 1914 5 1916
subst 1892 1893 74 1911 1917
* 291 1
* 1 291
= 1919 1920
spec 63 18 236
spec 1921 1 1922
subst 1889 1890 74 1918 1923
gen 1924
gen 1925
gen 1926
mp 78 1887 1927
intro 1928
* 17 1110
* 17 169
+ 66 1931
= 1930 1932
imp 69 1933
all 1934
* 5 879
* 5 0
+ 56 1937
= 1936 1938
ind 69
* 17 881
= 1941 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1945 1946
* 17 0
= 1 1948
mul0 5
law 1950
refl 1937
law 1952
subst 1949 1937 0 1951 1953
refl 1944
law 1955
subst 1947 0 1937 1954 1956
= 1 1945
add0 56
law 1959
subst 1958 1944 56 1960 1956
subst 1943 1944 1938 1957 1961
= 1941 67
refl 1936
law 1964
subst 1963 879 1 885 1965
subst 1942 56 1938 1962 1966
mp 1939 1940 1967
* 108 1124
= 1969 1
* 17 9
s 18
* 108 1972
= 1973 1
+ 65 17
* 108 18
+ 1976 108
= 1977 1
+ 68 17
* 108 17
+ 1980 131
+ 1981 108
= 1982 1
+ 67 17
+ 66 1984
+ 131 108
+ 1980 1986
+ 1980 1
= 1987 1988
* 108 6
= 1 1990
mulS 17 1
law 1992
refl 1931
law 1994
subst 1991 1931 1984 1993 1995
refl 1985
law 1997
subst 1989 1984 1931 1996 1998
+ 1981 1
+ 1980 1898
= 2000 2001
* 123 108
+ 2003 5
+ 2004 1
+ 2003 8
= 2005 2006
all 2007
spec 23 66 236
spec 2008 67 2009
spec 2002 17 2010
subst 1983 1985 1932 1999 2011
= 1977 842
refl 1975
law 2014
subst 2013 65 68 236 2015
subst 1978 1979 1932 2012 2016
mulS 17 8
law 2018
subst 1974 1975 1932 2017 2019
= 1969 203
addS 5 1
law 2022
refl 1930
law 2024
subst 2021 1110 9 2023 2025
subst 1970 1971 1932 2020 2026
intro 2027
gen 2028
mp 1935 1968 2029
gen 2030
gen 2031
mp 72 1929 2032
intro 2033
* 5 169
* 169 5
= 2035 2036
imp 62 2037
all 2038
= 1871 48
ind 62
= 1937 1
* 0 5
= 1 2043
spec 49 1 236
refl 48
law 2046
subst 2044 48 0 2045 2047
subst 2042 0 48 2048 1875
mp 2040 2041 2049
* 17 6
= 2051 1
+ 56 5
+ 66 17
= 2054 1
+ 61 5
* 6 17
= 1 2057
spec 59 1 236
spec 58 5 2059
refl 2036
law 2061
subst 2058 2036 2056 2060 2062
= 2054 42
refl 2053
law 2065
subst 2064 56 61 236 2066
subst 2055 2056 2036 2063 2067
mulS 5 1
law 2069
subst 2052 2053 2036 2068 2070
intro 2071
gen 2072
mp 2039 2050 2073
gen 2074
mp 64 2034 2075
intro 2076
* 6 169
+ 2035 169
= 2078 2079
imp 58 2080
all 2081
* 169 0
+ 1871 0
= 2083 2084
ind 58
* 6 0
= 2087 1
= 0 1
+ 1937 0
= 1 2090
add0 1871
law 2092
refl 2084
law 2094
subst 2091 2084 1871 2093 2095
= 1 1937
refl 1871
law 2098
subst 2097 1871 0 1875 2099
subst 2089 1871 2084 2096 2100
mul0 169
law 2102
subst 2088 0 2084 2101 2103
mp 2085 2086 2104
* 152 6
= 2106 1
+ 55 6
* 152 5
+ 2109 152
= 2110 1
+ 57 6
+ 66 5
+ 2113 152
= 2114 1
+ 57 5
s 2116
+ 2113 17
s 2118
= 2119 1
+ 2053 1
s 2121
+ 2054 5
s 2123
= 2124 1
+ 2053 169
+ 2054 6
= 2127 1112
= 1 2051
refl 2035
law 2130
subst 2129 2035 2053 2070 2131
refl 2126
law 2133
subst 2128 2053 2035 2132 2134
= 1 2127
addS 2053 1
law 2137
subst 2136 2126 2122 2138 2134
subst 2125 2126 2079 2135 2139
= 2119 169
+ 2113 1
+ 1946 5
= 2142 2143
+ 1980 5
+ 2145 1
+ 1988 5
= 2146 2147
all 2148
spec 29 56 236
spec 2149 1 2150
spec 2144 5 2151
refl 2117
law 2153
subst 2141 2116 2121 2152 2154
subst 2120 2122 2079 2140 2155
addS 57 5
law 2157
subst 2115 2117 2079 2156 2158
= 2110 1116
refl 2108
law 2161
subst 2160 55 57 236 2162
subst 2111 2112 2079 2159 2163
mulS 6 1
law 2165
subst 2107 2108 2079 2164 2166
intro 2167
gen 2168
mp 2082 2105 2169
gen 2170
mp 60 2077 2171
intro 2172
* 5 51
= 2174 1
+ 1871 1
+ 1937 5
= 2177 1
= 2177 13
refl 2176
law 2180
subst 2179 1871 0 1875 2181
subst 2178 2 1 1858 2182
mulS 1 0
law 2184
subst 2175 2176 1 2183 2185
gen 2186
mp 54 2173 2187
intro 2188
* 0 169
= 2190 0
imp 49 2191
all 2192
* 0 0
= 2194 0
ind 49
mul0 0
law 2197
mp 2195 2196 2198
* 0 6
= 2200 1
+ 48 0
+ 2043 0
= 2203 1
add0 48
law 2205
subst 2204 48 0 236 2206
mulS 0 1
law 2208
subst 2201 2202 0 2207 2209
intro 2210
gen 2211
mp 2193 2199 2212
mp 50 2189 2213
intro 2214
= 109 25
= 108 17
imp 2216 2217
= 124 8
= 123 5
imp 2219 2220
all 2221
spec 40 17 236
spec 2222 5 2223
spec 2218 1 2224
= 142 1
= 1228 1
spec 14 5 874
subst 2227 13 8 2228 236
subst 2226 42 8 2229 1271
mp 36 2225 2230
intro 2231
gen 2232
gen 2233
gen 2234
mp 47 2215 2235
intro 2236
+ 17 169
= 2238 1110
imp 2239 37
imp 38 2240
all 2241
= 881 879
imp 2243 100
ind 38
subst 1848 879 1 885 236
subst 803 881 1 2246 1133
intro 2247
mp 2244 2245 2248
= 1223 9
inj 25 8
law 2251
+ 108 6
= 2253 1
subst 2254 1110 9 2023 236
= 1 2253
addS 17 1
law 2257
refl 2238
law 2259
subst 2256 2238 1223 2258 2260
subst 1226 2238 9 2255 2261
mp 2250 2252 2262
mp 36 236 2263
intro 2264
intro 2265
gen 2266
mp 2242 2249 2267
gen 2268
gen 2269
mp 41 2237 2270
intro 2271
+ 108 18
= 2273 1
+ 291 5
= 2275 1
+ 1800 1
+ 462 1
+ 17 109
= 2278 2279
spec 1359 17 1360
spec 2280 1 2281
= 2275 13
spec 1239 5 1240
refl 19
law 2285
subst 2283 18 1800 2284 2286
subst 2276 2277 31 2282 2287
= 1 2275
+ 291 1
+ 108 25
= 2290 2291
= 395 1753
all 2293
spec 23 17 236
spec 2294 5 2295
spec 2292 1 2296
subst 2289 19 20 2297 2286
subst 2274 19 31 2288 2298
gen 2299
gen 2300
gen 2301
mp 35 2272 2302
intro 2303
+ 17 13
+ 142 17
= 1 2306
spec 2294 1 2295
spec 1358 5 2308
refl 26
law 2310
subst 2307 26 2305 2309 2311
= 2273 109
refl 20
law 2314
subst 2313 8 13 1144 2315
subst 2274 2305 26 2312 2316
subst 2276 20 26 2317 2297
gen 2318
gen 2319
gen 2320
mp 30 2304 2321
intro 2322
+ 18 169
+ 17 1110
= 2324 2325
imp 21 2326
all 2327
+ 8 0
+ 5 879
= 2329 2330
ind 21
+ 18 0
= 2333 1
= 18 25
= 1 881
refl 879
law 2337
subst 2336 879 1 885 2338
refl 8
law 2340
subst 2335 1 879 2339 2341
add0 8
law 2343
subst 2334 8 2330 2342 2344
mp 2331 2332 2345
+ 291 6
= 2347 1
s 19
s 2275
= 2350 1
s 20
s 2273
= 2353 1
+ 17 9
+ 108 1972
= 2356 109
= 1 1124
subst 2358 1110 9 2023 1192
refl 2355
law 2360
subst 2357 9 1110 2359 2361
= 1 2356
addS 17 8
law 2364
subst 2363 2355 2352 2365 2361
subst 2354 2355 2325 2362 2366
= 2350 169
refl 2349
law 2369
subst 2368 19 20 236 2370
subst 2351 2352 2325 2367 2371
addS 18 1
law 2373
subst 2348 2349 2325 2372 2374
intro 2375
gen 2376
mp 2328 2346 2377
gen 2378
gen 2379
mp 24 2323 2380
intro 2381
+ 169 5
= 1110 2383
imp 14 2384
all 2385
= 879 2
ind 14
= 1 396
refl 2
law 2390
subst 2389 2 1 1858 2391
subst 1846 1 2 2392 885
mp 2387 2388 2393
= 1972 1
s 13
+ 6 17
= 1 2397
spec 11 1 236
spec 10 5 2399
refl 2383
law 2401
subst 2398 2383 2396 2400 2402
= 1972 169
refl 9
law 2405
subst 2404 8 13 236 2406
subst 2395 2396 2383 2403 2407
subst 1125 9 2383 2408 2023
intro 2409
gen 2410
mp 2386 2394 2411
gen 2412
mp 16 2382 2413
intro 2414
+ 6 169
s 1110
= 2416 2417
imp 10 2418
all 2419
+ 169 0
= 2421 880
ind 10
+ 6 0
= 2424 1
subst 1074 1 879 2339 1099
add0 169
law 2427
subst 2425 169 880 2426 2428
mp 2422 2423 2429
+ 152 6
= 2431 1
s 7
s 1126
= 2434 1
s 9
s 1972
= 2437 169
refl 2436
law 2439
subst 2438 9 1110 2359 2440
= 2434 169
refl 2433
law 2443
subst 2442 7 9 236 2444
subst 2435 2436 2417 2441 2445
addS 6 1
law 2447
subst 2432 2433 2417 2446 2448
intro 2449
gen 2450
mp 2420 2430 2451
gen 2452
mp 12 2415 2453
intro 2454
+ 0 169
= 2456 169
imp 3 2457
all 2458
+ 0 0
= 2460 0
ind 3
add0 0
law 2463
mp 2461 2462 2464
+ 0 6
= 2466 1
s 2
s 396
= 2469 169
refl 2468
law 2471
subst 2470 2 1 236 2472
addS 0 1
law 2474
subst 2467 2468 169 2473 2475
intro 2476
gen 2477
mp 2459 2465 2478
mp 4 2455 2479"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 * n2) = (n0 + n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = (n0 + n1)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 * n2) = (n0 + n1))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, ((n0 * n2) = (n0 + n1))))))) :=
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
