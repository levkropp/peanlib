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
+ 3 0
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
imp 211 207
imp 215 221
all 222
all 223
all 224
imp 215 211
imp 207 226
all 227
all 228
all 229
= 67 5
imp 231 80
all 232
imp 233 80
+ 5 17
= 67 235
imp 236 80
all 237
imp 238 80
imp 234 239
imp 239 234
hyp
= 67 17
imp 243 80
all 244
imp 245 80
* 123 1
= 247 5
imp 248 80
all 249
imp 250 80
= 247 18
imp 252 80
all 253
imp 254 80
= 247 17
imp 256 80
all 257
imp 258 80
imp 255 259
imp 251 260
all 261
spec 224 5 242
spec 262 1 263
spec 222 5 264
spec 83 5 242
mp 246 265 266
mp 239 267 242
intro 268
mp 241 242 269
imp 251 255
imp 259 271
all 272
spec 229 5 242
spec 273 1 274
spec 227 5 275
mp 234 276 242
mp 246 277 266
intro 278
mp 240 270 279
intro 280
gen 281
gen 282
intro 283
+ 108 17
= 247 285
imp 286 80
all 287
imp 288 80
v n5
* 290 1
+ 123 108
= 291 292
imp 293 80
all 294
imp 295 80
* 123 8
= 297 285
spec 294 8 242
* 290 18
= 300 1
* 123 5
+ 302 247
* 290 17
* 290 5
+ 304 305
= 306 1
+ 108 247
+ 123 305
= 309 124
refl 308
law 311
subst 310 247 17 242 312
+ 1 305
= 306 314
refl 303
law 316
subst 315 302 108 242 317
subst 307 308 285 313 318
* 290 25
+ 304 291
= 320 321
v n6
* 323 8
* 323 5
* 323 1
+ 325 326
= 324 327
all 328
spec 71 123 242
spec 329 5 330
spec 322 1 331
subst 301 303 285 319 332
mp 298 299 333
intro 334
mp 296 242 335
intro 336
gen 337
mp 258 242 338
intro 339
dne 340
mp 289 242 341
intro 342
gen 343
mp 206 242 344
intro 345
dne 346
intro 347
intro 348
gen 349
gen 350
gen 351
mp 230 284 352
intro 353
= 203 235
imp 355 80
all 356
imp 357 80
imp 255 251
imp 259 359
= 291 17
imp 361 80
all 362
imp 363 80
= 291 18
imp 365 80
all 366
imp 367 80
= 291 5
imp 369 80
all 370
imp 371 80
imp 368 372
imp 364 373
all 374
spec 219 17 242
spec 375 1 376
spec 360 5 377
mp 215 378 242
= 25 42
spec 15 5 242
spec 380 1 381
subst 251 8 13 382 242
mp 358 379 383
intro 384
intro 385
gen 386
gen 387
gen 388
mp 225 354 389
intro 390
= 291 108
imp 392 80
all 393
imp 394 80
+ 292 1
= 396 123
imp 397 80
all 398
imp 399 80
= 17 0
= 326 5
imp 402 80
all 403
imp 404 80
= 1 108
refl 17
law 407
subst 406 17 0 242 408
spec 88 123 242
subst 405 0 17 409 410
intro 411
= 109 0
imp 413 80
all 414
imp 415 80
spec 201 17 242
+ 108 123
+ 418 1
+ 0 123
= 419 420
imp 421 80
all 422
imp 423 80
+ 123 5
+ 425 1
+ 0 5
= 426 427
imp 428 80
all 429
imp 430 80
= 124 0
imp 432 80
all 433
imp 434 80
imp 431 435
+ 290 5
+ 437 1
= 438 18
imp 439 80
all 440
imp 441 80
+ 290 1
= 443 17
imp 444 80
all 445
imp 446 80
imp 442 447
all 448
spec 150 17 242
spec 449 0 450
spec 436 108 451
= 396 420
imp 453 80
all 454
imp 455 80
= 419 292
imp 457 80
all 458
imp 459 80
+ 123 290
+ 461 1
+ 290 123
= 462 463
imp 464 80
all 465
imp 466 80
+ 463 1
= 468 5
imp 469 80
all 470
imp 471 80
= 462 5
imp 473 80
all 474
imp 475 80
imp 472 476
imp 467 477
+ 0 108
+ 290 323
+ 480 1
= 481 17
imp 482 80
all 483
imp 484 80
= 481 5
imp 486 80
all 487
imp 488 80
imp 104 489
imp 485 490
all 491
+ 17 108
spec 121 493 242
spec 492 285 494
spec 478 479 495
= 493 285
= 418 1
imp 498 476
spec 106 493 242
spec 499 285 500
= 1 292
+ 1 123
= 124 503
spec 15 108 242
spec 504 17 505
refl 285
law 507
subst 502 285 493 506 508
mp 497 501 509
mp 460 496 510
= 124 420
imp 512 80
all 513
imp 514 80
= 468 290
imp 516 80
all 517
imp 518 80
= 443 5
imp 520 80
all 521
imp 522 80
imp 523 472
imp 519 524
+ 323 290
+ 526 1
= 527 17
imp 528 80
all 529
imp 530 80
= 527 5
imp 532 80
all 533
imp 534 80
imp 104 535
imp 531 536
all 537
spec 121 285 242
spec 538 108 539
spec 525 479 540
mp 400 541 242
= 108 479
= 123 1
imp 544 523
spec 106 108 242
spec 545 479 546
= 1 420
spec 3 108 242
refl 479
law 550
subst 548 479 108 549 551
mp 543 547 552
mp 515 542 553
mp 456 511 554
mp 424 452 555
mp 416 417 556
mp 401 412 557
intro 558
+ 305 1
= 560 123
imp 561 80
all 562
imp 563 80
= 396 305
imp 565 80
all 566
imp 567 80
* 323 17
= 468 569
imp 570 80
all 571
imp 572 80
+ 569 1
= 574 5
imp 575 80
all 576
imp 577 80
imp 578 472
imp 573 579
spec 538 247 539
spec 580 108 581
= 285 247
= 292 1
imp 584 472
spec 106 285 242
spec 585 247 586
= 1 305
refl 247
law 589
subst 588 247 285 242 590
mp 583 587 591
mp 568 582 592
+ 304 1
= 594 123
imp 595 80
all 596
imp 597 80
= 560 304
imp 599 80
all 600
imp 601 80
* 323 108
= 574 603
imp 604 80
all 605
imp 606 80
+ 603 1
= 608 5
imp 609 80
all 610
imp 611 80
imp 612 578
imp 607 613
v n7
* 615 108
+ 616 1
= 617 17
imp 618 80
all 619
imp 620 80
= 617 5
imp 622 80
all 623
imp 624 80
imp 104 625
imp 621 626
all 627
spec 121 247 242
spec 628 302 629
spec 614 108 630
= 443 290
imp 632 80
all 633
imp 634 80
+ 323 1
= 636 323
imp 637 80
all 638
imp 639 80
= 574 325
imp 641 80
all 642
imp 643 80
imp 104 644
imp 640 645
+ 615 1
= 647 615
imp 648 80
all 649
imp 650 80
* 615 17
+ 652 1
* 615 5
= 653 654
imp 655 80
all 656
imp 657 80
imp 104 658
imp 651 659
all 660
v n8
+ 662 1
= 663 108
imp 664 80
all 665
imp 666 80
* 662 17
+ 668 1
= 669 131
imp 670 80
all 671
imp 672 80
imp 104 673
imp 667 674
all 675
all 676
spec 140 123 242
spec 677 123 678
spec 661 1 679
spec 646 5 680
spec 93 123 242
mp 635 681 682
imp 117 80
= 8 108
imp 685 80
all 686
imp 687 80
imp 684 688
spec 182 5 242
spec 689 1 690
mp 176 691 242
mp 180 683 692
mp 602 631 693
= 302 108
= 304 1
imp 696 612
spec 106 302 242
spec 697 108 698
mp 695 699 242
mp 598 694 700
mp 564 593 701
mp 400 559 702
mp 395 242 703
intro 704
= 326 123
imp 706 80
all 707
imp 708 80
spec 707 1 242
+ 123 291
= 711 292
+ 1 325
= 713 503
= 325 123
imp 714 715
+ 1 652
= 717 13
= 652 5
imp 718 719
all 720
spec 46 291 242
spec 721 108 722
spec 716 123 723
+ 290 325
= 725 1
+ 603 325
= 727 1
* 323 142
= 729 1
= 729 326
refl 320
law 732
subst 731 25 5 242 733
subst 730 305 292 242 734
= 1 729
* 323 109
+ 603 326
= 737 738
* 615 8
* 615 1
+ 654 741
= 740 742
all 743
spec 71 290 242
spec 744 17 745
spec 739 1 746
subst 736 320 321 747 733
subst 728 320 292 735 748
= 725 713
= 1 603
refl 304
law 752
subst 751 304 123 242 753
refl 711
law 755
subst 750 123 304 754 756
subst 726 321 292 749 757
mp 712 724 758
mp 392 710 759
intro 760
mp 709 242 761
intro 762
gen 763
mp 103 242 764
intro 765
dne 766
mp 395 242 767
intro 768
mp 176 705 769
intro 770
dne 771
mp 395 242 772
intro 773
gen 774
mp 288 242 775
intro 776
dne 777
mp 259 242 778
intro 779
gen 780
mp 206 242 781
intro 782
dne 783
intro 784
intro 785
gen 786
gen 787
gen 788
mp 220 391 789
intro 790
spec 195 1 242
spec 194 0 792
mp 200 793 242
spec 98 1 242
mp 98 794 795
intro 796
gen 797
mp 202 791 798
intro 799
= 153 17
imp 801 80
all 802
imp 803 80
spec 165 5 242
s 108
+ 806 1
= 807 17
imp 808 80
all 809
imp 810 80
= 807 5
imp 812 80
all 813
imp 814 80
imp 104 815
imp 811 816
s 123
+ 818 1
= 819 17
imp 820 80
all 821
imp 822 80
= 819 5
imp 824 80
all 825
imp 826 80
imp 104 827
imp 823 828
all 829
spec 121 6 242
spec 830 1 831
spec 817 5 832
= 17 1
imp 834 80
imp 835 815
imp 117 836
spec 191 5 242
spec 837 1 838
mp 104 839 242
mp 184 840 242
mp 188 833 841
mp 180 842 242
mp 804 805 843
intro 844
dne 845
intro 846
intro 847
gen 848
gen 849
mp 196 800 850
intro 851
spec 174 1 242
mp 168 853 242
= 819 108
imp 855 80
all 856
imp 857 80
spec 856 1 242
+ 818 5
= 860 1
+ 123 17
= 1 862
refl 142
law 864
subst 863 142 17 242 865
subst 406 17 142 866 408
= 860 124
= 1 17
refl 5
law 870
subst 869 5 169 242 871
+ 1 108
+ 51 873
+ 108 169
+ 123 6
= 1 876
= 876 1
+ 51 1
+ 108 879
+ 51 5
+ 123 881
= 882 1
+ 51 109
+ 51 425
= 885 879
spec 504 1 505
refl 884
law 888
subst 886 109 873 887 889
+ 123 879
+ 51 124
= 891 892
+ 290 8
+ 5 443
= 894 895
all 896
spec 34 108 242
spec 897 51 898
spec 893 1 899
subst 883 884 874 890 900
= 876 124
= 6 1
+ 1 51
spec 15 1 242
spec 14 51 905
+ 5 51
= 1 907
= 907 1
+ 1 0
s 910
+ 5 0
s 912
= 913 169
add0 1
law 915
refl 911
law 917
subst 914 910 1 916 918
addS 1 0
law 920
subst 909 911 169 919 921
refl 904
law 923
subst 908 904 169 922 924
subst 903 904 879 906 925
refl 875
law 927
subst 902 169 879 926 928
subst 878 880 874 901 929
subst 877 875 874 930 928
+ 51 108
+ 932 1
+ 51 123
+ 934 5
= 935 1
+ 934 1
= 937 892
+ 881 1
+ 51 8
= 939 940
all 941
spec 23 51 242
spec 942 108 943
spec 938 1 944
subst 936 884 874 890 945
= 860 13
= 818 1
+ 108 51
spec 504 51 505
+ 123 51
= 1 951
= 951 1
+ 108 0
s 954
+ 123 0
s 956
= 957 169
add0 108
law 959
refl 955
law 961
subst 958 954 108 960 962
addS 108 0
law 964
subst 953 955 806 963 965
refl 949
law 967
subst 952 949 806 966 968
subst 948 949 932 950 969
refl 807
law 971
subst 947 806 932 970 972
subst 861 933 874 946 973
subst 861 874 875 931 974
subst 868 169 5 872 975
subst 861 142 17 867 976
mp 808 859 977
intro 978
mp 858 242 979
intro 980
gen 981
mp 172 854 982
intro 983
dne 984
mp 811 242 985
intro 986
= 108 1
= 108 109
= 1 5
refl 1
law 991
subst 990 1 0 242 992
= 1 954
+ 17 0
add0 17
law 996
refl 995
law 998
subst 994 995 17 997 999
subst 989 0 1 993 1000
subst 988 25 5 242 1001
mp 37 242 1002
intro 1003
dne 1004
mp 811 242 1005
intro 1006
mp 168 987 1007
intro 1008
dne 1009
mp 811 242 1010
intro 1011
gen 1012
mp 103 242 1013
intro 1014
dne 1015
intro 1016
intro 1017
gen 1018
gen 1019
mp 192 852 1020
intro 1021
imp 188 80
= 8 152
imp 1024 80
all 1025
imp 1026 80
imp 1023 1027
all 1028
imp 182 1029
all 1030
imp 98 80
imp 1032 200
all 1033
ind 182
mp 98 242 795
intro 1036
dne 1037
intro 1038
gen 1039
mp 1034 1035 1040
= 25 806
imp 1042 80
all 1043
imp 1044 80
= 8 818
imp 1046 80
all 1047
imp 1048 80
spec 159 1 242
spec 158 17 1050
= 124 5
imp 1052 80
all 1053
imp 1054 80
imp 1055 80
= 8 123
imp 1057 80
all 1058
imp 1059 80
imp 1056 1060
spec 1061 1 242
= 819 6
imp 1063 80
all 1064
imp 1065 80
imp 1055 1066
spec 159 17 242
spec 1067 1 1068
mp 117 1069 242
subst 827 169 5 872 1070
mp 811 242 1071
intro 1072
mp 684 1062 1073
mp 688 1051 1074
subst 1049 169 5 872 1075
mp 1045 242 1076
intro 1077
gen 1078
mp 172 854 1079
intro 1080
dne 1081
mp 1027 242 1082
intro 1083
= 8 806
imp 1085 80
all 1086
imp 1087 80
spec 98 6 242
subst 1088 0 1 993 1089
mp 1027 242 1090
intro 1091
mp 168 1084 1092
intro 1093
dne 1094
intro 1095
gen 1096
intro 1097
gen 1098
mp 1031 1041 1099
mp 183 1022 1100
intro 1101
= 169 0
imp 1103 80
= 6 169
imp 1105 80
all 1106
imp 1107 80
imp 1104 1108
imp 174 1109
all 1110
= 0 0
imp 1112 80
= 0 169
imp 1114 80
all 1115
imp 1116 80
imp 1113 1117
ind 174
refl 0
law 1120
mp 1112 242 1121
intro 1122
dne 1123
intro 1124
mp 1118 1119 1125
= 169 169
spec 1106 1 242
refl 169
law 1129
mp 1127 1128 1130
intro 1131
intro 1132
intro 1133
gen 1134
mp 1111 1126 1135
mp 175 1102 1136
intro 1137
nz 1
law 1139
+ 5 169
= 1141 912
+ 1 6
= 1143 910
= 6 0
imp 1144 1145
+ 1 152
= 1147 13
= 152 5
imp 1148 1149
all 1150
spec 46 169 242
spec 1151 0 1152
spec 1146 5 1153
+ 17 6
= 1155 1
+ 152 5
= 1157 1
= 1 995
add0 5
law 1160
refl 912
law 1162
subst 1159 912 5 1161 1163
subst 1158 5 912 1164 242
+ 51 13
= 1 1157
+ 51 17
+ 1168 5
= 1169 1
+ 51 18
= 1171 879
refl 940
law 1173
subst 1172 8 13 382 1174
+ 1168 1
+ 51 25
= 1176 1177
spec 942 5 943
spec 1178 1 1179
subst 1170 940 1166 1175 1180
= 1157 13
= 152 1
spec 380 51 381
+ 17 51
= 1 1185
= 1185 1
s 995
= 1188 169
refl 913
law 1190
subst 1189 912 5 1161 1191
addS 5 0
law 1193
subst 1187 913 6 1192 1194
refl 907
law 1196
subst 1186 907 6 1195 1197
subst 1183 907 881 1184 1198
refl 7
law 1200
subst 1182 6 881 1199 1201
subst 1158 939 1166 1181 1202
subst 1167 7 1166 1203 1201
+ 5 879
+ 17 881
= 1206 1
+ 17 879
= 1208 1177
+ 108 8
+ 5 109
= 1210 1211
all 1212
spec 34 5 242
spec 1213 51 1214
spec 1209 1 1215
subst 1207 940 1166 1175 1216
= 1155 25
refl 1141
law 1219
subst 1218 169 879 926 1220
subst 1156 1205 1166 1217 1221
subst 1156 1166 7 1204 1222
subst 1156 7 912 1165 1223
mp 1142 1154 1224
mp 1103 1140 1225
mp 80 242 1226
intro 1227
gen 1228
mp 163 242 1229
intro 1230
dne 1231
intro 1232
gen 1233
mp 166 1138 1234
intro 1235
= 807 152
imp 1237 80
all 1238
imp 1239 80
spec 1238 1 242
+ 806 5
= 1242 169
= 1 142
refl 25
law 1245
subst 1244 25 5 242 1246
subst 869 5 25 1247 871
= 1242 1
+ 51 42
s 25
s 142
= 1 1252
= 1252 1
+ 42 51
+ 5 108
+ 1256 51
= 1257 1
+ 1 1168
= 1205 940
spec 34 1 242
spec 33 51 1261
spec 1260 17 1262
+ 1 1185
+ 5 949
= 1265 8
= 109 873
spec 15 17 242
spec 1267 51 1268
refl 1264
law 1270
subst 1266 1185 1168 1269 1271
+ 1256 1
= 1273 1211
spec 23 1 242
spec 22 17 1275
spec 1274 51 1276
subst 1258 1264 1259 1272 1277
subst 1258 1259 1250 1263 1278
s 42
= 1 1257
+ 42 0
s 1282
+ 1256 0
s 1284
= 1285 169
add0 42
law 1287
refl 1283
law 1289
subst 1286 1282 42 1288 1290
addS 42 0
law 1292
subst 1258 1283 1280 1291 1293
refl 1255
law 1295
subst 1281 1255 1280 1294 1296
= 1252 169
spec 1267 1 1268
refl 1251
law 1300
subst 1298 25 42 1299 1301
subst 1254 1280 1255 1297 1302
subst 1254 1255 1250 1279 1303
subst 1253 1251 1250 1304 1301
+ 932 5
= 1306 1
+ 51 142
= 1308 879
refl 1177
law 1310
subst 1309 25 42 1299 1311
= 933 884
spec 942 17 943
spec 1313 1 1314
subst 1307 1177 1250 1312 1315
= 1242 13
= 806 1
= 1 949
= 949 1
= 955 169
refl 1188
law 1322
subst 1321 995 17 997 1323
addS 17 0
law 1325
subst 1320 1188 152 1324 1326
refl 1185
law 1328
subst 1319 1185 152 1327 1329
subst 1318 1185 1168 1269 1330
refl 153
law 1332
subst 1317 152 1168 1331 1333
subst 1249 1176 1250 1316 1334
subst 1249 1250 1251 1305 1335
subst 1243 25 5 1248 1336
mp 154 1241 1337
intro 1338
mp 1240 242 1339
intro 1340
gen 1341
mp 103 242 1342
intro 1343
dne 1344
intro 1345
gen 1346
gen 1347
mp 160 1236 1348
intro 1349
spec 126 1 242
+ 109 5
= 1352 18
= 426 109
= 425 108
imp 1354 1355
+ 290 17
+ 1357 1
= 1358 8
= 1357 5
imp 1359 1360
all 1361
spec 40 109 242
spec 1362 17 1363
spec 1356 5 1364
+ 425 17
= 1366 1
+ 1 1256
+ 862 5
= 1 1369
= 1369 1
+ 17 123
+ 1372 5
= 1373 1
+ 5 873
spec 1213 1 1214
spec 32 108 1376
+ 17 425
= 1378 25
refl 1211
law 1380
subst 1379 109 873 887 1381
+ 1372 1
+ 17 124
= 1383 1384
= 143 1210
all 1386
spec 23 5 242
spec 1387 108 1388
spec 1385 1 1389
subst 1374 1211 1375 1382 1390
subst 1374 1375 1368 1377 1391
= 1369 13
spec 504 5 505
refl 143
law 1395
subst 1393 142 1256 1394 1396
subst 1371 1273 1368 1392 1397
subst 1370 143 1368 1398 1396
+ 873 5
+ 5 123
+ 1401 17
= 1402 1
+ 1 142
+ 5 862
= 1405 8
refl 1404
law 1407
subst 1406 142 1256 1394 1408
+ 1401 1
+ 5 124
= 1410 1411
spec 22 108 1275
spec 1412 5 1413
subst 1403 1404 1368 1409 1414
= 1366 42
refl 1352
law 1417
subst 1416 109 873 887 1418
subst 1367 1400 1368 1415 1419
subst 1367 1368 143 1399 1420
subst 1367 143 18 242 1421
mp 1353 1365 1422
mp 110 1351 1423
intro 1424
mp 128 242 1425
intro 1426
gen 1427
mp 146 242 1428
intro 1429
dne 1430
intro 1431
gen 1432
gen 1433
gen 1434
mp 151 1350 1435
intro 1436
* 290 108
+ 1438 1
= 1439 129
imp 1440 80
all 1441
imp 1442 80
* 323 123
+ 1444 1
= 1445 1438
imp 1446 80
all 1447
imp 1448 80
* 5 108
+ 1450 247
+ 1438 1451
= 1452 129
spec 1447 1451 242
* 17 123
+ 1455 61
+ 1444 1456
* 1 108
= 1457 1458
= 1 290
+ 323 17
= 1 1461
refl 437
law 1463
subst 1462 437 123 242 1464
refl 123
law 1466
subst 1460 123 437 1465 1467
* 1461 5
+ 1455 1469
+ 1444 1470
* 1461 1
= 1471 1472
= 1 425
refl 109
law 1475
subst 1474 109 17 242 1476
subst 406 17 109 1477 408
= 1471 1
* 1 290
* 108 290
+ 1450 1481
+ 1480 1482
+ 61 1483
* 437 109
* 1461 425
= 1 1486
= 1486 1
+ 5 290
* 1489 873
+ 17 323
* 1491 1401
= 1492 1
+ 61 1450
+ 1480 1481
+ 1494 1495
* 5 17
+ 1497 1455
* 5 323
* 123 323
+ 1499 1500
+ 1498 1501
= 1502 1
+ 1450 1495
+ 61 1504
+ 1455 1501
+ 1497 1506
+ 1497 1
= 1507 1508
+ 1499 1
+ 1455 1510
+ 1455 1
+ 1499 1512
= 1511 1513
+ 1481 8
+ 1481 1
+ 5 1516
= 1515 1517
all 1518
spec 34 1450 242
spec 1519 1480 1520
spec 1514 1481 1521
refl 1505
law 1523
subst 1509 1504 1483 1522 1524
+ 1498 1
+ 1497 1512
= 1526 1527
* 17 108
+ 1529 5
+ 1530 1
+ 1529 8
= 1531 1532
all 1533
spec 23 61 242
spec 1534 1450 1535
spec 1528 1495 1536
subst 1503 1505 1484 1525 1537
* 5 873
* 290 873
+ 1539 1540
* 17 1401
* 323 1401
+ 1542 1543
= 1544 1
+ 1494 1540
+ 1498 1543
= 1547 1526
= 1543 1
+ 291 1438
+ 325 1444
= 1551 1
+ 1480 1438
+ 1499 1444
= 1554 1510
* 1 323
= 326 1556
spec 63 290 242
spec 1557 108 1558
refl 1553
law 1560
subst 1555 1438 1481 1559 1561
+ 1 1444
= 1551 1563
spec 1557 1 1558
refl 1550
law 1566
subst 1564 291 1480 1565 1567
subst 1552 1553 1495 1562 1568
spec 744 1 745
spec 328 108 1570
subst 1549 1550 1495 1569 1571
refl 1546
law 1573
subst 1548 1540 1495 1572 1574
+ 1 1543
= 1544 1576
= 1542 1
+ 56 1450
+ 66 1455
+ 1 1455
= 1580 1581
* 1 17
= 67 1583
spec 63 5 242
spec 1584 1 1585
refl 1579
law 1587
subst 1582 56 61 1586 1588
* 108 8
+ 131 203
= 1590 1591
all 1592
spec 71 5 242
spec 1593 1 1594
spec 69 108 1595
subst 1578 1579 1494 1589 1596
refl 1541
law 1598
subst 1577 1539 1494 1597 1599
subst 1545 1546 1496 1575 1600
* 1491 1
+ 67 326
= 1602 1603
* 142 1
+ 203 56
= 1605 1606
all 1607
spec 77 5 242
spec 1608 290 1609
spec 1604 873 1610
subst 1493 1541 1496 1601 1611
subst 1493 1496 1484 1538 1612
* 1489 109
* 1491 425
= 1615 1602
refl 1614
law 1617
subst 1616 109 873 887 1618
* 1 425
= 1486 1620
+ 1 323
= 636 1622
spec 15 290 242
spec 1623 5 1624
refl 1485
law 1626
subst 1621 437 1489 1625 1627
subst 1488 1614 1490 1619 1628
subst 1488 1490 1484 1613 1629
subst 1487 1485 1484 1630 1627
+ 1480 1450
+ 61 1632
+ 1481 1633
+ 1499 1455
+ 1497 1635
+ 1500 1636
= 1637 1
+ 1481 1632
+ 61 1639
+ 1500 1635
+ 1497 1641
= 1642 1508
= 1641 1
+ 1481 1450
+ 1480 1645
+ 1500 1455
+ 1499 1647
= 1648 1510
+ 1500 1
+ 1 1500
= 1650 1651
spec 15 1481 242
spec 1652 1450 1653
refl 1646
law 1655
subst 1649 1645 1482 1654 1656
+ 1500 1510
+ 1499 1650
= 1658 1659
* 290 615
+ 1661 8
+ 1661 1
+ 5 1663
= 1662 1664
all 1665
spec 34 1481 242
spec 1666 1480 1667
spec 1660 1450 1668
subst 1644 1646 1483 1657 1669
refl 1640
law 1671
subst 1643 1639 1483 1670 1672
+ 1500 1508
+ 1497 1650
= 1674 1675
spec 1666 61 1667
spec 1676 1632 1677
subst 1638 1640 1484 1673 1678
* 437 1
+ 1450 1680
+ 1481 1681
+ 1500 1470
= 1683 1650
= 1470 1
+ 61 1480
+ 1450 1686
+ 1497 1499
+ 1455 1688
= 1689 1
+ 1450 1480
+ 61 1691
+ 1455 1499
+ 1497 1693
= 1694 1508
= 1512 1581
spec 15 1450 242
spec 1696 1480 1697
refl 1692
law 1699
subst 1695 1691 1632 1698 1700
+ 1455 1508
= 1702 1527
spec 1519 61 1520
spec 1703 1480 1704
subst 1690 1692 1633 1701 1705
= 1470 1512
= 1469 1
* 1489 1
* 1491 5
= 1710 1
+ 56 291
+ 66 325
= 1713 1
+ 61 291
+ 1497 325
= 1716 1508
refl 1715
law 1718
subst 1717 291 1480 1565 1719
= 1713 713
refl 1712
law 1722
subst 1721 56 61 1586 1723
subst 1714 1715 1686 1720 1724
spec 1604 1 1610
subst 1711 1712 1686 1725 1726
= 1469 61
refl 1680
law 1729
subst 1728 437 1489 1625 1730
subst 1708 1709 1686 1727 1731
refl 1681
law 1733
subst 1707 1680 1686 1732 1734
subst 1685 1687 1633 1706 1735
refl 1682
law 1737
subst 1684 1681 1633 1736 1738
+ 1 1470
= 1471 1740
+ 1438 1681
refl 1742
law 1743
subst 1741 1438 1481 1559 1744
subst 1479 1682 1634 1739 1745
subst 1479 1634 1484 1679 1746
subst 1479 1484 1485 1631 1747
subst 1473 109 17 1478 1748
subst 1459 437 123 1468 1749
mp 1453 1454 1750
intro 1751
mp 1449 242 1752
intro 1753
gen 1754
mp 112 242 1755
intro 1756
dne 1757
mp 1443 242 1758
intro 1759
gen 1760
mp 127 242 1761
intro 1762
dne 1763
intro 1764
intro 1765
gen 1766
gen 1767
gen 1768
gen 1769
mp 141 1437 1770
intro 1771
= 124 17
imp 1773 80
all 1774
imp 1775 80
= 443 108
imp 1777 80
all 1778
imp 1779 80
+ 123 8
= 1781 17
spec 1778 8 242
+ 290 18
= 1784 1
= 1784 13
= 1 123
= 1 1357
refl 425
law 1789
subst 1788 425 108 242 1790
refl 108
law 1792
subst 1787 108 425 1791 1793
+ 1 1401
+ 1357 5
= 1 1796
= 1796 1
+ 17 290
+ 1799 5
= 1800 1
+ 5 503
spec 32 123 1376
+ 17 437
= 1804 25
+ 1 290
= 443 1806
spec 15 123 242
spec 1807 1 1808
refl 1411
law 1810
subst 1805 124 503 1809 1811
+ 1799 1
+ 17 443
= 1813 1814
spec 1387 123 1388
spec 1815 1 1816
subst 1801 1411 1802 1812 1817
subst 1801 1802 1795 1803 1818
= 1796 13
spec 1807 5 1808
refl 426
law 1822
subst 1820 425 1401 1821 1823
subst 1798 1410 1795 1819 1824
subst 1797 426 1795 1825 1823
+ 123 13
+ 290 235
= 1828 1
+ 1 425
+ 5 1357
= 1831 8
refl 1830
law 1833
subst 1832 425 1401 1821 1834
+ 323 8
+ 5 636
= 1836 1837
all 1838
spec 34 123 242
spec 1839 1 1840
spec 896 5 1841
subst 1829 1830 1795 1835 1842
= 1784 443
refl 1781
law 1845
subst 1844 8 13 382 1846
subst 1785 1827 1795 1843 1847
subst 1785 1795 426 1826 1848
subst 1786 425 108 1794 1849
subst 1785 109 17 1478 1850
mp 1782 1783 1851
intro 1852
mp 1780 242 1853
intro 1854
gen 1855
mp 112 242 1856
intro 1857
dne 1858
mp 1776 242 1859
intro 1860
gen 1861
mp 112 242 1862
intro 1863
dne 1864
intro 1865
intro 1866
gen 1867
gen 1868
gen 1869
mp 122 1772 1870
intro 1871
= 912 1
spec 102 0 242
= 995 1
subst 1875 5 1 242 1161
mp 1873 1874 1876
intro 1877
intro 1878
gen 1879
gen 1880
mp 107 1872 1881
intro 1882
spec 96 1 242
spec 3 1 242
mp 3 1884 1885
intro 1886
gen 1887
mp 99 1883 1888
intro 1889
= 910 1
spec 91 0 242
mp 1891 1892 916
intro 1893
gen 1894
mp 94 1890 1895
intro 1896
* 1 0
= 1898 0
spec 86 0 242
mul0 1
law 1901
mp 1899 1900 1902
intro 1903
gen 1904
mp 89 1897 1905
intro 1906
spec 81 51 242
spec 53 1 242
mp 53 1908 1909
intro 1910
gen 1911
mp 84 1907 1912
intro 1913
* 285 5
= 1915 1
* 1 18
* 5 285
= 1918 1
+ 1583 61
+ 1450 1497
= 1921 1
+ 67 61
+ 131 1497
+ 131 1
= 1924 1925
spec 63 1 242
spec 62 5 1927
refl 1923
law 1929
subst 1926 61 56 1928 1930
+ 1 1497
= 1921 1932
spec 62 17 1927
refl 1920
law 1935
subst 1933 1583 67 1934 1936
subst 1922 1923 74 1931 1937
* 5 109
+ 1450 56
= 1939 1940
spec 71 1 242
spec 70 17 1942
spec 1941 5 1943
subst 1919 1920 74 1938 1944
* 285 1
* 1 285
= 1946 1947
spec 63 18 242
spec 1948 1 1949
subst 1916 1917 74 1945 1950
gen 1951
gen 1952
gen 1953
mp 78 1914 1954
intro 1955
* 17 1141
* 17 169
+ 66 1958
= 1957 1959
imp 69 1960
all 1961
* 5 910
* 5 0
+ 56 1964
= 1963 1965
ind 69
* 17 912
= 1968 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1972 1973
* 17 0
= 1 1975
mul0 5
law 1977
refl 1964
law 1979
subst 1976 1964 0 1978 1980
refl 1971
law 1982
subst 1974 0 1964 1981 1983
= 1 1972
add0 56
law 1986
subst 1985 1971 56 1987 1983
subst 1970 1971 1965 1984 1988
= 1968 67
refl 1963
law 1991
subst 1990 910 1 916 1992
subst 1969 56 1965 1989 1993
mp 1966 1967 1994
* 108 1155
= 1996 1
* 17 9
s 18
* 108 1999
= 2000 1
+ 65 17
* 108 18
+ 2003 108
= 2004 1
+ 68 17
* 108 17
+ 2007 131
+ 2008 108
= 2009 1
+ 67 17
+ 66 2011
+ 131 108
+ 2007 2013
+ 2007 1
= 2014 2015
* 108 6
= 1 2017
mulS 17 1
law 2019
refl 1958
law 2021
subst 2018 1958 2011 2020 2022
refl 2012
law 2024
subst 2016 2011 1958 2023 2025
+ 2008 1
+ 2007 1925
= 2027 2028
* 123 108
+ 2030 5
+ 2031 1
+ 2030 8
= 2032 2033
all 2034
spec 23 66 242
spec 2035 67 2036
spec 2029 17 2037
subst 2010 2012 1959 2026 2038
= 2004 873
refl 2002
law 2041
subst 2040 65 68 242 2042
subst 2005 2006 1959 2039 2043
mulS 17 8
law 2045
subst 2001 2002 1959 2044 2046
= 1996 203
addS 5 1
law 2049
refl 1957
law 2051
subst 2048 1141 9 2050 2052
subst 1997 1998 1959 2047 2053
intro 2054
gen 2055
mp 1962 1995 2056
gen 2057
gen 2058
mp 72 1956 2059
intro 2060
* 5 169
* 169 5
= 2062 2063
imp 62 2064
all 2065
= 1898 48
ind 62
= 1964 1
* 0 5
= 1 2070
spec 49 1 242
refl 48
law 2073
subst 2071 48 0 2072 2074
subst 2069 0 48 2075 1902
mp 2067 2068 2076
* 17 6
= 2078 1
+ 56 5
+ 66 17
= 2081 1
+ 61 5
* 6 17
= 1 2084
spec 59 1 242
spec 58 5 2086
refl 2063
law 2088
subst 2085 2063 2083 2087 2089
= 2081 42
refl 2080
law 2092
subst 2091 56 61 242 2093
subst 2082 2083 2063 2090 2094
mulS 5 1
law 2096
subst 2079 2080 2063 2095 2097
intro 2098
gen 2099
mp 2066 2077 2100
gen 2101
mp 64 2061 2102
intro 2103
* 6 169
+ 2062 169
= 2105 2106
imp 58 2107
all 2108
* 169 0
+ 1898 0
= 2110 2111
ind 58
* 6 0
= 2114 1
= 0 1
+ 1964 0
= 1 2117
add0 1898
law 2119
refl 2111
law 2121
subst 2118 2111 1898 2120 2122
= 1 1964
refl 1898
law 2125
subst 2124 1898 0 1902 2126
subst 2116 1898 2111 2123 2127
mul0 169
law 2129
subst 2115 0 2111 2128 2130
mp 2112 2113 2131
* 152 6
= 2133 1
+ 55 6
* 152 5
+ 2136 152
= 2137 1
+ 57 6
+ 66 5
+ 2140 152
= 2141 1
+ 57 5
s 2143
+ 2140 17
s 2145
= 2146 1
+ 2080 1
s 2148
+ 2081 5
s 2150
= 2151 1
+ 2080 169
+ 2081 6
= 2154 1143
= 1 2078
refl 2062
law 2157
subst 2156 2062 2080 2097 2158
refl 2153
law 2160
subst 2155 2080 2062 2159 2161
= 1 2154
addS 2080 1
law 2164
subst 2163 2153 2149 2165 2161
subst 2152 2153 2106 2162 2166
= 2146 169
+ 2140 1
+ 1973 5
= 2169 2170
+ 2007 5
+ 2172 1
+ 2015 5
= 2173 2174
all 2175
spec 29 56 242
spec 2176 1 2177
spec 2171 5 2178
refl 2144
law 2180
subst 2168 2143 2148 2179 2181
subst 2147 2149 2106 2167 2182
addS 57 5
law 2184
subst 2142 2144 2106 2183 2185
= 2137 1147
refl 2135
law 2188
subst 2187 55 57 242 2189
subst 2138 2139 2106 2186 2190
mulS 6 1
law 2192
subst 2134 2135 2106 2191 2193
intro 2194
gen 2195
mp 2109 2132 2196
gen 2197
mp 60 2104 2198
intro 2199
* 5 51
= 2201 1
+ 1898 1
+ 1964 5
= 2204 1
= 2204 13
refl 2203
law 2207
subst 2206 1898 0 1902 2208
subst 2205 2 1 1885 2209
mulS 1 0
law 2211
subst 2202 2203 1 2210 2212
gen 2213
mp 54 2200 2214
intro 2215
* 0 169
= 2217 0
imp 49 2218
all 2219
* 0 0
= 2221 0
ind 49
mul0 0
law 2224
mp 2222 2223 2225
* 0 6
= 2227 1
+ 48 0
+ 2070 0
= 2230 1
add0 48
law 2232
subst 2231 48 0 242 2233
mulS 0 1
law 2235
subst 2228 2229 0 2234 2236
intro 2237
gen 2238
mp 2220 2226 2239
mp 50 2216 2240
intro 2241
= 109 25
= 108 17
imp 2243 2244
= 124 8
= 123 5
imp 2246 2247
all 2248
spec 40 17 242
spec 2249 5 2250
spec 2245 1 2251
= 142 1
= 1256 1
spec 14 5 905
subst 2254 13 8 2255 242
subst 2253 42 8 2256 1299
mp 36 2252 2257
intro 2258
gen 2259
gen 2260
gen 2261
mp 47 2242 2262
intro 2263
+ 17 169
= 2265 1141
imp 2266 37
imp 38 2267
all 2268
= 912 910
imp 2270 100
ind 38
subst 1875 910 1 916 242
subst 834 912 1 2273 1164
intro 2274
mp 2271 2272 2275
= 1251 9
inj 25 8
law 2278
+ 108 6
= 2280 1
subst 2281 1141 9 2050 242
= 1 2280
addS 17 1
law 2284
refl 2265
law 2286
subst 2283 2265 1251 2285 2287
subst 1254 2265 9 2282 2288
mp 2277 2279 2289
mp 36 242 2290
intro 2291
intro 2292
gen 2293
mp 2269 2276 2294
gen 2295
gen 2296
mp 41 2264 2297
intro 2298
+ 108 18
= 2300 1
+ 285 5
= 2302 1
+ 235 1
+ 493 1
+ 17 109
= 2305 2306
spec 1387 17 1388
spec 2307 1 2308
= 2302 13
spec 1267 5 1268
refl 19
law 2312
subst 2310 18 235 2311 2313
subst 2303 2304 31 2309 2314
= 1 2302
+ 285 1
+ 108 25
= 2317 2318
= 426 1781
all 2320
spec 23 17 242
spec 2321 5 2322
spec 2319 1 2323
subst 2316 19 20 2324 2313
subst 2301 19 31 2315 2325
gen 2326
gen 2327
gen 2328
mp 35 2299 2329
intro 2330
+ 17 13
+ 142 17
= 1 2333
spec 2321 1 2322
spec 1386 5 2335
refl 26
law 2337
subst 2334 26 2332 2336 2338
= 2300 109
refl 20
law 2341
subst 2340 8 13 382 2342
subst 2301 2332 26 2339 2343
subst 2303 20 26 2344 2324
gen 2345
gen 2346
gen 2347
mp 30 2331 2348
intro 2349
+ 18 169
+ 17 1141
= 2351 2352
imp 21 2353
all 2354
+ 8 0
+ 5 910
= 2356 2357
ind 21
+ 18 0
= 2360 1
= 18 25
= 1 912
refl 910
law 2364
subst 2363 910 1 916 2365
refl 8
law 2367
subst 2362 1 910 2366 2368
add0 8
law 2370
subst 2361 8 2357 2369 2371
mp 2358 2359 2372
+ 285 6
= 2374 1
s 19
s 2302
= 2377 1
s 20
s 2300
= 2380 1
+ 17 9
+ 108 1999
= 2383 109
= 1 1155
subst 2385 1141 9 2050 1220
refl 2382
law 2387
subst 2384 9 1141 2386 2388
= 1 2383
addS 17 8
law 2391
subst 2390 2382 2379 2392 2388
subst 2381 2382 2352 2389 2393
= 2377 169
refl 2376
law 2396
subst 2395 19 20 242 2397
subst 2378 2379 2352 2394 2398
addS 18 1
law 2400
subst 2375 2376 2352 2399 2401
intro 2402
gen 2403
mp 2355 2373 2404
gen 2405
gen 2406
mp 24 2350 2407
intro 2408
+ 169 5
= 1141 2410
imp 14 2411
all 2412
= 910 2
ind 14
= 1 427
refl 2
law 2417
subst 2416 2 1 1885 2418
subst 1873 1 2 2419 916
mp 2414 2415 2420
= 1999 1
s 13
+ 6 17
= 1 2424
spec 11 1 242
spec 10 5 2426
refl 2410
law 2428
subst 2425 2410 2423 2427 2429
= 1999 169
refl 9
law 2432
subst 2431 8 13 242 2433
subst 2422 2423 2410 2430 2434
subst 1156 9 2410 2435 2050
intro 2436
gen 2437
mp 2413 2421 2438
gen 2439
mp 16 2409 2440
intro 2441
+ 6 169
s 1141
= 2443 2444
imp 10 2445
all 2446
+ 169 0
= 2448 911
ind 10
+ 6 0
= 2451 1
subst 1105 1 910 2366 1130
add0 169
law 2454
subst 2452 169 911 2453 2455
mp 2449 2450 2456
+ 152 6
= 2458 1
s 7
s 1157
= 2461 1
s 9
s 1999
= 2464 169
refl 2463
law 2466
subst 2465 9 1141 2386 2467
= 2461 169
refl 2460
law 2470
subst 2469 7 9 242 2471
subst 2462 2463 2444 2468 2472
addS 6 1
law 2474
subst 2459 2460 2444 2473 2475
intro 2476
gen 2477
mp 2447 2457 2478
gen 2479
mp 12 2442 2480
intro 2481
+ 0 169
= 2483 169
imp 3 2484
all 2485
+ 0 0
= 2487 0
ind 3
add0 0
law 2490
mp 2488 2489 2491
+ 0 6
= 2493 1
s 2
s 427
= 2496 169
refl 2495
law 2498
subst 2497 2 1 242 2499
addS 0 1
law 2501
subst 2494 2495 169 2500 2502
intro 2503
gen 2504
mp 2486 2492 2505
mp 4 2482 2506"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((n0 * n2) = (n1 + n0)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = (n1 + n0)) → False)) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, ((n0 * n2) = (n1 + n0))) → (∃ n2 : Nat, ((n0 * n2) = n1))) ∧ ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, ((n0 * n2) = (n1 + n0))))))) :=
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
