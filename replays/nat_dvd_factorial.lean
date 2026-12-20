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
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
v n1
= 10 11
imp 12 6
all 13
imp 14 6
s 1
+ 16 2
* 1 11
s 18
= 17 19
imp 20 6
all 21
imp 22 6
* 2 19
+ 24 1
= 4 25
imp 26 6
all 27
imp 28 6
imp 29 6
imp 23 30
imp 31 6
s 4
+ 33 2
v n6
= 34 35
imp 36 6
all 37
imp 38 6
s 11
+ 40 2
v n3
* 33 42
s 43
= 41 44
imp 45 6
all 46
imp 47 6
v n4
* 2 44
+ 50 11
= 49 51
imp 52 6
all 53
imp 54 6
imp 55 6
imp 48 56
imp 57 6
* 33 11
s 59
+ 60 2
s 33
* 62 42
s 63
= 61 64
imp 65 6
all 66
imp 67 6
* 2 64
+ 69 59
= 49 70
imp 71 6
all 72
imp 73 6
imp 74 6
imp 68 75
imp 76 6
imp 58 77
imp 39 78
all 79
all 80
s 42
+ 82 2
s 49
* 84 11
s 85
= 83 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 42
= 4 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 81 100
imp 101 6
imp 102 6
imp 32 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
* 42 2
= 112 11
imp 113 6
all 114
imp 115 6
imp 111 116
all 117
imp 15 118
imp 9 119
all 120
all 121"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
* 173 5
s 257
+ 258 1
s 173
* 260 117
s 261
= 259 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 257
= 132 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
imp 256 275
imp 241 276
all 277
all 278
imp 237 89
imp 279 280
imp 281 89
imp 282 89
imp 237 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
+ 51 1
= 292 6
imp 293 89
all 294
imp 295 89
all 296
= 292 17
imp 298 89
all 299
imp 300 89
= 292 5
imp 302 89
all 303
imp 304 89
= 292 69
imp 306 89
all 307
imp 308 89
imp 305 309
imp 301 310
all 311
all 312
* 117 1
= 314 17
imp 315 89
all 316
imp 317 89
= 314 69
imp 319 89
all 320
imp 321 89
imp 318 322
all 323
all 324
all 325
imp 178 113
all 327
all 328
= 25 69
imp 330 89
all 331
imp 332 89
imp 305 333
all 334
all 335
= 8 117
imp 337 89
all 338
imp 339 89
= 59 17
imp 341 89
all 342
imp 343 89
imp 340 344
imp 305 345
all 346
imp 126 89
imp 347 348
imp 349 89
imp 350 89
imp 305 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
all 357
s 117
= 7 359
imp 360 89
all 361
imp 362 89
* 359 1
+ 364 5
= 365 17
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
imp 372 89
all 373
imp 374 89
all 375
all 376
* 243 1
+ 378 5
= 379 132
imp 380 89
all 381
imp 382 89
imp 383 89
imp 247 384
imp 385 89
imp 386 256
all 387
all 388
all 389
all 390
imp 256 89
all 392
imp 393 89
all 394
all 395
all 396
imp 305 202
all 398
* 5 5
* 5 400
s 401
= 58 402
imp 403 89
all 404
imp 405 89
imp 305 406
all 407
* 117 17
* 409 59
* 153 70
= 410 411
all 412
all 413
all 414
all 415
= 292 132
imp 417 89
all 418
imp 419 89
= 8 132
imp 421 89
all 422
imp 423 89
v n5
= 59 425
imp 426 89
all 427
imp 428 89
imp 424 429
imp 305 430
all 431
= 25 117
imp 433 89
all 434
imp 435 89
= 7 17
imp 437 89
all 438
imp 439 89
* 173 425
s 441
* 442 5
* 359 425
s 444
* 445 1
s 446
= 443 447
imp 448 89
all 449
imp 450 89
imp 451 89
all 452
imp 453 89
imp 440 454
imp 436 455
imp 432 456
imp 420 457
all 458
all 459
all 460
all 461
s 70
* 5 463
+ 464 1
* 17 465
s 466
s 69
* 468 463
= 467 469
all 470
all 471
all 472
= 59 117
imp 474 89
all 475
imp 476 89
imp 209 477
imp 305 478
all 479
= 7 117
imp 481 89
all 482
imp 483 89
* 6 132
s 485
* 486 1
* 359 132
s 488
* 489 17
s 490
= 487 491
imp 492 89
all 493
imp 494 89
imp 484 495
all 496
imp 497 89
all 498
imp 499 89
imp 480 500
imp 301 501
all 502
all 503
s 364
+ 409 5
* 505 506
+ 17 507
* 1 506
+ 509 17
* 510 359
+ 511 5
= 508 512
all 513
all 514
all 515
all 516
= 174 489
imp 518 89
all 519
imp 520 89
* 1 489
+ 522 17
= 425 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 521 528
imp 529 89
* 489 1
= 531 5
imp 532 89
all 533
imp 534 89
+ 425 5
= 536 523
imp 537 89
all 538
imp 539 89
imp 540 89
imp 521 541
imp 542 89
imp 535 543
imp 530 544
all 545
all 546
all 547
all 548
all 549
= 292 117
imp 551 89
all 552
imp 553 89
= 59 132
imp 555 89
all 556
imp 557 89
imp 340 558
imp 305 559
all 560
= 5 523
imp 562 89
all 563
imp 564 89
imp 565 89
imp 521 566
imp 567 89
= 174 425
imp 569 89
all 570
imp 571 89
v n6
* 173 573
s 574
= 7 575
imp 576 89
all 577
imp 578 89
v n7
* 1 575
+ 581 5
= 580 582
imp 583 89
all 584
imp 585 89
imp 586 89
imp 579 587
imp 588 89
= 117 582
imp 590 89
all 591
imp 592 89
imp 593 89
imp 579 594
imp 595 89
imp 589 596
imp 572 597
all 598
all 599
imp 600 89
imp 568 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 340 606
imp 561 607
imp 554 608
all 609
all 610
all 611
all 612
imp 256 424
all 614
all 615
all 616
all 617
imp 205 440
all 619
all 620
s 132
+ 622 1
s 425
= 623 624
imp 625 89
all 626
imp 627 89
* 622 5
+ 629 117
= 630 425
* 622 1
+ 632 17
= 633 425
imp 634 209
imp 631 635
imp 628 636
all 637
all 638
all 639
all 640
all 641
all 642
= 174 359
imp 644 89
all 645
imp 646 89
+ 364 17
= 648 132
imp 649 89
all 650
imp 651 89
imp 652 89
imp 647 653
imp 654 89
= 365 132
imp 656 89
all 657
imp 658 89
imp 659 89
imp 363 660
imp 661 89
imp 662 109
imp 655 663
all 664
all 665
all 666
all 667
imp 256 386
all 669
all 670
all 671
all 672
= 7 489
imp 674 89
all 675
imp 676 89
+ 522 5
= 425 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 109
imp 530 686
all 687
all 688
all 689
all 690
all 691
= 133 5
imp 693 89
all 694
imp 695 89
* 173 132
s 697
= 7 698
imp 699 89
all 700
imp 701 89
* 1 698
+ 703 5
= 117 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 702 709
imp 710 89
imp 589 711
imp 572 712
all 713
all 714
imp 715 89
all 716
imp 717 89
imp 696 718
imp 347 719
imp 305 720
all 721
all 722
all 723
all 724
+ 359 1
s 629
= 726 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 117
= 17 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
= 174 573
imp 741 89
all 742
imp 743 89
* 173 580
s 745
= 7 746
imp 747 89
all 748
imp 749 89
v n8
* 1 746
+ 752 5
= 751 753
imp 754 89
all 755
imp 756 89
imp 757 89
imp 750 758
imp 759 89
imp 760 256
imp 744 761
all 762
all 763
imp 764 89
imp 740 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
all 773
all 774
all 775
all 776
* 173 751
s 778
= 7 779
imp 780 89
all 781
imp 782 89
v n9
* 1 779
+ 785 5
= 784 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 783 791
imp 792 89
imp 793 589
imp 572 794
all 795
all 796
= 174 117
imp 798 89
all 799
imp 800 89
= 425 704
imp 802 89
all 803
imp 804 89
imp 805 89
imp 702 806
imp 807 89
imp 808 589
imp 801 809
imp 797 810
all 811
all 812
all 813
all 814
all 815
all 816
all 817
imp 744 276
all 819
all 820
imp 740 89
imp 821 822
imp 823 89
imp 824 89
imp 237 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
s 573
= 174 834
imp 835 89
all 836
imp 837 89
imp 838 276
all 839
all 840
* 622 117
s 842
+ 843 1
s 622
* 845 5
s 846
= 844 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 842
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
imp 860 89
imp 841 861
imp 862 89
imp 863 89
imp 237 864
imp 865 89
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 833 872
all 873
all 874
imp 833 89
all 876
imp 877 89
all 878
= 70 5
imp 880 89
all 881
imp 882 89
= 314 5
imp 884 89
all 885
imp 886 89
imp 883 887
imp 318 888
all 889
all 890
all 891
= 726 847
imp 893 89
all 894
imp 895 89
+ 852 117
= 17 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 896 902
imp 903 89
imp 904 89
imp 841 905
imp 906 89
imp 907 89
imp 237 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
= 174 580
imp 917 89
all 918
imp 919 89
imp 920 276
all 921
all 922
* 624 5
s 924
= 726 925
imp 926 89
all 927
imp 928 89
* 1 925
+ 930 117
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 929 936
imp 937 89
imp 938 89
imp 923 939
imp 940 89
imp 941 89
imp 237 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
* 173 1
= 5 951
imp 952 89
imp 950 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 916 958
all 959
all 960
imp 833 883
imp 301 962
all 963
all 964
imp 109 883
all 966
all 967
= 726 224
imp 969 89
all 970
imp 971 89
+ 229 117
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 279 981
imp 982 89
imp 983 89
imp 237 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 1 51
imp 992 993
all 994
= 623 925
imp 996 89
all 997
imp 998 89
+ 930 132
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 999 1005
imp 1006 89
imp 1007 89
imp 923 1008
imp 1009 89
imp 1010 89
imp 237 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 950 109
imp 1019 1020
all 1021
all 1022
all 1023
+ 751 573
= 174 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 276
all 1030
all 1031
+ 573 132
s 1033
* 1034 5
s 1035
= 726 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 117
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
imp 1049 89
imp 1032 1050
imp 1051 89
imp 1052 89
imp 237 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 887
all 1062
all 1063
imp 833 1064
all 1065
all 1066
= 174 751
imp 1068 89
all 1069
imp 1070 89
imp 1071 276
all 1072
all 1073
* 834 5
s 1075
= 623 1076
imp 1077 89
all 1078
imp 1079 89
* 1 1076
+ 1081 132
= 17 1082
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
imp 1080 1087
imp 1088 89
imp 1089 89
imp 1074 1090
imp 1091 89
imp 1092 89
imp 237 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 950 883
imp 1101 1102
all 1103
all 1104
imp 113 1105
all 1106
all 1107
= 726 1076
imp 1109 89
all 1110
imp 1111 89
+ 1081 117
= 17 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
imp 1112 1118
imp 1119 89
imp 1120 89
imp 1074 1121
imp 1122 89
imp 1123 89
imp 237 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
hyp
spec 878 17 1135
* 132 1
= 1137 17
imp 1138 89
all 1139
imp 1140 89
= 1137 5
imp 1142 89
all 1143
imp 1144 89
* 425 1
= 1146 17
imp 1147 89
all 1148
imp 1149 89
= 1146 5
imp 1151 89
all 1152
imp 1153 89
imp 883 1154
imp 1150 1155
* 573 1
= 1157 17
imp 1158 89
all 1159
imp 1160 89
= 1157 5
imp 1162 89
all 1163
imp 1164 89
imp 883 1165
imp 1161 1166
all 1167
spec 891 117 1135
spec 1168 1 1169
spec 1156 5 1170
= 292 425
imp 1172 89
all 1173
imp 1174 89
= 174 784
imp 1176 89
all 1177
imp 1178 89
imp 1179 276
all 1180
all 1181
s 580
* 1183 5
s 1184
= 726 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 117
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1182 1199
imp 1200 89
imp 1201 89
imp 237 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 1154
imp 1175 1211
spec 964 117 1135
spec 1212 1 1213
mp 420 1214 1135
mp 1132 1215 1135
mp 1145 1171 1216
= 623 1185
imp 1218 89
all 1219
imp 1220 89
+ 1190 132
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1221 1227
imp 1228 89
imp 1229 89
imp 1182 1230
imp 1231 89
imp 1232 89
imp 237 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1132 883
imp 1241 1242
v n10
= 174 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 276
all 1249
all 1250
s 751
* 1252 5
s 1253
= 623 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 132
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
imp 1267 89
imp 1251 1268
imp 1269 89
imp 1270 89
imp 237 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1210 883
imp 1279 1280
all 1281
+ 425 1
= 1283 5
imp 1284 89
all 1285
imp 1286 89
v n11
= 174 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 276
all 1293
all 1294
s 784
* 1296 5
s 1297
= 623 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 132
= 17 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 89
imp 1295 1312
imp 1313 89
imp 1314 89
imp 237 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 1102
all 1324
all 1325
imp 1287 1326
spec 1107 117 1135
spec 1327 17 1328
mp 137 1329 1135
spec 1282 1 1330
spec 1243 5 1331
mp 1132 1332 1135
mp 1019 1333 1135
mp 344 1217 1334
mp 1141 1135 1335
intro 1336
gen 1337
mp 1134 1136 1338
intro 1339
dne 1340
intro 1341
gen 1342
intro 1343
intro 1344
gen 1345
gen 1346
intro 1347
+ 784 425
= 174 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 276
all 1354
all 1355
+ 580 117
s 1357
* 1358 5
s 1359
= 623 1360
imp 1361 89
all 1362
imp 1363 89
* 1 1360
+ 1365 132
= 17 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1364 1371
imp 1372 89
imp 1373 89
imp 1356 1374
imp 1375 89
imp 1376 89
imp 237 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
+ 1244 573
= 174 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 276
all 1391
all 1392
+ 751 132
s 1394
* 1395 5
s 1396
= 726 1397
imp 1398 89
all 1399
imp 1400 89
* 1 1397
+ 1402 117
= 17 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1401 1408
imp 1409 89
imp 1410 89
imp 1393 1411
imp 1412 89
imp 1413 89
imp 237 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 1145
+ 1288 573
= 174 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 276
all 1429
all 1430
+ 784 132
s 1432
* 1433 5
s 1434
= 726 1435
imp 1436 89
all 1437
imp 1438 89
* 1 1435
+ 1440 117
= 17 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
imp 1439 1446
imp 1447 89
imp 1448 89
imp 1431 1449
imp 1450 89
imp 1451 89
imp 237 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 1154
all 1461
+ 624 1
= 1463 1185
imp 1464 89
all 1465
imp 1466 89
+ 1190 425
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1467 1473
imp 1474 89
imp 1475 89
imp 1182 1476
imp 1477 89
imp 1478 89
imp 237 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 726 1254
imp 1488 89
all 1489
imp 1490 89
+ 1259 117
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1251 1500
imp 1501 89
imp 1502 89
imp 237 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
v n12
+ 1512 573
= 174 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 276
all 1518
all 1519
+ 1244 132
s 1521
* 1522 5
s 1523
= 726 1524
imp 1525 89
all 1526
imp 1527 89
* 1 1524
+ 1529 117
= 17 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1528 1535
imp 1536 89
imp 1537 89
imp 1520 1538
imp 1539 89
imp 1540 89
imp 237 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 887
all 1550
all 1551
imp 1511 1552
spec 1066 132 1135
spec 1553 17 1554
mp 1487 1555 1135
spec 1462 1 1556
spec 1423 5 1557
imp 572 276
all 1559
all 1560
* 359 5
s 1562
= 1463 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 425
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1576 89
imp 1561 1577
imp 1578 89
imp 1579 89
imp 237 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 1 536
refl 133
law 1590
subst 1589 133 117 1135 1591
subst 1588 117 133 1592 1135
mp 1385 1558 1593
mp 318 1135 1594
intro 1595
gen 1596
mp 136 1135 1597
intro 1598
dne 1599
intro 1600
intro 1601
gen 1602
gen 1603
intro 1604
gen 1605
gen 1606
mp 1108 1348 1607
intro 1608
+ 751 834
= 174 1610
imp 1611 89
all 1612
imp 1613 89
imp 1614 276
all 1615
all 1616
+ 573 622
s 1618
* 1619 5
s 1620
= 726 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 117
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1617 1635
imp 1636 89
imp 1637 89
imp 237 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 887
all 1647
imp 1063 1648
all 1649
+ 580 0
= 174 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 276
all 1656
all 1657
+ 425 0
s 1659
* 1660 5
s 1661
= 726 1662
imp 1663 89
all 1664
imp 1665 89
* 1 1662
+ 1667 117
= 17 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1666 1673
imp 1674 89
imp 1675 89
imp 1658 1676
imp 1677 89
imp 1678 89
imp 237 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 883
all 1688
ind 1063
= 17 1
imp 1691 887
spec 967 5 1135
spec 1692 1 1693
= 1463 1076
imp 1695 89
all 1696
imp 1697 89
+ 1081 425
= 17 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1698 1704
imp 1705 89
imp 1706 89
imp 1074 1707
imp 1708 89
imp 1709 89
imp 237 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1132 1691
imp 1718 1719
imp 1210 109
imp 1241 1721
all 1722
spec 1023 17 1135
spec 1723 5 1724
spec 1720 1 1725
mp 1019 1726 1135
= 623 1563
imp 1728 89
all 1729
imp 1730 89
+ 1568 132
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1731 1737
imp 1738 89
imp 1739 89
imp 1561 1740
imp 1741 89
imp 1742 89
imp 237 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
+ 17 0
add0 17
law 1753
subst 1751 1752 17 1754 1135
mp 950 1727 1755
mp 109 1694 1756
intro 1757
gen 1758
mp 1689 1690 1759
+ 784 580
= 174 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 276
all 1766
all 1767
+ 580 425
s 1769
* 1770 5
s 1771
= 726 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 117
= 17 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
imp 1785 89
imp 1768 1786
imp 1787 89
imp 1788 89
imp 237 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
s 138
* 1798 1
= 5 1799
imp 1800 89
imp 1797 1801
imp 1802 89
imp 1803 89
all 1804
s 1025
= 174 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 276
all 1811
all 1812
s 1034
* 1814 5
s 1815
= 726 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 117
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1829 89
imp 1813 1830
imp 1831 89
imp 1832 89
imp 237 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
s 1761
= 174 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 276
all 1847
all 1848
s 1770
* 1850 5
s 1851
= 726 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 117
= 17 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1865 89
imp 1849 1866
imp 1867 89
imp 1868 89
imp 237 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
+ 1244 751
= 174 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 276
all 1883
all 1884
* 1806 5
s 1886
= 726 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 117
= 17 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
imp 1900 89
imp 1885 1901
imp 1902 89
imp 1903 89
imp 237 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
+ 425 117
s 1913
* 1914 1
= 5 1915
imp 1916 89
imp 1912 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1877 1922
spec 960 140 1135
spec 1923 1 1924
+ 117 6
s 140
+ 132 173
= 1928 1
+ 5 117
+ 51 1930
= 1 1798
= 1798 1
+ 1930 51
+ 17 132
+ 1935 51
= 1936 1
+ 51 117
+ 5 1938
+ 17 292
+ 51 25
= 1940 1941
+ 117 8
+ 5 118
= 1943 1944
all 1945
spec 34 5 1135
spec 1946 51 1947
spec 1942 117 1948
+ 117 51
+ 5 1950
+ 132 51
+ 17 1952
= 1953 25
+ 1 132
= 133 1955
spec 15 117 1135
spec 1956 51 1957
refl 1951
law 1959
subst 1954 1950 1938 1958 1960
+ 1935 1
+ 17 133
= 1962 1963
= 164 1943
all 1965
spec 23 5 1135
spec 1966 117 1967
spec 1964 51 1968
subst 1937 1951 1939 1961 1969
subst 1937 1939 1931 1949 1970
s 1930
= 1 1936
+ 1930 0
s 1974
+ 1935 0
s 1976
= 1977 198
add0 1930
law 1979
refl 1975
law 1981
subst 1978 1974 1930 1980 1982
addS 1930 0
law 1984
subst 1937 1975 1972 1983 1985
refl 1934
law 1987
subst 1973 1934 1972 1986 1988
= 1798 198
spec 1956 5 1957
refl 1927
law 1992
subst 1990 140 1930 1991 1993
subst 1933 1972 1934 1989 1994
subst 1933 1934 1931 1971 1995
subst 1932 1927 1931 1996 1993
+ 51 5
+ 117 1998
+ 51 17
+ 132 2000
= 2001 1
+ 51 140
+ 51 138
= 2004 292
refl 2003
law 2006
subst 2005 140 1930 1991 2007
+ 132 292
+ 51 133
= 2009 2010
+ 425 8
+ 5 1283
= 2012 2013
all 2014
spec 34 117 1135
spec 2015 51 2016
spec 2011 5 2017
subst 2002 2003 1931 2008 2018
= 1928 133
= 173 1
+ 5 51
= 25 42
spec 15 5 1135
spec 2023 51 2024
+ 17 51
= 1 2026
= 2026 1
+ 5 0
s 2029
s 1752
= 2031 198
add0 5
law 2033
refl 2030
law 2035
subst 2032 2029 5 2034 2036
addS 5 0
law 2038
subst 2028 2030 6 2037 2039
refl 2022
law 2041
subst 2027 2022 6 2040 2042
subst 2021 2022 1998 2025 2043
refl 1926
law 2045
subst 2020 6 1998 2044 2046
subst 1929 1999 1931 2019 2047
subst 1929 1931 1927 1997 2048
subst 1751 1926 1927 2049 1135
mp 1841 1925 2050
= 1 17
refl 5
law 2053
subst 2052 5 1799 1135 2054
* 1 1798
* 5 1914
= 2057 1
* 1 17
* 1 132
+ 2059 2060
+ 1 2061
* 1914 5
= 1 2063
= 2063 1
+ 51 1935
* 2066 1
+ 117 425
+ 51 2068
* 2069 5
= 2070 1
* 1935 1
+ 55 2072
* 2068 5
+ 223 2074
= 2075 1
+ 1 2072
+ 5 2074
= 2078 8
= 2074 1
+ 70 1137
* 425 5
+ 153 2082
= 2083 1
+ 2059 1137
* 5 117
+ 2086 2082
+ 2086 1
= 2087 2088
* 1 425
= 1146 2090
spec 66 132 1135
spec 2091 1 2092
refl 2085
law 2094
subst 2089 1137 2060 2093 2095
+ 1 2082
= 2083 2097
* 1 117
= 314 2099
spec 66 17 1135
spec 2100 1 2101
refl 2081
law 2103
subst 2098 70 2059 2102 2104
subst 2084 2085 2061 2096 2105
* 2068 1
+ 314 1146
= 2107 2108
+ 132 5
* 2110 1
+ 1137 59
= 2111 2112
all 2113
spec 80 17 1135
spec 2114 132 2115
spec 2109 1 2116
subst 2080 2081 2061 2106 2117
refl 2077
law 2119
subst 2079 2072 2061 2118 2120
+ 1 2074
= 2075 2122
spec 56 1 1135
refl 2073
law 2125
subst 2123 55 1 2124 2126
subst 2076 2077 2062 2121 2127
* 2069 1
+ 55 2107
= 2129 2130
* 1998 1
+ 55 59
= 2132 2133
all 2134
spec 80 51 1135
spec 2135 1935 2136
spec 2131 1 2137
subst 2071 2073 2062 2128 2138
= 2063 64
= 1914 1
+ 2068 51
= 2142 1
+ 51 132
+ 17 2144
+ 117 292
+ 51 118
= 2146 2147
+ 132 8
+ 5 133
= 2149 2150
all 2151
spec 34 17 1135
spec 2152 51 2153
spec 2148 132 2154
+ 425 51
+ 117 2156
= 2157 118
+ 1 425
= 1283 2159
spec 15 132 1135
spec 2160 51 2161
refl 1953
law 2163
subst 2158 1952 2144 2162 2164
+ 2068 1
+ 117 1283
= 2166 2167
+ 2110 1
= 2169 2149
all 2170
spec 23 17 1135
spec 2171 132 2172
spec 2168 51 2173
subst 2143 1953 2145 2165 2174
subst 2143 2145 2066 2155 2175
s 1935
= 1 2142
+ 2068 0
s 2179
= 2180 198
add0 1935
law 2182
refl 1977
law 2184
subst 2181 1976 1935 2183 2185
addS 1935 0
law 2187
subst 2143 1977 2177 2186 2188
refl 1936
law 2190
subst 2178 1936 2177 2189 2191
= 1914 198
spec 2160 17 2161
refl 1798
law 2195
subst 2193 138 1935 2194 2196
subst 2141 2177 1936 2192 2197
subst 2141 1936 2066 2176 2198
refl 1799
law 2200
subst 2140 1798 2066 2199 2201
subst 2065 2067 2062 2139 2202
subst 2064 1799 2062 2203 2201
* 1 2066
* 5 2069
= 2206 1
* 1 1935
+ 52 2208
* 5 51
* 5 2068
+ 2210 2211
= 2212 1
+ 1 2208
+ 5 2211
= 2215 8
* 5 118
+ 2086 59
= 2217 2218
spec 74 1 1135
spec 73 17 2220
spec 2219 132 2221
refl 2214
law 2223
subst 2216 2208 2061 2222 2224
+ 1 2211
= 2212 2226
spec 53 1 1135
refl 2209
law 2229
subst 2227 52 1 2228 2230
subst 2213 2214 2062 2225 2231
* 5 292
+ 2210 59
= 2233 2234
spec 73 51 2220
spec 2235 1935 2236
subst 2207 2209 2062 2232 2237
= 2057 59
refl 2056
law 2240
subst 2239 1798 2066 2199 2241
subst 2058 2205 2062 2238 2242
subst 2058 2062 1799 2204 2243
= 1146 69
imp 2245 89
all 2246
imp 2247 89
imp 1150 2248
= 1157 69
imp 2250 89
all 2251
imp 2252 89
imp 1161 2253
all 2254
spec 325 117 1135
spec 2255 1 2256
spec 2249 1798 2257
imp 1912 1154
spec 2259 1 1135
mp 1797 2260 1135
mp 1145 2258 2261
subst 1154 2056 1799 2244 2262
subst 1154 1799 5 2055 2263
intro 2264
mp 1800 1135 1135
intro 2266
intro 2267
mp 1802 1135 2268
intro 2269
dne 2270
mp 1800 2265 2271
intro 2272
mp 1797 1135 1135
intro 2274
intro 2275
mp 1802 1135 2276
intro 2277
dne 2278
mp 1797 2273 2279
intro 2280
mp 1803 2281 1135
mp 1141 1135 2282
intro 2283
gen 2284
mp 1805 2051 2285
intro 2286
dne 2287
intro 2288
gen 2289
intro 2290
gen 2291
mp 1650 1760 2292
intro 2293
gen 2294
gen 2295
mp 1067 1609 2296
intro 2297
= 174 1183
imp 2299 89
all 2300
imp 2301 89
imp 2302 276
all 2303
all 2304
s 624
* 2306 5
s 2307
= 623 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 132
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
imp 2321 89
imp 2305 2322
imp 2323 89
imp 2324 89
imp 237 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
= 726 2308
imp 2334 89
all 2335
imp 2336 89
+ 2313 117
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
imp 2345 89
imp 2305 2346
imp 2347 89
imp 2348 89
imp 237 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 109
imp 2333 2358
all 2359
all 2360
imp 1023 2361
all 2362
= 623 224
imp 2364 89
all 2365
imp 2366 89
+ 229 132
= 17 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 2375 89
imp 279 2376
imp 2377 89
imp 2378 89
imp 237 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 992 109
imp 2387 2388
all 2389
all 2390
ind 1023
= 1 5
spec 994 1 1135
mp 992 2394 1135
refl 1
law 2396
subst 2393 1 51 2395 2397
spec 994 5 1135
mp 2387 2399 1135
subst 1691 51 1 2398 2400
intro 2401
intro 2402
gen 2403
gen 2404
mp 2391 2392 2405
= 17 364
imp 2407 89
imp 1132 2408
imp 2409 89
imp 2410 89
all 2411
= 174 1252
imp 2413 89
all 2414
imp 2415 89
imp 2416 276
all 2417
all 2418
s 834
* 2420 5
s 2421
= 726 2422
imp 2423 89
all 2424
imp 2425 89
* 1 2422
+ 2427 117
= 17 2428
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2426 2433
imp 2434 89
imp 2435 89
imp 2419 2436
imp 2437 89
imp 2438 89
imp 237 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
= 5 632
imp 2448 89
imp 1210 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2447 2454
spec 960 17 1135
spec 2455 5 2456
mp 2333 2457 1135
= 17 632
imp 2459 89
imp 1210 2460
imp 2461 89
imp 2462 89
all 2463
= 623 2422
imp 2465 89
all 2466
imp 2467 89
+ 2427 132
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 2419 2477
imp 2478 89
imp 2479 89
imp 237 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
= 174 1296
imp 2489 89
all 2490
imp 2491 89
imp 2492 276
all 2493
all 2494
s 1183
* 2496 5
s 2497
= 726 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 117
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
imp 2511 89
imp 2495 2512
imp 2513 89
imp 2514 89
imp 237 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 624 1
= 5 2524
imp 2525 89
imp 1511 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2523 2531
spec 960 117 1135
spec 2532 5 2533
mp 2488 2534 1135
= 117 17
= 132 1
* 624 17
= 2538 1
= 1 117
mp 2459 1135 1135
intro 2541
intro 2542
mp 2461 1135 2543
intro 2544
dne 2545
refl 17
law 2547
subst 2540 17 632 2546 2548
= 2538 2524
= 1463 1254
imp 2551 89
all 2552
imp 2553 89
+ 1259 425
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 1251 2563
imp 2564 89
imp 2565 89
imp 237 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 1511 1691
imp 2574 2575
= 726 1298
imp 2577 89
all 2578
imp 2579 89
+ 1303 117
= 17 2581
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2580 2586
imp 2587 89
imp 2588 89
imp 1295 2589
imp 2590 89
imp 2591 89
imp 237 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 109
imp 1323 2601
all 2602
spec 2603 5 1135
spec 2576 1 2604
= 117 629
imp 2606 89
imp 1241 2607
mp 1241 1135 1135
intro 2609
intro 2610
mp 2608 1135 2611
intro 2612
dne 2613
mp 1241 2605 2614
mp 1210 1135 1135
intro 2616
intro 2617
mp 2461 1135 2618
intro 2619
dne 2620
mp 1210 2615 2621
refl 629
law 2623
subst 2550 5 1 2622 2624
subst 2539 632 17 2549 2625
mp 2606 1135 1135
intro 2627
intro 2628
mp 2608 1135 2629
intro 2630
dne 2631
subst 2537 629 17 2626 2632
mp 2536 1135 2633
intro 2634
gen 2635
mp 2464 2535 2636
intro 2637
dne 2638
mp 37 1135 2639
intro 2640
gen 2641
mp 2412 2458 2642
intro 2643
dne 2644
intro 2645
intro 2646
gen 2647
gen 2648
intro 2649
gen 2650
mp 2363 2406 2651
mp 1024 2298 2652
intro 2653
= 5 51
= 17 51
* 51 17
s 2657
= 623 2658
imp 2659 89
all 2660
imp 2661 89
* 1 2658
+ 2663 132
= 117 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2662 2669
imp 2670 89
= 7 2658
imp 2672 89
all 2673
imp 2674 89
+ 2663 5
= 117 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2675 2681
imp 2682 89
= 117 1
imp 2683 2684
imp 2671 2685
* 51 117
s 2687
= 174 2688
imp 2689 89
all 2690
imp 2691 89
* 1 2688
+ 2693 17
= 132 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2692 2699
imp 2700 89
= 7 2688
imp 2702 89
all 2703
imp 2704 89
+ 2693 5
= 132 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2705 2711
imp 2712 89
imp 2713 109
imp 2701 2714
all 2715
= 573 523
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 521 2721
imp 2722 89
= 573 678
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 677 2728
imp 2729 89
imp 2730 109
imp 2723 2731
all 2732
all 2733
all 2734
spec 691 5 1135
spec 2735 1 2736
spec 689 0 2737
spec 2716 17 2738
spec 2686 51 2739
mp 980 2740 1135
mp 237 2741 1135
intro 2742
mp 980 1135 1135
intro 2744
intro 2745
mp 982 1135 2746
intro 2747
dne 2748
mp 980 2743 2749
intro 2750
mp 279 1135 1135
intro 2752
intro 2753
mp 982 1135 2754
intro 2755
dne 2756
mp 279 2751 2757
intro 2758
mp 983 1135 1135
intro 2760
intro 2761
mp 985 1135 2762
intro 2763
dne 2764
mp 983 2759 2765
intro 2766
mp 237 1135 1135
intro 2768
intro 2769
mp 985 1135 2770
intro 2771
dne 2772
mp 237 2767 2773
intro 2774
mp 986 2775 1135
mp 2656 1135 2776
intro 2777
gen 2778
mp 988 1135 2779
intro 2780
dne 2781
mp 2655 1135 2782
intro 2783
gen 2784
mp 991 1135 2785
intro 2786
dne 2787
intro 2788
gen 2789
mp 995 2654 2790
intro 2791
spec 92 5 1135
subst 887 5 1 1135 2793
intro 2794
gen 2795
gen 2796
mp 968 2792 2797
intro 2798
= 17 198
imp 2800 89
all 2801
spec 398 5 1135
mp 301 2803 1135
= 17 58
imp 2805 89
imp 833 2806
imp 2807 89
imp 2808 89
all 2809
= 174 624
imp 2811 89
all 2812
imp 2813 89
imp 2814 276
all 2815
all 2816
s 359
* 2818 5
s 2819
= 623 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 132
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
imp 2833 89
imp 2817 2834
imp 2835 89
imp 2836 89
imp 237 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
spec 960 1 1135
spec 959 5 2846
subst 1588 17 198 1135 1135
mp 2845 2847 2848
= 1137 117
imp 2850 89
all 2851
imp 2852 89
spec 2851 1 1135
* 132 5
= 2855 1
subst 2540 17 58 1135 2548
= 2855 64
refl 314
law 2859
subst 2858 117 6 1135 2860
subst 2856 58 17 2857 2861
mp 315 2854 2862
intro 2863
intro 2864
mp 2805 1135 1135
intro 2866
intro 2867
mp 2807 1135 2868
intro 2869
dne 2870
mp 2805 2865 2871
intro 2872
mp 833 1135 1135
intro 2874
intro 2875
mp 2807 1135 2876
intro 2877
dne 2878
mp 833 2873 2879
intro 2880
mp 2808 2881 1135
mp 2853 1135 2882
intro 2883
gen 2884
mp 2810 2849 2885
intro 2886
dne 2887
mp 318 1135 2888
intro 2889
gen 2890
mp 2802 2804 2891
intro 2892
dne 2893
intro 2894
intro 2895
gen 2896
gen 2897
mp 965 2799 2898
intro 2899
imp 2412 89
= 117 632
imp 2902 89
imp 1210 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
s 2538
= 7 2909
imp 2910 89
all 2911
imp 2912 89
* 1 2909
+ 2914 5
= 117 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2913 2920
imp 2921 89
imp 2922 89
all 2923
= 425 249
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 247 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
all 2934
spec 396 5 1135
spec 2935 1 2936
spec 394 117 2937
= 132 2524
imp 2939 89
imp 1511 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
spec 2943 1 1135
= 132 230
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 228 2951
imp 2952 89
= 573 249
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 247 2958
imp 2959 89
= 573 268
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 266 2965
imp 2966 89
imp 2960 2967
imp 1071 2968
all 2969
all 2970
= 174 1076
imp 2972 89
all 2973
imp 2974 89
+ 1081 17
= 132 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2975 2981
imp 2982 89
imp 2983 89
imp 2971 2984
imp 2985 89
imp 2986 89
imp 2953 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
spec 1208 17 1135
= 222 2658
imp 2994 89
all 2995
imp 2996 89
+ 2663 51
= 117 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
* 260 132
s 3006
= 259 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 257
= 425 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
imp 808 3020
imp 920 3021
all 3022
all 3023
imp 3024 2923
imp 3025 89
imp 3026 89
imp 3005 3027
imp 3028 89
spec 2990 5 1135
mp 3005 1135 1135
= 726 1252
imp 3032 89
all 3033
imp 3034 89
= 7 445
imp 3036 89
all 3037
imp 3038 89
* 1 445
+ 3040 5
= 573 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
+ 1563 1
* 2818 425
s 3050
= 3049 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 1562
= 573 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3048 3064
imp 3035 3065
* 260 573
s 3067
= 259 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 257
= 580 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
imp 589 3081
imp 2492 3082
all 3083
spec 3084 5 1135
spec 3066 1 3085
+ 580 1
= 3087 1183
imp 3088 89
all 3089
imp 3090 89
= 726 751
imp 3092 89
all 3093
imp 3094 89
+ 751 1
= 3096 5
imp 3097 89
all 3098
imp 3099 89
= 726 5
imp 3101 89
all 3102
imp 3103 89
imp 3100 3104
imp 3095 3105
= 623 17
imp 3107 89
all 3108
imp 3109 89
= 623 5
imp 3111 89
all 3112
imp 3113 89
imp 113 3114
imp 3110 3115
all 3116
spec 130 6 1135
spec 3117 573 3118
spec 3106 834 3119
mp 920 3120 1135
spec 107 573 1135
mp 3091 3121 3122
mp 2302 3086 3123
mp 808 3124 1135
intro 3125
intro 3126
gen 3127
gen 3128
mp 3024 1135 3129
mp 2922 3130 1135
intro 3131
mp 3026 3031 3132
intro 3133
mp 3029 3030 3134
intro 3135
mp 2992 2993 3136
intro 3137
mp 1210 1135 3138
+ 925 1
* 2306 17
s 3141
= 3140 3142
imp 3143 89
all 3144
imp 3145 89
* 1 3142
+ 3147 924
= 117 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3146 3153
imp 3154 89
= 623 3142
imp 3156 89
all 3157
imp 3158 89
+ 3147 132
= 117 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
* 2420 117
s 3168
= 1463 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 425
= 132 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
= 7 3169
imp 3183 89
all 3184
imp 3185 89
+ 3174 5
= 132 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 2537
imp 3182 3195
* 2496 132
s 3197
= 174 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 17
= 425 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
= 7 3198
imp 3212 89
all 3213
imp 3214 89
+ 3203 5
= 425 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
imp 3223 109
imp 3211 3224
all 3225
= 174 445
imp 3227 89
all 3228
imp 3229 89
+ 3040 17
= 573 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 3048 109
imp 3238 3239
all 3240
all 3241
= 580 523
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 521 3247
imp 3248 89
= 580 678
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 677 3254
imp 3255 89
imp 3256 109
imp 3249 3257
all 3258
all 3259
all 3260
spec 691 17 1135
spec 3261 5 3262
spec 3242 622 3263
spec 3226 117 3264
spec 3196 632 3265
mp 3167 3266 1135
= 1463 624
imp 3268 89
all 3269
imp 3270 89
+ 834 1
= 3272 834
imp 3273 89
all 3274
imp 3275 89
* 834 117
s 3277
= 7 3278
imp 3279 89
all 3280
imp 3281 89
* 1 3278
+ 3283 5
= 132 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3282 3289
imp 3290 89
+ 1076 1
= 3292 3169
imp 3293 89
all 3294
imp 3295 89
+ 3174 1075
= 132 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3291 3304
imp 3276 3305
imp 2302 3021
all 3307
spec 3308 132 1135
spec 3306 1 3309
spec 97 622 1135
mp 3271 3310 3311
mp 2922 3312 1135
mp 3155 3267 3313
mp 2902 3139 3314
intro 3315
mp 2905 2946 3316
intro 3317
mp 2945 1135 3318
intro 3319
gen 3320
mp 2924 2938 3321
intro 3322
dne 3323
intro 3324
mp 904 1135 1135
intro 3326
intro 3327
mp 906 1135 3328
intro 3329
dne 3330
mp 904 3325 3331
intro 3332
mp 841 1135 1135
intro 3334
intro 3335
mp 906 1135 3336
intro 3337
dne 3338
mp 841 3333 3339
intro 3340
mp 907 1135 1135
intro 3342
intro 3343
mp 909 1135 3344
intro 3345
dne 3346
mp 907 3341 3347
intro 3348
mp 909 1135 2770
intro 3350
dne 3351
mp 237 3349 3352
intro 3353
mp 910 3354 1135
mp 2908 1135 3355
intro 3356
gen 3357
mp 912 1135 3358
intro 3359
dne 3360
mp 2901 1135 3361
intro 3362
gen 3363
mp 915 1135 3364
intro 3365
dne 3366
intro 3367
gen 3368
gen 3369
mp 961 2900 3370
intro 3371
= 1146 117
imp 3373 89
all 3374
imp 3375 89
* 132 59
= 3377 17
spec 3374 59 1135
* 425 69
= 3380 1
* 2855 1
* 425 17
* 3383 5
= 3384 1
= 3384 64
refl 3382
law 3387
subst 3386 2855 117 1135 3388
subst 3385 314 17 1135 3389
= 1 3384
* 3383 1
* 425 70
= 3392 3393
* 573 5
* 3395 1
* 573 59
= 3396 3397
all 3398
spec 86 132 1135
spec 3399 5 3400
spec 3394 1 3401
subst 3391 3382 3377 3402 3388
subst 3381 3382 17 3390 3403
mp 3378 3379 3404
intro 3405
mp 3376 1135 3406
intro 3407
gen 3408
mp 317 1135 3409
intro 3410
dne 3411
mp 1141 1135 3412
intro 3413
gen 3414
mp 317 1135 3415
intro 3416
dne 3417
intro 3418
intro 3419
gen 3420
gen 3421
gen 3422
mp 892 3372 3423
intro 3424
imp 916 89
all 3426
imp 3427 89
imp 878 3428
all 3429
imp 992 89
all 3431
imp 3432 89
ind 878
spec 3431 51 1135
mp 291 3435 1135
intro 3436
mp 3433 3434 3437
imp 2357 89
all 3439
imp 3440 89
spec 3439 58 1135
* 624 117
s 3443
+ 3444 1
= 3445 2308
imp 3446 89
all 3447
imp 3448 89
+ 2313 3443
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 2305 3458
imp 3459 89
imp 3460 89
imp 237 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 950 3469
spec 874 5 1135
spec 3470 1 3471
mp 833 3472 1135
mp 872 3442 3473
intro 3474
mp 3441 1135 3475
intro 3476
gen 3477
mp 877 1135 3478
intro 3479
dne 3480
intro 3481
gen 3482
mp 3430 3438 3483
mp 879 3425 3484
intro 3485
* 624 132
s 3487
+ 3488 1
= 3489 2308
imp 3490 89
all 3491
imp 3492 89
+ 2313 3487
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3493 3499
imp 3500 89
imp 3501 89
imp 2305 3502
imp 3503 89
imp 3504 89
imp 237 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
* 834 425
s 3514
+ 3515 1
= 3516 2422
imp 3517 89
all 3518
imp 3519 89
+ 2427 3514
= 17 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3520 3526
imp 3527 89
imp 3528 89
imp 2419 3529
imp 3530 89
imp 3531 89
imp 237 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
= 7 442
imp 3541 89
all 3542
imp 3543 89
* 1 442
+ 3545 5
= 573 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3544 3551
imp 3552 89
imp 3553 256
imp 2416 3554
all 3555
all 3556
imp 3557 89
imp 3528 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 589 256
imp 2492 3566
all 3567
all 3568
imp 3569 89
imp 2511 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
* 359 17
= 784 753
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 750 3584
imp 3585 89
imp 3586 256
imp 744 3587
all 3588
all 3589
imp 3590 89
imp 740 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
all 3599
all 3600
spec 776 5 1135
spec 3601 1 3602
spec 774 359 3603
spec 3578 3579 3604
* 1183 573
s 3606
+ 3607 1
= 3608 2498
imp 3609 89
all 3610
imp 3611 89
+ 2503 3606
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 89
imp 2495 3621
imp 3622 89
imp 3623 89
imp 237 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
s 1244
= 174 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 276
all 3638
all 3639
* 1252 580
s 3641
+ 3642 1
s 1252
* 3644 5
s 3645
= 3643 3646
imp 3647 89
all 3648
imp 3649 89
* 1 3646
+ 3651 3641
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3650 3657
imp 3658 89
imp 3659 89
imp 3640 3660
imp 3661 89
imp 3662 89
imp 237 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 117 230
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 228 3676
imp 3677 89
= 425 268
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 266 3683
imp 3684 89
imp 2931 3685
imp 2492 3686
all 3687
all 3688
= 117 3613
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3612 3694
imp 3695 89
imp 3696 89
imp 3689 3697
imp 3698 89
imp 3699 89
imp 3678 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
spec 3669 5 1135
spec 3703 1 1135
= 222 2688
imp 3708 89
all 3709
imp 3710 89
+ 2693 51
= 132 3712
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
= 292 834
imp 3720 89
all 3721
imp 3722 89
= 292 1183
imp 3724 89
all 3725
imp 3726 89
* 51 132
s 3728
= 7 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 5
= 425 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
imp 3742 2683
imp 3727 3743
spec 3556 0 1135
spec 3744 51 3745
spec 296 425 1135
mp 3723 3746 3747
mp 3719 3748 1135
mp 237 1135 3749
= 5 580
imp 3751 89
* 260 425
s 3753
= 259 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 257
= 573 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
+ 260 1
= 3768 1252
imp 3769 89
all 3770
imp 3771 89
+ 2818 1
= 3773 1296
imp 3774 89
all 3775
imp 3776 89
* 2818 573
s 3778
= 7 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 5
= 580 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
* 2818 132
s 3793
= 7 3794
imp 3795 89
all 3796
imp 3797 89
* 1 3794
+ 3799 5
= 425 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3798 3805
imp 3806 89
imp 3792 3807
imp 3777 3808
imp 760 3553
imp 3637 3810
all 3811
spec 3812 6 1135
spec 3809 58 3813
= 3773 6
imp 3815 89
all 3816
imp 3817 89
imp 3104 3818
spec 180 6 1135
spec 3819 580 3820
mp 1071 3821 1135
mp 3772 3814 3822
= 726 784
imp 3824 89
all 3825
imp 3826 89
* 359 573
s 3828
= 7 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 5
= 580 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
= 3049 3779
imp 3843 89
all 3844
imp 3845 89
+ 3784 1562
= 580 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3842 3854
imp 3827 3855
* 260 580
s 3857
= 259 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 257
= 751 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
imp 760 3871
imp 1248 3872
all 3873
spec 3874 5 1135
spec 3856 1 3875
mp 1071 3876 1135
all 3812
s 1288
= 174 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 794
all 3884
all 3885
= 726 1296
imp 3887 89
all 3888
imp 3889 89
imp 685 3842
imp 3890 3891
imp 3886 3892
s 1512
= 174 3894
imp 3895 89
all 3896
imp 3897 89
* 173 784
s 3899
= 7 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 5
= 1244 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
imp 3913 760
imp 3898 3914
all 3915
all 3916
imp 3553 760
imp 3637 3918
imp 3917 3919
all 3920
* 173 1244
s 3922
= 7 3923
imp 3924 89
all 3925
imp 3926 89
* 1 3923
+ 3928 5
= 1288 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3927 3934
imp 3935 89
imp 3936 793
imp 572 3937
all 3938
all 3939
imp 589 793
imp 801 3941
imp 3940 3942
all 3943
all 3944
* 173 1288
s 3946
= 7 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 5
= 1512 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
= 1244 582
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 579 3965
imp 3966 89
imp 3960 3967
imp 572 3968
all 3969
all 3970
= 751 704
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 702 3976
imp 3977 89
imp 3978 3913
imp 801 3979
imp 3971 3980
all 3981
all 3982
all 3983
* 173 1512
s 3985
= 7 3986
imp 3987 89
all 3988
imp 3989 89
v n13
* 1 3986
+ 3992 5
= 3991 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3990 3998
imp 3999 89
imp 4000 589
imp 572 4001
all 4002
all 4003
imp 808 3936
imp 801 4005
imp 4004 4006
all 4007
all 4008
all 4009
all 4010
v n14
= 4012 786
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 783 4017
imp 4018 89
imp 4019 589
imp 572 4020
all 4021
all 4022
= 1512 582
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 579 4028
imp 4029 89
imp 808 4030
imp 801 4031
imp 4023 4032
all 4033
all 4034
all 4035
all 4036
all 4037
spec 817 425 1135
spec 4038 132 4039
spec 4011 117 4040
spec 3984 17 4041
spec 3945 1183 4042
spec 3921 5 4043
spec 3893 1 4044
mp 3878 4045 1135
mp 2416 4046 1135
mp 256 4047 1135
mp 3553 3877 4048
mp 3767 3823 4049
intro 4050
= 25 751
imp 4052 89
all 4053
imp 4054 89
imp 1691 89
imp 4056 3104
imp 126 4057
spec 215 5 1135
spec 4058 580 4059
= 726 6
imp 4061 89
all 4062
imp 4063 89
imp 4064 126
spec 328 5 1135
spec 4065 580 4066
mp 2416 4067 1135
mp 4055 4060 4068
mp 3752 4069 1135
mp 1071 4051 4070
mp 275 1135 4071
intro 4072
* 6 17
s 4074
+ 4075 1
s 6
* 4077 132
s 4078
= 4076 4079
imp 4080 89
all 4081
imp 4082 89
* 1 4079
+ 4084 4074
= 425 4085
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
imp 4083 4090
imp 4091 89
subst 2052 5 580 1135 2054
+ 1298 1
s 1296
* 4095 132
s 4096
= 4094 4097
imp 4098 89
all 4099
imp 4100 89
* 1 4097
+ 4102 1297
= 425 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 4101 4108
imp 4109 89
* 1252 117
s 4111
= 7 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 5
= 132 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
+ 1183 1
= 4126 4112
imp 4127 89
all 4128
imp 4129 89
+ 4117 580
= 132 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4130 4136
imp 4137 89
+ 1252 1
* 1296 132
s 4140
= 4139 4141
imp 4142 89
all 4143
imp 4144 89
* 1 4141
+ 4146 751
= 425 4147
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 4145 4152
imp 4153 89
= 7 4141
imp 4155 89
all 4156
imp 4157 89
+ 4146 5
= 425 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4158 4164
imp 4165 89
= 580 1
imp 4166 4167
imp 4154 4168
* 3633 425
s 4170
= 174 4171
imp 4172 89
all 4173
imp 4174 89
* 1 4171
+ 4176 17
= 573 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4175 4182
imp 4183 89
= 7 4171
imp 4185 89
all 4186
imp 4187 89
+ 4176 5
= 573 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4188 4194
imp 4195 89
imp 4196 109
imp 4184 4197
all 4198
= 174 3829
imp 4200 89
all 4201
imp 4202 89
+ 3834 17
= 580 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 3842 109
imp 4211 4212
all 4213
all 4214
= 751 523
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 521 4220
imp 4221 89
= 751 678
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 677 4227
imp 4228 89
imp 4229 109
imp 4222 4230
all 4231
all 4232
all 4233
spec 691 117 1135
spec 4234 17 4235
spec 4215 580 4236
spec 4199 573 4237
spec 4169 1 4238
* 1252 425
s 4240
= 4126 4241
imp 4242 89
all 4243
imp 4244 89
* 1 4241
+ 4246 580
= 573 4247
imp 4248 89
all 4249
imp 4250 89
imp 4251 89
imp 4245 4252
imp 4253 89
= 4139 1252
imp 4255 89
all 4256
imp 4257 89
+ 1296 1
= 4259 1296
imp 4260 89
all 4261
imp 4262 89
* 1296 573
s 4264
= 7 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 5
= 580 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4278 4166
imp 4263 4279
spec 3812 580 1135
spec 4280 573 4281
spec 97 1183 1135
mp 4258 4282 4283
mp 4254 4284 1135
mp 4138 4239 4285
= 174 486
imp 4287 89
all 4288
imp 4289 89
* 1 486
+ 4291 17
= 425 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
subst 4299 5 580 1135 1135
mp 4125 4286 4300
subst 4110 573 1 4301 1135
subst 4092 580 5 4093 4302
mp 275 1135 4303
intro 4304
mp 3752 4073 4305
intro 4306
dne 4307
intro 4308
intro 4309
gen 4310
gen 4311
mp 2419 1135 4312
mp 3528 4313 1135
intro 4314
mp 3531 3750 4315
intro 4316
mp 3534 3707 4317
intro 4318
mp 3705 3706 4319
intro 4320
intro 4321
mp 3557 1135 1135
intro 4323
intro 4324
mp 3559 1135 4325
intro 4326
dne 4327
mp 3557 4322 4328
intro 4329
mp 3528 1135 1135
intro 4331
intro 4332
mp 3559 1135 4333
intro 4334
dne 4335
mp 3528 4330 4336
intro 4337
mp 3560 4338 1135
mp 3671 1135 4339
intro 4340
gen 4341
mp 3562 1135 4342
intro 4343
dne 4344
mp 3632 1135 4345
intro 4346
gen 4347
mp 3565 3605 4348
intro 4349
dne 4350
intro 4351
mp 740 1135 1135
intro 4353
intro 4354
mp 823 1135 4355
intro 4356
dne 4357
mp 740 4352 4358
intro 4359
mp 821 1135 1135
intro 4361
intro 4362
mp 823 1135 4363
intro 4364
dne 4365
mp 821 4360 4366
intro 4367
mp 824 1135 1135
intro 4369
intro 4370
mp 826 1135 4371
intro 4372
dne 4373
mp 824 4368 4374
intro 4375
mp 826 1135 2770
intro 4377
dne 4378
mp 237 4376 4379
intro 4380
mp 827 4381 1135
mp 3540 1135 4382
intro 4383
gen 4384
mp 829 1135 4385
intro 4386
dne 4387
mp 3513 1135 4388
intro 4389
gen 4390
mp 832 1135 4391
intro 4392
dne 4393
intro 4394
gen 4395
gen 4396
mp 875 3486 4397
intro 4398
* 359 580
s 4400
= 7 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 5
= 751 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 89
all 4415
imp 793 89
all 4417
imp 4418 89
= 1244 249
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 247 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
all 4429
spec 396 573 1135
spec 4430 425 4431
spec 4419 5 4432
= 174 4401
imp 4434 89
all 4435
imp 4436 89
+ 4406 17
= 751 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4437 4443
imp 4444 89
* 622 751
s 4446
= 7 4447
imp 4448 89
all 4449
imp 4450 89
* 1 4447
+ 4452 5
= 784 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4451 4458
imp 4459 89
* 622 573
s 4461
= 174 4462
imp 4463 89
all 4464
imp 4465 89
* 1 4462
+ 4467 17
= 580 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4466 4473
imp 4474 89
= 7 4462
imp 4476 89
all 4477
imp 4478 89
+ 4467 5
= 580 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4479 4485
imp 4486 89
imp 4487 109
imp 4475 4488
* 624 580
s 4490
= 174 4491
imp 4492 89
all 4493
imp 4494 89
* 1 4491
+ 4496 17
= 751 4497
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 4495 4502
imp 4503 89
= 7 4491
imp 4505 89
all 4506
imp 4507 89
+ 4496 5
= 751 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 4516 109
imp 4504 4517
all 4518
* 359 751
s 4520
= 174 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 17
= 784 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
= 7 4521
imp 4535 89
all 4536
imp 4537 89
+ 4526 5
= 784 4539
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
imp 4546 109
imp 4534 4547
all 4548
all 4549
= 1244 523
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 521 4555
imp 4556 89
= 1244 678
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 677 4562
imp 4563 89
imp 4564 109
imp 4557 4565
all 4566
all 4567
all 4568
spec 691 425 1135
spec 4569 132 4570
spec 4550 17 4571
spec 4519 1 4572
spec 4489 5 4573
= 726 132
imp 4575 89
all 4576
imp 4577 89
= 623 425
imp 4579 89
all 4580
imp 4581 89
imp 4460 4487
imp 4582 4583
imp 744 3914
all 4585
spec 4586 17 1135
spec 4584 1 4587
mp 4578 4588 1135
mp 4414 4589 1135
mp 3048 4574 4590
mp 3238 4591 1135
subst 4460 1 5 4592 1135
mp 4445 1135 4593
intro 4594
gen 4595
mp 4416 4433 4596
intro 4597
dne 4598
intro 4599
intro 4600
intro 4601
gen 4602
gen 4603
gen 4604
gen 4605
gen 4606
gen 4607
gen 4608
mp 818 4399 4609
intro 4610
imp 424 344
imp 305 4612
all 4613
+ 425 17
+ 4615 1
= 4616 5
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
imp 4614 4621
imp 4622 89
imp 4623 89
imp 305 4624
imp 4625 89
imp 4626 89
all 4627
+ 573 117
+ 4629 1
= 4630 5
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 347 4635
imp 4636 89
imp 4637 89
imp 305 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
spec 357 118 1135
spec 4643 5 4644
imp 793 256
imp 920 4646
all 4647
all 4648
imp 4649 89
imp 1007 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 760 711
imp 744 4659
all 4660
all 4661
imp 4662 89
all 4663
= 8 425
imp 4665 89
all 4666
imp 4667 89
imp 4668 344
imp 305 4669
all 4670
+ 573 1
= 4672 5
imp 4673 89
all 4674
imp 4675 89
imp 793 711
imp 920 4677
all 4678
all 4679
imp 4680 89
all 4681
imp 4682 89
imp 4676 4683
imp 4671 4684
imp 305 4685
= 3087 5
imp 4687 89
all 4688
imp 4689 89
imp 3913 711
imp 572 4691
all 4692
all 4693
imp 4694 89
all 4695
imp 4696 89
imp 4690 4697
imp 347 4698
imp 305 4699
all 4700
= 1288 582
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 579 4706
imp 4707 89
imp 4708 711
imp 572 4709
all 4710
all 4711
imp 4712 89
all 4713
imp 4714 89
imp 3100 4715
imp 347 4716
imp 305 4717
all 4718
all 4719
spec 724 132 1135
spec 4720 117 4721
spec 4701 17 4722
spec 4686 1 4723
mp 305 4724 1135
mp 4614 4725 1135
= 1283 4615
imp 4727 89
all 4728
imp 4729 89
= 4672 4629
imp 4731 89
all 4732
imp 4733 89
imp 4634 4676
imp 4734 4735
= 3087 17
imp 4737 89
all 4738
imp 4739 89
imp 113 4690
imp 4740 4741
all 4742
spec 130 132 1135
spec 4743 2110 4744
spec 4736 1 4745
= 2110 2110
spec 4728 5 1135
refl 2110
law 4749
mp 4747 4748 4750
intro 4751
mp 4730 4746 4752
mp 4620 4753 1135
mp 1287 4726 4754
imp 3913 256
imp 1071 4756
all 4757
all 4758
imp 4759 89
imp 1706 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
= 623 3444
imp 4769 89
all 4770
imp 4771 89
* 1 3444
+ 4773 132
= 5 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
= 132 3546
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 3544 4786
imp 4787 89
= 117 3546
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 3544 4793
imp 4794 89
imp 4788 4795
imp 920 4796
all 4797
all 4798
imp 4799 89
imp 4781 4800
imp 4801 89
imp 4802 89
all 4803
imp 4668 477
imp 305 4805
all 4806
= 8 573
imp 4808 89
all 4809
imp 4810 89
imp 4811 558
imp 305 4812
all 4813
* 834 132
s 4815
= 174 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 17
= 5 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
= 425 582
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
imp 579 4834
imp 4835 89
imp 4836 596
imp 1071 4837
all 4838
all 4839
imp 4840 89
imp 4829 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 340 4846
imp 4814 4847
imp 554 4848
imp 340 429
imp 305 4850
all 4851
= 5 3231
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 3230 4857
imp 4858 89
= 573 753
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 750 4864
imp 4865 89
= 117 753
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 750 4871
imp 4872 89
imp 4866 4873
imp 572 4874
all 4875
all 4876
imp 4877 89
imp 4859 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 424 4883
imp 4852 4884
imp 420 4885
all 4886
spec 612 1 1135
spec 611 5 4888
spec 4887 117 4889
spec 4849 17 4890
mp 301 4891 1135
mp 4807 4892 1135
= 4630 17
imp 4894 89
all 4895
imp 4896 89
= 118 4629
imp 4898 89
all 4899
imp 4900 89
+ 580 132
= 133 4902
imp 4903 89
all 4904
imp 4905 89
+ 4902 1
= 4907 5
imp 4908 89
all 4909
imp 4910 89
imp 4911 696
imp 4906 4912
= 1283 17
imp 4914 89
all 4915
imp 4916 89
imp 113 1287
imp 4917 4918
all 4919
spec 130 17 1135
spec 4920 4615 4921
spec 4913 5 4922
+ 17 425
= 4924 4615
spec 4899 425 1135
+ 1 117
= 118 4927
spec 15 17 1135
spec 4928 425 4929
mp 4925 4926 4930
intro 4931
mp 4901 4923 4932
mp 4897 4933 1135
mp 122 4893 4934
= 3272 1185
imp 4936 89
all 4937
imp 4938 89
+ 1190 573
= 17 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 3936 256
imp 1179 4948
all 4949
all 4950
imp 4951 89
imp 4947 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
spec 4958 1 1135
imp 793 4795
imp 920 4962
all 4963
all 4964
imp 4965 89
imp 4781 4966
imp 4967 89
spec 4763 17 1135
mp 4781 1135 1135
= 425 3835
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 3833 4975
imp 4976 89
= 132 3835
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 3833 4982
imp 4983 89
imp 4977 4984
imp 3095 4985
= 425 753
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
imp 750 4991
imp 4992 89
imp 4866 4993
imp 1179 4994
all 4995
spec 4996 5 1135
spec 4986 1 4997
mp 920 4998 1135
* 359 784
s 5000
= 7 5001
imp 5002 89
all 5003
imp 5004 89
* 1 5001
+ 5006 5
= 1244 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5005 5012
imp 5013 89
imp 5014 4977
imp 3095 5015
imp 3936 4866
imp 1179 5017
all 5018
spec 5019 5 1135
spec 5016 1 5020
mp 920 5021 1135
mp 793 5022 1135
mp 4788 4999 5023
intro 5024
intro 5025
gen 5026
gen 5027
mp 4965 4970 5028
intro 5029
mp 4968 4969 5030
intro 5031
mp 4765 4961 5032
intro 5033
intro 5034
mp 4799 1135 1135
intro 5036
intro 5037
mp 4801 1135 5038
intro 5039
dne 5040
mp 4799 5035 5041
intro 5042
intro 4970
intro 5044
mp 4801 1135 5045
intro 5046
dne 5047
mp 4781 5043 5048
intro 5049
mp 4802 5050 1135
mp 4960 1135 5051
intro 5052
gen 5053
mp 4804 4935 5054
intro 5055
dne 5056
mp 4768 1135 5057
intro 5058
gen 5059
mp 4664 4755 5060
intro 5061
dne 5062
intro 5063
mp 4620 1135 1135
intro 5065
intro 5066
mp 4622 1135 5067
intro 5068
dne 5069
mp 4620 5064 5070
intro 5071
mp 4614 1135 1135
intro 5073
intro 5074
mp 4622 1135 5075
intro 5076
dne 5077
mp 4614 5072 5078
intro 5079
mp 4623 1135 1135
intro 5081
intro 5082
mp 4625 1135 5083
intro 5084
dne 5085
mp 4623 5080 5086
intro 5087
mp 305 1135 1135
intro 5089
intro 5090
mp 4625 1135 5091
intro 5092
dne 5093
mp 305 5088 5094
intro 5095
mp 4626 5096 1135
mp 4658 1135 5097
intro 5098
gen 5099
mp 4628 4645 5100
intro 5101
dne 5102
gen 5103
gen 5104
gen 5105
gen 5106
mp 777 4611 5107
intro 5108
= 174 132
imp 5110 89
all 5111
imp 5112 89
imp 760 4795
imp 5113 5114
all 5115
all 5116
imp 5117 89
all 5118
imp 5119 89
imp 340 5120
all 5121
= 25 17
imp 5123 89
all 5124
imp 5125 89
spec 5121 5 1135
spec 97 5 1135
mp 5126 5127 5128
intro 5129
= 174 622
imp 5131 89
all 5132
imp 5133 89
imp 5134 5114
all 5135
all 5136
imp 5137 89
all 5138
imp 5139 89
imp 484 5140
imp 5121 5141
all 5142
= 2 17
imp 5144 89
all 5145
imp 5146 89
imp 241 712
all 5148
all 5149
imp 5150 89
all 5151
imp 5152 89
imp 5147 5153
ind 5121
= 0 249
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
imp 247 5160
imp 5161 89
imp 3553 5162
imp 241 5163
all 5164
all 5165
spec 5151 0 1135
= 174 17
imp 5168 89
all 5169
imp 5170 89
spec 186 5 1135
= 726 0
imp 5173 89
all 5174
imp 5175 89
imp 102 3104
imp 5176 5177
spec 3117 0 3118
spec 5178 5 5179
mp 241 5180 1135
spec 102 5 1135
mp 5147 5181 5182
mp 5171 5172 5183
intro 5184
dne 5185
intro 5186
intro 5187
gen 5188
gen 5189
mp 5166 5167 5190
intro 5191
intro 5192
mp 5154 5155 5193
mp 340 1135 1135
imp 793 596
imp 2814 5196
all 5197
all 5198
imp 5199 89
all 5200
imp 5201 89
imp 3842 89
all 5203
imp 760 89
all 5205
imp 5206 89
= 784 249
imp 5208 89
all 5209
imp 5210 89
imp 5211 89
imp 247 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
all 5217
spec 396 425 1135
spec 5218 132 5219
spec 5207 5 5220
imp 3913 4873
imp 838 5222
all 5223
all 5224
imp 5225 89
all 5226
imp 5227 89
* 622 425
s 5229
= 174 5230
imp 5231 89
all 5232
imp 5233 89
* 1 5230
+ 5235 17
= 5 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5234 5241
imp 5242 89
imp 4993 4873
imp 744 5244
all 5245
all 5246
imp 5247 89
imp 5243 5248
imp 5249 89
imp 5250 89
all 5251
= 59 573
imp 5253 89
all 5254
imp 5255 89
imp 4668 5256
imp 305 5257
all 5258
* 624 573
s 5260
= 174 5261
imp 5262 89
all 5263
imp 5264 89
* 1 5261
+ 5266 17
= 5 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5265 5272
imp 5273 89
= 573 786
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 783 5279
imp 5280 89
= 117 786
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 783 5286
imp 5287 89
imp 5281 5288
imp 920 5289
all 5290
all 5291
imp 5292 89
imp 5274 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 4668 5298
imp 5259 5299
imp 1175 5300
= 292 573
imp 5302 89
all 5303
imp 5304 89
= 59 580
imp 5306 89
all 5307
imp 5308 89
imp 340 5309
imp 305 5310
all 5311
= 5 4438
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 4437 5317
imp 5318 89
= 580 3906
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 3904 5324
imp 5325 89
= 117 3906
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 3904 5331
imp 5332 89
imp 5326 5333
imp 572 5334
all 5335
all 5336
imp 5337 89
imp 5319 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 4811 5343
imp 5312 5344
imp 5305 5345
all 5346
= 751 582
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
imp 579 5352
imp 5353 89
imp 5354 596
imp 572 5355
all 5356
all 5357
imp 5358 89
imp 568 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 340 5364
imp 561 5365
imp 554 5366
all 5367
all 5368
spec 612 5 1135
spec 5369 117 5370
spec 5347 17 5371
spec 5301 1 5372
mp 420 5373 1135
= 8 580
imp 5375 89
all 5376
imp 5377 89
imp 5378 5256
imp 305 5379
spec 5380 1 1135
mp 305 5381 1135
= 133 573
imp 5383 89
all 5384
imp 5385 89
= 25 425
imp 5387 89
all 5388
imp 5389 89
imp 1287 113
imp 5390 5391
spec 130 1 1135
spec 129 117 5393
spec 5392 425 5394
mp 424 5395 1135
mp 5386 5396 1135
mp 4811 5382 5397
intro 5398
intro 5399
gen 5400
mp 432 5374 5401
= 3087 132
imp 5403 89
all 5404
imp 5405 89
imp 3100 113
imp 4055 5407
spec 129 573 5393
spec 5408 117 5409
* 622 580
s 5411
= 7 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 5
= 751 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
= 8 751
imp 5426 89
all 5427
imp 5428 89
imp 5425 5429
= 8 784
imp 5431 89
all 5432
imp 5433 89
imp 793 5434
all 5435
= 8 1244
imp 5437 89
all 5438
imp 5439 89
imp 4426 5440
all 5441
all 5442
spec 617 573 1135
spec 5443 425 5444
spec 5436 17 5445
spec 5430 1 5446
mp 3842 5447 1135
mp 5378 5410 5448
mp 5406 5449 1135
mp 424 5402 5450
imp 3936 5288
imp 2302 5452
all 5453
all 5454
imp 5455 89
all 5456
imp 5457 89
spec 5456 1 1135
= 5 425
imp 5460 89
= 726 580
imp 5462 89
all 5463
imp 5464 89
= 573 4539
imp 5466 89
all 5467
imp 5468 89
imp 5469 89
imp 4538 5470
imp 5471 89
= 132 4539
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 4538 5477
imp 5478 89
imp 5472 5479
imp 5465 5480
= 425 3906
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 3904 5486
imp 5487 89
imp 5326 5488
imp 1071 5489
all 5490
spec 5491 5 1135
spec 5481 1 5492
mp 744 5493 1135
* 359 1244
s 5495
= 7 5496
imp 5497 89
all 5498
imp 5499 89
* 1 5496
+ 5501 5
= 1288 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5500 5507
imp 5508 89
imp 5509 5472
imp 5465 5510
imp 3960 5326
imp 1071 5512
all 5513
spec 5514 5 1135
spec 5511 1 5515
mp 744 5516 1135
mp 3913 5517 1135
mp 4993 5494 5518
intro 5519
= 25 573
imp 5521 89
all 5522
imp 5523 89
spec 4058 425 4059
spec 4065 425 4066
mp 838 5526 1135
mp 5524 5525 5527
mp 5461 5528 1135
mp 744 5520 5529
mp 4873 1135 5530
intro 5531
* 6 751
s 5533
= 174 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 17
= 132 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
subst 2052 5 425 1135 2054
* 834 784
s 5549
= 7 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 5
= 1244 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
* 1183 751
s 5564
= 7 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 5
= 132 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
= 623 5550
imp 5579 89
all 5580
imp 5581 89
+ 5555 132
= 1244 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
* 1183 1244
s 5591
= 1463 5592
imp 5593 89
all 5594
imp 5595 89
* 1 5592
+ 5597 425
= 1288 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5596 5603
imp 5604 89
= 7 5592
imp 5606 89
all 5607
imp 5608 89
+ 5597 5
= 1288 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
imp 5617 2537
imp 5605 5618
* 1252 1288
s 5620
= 174 5621
imp 5622 89
all 5623
imp 5624 89
* 1 5621
+ 5626 17
= 1512 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5625 5632
imp 5633 89
= 7 5621
imp 5635 89
all 5636
imp 5637 89
+ 5626 5
= 1512 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5638 5644
imp 5645 89
imp 5646 109
imp 5634 5647
all 5648
* 359 1512
s 5650
= 174 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 17
= 3991 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
= 7 5651
imp 5665 89
all 5666
imp 5667 89
+ 5656 5
= 3991 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5668 5674
imp 5675 89
imp 5676 109
imp 5664 5677
all 5678
all 5679
= 4012 523
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 521 5685
imp 5686 89
= 4012 678
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 677 5692
imp 5693 89
imp 5694 109
imp 5687 5695
all 5696
all 5697
all 5698
spec 691 784 1135
spec 5699 751 5700
spec 5680 425 5701
spec 5649 117 5702
spec 5619 1 5703
mp 5590 5704 1135
mp 5563 5705 1135
subst 5578 117 1 5706 1135
intro 5707
* 6 1244
s 5709
= 174 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 17
= 1288 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
= 1 573
refl 425
law 5725
subst 5724 425 5 5548 5726
subst 5723 5 425 5727 1135
mp 5563 5708 5728
subst 5547 425 5 5548 5729
mp 4873 1135 5730
intro 5731
mp 5461 5532 5732
intro 5733
dne 5734
intro 5735
intro 5736
gen 5737
gen 5738
mp 5225 5459 5739
intro 5740
intro 5741
mp 5247 1135 1135
intro 5743
intro 5744
mp 5249 1135 5745
intro 5746
dne 5747
mp 5247 5742 5748
intro 5749
mp 5243 1135 1135
intro 5751
intro 5752
mp 5249 1135 5753
intro 5754
dne 5755
mp 5243 5750 5756
intro 5757
mp 5250 5758 1135
mp 5458 1135 5759
intro 5760
gen 5761
mp 5252 5451 5762
intro 5763
dne 5764
mp 5228 1135 5765
intro 5766
gen 5767
mp 5204 5221 5768
intro 5769
dne 5770
mp 5202 1135 5771
intro 5772
gen 5773
mp 5119 5195 5774
intro 5775
dne 5776
intro 5777
= 25 173
imp 5779 89
all 5780
imp 5781 89
imp 191 113
imp 5782 5783
spec 129 198 5393
spec 5784 17 5785
spec 107 1 1135
mp 107 5786 5787
mp 484 5788 1135
mp 340 5778 5789
intro 5790
intro 5791
gen 5792
mp 5143 5194 5793
mp 5122 5130 5794
intro 5795
intro 5796
intro 5797
gen 5798
gen 5799
gen 5800
gen 5801
mp 725 5109 5802
intro 5803
+ 531 5
= 5805 425
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 677 5810
imp 5811 89
+ 531 17
= 5813 425
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 521 5818
imp 5819 89
= 726 5230
imp 5821 89
all 5822
imp 5823 89
* 5230 1
+ 5825 117
= 5826 573
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5824 5831
imp 5832 89
= 7 5230
imp 5834 89
all 5835
imp 5836 89
+ 5825 5
= 5838 573
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5837 5843
imp 5844 89
imp 5845 1691
imp 5833 5846
* 5261 1
+ 5848 17
= 5849 580
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5265 5854
imp 5855 89
= 7 5261
imp 5857 89
all 5858
imp 5859 89
+ 5848 5
= 5861 580
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5860 5866
imp 5867 89
imp 5868 109
imp 5856 5869
all 5870
= 648 751
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
imp 647 5876
imp 5877 89
= 365 751
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 363 5883
imp 5884 89
imp 5885 109
imp 5878 5886
all 5887
all 5888
spec 667 132 1135
spec 5889 242 5890
spec 5871 5 5891
spec 5847 1 5892
+ 5235 5
= 573 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5837 5899
imp 5900 89
imp 5901 5845
* 575 1
+ 5903 5
= 5904 580
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 579 5909
imp 5910 89
imp 589 5911
all 5912
= 751 249
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 247 5918
imp 5919 89
= 379 751
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 247 5925
imp 5926 89
imp 5920 5927
all 5928
all 5929
spec 672 132 1135
spec 5930 117 5931
spec 5913 17 5932
spec 5902 5 5933
mp 530 5934 1135
mp 5820 5893 5935
spec 5902 1 5933
mp 685 5937 1135
mp 5812 5936 5938
intro 5939
intro 5940
gen 5941
gen 5942
gen 5943
gen 5944
gen 5945
mp 692 5804 5946
intro 5947
mp 247 1135 1135
intro 5949
intro 5950
mp 255 1135 5951
intro 5952
dne 5953
mp 247 1135 5954
mp 253 1135 1135
intro 5956
intro 5957
mp 255 1135 5958
intro 5959
dne 5960
spec 5815 1 1135
* 489 5
+ 5963 17
= 5964 1
= 1 425
refl 132
law 5967
subst 5966 132 249 1135 5968
= 5964 42
= 531 522
spec 66 243 1135
spec 5971 1 5972
refl 379
law 5974
subst 5970 378 248 5973 5975
subst 5965 249 132 5969 5976
mp 380 5962 5977
intro 5978
mp 5817 1135 5979
intro 5980
gen 5981
mp 252 5961 5982
intro 5983
dne 5984
mp 383 5955 5985
intro 5986
intro 5987
gen 5988
gen 5989
gen 5990
gen 5991
mp 673 5948 5992
intro 5993
imp 634 89
all 5995
+ 629 17
= 630 5997
= 1955 4927
= 132 117
imp 5999 6000
= 2159 13
= 425 5
imp 6002 6003
all 6004
spec 46 117 1135
spec 6005 17 6006
spec 6001 629 6007
+ 2538 132
= 6009 1
= 573 1
+ 2524 117
+ 2538 117
= 6012 6013
imp 340 1691
imp 126 6015
spec 219 5 1135
spec 6016 1 6017
= 726 624
imp 6019 89
all 6020
imp 6021 89
= 623 834
imp 6023 89
all 6024
imp 6025 89
+ 924 117
= 6027 573
+ 2524 132
= 6029 573
imp 6030 209
imp 6028 6031
imp 6026 6032
= 1463 1183
imp 6034 89
all 6035
imp 6036 89
+ 1075 132
= 6038 580
* 834 1
+ 6040 425
= 6041 580
imp 6042 209
imp 6039 6043
imp 6037 6044
all 6045
= 3272 1252
imp 6047 89
all 6048
imp 6049 89
+ 1184 425
= 6051 751
* 1183 1
+ 6053 17
= 6054 751
imp 6055 209
imp 6052 6056
imp 6050 6057
all 6058
all 6059
= 623 1296
imp 6061 89
all 6062
imp 6063 89
+ 1253 117
= 6065 784
* 1252 1
+ 6067 17
= 6068 784
imp 6069 209
imp 6066 6070
imp 6064 6071
all 6072
all 6073
all 6074
= 630 1244
= 633 1244
imp 6077 209
imp 6076 6078
imp 628 6079
all 6080
all 6081
all 6082
all 6083
spec 642 425 1135
spec 6084 132 6085
spec 6075 17 6086
spec 6060 117 6087
spec 6046 1 6088
spec 6033 5 6089
mp 6022 6090 1135
mp 634 6091 1135
mp 631 6092 1135
mp 113 6018 6093
= 1463 834
imp 6095 89
all 6096
imp 6097 89
= 6009 573
= 6012 573
imp 6100 340
imp 6099 6101
imp 6098 6102
= 3272 1183
imp 6104 89
all 6105
imp 6106 89
+ 1075 425
= 6108 580
+ 6040 132
= 6110 580
imp 6111 209
imp 6109 6112
imp 6107 6113
all 6114
= 4126 1252
imp 6116 89
all 6117
imp 6118 89
+ 1184 573
= 6120 751
imp 6121 6056
imp 6119 6122
all 6123
all 6124
spec 6075 117 6086
spec 6125 17 6126
spec 6115 5 6127
spec 6103 1 6128
mp 628 6129 1135
mp 631 6130 1135
mp 634 6131 1135
mp 209 6094 6132
subst 2052 5 1 6133 2054
subst 2393 1 5 6134 2397
refl 5997
law 6136
subst 6014 5 1 6135 6137
= 1 6027
refl 633
law 6140
subst 6139 633 425 1135 6141
subst 6011 633 5997 6138 6142
subst 6010 425 5997 6143 1135
mp 5998 6008 6144
mp 2536 1135 6145
intro 6146
gen 6147
mp 5996 1135 6148
intro 6149
dne 6150
mp 37 1135 6151
intro 6152
gen 6153
mp 651 1135 6154
intro 6155
dne 6156
intro 6157
mp 659 1135 1135
intro 6159
intro 6160
mp 661 1135 6161
intro 6162
dne 6163
mp 659 6158 6164
intro 6165
mp 363 1135 1135
intro 6167
intro 6168
mp 661 1135 6169
intro 6170
dne 6171
mp 363 6166 6172
intro 6173
mp 662 6174 1135
intro 6175
mp 652 1135 1135
intro 6177
intro 6178
mp 654 1135 6179
intro 6180
dne 6181
mp 652 6176 6182
intro 6183
mp 647 1135 1135
intro 6185
intro 6186
mp 654 1135 6187
intro 6188
dne 6189
mp 647 6184 6190
intro 6191
mp 655 6192 1135
intro 6193
intro 6194
gen 6195
gen 6196
gen 6197
gen 6198
mp 668 5994 6199
intro 6200
s 6009
+ 6202 1
= 6203 6009
imp 6204 89
all 6205
imp 6206 89
spec 186 630 1135
+ 6027 1
= 6209 6009
imp 6210 89
all 6211
imp 6212 89
= 6203 6027
imp 6214 89
all 6215
imp 6216 89
+ 3277 425
s 6218
+ 6219 1
* 834 17
+ 6221 132
= 6220 6222
imp 6223 89
all 6224
imp 6225 89
+ 6222 1
= 6227 5
imp 6228 89
all 6229
imp 6230 89
= 6220 5
imp 6232 89
all 6233
imp 6234 89
imp 6231 6235
imp 6226 6236
* 1183 132
+ 6238 573
s 6239
+ 6240 1
= 6241 17
imp 6242 89
all 6243
imp 6244 89
= 6241 5
imp 6246 89
all 6247
imp 6248 89
imp 113 6249
imp 6245 6250
all 6251
s 630
spec 130 6253 1135
spec 6252 633 6254
spec 6237 630 6255
+ 2538 624
+ 6257 1
= 6258 6027
imp 6259 89
all 6260
imp 6261 89
= 6203 6257
imp 6263 89
all 6264
imp 6265 89
+ 3277 834
= 6220 6267
imp 6268 89
all 6269
imp 6270 89
+ 6267 1
= 6272 5
imp 6273 89
all 6274
imp 6275 89
imp 6276 6235
imp 6271 6277
+ 629 622
spec 6252 6279 6254
spec 6278 633 6280
+ 2538 622
+ 6282 1
= 6283 6257
imp 6284 89
all 6285
imp 6286 89
= 6203 6282
imp 6288 89
all 6289
imp 6290 89
+ 3277 624
= 6220 6292
imp 6293 89
all 6294
imp 6295 89
+ 6292 1
= 6297 5
imp 6298 89
all 6299
imp 6300 89
imp 6301 6235
imp 6296 6302
+ 629 359
spec 6252 6304 6254
spec 6303 6279 6305
= 6253 6304
= 6202 1
imp 6308 6235
spec 115 6253 1135
spec 6309 6304 6310
= 1 6282
addS 629 117
law 6313
refl 6304
law 6315
subst 6312 6304 6253 6314 6316
mp 6307 6311 6317
mp 6291 6306 6318
+ 2538 1
= 6320 2538
imp 6321 89
all 6322
imp 6323 89
+ 3277 1
= 6325 3277
imp 6326 89
all 6327
imp 6328 89
= 1463 5
imp 6330 89
all 6331
imp 6332 89
+ 3277 5
= 6297 6334
imp 6335 89
all 6336
imp 6337 89
imp 6333 6338
imp 6329 6339
+ 6238 1
= 6341 6238
imp 6342 89
all 6343
imp 6344 89
+ 6238 17
+ 6346 1
+ 6238 5
= 6347 6348
imp 6349 89
all 6350
imp 6351 89
imp 113 6352
imp 6345 6353
all 6354
+ 4240 1
= 6356 117
imp 6357 89
all 6358
imp 6359 89
+ 4240 17
+ 6361 1
= 6362 140
imp 6363 89
all 6364
imp 6365 89
imp 113 6366
imp 6360 6367
all 6368
all 6369
spec 149 629 1135
spec 6370 629 6371
spec 6355 359 6372
spec 6340 622 6373
spec 97 629 1135
mp 6324 6374 6375
mp 628 6376 1135
mp 6287 6319 6377
mp 6266 6281 6378
+ 924 1
= 6380 6027
imp 6381 89
all 6382
imp 6383 89
= 6258 924
imp 6385 89
all 6386
imp 6387 89
= 6272 6221
imp 6389 89
all 6390
imp 6391 89
+ 6221 1
= 6393 5
imp 6394 89
all 6395
imp 6396 89
imp 6397 6276
imp 6392 6398
+ 6238 1183
+ 6400 1
= 6401 17
imp 6402 89
all 6403
imp 6404 89
= 6401 5
imp 6406 89
all 6407
imp 6408 89
imp 113 6409
imp 6405 6410
all 6411
spec 130 6279 1135
spec 6412 632 6413
spec 6399 633 6414
* 624 173
+ 6416 1
= 6417 924
imp 6418 89
all 6419
imp 6420 89
= 6258 6416
imp 6422 89
all 6423
imp 6424 89
* 834 359
= 6272 6426
imp 6427 89
all 6428
imp 6429 89
+ 6426 1
= 6431 5
imp 6432 89
all 6433
imp 6434 89
imp 6435 6276
imp 6430 6436
* 622 6
spec 6412 6438 6413
spec 6437 632 6439
= 6279 6438
= 6257 1
imp 6442 6276
spec 115 6279 1135
spec 6443 6438 6444
= 1 6416
mulS 622 5
law 6447
refl 6438
law 6449
subst 6446 6438 6279 6448 6450
mp 6441 6445 6451
mp 6425 6440 6452
= 6431 1075
imp 6454 89
all 6455
imp 6456 89
imp 3104 6457
imp 3276 6458
= 4126 1183
imp 6460 89
all 6461
imp 6462 89
* 1183 17
+ 6464 1
= 6465 1184
imp 6466 89
all 6467
imp 6468 89
imp 113 6469
imp 6463 6470
all 6471
= 4139 117
imp 6473 89
all 6474
imp 6475 89
* 1252 17
+ 6477 1
= 6478 153
imp 6479 89
all 6480
imp 6481 89
imp 113 6482
imp 6476 6483
all 6484
all 6485
spec 162 622 1135
spec 6486 622 6487
spec 6472 6 6488
spec 6459 1 6489
mp 3271 6490 3311
mp 191 6491 1135
mp 6421 6453 6492
mp 6388 6415 6493
= 633 633
spec 6382 17 1135
mp 6495 6496 6141
intro 6497
mp 6384 6494 6498
mp 6262 6379 6499
mp 6217 6256 6500
= 633 630
= 6027 1
imp 6503 6231
spec 115 633 1135
spec 6504 630 6505
= 1 6009
refl 630
law 6508
subst 6507 630 425 1135 6509
subst 6503 425 630 6510 1135
mp 6502 6506 6511
mp 6213 6501 6512
mp 6207 6208 6513
intro 6514
imp 209 89
spec 620 1 1135
spec 619 5 6517
mp 6516 6518 1135
mp 191 6515 6519
intro 6520
dne 6521
intro 6522
intro 6523
intro 6524
gen 6525
gen 6526
gen 6527
gen 6528
gen 6529
gen 6530
mp 643 6201 6531
intro 6532
imp 2393 89
spec 215 1 1135
spec 214 5 6535
imp 348 340
spec 211 5 1135
spec 6537 1 6538
mp 205 6539 1135
mp 209 6536 6540
imp 1691 126
spec 115 5 1135
spec 6542 1 6543
subst 2393 1 5 1135 2397
mp 109 6544 6545
mp 113 1135 6546
intro 6547
mp 6534 6541 6548
intro 6549
gen 6550
gen 6551
mp 621 6533 6552
intro 6553
+ 5 248
= 6555 132
spec 5388 248 1135
* 5 489
+ 17 6558
= 6559 1
spec 2023 248 2024
subst 6560 249 132 5969 6561
mp 6556 6557 6562
intro 6563
mp 5390 1135 6564
intro 6565
gen 6566
mp 252 5961 6567
intro 6568
dne 6569
intro 6570
gen 6571
gen 6572
gen 6573
gen 6574
mp 618 6554 6575
intro 6576
= 7 132
imp 6578 89
all 6579
imp 6580 89
* 6 425
s 6582
* 6583 1
* 5230 17
s 6585
= 6584 6586
imp 6587 89
all 6588
imp 6589 89
imp 6581 6590
all 6591
imp 6592 89
all 6593
imp 209 429
imp 305 6595
all 6596
* 6 573
s 6598
* 6599 1
* 3829 17
s 6601
= 6600 6602
imp 6603 89
all 6604
imp 6605 89
imp 484 6606
all 6607
imp 6608 89
all 6609
imp 6610 89
imp 6597 6611
imp 420 6612
spec 503 17 1135
spec 6613 5 6614
mp 554 6615 1135
mp 561 6616 1135
+ 5235 117
= 5 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 5824 6623
imp 6624 89
imp 760 4873
imp 744 6626
all 6627
all 6628
imp 6629 89
imp 6625 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
s 5963
* 488 425
+ 6637 17
* 6636 6638
+ 425 6639
= 6640 523
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 521 6645
imp 6646 89
* 5261 117
s 6648
* 5260 580
+ 6650 132
* 6649 6651
+ 580 6652
= 6653 582
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 579 6658
imp 6659 89
imp 589 6660
imp 572 6661
all 6662
all 6663
imp 6664 89
imp 6647 6665
imp 6666 89
s 378
* 242 132
+ 6669 5
* 6668 6670
+ 132 6671
spec 6633 6672 1135
= 25 488
imp 6674 89
all 6675
imp 6676 89
imp 126 4064
spec 180 5 1135
spec 6678 242 6679
= 133 488
imp 6681 89
all 6682
imp 6683 89
= 25 132
imp 6685 89
all 6686
imp 6687 89
= 118 425
imp 6689 89
all 6690
imp 6691 89
imp 1287 126
imp 6692 6693
= 133 17
imp 6695 89
all 6696
imp 6697 89
imp 113 696
imp 6698 6699
all 6700
spec 130 5 1135
spec 6701 117 6702
spec 6694 242 6703
mp 6688 6704 1135
+ 3728 1
= 6706 488
imp 6707 89
all 6708
imp 6709 89
= 133 3728
imp 6711 89
all 6712
imp 6713 89
* 51 425
= 1283 6715
imp 6716 89
all 6717
imp 6718 89
+ 6715 1
= 6720 5
imp 6721 89
all 6722
imp 6723 89
imp 6724 1287
imp 6719 6725
= 4672 17
imp 6727 89
all 6728
imp 6729 89
imp 113 4676
imp 6730 6731
all 6732
spec 130 117 1135
spec 6733 2687 6734
spec 6726 242 6735
= 117 2687
imp 2537 1287
spec 115 117 1135
spec 6738 2687 6739
= 1 3728
spec 56 117 1135
refl 2687
law 6743
subst 6741 2687 117 6742 6744
mp 6737 6740 6745
mp 6714 6736 6746
= 133 132
imp 6748 89
all 6749
imp 6750 89
= 292 359
imp 6752 89
all 6753
imp 6754 89
= 292 622
imp 6756 89
all 6757
imp 6758 89
= 6720 629
imp 6760 89
all 6761
imp 6762 89
imp 1287 6763
imp 6759 6764
= 292 624
imp 6766 89
all 6767
imp 6768 89
+ 2657 1
= 6770 924
imp 6771 89
all 6772
imp 6773 89
imp 113 6774
imp 6769 6775
all 6776
= 6770 153
imp 6778 89
all 6779
imp 6780 89
imp 113 6781
imp 554 6782
all 6783
all 6784
spec 162 51 1135
spec 6785 173 6786
spec 6777 117 6787
spec 6765 117 6788
spec 296 17 1135
mp 6755 6789 6790
spec 97 117 1135
mp 6751 6791 6792
mp 6710 6747 6793
mp 6684 6705 6794
mp 6677 6680 6795
mp 521 1135 6796
* 1 6670
+ 6798 132
* 6799 243
+ 6800 5
= 6672 6801
spec 6642 6799 1135
s 531
* 6804 6638
+ 425 6805
* 1 6638
+ 6807 425
* 6808 489
+ 6809 17
= 6806 6810
s 5825
* 5229 573
+ 6813 5
* 6812 6814
+ 573 6815
* 1 6814
+ 6817 573
* 6818 5230
+ 6819 5
= 6816 6820
all 6821
s 5848
* 5260 17
+ 6824 5
* 6823 6825
+ 17 6826
* 1 6825
+ 6828 17
* 6829 5261
+ 6830 5
= 6827 6831
all 6832
all 6833
spec 516 242 1135
spec 6834 132 6835
spec 6822 5 6836
spec 6811 1 6837
mp 6802 6803 6838
intro 6839
mp 6644 6797 6840
intro 6841
mp 6647 1135 6842
= 5903 6652
imp 6844 89
all 6845
imp 6846 89
* 4401 1
= 6848 5
imp 6849 89
all 6850
imp 6851 89
+ 751 5
= 6853 4438
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 4437 6858
imp 6859 89
imp 6852 6860
imp 4445 6861
+ 6813 117
* 6586 6863
= 174 4447
imp 6865 89
all 6866
imp 6867 89
+ 4452 17
= 784 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6868 6874
imp 6875 89
* 4447 1
= 6877 5
imp 6878 89
all 6879
imp 6880 89
+ 784 5
= 6882 6869
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
imp 6868 6887
imp 6888 89
imp 6881 6889
imp 6876 6890
all 6891
= 174 5001
imp 6893 89
all 6894
imp 6895 89
+ 5006 17
= 1244 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6896 6902
imp 6903 89
* 5001 1
= 6905 5
imp 6906 89
all 6907
imp 6908 89
+ 1244 5
= 6910 6897
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6896 6915
imp 6916 89
imp 6909 6917
imp 6904 6918
all 6919
all 6920
= 1288 523
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 521 6926
imp 6927 89
+ 1288 5
= 6929 523
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 521 6934
imp 6935 89
imp 535 6936
imp 6928 6937
all 6938
all 6939
all 6940
spec 549 573 1135
spec 6941 425 6942
spec 6921 5 6943
spec 6892 1 6944
spec 6862 6864 6945
mp 589 6946 1135
= 5903 6649
imp 6948 89
all 6949
imp 6950 89
* 834 580
s 6952
* 6953 132
s 6954
= 6848 6955
imp 6956 89
all 6957
imp 6958 89
* 6955 5
= 6848 6960
imp 6961 89
all 6962
imp 6963 89
imp 6959 6964
= 6877 17
imp 6966 89
all 6967
imp 6968 89
= 6877 69
imp 6970 89
all 6971
imp 6972 89
imp 6969 6973
all 6974
spec 325 6583 1135
spec 6975 6586 6976
spec 6965 6863 6977
= 7 573
imp 6979 89
all 6980
imp 6981 89
* 6 580
s 6983
* 6984 1
= 6985 6955
imp 6986 89
all 6987
imp 6988 89
imp 6982 6989
spec 6990 5 1135
mp 572 6991 1135
mp 6951 6978 6992
mp 6847 6947 6993
intro 6994
intro 6995
gen 6996
gen 6997
mp 6664 6843 6998
intro 6999
mp 6667 6673 7000
intro 7001
mp 6635 1135 7002
intro 7003
gen 7004
mp 6594 6617 7005
intro 7006
dne 7007
intro 7008
intro 7009
intro 7010
gen 7011
gen 7012
gen 7013
gen 7014
mp 613 6577 7015
intro 7016
mp 521 1135 1135
intro 7018
intro 7019
mp 529 1135 7020
intro 7021
dne 7022
mp 521 1135 7023
mp 527 1135 1135
intro 7025
intro 7026
mp 529 1135 7027
intro 7028
dne 7029
+ 573 17
= 7031 6618
imp 7032 89
all 7033
imp 7034 89
= 5825 17
imp 7036 89
all 7037
+ 5266 132
= 1357 7039
imp 7040 89
all 7041
imp 7042 89
* 8 5230
+ 7044 117
= 7031 7045
spec 7041 8 1135
* 18 5261
+ 7048 132
= 4927 7049
* 5 5230
+ 7051 117
= 1 580
refl 573
law 7054
subst 7053 573 7052 1135 7055
* 17 5261
+ 7057 132
+ 7058 1
= 7059 7049
* 5261 5
= 1 7061
refl 5825
law 7063
subst 7062 5825 17 1135 7064
subst 2540 17 5825 7065 2548
+ 7058 7061
= 7067 1
* 132 425
* 1 7069
* 5 7069
* 5 425
+ 7072 117
+ 7071 7073
+ 5 7074
+ 2090 7075
+ 7070 7076
+ 1 7077
= 1 7049
= 7049 1
+ 7071 7072
+ 5 7081
+ 2090 7082
+ 7070 7083
+ 1 7084
+ 7085 117
* 425 573
* 5 7087
* 5 573
* 17 7087
* 17 573
+ 7090 7091
+ 17 7092
+ 7089 7093
+ 7088 7094
+ 5 7095
+ 7096 132
= 7097 1
+ 7084 117
+ 1 7099
+ 7095 132
+ 5 7101
= 7102 8
= 7101 1
+ 7083 117
+ 7070 7105
+ 7094 132
+ 7088 7107
+ 7088 1
= 7108 7109
= 7107 1
+ 7082 117
+ 2090 7112
+ 7093 132
+ 7089 7114
+ 7089 1
= 7115 7116
= 7114 1
+ 7081 117
+ 5 7119
+ 7092 132
+ 17 7121
= 7122 25
+ 7092 1
+ 7091 1
+ 7090 7125
= 7124 7126
* 573 580
* 117 7128
+ 7129 5
+ 7130 1
+ 7129 8
= 7131 7132
all 7133
spec 23 7071 1135
spec 7134 7072 7135
spec 7127 117 7136
refl 7120
law 7138
subst 7123 7119 7074 7137 7139
+ 7093 1
+ 17 7124
= 7141 7142
spec 1966 7081 1967
spec 7143 117 7144
subst 7118 7120 7075 7140 7145
refl 7113
law 7147
subst 7117 7112 7075 7146 7148
+ 7094 1
+ 7089 7141
= 7150 7151
* 17 580
+ 7153 5
+ 7154 1
+ 7153 8
= 7155 7156
all 7157
spec 23 2090 1135
spec 7158 7082 7159
spec 7152 117 7160
subst 7111 7113 7076 7149 7161
refl 7106
law 7163
subst 7110 7105 7076 7162 7164
+ 7095 1
+ 7088 7150
= 7166 7167
* 17 7128
+ 7169 5
+ 7170 1
+ 7169 8
= 7171 7172
all 7173
spec 23 7070 1135
spec 7174 7083 7175
spec 7168 117 7176
subst 7104 7106 7077 7165 7177
refl 7100
law 7179
subst 7103 7099 7077 7178 7180
+ 7096 1
+ 5 7166
= 7182 7183
spec 23 1 1135
spec 22 7084 7185
spec 7184 117 7186
subst 7098 7100 7078 7181 7187
= 7049 1955
= 7048 1
+ 7069 425
+ 51 7191
* 13 7192
+ 5 17
+ 7087 573
+ 51 7195
* 7194 7196
= 7197 1
+ 7070 2090
+ 1 7199
+ 7200 7082
+ 7088 7089
+ 5 7202
+ 7203 7093
= 7204 1
+ 7199 7082
+ 1 7206
+ 7202 7093
+ 5 7208
= 7209 8
+ 7202 1
+ 7088 7116
= 7211 7212
spec 7174 2090 7175
spec 7213 7082 7214
refl 7207
law 7216
subst 7210 7206 7084 7215 7217
+ 7203 1
+ 5 7211
= 7219 7220
spec 22 7199 7185
spec 7221 7082 7222
subst 7205 7207 7085 7218 7223
* 1 7192
* 5 7192
+ 7225 7226
* 5 7196
* 17 7196
+ 7228 7229
= 7230 1
+ 7200 7226
+ 7203 7229
= 7233 7219
= 7229 1
* 5 7191
+ 2210 7236
* 17 51
* 17 7195
+ 7238 7239
= 7240 1
+ 5 7236
+ 17 7239
= 7243 25
+ 7087 1
* 17 7245
+ 7090 70
= 7246 7247
* 117 8
+ 153 314
= 7249 7250
all 7251
spec 74 5 1135
spec 7252 7069 7253
spec 7248 425 7254
refl 7242
law 7256
subst 7244 7236 7081 7255 7257
+ 1 7239
= 7240 7259
spec 53 5 1135
refl 7237
law 7262
subst 7260 2210 5 7261 7263
subst 7241 7242 7082 7258 7264
* 17 292
+ 7238 70
= 7266 7267
spec 7252 51 7253
spec 7268 7191 7269
subst 7235 7237 7082 7265 7270
refl 7232
law 7272
subst 7234 7226 7082 7271 7273
+ 1 7229
= 7230 7275
= 7228 1
* 1 7191
+ 52 7278
* 5 7195
+ 2210 7280
= 7281 1
+ 1 7278
+ 5 7280
= 7284 8
* 5 7245
+ 7088 59
= 7286 7287
spec 73 7069 2220
spec 7288 425 7289
refl 7283
law 7291
subst 7285 7278 7199 7290 7292
+ 1 7280
= 7281 7294
refl 7279
law 7296
subst 7295 52 1 2228 7297
subst 7282 7283 7200 7293 7298
spec 2235 7191 2236
subst 7277 7279 7200 7299 7300
refl 7227
law 7302
subst 7276 7225 7200 7301 7303
subst 7231 7232 7201 7274 7304
* 7194 1
+ 59 70
= 7306 7307
spec 80 1 1135
spec 79 5 7309
spec 7308 7192 7310
subst 7198 7227 7201 7305 7311
subst 7198 7201 7085 7224 7312
* 13 5230
* 7194 5261
= 7315 7306
= 5261 1
+ 7191 51
+ 7195 51
= 7319 1
+ 51 425
+ 7069 7321
+ 7087 292
+ 51 7245
= 7323 7324
+ 7128 8
+ 7128 1
+ 5 7327
= 7326 7328
all 7329
spec 34 7069 1135
spec 7330 51 7331
spec 7325 425 7332
+ 7069 2156
+ 573 51
+ 7087 7335
= 7336 7245
+ 1 573
= 4672 7338
spec 15 425 1135
spec 7339 51 7340
refl 7334
law 7342
subst 7337 2156 7321 7341 7343
+ 7195 1
+ 7087 4672
= 7345 7346
+ 7128 5
+ 7348 1
= 7349 7326
all 7350
spec 23 7069 1135
spec 7351 425 7352
spec 7347 51 7353
subst 7320 7334 7322 7344 7354
subst 7320 7322 7192 7333 7355
s 7191
= 1 7319
+ 7191 0
s 7359
+ 7195 0
s 7361
= 7362 198
add0 7191
law 7364
refl 7360
law 7366
subst 7363 7359 7191 7365 7367
addS 7191 0
law 7369
subst 7320 7360 7357 7368 7370
refl 7318
law 7372
subst 7358 7318 7357 7371 7373
= 5261 198
= 5260 1
* 2144 425
* 7321 573
= 7378 1
+ 425 7069
spec 7339 7069 7340
+ 6715 7069
* 51 573
+ 7383 7087
+ 1 7087
= 7384 7385
spec 56 425 1135
refl 7382
law 7388
subst 7386 6715 425 7387 7389
* 7321 1
+ 55 1146
= 7391 7392
spec 2135 132 2136
spec 7393 425 7394
subst 7379 7382 7380 7390 7395
subst 7379 7380 7191 7381 7396
* 1 573
= 5260 7398
= 624 1
= 1 2156
= 2156 1
+ 132 0
s 7403
= 1660 198
add0 132
law 7406
refl 7404
law 7408
subst 7405 7403 132 7407 7409
addS 132 0
law 7411
subst 7402 7404 622 7410 7412
refl 1952
law 7414
subst 7401 1952 622 7413 7415
subst 7400 1952 2144 2162 7416
refl 5229
law 7418
subst 7399 622 2144 7417 7419
subst 7376 7377 7191 7397 7420
refl 5230
law 7422
subst 7375 5229 7191 7421 7423
subst 7317 7357 7318 7374 7424
subst 7317 7318 7192 7356 7425
refl 7314
law 7427
subst 7316 5230 7192 7426 7428
= 7048 5266
spec 2023 1 2024
refl 7044
law 7432
subst 7430 8 13 7431 7433
subst 7190 7314 7193 7429 7434
subst 7190 7193 7085 7313 7435
refl 7045
law 7437
subst 7189 7044 7085 7436 7438
subst 7080 7086 7078 7188 7439
subst 7079 7045 7078 7440 7438
+ 7075 7200
+ 7091 132
+ 7090 7443
+ 17 7444
+ 7445 7203
= 7446 1
+ 2090 7074
+ 7070 7448
+ 1 7449
+ 5 7450
+ 7089 7444
+ 7088 7452
+ 5 7453
+ 17 7454
= 7455 1
+ 5 7449
+ 1 7457
+ 17 7453
+ 5 7459
= 7460 8
= 7459 1
+ 5 7448
+ 7070 7463
+ 17 7452
+ 7088 7465
= 7466 7109
+ 17 7116
+ 7089 25
= 7468 7469
spec 1946 2090 1947
spec 7470 7074 7471
refl 7464
law 7473
subst 7467 7463 7076 7472 7474
+ 17 7109
+ 7088 25
= 7476 7477
spec 1946 7070 1947
spec 7478 7448 7479
subst 7462 7464 7077 7475 7480
refl 7458
law 7482
subst 7461 7457 7077 7481 7483
spec 1946 1 1947
spec 32 7449 7485
subst 7456 7458 7078 7484 7486
+ 7074 7200
+ 5 7488
+ 7444 7203
+ 17 7490
= 7491 25
= 7490 1
+ 2090 7073
+ 7070 7494
+ 1 7495
+ 7071 7496
+ 7089 7443
+ 7088 7498
+ 5 7499
+ 7090 7500
= 7501 1
+ 7071 7495
+ 1 7503
+ 7090 7499
+ 5 7505
= 7506 8
= 7505 1
+ 7071 7494
+ 7070 7509
+ 7090 7498
+ 7088 7511
= 7512 7109
+ 7090 7116
+ 7090 1
+ 7089 7515
= 7514 7516
+ 7129 1
+ 5 7518
= 7132 7519
all 7520
spec 34 7071 1135
spec 7521 2090 7522
spec 7517 7073 7523
refl 7510
law 7525
subst 7513 7509 7448 7524 7526
+ 7090 7109
+ 7088 7515
= 7528 7529
spec 7521 7070 7522
spec 7530 7494 7531
subst 7508 7510 7449 7527 7532
refl 7504
law 7534
subst 7507 7503 7449 7533 7535
+ 7090 8
+ 5 7515
= 7537 7538
spec 7521 1 7522
spec 7539 7495 7540
subst 7502 7504 7450 7536 7541
+ 7073 7200
+ 7071 7543
+ 7443 7203
+ 7090 7545
= 7546 7515
= 7545 1
+ 2090 117
+ 7070 7549
+ 1 7550
+ 7072 7551
+ 7089 132
+ 7088 7553
+ 5 7554
+ 7091 7555
= 7556 1
+ 7072 7550
+ 1 7558
+ 7091 7554
+ 5 7560
= 7561 8
= 7560 1
+ 7072 7549
+ 7070 7564
+ 7091 7553
+ 7088 7566
= 7567 7109
+ 7091 7116
+ 7089 7125
= 7569 7570
* 117 580
+ 7572 8
+ 7572 1
+ 5 7574
= 7573 7575
all 7576
spec 34 7072 1135
spec 7577 2090 7578
spec 7571 117 7579
refl 7565
law 7581
subst 7568 7564 7494 7580 7582
+ 7091 7109
+ 7088 7125
= 7584 7585
spec 7577 7070 7578
spec 7586 7549 7587
subst 7563 7565 7495 7583 7588
refl 7559
law 7590
subst 7562 7558 7495 7589 7591
+ 7091 8
+ 5 7125
= 7593 7594
spec 7577 1 7578
spec 7595 7550 7596
subst 7557 7559 7496 7592 7597
+ 117 7200
+ 7072 7599
+ 132 7203
+ 7091 7601
= 7602 7125
= 7601 1
+ 117 7199
+ 1 7605
+ 132 7202
+ 5 7607
= 7608 8
= 7607 1
+ 117 2090
+ 7070 7611
+ 132 7089
+ 7088 7613
= 7614 7109
spec 1956 2090 1957
refl 7612
law 7617
subst 7615 7611 7549 7616 7618
+ 132 7109
+ 7088 133
= 7620 7621
spec 2015 7070 2016
spec 7622 2090 7623
subst 7610 7612 7550 7619 7624
refl 7606
law 7626
subst 7609 7605 7550 7625 7627
spec 2015 1 2016
spec 2151 7199 7629
subst 7604 7606 7551 7628 7630
refl 7600
law 7632
subst 7603 7599 7551 7631 7633
+ 7443 1
+ 7091 133
= 7635 7636
+ 7572 5
+ 7638 1
= 7639 7573
all 7640
spec 23 7072 1135
spec 7641 117 7642
spec 7637 7200 7643
subst 7548 7600 7552 7634 7644
subst 7548 7552 7496 7598 7645
refl 7544
law 7647
subst 7547 7543 7496 7646 7648
+ 7444 1
+ 7090 7635
= 7650 7651
spec 7134 7073 7135
spec 7652 7200 7653
subst 7493 7544 7497 7649 7654
subst 7493 7497 7450 7542 7655
refl 7489
law 7657
subst 7492 7488 7450 7656 7658
+ 7445 1
+ 17 7650
= 7660 7661
spec 1966 7074 1967
spec 7662 7200 7663
subst 7447 7489 7451 7659 7664
subst 7447 7451 7078 7487 7665
+ 7075 5825
+ 7445 7061
= 7668 7660
= 7061 1
* 7192 1
* 7196 5
= 7672 1
* 7191 1
+ 55 7674
* 7195 5
+ 223 7676
= 7677 1
+ 1 7674
+ 5 7676
= 7680 8
= 7676 1
* 7069 1
+ 7683 1146
* 7087 5
+ 7685 3395
= 7686 1
+ 7070 1146
+ 7088 3395
= 7689 7109
= 1157 7398
spec 66 425 1135
spec 7691 1 7692
refl 7688
law 7694
subst 7690 1146 2090 7693 7695
+ 1 3395
= 7686 7697
= 7685 1
* 132 2090
* 425 7089
= 7701 1
* 2060 425
* 7072 1
* 5 1146
= 7704 7705
spec 86 1 1135
spec 85 132 7707
spec 7706 425 7708
* 1137 425
* 2082 573
= 7711 7398
refl 7710
law 7713
subst 7712 1137 2060 2093 7714
= 1 7711
* 2082 1
* 425 59
= 7717 7718
spec 3399 1 3400
spec 7719 425 7720
subst 7716 7710 7700 7721 7714
subst 7702 7710 7703 7715 7722
subst 7702 7703 7070 7709 7723
* 132 1146
* 425 3395
= 7726 1146
refl 7725
law 7728
subst 7727 1146 2090 7693 7729
* 7087 1
* 425 1157
= 7731 7732
spec 3399 425 3400
spec 7733 1 7734
subst 7699 7725 7700 7730 7735
subst 7699 7700 7070 7724 7736
refl 7684
law 7738
subst 7698 7683 7070 7737 7739
subst 7687 7688 7199 7696 7740
* 7195 1
+ 7731 1157
= 7742 7743
* 7348 1
* 7128 1
+ 7746 59
= 7745 7747
all 7748
spec 80 7069 1135
spec 7749 425 7750
spec 7744 1 7751
subst 7682 7684 7199 7741 7752
refl 7679
law 7754
subst 7681 7674 7199 7753 7755
+ 1 7676
= 7677 7757
refl 7675
law 7759
subst 7758 55 1 2124 7760
subst 7678 7679 7200 7756 7761
* 7196 1
+ 55 7742
= 7763 7764
spec 2135 7191 2136
spec 7765 1 7766
subst 7673 7675 7200 7762 7767
= 7061 64
subst 7769 5230 7192 7426 7064
subst 7670 7671 7200 7768 7770
refl 7667
law 7772
subst 7669 5825 7200 7771 7773
+ 1 7061
= 7067 7775
= 7058 1
= 7058 1955
= 7057 1
= 7057 70
refl 7051
law 7781
subst 7780 5230 7192 7426 7782
subst 7779 7226 7082 7271 7783
refl 7052
law 7785
subst 7778 7051 7082 7784 7786
subst 7777 7112 7075 7146 7787
+ 7052 5825
refl 7789
law 7790
subst 7776 7052 7075 7788 7791
subst 7068 7667 7442 7774 7792
subst 7068 7442 7078 7666 7793
subst 7068 7078 7045 7441 7794
subst 7060 5825 17 7066 7795
subst 7050 7052 573 7056 7796
mp 7046 7047 7797
intro 7798
mp 7043 1135 7799
intro 7800
gen 7801
mp 7038 1135 7802
intro 7803
dne 7804
mp 7035 1135 7805
intro 7806
gen 7807
mp 526 7030 7808
intro 7809
dne 7810
mp 540 7024 7811
intro 7812
intro 7813
intro 7814
gen 7815
gen 7816
gen 7817
gen 7818
gen 7819
mp 550 7017 7820
intro 7821
* 132 117
+ 7823 17
* 727 7824
+ 117 7825
= 7826 1
* 1 2086
* 17 117
* 1 7829
* 117 117
* 17 7831
* 1 7832
+ 17 7829
+ 5 7834
+ 7833 7835
+ 7830 7836
+ 7828 7837
+ 64 7838
* 5 7824
+ 7840 117
* 7841 622
+ 7842 17
= 1 7843
= 7843 1
+ 7833 7834
+ 7830 7846
+ 7828 7847
+ 64 7848
+ 7849 5
* 5 17
* 17 132
* 5 7852
* 117 132
* 5 7854
* 132 132
* 117 7856
* 5 7857
+ 117 7854
+ 7858 7859
+ 7855 7860
+ 7853 7861
+ 7851 7862
+ 7863 17
= 7864 1
+ 7848 5
+ 64 7866
+ 7862 17
+ 7851 7868
+ 7851 1
= 7869 7870
= 7868 1
+ 7847 5
+ 7828 7873
+ 7861 17
+ 7853 7875
+ 7853 1
= 7876 7877
= 7875 1
+ 7846 5
+ 7830 7880
+ 7860 17
+ 7855 7882
+ 7855 1
= 7883 7884
= 7882 1
+ 7834 5
+ 7833 7887
+ 7859 17
+ 7858 7889
+ 7858 1
= 7890 7891
= 7889 1
+ 5 7829
+ 17 7894
+ 117 25
+ 17 118
= 7896 7897
spec 2152 5 2153
spec 7898 7829 7899
+ 7829 5
+ 17 7901
+ 7854 17
+ 117 7903
= 7904 118
+ 7854 1
+ 1 7854
= 7906 7907
spec 15 7829 1135
spec 7908 5 7909
refl 7902
law 7911
subst 7905 7901 7894 7910 7912
+ 7859 1
+ 117 7906
= 7914 7915
spec 2171 7829 2172
spec 7916 5 7917
subst 7893 7902 7895 7913 7918
subst 7893 7895 7835 7900 7919
refl 7888
law 7921
subst 7892 7887 7835 7920 7922
+ 7860 1
+ 7858 7914
= 7924 7925
* 425 425
* 132 7927
* 17 7928
+ 7929 5
+ 7930 1
+ 7929 8
= 7931 7932
all 7933
spec 23 7833 1135
spec 7934 7834 7935
spec 7926 5 7936
subst 7886 7888 7836 7923 7937
refl 7881
law 7939
subst 7885 7880 7836 7938 7940
+ 7861 1
+ 7855 7924
= 7942 7943
* 17 7069
+ 7945 5
+ 7946 1
+ 7945 8
= 7947 7948
all 7949
spec 23 7830 1135
spec 7950 7846 7951
spec 7944 5 7952
subst 7879 7881 7837 7941 7953
refl 7874
law 7955
subst 7878 7873 7837 7954 7956
+ 7862 1
+ 7853 7942
= 7958 7959
* 117 425
* 17 7961
+ 7962 5
+ 7963 1
+ 7962 8
= 7964 7965
all 7966
spec 23 7828 1135
spec 7967 7847 7968
spec 7960 5 7969
subst 7872 7874 7838 7957 7970
refl 7867
law 7972
subst 7871 7866 7838 7971 7973
+ 7863 1
+ 7851 7958
= 7975 7976
+ 7901 1
+ 7829 8
= 7978 7979
all 7980
spec 23 64 1135
spec 7981 7848 7982
spec 7977 5 7983
subst 7865 7867 7839 7974 7984
= 7843 42
= 7842 1
+ 7830 17
+ 64 7988
* 7989 1938
+ 7855 117
+ 7851 7991
* 7992 2144
= 7993 1
+ 64 7828
+ 7995 7847
+ 7851 7853
+ 7997 1
+ 7851 7877
= 7998 7999
spec 7981 7828 7982
spec 8000 7847 8001
* 64 1938
* 7988 1938
+ 8003 8004
* 7851 2144
* 7991 2144
+ 8006 8007
= 8008 1
+ 7995 8004
+ 7997 8007
= 8011 7998
= 8007 1
+ 7830 7833
+ 8014 7834
+ 7855 7858
+ 8016 1
+ 7855 7891
= 8017 8018
spec 7950 7833 7951
spec 8019 7834 8020
* 7830 1938
* 17 1938
+ 8022 8023
* 7855 2144
* 117 2144
+ 8025 8026
= 8027 1
+ 8014 8023
+ 8016 8026
= 8030 8017
= 8026 1
+ 7238 7829
* 117 51
+ 8034 7854
= 8035 7907
spec 53 17 1135
refl 8033
law 8038
subst 8036 7238 17 8037 8039
* 117 292
+ 8034 314
= 8041 8042
* 132 8
+ 2855 1137
= 8044 8045
all 8046
spec 74 17 1135
spec 8047 51 8048
spec 8043 117 8049
subst 8032 8033 7834 8040 8050
refl 8029
law 8052
subst 8031 8023 7834 8051 8053
+ 1 8026
= 8027 8055
= 8025 1
* 7830 51
* 7830 117
+ 8058 8059
* 7855 51
* 7855 132
+ 8061 8062
= 8063 1
+ 7830 8059
+ 7855 8062
= 8066 7884
= 8062 1
* 7829 117
* 1 8069
* 7854 132
* 5 8071
= 8072 59
* 7854 1
* 117 1137
= 8074 8075
= 3382 3377
all 8077
spec 86 17 1135
spec 8078 117 8079
spec 8076 117 8080
refl 8070
law 8082
subst 8073 8069 7832 8081 8083
* 7855 1
* 5 8074
= 8085 8086
spec 85 7829 7707
spec 8087 117 8088
subst 8068 8070 7833 8084 8089
refl 8065
law 8091
subst 8067 8059 7833 8090 8092
+ 1 8062
= 8063 8094
spec 53 7830 1135
refl 8060
law 8097
subst 8095 8058 7830 8096 8098
subst 8064 8065 8014 8093 8099
* 7855 292
+ 8061 8085
= 8101 8102
* 7945 8
* 7945 5
* 7945 1
+ 8105 8106
= 8104 8107
all 8108
spec 74 7830 1135
spec 8109 51 8110
spec 8103 117 8111
subst 8057 8060 8014 8100 8112
refl 8024
law 8114
subst 8056 8022 8014 8113 8115
subst 8028 8029 8015 8054 8116
* 7991 1
+ 8085 314
= 8118 8119
* 7946 1
+ 8106 59
= 8121 8122
all 8123
spec 80 7830 1135
spec 8124 17 8125
spec 8120 1938 8126
subst 8013 8024 8015 8117 8127
subst 8013 8015 7847 8021 8128
refl 8010
law 8130
subst 8012 8004 7847 8129 8131
+ 1 8007
= 8008 8133
= 8006 1
* 64 51
* 64 117
+ 8136 8137
* 7851 51
* 7851 132
+ 8139 8140
= 8141 1
+ 64 8137
+ 7851 8140
= 8144 7870
* 7851 1
* 5 70
= 8146 8147
spec 85 5 7707
spec 8148 117 8149
refl 8143
law 8151
subst 8145 8137 7828 8150 8152
+ 1 8140
= 8141 8154
spec 53 64 1135
refl 8138
law 8157
subst 8155 8136 64 8156 8158
subst 8142 8143 7995 8153 8159
* 7851 292
+ 8139 8146
= 8161 8162
* 7829 8
* 7829 5
* 7829 1
+ 8165 8166
= 8164 8167
all 8168
spec 74 64 1135
spec 8169 51 8170
spec 8163 117 8171
subst 8135 8138 7995 8160 8172
refl 8005
law 8174
subst 8134 8003 7995 8173 8175
subst 8009 8010 7996 8132 8176
* 7992 1
+ 8146 8118
= 8178 8179
* 7901 1
+ 8166 59
= 8181 8182
all 8183
spec 80 64 1135
spec 8184 7988 8185
spec 8180 1938 8186
subst 7994 8005 7996 8177 8187
subst 7994 7996 7849 8002 8188
* 7989 359
* 7992 622
= 8191 8178
= 622 1
= 1 1952
= 1952 1
+ 117 0
s 8196
= 7404 198
add0 117
law 8199
refl 8197
law 8201
subst 8198 8196 117 8200 8202
addS 117 0
law 8204
subst 8195 8197 359 8203 8205
refl 1950
law 8207
subst 8194 1950 359 8206 8208
subst 8193 1950 1938 1958 8209
refl 8190
law 8211
subst 8192 359 1938 8210 8212
* 1 622
= 7842 8214
= 7841 1
+ 64 7830
+ 8217 17
+ 7851 7855
+ 8219 1
+ 7851 7884
= 8220 8221
spec 7981 7830 7982
spec 8222 17 8223
= 7841 4927
= 7840 1
* 1 7894
* 5 25
+ 7851 59
= 8228 8229
spec 73 5 2220
spec 8230 7829 8231
= 7840 59
= 7824 1
= 7824 42
= 1137 2060
spec 66 117 1135
spec 8236 17 8237
refl 506
law 8239
subst 8235 409 7829 8238 8240
subst 8234 7901 7894 7910 8241
refl 509
law 8243
subst 8233 506 7894 8242 8244
subst 8226 8227 8217 8232 8245
refl 510
law 8247
subst 8225 509 8217 8246 8248
subst 8216 8218 7989 8224 8249
refl 511
law 8251
subst 8215 510 7989 8250 8252
subst 7987 8190 7990 8213 8253
subst 7987 7990 7849 8189 8254
refl 512
law 8256
subst 7986 511 7849 8255 8257
subst 7845 7850 7839 7985 8258
subst 7844 512 7839 8259 8257
+ 7833 7894
+ 7830 8261
+ 7828 8262
+ 64 8263
+ 17 8264
+ 17 7854
+ 7858 8266
+ 7855 8267
+ 7853 8268
+ 7851 8269
+ 117 8270
= 8271 1
+ 17 8263
+ 64 8273
+ 117 8269
+ 7851 8275
= 8276 7870
= 8275 1
+ 17 8262
+ 7828 8279
+ 117 8268
+ 7853 8281
= 8282 7877
= 8281 1
+ 17 8261
+ 7830 8285
+ 117 8267
+ 7855 8287
= 8288 7884
= 8287 1
+ 7833 7895
+ 117 8266
+ 7858 8292
= 8293 7891
refl 8291
law 8295
subst 8294 7895 7835 7900 8296
+ 117 7891
+ 7858 118
= 8298 8299
spec 2152 7833 2153
spec 8300 7894 8301
subst 8290 8291 7836 8297 8302
refl 8286
law 8304
subst 8289 8285 7836 8303 8305
+ 117 7884
+ 7855 118
= 8307 8308
spec 2152 7830 2153
spec 8309 8261 8310
subst 8284 8286 7837 8306 8311
refl 8280
law 8313
subst 8283 8279 7837 8312 8314
+ 117 7877
+ 7853 118
= 8316 8317
spec 2152 7828 2153
spec 8318 8262 8319
subst 8278 8280 7838 8315 8320
refl 8274
law 8322
subst 8277 8273 7838 8321 8323
+ 117 7870
+ 7851 118
= 8325 8326
spec 2152 64 2153
spec 8327 8263 8328
subst 8272 8274 7839 8324 8329
= 7826 118
= 7825 1
+ 1 2099
+ 51 8333
* 8334 7894
* 5 132
+ 5 8336
+ 51 8337
* 8338 8266
= 8339 1
+ 7828 8014
+ 64 8341
+ 7894 8342
+ 7853 8016
+ 7851 8344
+ 8266 8345
= 8346 1
+ 7833 7829
+ 7830 8348
+ 7828 8349
+ 64 8350
+ 5 8351
+ 7858 7854
+ 7855 8353
+ 7853 8354
+ 7851 8355
+ 17 8356
= 8357 1
+ 5 8350
+ 64 8359
+ 17 8355
+ 7851 8361
= 8362 7870
= 8361 1
+ 5 8349
+ 7828 8365
+ 17 8354
+ 7853 8367
= 8368 7877
= 8367 1
+ 5 8348
+ 7830 8371
+ 17 8353
+ 7855 8373
= 8374 7884
+ 17 7891
+ 7858 25
= 8376 8377
spec 1946 7833 1947
spec 8378 7829 8379
refl 8372
law 8381
subst 8375 8371 8261 8380 8382
+ 17 7884
+ 7855 25
= 8384 8385
spec 1946 7830 1947
spec 8386 8348 8387
subst 8370 8372 8262 8383 8388
refl 8366
law 8390
subst 8369 8365 8262 8389 8391
+ 17 7877
+ 7853 25
= 8393 8394
spec 1946 7828 1947
spec 8395 8349 8396
subst 8364 8366 8263 8392 8397
refl 8360
law 8399
subst 8363 8359 8263 8398 8400
+ 17 7870
+ 7851 25
= 8402 8403
spec 1946 64 1947
spec 8404 8350 8405
subst 8358 8360 8264 8401 8406
+ 7829 8342
+ 5 8408
+ 7854 8345
+ 17 8410
= 8411 25
= 8410 1
+ 7829 8341
+ 64 8414
+ 7854 8344
+ 7851 8416
= 8417 7870
= 8416 1
+ 7829 8014
+ 7828 8420
+ 7854 8016
+ 7853 8422
= 8423 7877
= 8422 1
+ 7829 7833
+ 7830 8426
+ 7854 7858
+ 7855 8428
= 8429 7884
spec 7908 7833 7909
refl 8427
law 8432
subst 8430 8426 8348 8431 8433
+ 7854 7884
+ 7855 7906
= 8435 8436
+ 7069 8
+ 7069 1
+ 5 8439
= 8438 8440
all 8441
spec 34 7829 1135
spec 8442 7830 8443
spec 8437 7833 8444
subst 8425 8427 8349 8434 8445
refl 8421
law 8447
subst 8424 8420 8349 8446 8448
+ 7854 7877
+ 7853 7906
= 8450 8451
spec 8442 7828 8443
spec 8452 8014 8453
subst 8419 8421 8350 8449 8454
refl 8415
law 8456
subst 8418 8414 8350 8455 8457
+ 7854 7870
+ 7851 7906
= 8459 8460
spec 8442 64 8443
spec 8461 8341 8462
subst 8413 8415 8351 8458 8463
refl 8409
law 8465
subst 8412 8408 8351 8464 8466
+ 8266 1
+ 17 7906
= 8468 8469
spec 1966 7829 1967
spec 8470 8342 8471
subst 8347 8409 8352 8467 8472
subst 8347 8352 8264 8407 8473
* 51 7894
* 8333 7894
+ 8475 8476
* 51 8266
* 8337 8266
+ 8478 8479
= 8480 1
+ 7894 8476
+ 8266 8479
= 8483 8468
= 8479 1
+ 7828 7833
+ 8217 8486
+ 7853 7858
+ 8219 8488
= 8489 1
+ 7830 8486
+ 64 8491
+ 7855 8488
+ 7851 8493
= 8494 7870
+ 7855 7877
+ 7853 7884
= 8496 8497
+ 7945 1
+ 5 8499
= 7948 8500
all 8501
spec 34 7830 1135
spec 8502 7828 8503
spec 8498 7833 8504
refl 8492
law 8506
subst 8495 8491 8341 8505 8507
spec 8222 8486 8223
subst 8490 8492 8342 8508 8509
* 2099 7894
+ 8227 8511
* 5 8266
* 8336 8266
+ 8513 8514
= 8515 1
+ 8217 8511
+ 8219 8514
= 8518 8220
= 8514 1
* 2099 5
* 2099 7829
+ 8521 8522
* 8336 17
* 8336 7854
+ 8524 8525
= 8526 1
+ 7828 8522
+ 7853 8525
= 8529 7877
= 8525 1
* 117 7829
* 1 8532
* 132 7854
* 5 8534
= 8535 59
= 8534 1
* 409 117
* 7823 132
= 8539 2060
refl 8538
law 8541
subst 8540 409 7829 8238 8542
= 1 8539
* 7823 1
* 132 314
= 8545 8546
all 7719
spec 86 117 1135
spec 8548 17 8549
spec 8547 117 8550
subst 8544 8538 8532 8551 8542
subst 8537 8538 8069 8543 8552
subst 8537 8069 7832 8081 8553
refl 8533
law 8555
subst 8536 8532 7832 8554 8556
* 8336 1
* 5 1137
= 8558 8559
spec 85 117 7707
spec 8560 7829 8561
subst 8531 8533 7833 8557 8562
refl 8528
law 8564
subst 8530 8522 7833 8563 8565
+ 1 8525
= 8526 8567
= 8524 1
* 1 153
* 5 151
= 8571 59
spec 8236 5 8237
refl 8570
law 8574
subst 8572 153 2086 8573 8575
spec 8560 5 8561
subst 8569 8570 7828 8576 8577
refl 8523
law 8579
subst 8568 8521 7828 8578 8580
subst 8527 8528 8486 8566 8581
* 8336 25
+ 8524 8558
= 8583 8584
* 17 425
* 8586 8
* 8586 5
* 8586 1
+ 8588 8589
= 8587 8590
all 8591
spec 74 2099 1135
spec 8592 5 8593
spec 8585 7829 8594
subst 8520 8523 8486 8582 8595
refl 8517
law 8597
subst 8519 8511 8486 8596 8598
+ 1 8514
= 8515 8600
refl 8512
law 8602
subst 8601 8227 8217 8232 8603
subst 8516 8517 8487 8599 8604
* 8337 1
+ 59 8558
= 8606 8607
spec 79 2099 7309
spec 8608 7894 8609
subst 8485 8512 8487 8605 8610
subst 8485 8487 8342 8510 8611
refl 8482
law 8613
subst 8484 8476 8342 8612 8614
+ 1 8479
= 8480 8616
= 8478 1
* 51 7829
+ 223 8619
* 51 7854
+ 2657 8621
= 8622 1
+ 5 8619
+ 17 8621
= 8625 25
spec 56 7829 1135
refl 8624
law 8628
subst 8626 8619 7829 8627 8629
+ 1 8621
= 8622 8631
spec 56 5 1135
refl 8620
law 8634
subst 8632 223 5 8633 8635
subst 8623 8624 7894 8630 8636
* 51 25
+ 2657 55
= 8638 8639
* 51 8
+ 223 55
= 8641 8642
all 8643
spec 74 51 1135
spec 8644 5 8645
spec 8640 7829 8646
subst 8618 8620 7894 8637 8647
refl 8477
law 8649
subst 8617 8475 7894 8648 8650
subst 8481 8482 8343 8615 8651
* 8338 1
+ 55 8606
= 8653 8654
spec 2135 8333 2136
spec 8655 7894 8656
subst 8340 8477 8343 8652 8657
subst 8340 8343 8264 8474 8658
* 8334 506
* 8338 7824
= 8661 8653
refl 8660
law 8663
subst 8662 506 7894 8242 8664
* 1 7824
= 7825 8666
= 727 1
+ 8333 51
+ 8337 51
= 8670 1
+ 51 2099
+ 1 8672
+ 5 292
+ 51 8
= 8674 8675
spec 34 1 1135
spec 33 51 8677
spec 8676 2099 8678
+ 2099 51
+ 1 8680
+ 8336 51
+ 5 8682
= 8683 8
+ 8336 1
+ 1 8336
= 8685 8686
spec 15 2099 1135
spec 8687 51 8688
refl 8681
law 8690
subst 8684 8680 8672 8689 8691
+ 8337 1
+ 5 8685
= 8693 8694
spec 22 2099 7185
spec 8695 51 8696
subst 8671 8681 8673 8692 8697
subst 8671 8673 8334 8679 8698
s 8333
= 1 8670
+ 8333 0
s 8702
+ 8337 0
s 8704
= 8705 198
add0 8333
law 8707
refl 8703
law 8709
subst 8706 8702 8333 8708 8710
addS 8333 0
law 8712
subst 8671 8703 8700 8711 8713
refl 8669
law 8715
subst 8701 8669 8700 8714 8716
= 727 198
= 629 1
* 1938 1
* 2144 5
= 8721 1
+ 55 314
+ 223 2855
= 8724 1
+ 1 314
+ 5 2855
= 8727 8
spec 8236 1 8237
refl 8726
law 8730
subst 8728 314 2099 8729 8731
+ 1 2855
= 8724 8733
refl 8723
law 8735
subst 8734 55 1 2124 8736
subst 8725 8726 8333 8732 8737
* 2144 1
+ 55 1137
= 8739 8740
spec 2135 117 2136
spec 8741 1 8742
subst 8722 8723 8333 8738 8743
= 629 64
refl 364
law 8746
subst 8745 359 1938 8210 8747
subst 8719 8720 8333 8744 8748
refl 505
law 8750
subst 8718 364 8333 8749 8751
subst 8668 8700 8669 8717 8752
subst 8668 8669 8334 8699 8753
refl 507
law 8755
subst 8667 505 8334 8754 8756
subst 8332 8660 8335 8665 8757
subst 8332 8335 8264 8659 8758
refl 508
law 8760
subst 8331 507 8264 8759 8761
subst 7827 8265 7839 8330 8762
subst 7827 7839 512 8260 8763
gen 8764
gen 8765
gen 8766
gen 8767
mp 517 7822 8768
intro 8769
imp 484 6590
all 8771
imp 8772 89
all 8773
imp 8774 89
imp 209 8775
all 8776
spec 8776 1 1135
spec 97 1 1135
mp 97 8778 8779
intro 8780
imp 363 6590
all 8782
imp 8783 89
all 8784
imp 8785 89
imp 440 8786
imp 8776 8787
all 8788
= 7 0
imp 8790 89
all 8791
imp 8792 89
imp 8793 495
all 8794
imp 8795 89
all 8796
imp 8797 89
imp 102 8798
ind 8776
* 6 117
s 8801
* 8802 1
* 243 0
s 8804
= 8803 8805
imp 8806 89
all 8807
imp 8808 89
imp 8793 8809
all 8810
spec 8796 0 1135
spec 186 1 1135
imp 102 191
imp 241 8814
= 726 17
imp 8816 89
all 8817
imp 8818 89
imp 113 3104
imp 8819 8820
all 8821
spec 130 198 1135
spec 8822 0 8823
spec 8815 1 8824
mp 8793 8825 1135
spec 102 1 1135
mp 102 8826 8827
mp 185 8813 8828
intro 8829
dne 8830
intro 8831
gen 8832
mp 8811 8812 8833
intro 8834
intro 8835
mp 8799 8800 8836
spec 5784 5 5785
mp 107 8838 5787
mp 440 8839 1135
mp 209 1135 8840
= 7 622
imp 8842 89
all 8843
imp 8844 89
* 5261 17
s 8846
= 6600 8847
imp 8848 89
all 8849
imp 8850 89
imp 8845 8851
all 8852
imp 8853 89
all 8854
imp 8855 89
* 445 5
= 8857 6812
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
all 8862
= 118 117
imp 8864 89
all 8865
imp 8866 89
* 575 5
= 8868 6823
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 6581 8875
imp 6751 8876
imp 5259 8877
imp 1175 8878
imp 4811 5309
imp 305 8880
all 8881
* 746 5
s 6848
= 8883 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 440 8891
imp 5390 8892
imp 8882 8893
imp 5305 8894
all 8895
= 292 580
imp 8897 89
all 8898
imp 8899 89
= 59 751
imp 8901 89
all 8902
imp 8903 89
imp 424 8904
imp 305 8905
all 8906
* 779 5
* 4521 1
s 8909
= 8908 8910
imp 8911 89
all 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 440 8917
imp 436 8918
imp 8907 8919
imp 8900 8920
all 8921
all 8922
spec 461 117 1135
spec 8923 17 8924
spec 8896 17 8925
spec 8879 5 8926
mp 420 8927 1135
mp 432 8928 1135
spec 97 17 1135
mp 8867 8929 8930
mp 801 8931 1135
= 7 624
imp 8933 89
all 8934
imp 8935 89
* 6953 17
s 8937
= 6985 8938
imp 8939 89
all 8940
imp 8941 89
imp 8936 8942
all 8943
imp 8944 89
all 8945
imp 8946 89
= 7 834
imp 8948 89
all 8949
imp 8950 89
* 5534 1
* 5565 17
s 8953
= 8952 8954
imp 8955 89
all 8956
imp 8957 89
imp 8951 8958
all 8959
imp 8960 89
all 8961
imp 8962 89
* 132 8938
+ 8964 17
* 6953 8965
s 8966
= 6985 8967
imp 8968 89
all 8969
imp 8970 89
imp 8936 8971
all 8972
* 17 6812
+ 8974 1
spec 8961 8975 1135
* 779 1
= 8977 5
imp 8978 89
all 8979
imp 8980 89
s 7061
* 6649 8982
* 117 8982
+ 8984 5
* 5261 8985
s 8986
= 1 8967
* 6953 1
s 8989
* 132 8990
+ 8991 1
* 6953 8992
s 8993
* 6955 8990
= 8994 8995
* 5565 1
s 8997
* 5 8998
+ 8999 1
* 5565 9000
s 9001
* 5565 5
s 9003
* 9004 8998
= 9002 9005
all 9006
spec 472 5261 1135
spec 9007 117 9008
spec 8996 5 9009
refl 8987
law 9011
subst 8988 8987 8983 9010 9012
= 1 132
imp 9014 89
* 6955 8938
= 6985 9016
imp 9017 89
all 9018
imp 9019 89
* 5565 425
s 9021
= 8977 9022
imp 9023 89
all 9024
imp 9025 89
* 9022 5
= 8977 9027
imp 9028 89
all 9029
imp 9030 89
imp 9026 9031
= 6905 17
imp 9033 89
all 9034
imp 9035 89
= 6905 69
imp 9037 89
all 9038
imp 9039 89
imp 9036 9040
all 9041
* 198 573
s 9043
spec 325 9044 1135
spec 9042 6649 9045
spec 9032 8982 9046
= 7 425
imp 9048 89
all 9049
imp 9050 89
= 8952 9022
imp 9052 89
all 9053
imp 9054 89
imp 6982 9055
spec 9056 1 1135
spec 214 132 6535
spec 328 1 1135
spec 327 132 9059
mp 8936 9060 1135
mp 4668 9058 9061
mp 9015 9062 1135
mp 9051 9057 9063
mp 6989 9047 9064
mp 9020 1135 9065
intro 9066
* 5565 117
s 9068
* 9022 9069
= 8952 9070
imp 9071 89
all 9072
imp 9073 89
subst 2393 1 132 1135 2397
* 834 751
s 9076
* 9077 1
= 9078 5
imp 9079 89
all 9080
imp 9081 89
* 8982 6649
= 1 9016
* 6955 1
* 1 6955
= 9085 9086
spec 66 6649 1135
spec 9087 8982 9088
refl 8983
law 9090
subst 9084 8983 9083 9089 9091
* 4491 1
= 9093 8938
imp 9094 89
all 9095
imp 9096 89
= 9078 9069
imp 9098 89
all 9099
imp 9100 89
* 9069 5
= 9078 9102
imp 9103 89
all 9104
imp 9105 89
imp 9101 9106
* 1183 784
s 9108
* 9109 1
= 9110 17
imp 9111 89
all 9112
imp 9113 89
= 9110 69
imp 9115 89
all 9116
imp 9117 89
imp 9114 9118
all 9119
spec 325 4462 1135
spec 9120 8982 9121
spec 9107 6649 9122
* 4462 17
= 9124 8982
spec 9095 17 1135
mp 9125 9126 1135
intro 9127
mp 9097 9123 9128
subst 9082 9083 8983 9092 9129
subst 9074 132 1 9075 9130
mp 9020 1135 9131
intro 9132
mp 9015 9067 9133
intro 9134
dne 9135
subst 8981 8983 8987 9013 9136
intro 9137
gen 9138
mp 8973 8976 9139
intro 9140
mp 8963 1135 9141
intro 9142
gen 9143
mp 8860 1135 9144
intro 9145
dne 9146
mp 8947 1135 9147
intro 9148
gen 9149
mp 8863 8932 9150
intro 9151
dne 9152
mp 8856 1135 9153
intro 9154
gen 9155
mp 8774 8841 9156
intro 9157
dne 9158
intro 9159
intro 9160
gen 9161
mp 8789 8837 9162
mp 8777 8781 9163
intro 9164
intro 9165
gen 9166
gen 9167
mp 504 8770 9168
intro 9169
s 153
* 17 9171
+ 9172 5
* 117 9173
s 9174
= 9175 1
* 17 17
* 5 9177
* 1 9178
+ 2059 7851
+ 9179 9180
+ 51 9181
s 409
* 9183 9171
= 1 9184
= 9184 1
+ 51 7851
+ 51 2059
* 9187 9188
+ 51 7829
+ 51 2086
* 9190 9191
= 9192 1
+ 9179 7851
+ 9188 9194
* 5 7832
+ 9196 7829
+ 9191 9197
= 9198 1
+ 2059 9194
+ 51 9200
+ 2086 9197
+ 51 9202
= 9203 292
+ 9196 1
+ 2086 9205
+ 9196 2088
= 9206 9207
+ 7852 8
+ 7852 1
+ 5 9210
= 9209 9211
all 9212
spec 34 2059 1135
spec 9213 9179 9214
spec 9208 7851 9215
refl 9201
law 9217
subst 9204 9200 9181 9216 9218
+ 9191 1
+ 51 2088
= 9220 9221
+ 1998 1
= 9223 8675
all 9224
spec 23 51 1135
spec 9225 2059 9226
spec 9222 9194 9227
subst 9199 9201 9182 9219 9228
* 51 9188
* 7851 9188
+ 9230 9231
* 51 9191
* 7829 9191
+ 9233 9234
= 9235 1
+ 9188 9231
+ 9191 9234
= 9238 9220
= 9234 1
+ 7851 9179
+ 7829 1
+ 1 7829
= 9242 9243
spec 15 7851 1135
spec 9244 9179 9245
* 7851 2059
+ 8139 9247
* 7829 51
* 7829 2086
+ 9249 9250
= 9251 1
+ 7851 9247
+ 7829 9250
= 9254 9242
= 9250 1
* 1 9177
* 5 9257
* 5 7831
* 17 9259
= 9260 1
* 64 9177
spec 8148 9177 8149
* 59 9177
* 69 7831
* 1 7831
= 9265 9266
= 70 2059
spec 66 5 1135
spec 9268 1 9269
refl 9264
law 9271
subst 9267 59 64 9270 9272
= 1 9265
* 153 1
* 117 59
= 9275 9276
all 9277
spec 86 5 1135
spec 9278 1 9279
spec 84 9177 9280
subst 9274 9264 9258 9281 9272
subst 9261 9264 9262 9273 9282
subst 9261 9262 9179 9263 9283
* 17 2059
* 5 9285
* 117 2086
* 17 9287
= 9288 70
= 9287 1
* 2059 17
* 2086 1
* 5 314
= 9292 9293
spec 85 17 7707
spec 9294 17 9295
* 70 17
* 153 117
= 9298 2099
refl 9297
law 9300
subst 9299 70 2059 2102 9301
= 1 9298
spec 8078 1 8079
spec 9277 17 9304
subst 9303 9297 9285 9305 9301
subst 9290 9297 9291 9302 9306
subst 9290 9291 9257 9296 9307
refl 9286
law 9309
subst 9289 9285 9257 9308 9310
* 17 314
= 8166 9312
spec 9278 17 9279
spec 9313 2059 9314
subst 9256 9286 9258 9311 9315
subst 9256 9258 9179 9284 9316
refl 9253
law 9318
subst 9255 9247 9179 9317 9319
+ 1 9250
= 9251 9321
spec 53 7851 1135
refl 9248
law 9324
subst 9322 8139 7851 9323 9325
subst 9252 9253 9241 9320 9326
* 7829 292
+ 9249 8166
= 9328 9329
* 7854 8
* 7854 5
+ 9332 8074
= 9331 9333
all 9334
spec 74 7851 1135
spec 9335 51 9336
spec 9330 2059 9337
subst 9240 9248 9241 9327 9338
subst 9240 9241 9194 9246 9339
refl 9237
law 9341
subst 9239 9231 9194 9340 9342
+ 1 9234
= 9235 9344
= 9233 1
* 51 51
* 51 2059
+ 9347 9348
* 51 2086
+ 9347 9350
= 9351 1
+ 51 9348
+ 51 9350
= 9354 292
spec 56 2059 1135
refl 9353
law 9357
subst 9355 9348 2059 9356 9358
+ 1 9350
= 9351 9360
spec 56 51 1135
refl 9349
law 9363
subst 9361 9347 51 9362 9364
subst 9352 9353 9188 9359 9365
* 51 292
+ 9347 55
= 9367 9368
spec 8644 51 8645
spec 9369 2059 9370
subst 9346 9349 9188 9366 9371
refl 9232
law 9373
subst 9345 9230 9188 9372 9374
subst 9236 9237 9195 9343 9375
* 9190 1
+ 55 8166
= 9377 9378
spec 2135 7851 2136
spec 9379 9188 9380
subst 9193 9232 9195 9376 9381
subst 9193 9195 9182 9229 9382
* 9187 463
* 9190 9171
= 9385 9377
= 9171 1
+ 2059 51
+ 1 2086
= 2088 9389
spec 15 2059 1135
spec 9390 51 9391
s 2059
+ 2086 51
= 1 9394
= 9394 1
+ 2059 0
s 9397
+ 2086 0
s 9399
= 9400 198
add0 2059
law 9402
refl 9398
law 9404
subst 9401 9397 2059 9403 9405
addS 2059 0
law 9407
subst 9396 9398 9393 9406 9408
refl 9388
law 9410
subst 9395 9388 9393 9409 9411
= 9171 198
refl 463
law 9414
subst 9413 70 2059 2102 9415
subst 9387 9393 9388 9412 9416
subst 9387 9388 9188 9392 9417
refl 9384
law 9419
subst 9386 463 9188 9418 9420
* 1 9171
= 9184 9422
= 9183 1
+ 7851 51
spec 9244 51 9245
s 7851
+ 7829 51
= 1 9428
= 9428 1
+ 7851 0
s 9431
+ 7829 0
s 9433
= 9434 198
add0 7851
law 9436
refl 9432
law 9438
subst 9435 9431 7851 9437 9439
addS 7851 0
law 9441
subst 9430 9432 9427 9440 9442
refl 9425
law 9444
subst 9429 9425 9427 9443 9445
= 9183 198
spec 2100 5 2101
refl 468
law 9449
subst 9447 69 7851 9448 9450
subst 9424 9427 9425 9446 9451
subst 9424 9425 9187 9426 9452
refl 469
law 9454
subst 9423 468 9187 9453 9455
subst 9186 9384 9189 9421 9456
subst 9186 9189 9182 9383 9457
subst 9185 469 9182 9458 9455
+ 9181 51
+ 2086 7829
+ 9196 9461
+ 9462 51
= 9463 1
+ 51 9180
+ 9179 9465
+ 9196 292
+ 51 9205
= 9467 9468
* 17 7857
+ 9470 8
+ 9470 1
+ 5 9472
= 9471 9473
all 9474
spec 34 9179 1135
spec 9475 51 9476
spec 9469 9180 9477
+ 9180 51
+ 9179 9479
+ 9461 51
+ 9196 9481
= 9482 9205
= 9481 1
+ 2059 9187
+ 2086 292
= 9486 9221
spec 9213 51 9214
spec 9487 7851 9488
+ 2059 9425
+ 2086 9428
= 9491 2088
refl 9490
law 9493
subst 9492 9425 9187 9426 9494
+ 9461 1
+ 2086 9242
= 9496 9497
+ 7852 5
+ 9499 1
= 9500 9209
all 9501
spec 23 2059 1135
spec 9502 7851 9503
spec 9498 51 9504
subst 9484 9490 9485 9495 9505
subst 9484 9485 9465 9489 9506
refl 9480
law 9508
subst 9483 9479 9465 9507 9509
+ 9462 1
+ 9196 9496
= 9511 9512
+ 9470 5
+ 9514 1
= 9515 9471
all 9516
spec 23 9179 1135
spec 9517 9180 9518
spec 9513 51 9519
subst 9464 9480 9466 9510 9520
subst 9464 9466 9182 9478 9521
s 9181
= 1 9463
+ 9181 0
s 9525
+ 9462 0
s 9527
= 9528 198
add0 9181
law 9530
refl 9526
law 9532
subst 9529 9525 9181 9531 9533
addS 9181 0
law 9535
subst 9464 9526 9523 9534 9536
refl 9460
law 9538
subst 9524 9460 9523 9537 9539
= 9175 198
= 9174 1
* 1 7851
+ 9543 5
+ 1 9544
* 17 9545
* 5 7829
+ 9547 17
+ 5 9548
* 117 9549
= 9550 1
* 17 9544
+ 70 9552
* 117 9548
+ 153 9554
= 9555 1
+ 2059 9552
+ 2086 9554
= 9558 2088
= 9554 1
* 17 9543
+ 9561 69
* 117 9547
+ 9563 409
= 9564 1
+ 9179 69
+ 9196 409
= 9567 9205
refl 9566
law 9569
subst 9568 69 7851 9448 9570
+ 1 409
= 9564 9572
= 9563 1
* 17 7851
* 1 9575
* 5 8532
= 9577 59
= 8532 1
* 7851 17
spec 9313 17 9314
* 69 17
= 8538 2099
refl 9582
law 9584
subst 9583 69 7851 9448 9585
= 1 8538
* 409 1
* 117 70
= 9588 9589
spec 8078 5 8079
spec 9590 17 9591
subst 9587 9582 9575 9592 9585
subst 9579 9582 9580 9586 9593
subst 9579 9580 9178 9581 9594
refl 9576
law 9596
subst 9578 9575 9178 9595 9597
* 2059 7851
spec 9294 7851 9295
* 70 7851
* 153 7829
= 9602 7830
refl 9601
law 9604
subst 9603 70 2059 2102 9605
= 1 9602
spec 9277 7851 9304
subst 9607 9601 9561 9608 9605
subst 9574 9601 9599 9606 9609
subst 9574 9599 9576 9600 9610
subst 9574 9576 9179 9598 9611
refl 9562
law 9613
subst 9573 9561 9179 9612 9614
subst 9565 9566 9194 9571 9615
+ 9547 1
* 117 9617
+ 9563 314
= 9618 9619
spec 8047 9543 8048
spec 9620 5 9621
subst 9560 9562 9194 9616 9622
refl 9557
law 9624
subst 9559 9552 9194 9623 9625
+ 1 9554
= 9555 9627
refl 9553
law 9629
subst 9628 70 2059 2102 9630
subst 9556 9557 9200 9626 9631
spec 8047 1 8048
spec 7251 9544 9633
subst 9551 9553 9200 9632 9634
subst 9551 9200 9181 9216 9635
= 9174 314
= 9173 1
+ 9544 1
+ 9548 5
= 9640 1
+ 9543 13
+ 9547 8
+ 5 9617
= 9643 9644
* 17 7854
+ 9646 8
+ 9646 1
+ 5 9648
= 9647 9649
all 9650
spec 34 9543 1135
spec 9651 1 9652
spec 9645 5 9653
+ 9543 8
+ 9547 18
= 9656 9617
refl 9655
law 9658
subst 9657 8 13 7431 9659
+ 9548 1
+ 9547 25
= 9661 9662
+ 9646 5
+ 9664 1
= 9665 9647
all 9666
spec 23 9543 1135
spec 9667 5 9668
spec 9663 1 9669
subst 9641 9655 9642 9660 9670
subst 9641 9642 9545 9654 9671
= 9173 13
= 9172 1
* 5 9188
* 17 9191
= 9676 1
+ 5 9543
spec 2023 9543 2024
* 5 2059
+ 2210 9680
* 17 2086
+ 7238 9682
= 9683 1
+ 5 9680
+ 17 9682
= 9686 25
= 9682 1
* 64 17
spec 8148 17 8149
* 59 17
* 69 117
= 9692 2099
refl 9691
law 9694
subst 9693 59 64 9270 9695
= 1 9692
spec 84 17 9280
subst 9697 9691 9680 9698 9695
subst 9688 9691 9689 9696 9699
subst 9688 9689 9543 9690 9700
refl 9685
law 9702
subst 9687 9680 9543 9701 9703
+ 1 9682
= 9683 9705
refl 9681
law 9707
subst 9706 2210 5 7261 9708
subst 9684 9685 9678 9704 9709
spec 7268 2059 7269
subst 9677 9681 9678 9710 9711
subst 9677 9678 9544 9679 9712
= 9172 70
refl 464
law 9715
subst 9714 463 9188 9418 9716
subst 9674 9675 9544 9713 9717
refl 465
law 9719
subst 9673 464 9544 9718 9720
subst 9638 9639 9545 9672 9721
refl 466
law 9723
subst 9637 465 9545 9722 9724
subst 9542 9546 9181 9636 9725
refl 467
law 9727
subst 9541 466 9181 9726 9728
subst 9176 9523 9460 9540 9729
subst 9176 9460 9182 9522 9730
subst 9176 9182 469 9459 9731
gen 9732
gen 9733
gen 9734
mp 473 9170 9735
intro 9736
* 3829 5
* 4462 1
s 9739
= 9738 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
= 58 425
imp 9748 89
all 9749
spec 5258 198 1135
spec 296 1 1135
mp 296 9751 9752
= 118 132
imp 9754 89
all 9755
imp 9756 89
imp 696 191
imp 5113 9758
spec 8822 17 8823
spec 9759 117 9760
+ 198 5
= 9762 17
spec 482 5 1135
+ 6 17
= 9765 1
+ 51 13
+ 173 5
= 1 9768
= 9768 1
+ 2000 5
= 9771 1
+ 51 18
= 9773 292
refl 8675
law 9775
subst 9774 8 13 7431 9776
+ 2000 1
= 9778 1941
spec 9225 5 9226
spec 9779 1 9780
subst 9772 8675 9767 9777 9781
= 9768 13
refl 7
law 9784
subst 9783 6 1998 2044 9785
subst 9770 9223 9767 9782 9786
subst 9769 7 9767 9787 9785
+ 292 5
spec 9225 1 9226
spec 9224 5 9790
= 9765 42
= 6 1
+ 1 51
spec 15 1 1135
spec 14 51 9795
= 1 2022
= 2022 1
+ 1 0
s 9799
= 2030 198
add0 1
law 9802
refl 9800
law 9804
subst 9801 9799 1 9803 9805
addS 1 0
law 9807
subst 9798 9800 198 9806 9808
refl 9794
law 9810
subst 9797 9794 198 9809 9811
subst 9793 9794 292 9796 9812
refl 9762
law 9814
subst 9792 198 292 9813 9815
subst 9766 9789 9767 9791 9816
subst 9766 9767 7 9788 9817
subst 9766 7 17 1135 9818
mp 9763 9764 9819
intro 9820
mp 484 9761 9821
mp 9757 9822 1135
mp 6581 9753 9823
* 5412 5
s 9093
= 9825 9826
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
* 3829 1
* 3828 3828
* 3828 9835
s 9836
= 9834 9837
imp 9838 89
all 9839
= 292 3828
imp 9841 89
all 9842
imp 9843 89
spec 407 441 1135
= 292 629
imp 9846 89
all 9847
imp 9848 89
imp 305 9849
imp 6759 9850
spec 312 173 1135
spec 9851 425 9852
mp 6755 9853 6790
mp 5305 9854 1135
mp 9844 9845 9855
* 624 751
s 9857
* 9858 5
s 9078
= 9859 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
* 622 17
* 622 5411
* 9868 9869
+ 9870 5
* 5412 9871
= 9872 9826
imp 9873 89
all 9874
imp 9875 89
* 359 3828
* 1562 9877
+ 9878 1
spec 9865 9879 1135
* 3829 9879
* 4462 9878
s 9882
= 9881 9883
spec 9874 9878 1135
= 9872 1
* 3829 9878
+ 9887 9834
* 5412 9870
+ 9889 9825
= 9890 1
+ 9887 9837
* 5411 5411
* 5411 9893
s 9894
+ 9889 9895
= 9896 1
* 574 9878
s 9898
+ 9887 9899
* 4400 9870
s 9901
+ 9889 9902
= 9903 1
+ 3829 574
* 9905 9878
s 9906
+ 5412 4400
* 9908 9870
s 9909
* 1 9870
s 9911
= 9910 9912
= 1 4491
= 4491 1
+ 359 173
* 9916 573
s 9917
+ 622 359
* 9919 580
s 9920
= 9921 1
+ 3828 574
s 9923
= 1 9908
+ 5412 1
+ 5411 1
s 9927
= 9926 9928
spec 11 3828 1135
spec 9929 574 9930
refl 9905
law 9932
subst 9925 9905 9924 9931 9933
= 9921 198
* 9919 1
+ 632 364
= 9936 9937
+ 624 5
* 9939 1
+ 2524 59
= 9940 9941
all 9942
spec 80 359 1135
spec 9943 173 9944
spec 9938 573 9945
refl 9918
law 9947
subst 9935 9917 9923 9946 9948
subst 9922 9924 9905 9934 9949
* 1 580
s 9951
= 4491 9952
+ 359 17
s 9954
= 1 9919
addS 359 17
law 9957
refl 9916
law 9959
subst 9956 9916 9955 9958 9960
= 624 198
+ 622 117
= 1 9963
refl 9954
law 9965
subst 9964 9954 132 1135 9966
refl 622
law 9968
subst 9962 132 9954 9967 9969
subst 7400 9955 9916 9961 9970
refl 4462
law 9972
subst 9953 622 9916 9971 9973
subst 9915 9918 9905 9950 9974
subst 9914 4462 9905 9975 9973
refl 9907
law 9977
subst 9913 9905 4462 9976 9978
+ 9887 9898
s 9980
+ 9889 9901
s 9982
= 9983 198
= 1 9909
* 9908 1
* 5412 1
* 4400 1
+ 9987 9988
= 9986 9989
+ 9858 5
* 9991 1
* 9858 1
+ 9993 59
= 9992 9994
all 9995
spec 80 3829 1135
spec 9996 574 9997
spec 9990 9878 9998
refl 9906
law 10000
subst 9985 9906 9980 9999 10001
refl 9981
law 10003
subst 9984 9980 9906 10002 10004
addS 9887 9898
law 10006
subst 9904 9981 9907 10005 10007
subst 9904 9907 9883 9979 10008
+ 9889 198
= 9896 10010
= 1 9901
= 9901 1
* 173 1562
* 573 9877
* 10014 10015
* 580 9869
* 1 10017
= 10018 9894
* 359 9868
= 1 10020
= 10020 1
* 359 257
* 622 3579
= 10024 632
refl 10023
law 10026
subst 10025 257 573 1135 10027
+ 9547 2086
+ 7851 10029
+ 5 10030
= 1 10024
= 10024 1
+ 5 7851
* 1938 10034
* 2144 7834
= 10036 1
+ 10034 10029
+ 7834 1
+ 17 9242
= 10039 10040
spec 1966 7851 1967
spec 10041 10029 10042
* 51 10034
* 117 10034
+ 10044 10045
* 51 7834
* 132 7834
+ 10047 10048
= 10049 1
+ 10034 10045
+ 7834 10048
= 10052 10039
= 10048 1
+ 2086 9547
+ 1 7852
= 9210 10056
spec 15 2086 1135
spec 10057 9547 10058
* 117 7851
+ 153 10060
* 132 7829
+ 151 10062
= 10063 1
+ 2086 10060
+ 7852 10062
= 10066 9210
= 10062 1
* 5 409
* 17 7823
= 10070 70
refl 10069
law 10072
subst 10071 409 7829 8238 10073
* 2086 17
* 7852 1
* 17 1137
= 10076 10077
spec 9278 117 9279
spec 10078 17 10079
* 153 17
* 151 117
= 10082 2099
refl 10081
law 10084
subst 10083 153 2086 8573 10085
= 1 10082
* 151 1
* 132 70
= 10088 10089
spec 8548 5 8549
spec 10090 17 10091
subst 10087 10081 10060 10092 10085
subst 10068 10081 10075 10086 10093
subst 10068 10075 10069 10080 10094
subst 10068 10069 9547 10074 10095
refl 10065
law 10097
subst 10067 10060 9547 10096 10098
+ 1 10062
= 10063 10100
refl 10061
law 10102
subst 10101 153 2086 8573 10103
subst 10064 10065 10055 10099 10104
* 132 25
+ 151 1137
= 10106 10107
* 425 8
+ 2082 1146
= 10109 10110
all 10111
spec 74 117 1135
spec 10112 5 10113
spec 10108 7851 10114
subst 10054 10061 10055 10105 10115
subst 10054 10055 10029 10059 10116
refl 10051
law 10118
subst 10053 10045 10029 10117 10119
+ 1 10048
= 10049 10121
= 10047 1
* 51 7851
+ 223 10124
+ 2657 8619
= 10126 1
+ 5 10124
+ 17 8619
= 10129 25
spec 56 7851 1135
refl 10128
law 10132
subst 10130 10124 7851 10131 10133
+ 1 8619
= 10126 10135
refl 10125
law 10137
subst 10136 223 5 8633 10138
subst 10127 10128 10034 10134 10139
spec 8640 7851 8646
subst 10123 10125 10034 10140 10141
refl 10046
law 10143
subst 10122 10044 10034 10142 10144
subst 10050 10051 10038 10120 10145
spec 8741 10034 8742
subst 10037 10046 10038 10146 10147
subst 10037 10038 10031 10043 10148
* 1938 257
* 2144 3579
= 10151 8739
= 3579 1
* 2000 5
* 1938 17
= 10155 1
+ 223 69
+ 2657 409
= 10158 1
+ 5 69
+ 17 409
= 10161 25
refl 10160
law 10163
subst 10162 69 7851 9448 10164
= 10158 9572
refl 10157
law 10167
subst 10166 223 5 8633 10168
subst 10159 10160 10034 10165 10169
= 8720 8723
spec 2135 17 2136
spec 10171 5 10172
subst 10156 10157 10034 10170 10173
= 3579 2059
= 359 1
spec 4928 51 4929
= 1 1950
= 1950 1
= 8197 198
refl 2031
law 10181
subst 10180 1752 17 1754 10182
addS 17 0
law 10184
subst 10179 2031 173 10183 10185
refl 2026
law 10187
subst 10178 2026 173 10186 10188
subst 10176 2026 2000 10177 10189
refl 257
law 10191
subst 10175 173 2000 10190 10192
subst 10153 10154 10034 10174 10193
refl 10150
law 10195
subst 10152 257 10034 10194 10196
* 1 3579
= 10024 10198
subst 10199 359 1938 8210 10027
subst 10033 10150 10035 10197 10200
subst 10033 10035 10031 10149 10201
subst 10032 10023 10031 10202 10027
+ 5 2086
* 2000 10204
+ 17 7852
* 1938 10206
= 10207 1
+ 7851 9547
+ 10204 10209
+ 7829 9646
+ 10206 10211
= 10212 1
+ 2086 10209
+ 5 10214
+ 7852 10211
+ 17 10216
= 10217 25
= 10216 1
+ 7851 10055
+ 7852 9646
+ 7829 10221
= 10222 9242
refl 10220
law 10224
subst 10223 10055 10029 10059 10225
+ 7852 9242
+ 7829 9210
= 10227 10228
+ 7961 8
+ 7961 1
+ 5 10231
= 10230 10232
all 10233
spec 34 2086 1135
spec 10234 7851 10235
spec 10229 9547 10236
subst 10219 10220 10030 10226 10237
refl 10215
law 10239
subst 10218 10214 10030 10238 10240
+ 10206 1
+ 17 9210
= 10242 10243
spec 1966 2086 1967
spec 10244 10209 10245
subst 10213 10215 10031 10241 10246
* 51 10204
* 17 10204
+ 10248 10249
* 51 10206
* 117 10206
+ 10251 10252
= 10253 1
+ 10204 10249
+ 10206 10252
= 10256 10242
= 10252 1
+ 69 9682
* 117 7852
+ 409 10260
= 10261 1
+ 7851 9682
+ 7829 10260
= 10264 9242
= 10260 1
* 7851 117
spec 9313 117 9314
* 409 132
= 10269 2060
refl 9692
law 10271
subst 10270 69 7851 9448 10272
= 1 10269
spec 9590 117 9591
subst 10274 9692 9682 10275 10272
subst 10266 9692 10267 10273 10276
subst 10266 10267 9547 10268 10277
refl 10263
law 10279
subst 10265 9682 9547 10278 10280
+ 1 10260
= 10261 10282
refl 10259
law 10284
subst 10283 69 7851 9448 10285
subst 10262 10263 10209 10281 10286
* 117 25
+ 409 314
= 10288 10289
spec 8047 5 8048
spec 10290 2086 10291
subst 10258 10259 10209 10287 10292
refl 10255
law 10294
subst 10257 10249 10209 10293 10295
+ 1 10252
= 10253 10297
= 10251 1
+ 223 9350
* 51 7852
+ 2657 10301
= 10302 1
+ 5 9350
+ 17 10301
= 10305 25
spec 56 2086 1135
refl 10304
law 10308
subst 10306 9350 2086 10307 10309
+ 1 10301
= 10302 10311
refl 10300
law 10313
subst 10312 223 5 8633 10314
subst 10303 10304 10204 10310 10315
spec 8640 2086 8646
subst 10299 10300 10204 10316 10317
refl 10250
law 10319
subst 10298 10248 10204 10318 10320
subst 10254 10255 10210 10296 10321
spec 10171 10204 10172
subst 10208 10250 10210 10322 10323
subst 10208 10210 10031 10247 10324
* 2000 1562
* 1938 9868
= 10327 8720
= 9868 1
* 1938 5
* 2144 17
= 10331 1
+ 223 153
+ 2657 151
= 10334 1
+ 5 153
+ 17 151
= 10337 25
refl 10336
law 10339
subst 10338 153 2086 8573 10340
+ 1 151
= 10334 10342
refl 10333
law 10344
subst 10343 223 5 8633 10345
subst 10335 10336 10204 10341 10346
spec 8741 5 8742
subst 10332 10333 10204 10347 10348
= 9868 2059
refl 1562
law 10351
subst 10350 359 1938 8210 10352
subst 10329 10330 10204 10349 10353
refl 10326
law 10355
subst 10328 1562 10204 10354 10356
* 1 9868
= 10020 10358
refl 10014
law 10360
subst 10359 173 2000 10190 10361
subst 10022 10326 10205 10357 10362
subst 10022 10205 10031 10325 10363
subst 10022 10031 10023 10203 10364
subst 10022 10023 3828 10028 10365
subst 10021 10014 3828 10366 10361
* 5411 1
= 10368 9894
= 1 10017
= 10017 1
* 573 359
* 10372 3828
* 580 622
* 10374 5411
* 1 5411
= 10375 10376
* 580 1
= 10378 9951
spec 66 573 1135
spec 10379 359 10380
refl 10373
law 10382
subst 10377 10372 3828 10381 10383
= 1 10375
* 10374 1
* 580 632
= 10386 10387
* 751 5
* 10389 1
* 751 59
= 10390 10391
all 10392
spec 86 573 1135
spec 10393 359 10394
spec 10388 3828 10395
subst 10385 10373 10015 10396 10383
subst 10371 10373 9835 10384 10397
refl 10015
law 10399
subst 10370 10015 9835 10398 10400
refl 9836
law 10402
subst 10369 9835 10015 10401 10403
subst 10019 3828 10014 10367 10404
* 9868 1
* 4400 10406
* 10020 10378
= 10407 10408
* 4446 59
* 751 1
* 629 10411
= 10410 10412
all 10413
* 2538 59
* 924 70
= 10415 10416
all 10417
all 10418
spec 415 173 1135
spec 10419 573 10420
spec 10414 1562 10421
spec 10409 9877 10422
subst 10013 10016 9836 10405 10423
refl 9898
law 10425
subst 10012 9898 9836 10424 10426
refl 9892
law 10428
subst 10011 9836 9898 10427 10429
subst 9897 9900 9883 10009 10430
+ 9889 1
= 9890 10432
refl 9888
law 10434
subst 10433 9834 9837 1135 10435
subst 9891 9892 9883 10431 10436
+ 9870 1
* 5412 10438
+ 9889 9987
= 10439 10440
* 9858 8
+ 9859 9993
= 10442 10443
all 10444
spec 74 3829 1135
spec 10445 9878 10446
spec 10441 1 10447
subst 9886 9888 9883 10437 10448
mp 9884 9885 10449
intro 10450
mp 9876 9880 10451
intro 10452
mp 9867 1135 10453
intro 10454
gen 10455
mp 9840 9856 10456
intro 10457
dne 10458
mp 9833 1135 10459
intro 10460
gen 10461
mp 9750 9824 10462
intro 10463
dne 10464
mp 9747 1135 10465
intro 10466
gen 10467
mp 439 1135 10468
intro 10469
dne 10470
intro 10471
intro 10472
intro 10473
intro 10474
gen 10475
gen 10476
gen 10477
gen 10478
mp 462 9737 10479
intro 10480
* 7823 69
= 10482 1
* 117 83
* 117 69
* 132 10485
= 10486 1
* 117 8147
* 151 153
= 1 10489
spec 10090 70 10091
refl 411
law 10492
subst 10490 411 10488 10491 10493
= 10486 1137
= 10485 1
* 17 153
= 1 10497
= 10497 1
= 10497 70
refl 8147
law 10501
subst 10500 70 2059 2102 10502
subst 10499 9680 9543 9701 10503
subst 10498 8147 9543 10504 10502
* 17 64
= 10060 1
* 1 69
= 10069 59
refl 10508
law 10510
subst 10509 69 7851 9448 10511
* 2059 5
spec 9294 5 9295
* 70 5
= 10081 2059
refl 10515
law 10517
subst 10516 70 2059 2102 10518
= 1 10081
spec 9277 5 9304
subst 10520 10515 10506 10521 10518
subst 10507 10515 10513 10519 10522
subst 10507 10513 10508 10514 10523
subst 10507 10508 9543 10512 10524
= 10485 314
refl 83
law 10527
subst 10526 59 64 9270 10528
subst 10496 10506 9543 10525 10529
subst 10496 9543 8147 10505 10530
refl 10484
law 10532
subst 10495 83 8147 10531 10533
subst 10487 10488 411 10494 10534
spec 8547 59 8550
subst 10483 10484 411 10535 10536
gen 10537
gen 10538
gen 10539
gen 10540
mp 416 10481 10541
intro 10542
spec 398 1 1135
mp 305 10544 1135
* 17 9177
s 10546
= 951 10547
imp 10548 89
all 10549
imp 10550 89
s 59
* 6 10552
= 10553 402
spec 10549 10552 1135
s 64
* 198 10556
* 1 1
* 1 10558
s 10559
= 10557 10560
subst 2052 5 198 1135 2054
* 6 5
s 10563
* 4077 10564
= 10565 1
+ 10558 10559
+ 10558 10567
+ 10558 10568
+ 1 10569
+ 1 10570
+ 1 10571
+ 51 10572
+ 51 10573
* 198 198
* 198 10575
s 10576
* 6 6
* 6 10578
s 10579
= 1 10580
= 10580 1
+ 10573 51
+ 400 401
+ 400 10584
+ 400 10585
+ 5 10586
+ 5 10587
+ 5 10588
+ 51 10589
+ 10590 51
= 10591 1
+ 10572 51
+ 51 10593
+ 10589 51
+ 51 10595
= 10596 292
= 10595 1
+ 51 10571
+ 1 10599
spec 8676 10571 8678
+ 10571 51
+ 1 10602
+ 10588 51
+ 5 10604
= 10605 8
= 10604 1
+ 51 10570
+ 1 10608
spec 8676 10570 8678
+ 10570 51
+ 1 10611
+ 10587 51
+ 5 10613
= 10614 8
= 10613 1
+ 51 10569
+ 1 10617
spec 8676 10569 8678
+ 10569 51
+ 1 10620
+ 10586 51
+ 5 10622
= 10623 8
= 10622 1
+ 51 10568
+ 10558 10626
+ 400 292
+ 400 1
+ 51 10629
= 10628 10630
+ 9177 8
+ 9177 1
+ 5 10633
= 10632 10634
all 10635
spec 34 10558 1135
spec 10636 51 10637
spec 10631 10568 10638
+ 10568 51
+ 10558 10640
+ 10585 51
+ 400 10642
= 10643 10629
= 10642 1
+ 51 10567
+ 10558 10646
spec 10631 10567 10638
+ 10567 51
+ 10558 10649
+ 10584 51
+ 400 10651
= 10652 10629
= 10651 1
+ 51 10559
+ 10558 10655
spec 10631 10559 10638
+ 10559 51
+ 10558 10658
+ 401 51
+ 400 10660
= 10661 10629
+ 401 1
+ 1 401
= 10663 10664
spec 15 10559 1135
spec 10665 51 10666
refl 10659
law 10668
subst 10662 10658 10655 10667 10669
+ 10584 1
+ 400 10663
= 10671 10672
+ 9177 5
+ 10674 1
= 10675 10632
all 10676
spec 23 10558 1135
spec 10677 10559 10678
spec 10673 51 10679
subst 10654 10659 10656 10670 10680
subst 10654 10656 10646 10657 10681
refl 10650
law 10683
subst 10653 10649 10646 10682 10684
+ 10585 1
+ 400 10671
= 10686 10687
spec 10677 10567 10678
spec 10688 51 10689
subst 10645 10650 10647 10685 10690
subst 10645 10647 10626 10648 10691
refl 10641
law 10693
subst 10644 10640 10626 10692 10694
+ 10586 1
+ 400 10686
= 10696 10697
spec 10677 10568 10678
spec 10698 51 10699
subst 10625 10641 10627 10695 10700
subst 10625 10627 10617 10639 10701
refl 10621
law 10703
subst 10624 10620 10617 10702 10704
+ 10587 1
+ 5 10696
= 10706 10707
spec 22 10569 7185
spec 10708 51 10709
subst 10616 10621 10618 10705 10710
subst 10616 10618 10608 10619 10711
refl 10612
law 10713
subst 10615 10611 10608 10712 10714
+ 10588 1
+ 5 10706
= 10716 10717
spec 22 10570 7185
spec 10718 51 10719
subst 10607 10612 10609 10715 10720
subst 10607 10609 10599 10610 10721
refl 10603
law 10723
subst 10606 10602 10599 10722 10724
+ 10589 1
+ 5 10716
= 10726 10727
spec 22 10571 7185
spec 10728 51 10729
subst 10598 10603 10600 10725 10730
subst 10598 10600 10573 10601 10731
refl 10594
law 10733
subst 10597 10593 10573 10732 10734
+ 10590 1
+ 51 10726
= 10736 10737
spec 9225 10572 9226
spec 10738 51 10739
subst 10592 10594 10574 10735 10740
s 10573
= 1 10591
+ 10573 0
s 10744
+ 10590 0
s 10746
= 10747 198
add0 10573
law 10749
refl 10745
law 10751
subst 10748 10744 10573 10750 10752
addS 10573 0
law 10754
subst 10592 10745 10742 10753 10755
refl 10583
law 10757
subst 10743 10583 10742 10756 10758
= 10580 198
= 10579 1
+ 1 10558
+ 1 10762
+ 51 10763
* 292 10764
+ 5 400
+ 5 10766
+ 51 10767
* 1998 10768
= 10769 1
+ 1 10568
+ 10764 10771
+ 5 10585
+ 10768 10773
= 10774 1
+ 10763 10771
+ 51 10776
+ 10767 10773
+ 51 10778
= 10779 292
= 10778 1
+ 10762 10771
+ 1 10782
+ 10766 10773
+ 5 10784
= 10785 8
= 10784 1
+ 10558 10771
+ 1 10788
+ 400 10773
+ 5 10790
= 10791 8
+ 400 8
+ 5 10629
= 10793 10794
spec 10636 1 10637
spec 10795 10568 10796
refl 10789
law 10798
subst 10792 10788 10570 10797 10799
+ 10766 1
= 10801 10794
spec 22 10558 7185
spec 10802 10771 10803
subst 10787 10789 10571 10800 10804
refl 10783
law 10806
subst 10786 10782 10571 10805 10807
+ 10767 1
+ 5 10801
= 10809 10810
spec 22 10762 7185
spec 10811 10771 10812
subst 10781 10783 10572 10808 10813
refl 10777
law 10815
subst 10780 10776 10572 10814 10816
+ 10768 1
+ 51 10809
= 10818 10819
spec 9225 10763 9226
spec 10820 10771 10821
subst 10775 10777 10573 10817 10822
* 51 10764
* 1 10764
+ 10824 10825
* 51 10768
* 5 10768
+ 10827 10828
= 10829 1
+ 10764 10825
+ 10768 10828
= 10832 10818
= 10828 1
* 1 10763
+ 52 10835
* 5 10767
+ 2210 10837
= 10838 1
+ 1 10835
+ 5 10837
= 10841 8
= 10837 1
* 1 10762
+ 10558 10844
* 5 10766
+ 400 10846
= 10847 10629
* 5 8
+ 400 59
= 10849 10850
spec 73 1 2220
spec 10851 10558 10852
refl 10845
law 10854
subst 10848 10844 10567 10853 10855
spec 10851 10762 10852
subst 10843 10845 10568 10856 10857
refl 10840
law 10859
subst 10842 10835 10568 10858 10860
+ 1 10837
= 10838 10862
refl 10836
law 10864
subst 10863 52 1 2228 10865
subst 10839 10840 10771 10861 10866
spec 2235 10763 2236
subst 10834 10836 10771 10867 10868
refl 10831
law 10870
subst 10833 10825 10771 10869 10871
+ 1 10828
= 10829 10873
= 10827 1
* 51 10763
+ 9347 10876
* 51 10767
+ 9347 10878
= 10879 1
+ 51 10876
+ 51 10878
= 10882 292
= 10878 1
* 51 10762
+ 55 10885
* 51 10766
+ 223 10887
= 10888 1
+ 1 10885
+ 5 10887
= 10891 8
= 10887 1
* 51 10558
+ 55 10894
* 51 400
+ 223 10896
= 10897 1
+ 1 10894
+ 5 10896
= 10900 8
spec 56 10558 1135
refl 10899
law 10903
subst 10901 10894 10558 10902 10904
+ 1 10896
= 10897 10906
refl 10895
law 10908
subst 10907 55 1 2124 10909
subst 10898 10899 10762 10905 10910
spec 8644 1 8645
spec 8643 10558 10912
subst 10893 10895 10762 10911 10913
refl 10890
law 10915
subst 10892 10885 10762 10914 10916
+ 1 10887
= 10888 10918
refl 10886
law 10920
subst 10919 55 1 2124 10921
subst 10889 10890 10763 10917 10922
spec 8643 10762 10912
subst 10884 10886 10763 10923 10924
refl 10881
law 10926
subst 10883 10876 10763 10925 10927
+ 1 10878
= 10879 10929
refl 10877
law 10931
subst 10930 9347 51 9362 10932
subst 10880 10881 10764 10928 10933
spec 9369 10763 9370
subst 10875 10877 10764 10934 10935
refl 10826
law 10937
subst 10874 10824 10764 10936 10938
subst 10830 10831 10772 10872 10939
spec 2135 1 2136
spec 2134 10764 10941
subst 10770 10826 10772 10940 10942
subst 10770 10772 10573 10823 10943
* 292 10575
* 1998 10578
= 10946 2132
= 10578 1
* 292 292
* 1998 1998
= 10950 1
+ 292 10762
spec 9224 10762 9790
* 1 292
+ 9367 10954
* 51 1998
* 5 1998
+ 10956 10957
= 10958 1
+ 292 10954
+ 1998 10957
= 10961 9223
= 10957 1
+ 52 10558
+ 2210 400
+ 1 400
= 10965 10966
refl 10964
law 10968
subst 10967 52 1 2228 10969
spec 2235 1 2236
subst 10963 10964 10762 10970 10971
refl 10960
law 10973
subst 10962 10954 10762 10972 10974
+ 1 10957
= 10958 10976
= 10956 1
+ 9347 223
= 10979 1
+ 51 55
+ 51 223
= 10982 292
refl 10981
law 10984
subst 10983 55 1 2124 10985
+ 1 223
= 10979 10987
refl 9368
law 10989
subst 10988 9347 51 9362 10990
subst 10980 10981 292 10986 10991
spec 9369 1 9370
subst 10978 9368 292 10992 10993
refl 10955
law 10995
subst 10977 9367 292 10994 10996
subst 10959 10960 10952 10975 10997
spec 2134 292 10941
subst 10951 10955 10952 10998 10999
subst 10951 10952 10764 10953 11000
* 292 198
* 1998 6
= 11003 2132
refl 11002
law 11005
subst 11004 198 292 9813 11006
* 1 6
= 10578 11008
refl 10575
law 11010
subst 11009 198 292 9813 11011
subst 10948 11002 10949 11007 11012
subst 10948 10949 10764 11001 11013
refl 10945
law 11015
subst 10947 10575 10764 11014 11016
* 1 10578
= 10579 11018
refl 10576
law 11020
subst 11019 198 292 9813 11021
subst 10761 10945 10765 11017 11022
subst 10761 10765 10573 10944 11023
refl 10577
law 11025
subst 10760 10576 10573 11024 11026
subst 10582 10742 10583 10759 11027
subst 10582 10583 10574 10741 11028
subst 10581 10577 10574 11029 11026
+ 51 292
+ 51 10762
* 11031 11032
+ 51 1998
+ 51 10766
* 11034 11035
= 11036 1
+ 1 10771
+ 51 11038
+ 11032 11039
+ 5 10773
+ 51 11041
+ 11035 11042
= 11043 1
+ 10762 11039
+ 51 11045
+ 10766 11042
+ 51 11047
= 11048 292
= 11047 1
+ 10558 11039
+ 1 11051
+ 400 11042
+ 5 11053
= 11054 8
= 11053 1
+ 10558 11038
+ 51 11057
+ 400 11041
+ 51 11059
= 11060 292
= 11059 1
spec 10795 10771 10796
subst 11062 10789 10571 10800 11063
refl 11058
law 11065
subst 11061 11057 10571 11064 11066
spec 10631 11038 10638
subst 11056 11058 10599 11067 11068
refl 11052
law 11070
subst 11055 11051 10599 11069 11071
spec 10802 11039 10803
subst 11050 11052 10600 11072 11073
subst 11050 10600 10573 10601 11074
refl 11046
law 11076
subst 11049 11045 10573 11075 11077
+ 11035 1
+ 51 10801
= 11079 11080
spec 9225 10762 9226
spec 11081 11039 11082
subst 11044 11046 10574 11078 11083
* 51 11032
* 292 11032
+ 11085 11086
* 51 11035
* 1998 11035
+ 11088 11089
= 11090 1
+ 11032 11086
+ 11035 11089
= 11093 11079
= 11089 1
+ 1 10567
+ 11032 11096
+ 5 10584
+ 11035 11098
= 11099 1
+ 10762 11096
+ 51 11101
+ 10766 11098
+ 51 11103
= 11104 292
= 11103 1
+ 10558 11096
+ 1 11107
+ 400 11098
+ 5 11109
= 11110 8
spec 10795 10567 10796
refl 11108
law 11113
subst 11111 11107 10771 11112 11114
spec 10802 11096 10803
subst 11106 11108 11038 11115 11116
refl 11102
law 11118
subst 11105 11101 11038 11117 11119
spec 11081 11096 11082
subst 11100 11102 11039 11120 11121
* 1 11032
+ 11085 11123
* 5 11035
+ 11088 11125
= 11126 1
+ 11032 11123
+ 11035 11125
= 11129 11079
= 11125 1
+ 52 10844
+ 2210 10846
= 11133 1
+ 1 10844
+ 5 10846
= 11136 8
refl 11135
law 11138
subst 11137 10844 10567 10853 11139
+ 1 10846
= 11133 11141
refl 11132
law 11143
subst 11142 52 1 2228 11144
subst 11134 11135 11096 11140 11145
spec 2235 10762 2236
subst 11131 11132 11096 11146 11147
refl 11128
law 11149
subst 11130 11123 11096 11148 11150
+ 1 11125
= 11126 11152
= 11088 1
+ 9347 10885
+ 9347 10887
= 11156 1
+ 51 10885
+ 51 10887
= 11159 292
refl 11158
law 11161
subst 11160 10885 10762 10914 11162
= 11156 10918
refl 11155
law 11165
subst 11164 9347 51 9362 11166
subst 11157 11158 11032 11163 11167
spec 9369 10762 9370
subst 11154 11155 11032 11168 11169
refl 11124
law 11171
subst 11153 11085 11032 11170 11172
subst 11127 11128 11097 11151 11173
spec 2134 11032 10941
subst 11095 11124 11097 11174 11175
subst 11095 11097 11039 11122 11176
refl 11092
law 11178
subst 11094 11086 11039 11177 11179
+ 1 11089
= 11090 11181
refl 11087
law 11183
subst 11182 11085 11032 11170 11184
subst 11091 11092 11040 11180 11185
* 11034 1
+ 55 2132
= 11187 11188
spec 2135 292 2136
spec 11189 11032 11190
subst 11037 11087 11040 11186 11191
subst 11037 11040 10574 11084 11192
* 198 1
s 11194
* 11031 11195
* 11034 10564
= 11197 11187
= 10564 1
+ 10762 51
+ 10766 51
= 11201 1
+ 51 10558
+ 1 11203
spec 8676 10558 8678
+ 10558 51
+ 1 11206
+ 400 51
+ 5 11208
= 11209 8
= 10629 10966
spec 15 10558 1135
spec 11211 51 11212
refl 11207
law 11214
subst 11210 11206 11203 11213 11215
spec 10802 51 10803
subst 11202 11207 11204 11216 11217
subst 11202 11204 11032 11205 11218
s 10762
= 1 11201
+ 10762 0
s 11222
+ 10766 0
s 11224
= 11225 198
add0 10762
law 11227
refl 11223
law 11229
subst 11226 11222 10762 11228 11230
addS 10762 0
law 11232
subst 11202 11223 11220 11231 11233
refl 11200
law 11235
subst 11221 11200 11220 11234 11236
= 10564 198
= 10563 1
* 292 1
* 1998 5
= 11241 1
+ 55 10558
+ 223 400
= 11244 10966
refl 11243
law 11246
subst 11245 55 1 2124 11247
spec 2134 1 10941
subst 11242 11243 10762 11248 11249
= 10563 64
refl 11194
law 11252
subst 11251 198 292 9813 11253
subst 11239 11240 10762 11250 11254
refl 11195
law 11256
subst 11238 11194 10762 11255 11257
subst 11199 11220 11200 11237 11258
subst 11199 11200 11032 11219 11259
refl 11196
law 11261
subst 11198 11195 11032 11260 11262
* 1 10564
= 10565 11264
s 198
= 4077 1
+ 292 51
+ 1998 51
= 11269 1
+ 51 9794
+ 51 2022
= 11272 292
refl 11271
law 11274
subst 11273 9794 292 9796 11275
spec 9224 51 9790
subst 11270 11271 11031 11276 11277
s 292
= 1 11269
+ 292 0
s 11281
+ 1998 0
s 11283
= 11284 198
add0 292
law 11286
refl 11282
law 11288
subst 11285 11281 292 11287 11289
addS 292 0
law 11291
subst 11270 11282 11279 11290 11292
refl 11268
law 11294
subst 11280 11268 11279 11293 11295
= 4077 198
refl 11266
law 11298
subst 11297 198 292 9813 11299
subst 11267 11279 11268 11296 11300
subst 11267 11268 11031 11278 11301
* 11266 11195
refl 11303
law 11304
subst 11265 11266 11031 11302 11305
subst 10566 11196 11033 11263 11306
subst 10566 11033 10574 11193 11307
subst 10566 10574 10577 11030 11308
subst 10561 198 5 10562 11309
mp 10554 10555 11310
intro 11311
mp 10551 1135 11312
intro 11313
gen 11314
mp 201 10545 11315
intro 11316
dne 11317
intro 11318
gen 11319
mp 408 10543 11320
intro 11321
spec 203 1 1135
= 0 1
imp 11324 89
imp 305 11325
spec 194 0 1135
spec 11326 1 11327
mp 305 11328 1135
subst 2393 1 0 1135 2397
mp 11324 11329 11330
intro 11331
mp 197 11323 11332
intro 11333
gen 11334
mp 399 11322 11335
intro 11336
imp 386 89
all 11338
= 5805 17
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 677 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
* 198 5
spec 376 11350 1135
spec 11349 17 11351
imp 685 89
all 11353
imp 11354 89
spec 11353 1 1135
imp 5812 685
* 442 1
+ 11358 5
= 11359 573
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 3544 11364
imp 11365 89
imp 11366 3553
all 11367
= 379 580
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 247 11373
imp 11374 89
= 580 249
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 247 11380
imp 11381 89
imp 11375 11382
all 11383
all 11384
spec 390 117 1135
spec 11385 17 11386
spec 11368 5 11387
spec 11357 1 11388
mp 386 11389 1135
mp 256 11356 11390
intro 11391
mp 11355 1135 11392
intro 11393
gen 11394
mp 11339 11352 11395
intro 11396
dne 11397
gen 11398
gen 11399
gen 11400
mp 397 11337 11401
intro 11402
mp 385 1135 5951
intro 11404
dne 11405
mp 247 1135 11406
mp 383 1135 1135
intro 11408
intro 11409
mp 385 1135 11410
intro 11411
dne 11412
spec 525 1 1135
= 425 1
= 1 5964
subst 11416 379 132 1135 5975
subst 11415 379 249 5976 11417
mp 250 11414 11418
intro 11419
mp 527 1135 11420
intro 11421
gen 11422
mp 382 11413 11423
intro 11424
dne 11425
mp 253 11407 11426
intro 11427
intro 11428
gen 11429
gen 11430
gen 11431
gen 11432
mp 391 11403 11433
intro 11434
= 365 173
imp 11436 89
all 11437
imp 11438 89
imp 11439 89
imp 363 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 375 11445
all 11446
= 7 173
imp 11448 89
all 11449
imp 11450 89
+ 951 5
= 11452 0
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11451 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
ind 375
+ 58 0
= 11464 0
imp 11465 89
all 11466
imp 11467 89
imp 11468 89
imp 296 11469
imp 11470 89
spec 11460 0 1135
mp 296 1135 9752
* 198 0
+ 11474 0
= 11475 0
spec 11466 0 1135
* 6 0
+ 11478 0
= 11479 1
mul0 198
law 11481
add0 11474
law 11483
subst 11480 11474 0 11482 11484
mp 11476 11477 11485
intro 11486
mp 11468 11473 11487
intro 11488
mp 11471 11472 11489
intro 11490
mp 11462 11463 11491
+ 632 5
= 11493 359
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 8845 11498
imp 11499 89
imp 11500 89
all 11501
imp 11502 89
mp 369 1135 1135
intro 11504
intro 11505
mp 371 1135 11506
intro 11507
dne 11508
+ 2524 5
= 11510 622
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 8936 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
= 6 359
imp 11521 89
= 3768 622
imp 11523 89
all 11524
imp 11525 89
+ 632 173
= 11527 359
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11526 11532
imp 11533 89
spec 11518 6 1135
imp 2021 89
= 3773 5
imp 11537 89
all 11538
imp 11539 89
imp 11536 11540
imp 3104 11541
spec 215 6 1135
spec 11542 359 11543
mp 5134 11544 1135
mp 11522 11545 1135
mp 11526 1135 11546
+ 364 6
= 11548 173
spec 11529 1 1135
+ 629 173
= 11551 1
s 365
s 5997
= 11554 198
refl 11553
law 11556
subst 11555 365 17 1135 11557
addS 364 5
law 11559
subst 11552 11553 173 11558 11560
mp 11549 11550 11561
intro 11562
mp 11531 11547 11563
intro 11564
mp 11534 11535 11565
intro 11566
mp 11520 1135 11567
intro 11568
+ 632 0
= 11570 359
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
imp 6759 11575
imp 11576 89
spec 11518 0 1135
spec 296 117 1135
mp 6759 1135 11579
* 359 198
+ 11581 0
= 11582 173
spec 11572 198 1135
+ 6438 0
= 11585 1
+ 364 359
= 6279 1
+ 64 1
+ 64 173
= 11589 11590
= 1 622
= 1 173
refl 6
law 11594
subst 11593 6 359 1135 11595
refl 359
law 11597
subst 11592 359 6 11596 11598
+ 58 6
refl 11600
law 11601
subst 11591 6 359 11599 11602
subst 11588 11548 173 11561 11603
mulS 359 1
law 11605
add0 11581
law 11607
subst 11586 11581 11587 11606 11608
subst 11586 11587 173 11604 11609
mp 11583 11584 11610
intro 11611
mp 11574 11580 11612
intro 11613
mp 11577 11578 11614
intro 11615
mp 11520 1135 11616
intro 11617
mp 11522 11569 11618
intro 11619
dne 11620
mp 11520 1135 11621
intro 11622
gen 11623
mp 368 11509 11624
intro 11625
dne 11626
intro 11627
mp 371 1135 6169
intro 11629
dne 11630
mp 363 11628 11631
mp 11503 1135 11632
intro 11633
gen 11634
mp 374 1135 11635
intro 11636
dne 11637
intro 11638
gen 11639
mp 11447 11492 11640
gen 11641
mp 377 11435 11642
intro 11643
= 8 359
imp 11645 89
all 11646
imp 11647 89
imp 11648 344
imp 305 11649
all 11650
imp 11651 348
imp 11652 89
imp 11653 89
imp 305 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 356 11659
all 11660
= 8 0
imp 11662 89
all 11663
imp 11664 89
imp 11665 344
imp 305 11666
all 11667
imp 11668 205
imp 11669 89
imp 11670 89
imp 305 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
ind 356
= 59 173
imp 11678 89
all 11679
imp 11680 89
imp 11665 11681
imp 305 11682
all 11683
imp 107 89
imp 11684 11685
imp 11686 89
imp 11687 89
imp 296 11688
imp 11689 89
spec 11674 198 1135
= 292 0
imp 11692 89
all 11693
imp 11694 89
spec 186 0 1135
imp 113 305
imp 301 11697
all 11698
spec 130 51 1135
spec 11699 1 11700
spec 11698 0 11701
mp 305 11702 1135
mp 11665 11703 1135
mp 11695 11696 11704
intro 11705
dne 11706
intro 11707
intro 11708
gen 11709
mp 11684 1135 11710
mp 107 11711 5787
intro 11712
mp 11687 11473 11713
intro 11714
mp 11690 11691 11715
intro 11716
mp 11676 11677 11717
= 8 622
imp 11719 89
all 11720
imp 11721 89
imp 11722 344
imp 305 11723
all 11724
imp 696 89
imp 11725 11726
imp 11727 89
imp 11728 89
imp 305 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
* 5 173
= 292 11735
imp 11736 89
all 11737
imp 11738 89
* 17 359
= 59 11740
imp 11741 89
all 11742
imp 11743 89
imp 11648 11744
imp 305 11745
all 11746
= 118 11735
imp 11748 89
all 11749
imp 11750 89
imp 11751 89
imp 11747 11752
imp 11753 89
imp 11754 89
imp 11739 11755
imp 11756 89
spec 11732 11008 1135
= 292 173
imp 11759 89
all 11760
imp 11761 89
spec 312 1 1135
spec 311 6 11763
mp 305 11764 1135
spec 296 5 1135
mp 11762 11765 11766
mp 11739 1135 11767
imp 11593 89
= 70 117
imp 11770 89
all 11771
imp 11772 89
= 70 153
imp 11774 89
all 11775
imp 11776 89
imp 11773 11777
spec 325 1 1135
spec 324 5 11779
spec 11778 173 11780
imp 424 477
imp 305 11782
spec 11783 1 1135
mp 305 11784 1135
spec 327 17 9059
spec 214 173 6535
mp 11648 11787 1135
mp 11769 11788 1135
mp 363 11786 11789
mp 340 11785 11790
mp 344 11781 11791
mp 11744 1135 11792
intro 11793
= 64 11735
spec 11742 5 1135
= 2059 11740
subst 2393 1 173 1135 2397
* 1 359
= 364 11799
spec 66 173 1135
spec 11800 5 11801
subst 11797 173 1 11798 11802
mp 11795 11796 11803
intro 11804
mp 11744 1135 11805
intro 11806
mp 11769 11794 11807
intro 11808
dne 11809
intro 11810
intro 11811
gen 11812
mp 11747 1135 11813
= 8 11735
imp 11815 89
all 11816
imp 11817 89
spec 4920 1 4921
spec 6700 11008 11819
mp 126 11820 1135
spec 335 1 1135
spec 334 6 11822
mp 11762 11823 11766
mp 11818 11821 11824
mp 11751 11814 11825
intro 11826
mp 11754 11768 11827
intro 11828
mp 11757 11758 11829
intro 11830
intro 11831
mp 126 1135 1135
intro 11833
intro 11834
mp 349 1135 11835
intro 11836
dne 11837
mp 126 11832 11838
intro 11839
mp 347 1135 1135
intro 11841
intro 11842
mp 349 1135 11843
intro 11844
dne 11845
mp 347 11840 11846
intro 11847
mp 350 1135 1135
intro 11849
intro 11850
mp 352 1135 11851
intro 11852
dne 11853
mp 350 11848 11854
intro 11855
mp 352 1135 5091
intro 11857
dne 11858
mp 305 11856 11859
intro 11860
mp 353 11861 1135
mp 11734 1135 11862
intro 11863
gen 11864
mp 355 1135 11865
intro 11866
dne 11867
intro 11868
gen 11869
mp 11661 11718 11870
gen 11871
mp 358 11644 11872
intro 11873
+ 7238 1
= 11875 69
imp 11876 89
all 11877
imp 11878 89
= 25 7238
imp 11880 89
all 11881
imp 11882 89
= 118 8034
imp 11884 89
all 11885
imp 11886 89
+ 8034 1
= 11888 5
imp 11889 89
all 11890
imp 11891 89
imp 11892 126
imp 11887 11893
spec 6701 2210 6702
spec 11894 59 11895
= 5 2210
spec 6542 2210 6543
= 1 7238
refl 2210
law 11900
subst 11899 2210 5 7261 11901
mp 11897 11898 11902
mp 11883 11896 11903
= 11888 153
imp 11905 89
all 11906
imp 11907 89
imp 305 11908
imp 8867 11909
= 152 2855
imp 11911 89
all 11912
imp 11913 89
imp 113 11914
imp 6751 11915
all 11916
= 1283 117
imp 11918 89
all 11919
imp 11920 89
+ 3383 1
= 11922 153
imp 11923 89
all 11924
imp 11925 89
imp 113 11926
imp 11921 11927
all 11928
all 11929
spec 162 5 1135
spec 11930 5 11931
spec 11917 51 11932
spec 11910 1 11933
mp 5126 11934 5128
mp 305 11935 1135
mp 11879 11904 11936
intro 11937
gen 11938
gen 11939
mp 336 11874 11940
intro 11941
+ 2026 1
= 11943 2022
imp 11944 89
all 11945
imp 11946 89
= 2169 18
imp 11948 89
all 11949
imp 11950 89
imp 11951 6698
all 11952
spec 171 5 1135
spec 11953 1 11954
spec 169 51 11955
= 174 2022
imp 11957 89
all 11958
imp 11959 89
= 11943 173
imp 11961 89
all 11962
imp 11963 89
+ 1950 1
= 11965 359
imp 11966 89
all 11967
imp 11968 89
= 11965 5
imp 11970 89
all 11971
imp 11972 89
imp 3104 11973
imp 11969 11974
+ 1952 1
= 11976 17
imp 11977 89
all 11978
imp 11979 89
= 11976 5
imp 11981 89
all 11982
imp 11983 89
imp 113 11984
imp 11980 11985
all 11986
spec 130 2022 1135
spec 11987 6 11988
spec 11975 9794 11989
= 2022 6
imp 2028 11973
spec 115 2022 1135
spec 11992 6 11993
subst 11593 6 1998 2044 11595
subst 2028 1998 6 11995 2025
mp 11991 11994 11996
mp 11964 11990 11997
= 7 2022
imp 11999 89
all 12000
imp 12001 89
= 726 173
imp 12003 89
all 12004
imp 12005 89
imp 191 3104
imp 12006 12007
spec 3117 198 3118
spec 12008 9794 12009
mp 178 12010 1135
= 198 9794
imp 9793 191
spec 115 198 1135
spec 12013 9794 12014
subst 9797 9794 292 9796 9811
subst 9793 292 9794 12016 9813
mp 12012 12015 12017
mp 12002 12011 12018
mp 11960 11998 12019
mp 11947 11956 12020
intro 12021
gen 12022
gen 12023
mp 329 11942 12024
intro 12025
= 1137 409
imp 12027 89
all 12028
imp 12029 89
* 117 64
= 12031 69
spec 12028 64 1135
* 132 7851
= 12034 1
* 314 5
* 2855 17
= 12037 2059
refl 12036
law 12039
subst 12038 314 17 1135 12040
= 1 12037
spec 8548 1 8549
spec 8077 5 12043
subst 12042 12036 12031 12044 12040
subst 12035 12036 69 12041 12045
mp 12032 12033 12046
intro 12047
mp 12030 1135 12048
intro 12049
gen 12050
mp 317 1135 12051
intro 12052
dne 12053
intro 12054
gen 12055
gen 12056
gen 12057
mp 326 12026 12058
intro 12059
+ 9347 1
= 12061 69
imp 12062 89
all 12063
imp 12064 89
= 292 9347
imp 12066 89
all 12067
imp 12068 89
= 12061 5
imp 12070 89
all 12071
imp 12072 89
imp 12073 305
imp 12069 12074
spec 11699 9347 11700
spec 12075 59 12076
= 51 9347
= 51 1
imp 12079 305
spec 115 51 1135
spec 12080 9347 12081
= 1 9347
refl 9347
law 12084
subst 12083 9347 51 9362 12085
mp 12078 12082 12086
mp 12069 12077 12087
= 12061 153
imp 12089 89
all 12090
imp 12091 89
imp 305 12092
imp 554 12093
= 6770 2855
imp 12095 89
all 12096
imp 12097 89
imp 113 12098
imp 420 12099
all 12100
spec 6785 5 6786
spec 12101 51 12102
spec 12094 1 12103
mp 301 12104 1135
mp 305 12105 1135
mp 12065 12088 12106
intro 12107
intro 12108
gen 12109
gen 12110
mp 313 12060 12111
intro 12112
imp 102 296
spec 180 0 1135
spec 12114 1 12115
mp 102 12116 8827
gen 12117
mp 297 12113 12118
intro 12119
= 51 230
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 228 12125
imp 12126 89
= 51 249
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 247 12132
imp 12133 89
= 51 268
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 266 12139
imp 12140 89
imp 12134 12141
imp 241 12142
all 12143
all 12144
imp 12127 89
imp 12145 12146
imp 12147 89
imp 12148 89
imp 12127 12149
imp 12150 89
imp 12151 89
all 12152
imp 12153 89
spec 289 51 1135
s 9347
= 222 12156
imp 12157 89
all 12158
imp 12159 89
* 1 12156
+ 12161 51
= 51 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12160 12167
imp 12168 89
* 173 51
s 12170
= 7 12171
imp 12172 89
all 12173
imp 12174 89
* 1 12171
+ 12176 5
= 51 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 12175 12182
imp 12183 89
* 260 51
s 12185
= 259 12186
imp 12187 89
all 12188
imp 12189 89
* 1 12186
+ 12191 257
= 51 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12190 12197
imp 12198 89
imp 12184 12199
imp 241 12200
all 12201
all 12202
imp 12169 89
imp 12203 12204
imp 12205 89
imp 12206 89
imp 12169 12207
imp 12208 89
spec 12152 51 1135
+ 221 0
= 12211 12156
spec 12158 0 1135
= 12211 1
+ 51 51
= 1 12156
= 12156 1
= 1 12215
= 12215 1
+ 51 0
s 12220
= 12221 198
add0 51
law 12223
refl 12221
law 12225
subst 12222 12220 51 12224 12226
addS 51 0
law 12228
subst 12219 12221 221 12227 12229
refl 12215
law 12231
subst 12218 12215 221 12230 12232
= 12156 198
refl 12156
law 12235
subst 12234 9347 51 9362 12236
subst 12217 221 12215 12233 12237
subst 12216 12156 12215 12238 12236
+ 12215 0
add0 12215
law 12241
= 12211 9799
refl 12211
law 12244
subst 12243 221 12215 12233 12245
subst 12214 12240 12215 12242 12246
subst 12214 12215 12156 12239 12247
mp 12212 12213 12248
intro 12249
mp 12160 1135 12250
* 0 12156
+ 12252 51
= 51 12253
spec 12164 0 1135
= 1 12253
= 12253 1
+ 0 51
spec 3 51 1135
= 12253 9794
= 12252 1
* 0 12215
spec 49 12215 1135
= 12252 48
refl 12252
law 12265
subst 12264 12156 12215 12238 12266
subst 12261 12262 0 12263 12267
refl 12253
law 12269
subst 12260 12252 0 12268 12270
subst 12257 12258 51 12259 12271
subst 12256 12253 51 12272 12270
mp 12254 12255 12273
intro 12274
mp 12166 12251 12275
intro 12276
mp 12169 1135 12277
mp 12203 1135 5190
mp 12169 12279 12277
intro 12280
mp 12206 12278 12281
intro 12282
mp 12209 12210 12283
intro 12284
mp 12154 12155 12285
intro 12286
mp 291 12120 12287
intro 12288
spec 3117 1 3118
spec 8821 5 12290
spec 4058 1 4059
mp 113 12292 1135
mp 192 12293 1135
mp 191 12291 12294
mp 209 12295 1135
mp 5171 5172 12296
intro 12297
dne 12298
intro 12299
intro 12300
gen 12301
gen 12302
mp 220 12289 12303
intro 12304
mp 197 11323 1135
= 623 117
imp 12307 89
all 12308
imp 12309 89
spec 12308 1 1135
+ 622 5
= 12312 1
= 1 138
refl 140
law 12315
subst 12314 140 17 1135 12316
subst 2540 17 140 12317 2548
= 12312 133
+ 51 4927
+ 117 198
+ 132 6
= 1 12322
= 12322 1
+ 132 1998
= 12325 1
+ 51 2110
= 12327 292
spec 1956 1 1957
refl 2147
law 12330
subst 12328 118 4927 12329 12331
spec 2011 1 2017
subst 12326 2147 12320 12332 12333
= 12322 133
refl 12321
law 12336
subst 12335 198 292 9813 12337
subst 12324 2146 12320 12334 12338
subst 12323 12321 12320 12339 12337
+ 1938 1
+ 2144 5
= 12342 1
+ 2144 1
= 12344 2010
spec 9225 117 9226
spec 12345 1 12346
subst 12343 2147 12320 12332 12347
= 12312 13
refl 726
law 12350
subst 12349 359 1938 8210 12351
subst 12313 12341 12320 12348 12352
subst 12313 12320 12321 12340 12353
subst 12319 198 5 10562 12354
subst 12313 140 17 12318 12355
mp 8816 12311 12356
intro 12357
mp 12310 1135 12358
intro 12359
gen 12360
mp 201 12306 12361
intro 12362
dne 12363
mp 8819 1135 12364
intro 12365
= 117 118
= 1 8196
refl 1752
law 12369
subst 12368 1752 17 1754 12370
subst 12367 0 1 11330 12371
subst 2684 25 5 1135 12372
mp 37 1135 12373
intro 12374
dne 12375
mp 8819 1135 12376
intro 12377
mp 197 12366 12378
intro 12379
dne 12380
mp 8819 1135 12381
intro 12382
gen 12383
mp 112 1135 12384
intro 12385
dne 12386
intro 12387
intro 12388
gen 12389
gen 12390
mp 216 12305 12391
intro 12392
imp 191 89
= 8 173
imp 12395 89
all 12396
imp 12397 89
imp 12394 12398
all 12399
imp 211 12400
all 12401
imp 102 89
imp 12403 11665
all 12404
ind 211
mp 102 1135 8827
intro 12407
dne 12408
intro 12409
gen 12410
mp 12405 12406 12411
= 25 359
imp 12413 89
all 12414
imp 12415 89
spec 180 1 1135
spec 179 17 12417
imp 11726 424
spec 12419 1 1135
= 623 6
imp 12421 89
all 12422
imp 12423 89
imp 696 12424
spec 180 17 1135
spec 12425 1 12426
mp 126 12427 1135
subst 3114 198 5 10562 12428
mp 8819 1135 12429
intro 12430
mp 348 12420 12431
mp 340 12418 12432
subst 11722 198 5 10562 12433
mp 12416 1135 12434
intro 12435
gen 12436
mp 201 12306 12437
intro 12438
dne 12439
mp 12398 1135 12440
intro 12441
spec 102 6 1135
subst 11648 0 1 11330 12443
mp 12398 1135 12444
intro 12445
mp 197 12442 12446
intro 12447
dne 12448
intro 12449
gen 12450
intro 12451
gen 12452
mp 12402 12412 12453
mp 212 12393 12454
intro 12455
= 198 0
imp 12457 89
= 6 198
imp 12459 89
all 12460
imp 12461 89
imp 12458 12462
imp 203 12463
all 12464
= 0 0
imp 12466 89
= 0 198
imp 12468 89
all 12469
imp 12470 89
imp 12467 12471
ind 203
refl 0
law 12474
mp 12466 1135 12475
intro 12476
dne 12477
intro 12478
mp 12472 12473 12479
= 198 198
spec 12460 1 1135
refl 198
law 12483
mp 12481 12482 12484
intro 12485
intro 12486
intro 12487
gen 12488
mp 12465 12480 12489
mp 204 12456 12490
intro 12491
mp 191 12291 1135
spec 115 1 1135
spec 114 5 12494
subst 2052 5 1 1135 2054
mp 2393 12495 12496
mp 209 12493 12497
mp 5171 5172 12498
intro 12499
intro 12500
gen 12501
gen 12502
mp 195 12492 12503
intro 12504
nz 1
law 12506
+ 5 198
= 12508 2029
+ 1 6
= 12510 9799
= 6 0
imp 12511 12512
+ 1 173
= 12514 13
= 173 5
imp 12515 12516
all 12517
spec 46 198 1135
spec 12518 0 12519
spec 12513 5 12520
+ 17 6
= 12522 1
= 1 1752
refl 2029
law 12525
subst 12524 2029 5 2034 12526
subst 9770 5 2029 12527 1135
+ 17 1998
= 12529 1
spec 1942 1 1948
subst 12530 8675 9767 9777 12531
= 12522 25
refl 12508
law 12534
subst 12533 198 292 9813 12535
subst 12523 8674 9767 12532 12536
subst 12523 9767 7 9788 12537
subst 12523 7 2029 12528 12538
mp 12509 12521 12539
mp 12457 12507 12540
mp 89 1135 12541
intro 12542
gen 12543
mp 184 1135 12544
intro 12545
dne 12546
intro 12547
gen 12548
mp 187 12505 12549
intro 12550
spec 12004 1 1135
+ 359 5
= 12553 198
= 1 140
refl 25
law 12556
subst 12555 25 5 1135 12557
subst 2052 5 25 12558 2054
= 12553 1
+ 51 42
s 25
= 1 1927
= 1927 1
+ 42 51
= 1934 1
+ 1 2000
spec 8676 17 8678
+ 1 2026
= 1951 8
refl 12569
law 12571
subst 12570 2026 2000 10177 12572
+ 1930 1
= 12574 1944
spec 22 17 7185
spec 12575 51 12576
subst 12566 12569 12567 12573 12577
subst 12566 12567 12561 12568 12578
s 42
= 1 1934
+ 42 0
s 12582
= 1975 198
add0 42
law 12585
refl 12583
law 12587
subst 12584 12582 42 12586 12588
addS 42 0
law 12590
subst 12566 12583 12580 12589 12591
refl 12565
law 12593
subst 12581 12565 12580 12592 12594
= 1927 198
spec 4928 1 4929
refl 12562
law 12598
subst 12596 25 42 12597 12599
subst 12564 12580 12565 12595 12600
subst 12564 12565 12561 12579 12601
subst 12563 12562 12561 12602 12599
+ 1938 5
= 12604 1
= 2003 292
refl 1941
law 12607
subst 12606 25 42 12597 12608
= 12341 2147
spec 9225 17 9226
spec 12610 1 12611
subst 12605 1941 12561 12609 12612
= 12553 13
refl 174
law 12615
subst 12614 173 2000 10190 12616
subst 12560 9778 12561 12613 12617
subst 12560 12561 12562 12603 12618
subst 12554 25 5 12559 12619
mp 175 12552 12620
intro 12621
mp 12006 1135 12622
intro 12623
gen 12624
mp 112 1135 12625
intro 12626
dne 12627
intro 12628
gen 12629
gen 12630
mp 181 12551 12631
intro 12632
spec 135 1 1135
+ 118 5
= 12635 18
= 2169 118
= 2110 117
imp 12637 12638
= 4616 8
= 4615 5
imp 12640 12641
all 12642
spec 40 118 1135
spec 12643 17 12644
spec 12639 5 12645
+ 2110 17
= 12647 1
+ 1 1930
+ 138 5
= 1 12650
= 12650 1
+ 1935 5
= 12653 1
+ 5 4927
spec 32 117 7485
+ 17 2110
= 12657 25
refl 1944
law 12659
subst 12658 118 4927 12329 12660
spec 1964 1 1968
subst 12654 1944 12655 12661 12662
subst 12654 12655 12649 12656 12663
= 12650 13
refl 164
law 12666
subst 12665 140 1930 1991 12667
subst 12652 12574 12649 12664 12668
subst 12651 164 12649 12669 12667
+ 4927 5
+ 5 132
+ 12672 17
= 12673 1
+ 1 140
+ 5 138
= 12676 8
refl 12675
law 12678
subst 12677 140 1930 1991 12679
+ 12672 1
= 12681 2150
spec 22 117 7185
spec 12682 5 12683
subst 12674 12675 12649 12680 12684
= 12647 42
refl 12635
law 12687
subst 12686 118 4927 12329 12688
subst 12648 12671 12649 12685 12689
subst 12648 12649 164 12670 12690
subst 12648 164 18 1135 12691
mp 12636 12646 12692
mp 119 12634 12693
intro 12694
mp 137 1135 12695
intro 12696
gen 12697
mp 167 1135 12698
intro 12699
dne 12700
intro 12701
gen 12702
gen 12703
gen 12704
mp 172 12633 12705
intro 12706
* 425 117
+ 12708 1
= 12709 151
imp 12710 89
all 12711
imp 12712 89
* 573 132
+ 12714 1
= 12715 12708
imp 12716 89
all 12717
imp 12718 89
+ 2086 1137
+ 12708 12720
= 12721 151
spec 12717 12720 1135
+ 7852 64
+ 12714 12724
= 12725 2099
= 1 7031
refl 536
law 12728
subst 12727 536 132 1135 12729
subst 5966 132 536 12730 5968
* 7031 5
+ 7852 12732
+ 12714 12733
* 7031 1
= 12734 12735
= 1 2110
refl 118
law 12738
subst 12737 118 17 1135 12739
subst 2540 17 118 12740 2548
= 12734 1
+ 2086 7961
+ 2090 12743
+ 64 12744
* 536 118
* 7031 2110
= 1 12747
= 12747 1
+ 5 425
* 12750 4927
+ 17 573
* 12752 12672
= 12753 1
+ 64 2086
+ 2090 7961
+ 12755 12756
+ 7851 7852
* 132 573
+ 7089 12759
+ 12758 12760
= 12761 1
+ 2086 12756
+ 64 12763
+ 7852 12760
+ 7851 12765
= 12766 7870
+ 7852 7116
+ 7089 9210
= 12768 12769
spec 10234 2090 10235
spec 12770 7961 12771
refl 12764
law 12773
subst 12767 12763 12744 12772 12774
+ 12758 1
+ 7851 9210
= 12776 12777
spec 7981 2086 7982
spec 12778 12756 12779
subst 12762 12764 12745 12775 12780
* 5 4927
* 425 4927
+ 12782 12783
* 17 12672
* 573 12672
+ 12785 12786
= 12787 1
+ 12755 12783
+ 12758 12786
= 12790 12776
= 12786 1
+ 1146 12708
+ 3395 12714
= 12794 1
+ 2090 12708
+ 7089 12714
= 12797 7116
spec 7691 117 7692
refl 12796
law 12800
subst 12798 12708 7961 12799 12801
+ 1 12714
= 12794 12803
refl 12793
law 12805
subst 12804 1146 2090 7693 12806
subst 12795 12796 12756 12802 12807
* 573 8
+ 3395 1157
= 12809 12810
* 580 8
* 580 5
+ 12813 10378
= 12812 12814
all 12815
spec 74 425 1135
spec 12816 1 12817
spec 12811 117 12818
subst 12792 12793 12756 12808 12819
refl 12789
law 12821
subst 12791 12783 12756 12820 12822
+ 1 12786
= 12787 12824
= 12785 1
+ 59 2086
+ 69 7852
= 12828 10056
refl 12827
law 12830
subst 12829 59 64 9270 12831
spec 7252 1 7253
spec 72 117 12833
subst 12826 12827 12755 12832 12834
refl 12784
law 12836
subst 12825 12782 12755 12835 12837
subst 12788 12789 12757 12823 12838
* 12752 1
+ 70 1157
= 12840 12841
* 140 1
+ 314 59
= 12843 12844
all 12845
spec 80 5 1135
spec 12846 425 12847
spec 12842 4927 12848
subst 12754 12784 12757 12839 12849
subst 12754 12757 12745 12781 12850
* 12750 118
* 12752 2110
= 12853 12840
refl 12852
law 12855
subst 12854 118 4927 12329 12856
* 1 2110
= 12747 12858
spec 7339 5 7340
refl 12746
law 12861
subst 12859 536 12750 12860 12862
subst 12749 12852 12751 12857 12863
subst 12749 12751 12745 12851 12864
subst 12748 12746 12745 12865 12862
+ 2090 2086
+ 64 12867
+ 7961 12868
+ 7089 7852
+ 7851 12870
+ 12759 12871
= 12872 1
+ 7961 12867
+ 64 12874
+ 12759 12870
+ 7851 12876
= 12877 7870
= 12876 1
+ 7961 2086
+ 2090 12880
+ 12759 7852
+ 7089 12882
= 12883 7116
+ 12759 1
+ 1 12759
= 12885 12886
spec 15 7961 1135
spec 12887 2086 12888
refl 12881
law 12890
subst 12884 12880 12743 12889 12891
+ 12759 7116
+ 7089 12885
= 12893 12894
* 425 580
+ 12896 8
+ 12896 1
+ 5 12898
= 12897 12899
all 12900
spec 34 7961 1135
spec 12901 2090 12902
spec 12895 2086 12903
subst 12879 12881 12744 12892 12904
refl 12875
law 12906
subst 12878 12874 12744 12905 12907
+ 12759 7870
+ 7851 12885
= 12909 12910
spec 12901 64 12902
spec 12911 12867 12912
subst 12873 12875 12745 12908 12913
* 536 1
+ 2086 12915
+ 7961 12916
+ 12759 12733
= 12918 12885
= 12733 1
+ 64 2090
+ 2086 12921
+ 7851 7089
+ 7852 12923
= 12924 1
+ 2086 2090
+ 64 12926
+ 7852 7089
+ 7851 12928
= 12929 7870
spec 10057 2090 10058
refl 12927
law 12932
subst 12930 12926 12867 12931 12933
+ 7852 7870
= 12935 12777
spec 10234 64 10235
spec 12936 2090 12937
subst 12925 12927 12868 12934 12938
= 12733 9210
= 12732 1
* 12750 1
* 12752 5
= 12943 1
+ 59 1146
+ 69 3395
= 12946 1
+ 64 1146
+ 7851 3395
= 12949 7870
refl 12948
law 12951
subst 12950 1146 2090 7693 12952
= 12946 7697
refl 12945
law 12955
subst 12954 59 64 9270 12956
subst 12947 12948 12921 12953 12957
spec 12842 1 12848
subst 12944 12945 12921 12958 12959
= 12732 64
refl 12915
law 12962
subst 12961 536 12750 12860 12963
subst 12941 12942 12921 12960 12964
refl 12916
law 12966
subst 12940 12915 12921 12965 12967
subst 12920 12922 12868 12939 12968
refl 12917
law 12970
subst 12919 12916 12868 12969 12971
+ 1 12733
= 12734 12973
+ 12708 12916
refl 12975
law 12976
subst 12974 12708 7961 12799 12977
subst 12742 12917 12869 12972 12978
subst 12742 12869 12745 12914 12979
subst 12742 12745 12746 12866 12980
subst 12736 118 17 12741 12981
subst 12726 536 132 12731 12982
mp 12722 12723 12983
intro 12984
mp 12719 1135 12985
intro 12986
gen 12987
mp 121 1135 12988
intro 12989
dne 12990
mp 12713 1135 12991
intro 12992
gen 12993
mp 136 1135 12994
intro 12995
dne 12996
intro 12997
intro 12998
gen 12999
gen 13000
gen 13001
gen 13002
mp 163 12707 13003
intro 13004
+ 1913 1
= 13006 138
imp 13007 89
all 13008
imp 13009 89
+ 1033 1
= 13011 1913
imp 13012 89
all 13013
imp 13014 89
+ 1913 8
= 13016 138
spec 13013 8 1135
+ 1033 18
= 13019 4927
+ 7031 1
= 13019 13021
= 13019 1
+ 5 2068
+ 1 13024
+ 536 118
+ 7031 2110
= 1 13027
= 13027 1
+ 12750 4927
+ 12752 12672
= 13031 1
+ 1 2068
+ 5 13033
spec 32 2068 7485
+ 425 4927
+ 5 13036
+ 573 12672
+ 17 13038
= 13039 25
= 13038 1
+ 1 1913
+ 5 1033
= 13043 8
spec 7339 117 7340
refl 13042
law 13046
subst 13044 1913 2068 13045 13047
+ 573 8
+ 5 4672
= 13049 13050
+ 580 8
+ 5 3087
= 13052 13053
all 13054
spec 34 425 1135
spec 13055 1 13056
spec 13051 117 13057
subst 13041 13042 13033 13048 13058
refl 13037
law 13060
subst 13040 13036 13033 13059 13061
+ 12752 1
+ 17 4672
= 13063 13064
spec 1966 425 1967
spec 13065 4927 13066
subst 13032 13037 13034 13062 13067
subst 13032 13034 13025 13035 13068
+ 12750 118
+ 12752 2110
= 13071 13063
refl 13070
law 13073
subst 13072 118 4927 12329 13074
+ 1 2110
= 13027 13076
refl 13026
law 13078
subst 13077 536 12750 12860 13079
subst 13029 13070 13030 13075 13080
subst 13029 13030 13025 13069 13081
subst 13028 13026 13025 13082 13079
+ 2068 13
+ 132 573
+ 13085 7194
= 13086 1
+ 1 12750
+ 117 13088
+ 5 12752
+ 132 13090
= 13091 1
+ 117 12750
+ 1 13093
+ 132 12752
+ 5 13095
= 13096 8
+ 132 25
= 13098 1963
spec 2015 5 2016
spec 13099 425 13100
refl 13094
law 13102
subst 13097 13093 13024 13101 13103
spec 2151 12750 7629
subst 13092 13094 13025 13104 13105
+ 425 13
+ 117 13107
+ 573 7194
+ 132 13109
= 13110 133
= 13109 1
+ 1 536
+ 5 7031
= 13114 8
refl 13113
law 13116
subst 13115 536 12750 12860 13117
spec 13051 5 13057
subst 13112 13113 13088 13118 13119
refl 13108
law 13121
subst 13111 13107 13088 13120 13122
+ 13085 1
+ 132 4672
= 13124 13125
+ 536 1
= 13127 2012
all 13128
spec 23 117 1135
spec 13129 425 13130
spec 13126 13 13131
subst 13087 13108 13089 13123 13132
subst 13087 13089 13025 13106 13133
+ 2068 8
+ 13085 18
= 13136 13124
refl 13135
law 13138
subst 13137 8 13 7431 13139
+ 1 18
= 13019 13141
refl 13016
law 13143
subst 13142 1913 2068 13045 13144
subst 13023 13135 13084 13140 13145
subst 13023 13084 13025 13134 13146
subst 13023 13025 13026 13083 13147
subst 13022 118 17 12741 13148
subst 13020 536 132 12731 13149
mp 13017 13018 13150
intro 13151
mp 13015 1135 13152
intro 13153
gen 13154
mp 121 1135 13155
intro 13156
dne 13157
mp 13010 1135 13158
intro 13159
gen 13160
mp 136 1135 13161
intro 13162
dne 13163
intro 13164
intro 13165
gen 13166
gen 13167
gen 13168
gen 13169
mp 150 13005 13170
intro 13171
= 2149 17
spec 11919 8 1135
+ 425 18
= 13175 1
= 13175 13
= 1 4615
subst 13178 2110 117 1135 4750
refl 117
law 13180
subst 9014 117 2110 13179 13181
+ 1 12672
+ 4615 5
= 1 13184
= 13184 1
+ 4924 5
= 13187 1
+ 5 1955
spec 32 132 7485
+ 17 536
= 13191 25
spec 2160 1 2161
refl 2150
law 13194
subst 13192 133 1955 13193 13195
+ 4924 1
+ 17 1283
= 13197 13198
spec 1966 132 1967
spec 13199 1 13200
subst 13188 2150 13189 13196 13201
subst 13188 13189 13183 13190 13202
= 13184 13
spec 2160 5 2161
refl 2169
law 13206
subst 13204 2110 12672 13205 13207
subst 13186 12681 13183 13203 13208
subst 13185 2169 13183 13209 13207
+ 132 13
+ 425 7194
= 13212 1
+ 5 4615
= 13214 8
refl 13076
law 13216
subst 13215 2110 12672 13205 13217
all 13051
spec 34 132 1135
spec 13219 1 13220
spec 2014 5 13221
subst 13213 13076 13183 13218 13222
= 13175 1283
refl 2149
law 13225
subst 13224 8 13 7431 13226
subst 13176 13211 13183 13223 13227
subst 13176 13183 2169 13210 13228
subst 13177 2110 117 13182 13229
subst 13176 118 17 12741 13230
mp 13173 13174 13231
intro 13232
mp 11921 1135 13233
intro 13234
gen 13235
mp 121 1135 13236
intro 13237
dne 13238
mp 6698 1135 13239
intro 13240
gen 13241
mp 121 1135 13242
intro 13243
dne 13244
intro 13245
intro 13246
gen 13247
gen 13248
gen 13249
mp 131 13172 13250
intro 13251
= 2029 1
spec 111 0 1135
= 1752 1
subst 13255 5 1 1135 2034
mp 13253 13254 13256
intro 13257
intro 13258
gen 13259
gen 13260
mp 116 13252 13261
intro 13262
= 9794 198
spec 105 51 1135
= 1 6
subst 13266 198 292 9813 12484
subst 9798 292 198 13267 9796
mp 13264 13265 13268
intro 13269
gen 13270
mp 108 13263 13271
intro 13272
spec 100 1 1135
spec 3 1 1135
mp 3 13274 13275
intro 13276
gen 13277
mp 103 13273 13278
intro 13279
= 9799 1
spec 95 0 1135
mp 13281 13282 9803
intro 13283
gen 13284
mp 98 13280 13285
intro 13286
spec 90 51 1135
mp 53 13288 2228
intro 13289
gen 13290
mp 93 13287 13291
intro 13292
* 69 198
* 5 198
* 17 13295
= 13294 13296
imp 84 13297
all 13298
* 59 0
* 1 0
* 5 13301
= 13300 13302
ind 84
* 69 0
= 13305 1
* 5 0
* 17 0
= 13308 70
= 1 13307
mul0 1
law 13311
refl 13301
law 13313
subst 13310 13301 0 13312 13314
refl 13307
law 13316
subst 13309 0 13301 13315 13317
= 1 13308
mul0 5
law 13320
subst 13319 13307 0 13321 13317
subst 11324 13307 13302 13318 13322
mul0 59
law 13324
subst 13306 0 13302 13323 13325
mp 13303 13304 13326
* 409 6
= 13328 1
+ 82 69
* 409 5
+ 13331 409
= 13332 1
+ 83 69
+ 10485 409
= 13335 1
+ 59 5
* 17 13337
+ 69 17
* 117 13339
= 13340 314
* 17 6
= 1 13342
mulS 5 1
law 13344
refl 13295
law 13346
subst 13343 13295 13337 13345 13347
refl 13338
law 13349
subst 13341 13337 13295 13348 13350
= 1 13340
+ 69 1
* 117 13353
+ 10485 314
= 13354 13355
spec 8047 59 8048
spec 13356 5 13357
subst 13352 13338 13334 13358 13350
subst 13336 13338 13296 13351 13359
= 13332 9572
refl 13330
law 13362
subst 13361 82 83 1135 13363
subst 13333 13334 13296 13360 13364
mulS 69 1
law 13366
subst 13329 13330 13296 13365 13367
intro 13368
gen 13369
mp 13299 13327 13370
gen 13371
gen 13372
mp 87 13293 13373
intro 13374
+ 117 17
* 13376 5
= 13377 1
* 1 18
* 5 13376
= 13380 1
+ 2059 64
+ 2086 7851
= 13383 1
+ 70 64
+ 153 7851
+ 153 1
= 13386 13387
spec 66 1 1135
spec 65 5 13389
refl 13385
law 13391
subst 13388 64 59 13390 13392
+ 1 7851
= 13383 13394
spec 65 17 13389
refl 13382
law 13397
subst 13395 2059 70 13396 13398
subst 13384 13385 77 13393 13399
spec 2219 5 2221
subst 13381 13382 77 13400 13401
* 13376 1
* 1 13376
= 13403 13404
spec 66 18 1135
spec 13405 1 13406
subst 13378 13379 77 13402 13407
gen 13408
gen 13409
gen 13410
mp 81 13375 13411
intro 13412
* 17 12508
* 17 198
+ 69 13415
= 13414 13416
imp 72 13417
all 13418
* 5 9799
+ 59 13307
= 13420 13421
ind 72
* 17 2029
= 13424 1
= 69 1
+ 59 0
+ 69 0
= 13428 13353
refl 13427
law 13430
subst 13429 0 13307 13322 13431
= 1 13428
add0 59
law 13434
subst 13433 13427 59 13435 13431
subst 13426 13427 13421 13432 13436
= 13424 70
refl 13420
law 13439
subst 13438 9799 1 9803 13440
subst 13425 59 13421 13437 13441
mp 13422 13423 13442
* 117 12522
= 13444 1
* 17 9
s 18
* 117 13447
= 13448 1
+ 68 17
* 117 18
+ 13451 117
= 13452 1
+ 71 17
+ 409 153
+ 13455 117
= 13456 1
+ 70 17
+ 69 13458
+ 153 117
+ 409 13460
+ 409 1
= 13461 13462
* 117 6
= 1 13464
mulS 17 1
law 13466
refl 13415
law 13468
subst 13465 13415 13458 13467 13469
refl 13459
law 13471
subst 13463 13458 13415 13470 13472
+ 13455 1
+ 409 13387
= 13474 13475
+ 7823 5
+ 13477 1
+ 7823 8
= 13478 13479
all 13480
spec 23 69 1135
spec 13481 70 13482
spec 13476 17 13483
subst 13457 13459 13416 13473 13484
= 13452 4927
refl 13450
law 13487
subst 13486 68 71 1135 13488
subst 13453 13454 13416 13485 13489
mulS 17 8
law 13491
subst 13449 13450 13416 13490 13492
= 13444 314
addS 5 1
law 13495
refl 13414
law 13497
subst 13494 12508 9 13496 13498
subst 13445 13446 13416 13493 13499
intro 13500
gen 13501
mp 13419 13443 13502
gen 13503
gen 13504
mp 75 13413 13505
intro 13506
= 13295 11350
imp 65 13508
all 13509
= 13301 48
ind 65
= 13307 1
* 0 5
= 1 13514
spec 49 1 1135
refl 48
law 13517
subst 13515 48 0 13516 13518
subst 13513 0 48 13519 13312
mp 13511 13512 13520
= 13342 1
= 13339 1
+ 64 5
= 1 4074
spec 62 1 1135
spec 61 5 13526
refl 11350
law 13528
subst 13525 11350 13524 13527 13529
= 13339 42
refl 13337
law 13532
subst 13531 59 64 1135 13533
subst 13523 13524 11350 13530 13534
subst 13522 13337 11350 13535 13345
intro 13536
gen 13537
mp 13510 13521 13538
gen 13539
mp 67 13507 13540
intro 13541
* 6 198
+ 13295 198
= 13543 13544
imp 61 13545
all 13546
+ 13301 0
= 11474 13548
ind 61
= 11478 1
+ 13307 0
= 1 13552
add0 13301
law 13554
refl 13548
law 13556
subst 13553 13548 13301 13555 13557
subst 11324 13301 13548 13558 13315
subst 13551 0 13548 13559 11482
mp 13549 13550 13560
* 173 6
= 13562 1
+ 257 173
= 13564 1
+ 60 6
+ 69 5
+ 13567 173
= 13568 1
+ 60 5
s 13570
+ 13567 17
s 13572
= 13573 1
+ 13337 1
s 13575
+ 13339 5
s 13577
= 13578 1
+ 13337 198
+ 13339 6
= 13581 12510
refl 13580
law 13583
subst 13582 13337 13295 13348 13584
= 1 13581
addS 13337 1
law 13587
subst 13586 13580 13576 13588 13584
subst 13579 13580 13544 13585 13589
= 13573 198
+ 13567 1
+ 13353 5
= 13592 13593
+ 506 1
+ 13462 5
= 13595 13596
all 13597
spec 29 59 1135
spec 13598 1 13599
spec 13594 5 13600
refl 13571
law 13602
subst 13591 13570 13575 13601 13603
subst 13574 13576 13544 13590 13604
addS 60 5
law 13606
subst 13569 13571 13544 13605 13607
= 13564 12514
subst 13609 58 60 1135 11602
subst 13565 13566 13544 13608 13610
mulS 6 1
law 13612
subst 13563 11600 13544 13611 13613
intro 13614
gen 13615
mp 13547 13561 13616
gen 13617
mp 63 13542 13618
intro 13619
* 51 198
= 13621 198
imp 56 13622
all 13623
* 51 0
= 13625 0
ind 56
mul0 51
law 13628
mp 13626 13627 13629
* 51 6
= 13631 1
+ 55 51
+ 223 51
= 13634 1
+ 55 0
s 13636
+ 223 0
s 13638
= 13639 1
s 55
= 224 198
refl 13641
law 13643
subst 13642 55 1 1135 13644
= 13639 198
add0 55
law 13647
refl 13637
law 13649
subst 13646 13636 55 13648 13650
subst 13640 13641 198 13645 13651
addS 55 0
law 13653
subst 13635 13637 198 13652 13654
mulS 51 1
law 13656
subst 13632 13633 198 13655 13657
intro 13658
gen 13659
mp 13624 13630 13660
mp 57 13620 13661
intro 13662
= 2210 1
+ 13301 1
+ 13307 5
= 13666 1
= 13666 13
refl 13665
law 13669
subst 13668 13301 0 13312 13670
subst 13667 2 1 13275 13671
mulS 1 0
law 13673
subst 13664 13665 1 13672 13674
gen 13675
mp 54 13663 13676
intro 13677
* 0 198
= 13679 0
imp 49 13680
all 13681
* 0 0
= 13683 0
ind 49
mul0 0
law 13686
mp 13684 13685 13687
* 0 6
= 13689 1
+ 48 0
+ 13514 0
= 13692 1
add0 48
law 13694
subst 13693 48 0 1135 13695
mulS 0 1
law 13697
subst 13690 13691 0 13696 13698
intro 13699
gen 13700
mp 13682 13688 13701
mp 50 13678 13702
intro 13703
= 118 25
imp 13705 2536
= 133 8
= 132 5
imp 13707 13708
all 13709
spec 40 17 1135
spec 13710 5 13711
spec 13706 1 13712
= 140 1
= 1930 1
spec 14 5 9795
subst 13715 13 8 13716 1135
subst 13714 42 8 13717 12597
mp 36 13713 13718
intro 13719
gen 13720
gen 13721
gen 13722
mp 47 13704 13723
intro 13724
+ 17 198
= 13726 12508
imp 13727 37
imp 38 13728
all 13729
= 2029 9799
imp 13731 109
ind 38
subst 13255 9799 1 9803 1135
subst 1691 2029 1 13734 12527
intro 13735
mp 13732 13733 13736
= 12562 9
inj 25 8
law 13739
= 1926 1
subst 13741 12508 9 13496 1135
= 1 1926
addS 17 1
law 13744
refl 13726
law 13746
subst 13743 13726 12562 13745 13747
subst 12564 13726 9 13742 13748
mp 13738 13740 13749
mp 36 1135 13750
intro 13751
intro 13752
gen 13753
mp 13730 13737 13754
gen 13755
gen 13756
mp 41 13725 13757
intro 13758
+ 117 18
= 13760 1
+ 13376 5
= 13762 1
+ 7194 1
+ 17 117
+ 13765 1
= 13766 7897
spec 1966 17 1967
spec 13767 1 13768
= 13762 13
spec 4928 5 4929
refl 19
law 13772
subst 13770 18 7194 13771 13773
subst 13763 13764 31 13769 13774
= 1 13762
+ 13376 1
= 13777 7896
spec 2171 5 2172
spec 13778 1 13779
subst 13776 19 20 13780 13773
subst 13761 19 31 13775 13781
gen 13782
gen 13783
gen 13784
mp 35 13759 13785
intro 13786
+ 17 13
+ 140 17
= 1 13789
spec 2171 1 2172
spec 1965 5 13791
refl 26
law 13793
subst 13790 26 13788 13792 13794
= 13760 118
refl 20
law 13797
subst 13796 8 13 7431 13798
subst 13761 13788 26 13795 13799
subst 13763 20 26 13800 13780
gen 13801
gen 13802
gen 13803
mp 30 13787 13804
intro 13805
+ 18 198
+ 17 12508
= 13807 13808
imp 21 13809
all 13810
+ 8 0
+ 5 9799
= 13812 13813
ind 21
+ 18 0
= 13816 1
= 18 25
= 1 2029
refl 9799
law 13820
subst 13819 9799 1 9803 13821
refl 8
law 13823
subst 13818 1 9799 13822 13824
add0 8
law 13826
subst 13817 8 13813 13825 13827
mp 13814 13815 13828
+ 13376 6
= 13830 1
s 19
s 13762
= 13833 1
s 20
s 13760
= 13836 1
+ 17 9
+ 117 13447
= 13839 118
= 1 12522
subst 13841 12508 9 13496 12535
refl 13838
law 13843
subst 13840 9 12508 13842 13844
= 1 13839
addS 17 8
law 13847
subst 13846 13838 13835 13848 13844
subst 13837 13838 13808 13845 13849
= 13833 198
refl 13832
law 13852
subst 13851 19 20 1135 13853
subst 13834 13835 13808 13850 13854
addS 18 1
law 13856
subst 13831 13832 13808 13855 13857
intro 13858
gen 13859
mp 13811 13829 13860
gen 13861
gen 13862
mp 24 13806 13863
intro 13864
= 12508 9762
imp 14 13866
all 13867
= 9799 2
ind 14
+ 0 5
= 1 13871
refl 2
law 13873
subst 13872 2 1 13275 13874
subst 13253 1 2 13875 9803
mp 13869 13870 13876
= 13447 1
s 13
= 1 9765
spec 11 1 1135
spec 10 5 13881
subst 13880 9762 13879 13882 9815
= 13447 198
refl 9
law 13885
subst 13884 8 13 1135 13886
subst 13878 13879 9762 13883 13887
subst 12523 9 9762 13888 13496
intro 13889
gen 13890
mp 13868 13877 13891
gen 13892
mp 16 13865 13893
intro 13894
+ 6 198
s 12508
= 13896 13897
imp 10 13898
all 13899
+ 198 0
= 13901 9800
ind 10
+ 6 0
= 13904 1
subst 12459 1 9799 13822 12484
add0 198
law 13907
subst 13905 198 9800 13906 13908
mp 13902 13903 13909
+ 173 6
= 13911 1
s 7
s 9768
= 13914 1
s 9
s 13447
= 13917 198
refl 13916
law 13919
subst 13918 9 12508 13842 13920
= 13914 198
refl 13913
law 13923
subst 13922 7 9 1135 13924
subst 13915 13916 13897 13921 13925
addS 6 1
law 13927
subst 13912 13913 13897 13926 13928
intro 13929
gen 13930
mp 13900 13910 13931
gen 13932
mp 12 13895 13933
intro 13934
+ 0 198
= 13936 198
imp 3 13937
all 13938
+ 0 0
= 13940 0
ind 3
add0 0
law 13943
mp 13941 13942 13944
+ 0 6
= 13946 1
s 2
s 13871
= 13949 198
refl 13948
law 13951
subst 13950 2 1 1135 13952
addS 0 1
law 13954
subst 13947 13948 198 13953 13955
intro 13956
gen 13957
mp 13939 13945 13958
mp 4 13935 13959"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, ((n0 + n2) = n1)) → (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n0 * n3) = n2)))))))) :=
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
