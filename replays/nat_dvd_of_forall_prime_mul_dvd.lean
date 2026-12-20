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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
v n3
= 11 26
imp 27 7
all 28
imp 29 7
* 5 26
* 31 3
= 32 12
imp 33 7
all 34
imp 35 7
imp 30 36
imp 25 37
all 38
* 12 3
= 40 5
imp 41 7
all 42
imp 43 7
imp 39 44
all 45
all 46"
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
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
imp 188 123
all 231
all 232
s 51
+ 234 1
= 235 5
imp 236 89
all 237
imp 238 89
= 59 17
imp 240 89
all 241
imp 242 89
= 1 51
imp 244 89
= 1 5
imp 245 246
imp 243 247
all 248
imp 249 89
imp 239 250
imp 251 89
imp 252 89
imp 246 89
imp 254 89
imp 245 255
imp 256 89
imp 257 89
imp 243 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 253 263
imp 239 264
all 265
= 48 5
imp 267 89
all 268
imp 269 89
imp 270 206
all 271
= 70 5
imp 273 89
all 274
imp 275 89
= 5 0
imp 277 89
imp 207 278
imp 276 279
all 280
all 281
+ 51 1
= 283 5
imp 284 89
all 285
imp 286 89
= 25 69
imp 288 89
all 289
imp 290 89
imp 287 291
all 292
all 293
imp 207 123
imp 276 295
all 296
all 297
= 7 17
imp 299 89
all 300
imp 301 89
imp 302 89
imp 239 303
imp 304 89
imp 305 89
imp 243 306
imp 307 89
imp 308 89
all 309
imp 310 89
imp 253 311
imp 239 312
all 313
* 127 1
= 315 17
imp 316 89
all 317
imp 318 89
= 315 5
imp 320 89
all 321
imp 322 89
imp 276 323
imp 319 324
all 325
all 326
all 327
* 0 0
+ 329 1
= 330 0
imp 331 89
all 332
imp 333 89
* 51 51
= 283 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 334 340
imp 341 89
imp 215 302
all 343
all 344
imp 201 89
imp 346 219
all 347
all 348
* 5 5
s 350
+ 351 1
* 6 6
= 352 353
imp 354 89
all 355
imp 356 89
all 357
+ 350 1
= 359 350
imp 360 89
all 361
imp 362 89
imp 357 89
imp 363 364
imp 365 89
all 366
= 359 17
imp 368 89
all 369
imp 370 89
= 184 353
imp 372 89
all 373
imp 374 89
imp 375 89
imp 371 376
imp 377 89
s 127
= 359 379
imp 380 89
all 381
imp 382 89
s 379
+ 384 1
= 385 353
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
imp 392 89
all 393
imp 394 89
imp 378 395
all 396
all 397
imp 378 89
all 399
imp 400 89
all 401
= 5 51
imp 403 89
imp 202 253
imp 404 405
imp 276 406
all 407
all 408
= 235 17
imp 410 89
all 411
imp 412 89
imp 201 253
imp 413 414
imp 276 415
all 416
all 417
s 142
+ 419 1
= 420 127
imp 421 89
all 422
imp 423 89
= 283 17
imp 425 89
all 426
imp 427 89
s 161
+ 429 1
= 430 163
imp 431 89
all 432
imp 433 89
imp 123 434
imp 428 435
imp 424 436
all 437
all 438
all 439
all 440
= 7 350
imp 442 89
all 443
imp 444 89
imp 239 445
all 446
imp 378 302
imp 413 448
all 449
all 450
all 448
imp 239 452
all 453
* 17 17
+ 455 1
= 456 127
imp 457 89
all 458
imp 459 89
= 359 127
imp 461 89
all 462
imp 463 89
+ 379 1
= 465 353
imp 466 89
all 467
imp 468 89
imp 469 89
imp 464 470
imp 471 89
imp 472 123
imp 460 473
all 474
all 475
all 476
all 473
imp 243 89
imp 478 479
imp 239 480
all 481
imp 482 89
imp 239 483
imp 484 89
imp 252 485
imp 485 252
imp 487 89
imp 486 488
imp 489 89
all 490
= 59 127
imp 492 89
all 493
imp 494 89
imp 495 89
imp 219 496
imp 239 497
all 498
= 1 17
imp 245 500
imp 495 501
all 502
imp 503 89
imp 413 504
imp 505 89
imp 499 506
imp 375 507
imp 413 508
all 509
all 510
= 235 234
imp 512 89
all 513
imp 514 89
= 59 234
imp 516 89
all 517
imp 518 89
= 1 234
imp 245 520
imp 519 521
all 522
imp 523 89
imp 515 524
imp 525 89
imp 252 479
imp 527 89
imp 528 89
all 529
imp 530 89
imp 245 531
all 532
hyp
imp 252 496
imp 535 89
imp 536 89
all 537
spec 532 5 534
mp 404 539 534
* 5 127
* 541 1
= 542 17
imp 543 89
all 544
imp 545 89
= 315 541
imp 547 89
all 548
imp 549 89
* 142 1
* 17 142
= 551 552
imp 553 89
all 554
imp 555 89
* 552 1
= 557 5
imp 558 89
all 559
imp 560 89
= 551 5
imp 562 89
all 563
imp 564 89
imp 561 565
imp 556 566
v n5
* 568 1
= 569 17
imp 570 89
all 571
imp 572 89
= 569 5
imp 574 89
all 575
imp 576 89
imp 276 577
imp 573 578
all 579
* 1 17
spec 327 17 534
spec 580 581 582
spec 567 5 583
= 70 581
spec 548 1 534
* 1 127
= 315 587
spec 66 17 534
spec 588 1 589
mp 585 586 590
intro 591
mp 550 584 592
= 59 142
imp 594 89
all 595
imp 596 89
* 5 142
* 598 1
= 599 127
imp 600 89
all 601
imp 602 89
imp 597 603
imp 252 604
spec 605 1 534
mp 252 606 534
mp 495 607 534
mp 546 593 608
intro 609
mp 495 534 534
intro 611
intro 612
mp 535 534 613
intro 614
dne 615
mp 495 610 616
intro 617
mp 252 534 534
intro 619
intro 620
mp 535 534 621
intro 622
dne 623
mp 252 618 624
intro 625
mp 536 626 534
mp 319 534 627
intro 628
gen 629
mp 538 540 630
intro 631
dne 632
mp 276 534 633
intro 634
refl 5
law 636
subst 500 5 51 534 637
spec 97 1 534
subst 243 51 5 638 639
mp 276 534 640
intro 641
mp 404 635 642
intro 643
dne 644
intro 645
gen 646
gen 647
intro 648
imp 302 532
all 650
all 651
= 7 6
imp 653 89
all 654
imp 655 89
= 7 183
imp 657 89
all 658
imp 659 89
imp 660 532
spec 651 208 534
spec 661 1 662
spec 107 208 534
mp 656 663 664
gen 665
intro 666
all 661
imp 651 668
all 669
= 7 0
imp 671 89
all 672
imp 673 89
imp 674 532
all 675
ind 651
spec 196 1 534
= 184 0
imp 679 89
all 680
imp 681 89
imp 112 201
imp 682 683
= 465 17
imp 685 89
all 686
imp 687 89
= 465 5
imp 689 89
all 690
imp 691 89
imp 123 692
imp 688 693
all 694
spec 140 208 534
spec 695 0 696
spec 684 1 697
mp 674 698 534
spec 112 1 534
mp 112 699 700
mp 195 678 701
intro 702
dne 703
intro 704
gen 705
mp 676 677 706
spec 313 1 534
= 51 1
imp 709 89
imp 710 239
imp 287 711
spec 225 51 534
spec 712 1 713
= 0 1
imp 715 89
imp 716 287
imp 112 717
spec 225 0 534
spec 718 1 719
mp 112 720 700
refl 0
law 722
subst 206 0 1 534 723
mp 206 534 724
intro 725
mp 716 721 726
mp 287 714 727
refl 51
law 729
subst 244 51 1 534 730
mp 244 534 731
intro 732
mp 710 728 733
mp 239 708 734
mp 253 735 534
imp 538 89
= 7 127
imp 738 89
all 739
imp 740 89
imp 741 532
spec 742 1 534
mp 302 743 534
imp 239 710
spec 204 51 534
spec 745 1 746
mp 239 747 534
refl 1
law 749
subst 246 1 51 534 750
mp 709 748 751
intro 752
mp 245 744 753
imp 597 89
imp 252 755
imp 756 89
imp 757 89
all 758
imp 759 89
spec 758 1 534
= 70 127
imp 762 89
all 763
imp 764 89
imp 323 276
imp 765 766
spec 327 1 534
spec 326 5 768
spec 767 17 769
mp 243 770 534
mp 765 771 534
mp 495 619 772
intro 773
mp 536 761 774
intro 775
intro 776
mp 243 534 534
intro 778
intro 779
mp 527 534 780
intro 781
dne 782
mp 243 777 783
intro 784
mp 527 534 621
intro 786
dne 787
mp 252 785 788
intro 789
mp 528 790 534
mp 760 534 791
intro 792
gen 793
mp 530 754 794
intro 795
dne 796
intro 797
mp 302 534 534
intro 799
intro 800
mp 304 534 801
intro 802
dne 803
mp 302 798 804
intro 805
mp 239 534 534
intro 807
intro 808
mp 304 534 809
intro 810
dne 811
mp 239 806 812
intro 813
mp 305 534 534
intro 815
intro 816
mp 307 534 817
intro 818
dne 819
mp 305 814 820
intro 821
mp 307 534 780
intro 823
dne 824
mp 243 822 825
intro 826
mp 308 827 534
mp 737 534 828
intro 829
gen 830
mp 310 736 831
intro 832
dne 833
mp 531 534 834
intro 835
imp 92 89
imp 252 837
imp 838 89
spec 529 1 534
spec 92 1 534
mp 92 619 841
intro 842
mp 839 840 843
intro 844
mp 531 534 845
intro 846
mp 253 836 847
intro 848
dne 849
mp 531 534 850
intro 851
* 234 1
= 853 5
imp 854 89
all 855
imp 856 89
imp 857 89
imp 526 858
imp 859 89
spec 529 234 534
mp 526 534 534
subst 246 1 0 534 750
spec 102 234 534
subst 857 0 1 863 864
mp 857 862 865
intro 866
mp 860 861 867
intro 868
mp 531 534 869
intro 870
mp 207 852 871
intro 872
dne 873
intro 874
intro 875
= 7 142
imp 877 89
all 878
imp 879 89
imp 880 532
spec 881 1 534
= 25 127
imp 883 89
all 884
imp 885 89
= 184 127
imp 887 89
all 888
imp 889 89
imp 136 201
imp 890 891
spec 695 5 696
spec 892 17 893
mp 302 894 534
= 184 379
imp 896 89
all 897
imp 898 89
= 465 6
imp 900 89
all 901
imp 902 89
imp 903 136
spec 232 5 534
spec 904 17 905
mp 899 906 534
mp 886 895 907
mp 741 882 908
intro 909
gen 910
mp 651 876 911
intro 912
gen 913
intro 914
gen 915
mp 670 707 916
mp 652 667 917
mp 533 649 918
intro 919
= 8 51
imp 921 89
all 922
imp 923 89
imp 519 89
imp 924 925
imp 239 926
all 927
s 234
+ 929 1
* 234 234
= 930 931
imp 932 89
all 933
imp 934 89
= 930 353
imp 936 89
all 937
imp 938 89
imp 219 925
imp 239 940
all 941
imp 942 526
imp 939 943
imp 515 944
spec 510 234 534
spec 945 51 946
+ 234 0
= 948 234
spec 513 0 534
= 948 1
+ 51 51
= 1 952
= 952 1
+ 51 0
s 955
= 956 208
add0 51
law 958
refl 956
law 960
subst 957 955 51 959 961
addS 51 0
law 963
subst 954 956 234 962 964
refl 952
law 966
subst 953 952 234 965 967
refl 234
law 969
subst 520 234 952 968 970
+ 952 0
add0 952
law 973
+ 1 0
= 948 975
refl 948
law 977
subst 976 234 952 968 978
subst 951 972 952 974 979
subst 951 952 234 971 980
mp 949 950 981
intro 982
mp 515 947 983
+ 929 51
= 985 931
spec 933 51 534
= 985 1
+ 51 952
+ 51 989
= 1 931
= 931 1
* 952 952
= 993 1
+ 952 952
+ 952 1
+ 51 283
= 996 997
+ 51 5
+ 999 1
+ 51 8
= 1000 1001
all 1002
spec 23 51 534
spec 1003 51 1004
spec 998 952 1005
* 51 952
+ 1007 1007
= 1008 1
+ 952 1007
= 1010 996
= 1007 1
+ 335 335
= 1013 1
+ 51 335
= 1015 283
spec 56 51 534
refl 1015
law 1018
subst 1016 335 51 1017 1019
+ 1 335
= 1013 1021
refl 1013
law 1023
subst 1022 335 51 1017 1024
subst 1014 1015 952 1020 1025
* 51 283
+ 335 55
= 1027 1028
* 51 8
* 51 5
+ 1031 55
= 1030 1032
all 1033
spec 74 51 534
spec 1034 51 1035
spec 1029 51 1036
subst 1012 1013 952 1026 1037
refl 1010
law 1039
subst 1011 1007 952 1038 1040
+ 1 1007
= 1008 1042
refl 1008
law 1044
subst 1043 1007 952 1038 1045
subst 1009 1010 995 1041 1046
* 952 1
+ 55 55
= 1048 1049
* 999 1
+ 55 59
= 1051 1052
all 1053
spec 80 51 534
spec 1054 51 1055
spec 1050 952 1056
subst 994 1008 995 1047 1057
subst 994 995 990 1006 1058
* 952 234
= 1060 1048
refl 1060
law 1062
subst 1061 234 952 968 1063
* 1 234
= 931 1065
refl 931
law 1067
subst 1066 234 952 968 1068
subst 992 1060 993 1064 1069
subst 992 993 990 1059 1070
subst 991 931 990 1071 1068
+ 989 51
= 1073 1
+ 952 51
+ 51 1075
= 1076 283
spec 998 51 1005
refl 1076
law 1079
subst 1077 1075 989 1078 1080
+ 989 1
+ 51 996
= 1082 1083
spec 1003 952 1004
spec 1084 51 1085
subst 1074 1076 990 1081 1086
+ 1 51
= 985 1088
= 929 1
s 952
= 1 1075
= 1075 1
s 972
= 1094 208
refl 1094
law 1096
subst 1095 972 952 974 1097
addS 952 0
law 1099
subst 1093 1094 1091 1098 1100
refl 1075
law 1102
subst 1092 1075 1091 1101 1103
= 929 208
refl 929
law 1106
subst 1105 234 952 968 1107
subst 1090 1091 1075 1104 1108
subst 1090 1075 989 1078 1109
refl 985
law 1111
subst 1089 929 989 1110 1112
subst 988 1073 990 1087 1113
subst 988 990 931 1072 1114
mp 986 987 1115
intro 1116
mp 935 984 1117
= 235 51
imp 1119 89
all 1120
imp 1121 89
spec 196 51 534
imp 123 239
imp 413 1124
all 1125
spec 140 234 534
spec 1126 1 1127
spec 1125 51 1128
mp 239 1129 534
mp 924 1130 534
mp 1122 1123 1131
intro 1132
intro 1133
intro 1134
gen 1135
mp 928 1118 1136
mp 526 920 1137
intro 1138
= 359 142
imp 1140 89
all 1141
imp 1142 89
= 420 353
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1143 1148
imp 1149 89
imp 1150 123
all 1151
imp 1152 496
imp 239 1153
all 1154
imp 1155 89
imp 413 1156
imp 1157 89
imp 506 1158
imp 1158 506
imp 1160 89
imp 1159 1161
spec 490 5 534
mp 1160 534 534
intro 1164
intro 1165
mp 1162 1163 1166
intro 1167
dne 1168
mp 413 534 534
= 8 127
imp 1171 89
all 1172
imp 1173 89
imp 1174 755
imp 239 1175
spec 1176 1 534
mp 239 1177 534
imp 692 89
imp 1179 1174
spec 348 5 534
spec 1180 1 1181
imp 1150 89
all 1183
spec 401 17 534
= 420 142
imp 1186 89
all 1187
imp 1188 89
spec 196 127 534
* 379 379
+ 1191 1
= 1192 142
imp 1193 89
all 1194
imp 1195 89
= 420 1191
imp 1197 89
all 1198
imp 1199 89
s 568
+ 1201 1
* 419 419
= 1202 1203
imp 1204 89
all 1205
imp 1206 89
+ 1203 1
= 1208 5
imp 1209 89
all 1210
imp 1211 89
= 1202 5
imp 1213 89
all 1214
imp 1215 89
imp 1212 1216
imp 1207 1217
v n6
s 1219
+ 1220 1
= 1221 17
imp 1222 89
all 1223
imp 1224 89
= 1221 5
imp 1226 89
all 1227
imp 1228 89
imp 123 1229
imp 1225 1230
all 1231
* 183 183
spec 140 379 534
spec 1232 1233 1234
spec 1218 127 1235
mp 1200 1236 534
= 1192 350
imp 1238 89
all 1239
imp 1240 89
= 1208 455
imp 1242 89
all 1243
imp 1244 89
= 456 5
imp 1246 89
all 1247
imp 1248 89
imp 1249 1212
imp 1245 1250
* 1201 1201
+ 1252 1
= 1253 17
imp 1254 89
all 1255
imp 1256 89
= 1253 5
imp 1258 89
all 1259
imp 1260 89
imp 123 1261
imp 1257 1262
all 1263
* 1 1
spec 140 1233 534
spec 1264 1265 1266
spec 1251 127 1267
= 420 17
imp 1269 89
all 1270
imp 1271 89
= 420 5
imp 1273 89
all 1274
imp 1275 89
= 1208 69
imp 1277 89
all 1278
imp 1279 89
imp 1276 1280
imp 1272 1281
= 1202 127
imp 1283 89
all 1284
imp 1285 89
* 1201 17
+ 1287 1
= 1288 163
imp 1289 89
all 1290
imp 1291 89
imp 123 1292
imp 1286 1293
all 1294
= 1221 127
imp 1296 89
all 1297
imp 1298 89
* 1220 17
+ 1300 1
= 1301 163
imp 1302 89
all 1303
imp 1304 89
imp 123 1305
imp 1299 1306
all 1307
all 1308
spec 172 183 534
spec 1309 1 1310
spec 1295 183 1311
spec 1282 1 1312
imp 136 1276
imp 424 1314
= 1202 17
imp 1316 89
all 1317
imp 1318 89
imp 123 1216
imp 1319 1320
all 1321
spec 140 183 534
spec 1322 5 1323
spec 1315 1 1324
mp 688 1325 534
= 359 568
imp 1327 89
all 1328
imp 1329 89
= 1202 353
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1330 1335
imp 1336 89
imp 1337 136
spec 1338 1 534
mp 1150 1339 534
mp 123 1326 1340
mp 692 1313 1341
mp 692 1342 1341
mp 1241 1268 1343
mp 1143 534 534
intro 1345
intro 1346
mp 1149 534 1347
intro 1348
dne 1349
mp 1143 1344 1350
mp 1196 1237 1351
mp 1189 1190 1352
mp 89 534 1353
intro 1354
gen 1355
mp 1184 1185 1356
intro 1357
dne 1358
intro 1359
mp 346 1182 1360
mp 219 1178 1361
mp 495 1362 534
intro 1363
intro 1364
intro 1365
gen 1366
mp 1155 1170 1367
intro 1368
mp 1158 1169 1369
intro 1370
intro 1371
intro 1372
gen 1373
gen 1374
mp 511 1139 1375
intro 1376
mp 251 534 809
intro 1378
dne 1379
mp 239 534 1380
imp 472 89
all 1382
spec 401 5 534
= 235 127
imp 1385 89
all 1386
imp 1387 89
= 1 127
imp 245 1389
imp 597 1390
all 1391
imp 1392 89
imp 1388 1393
imp 1394 89
imp 692 253
imp 1388 1396
imp 323 1397
spec 417 5 534
spec 1398 17 1399
mp 765 1400 534
mp 413 1401 534
= 465 183
imp 1403 89
all 1404
imp 1405 89
imp 201 692
imp 1406 1407
imp 123 1276
imp 1272 1409
all 1410
spec 140 6 534
spec 1411 208 1412
spec 1408 17 1413
imp 136 903
spec 190 5 534
spec 1415 1 1416
imp 1150 136
spec 1418 1 534
mp 472 1419 534
mp 123 1417 1420
mp 188 1414 1421
imp 1150 880
spec 453 17 534
mp 1388 534 534
intro 1425
intro 1426
mp 1394 534 1427
intro 1428
dne 1429
mp 1388 1424 1430
spec 1423 1 1431
mp 472 1432 534
mp 741 1422 1433
mp 890 1402 1434
mp 1395 1435 534
mp 89 534 1436
intro 1437
gen 1438
mp 1383 1384 1439
intro 1440
dne 1441
intro 1442
intro 1443
intro 1444
gen 1445
mp 482 1381 1446
intro 1447
intro 1448
mp 486 534 1449
mp 239 708 534
mp 253 1451 534
imp 1337 123
all 1453
imp 1454 755
imp 239 1455
spec 1456 1 534
= 17 0
imp 1458 89
spec 281 1 534
spec 280 17 1460
= 64 17
spec 493 5 534
* 5 17
= 1464 1
= 1 69
spec 66 5 534
spec 585 1 1467
refl 59
law 1469
subst 1466 59 64 1468 1470
subst 1465 59 17 534 1471
mp 1462 1463 1472
intro 1473
mp 495 1461 1474
= 0 17
= 283 127
imp 1477 89
all 1478
imp 1479 89
imp 287 716
spec 204 0 534
spec 1481 17 1482
= 283 234
imp 1484 89
all 1485
imp 1486 89
imp 239 287
imp 1487 1488
imp 123 287
imp 428 1490
all 1491
spec 140 51 534
spec 1492 234 1493
spec 1489 17 1494
spec 117 51 534
mp 1487 1495 1496
mp 1388 1497 534
mp 1480 1483 1498
refl 17
law 1500
subst 1389 17 0 534 1501
mp 1476 1499 1502
intro 1503
mp 1459 1475 1504
mp 206 1505 724
intro 1506
mp 716 721 1507
mp 287 714 1508
= 5 17
= 17 1
imp 1511 89
imp 692 1512
spec 204 5 534
spec 1513 17 1514
mp 890 1515 534
= 70 17
spec 53 5 534
subst 1517 51 1 751 1518
subst 1466 59 5 1519 1470
subst 1511 59 17 534 1520
mp 1510 1516 1521
intro 1522
mp 244 1523 731
intro 1524
mp 710 1509 1525
mp 239 1457 1526
= 456 142
imp 1528 89
all 1529
imp 1530 89
* 127 127
+ 1532 1
= 1533 568
imp 1534 89
all 1535
imp 1536 89
imp 1537 1338
= 456 1219
imp 1539 89
all 1540
imp 1541 89
= 359 1219
imp 1543 89
all 1544
imp 1545 89
= 1221 353
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1546 1551
imp 1552 89
imp 1553 123
imp 1542 1554
all 1555
spec 476 127 534
spec 1556 5 1557
spec 1538 1 1558
* 127 17
+ 1560 1
= 1561 142
imp 1562 89
all 1563
imp 1564 89
= 456 1560
imp 1566 89
all 1567
imp 1568 89
* 142 127
= 1533 1570
imp 1571 89
all 1572
imp 1573 89
+ 1570 1
= 1575 5
imp 1576 89
all 1577
imp 1578 89
= 1533 5
imp 1580 89
all 1581
imp 1582 89
imp 1579 1583
imp 1574 1584
* 142 142
+ 1586 1
= 1587 17
imp 1588 89
all 1589
imp 1590 89
= 1587 5
imp 1592 89
all 1593
imp 1594 89
imp 123 1595
imp 1591 1596
all 1597
spec 140 350 534
spec 1598 69 1599
spec 1585 127 1600
= 25 17
imp 1602 89
all 1603
imp 1604 89
= 128 142
imp 1606 89
all 1607
imp 1608 89
* 142 5
= 1533 1610
imp 1611 89
all 1612
imp 1613 89
imp 136 1614
imp 1609 1615
= 143 568
imp 1617 89
all 1618
imp 1619 89
* 568 5
= 162 1621
imp 1622 89
all 1623
imp 1624 89
imp 123 1625
imp 1620 1626
all 1627
+ 568 1
= 1629 127
imp 1630 89
all 1631
imp 1632 89
* 568 17
+ 1634 1
= 1635 163
imp 1636 89
all 1637
imp 1638 89
imp 123 1639
imp 1633 1640
all 1641
all 1642
spec 172 5 534
spec 1643 17 1644
spec 1628 5 1645
spec 1616 5 1646
imp 132 89
= 143 5
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
= 8 142
imp 1654 89
all 1655
imp 1656 89
imp 1653 1657
spec 221 17 534
spec 1658 5 1659
mp 1648 1660 534
mp 886 1647 1661
spec 107 5 534
mp 1605 1662 1663
mp 1569 1601 1664
= 69 127
= 1560 1
imp 1667 1579
spec 125 69 534
spec 1668 127 1669
mp 1666 1670 534
mp 1565 1665 1671
mp 1531 1559 1672
mp 1150 1673 534
intro 1674
gen 1675
mp 1152 1527 1676
mp 495 1677 1474
mp 89 534 1678
intro 1679
all 1418
spec 1456 5 534
mp 413 1682 534
= 1533 142
imp 1684 89
all 1685
imp 1686 89
= 1587 568
imp 1688 89
all 1689
imp 1690 89
imp 1337 1652
imp 1691 1692
spec 1556 17 1557
spec 1693 1 1694
= 1533 1560
imp 1696 89
all 1697
imp 1698 89
= 1587 1570
imp 1700 89
all 1701
imp 1702 89
imp 1579 1595
imp 1703 1704
* 568 568
+ 1706 1
= 1707 17
imp 1708 89
all 1709
imp 1710 89
= 1707 5
imp 1712 89
all 1713
imp 1714 89
imp 123 1715
imp 1711 1716
all 1717
spec 140 455 534
spec 1718 69 1719
spec 1705 127 1720
= 128 127
imp 1722 89
all 1723
imp 1724 89
= 143 142
imp 1726 89
all 1727
imp 1728 89
= 1587 1610
imp 1730 89
all 1731
imp 1732 89
imp 1652 1733
imp 1729 1734
= 1629 568
imp 1736 89
all 1737
imp 1738 89
= 1635 1621
imp 1740 89
all 1741
imp 1742 89
imp 123 1743
imp 1739 1744
all 1745
+ 1219 1
= 1747 127
imp 1748 89
all 1749
imp 1750 89
* 1219 17
+ 1752 1
= 1753 163
imp 1754 89
all 1755
imp 1756 89
imp 123 1757
imp 1751 1758
all 1759
all 1760
spec 172 17 534
spec 1761 17 1762
spec 1746 17 1763
spec 1735 5 1764
spec 107 17 534
mp 1725 1765 1766
mp 132 1767 534
mp 1699 1721 1768
mp 1565 1769 1671
mp 1687 1695 1770
mp 1150 1771 534
intro 1772
gen 1773
mp 1681 1683 1774
mp 765 1775 534
mp 89 534 1776
intro 1777
mp 215 1680 1778
intro 1779
dne 1780
mp 89 534 1781
intro 1782
gen 1783
mp 242 534 1784
intro 1785
dne 1786
intro 1787
mp 302 1788 804
intro 1789
mp 239 1790 812
intro 1791
mp 305 1792 820
intro 1793
mp 243 1794 825
intro 1795
mp 308 1796 534
mp 89 534 1797
intro 1798
gen 1799
mp 310 1452 1800
intro 1801
dne 1802
intro 1803
dne 1804
intro 1805
mp 482 534 534
intro 1807
intro 1808
mp 484 534 1809
intro 1810
dne 1811
mp 482 1806 1812
intro 1813
mp 484 534 809
intro 1815
dne 1816
mp 239 1814 1817
intro 1818
mp 485 1819 534
intro 1820
mp 487 1450 1821
intro 1822
gen 1823
mp 491 1377 1824
intro 1825
spec 348 1 534
spec 347 5 1827
= 465 127
imp 1829 89
all 1830
imp 1831 89
spec 196 17 534
+ 353 1
= 1834 127
imp 1835 89
all 1836
imp 1837 89
= 420 1233
imp 1839 89
all 1840
imp 1841 89
+ 1233 1
= 1843 5
imp 1844 89
all 1845
imp 1846 89
imp 1847 1276
imp 1842 1848
* 208 208
spec 1322 1850 1323
spec 1849 17 1851
mp 469 534 534
intro 1853
intro 1854
mp 471 534 1855
intro 1856
dne 1857
mp 469 1852 1858
= 1834 455
imp 1860 89
all 1861
imp 1862 89
= 1843 1532
imp 1864 89
all 1865
imp 1866 89
imp 1583 1847
imp 1867 1868
= 1192 17
imp 1870 89
all 1871
imp 1872 89
= 1192 5
imp 1874 89
all 1875
imp 1876 89
imp 123 1877
imp 1873 1878
all 1879
spec 140 1850 534
spec 1880 350 1881
spec 1869 17 1882
= 1843 163
imp 1884 89
all 1885
imp 1886 89
imp 201 1887
imp 890 1888
= 465 142
imp 1890 89
all 1891
imp 1892 89
* 379 17
+ 1894 1
= 1895 1610
imp 1896 89
all 1897
imp 1898 89
imp 123 1899
imp 1893 1900
all 1901
* 419 17
+ 1903 1
= 1904 163
imp 1905 89
all 1906
imp 1907 89
imp 123 1908
imp 424 1909
all 1910
all 1911
spec 172 208 534
spec 1912 5 1913
spec 1902 208 1914
spec 1889 5 1915
mp 302 1916 534
mp 302 1917 534
mp 1863 1883 1918
mp 460 1919 534
mp 1838 1859 1920
mp 1832 1833 1921
intro 1922
mp 303 1828 1923
intro 1924
intro 1925
gen 1926
gen 1927
gen 1928
mp 477 1826 1929
intro 1930
imp 472 741
imp 1388 1932
spec 450 5 534
spec 1933 1 1934
mp 413 1935 534
mp 378 1936 534
intro 1937
gen 1938
intro 1939
gen 1940
mp 454 1931 1941
intro 1942
imp 136 89
imp 1944 741
spec 344 5 534
spec 1945 1 1946
= 184 17
imp 1948 89
all 1949
imp 1950 89
spec 196 5 534
= 456 17
imp 1953 89
all 1954
imp 1955 89
= 184 455
imp 1957 89
all 1958
imp 1959 89
= 465 1532
imp 1961 89
all 1962
imp 1963 89
imp 1583 692
imp 1964 1965
spec 1411 350 1412
spec 1966 5 1967
spec 446 5 534
mp 413 1969 534
mp 1960 1968 1970
= 456 350
imp 1972 89
all 1973
imp 1974 89
= 1533 455
imp 1976 89
all 1977
imp 1978 89
imp 1249 1583
imp 1979 1980
spec 1598 1265 1599
spec 1981 5 1982
= 1533 69
imp 1984 89
all 1985
imp 1986 89
imp 136 1987
imp 132 1988
spec 1643 1 1644
spec 170 5 1990
spec 1989 1 1991
mp 123 1992 534
mp 123 1993 534
mp 1975 1983 1994
mp 371 534 534
intro 1996
intro 1997
mp 377 534 1998
intro 1999
dne 2000
mp 371 1995 2001
mp 1956 1971 2002
mp 1951 1952 2003
intro 2004
mp 215 1947 2005
intro 2006
intro 2007
gen 2008
gen 2009
mp 451 1943 2010
intro 2011
s 1031
+ 2013 1
= 2014 350
imp 2015 89
all 2016
imp 2017 89
= 7 2013
imp 2019 89
all 2020
imp 2021 89
* 51 17
s 2023
= 184 2024
imp 2025 89
all 2026
imp 2027 89
+ 2024 1
= 2029 5
imp 2030 89
all 2031
imp 2032 89
imp 2033 201
imp 2028 2034
s 55
spec 695 2036 696
spec 2035 1265 2037
= 208 2036
= 6 1
imp 2040 201
spec 125 208 534
spec 2041 2036 2042
= 1 2013
= 2013 1
spec 15 1 534
spec 14 51 2046
+ 5 51
= 1 2048
= 2048 1
s 975
+ 5 0
s 2052
= 2053 208
add0 1
law 2055
refl 2051
law 2057
subst 2054 975 1 2056 2058
addS 1 0
law 2060
subst 2050 2051 208 2059 2061
refl 1088
law 2063
subst 2049 1088 208 2062 2064
= 2013 208
spec 56 1 534
refl 2036
law 2068
subst 2066 55 1 2067 2069
subst 2045 208 1088 2065 2070
subst 2045 1088 283 2047 2071
subst 2044 2036 283 2072 2069
subst 2040 1088 283 2047 2065
subst 2040 283 2036 2073 2074
mp 2039 2043 2075
mp 2022 2038 2076
= 2029 455
imp 2078 89
all 2079
imp 2080 89
imp 1249 2033
imp 2081 2082
* 51 127
s 2084
+ 2085 1
= 2086 17
imp 2087 89
all 2088
imp 2089 89
= 2086 5
imp 2091 89
all 2092
imp 2093 89
imp 123 2094
imp 2090 2095
all 2096
spec 140 2036 534
spec 2097 1265 2098
spec 2083 1265 2099
= 2029 69
imp 2101 89
all 2102
imp 2103 89
imp 123 2104
imp 428 2105
imp 413 2106
= 2029 163
imp 2108 89
all 2109
imp 2110 89
imp 123 2111
imp 428 2112
imp 1388 2113
all 2114
all 2115
spec 440 51 534
spec 2116 1 2117
spec 2115 1 2118
spec 2107 1 2119
mp 239 2120 534
spec 1489 1 1494
mp 1487 2122 1496
mp 239 2123 534
mp 287 2121 2124
spec 107 1 534
mp 107 2125 2126
mp 2018 2100 2127
= 1265 1265
= 350 1
imp 2130 1249
spec 125 1265 534
spec 2131 1265 2132
refl 1265
law 2134
mp 2129 2133 2135
mp 363 2128 2136
mp 2018 2077 2137
intro 2138
gen 2139
mp 447 2012 2140
intro 2141
= 430 1903
imp 2143 89
all 2144
imp 2145 89
* 568 127
s 2147
+ 2148 1
* 1201 127
= 2149 2150
imp 2151 89
all 2152
imp 2153 89
+ 2150 1
= 2155 5
imp 2156 89
all 2157
imp 2158 89
= 2149 5
imp 2160 89
all 2161
imp 2162 89
imp 2159 2163
imp 2154 2164
* 1219 142
s 2166
+ 2167 1
= 2168 17
imp 2169 89
all 2170
imp 2171 89
= 2168 5
imp 2173 89
all 2174
imp 2175 89
imp 123 2176
imp 2172 2177
all 2178
* 379 5
s 163
spec 140 2181 534
spec 2179 2180 2182
spec 2165 70 2183
+ 161 51
+ 2185 1
= 2186 1903
imp 2187 89
all 2188
imp 2189 89
= 430 2185
imp 2191 89
all 2192
imp 2193 89
+ 2147 51
= 2149 2195
imp 2196 89
all 2197
imp 2198 89
+ 2195 1
= 2200 5
imp 2201 89
all 2202
imp 2203 89
imp 2204 2163
imp 2199 2205
+ 163 51
spec 2179 2207 2182
spec 2206 2180 2208
= 2181 2207
= 429 1
imp 2211 2163
spec 125 2181 534
spec 2212 2207 2213
+ 51 541
= 1 2185
= 2185 1
+ 541 51
+ 552 1
+ 1 552
= 2219 2220
spec 15 541 534
spec 2221 51 2222
= 2185 1088
* 1 142
= 551 2225
spec 66 127 534
spec 2226 5 2227
refl 2207
law 2229
subst 2224 163 541 2228 2230
subst 2217 2218 2215 2223 2231
subst 2216 2207 2215 2232 2230
s 541
+ 552 51
= 1 2235
= 2235 1
+ 541 0
s 2238
+ 552 0
s 2240
= 2241 208
add0 541
law 2243
refl 2239
law 2245
subst 2242 2238 541 2244 2246
addS 541 0
law 2248
subst 2237 2239 2234 2247 2249
refl 2218
law 2251
subst 2236 2218 2234 2250 2252
= 429 208
refl 2181
law 2255
subst 2254 163 541 2228 2256
subst 2211 2234 2218 2253 2257
subst 2211 2218 2215 2223 2258
subst 2211 2215 2207 2233 2259
mp 2210 2214 2260
mp 2194 2209 2261
+ 161 17
+ 2263 1
= 2264 1903
imp 2265 89
all 2266
imp 2267 89
= 2186 2263
imp 2269 89
all 2270
imp 2271 89
+ 2147 127
= 2200 2273
imp 2274 89
all 2275
imp 2276 89
+ 2273 1
= 2278 5
imp 2279 89
all 2280
imp 2281 89
imp 2282 2204
imp 2277 2283
+ 2166 51
+ 2285 1
= 2286 17
imp 2287 89
all 2288
imp 2289 89
= 2286 5
imp 2291 89
all 2292
imp 2293 89
imp 123 2294
imp 2290 2295
all 2296
+ 163 5
spec 140 2207 534
spec 2297 2298 2299
spec 2284 2180 2300
= 162 161
imp 2302 89
all 2303
imp 2304 89
+ 2147 1
= 2306 2147
imp 2307 89
all 2308
imp 2309 89
+ 2147 5
= 2200 2311
imp 2312 89
all 2313
imp 2314 89
imp 287 2315
imp 2310 2316
+ 2166 1
= 2318 2166
imp 2319 89
all 2320
imp 2321 89
+ 2166 17
+ 2323 1
+ 2166 5
= 2324 2325
imp 2326 89
all 2327
imp 2328 89
imp 123 2329
imp 2322 2330
all 2331
v n7
* 2333 568
+ 2334 1
= 2335 127
imp 2336 89
all 2337
imp 2338 89
+ 2334 17
+ 2340 1
= 2341 150
imp 2342 89
all 2343
imp 2344 89
imp 123 2345
imp 2339 2346
all 2347
all 2348
spec 159 163 534
spec 2349 163 2350
spec 2332 51 2351
spec 2317 5 2352
spec 107 163 534
mp 2305 2353 2354
mp 428 2355 534
mp 2272 2301 2356
= 2298 2180
= 2263 1
imp 2359 2282
spec 125 2298 534
spec 2360 2180 2361
+ 5 541
= 1 1903
= 1903 1
+ 51 127
* 2366 5
+ 51 142
* 2368 17
= 2369 1
+ 1031 163
+ 2023 161
= 2372 1
+ 5 163
+ 17 161
= 2375 25
refl 2374
law 2377
subst 2376 163 541 2228 2378
+ 1 161
= 2372 2380
spec 56 5 534
refl 2371
law 2383
subst 2381 1031 5 2382 2384
subst 2373 2374 2363 2379 2385
* 2368 1
+ 55 551
= 2387 2388
spec 1054 127 1055
spec 2389 5 2390
subst 2370 2371 2363 2386 2391
= 1903 581
= 419 1
+ 127 51
+ 1 142
= 143 2396
spec 15 127 534
spec 2397 51 2398
+ 142 51
= 1 2400
= 2400 1
+ 127 0
s 2403
+ 142 0
s 2405
= 2406 208
add0 127
law 2408
refl 2404
law 2410
subst 2407 2403 127 2409 2411
addS 127 0
law 2413
subst 2402 2404 379 2412 2414
refl 2395
law 2416
subst 2401 2395 379 2415 2417
subst 2394 2395 2366 2399 2418
refl 2180
law 2420
subst 2393 379 2366 2419 2421
subst 2365 2367 2363 2392 2422
subst 2364 2180 2363 2423 2421
+ 541 5
spec 2221 5 2222
= 2263 42
refl 2298
law 2428
subst 2427 163 541 2228 2429
subst 2359 2425 2363 2426 2430
subst 2359 2363 2180 2424 2431
mp 2358 2362 2432
mp 2268 2357 2433
mp 2190 2262 2434
mp 2146 2184 2435
= 1202 142
imp 2437 89
all 2438
imp 2439 89
= 2155 1610
imp 2441 89
all 2442
imp 2443 89
imp 136 2444
imp 2440 2445
= 1221 568
imp 2447 89
all 2448
imp 2449 89
= 1301 1621
imp 2451 89
all 2452
imp 2453 89
imp 123 2454
imp 2450 2455
all 2456
s 2333
+ 2458 1
= 2459 127
imp 2460 89
all 2461
imp 2462 89
* 2458 17
+ 2464 1
= 2465 163
imp 2466 89
all 2467
imp 2468 89
imp 123 2469
imp 2463 2470
all 2471
all 2472
spec 172 379 534
spec 2473 17 2474
spec 2457 5 2475
spec 2446 1 2476
mp 424 2477 534
mp 123 2478 534
mp 1908 2436 2479
intro 2480
intro 2481
intro 2482
gen 2483
gen 2484
gen 2485
gen 2486
mp 441 2142 2487
intro 2488
= 17 51
imp 2490 89
imp 1512 253
imp 2491 2492
imp 323 2493
spec 408 5 534
spec 2494 1 2495
mp 276 2496 534
= 51 5
spec 745 5 746
mp 413 2499 534
mp 2498 2500 638
intro 2501
mp 404 2497 2502
spec 1513 1 1514
mp 201 2504 534
mp 202 2503 2505
intro 2506
intro 2507
intro 2508
gen 2509
gen 2510
mp 418 2489 2511
intro 2512
mp 249 534 534
intro 2514
intro 2515
mp 251 534 2516
intro 2517
dne 2518
spec 248 5 2519
mp 276 2520 534
mp 404 2521 534
mp 119 534 2522
intro 2523
intro 2524
intro 2525
intro 2526
gen 2527
gen 2528
mp 409 2513 2529
intro 2530
= 359 183
imp 2532 89
all 2533
imp 2534 89
s 183
+ 2536 1
= 2537 353
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2535 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 401 2547
all 2548
= 359 0
imp 2550 89
all 2551
imp 2552 89
= 283 353
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2553 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
ind 401
spec 2561 0 534
mp 342 2565 534
intro 2566
mp 2563 2564 2567
= 359 419
imp 2569 89
all 2570
imp 2571 89
s 419
+ 2573 1
= 2574 353
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 472 2584
spec 397 5 534
spec 2585 1 2586
mp 378 2587 534
mp 395 534 2588
intro 2589
gen 2590
mp 400 534 2591
intro 2592
dne 2593
intro 2594
gen 2595
mp 2549 2568 2596
mp 402 2531 2597
intro 2598
= 1834 183
imp 2600 89
all 2601
imp 2602 89
s 6
* 2604 2604
= 2537 2605
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
imp 2603 2610
imp 2611 89
spec 393 208 534
* 2536 2536
= 7 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 1847 2619
imp 2620 89
= 8 1233
imp 2622 89
all 2623
imp 2624 89
= 353 1
imp 2625 2626
imp 1847 2627
spec 229 1850 534
spec 2628 6 2629
= 385 5
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
= 8 379
imp 2636 89
all 2637
imp 2638 89
imp 2635 2639
spec 348 6 534
spec 2640 1850 2641
mp 2542 2642 534
mp 2603 2630 2643
mp 375 534 534
intro 2645
intro 2646
mp 377 534 2647
intro 2648
dne 2649
mp 375 2644 2650
spec 366 208 534
subst 2621 1850 6 2651 2652
mp 2612 2613 2653
intro 2654
mp 395 534 2655
intro 2656
spec 393 1 534
= 25 183
imp 2659 89
all 2660
imp 2661 89
imp 136 1249
imp 460 2663
= 1533 17
imp 2665 89
all 2666
imp 2667 89
imp 123 1583
imp 2668 2669
all 2670
spec 140 1265 534
spec 2671 5 2672
spec 2664 6 2673
mp 371 2674 2001
spec 117 5 534
mp 2662 2675 2676
mp 2535 534 2677
mp 2541 2678 534
intro 2679
mp 2544 2658 2680
intro 2681
mp 395 534 2682
intro 2683
mp 2542 2657 2684
intro 2685
dne 2686
intro 2687
gen 2688
gen 2689
mp 398 2599 2690
intro 2691
spec 107 1265 534
mp 363 534 2693
spec 357 1 534
mp 357 2694 2695
intro 2696
gen 2697
mp 367 2692 2698
intro 2699
s 1265
+ 1 1
+ 2701 2702
= 2703 1850
spec 355 2702 534
+ 5 5
+ 351 2706
= 2707 1
+ 1 1265
+ 1 2709
+ 51 2710
= 1 353
* 283 283
* 999 999
= 2714 1
+ 283 2709
spec 1003 1 1004
spec 1002 2709 2717
* 1 283
+ 1027 2719
* 51 999
* 5 999
+ 2721 2722
= 2723 1
+ 283 2719
+ 999 2722
= 2726 1000
= 2722 1
+ 52 1265
* 5 51
+ 2730 350
+ 1 350
= 2731 2732
spec 53 1 534
refl 2729
law 2735
subst 2733 52 1 2734 2736
* 5 283
+ 2730 59
= 2738 2739
spec 74 1 534
spec 73 51 2741
spec 2740 1 2742
subst 2728 2729 2709 2737 2743
refl 2725
law 2745
subst 2727 2719 2709 2744 2746
+ 1 2722
= 2723 2748
= 2721 1
+ 335 1031
= 2751 1
+ 51 55
+ 51 1031
= 2754 283
refl 2753
law 2756
subst 2755 55 1 2067 2757
+ 1 1031
= 2751 2759
refl 1028
law 2761
subst 2760 335 51 1017 2762
subst 2752 2753 283 2758 2763
spec 1029 1 1036
subst 2750 1028 283 2764 2765
refl 2720
law 2767
subst 2749 1027 283 2766 2768
subst 2724 2725 2716 2747 2769
spec 1054 1 1055
spec 1053 283 2771
subst 2715 2720 2716 2770 2772
subst 2715 2716 2711 2718 2773
* 283 208
* 999 6
= 2776 1051
refl 2775
law 2778
subst 2777 208 283 2074 2779
* 1 6
= 353 2781
refl 1850
law 2783
subst 2782 208 283 2074 2784
subst 2626 2775 2713 2780 2785
subst 2626 2713 2711 2774 2786
subst 2712 1850 2711 2787 2784
+ 51 1265
+ 2789 2702
+ 51 350
+ 2791 2706
= 2792 1
+ 1265 2702
+ 51 2794
+ 350 2706
+ 51 2796
= 2797 283
= 2796 1
+ 1265 1
+ 1 2800
+ 350 5
+ 5 2802
= 2803 8
= 359 2732
spec 15 1265 534
spec 2805 1 2806
refl 2801
law 2808
subst 2804 2800 2709 2807 2809
+ 350 8
+ 5 359
= 2811 2812
+ 455 8
+ 5 456
= 2814 2815
all 2816
spec 34 1265 534
spec 2817 1 2818
spec 2813 1 2819
subst 2799 2801 2710 2810 2820
refl 2795
law 2822
subst 2798 2794 2710 2821 2823
+ 2791 1
+ 51 359
= 2825 2826
spec 1003 1265 1004
spec 2827 2702 2828
subst 2793 2795 2711 2824 2829
+ 1 2706
= 2707 2831
= 351 1
+ 1265 51
spec 2805 51 2806
+ 350 51
= 1 2836
= 2836 1
+ 1265 0
s 2839
+ 350 0
s 2841
= 2842 208
add0 1265
law 2844
refl 2840
law 2846
subst 2843 2839 1265 2845 2847
addS 1265 0
law 2849
subst 2838 2840 2701 2848 2850
refl 2834
law 2852
subst 2837 2834 2701 2851 2853
subst 2833 2834 2789 2835 2854
refl 2703
law 2856
subst 2832 2701 2789 2855 2857
subst 2708 2790 2711 2830 2858
subst 2708 2711 1850 2788 2859
mp 2704 2705 2860
intro 2861
gen 2862
mp 358 2700 2863
intro 2864
imp 219 89
spec 344 1 534
spec 343 5 2867
mp 2866 2868 534
mp 201 534 2869
intro 2870
dne 2871
intro 2872
gen 2873
gen 2874
mp 349 2865 2875
intro 2876
spec 225 1 534
spec 224 5 2878
imp 1944 1174
spec 221 5 534
spec 2880 1 2881
mp 215 2882 534
mp 219 2879 2883
imp 1511 136
spec 125 5 534
spec 2885 1 2886
subst 246 1 5 534 750
mp 119 2887 2888
mp 123 534 2889
intro 2890
mp 254 2884 2891
intro 2892
gen 2893
gen 2894
mp 345 2877 2895
intro 2896
+ 329 0
= 2898 0
spec 332 0 534
= 2898 1
+ 0 0
add0 0
law 2903
= 2898 975
mul0 0
law 2906
refl 2898
law 2908
subst 2905 329 0 2907 2909
subst 2901 2902 0 2904 2910
mp 2899 2900 2911
intro 2912
mp 334 534 2913
= 955 335
spec 337 0 534
= 955 1
= 1 335
refl 335
law 2919
subst 2918 335 51 1017 2920
subst 2917 51 335 2921 959
mp 2915 2916 2922
intro 2923
mp 339 2914 2924
intro 2925
mp 342 2897 2926
intro 2927
= 551 17
imp 2929 89
all 2930
imp 2931 89
= 569 127
imp 2933 89
all 2934
imp 2935 89
* 142 59
= 2937 17
spec 2934 59 534
* 568 69
= 2940 1
* 1610 1
* 1634 5
= 2943 1
= 2943 64
refl 2942
law 2946
subst 2945 1610 127 534 2947
subst 2944 315 17 534 2948
= 1 2943
* 1634 1
* 568 70
= 2951 2952
* 1219 5
* 2954 1
* 1219 59
= 2955 2956
all 2957
spec 86 142 534
spec 2958 5 2959
spec 2953 1 2960
subst 2950 2942 2937 2961 2947
subst 2941 2942 17 2949 2962
mp 2938 2939 2963
intro 2964
mp 2936 534 2965
intro 2966
gen 2967
mp 318 534 2968
intro 2969
dne 2970
mp 2932 534 2971
intro 2972
gen 2973
mp 318 534 2974
intro 2975
dne 2976
intro 2977
intro 2978
gen 2979
gen 2980
gen 2981
mp 328 2928 2982
intro 2983
spec 265 1 534
mp 239 2985 534
mp 253 2986 534
imp 741 89
imp 239 2988
imp 2989 89
imp 2990 89
imp 495 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
spec 2994 1 534
spec 280 5 1460
mp 243 2998 534
= 0 5
spec 1481 5 1482
spec 1489 5 1494
mp 1487 3002 1496
mp 413 3003 534
mp 428 3001 3004
subst 500 5 0 534 637
mp 3000 3005 3006
intro 3007
mp 278 2999 3008
mp 206 3009 724
intro 3010
mp 716 721 3011
mp 287 714 3012
mp 710 3013 733
mp 239 534 3014
spec 297 1 534
spec 296 5 3016
mp 243 3017 534
mp 278 3018 3008
mp 219 2879 3019
mp 254 3020 534
mp 302 3015 3021
intro 3022
mp 305 778 3023
intro 3024
mp 308 2997 3025
intro 3026
intro 3027
mp 254 534 534
intro 3029
intro 3030
mp 256 534 3031
intro 3032
dne 3033
mp 254 3028 3034
intro 3035
mp 245 534 534
intro 3037
intro 3038
mp 256 534 3039
intro 3040
dne 3041
mp 245 3036 3042
intro 3043
mp 257 534 534
intro 3045
intro 3046
mp 259 534 3047
intro 3048
dne 3049
mp 257 3044 3050
intro 3051
mp 259 534 780
intro 3053
dne 3054
mp 243 3052 3055
intro 3056
mp 260 3057 534
mp 2996 534 3058
intro 3059
gen 3060
mp 262 2987 3061
intro 3062
dne 3063
intro 3064
intro 3065
gen 3066
mp 314 2984 3067
intro 3068
+ 163 1
= 3070 17
imp 3071 89
all 3072
imp 3073 89
= 128 163
imp 3075 89
all 3076
imp 3077 89
= 143 161
imp 3079 89
all 3080
imp 3081 89
= 162 5
imp 3083 89
all 3084
imp 3085 89
imp 3086 1652
imp 3082 3087
= 1629 17
imp 3089 89
all 3090
imp 3091 89
= 1629 5
imp 3093 89
all 3094
imp 3095 89
imp 123 3096
imp 3092 3097
all 3098
spec 140 17 534
spec 3099 70 3100
spec 3088 5 3101
= 143 1610
imp 3103 89
all 3104
imp 3105 89
imp 287 3106
spec 293 17 534
spec 3107 1 3108
mp 287 3109 727
mp 3078 3102 3110
= 163 1
imp 3112 3086
spec 125 70 534
spec 3113 5 3114
mp 273 3115 534
mp 3074 3111 3116
intro 3117
* 17 0
mul0 17
law 3120
= 163 315
refl 70
law 3123
subst 3122 1 0 534 3124
subst 3112 3119 0 3121 3125
= 1 163
subst 3127 70 5 534 3124
subst 1511 70 0 3126 3128
mp 277 534 3129
intro 3130
mp 207 3118 3131
mp 132 534 3132
intro 3133
gen 3134
mp 275 534 3135
intro 3136
dne 3137
intro 3138
intro 3139
gen 3140
gen 3141
mp 298 3069 3142
intro 3143
* 17 51
+ 3145 1
= 3146 69
imp 3147 89
all 3148
imp 3149 89
= 25 3145
imp 3151 89
all 3152
imp 3153 89
* 127 51
= 128 3155
imp 3156 89
all 3157
imp 3158 89
+ 3155 1
= 3160 5
imp 3161 89
all 3162
imp 3163 89
imp 3164 136
imp 3159 3165
= 143 17
imp 3167 89
all 3168
imp 3169 89
imp 123 1652
imp 3170 3171
all 3172
spec 140 5 534
spec 3173 2730 3174
spec 3166 59 3175
= 5 2730
spec 2885 2730 2886
= 1 3145
refl 2730
law 3180
subst 3179 2730 5 1518 3181
mp 3177 3178 3182
mp 3154 3176 3183
= 3160 163
imp 3185 89
all 3186
imp 3187 89
imp 287 3188
imp 1725 3189
= 162 1610
imp 3191 89
all 3192
imp 3193 89
imp 123 3194
imp 1729 3195
all 3196
spec 1643 5 1644
spec 3197 51 3198
spec 3190 1 3199
mp 1605 3200 1663
mp 287 3201 534
mp 3150 3184 3202
intro 3203
gen 3204
gen 3205
mp 294 3144 3206
intro 3207
spec 271 1 534
subst 243 5 0 534 534
mp 270 3209 3210
mp 206 534 3211
intro 3212
intro 3213
intro 3214
gen 3215
gen 3216
mp 282 3208 3217
intro 3218
spec 49 1 534
* 0 5
= 1 3221
refl 48
law 3223
subst 3222 48 5 534 3224
subst 1511 48 0 3220 3225
mp 277 534 3226
intro 3227
gen 3228
mp 269 534 3229
intro 3230
dne 3231
intro 3232
gen 3233
mp 272 3219 3234
intro 3235
imp 500 89
imp 3237 89
imp 245 3238
imp 3239 89
imp 3240 89
imp 495 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
spec 3244 1 534
mp 254 3037 534
intro 3248
mp 257 778 3249
intro 3250
mp 260 3247 3251
intro 3252
mp 3246 534 3253
intro 3254
dne 3255
intro 3256
intro 3257
gen 3258
mp 249 807 3259
intro 3260
mp 252 534 3261
intro 3262
dne 3263
intro 3264
intro 3265
gen 3266
mp 266 3236 3267
intro 3268
+ 17 51
+ 3270 1
= 3271 2048
imp 3272 89
all 3273
imp 3274 89
+ 142 5
+ 3276 1
= 3277 18
imp 3278 89
all 3279
imp 3280 89
imp 3281 3170
all 3282
spec 181 5 534
spec 3283 1 3284
spec 179 51 3285
= 184 2048
imp 3287 89
all 3288
imp 3289 89
= 3271 183
imp 3291 89
all 3292
imp 3293 89
+ 2395 1
= 3295 379
imp 3296 89
all 3297
imp 3298 89
= 3295 5
imp 3300 89
all 3301
imp 3302 89
imp 692 3303
imp 3299 3304
+ 2400 1
= 3306 17
imp 3307 89
all 3308
imp 3309 89
= 3306 5
imp 3311 89
all 3312
imp 3313 89
imp 123 3314
imp 3310 3315
all 3316
spec 140 2048 534
spec 3317 6 3318
spec 3305 1088 3319
= 2048 6
= 3270 1
imp 3322 3303
spec 125 2048 534
spec 3323 6 3324
= 1 183
= 183 1
= 25 42
spec 15 5 534
spec 3328 51 3329
= 1 3270
+ 17 0
s 3332
= 3333 208
add0 5
law 3335
refl 2053
law 3337
subst 3334 2052 5 3336 3338
addS 5 0
law 3340
subst 3322 2053 6 3339 3341
refl 2048
law 3343
subst 3331 2048 6 3342 3344
subst 3327 2048 999 3330 3345
refl 6
law 3347
subst 3326 6 999 3346 3348
subst 3322 999 6 3349 3330
mp 3321 3325 3350
mp 3294 3320 3351
= 7 2048
imp 3353 89
all 3354
imp 3355 89
spec 1408 1088 1413
mp 188 3357 534
= 208 1088
spec 2041 1088 2042
subst 2049 1088 283 2047 2064
subst 2040 283 1088 3361 2074
mp 3359 3360 3362
mp 3356 3358 3363
mp 3290 3352 3364
mp 3275 3286 3365
intro 3366
gen 3367
gen 3368
mp 233 3269 3369
intro 3370
spec 1411 1 1412
spec 694 5 3372
imp 1512 692
imp 136 3374
spec 225 5 534
spec 3375 1 3376
mp 123 3377 534
mp 202 3378 534
mp 201 3373 3379
mp 219 3380 534
mp 1951 1952 3381
intro 3382
dne 3383
intro 3384
intro 3385
gen 3386
gen 3387
mp 230 3371 3388
intro 3389
spec 213 1 534
mp 207 3391 534
spec 422 1 534
+ 419 5
= 3394 1
= 1 148
refl 150
law 3397
subst 3396 150 17 534 3398
subst 1389 17 150 3399 1501
= 3394 143
subst 500 5 208 534 637
+ 1 127
+ 51 3403
+ 127 208
+ 142 6
= 1 3406
= 3406 1
+ 127 283
+ 142 999
= 3410 1
+ 51 128
+ 51 3276
= 3413 283
spec 2397 1 2398
refl 3412
law 3416
subst 3414 128 3403 3415 3417
+ 142 283
+ 51 143
= 3419 3420
+ 568 8
+ 5 1629
= 3422 3423
all 3424
spec 34 127 534
spec 3425 51 3426
spec 3421 1 3427
subst 3411 3412 3404 3418 3428
= 3406 143
refl 3405
law 3431
subst 3430 208 283 2074 3432
subst 3408 3409 3404 3429 3433
subst 3407 3405 3404 3434 3432
+ 2366 1
+ 2368 5
= 3437 1
+ 2368 1
= 3439 3420
spec 1003 127 1004
spec 3440 1 3441
subst 3438 3412 3404 3418 3442
= 3394 13
refl 465
law 3445
subst 3444 379 2366 2419 3446
subst 3395 3436 3404 3443 3447
subst 3395 3404 3405 3435 3448
subst 3401 208 5 3402 3449
subst 3395 150 17 3400 3450
mp 685 3393 3451
intro 3452
mp 424 534 3453
intro 3454
gen 3455
mp 211 3392 3456
intro 3457
dne 3458
mp 688 534 3459
intro 3460
= 127 1
= 127 128
= 1 2403
add0 17
law 3465
refl 3332
law 3467
subst 3464 3332 17 3466 3468
subst 3463 0 1 863 3469
subst 3462 25 5 534 3470
mp 37 534 3471
intro 3472
dne 3473
mp 688 534 3474
intro 3475
mp 207 3461 3476
intro 3477
dne 3478
mp 688 534 3479
intro 3480
gen 3481
mp 122 534 3482
intro 3483
dne 3484
intro 3485
intro 3486
gen 3487
gen 3488
mp 226 3390 3489
intro 3490
= 8 183
imp 3492 89
all 3493
imp 3494 89
imp 346 3495
all 3496
imp 221 3497
all 3498
imp 112 89
= 8 0
imp 3501 89
all 3502
imp 3503 89
imp 3500 3504
all 3505
ind 221
mp 112 534 700
intro 3508
dne 3509
intro 3510
gen 3511
mp 3506 3507 3512
= 25 379
imp 3514 89
all 3515
imp 3516 89
= 8 419
imp 3518 89
all 3519
imp 3520 89
spec 190 1 534
spec 189 17 3522
spec 1658 1 534
= 420 6
imp 3525 89
all 3526
imp 3527 89
imp 1652 3528
spec 190 17 534
spec 3529 1 3530
mp 136 3531 534
subst 1276 208 5 3402 3532
mp 688 534 3533
intro 3534
mp 1944 3524 3535
mp 1174 3523 3536
subst 3521 208 5 3402 3537
mp 3517 534 3538
intro 3539
gen 3540
mp 211 3392 3541
intro 3542
dne 3543
mp 3495 534 3544
intro 3545
spec 112 6 534
subst 2639 0 1 863 3547
mp 3495 534 3548
intro 3549
mp 207 3546 3550
intro 3551
dne 3552
intro 3553
gen 3554
intro 3555
gen 3556
mp 3499 3513 3557
mp 222 3491 3558
intro 3559
= 208 0
imp 3561 89
= 6 208
imp 3563 89
all 3564
imp 3565 89
imp 3562 3566
imp 213 3567
all 3568
= 0 0
imp 3570 89
= 0 208
imp 3572 89
all 3573
imp 3574 89
imp 3571 3575
ind 213
mp 3570 534 723
intro 3578
dne 3579
intro 3580
mp 3576 3577 3581
= 208 208
spec 3564 1 534
refl 208
law 3585
mp 3583 3584 3586
intro 3587
intro 3588
intro 3589
gen 3590
mp 3569 3582 3591
mp 214 3560 3592
intro 3593
mp 201 3373 534
spec 125 1 534
spec 124 5 3596
subst 500 5 1 534 637
mp 246 3597 3598
mp 219 3595 3599
mp 1951 1952 3600
intro 3601
intro 3602
gen 3603
gen 3604
mp 205 3594 3605
intro 3606
nz 1
law 3608
+ 5 208
= 3610 2052
+ 1 6
= 3612 975
= 6 0
imp 3613 3614
+ 1 183
= 3616 13
= 183 5
imp 3617 3618
all 3619
spec 46 208 534
spec 3620 0 3621
spec 3615 5 3622
+ 17 6
= 3624 1
+ 183 5
= 3626 1
= 1 3332
refl 2052
law 3629
subst 3628 2052 5 3336 3630
subst 3627 5 2052 3631 534
+ 51 13
= 1 3626
+ 51 17
+ 3635 5
= 3636 1
+ 51 18
= 3638 283
spec 3328 1 3329
refl 1001
law 3641
subst 3639 8 13 3640 3642
+ 3635 1
+ 51 25
= 3644 3645
spec 1003 5 1004
spec 3646 1 3647
subst 3637 1001 3633 3643 3648
= 3626 13
refl 7
law 3651
subst 3650 6 999 3346 3652
subst 3627 1000 3633 3649 3653
subst 3634 7 3633 3654 3652
+ 5 283
+ 17 999
= 3657 1
+ 17 283
= 3659 3645
+ 127 8
+ 5 128
= 3661 3662
all 3663
spec 34 5 534
spec 3664 51 3665
spec 3660 1 3666
subst 3658 1001 3633 3643 3667
= 3624 25
refl 3610
law 3670
subst 3669 208 283 2074 3671
subst 3625 3656 3633 3668 3672
subst 3625 3633 7 3655 3673
subst 3625 7 2052 3632 3674
mp 3611 3623 3675
mp 3561 3609 3676
mp 89 534 3677
intro 3678
gen 3679
mp 194 534 3680
intro 3681
dne 3682
intro 3683
gen 3684
mp 197 3607 3685
intro 3686
spec 1404 1 534
+ 379 5
= 3689 208
= 1 150
refl 25
law 3692
subst 3691 25 5 534 3693
subst 500 5 25 3694 637
= 3689 1
+ 51 42
s 25
s 150
= 1 3699
= 3699 1
+ 42 51
+ 5 127
+ 3703 51
= 3704 1
+ 1 3635
= 3656 1001
spec 34 1 534
spec 33 51 3708
spec 3707 17 3709
+ 1 3270
+ 5 2395
= 3712 8
= 128 3403
spec 15 17 534
spec 3714 51 3715
refl 3711
law 3717
subst 3713 3270 3635 3716 3718
+ 3703 1
= 3720 3662
spec 23 1 534
spec 22 17 3722
spec 3721 51 3723
subst 3705 3711 3706 3719 3724
subst 3705 3706 3697 3710 3725
s 42
= 1 3704
+ 42 0
s 3729
+ 3703 0
s 3731
= 3732 208
add0 42
law 3734
refl 3730
law 3736
subst 3733 3729 42 3735 3737
addS 42 0
law 3739
subst 3705 3730 3727 3738 3740
refl 3702
law 3742
subst 3728 3702 3727 3741 3743
= 3699 208
spec 3714 1 3715
refl 3698
law 3747
subst 3745 25 42 3746 3748
subst 3701 3727 3702 3744 3749
subst 3701 3702 3697 3726 3750
subst 3700 3698 3697 3751 3748
+ 2366 5
= 3753 1
+ 51 150
= 3755 283
refl 3645
law 3757
subst 3756 25 42 3746 3758
= 3436 3412
spec 1003 17 1004
spec 3760 1 3761
subst 3754 3645 3697 3759 3762
= 3689 13
= 379 1
= 1 2395
= 2395 1
= 2404 208
refl 3333
law 3769
subst 3768 3332 17 3466 3770
addS 17 0
law 3772
subst 3767 3333 183 3771 3773
refl 3270
law 3775
subst 3766 3270 183 3774 3776
subst 3765 3270 3635 3716 3777
refl 184
law 3779
subst 3764 183 3635 3778 3780
subst 3696 3644 3697 3763 3781
subst 3696 3697 3698 3752 3782
subst 3690 25 5 3695 3783
mp 185 3688 3784
intro 3785
mp 1406 534 3786
intro 3787
gen 3788
mp 122 534 3789
intro 3790
dne 3791
intro 3792
gen 3793
gen 3794
mp 191 3687 3795
intro 3796
spec 145 1 534
+ 128 5
= 3799 18
= 3277 128
= 3276 127
imp 3801 3802
+ 568 17
+ 3804 1
= 3805 8
= 3804 5
imp 3806 3807
all 3808
spec 40 128 534
spec 3809 17 3810
spec 3803 5 3811
+ 3276 17
= 3813 1
+ 1 3703
+ 148 5
= 1 3816
= 3816 1
+ 17 142
+ 3819 5
= 3820 1
+ 5 3403
spec 3664 1 3665
spec 32 127 3823
+ 17 3276
= 3825 25
refl 3662
law 3827
subst 3826 128 3403 3415 3828
+ 3819 1
+ 17 143
= 3830 3831
= 174 3661
all 3833
spec 23 5 534
spec 3834 127 3835
spec 3832 1 3836
subst 3821 3662 3822 3829 3837
subst 3821 3822 3815 3824 3838
= 3816 13
spec 2397 5 2398
refl 174
law 3842
subst 3840 150 3703 3841 3843
subst 3818 3720 3815 3839 3844
subst 3817 174 3815 3845 3843
+ 3403 5
+ 5 142
+ 3848 17
= 3849 1
+ 1 150
+ 5 148
= 3852 8
refl 3851
law 3854
subst 3853 150 3703 3841 3855
+ 3848 1
+ 5 143
= 3857 3858
spec 22 127 3722
spec 3859 5 3860
subst 3850 3851 3815 3856 3861
= 3813 42
refl 3799
law 3864
subst 3863 128 3403 3415 3865
subst 3814 3847 3815 3862 3866
subst 3814 3815 174 3846 3867
subst 3814 174 18 534 3868
mp 3800 3812 3869
mp 129 3798 3870
intro 3871
mp 147 534 3872
intro 3873
gen 3874
mp 177 534 3875
intro 3876
dne 3877
intro 3878
gen 3879
gen 3880
gen 3881
mp 182 3797 3882
intro 3883
= 2306 161
imp 3885 89
all 3886
imp 3887 89
= 2318 2147
imp 3889 89
all 3890
imp 3891 89
+ 541 551
+ 2147 3893
= 3894 161
spec 3890 3893 534
+ 552 64
+ 2166 3897
= 3898 587
+ 568 5
= 1 568
+ 1219 17
= 1 3902
refl 3900
law 3904
subst 3903 3900 142 534 3905
refl 142
law 3907
subst 3901 142 3900 3906 3908
* 3902 5
+ 552 3910
+ 2166 3911
* 3902 1
= 3912 3913
= 1 3276
refl 128
law 3916
subst 3915 128 17 534 3917
subst 1389 17 128 3918 1501
= 3912 1
* 1 568
* 127 568
+ 541 3922
+ 3921 3923
+ 64 3924
* 3900 128
* 3902 3276
= 1 3927
= 3927 1
+ 5 568
* 3930 3403
+ 17 1219
* 3932 3848
= 3933 1
+ 64 541
+ 3921 3922
+ 3935 3936
+ 1464 552
* 5 1219
* 142 1219
+ 3939 3940
+ 3938 3941
= 3942 1
+ 541 3936
+ 64 3944
+ 552 3941
+ 1464 3946
+ 1464 1
= 3947 3948
+ 3939 1
+ 552 3950
+ 3939 2219
= 3951 3952
+ 3922 8
+ 3922 1
+ 5 3955
= 3954 3956
all 3957
spec 34 541 534
spec 3958 3921 3959
spec 3953 3922 3960
refl 3945
law 3962
subst 3949 3944 3924 3961 3963
+ 3938 1
+ 1464 2219
= 3965 3966
* 17 127
+ 3968 5
+ 3969 1
+ 3968 8
= 3970 3971
all 3972
spec 23 64 534
spec 3973 541 3974
spec 3967 3936 3975
subst 3943 3945 3925 3964 3976
* 5 3403
* 568 3403
+ 3978 3979
* 17 3848
* 1219 3848
+ 3981 3982
= 3983 1
+ 3935 3979
+ 3938 3982
= 3986 3965
= 3982 1
+ 569 2147
+ 2954 2166
= 3990 1
+ 3921 2147
+ 3939 2166
= 3993 3950
* 1219 1
* 1 1219
= 3995 3996
spec 66 568 534
spec 3997 127 3998
refl 3992
law 4000
subst 3994 2147 3922 3999 4001
+ 1 2166
= 3990 4003
spec 3997 1 3998
refl 3989
law 4006
subst 4004 569 3921 4005 4007
subst 3991 3992 3936 4002 4008
* 1219 8
+ 2954 3995
= 4010 4011
* 2333 8
* 2333 5
* 2333 1
+ 4014 4015
= 4013 4016
all 4017
spec 74 568 534
spec 4018 1 4019
spec 4012 127 4020
subst 3988 3989 3936 4009 4021
refl 3985
law 4023
subst 3987 3979 3936 4022 4024
+ 1 3982
= 3983 4026
= 3981 1
+ 59 541
+ 69 552
= 4030 2220
refl 4029
law 4032
subst 4031 59 64 1468 4033
* 127 8
+ 163 315
= 4035 4036
all 4037
spec 74 5 534
spec 4038 1 4039
spec 72 127 4040
subst 4028 4029 3935 4034 4041
refl 3980
law 4043
subst 4027 3978 3935 4042 4044
subst 3984 3985 3937 4025 4045
* 3932 1
+ 70 3995
= 4047 4048
* 150 1
+ 315 59
= 4050 4051
all 4052
spec 80 5 534
spec 4053 568 4054
spec 4049 3403 4055
subst 3934 3980 3937 4046 4056
subst 3934 3937 3925 3977 4057
* 3930 128
* 3932 3276
= 4060 4047
refl 4059
law 4062
subst 4061 128 3403 3415 4063
* 1 3276
= 3927 4065
+ 1 1219
= 1747 4067
spec 15 568 534
spec 4068 5 4069
refl 3926
law 4071
subst 4066 3900 3930 4070 4072
subst 3929 4059 3931 4064 4073
subst 3929 3931 3925 4058 4074
subst 3928 3926 3925 4075 4072
+ 3921 541
+ 64 4077
+ 3922 4078
+ 3939 552
+ 1464 4080
+ 3940 4081
= 4082 1
+ 3922 4077
+ 64 4084
+ 3940 4080
+ 1464 4086
= 4087 3948
= 4086 1
+ 3922 541
+ 3921 4090
+ 3940 552
+ 3939 4092
= 4093 3950
+ 3940 1
+ 1 3940
= 4095 4096
spec 15 3922 534
spec 4097 541 4098
refl 4091
law 4100
subst 4094 4090 3923 4099 4101
+ 3940 3950
+ 3939 4095
= 4103 4104
* 568 2333
+ 4106 8
+ 4106 1
+ 5 4108
= 4107 4109
all 4110
spec 34 3922 534
spec 4111 3921 4112
spec 4105 541 4113
subst 4089 4091 3924 4102 4114
refl 4085
law 4116
subst 4088 4084 3924 4115 4117
+ 3940 3948
+ 1464 4095
= 4119 4120
spec 4111 64 4112
spec 4121 4077 4122
subst 4083 4085 3925 4118 4123
* 3900 1
+ 541 4125
+ 3922 4126
+ 3940 3911
= 4128 4095
= 3911 1
+ 64 3921
+ 541 4131
+ 1464 3939
+ 552 4133
= 4134 1
+ 541 3921
+ 64 4136
+ 552 3939
+ 1464 4138
= 4139 3948
spec 2221 3921 2222
refl 4137
law 4142
subst 4140 4136 4077 4141 4143
+ 552 3948
= 4145 3966
spec 3958 64 3959
spec 4146 3921 4147
subst 4135 4137 4078 4144 4148
= 3911 2219
= 3910 1
* 3930 1
* 3932 5
= 4153 1
+ 59 569
+ 69 2954
= 4156 1
+ 64 569
+ 1464 2954
= 4159 3948
refl 4158
law 4161
subst 4160 569 3921 4005 4162
+ 1 2954
= 4156 4164
refl 4155
law 4166
subst 4165 59 64 1468 4167
subst 4157 4158 4131 4163 4168
spec 4049 1 4055
subst 4154 4155 4131 4169 4170
= 3910 64
refl 4125
law 4173
subst 4172 3900 3930 4070 4174
subst 4151 4152 4131 4171 4175
refl 4126
law 4177
subst 4150 4125 4131 4176 4178
subst 4130 4132 4078 4149 4179
refl 4127
law 4181
subst 4129 4126 4078 4180 4182
+ 1 3911
= 3912 4184
+ 2147 4126
refl 4186
law 4187
subst 4185 2147 3922 3999 4188
subst 3920 4127 4079 4183 4189
subst 3920 4079 3925 4124 4190
subst 3920 3925 3926 4076 4191
subst 3914 128 17 3919 4192
subst 3899 3900 142 3909 4193
mp 3895 3896 4194
intro 4195
mp 3892 534 4196
intro 4197
gen 4198
mp 131 534 4199
intro 4200
dne 4201
mp 3888 534 4202
intro 4203
gen 4204
mp 146 534 4205
intro 4206
dne 4207
intro 4208
intro 4209
gen 4210
gen 4211
gen 4212
gen 4213
mp 173 3884 4214
intro 4215
+ 568 127
+ 4217 1
= 4218 148
imp 4219 89
all 4220
imp 4221 89
+ 1219 142
+ 4223 1
= 4224 4217
imp 4225 89
all 4226
imp 4227 89
+ 4217 8
= 4229 148
spec 4226 8 534
+ 4223 18
= 4232 3403
+ 3902 1
= 4232 4234
= 4232 1
+ 127 568
+ 5 4237
+ 1 4238
+ 3900 128
+ 3902 3276
= 1 4241
= 4241 1
+ 3930 3403
+ 3932 3848
= 4245 1
+ 1 4237
+ 5 4247
spec 32 4237 3823
+ 568 3403
+ 5 4250
+ 1219 3848
+ 17 4252
= 4253 25
= 4252 1
+ 1 4217
+ 5 4223
= 4257 8
spec 4068 127 4069
refl 4256
law 4260
subst 4258 4217 4237 4259 4261
+ 1219 8
+ 5 1747
= 4263 4264
+ 2333 8
+ 2333 1
+ 5 4267
= 4266 4268
all 4269
spec 34 568 534
spec 4270 1 4271
spec 4265 127 4272
subst 4255 4256 4247 4262 4273
refl 4251
law 4275
subst 4254 4250 4247 4274 4276
+ 3932 1
+ 17 1747
= 4278 4279
spec 3834 568 3835
spec 4280 3403 4281
subst 4246 4251 4248 4277 4282
subst 4246 4248 4239 4249 4283
+ 3930 128
+ 3932 3276
= 4286 4278
refl 4285
law 4288
subst 4287 128 3403 3415 4289
+ 1 3276
= 4241 4291
refl 4240
law 4293
subst 4292 3900 3930 4070 4294
subst 4243 4285 4244 4290 4295
subst 4243 4244 4239 4284 4296
subst 4242 4240 4239 4297 4294
+ 4237 13
+ 142 1219
+ 5 17
+ 4300 4301
= 4302 1
+ 1 3930
+ 127 4304
+ 5 3932
+ 142 4306
= 4307 1
+ 127 3930
+ 1 4309
+ 142 3932
+ 5 4311
= 4312 8
+ 142 25
= 4314 3831
spec 3425 5 3426
spec 4315 568 4316
refl 4310
law 4318
subst 4313 4309 4238 4317 4319
+ 142 8
= 4321 3858
spec 3425 1 3426
spec 4322 3930 4323
subst 4308 4310 4239 4320 4324
+ 568 13
+ 127 4326
+ 1219 4301
+ 142 4328
= 4329 143
= 4328 1
+ 1 3900
+ 5 3902
= 4333 8
refl 4332
law 4335
subst 4334 3900 3930 4070 4336
spec 4265 5 4272
subst 4331 4332 4304 4337 4338
refl 4327
law 4340
subst 4330 4326 4304 4339 4341
+ 4300 1
+ 142 1747
= 4343 4344
+ 3900 1
= 4346 3422
all 4347
spec 23 127 534
spec 4348 568 4349
spec 4345 13 4350
subst 4303 4327 4305 4342 4351
subst 4303 4305 4239 4325 4352
+ 4237 8
+ 4300 18
= 4355 4343
refl 4354
law 4357
subst 4356 8 13 3640 4358
+ 1 18
= 4232 4360
refl 4229
law 4362
subst 4361 4217 4237 4259 4363
subst 4236 4354 4299 4359 4364
subst 4236 4299 4239 4353 4365
subst 4236 4239 4240 4298 4366
subst 4235 128 17 3919 4367
subst 4233 3900 142 3909 4368
mp 4230 4231 4369
intro 4370
mp 4228 534 4371
intro 4372
gen 4373
mp 131 534 4374
intro 4375
dne 4376
mp 4222 534 4377
intro 4378
gen 4379
mp 146 534 4380
intro 4381
dne 4382
intro 4383
intro 4384
gen 4385
gen 4386
gen 4387
gen 4388
mp 160 4216 4389
intro 4390
= 4321 17
spec 1631 8 534
+ 568 18
= 4394 1
= 4394 13
= 1 142
= 1 3804
refl 3276
law 4399
subst 4398 3276 127 534 4400
refl 127
law 4402
subst 4397 127 3276 4401 4403
+ 1 3848
+ 3804 5
= 1 4406
= 4406 1
+ 17 568
+ 4409 5
= 4410 1
+ 5 2396
spec 32 142 3823
+ 17 3900
= 4414 25
+ 1 568
= 1629 4416
spec 15 142 534
spec 4417 1 4418
refl 3858
law 4420
subst 4415 143 2396 4419 4421
+ 4409 1
+ 17 1629
= 4423 4424
spec 3834 142 3835
spec 4425 1 4426
subst 4411 3858 4412 4422 4427
subst 4411 4412 4405 4413 4428
= 4406 13
spec 4417 5 4418
refl 3277
law 4432
subst 4430 3276 3848 4431 4433
subst 4408 3857 4405 4429 4434
subst 4407 3277 4405 4435 4433
+ 142 13
+ 568 4301
= 4438 1
+ 5 3804
= 4440 8
refl 4291
law 4442
subst 4441 3276 3848 4431 4443
all 4265
spec 34 142 534
spec 4445 1 4446
spec 3424 5 4447
subst 4439 4291 4405 4444 4448
= 4394 1629
refl 4321
law 4451
subst 4450 8 13 3640 4452
subst 4395 4437 4405 4449 4453
subst 4395 4405 3277 4436 4454
subst 4396 3276 127 4404 4455
subst 4395 128 17 3919 4456
mp 4392 4393 4457
intro 4458
mp 1633 534 4459
intro 4460
gen 4461
mp 131 534 4462
intro 4463
dne 4464
mp 3170 534 4465
intro 4466
gen 4467
mp 131 534 4468
intro 4469
dne 4470
intro 4471
intro 4472
gen 4473
gen 4474
gen 4475
mp 141 4391 4476
intro 4477
= 2052 1
spec 121 0 534
= 3332 1
subst 4481 5 1 534 3336
mp 4479 4480 4482
intro 4483
intro 4484
gen 4485
gen 4486
mp 126 4478 4487
intro 4488
= 1088 208
spec 115 51 534
= 1 6
subst 4492 208 283 2074 3586
subst 2050 283 208 4493 2047
mp 4490 4491 4494
intro 4495
gen 4496
mp 118 4489 4497
intro 4498
spec 110 1 534
spec 3 1 534
mp 3 4500 4501
intro 4502
gen 4503
mp 113 4499 4504
intro 4505
= 975 1
spec 105 0 534
mp 4507 4508 2056
intro 4509
gen 4510
mp 108 4506 4511
intro 4512
* 1 0
= 4514 0
spec 100 0 534
mul0 1
law 4517
mp 4515 4516 4518
intro 4519
gen 4520
mp 103 4513 4521
intro 4522
spec 95 1 534
mp 56 4524 2067
intro 4525
gen 4526
mp 98 4523 4527
intro 4528
spec 90 51 534
mp 53 4530 2734
intro 4531
gen 4532
mp 93 4529 4533
intro 4534
* 69 208
* 5 208
* 17 4537
= 4536 4538
imp 84 4539
all 4540
* 59 0
* 5 4514
= 4542 4543
ind 84
* 69 0
= 4546 1
* 5 0
= 3119 70
= 1 4548
refl 4514
law 4551
subst 4550 4514 0 4518 4552
refl 4548
law 4554
subst 4549 0 4514 4553 4555
= 1 3119
mul0 5
law 4558
subst 4557 4548 0 4559 4555
subst 715 4548 4543 4556 4560
mul0 59
law 4562
subst 4547 0 4543 4561 4563
mp 4544 4545 4564
* 1560 6
= 4566 1
+ 82 69
* 1560 5
+ 4569 1560
= 4570 1
+ 83 69
* 127 69
+ 4573 1560
= 4574 1
+ 59 5
* 17 4576
+ 69 17
* 127 4578
= 4579 315
* 17 6
= 1 4581
mulS 5 1
law 4583
refl 4537
law 4585
subst 4582 4537 4576 4584 4586
refl 4577
law 4588
subst 4580 4576 4537 4587 4589
= 1 4579
+ 69 1
* 127 4592
+ 4573 315
= 4593 4594
* 142 8
+ 1610 551
= 4596 4597
all 4598
spec 74 17 534
spec 4599 59 4600
spec 4595 5 4601
subst 4591 4577 4572 4602 4589
subst 4575 4577 4538 4590 4603
+ 1 1560
= 4570 4605
refl 4568
law 4607
subst 4606 82 83 534 4608
subst 4571 4572 4538 4604 4609
mulS 69 1
law 4611
subst 4567 4568 4538 4610 4612
intro 4613
gen 4614
mp 4541 4565 4615
gen 4616
gen 4617
mp 87 4535 4618
intro 4619
+ 127 17
* 4621 5
= 4622 1
* 1 18
* 5 4621
= 4625 1
+ 581 64
+ 541 1464
= 4628 1
+ 70 64
+ 163 1464
= 4631 3070
spec 66 1 534
spec 65 5 4633
refl 4630
law 4635
subst 4632 64 59 4634 4636
+ 1 1464
= 4628 4638
spec 65 17 4633
refl 4627
law 4641
subst 4639 581 70 4640 4642
subst 4629 4630 77 4637 4643
* 5 128
+ 541 59
= 4645 4646
spec 73 17 2741
spec 4647 5 4648
subst 4626 4627 77 4644 4649
* 4621 1
* 1 4621
= 4651 4652
spec 66 18 534
spec 4653 1 4654
subst 4623 4624 77 4650 4655
gen 4656
gen 4657
gen 4658
mp 81 4620 4659
intro 4660
* 17 3610
* 17 208
+ 69 4663
= 4662 4664
imp 72 4665
all 4666
* 5 975
+ 59 4548
= 4668 4669
ind 72
* 17 2052
= 4672 1
= 69 1
+ 59 0
+ 69 0
= 4676 4592
refl 4675
law 4678
subst 4677 0 4548 4560 4679
= 1 4676
add0 59
law 4682
subst 4681 4675 59 4683 4679
subst 4674 4675 4669 4680 4684
= 4672 70
refl 4668
law 4687
subst 4686 975 1 2056 4688
subst 4673 59 4669 4685 4689
mp 4670 4671 4690
* 127 3624
= 4692 1
* 17 9
s 18
* 127 4695
= 4696 1
+ 68 17
* 127 18
+ 4699 127
= 4700 1
+ 71 17
+ 1560 163
+ 4703 127
= 4704 1
+ 70 17
+ 69 4706
+ 163 127
+ 1560 4708
= 4709 1561
* 127 6
= 1 4711
mulS 17 1
law 4713
refl 4663
law 4715
subst 4712 4663 4706 4714 4716
refl 4707
law 4718
subst 4710 4706 4663 4717 4719
+ 4703 1
+ 1560 3070
= 4721 4722
+ 1570 5
+ 4724 1
+ 1570 8
= 4725 4726
all 4727
spec 23 69 534
spec 4728 70 4729
spec 4723 17 4730
subst 4705 4707 4664 4720 4731
= 4700 3403
refl 4698
law 4734
subst 4733 68 71 534 4735
subst 4701 4702 4664 4732 4736
mulS 17 8
law 4738
subst 4697 4698 4664 4737 4739
= 4692 315
addS 5 1
law 4742
refl 4662
law 4744
subst 4741 3610 9 4743 4745
subst 4693 4694 4664 4740 4746
intro 4747
gen 4748
mp 4667 4691 4749
gen 4750
gen 4751
mp 75 4661 4752
intro 4753
* 208 5
= 4537 4755
imp 65 4756
all 4757
= 4514 48
ind 65
= 4548 1
subst 3222 48 0 3220 3224
subst 4761 0 48 4762 4518
mp 4759 4760 4763
= 4581 1
= 4578 1
+ 64 5
* 6 17
= 1 4768
spec 62 1 534
spec 61 5 4770
refl 4755
law 4772
subst 4769 4755 4767 4771 4773
= 4578 42
refl 4576
law 4776
subst 4775 59 64 534 4777
subst 4766 4767 4755 4774 4778
subst 4765 4576 4755 4779 4584
intro 4780
gen 4781
mp 4758 4764 4782
gen 4783
mp 67 4754 4784
intro 4785
* 6 208
+ 4537 208
= 4787 4788
imp 61 4789
all 4790
* 208 0
+ 4514 0
= 4792 4793
ind 61
* 6 0
= 4796 1
+ 4548 0
= 1 4798
add0 4514
law 4800
refl 4793
law 4802
subst 4799 4793 4514 4801 4803
subst 715 4514 4793 4804 4553
mul0 208
law 4806
subst 4797 0 4793 4805 4807
mp 4794 4795 4808
* 183 6
= 4810 1
+ 58 6
* 183 5
+ 4813 183
= 4814 1
+ 60 6
+ 69 5
+ 4817 183
= 4818 1
+ 60 5
s 4820
+ 4817 17
s 4822
= 4823 1
+ 4576 1
s 4825
+ 4578 5
s 4827
= 4828 1
+ 4576 208
+ 4578 6
= 4831 3612
refl 4830
law 4833
subst 4832 4576 4537 4587 4834
= 1 4831
addS 4576 1
law 4837
subst 4836 4830 4826 4838 4834
subst 4829 4830 4788 4835 4839
= 4823 208
+ 4817 1
+ 4592 5
= 4842 4843
+ 1560 5
+ 4845 1
+ 1561 5
= 4846 4847
all 4848
spec 29 59 534
spec 4849 1 4850
spec 4844 5 4851
refl 4821
law 4853
subst 4841 4820 4825 4852 4854
subst 4824 4826 4788 4840 4855
addS 60 5
law 4857
subst 4819 4821 4788 4856 4858
= 4814 3616
refl 4812
law 4861
subst 4860 58 60 534 4862
subst 4815 4816 4788 4859 4863
mulS 6 1
law 4865
subst 4811 4812 4788 4864 4866
intro 4867
gen 4868
mp 4791 4809 4869
gen 4870
mp 63 4786 4871
intro 4872
* 51 208
= 4874 208
imp 56 4875
all 4876
* 51 0
= 4878 0
ind 56
mul0 51
law 4881
mp 4879 4880 4882
* 51 6
= 4884 1
+ 55 51
+ 1031 51
= 4887 1
+ 55 0
s 4889
+ 1031 0
s 4891
= 4892 1
subst 2066 55 1 534 2069
= 4892 208
add0 55
law 4896
refl 4890
law 4898
subst 4895 4889 55 4897 4899
subst 4893 2036 208 4894 4900
addS 55 0
law 4902
subst 4888 4890 208 4901 4903
mulS 51 1
law 4905
subst 4885 4886 208 4904 4906
intro 4907
gen 4908
mp 4877 4883 4909
mp 57 4873 4910
intro 4911
= 2730 1
+ 4514 1
+ 4548 5
= 4915 1
= 4915 13
refl 4914
law 4918
subst 4917 4514 0 4518 4919
subst 4916 2 1 4501 4920
mulS 1 0
law 4922
subst 4913 4914 1 4921 4923
gen 4924
mp 54 4912 4925
intro 4926
* 0 208
= 4928 0
imp 49 4929
all 4930
= 329 0
ind 49
mp 4932 4933 2907
* 0 6
= 4935 1
+ 48 0
+ 3221 0
= 4938 1
add0 48
law 4940
subst 4939 48 0 534 4941
mulS 0 1
law 4943
subst 4936 4937 0 4942 4944
intro 4945
gen 4946
mp 4931 4934 4947
mp 50 4927 4948
intro 4949
= 128 25
= 127 17
imp 4951 4952
= 143 8
= 142 5
imp 4954 4955
all 4956
spec 40 17 534
spec 4957 5 4958
spec 4953 1 4959
= 150 1
= 3703 1
spec 14 5 2046
subst 4962 13 8 4963 534
subst 4961 42 8 4964 3746
mp 36 4960 4965
intro 4966
gen 4967
gen 4968
gen 4969
mp 47 4950 4970
intro 4971
+ 17 208
= 4973 3610
imp 4974 37
imp 38 4975
all 4976
= 2052 975
imp 4978 119
ind 38
subst 4481 975 1 2056 534
subst 1511 2052 1 4981 3631
intro 4982
mp 4979 4980 4983
= 3698 9
inj 25 8
law 4986
+ 127 6
= 4988 1
subst 4989 3610 9 4743 534
= 1 4988
addS 17 1
law 4992
refl 4973
law 4994
subst 4991 4973 3698 4993 4995
subst 3701 4973 9 4990 4996
mp 4985 4987 4997
mp 36 534 4998
intro 4999
intro 5000
gen 5001
mp 4977 4984 5002
gen 5003
gen 5004
mp 41 4972 5005
intro 5006
+ 127 18
= 5008 1
+ 4621 5
= 5010 1
+ 4301 1
+ 17 127
+ 5013 1
+ 17 128
= 5014 5015
spec 3834 17 3835
spec 5016 1 5017
= 5010 13
spec 3714 5 3715
refl 19
law 5021
subst 5019 18 4301 5020 5022
subst 5011 5012 31 5018 5023
= 1 5010
+ 4621 1
+ 127 25
= 5026 5027
= 3277 4321
all 5029
spec 23 17 534
spec 5030 5 5031
spec 5028 1 5032
subst 5025 19 20 5033 5022
subst 5009 19 31 5024 5034
gen 5035
gen 5036
gen 5037
mp 35 5007 5038
intro 5039
+ 17 13
+ 150 17
= 1 5042
spec 5030 1 5031
spec 3833 5 5044
refl 26
law 5046
subst 5043 26 5041 5045 5047
= 5008 128
refl 20
law 5050
subst 5049 8 13 3640 5051
subst 5009 5041 26 5048 5052
subst 5011 20 26 5053 5033
gen 5054
gen 5055
gen 5056
mp 30 5040 5057
intro 5058
+ 18 208
+ 17 3610
= 5060 5061
imp 21 5062
all 5063
+ 8 0
+ 5 975
= 5065 5066
ind 21
+ 18 0
= 5069 1
= 18 25
= 1 2052
refl 975
law 5073
subst 5072 975 1 2056 5074
refl 8
law 5076
subst 5071 1 975 5075 5077
add0 8
law 5079
subst 5070 8 5066 5078 5080
mp 5067 5068 5081
+ 4621 6
= 5083 1
s 19
s 5010
= 5086 1
s 20
s 5008
= 5089 1
+ 17 9
+ 127 4695
= 5092 128
= 1 3624
subst 5094 3610 9 4743 3671
refl 5091
law 5096
subst 5093 9 3610 5095 5097
= 1 5092
addS 17 8
law 5100
subst 5099 5091 5088 5101 5097
subst 5090 5091 5061 5098 5102
= 5086 208
refl 5085
law 5105
subst 5104 19 20 534 5106
subst 5087 5088 5061 5103 5107
addS 18 1
law 5109
subst 5084 5085 5061 5108 5110
intro 5111
gen 5112
mp 5064 5082 5113
gen 5114
gen 5115
mp 24 5059 5116
intro 5117
+ 208 5
= 3610 5119
imp 14 5120
all 5121
= 975 2
ind 14
+ 0 5
= 1 5125
refl 2
law 5127
subst 5126 2 1 4501 5128
subst 4479 1 2 5129 2056
mp 5123 5124 5130
= 4695 1
s 13
+ 6 17
= 1 5134
spec 11 1 534
spec 10 5 5136
refl 5119
law 5138
subst 5135 5119 5133 5137 5139
= 4695 208
refl 9
law 5142
subst 5141 8 13 534 5143
subst 5132 5133 5119 5140 5144
subst 3625 9 5119 5145 4743
intro 5146
gen 5147
mp 5122 5131 5148
gen 5149
mp 16 5118 5150
intro 5151
+ 6 208
s 3610
= 5153 5154
imp 10 5155
all 5156
+ 208 0
= 5158 2051
ind 10
+ 6 0
= 5161 1
subst 3563 1 975 5075 3586
add0 208
law 5164
subst 5162 208 2051 5163 5165
mp 5159 5160 5166
+ 183 6
= 5168 1
s 7
s 3626
= 5171 1
s 9
s 4695
= 5174 208
refl 5173
law 5176
subst 5175 9 3610 5095 5177
= 5171 208
refl 5170
law 5180
subst 5179 7 9 534 5181
subst 5172 5173 5154 5178 5182
addS 6 1
law 5184
subst 5169 5170 5154 5183 5185
intro 5186
gen 5187
mp 5157 5167 5188
gen 5189
mp 12 5152 5190
intro 5191
+ 0 208
= 5193 208
imp 3 5194
all 5195
= 2902 0
ind 3
mp 5197 5198 2904
+ 0 6
= 5200 1
s 2
s 5125
= 5203 208
refl 5202
law 5205
subst 5204 2 1 534 5206
addS 0 1
law 5208
subst 5201 5202 208 5207 5209
intro 5210
gen 5211
mp 5196 5199 5212
mp 4 5192 5213"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 17
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 1
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 17 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 1 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, ((((n2 * n0) * n3) = n1) → False)) → False)))) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (∃ n3 : Nat, (((n2 * n0) * n3) = n1))))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) :=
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
