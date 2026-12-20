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
  peanis_table% "v n4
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
v n5
* 15 1
= 16 3
imp 17 5
all 18
imp 19 5
v n2
* 21 1
= 22 3
imp 23 5
all 24
imp 25 5
imp 8 26
imp 20 27
all 28
imp 29 5
imp 14 30
imp 31 5
imp 32 5
imp 8 33
imp 34 5
* 3 1
= 36 21
imp 37 5
all 38
imp 39 5
imp 35 40
all 41
imp 42 26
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
imp 218 86
all 233
imp 234 86
imp 235 193
all 236
= 56 17
imp 238 86
all 239
imp 240 86
imp 241 241
imp 94 242
all 243
imp 244 86
imp 89 245
imp 246 86
imp 247 86
imp 94 248
imp 249 86
all 250
+ 51 1
= 252 5
imp 253 86
all 254
imp 255 86
imp 256 199
all 257
= 252 6
imp 259 86
all 260
imp 261 86
all 262
s 114
= 7 264
imp 265 86
all 266
imp 267 86
* 264 1
+ 269 5
= 270 17
imp 271 86
all 272
imp 273 86
imp 274 86
imp 268 275
imp 276 86
imp 277 86
all 278
imp 279 86
all 280
all 281
= 7 114
imp 283 86
all 284
imp 285 86
+ 66 1
= 287 114
imp 288 86
imp 286 289
imp 290 86
imp 291 86
all 292
imp 293 86
imp 294 86
all 295
imp 296 86
imp 256 297
all 298
all 299
= 17 0
= 1 114
imp 301 302
= 252 114
imp 304 86
all 305
imp 306 86
* 114 1
+ 308 5
= 309 129
imp 310 86
all 311
imp 312 86
imp 313 86
imp 286 314
imp 315 86
imp 307 316
imp 317 86
imp 303 318
imp 319 86
imp 291 320
all 321
all 322
all 323
all 324
= 5 0
= 1 17
imp 326 327
= 252 17
imp 329 86
all 330
imp 331 86
= 7 17
imp 333 86
all 334
imp 335 86
+ 67 5
= 337 114
imp 338 86
all 339
imp 340 86
imp 341 86
imp 336 342
imp 343 86
imp 332 344
imp 345 86
imp 328 346
imp 347 86
imp 348 86
all 349
imp 350 86
all 351
all 352
imp 175 110
all 354
all 355
= 56 114
imp 357 86
all 358
imp 359 86
= 56 129
imp 361 86
all 362
imp 363 86
imp 360 241
imp 364 365
all 366
imp 367 86
imp 241 368
imp 369 86
imp 370 86
imp 360 371
imp 372 86
imp 364 241
imp 360 374
all 375
imp 376 86
imp 360 377
imp 378 86
imp 379 86
imp 241 380
imp 381 86
imp 373 382
all 383
all 384
all 385
= 308 17
imp 387 86
all 388
imp 389 86
= 308 18
imp 391 86
all 392
imp 393 86
= 308 5
imp 395 86
all 396
imp 397 86
imp 394 398
imp 390 399
all 400
all 401
all 402
imp 394 390
imp 398 404
all 405
all 406
all 407
+ 17 150
+ 0 308
= 409 410
imp 411 86
all 412
imp 413 86
imp 414 86
all 415
imp 416 86
= 67 5
imp 418 86
all 419
imp 420 86
imp 417 421
all 422
all 423
v n5
* 425 5
+ 129 426
* 425 1
+ 114 428
= 427 429
imp 430 86
all 431
imp 432 86
imp 433 86
all 434
imp 435 86
+ 114 426
+ 17 428
= 437 438
imp 439 86
all 440
imp 441 86
imp 442 86
all 443
imp 444 86
= 427 438
imp 446 86
all 447
imp 448 86
imp 449 86
all 450
imp 451 86
imp 445 452
imp 436 453
all 454
all 455
all 456
all 457
* 129 5
+ 114 459
* 129 1
+ 17 461
= 460 462
imp 463 86
all 464
imp 465 86
imp 466 86
all 467
imp 468 86
+ 17 459
+ 114 461
= 470 471
imp 472 86
all 473
imp 474 86
imp 475 86
all 476
imp 477 86
imp 469 478
all 479
all 480
all 481
= 461 114
imp 483 86
all 484
imp 485 86
imp 469 445
imp 486 487
all 488
all 489
all 490
all 491
imp 421 417
all 493
all 494
= 56 425
imp 496 86
all 497
imp 498 86
imp 499 241
imp 364 500
all 501
imp 502 86
imp 364 503
imp 504 86
imp 505 86
imp 360 506
imp 507 86
imp 360 500
all 509
imp 510 86
imp 364 511
imp 512 86
imp 513 86
imp 241 514
imp 515 86
imp 508 516
imp 436 517
all 518
all 519
all 520
all 521
imp 301 326
= 7 129
imp 524 86
all 525
imp 526 86
* 114 17
+ 528 1
= 529 129
imp 530 86
imp 527 531
imp 532 86
imp 533 86
all 534
imp 535 86
imp 307 536
imp 537 86
imp 523 538
imp 539 86
imp 291 540
all 541
all 542
all 543
all 544
imp 326 193
imp 332 294
imp 547 86
imp 546 548
imp 549 86
imp 550 86
all 551
imp 552 86
all 553
all 554
imp 202 336
all 556
all 557
s 129
+ 559 1
s 425
= 560 561
imp 562 86
all 563
imp 564 86
* 559 5
+ 566 114
= 567 425
* 559 1
+ 569 17
= 570 425
imp 571 206
imp 568 572
imp 565 573
all 574
all 575
all 576
all 577
all 578
all 579
+ 264 1
= 581 425
imp 582 86
all 583
imp 584 86
* 129 114
+ 586 17
= 587 425
imp 588 86
imp 585 589
imp 590 86
= 7 425
imp 592 86
all 593
imp 594 86
+ 459 1
= 596 425
imp 597 86
imp 595 598
imp 599 86
= 114 5
= 17 1
imp 602 86
imp 601 603
imp 604 86
imp 600 605
imp 591 606
all 607
all 608
all 609
all 610
all 611
all 612
imp 320 291
imp 540 614
imp 307 615
all 616
all 617
all 618
all 619
imp 320 288
imp 540 621
all 622
all 623
all 624
all 625
+ 129 308
= 409 627
imp 628 86
all 629
imp 630 86
imp 631 86
all 632
imp 633 86
imp 348 634
all 635
all 636
all 637
= 114 0
= 5 17
imp 639 640
= 252 129
imp 642 86
all 643
imp 644 86
= 171 129
imp 646 86
all 647
imp 648 86
+ 461 17
= 650 114
imp 651 86
all 652
imp 653 86
imp 654 86
imp 649 655
imp 656 86
imp 645 657
imp 658 86
imp 641 659
imp 660 86
imp 499 374
all 662
imp 663 86
imp 360 664
imp 665 86
imp 666 86
imp 364 667
imp 668 86
imp 516 669
imp 661 670
all 671
all 672
all 673
all 674
= 25 114
imp 676 86
all 677
imp 678 86
imp 373 86
all 680
imp 681 86
imp 679 682
all 683
all 684
all 685
all 682
all 687
imp 301 193
+ 150 1
= 690 129
imp 691 86
imp 527 692
imp 693 86
imp 694 86
all 695
imp 696 86
imp 307 697
imp 698 86
imp 689 699
imp 700 86
imp 701 106
imp 540 702
all 703
all 704
all 705
all 706
= 690 17
imp 708 86
imp 527 709
imp 710 86
imp 711 86
all 712
imp 713 86
imp 307 714
imp 715 86
imp 689 716
imp 717 86
imp 718 418
imp 390 719
all 720
all 721
all 722
= 308 66
imp 724 86
all 725
imp 726 86
imp 390 727
all 728
all 729
all 730
imp 421 398
imp 390 732
all 733
all 734
all 735
* 528 1
= 737 150
imp 738 86
all 739
imp 740 86
imp 421 741
all 742
all 743
all 744
imp 301 86
imp 741 421
imp 746 747
all 748
all 749
all 750
= 308 425
imp 752 86
all 753
imp 754 86
= 308 129
imp 756 86
all 757
imp 758 86
v n6
= 56 760
imp 761 86
all 762
imp 763 86
imp 499 364
imp 764 765
all 766
imp 767 86
imp 759 768
imp 769 86
imp 770 86
imp 755 771
imp 772 86
* 17 425
= 56 774
imp 775 86
all 776
imp 777 86
* 17 129
= 56 779
imp 780 86
all 781
imp 782 86
* 17 114
= 56 784
imp 785 86
all 786
imp 787 86
imp 783 788
imp 778 789
imp 773 790
all 791
all 792
all 793
all 794
all 795
= 0 0
imp 797 193
= 252 0
imp 799 86
all 800
imp 801 86
= 7 0
imp 803 86
all 804
imp 805 86
* 0 5
+ 807 1
= 808 17
imp 809 86
imp 806 810
imp 811 86
imp 812 86
all 813
imp 814 86
imp 802 815
imp 816 86
imp 798 817
imp 818 86
imp 819 193
all 820
all 821
= 67 129
imp 823 86
all 824
imp 825 86
= 67 114
imp 827 86
all 828
imp 829 86
imp 364 360
imp 499 831
all 832
imp 833 86
imp 830 834
imp 835 86
imp 836 86
imp 826 837
imp 838 86
= 287 586
imp 840 86
imp 286 841
imp 842 86
imp 843 86
all 844
imp 845 86
imp 332 846
imp 847 86
imp 546 848
imp 849 86
= 461 5
imp 851 86
all 852
imp 853 86
= 428 5
imp 855 86
all 856
imp 857 86
imp 854 421
imp 858 859
all 860
imp 861 86
imp 398 862
imp 863 86
imp 864 86
imp 854 865
imp 866 86
imp 850 867
imp 839 868
all 869
all 870
all 871
all 872
imp 398 421
imp 854 874
all 875
imp 876 86
imp 421 877
imp 878 86
imp 879 86
imp 398 880
imp 881 86
imp 882 86
all 883
imp 884 86
all 885
all 886
imp 867 86
all 888
* 760 1
= 890 5
imp 891 86
all 892
imp 893 86
imp 894 874
all 895
imp 896 86
imp 421 897
imp 898 86
imp 899 86
imp 858 900
imp 901 86
imp 902 86
all 903
imp 904 86
hyp
spec 886 17 906
spec 905 5 907
= 461 17
imp 909 86
all 910
imp 911 86
imp 421 854
imp 912 913
= 428 17
imp 915 86
all 916
imp 917 86
imp 421 858
imp 918 919
all 920
spec 735 17 906
spec 921 1 922
spec 914 5 923
mp 864 906 906
intro 925
intro 926
mp 866 906 927
intro 928
dne 929
mp 398 906 906
intro 931
intro 932
mp 863 930 933
intro 934
dne 935
mp 398 924 936
imp 858 421
imp 894 938
all 939
imp 940 86
imp 854 941
imp 942 86
imp 943 86
imp 858 944
imp 945 86
imp 946 360
spec 947 1 906
mp 867 948 906
mp 241 937 949
mp 390 906 950
intro 951
gen 952
mp 889 908 953
intro 954
dne 955
intro 956
gen 957
gen 958
gen 959
intro 960
imp 499 365
all 962
imp 963 86
imp 241 964
imp 965 86
imp 966 86
imp 364 967
imp 968 86
imp 969 86
all 970
imp 971 86
spec 687 5 906
spec 972 1 973
imp 889 86
imp 850 86
all 976
* 425 129
= 287 978
imp 979 86
imp 286 980
imp 981 86
imp 982 86
all 983
imp 984 86
imp 332 985
imp 986 86
imp 546 987
imp 988 86
imp 989 86
all 990
imp 991 86
spec 554 66 906
spec 992 1 993
imp 946 86
all 995
imp 996 86
spec 995 1 906
= 690 978
imp 999 86
imp 527 1000
imp 1001 86
imp 1002 86
all 1003
imp 1004 86
imp 307 1005
imp 1006 86
imp 689 1007
imp 1008 86
imp 1009 946
imp 773 1010
= 67 760
imp 1012 86
all 1013
imp 1014 86
= 67 425
imp 1016 86
all 1017
imp 1018 86
v n7
= 56 1020
imp 1021 86
all 1022
imp 1023 86
imp 764 360
imp 1024 1025
all 1026
imp 1027 86
imp 1019 1028
imp 1029 86
imp 1030 86
imp 1015 1031
imp 1032 86
* 760 425
= 287 1034
imp 1035 86
imp 286 1036
imp 1037 86
imp 1038 86
all 1039
imp 1040 86
imp 332 1041
imp 1042 86
imp 546 1043
imp 1044 86
* 1020 1
= 1046 5
imp 1047 86
all 1048
imp 1049 86
imp 894 421
imp 1050 1051
all 1052
imp 1053 86
imp 858 1054
imp 1055 86
imp 1056 86
imp 894 1057
imp 1058 86
imp 1045 1059
imp 1033 1060
all 1061
= 67 1020
imp 1063 86
all 1064
imp 1065 86
v n8
= 56 1067
imp 1068 86
all 1069
imp 1070 86
imp 1071 831
all 1072
imp 1073 86
imp 830 1074
imp 1075 86
imp 1076 86
imp 1066 1077
imp 1078 86
* 1020 114
= 287 1080
imp 1081 86
imp 286 1082
imp 1083 86
imp 1084 86
all 1085
imp 1086 86
imp 332 1087
imp 1088 86
imp 546 1089
imp 1090 86
* 1067 1
= 1092 5
imp 1093 86
all 1094
imp 1095 86
imp 1096 859
all 1097
imp 1098 86
imp 398 1099
imp 1100 86
imp 1101 86
imp 1050 1102
imp 1103 86
imp 1091 1104
imp 1079 1105
all 1106
all 1107
spec 872 114 906
spec 1108 17 1109
spec 1062 5 1110
spec 1011 1 1111
mp 839 1112 906
mp 850 1113 906
mp 867 998 1114
intro 1115
mp 997 906 1116
intro 1117
gen 1118
mp 977 994 1119
intro 1120
dne 1121
mp 975 906 1122
intro 1123
gen 1124
mp 681 974 1125
intro 1126
dne 1127
gen 1128
gen 1129
mp 887 961 1130
intro 1131
imp 326 86
mp 836 906 906
intro 1134
intro 1135
mp 838 906 1136
intro 1137
dne 1138
mp 830 906 906
intro 1140
intro 1141
mp 835 1139 1142
intro 1143
dne 1144
spec 916 1 906
= 114 195
imp 1147 86
all 1148
spec 200 17 906
mp 746 1150 906
= 426 17
* 426 195
= 1153 222
* 760 17
* 1155 195
* 114 195
= 1156 1157
= 1155 114
imp 1158 1159
* 1080 195
= 1161 223
= 1080 5
imp 1162 1163
all 1164
spec 231 426 906
spec 1165 17 1166
spec 1160 1 1167
* 1155 1
= 1169 308
* 1155 129
= 1171 1
* 425 150
* 760 148
= 1174 1
= 1034 1
* 1 129
= 461 1177
spec 63 114 906
spec 1178 17 1179
= 1 586
imp 639 301
+ 586 1
= 1183 1034
imp 1184 86
imp 595 1185
imp 1186 86
imp 1187 86
all 1188
imp 1189 86
imp 645 1190
imp 1191 86
imp 1182 1192
imp 1193 86
= 461 1034
imp 1195 86
all 1196
imp 1197 86
* 1020 760
= 428 1199
imp 1200 86
all 1201
imp 1202 86
= 129 0
imp 1204 193
= 252 425
imp 1206 86
all 1207
imp 1208 86
= 7 760
imp 1210 86
all 1211
imp 1212 86
+ 426 1
= 1214 1199
imp 1215 86
imp 1213 1216
imp 1217 86
imp 1218 86
all 1219
imp 1220 86
imp 1209 1221
imp 1222 86
imp 1205 1223
imp 1224 86
imp 1225 1195
imp 1203 1226
= 890 17
imp 1228 86
all 1229
imp 1230 86
= 425 0
imp 1232 193
= 252 760
imp 1234 86
all 1235
imp 1236 86
= 7 1020
imp 1238 86
all 1239
imp 1240 86
* 760 5
+ 1242 1
= 1243 17
imp 1244 86
imp 1241 1245
imp 1246 86
imp 1247 86
all 1248
imp 1249 86
imp 1237 1250
imp 1251 86
imp 1233 1252
imp 1253 86
imp 1254 855
imp 1231 1255
all 1256
spec 722 114 906
spec 1257 978 1258
spec 1227 17 1259
= 461 760
imp 1261 86
all 1262
imp 1263 86
= 428 1020
imp 1265 86
all 1266
imp 1267 86
* 1020 5
= 428 1269
imp 1270 86
all 1271
imp 1272 86
imp 1268 1273
= 890 66
imp 1275 86
all 1276
imp 1277 86
imp 1231 1278
all 1279
spec 730 114 906
spec 1280 425 1281
spec 1274 129 1282
= 461 425
imp 1284 86
all 1285
imp 1286 86
imp 764 499
imp 1024 1288
all 1289
imp 1290 86
imp 1287 1291
imp 1292 86
imp 1293 86
imp 1264 1294
mp 1264 906 906
intro 1296
intro 1297
mp 1295 906 1298
intro 1299
dne 1300
mp 1264 1283 1301
mp 1198 1260 1302
mp 1194 1303 906
refl 528
law 1305
subst 1181 528 978 1304 1306
subst 1176 528 784 1180 1307
= 1174 890
refl 1173
law 1310
subst 1309 150 129 906 1311
subst 1175 978 784 1308 1312
* 114 425
* 5 1314
= 1 1174
* 5 114
* 425 1317
* 760 779
= 1319 1
* 425 114
* 5 1321
* 760 129
* 17 1323
= 1324 67
* 1 760
= 890 1326
spec 63 425 906
spec 1327 114 1328
refl 1322
law 1330
subst 1325 1321 1314 1329 1331
* 5 425
* 1333 114
* 17 760
* 1335 1
* 17 890
= 1336 1337
* 150 1
* 114 56
= 1339 1340
all 1341
spec 83 5 906
spec 1342 425 1343
spec 1338 114 1344
* 426 114
= 1171 1177
spec 1327 5 1328
refl 1346
law 1349
subst 1347 426 1333 1348 1350
= 1 1171
* 760 67
= 1169 1353
* 1269 1
* 1020 56
= 1355 1356
all 1357
spec 83 425 906
spec 1358 5 1359
spec 1354 114 1360
subst 1352 1346 1318 1361 1350
subst 1320 1346 1334 1351 1362
subst 1320 1334 1322 1345 1363
subst 1320 1322 1315 1332 1364
spec 1178 5 1179
subst 1309 150 1317 1366 1311
subst 1175 1318 1315 1365 1367
subst 1316 1173 1315 1368 1311
* 1335 129
= 1370 1
subst 1371 1322 1315 1332 1345
subst 1172 1334 1315 1372 1351
subst 1172 1315 1173 1369 1373
subst 1172 1173 784 1313 1374
subst 1170 114 195 906 1375
mp 1154 1168 1376
mp 1152 906 1377
intro 1378
gen 1379
mp 1149 1151 1380
intro 1381
dne 1382
mp 851 1146 1383
intro 1384
mp 918 906 1385
intro 1386
gen 1387
mp 829 1145 1388
intro 1389
dne 1390
mp 854 906 1391
mp 826 906 906
intro 1393
intro 1394
mp 838 906 1395
intro 1396
dne 1397
spec 910 1 906
= 459 17
* 459 195
= 1401 222
* 425 17
* 1403 195
= 1404 1157
= 1403 114
imp 1405 1406
* 760 114
* 1408 195
= 1409 223
= 1408 5
imp 1410 1411
all 1412
spec 231 459 906
spec 1413 17 1414
spec 1407 1 1415
* 1403 1
= 1417 308
* 1403 129
= 1419 1
* 150 129
* 148 425
= 1422 1
* 1 425
= 1422 1424
refl 1421
law 1426
subst 1425 150 425 906 1427
subst 1423 978 784 1308 1428
* 114 129
* 5 1430
= 1 1422
* 1317 129
* 779 1
* 17 461
= 1434 1435
spec 1342 114 1343
spec 1436 129 1437
subst 1425 150 1317 1366 1427
subst 1423 1433 1431 1438 1439
subst 1432 1421 1431 1440 1427
* 5 129
* 1442 114
* 774 129
= 1444 1
* 5 586
* 17 978
= 1447 67
= 428 1424
spec 63 129 906
spec 1449 114 1450
refl 1446
law 1452
subst 1448 586 1430 1451 1453
* 774 1
* 17 428
= 1455 1456
spec 1342 129 1343
spec 1457 114 1458
subst 1445 1446 1431 1454 1459
= 1419 1177
spec 1449 5 1450
* 459 114
refl 1463
law 1464
subst 1461 459 1442 1462 1465
subst 1420 1443 1431 1460 1466
subst 1420 1431 1421 1441 1467
subst 1420 1421 784 1429 1468
subst 1418 114 195 906 1469
mp 1402 1416 1470
mp 1400 906 1471
intro 1472
gen 1473
mp 1149 1151 1474
intro 1475
dne 1476
mp 395 1399 1477
intro 1478
mp 912 906 1479
intro 1480
gen 1481
mp 825 1398 1482
intro 1483
dne 1484
mp 398 906 1485
= 428 1442
imp 1487 86
all 1488
= 428 1333
imp 1490 86
all 1491
imp 1492 86
* 5 760
= 428 1494
imp 1495 86
all 1496
imp 1497 86
imp 1295 86
= 428 760
imp 1500 86
all 1501
imp 1502 86
imp 1024 764
imp 1071 1504
all 1505
imp 1506 86
imp 1503 1507
imp 1508 86
imp 1509 86
imp 1268 1510
imp 1511 86
* 17 1020
= 56 1513
imp 1514 86
all 1515
imp 1516 86
= 56 1335
imp 1518 86
all 1519
imp 1520 86
imp 1521 778
imp 1517 1522
imp 1512 1523
= 890 1067
imp 1525 86
all 1526
imp 1527 86
= 890 1020
imp 1529 86
all 1530
imp 1531 86
v n9
= 56 1533
imp 1534 86
all 1535
imp 1536 86
imp 1071 1024
imp 1537 1538
all 1539
imp 1540 86
imp 1532 1541
imp 1542 86
imp 1543 86
imp 1528 1544
imp 1545 86
* 17 1067
= 56 1547
imp 1548 86
all 1549
imp 1550 86
imp 1517 1521
imp 1551 1552
imp 1546 1553
all 1554
= 308 1533
imp 1556 86
all 1557
imp 1558 86
= 308 1067
imp 1560 86
all 1561
imp 1562 86
v n10
= 56 1564
imp 1565 86
all 1566
imp 1567 86
imp 1537 364
imp 1568 1569
all 1570
imp 1571 86
imp 1563 1572
imp 1573 86
imp 1574 86
imp 1559 1575
imp 1576 86
* 17 1533
= 56 1578
imp 1579 86
all 1580
imp 1581 86
imp 1551 788
imp 1582 1583
imp 1577 1584
all 1585
all 1586
= 308 1564
imp 1588 86
all 1589
imp 1590 86
v n11
= 56 1592
imp 1593 86
all 1594
imp 1595 86
imp 1596 765
all 1597
imp 1598 86
imp 759 1599
imp 1600 86
imp 1601 86
imp 1591 1602
imp 1603 86
* 17 1564
= 56 1605
imp 1606 86
all 1607
imp 1608 86
imp 1609 789
imp 1604 1610
all 1611
all 1612
all 1613
spec 795 425 906
spec 1614 129 1615
spec 1587 114 1616
spec 1555 1 1617
spec 1524 129 1618
mp 1499 1619 906
spec 1327 1 1328
= 1 1242
refl 428
law 1623
subst 1622 428 5 906 1624
subst 602 428 1424 1621 1625
subst 894 5 1424 1626 906
mp 1498 1620 1627
spec 1491 1 906
spec 1449 1 1450
mp 1178 1629 1630
intro 1631
mp 1493 1628 1632
spec 484 1 906
= 425 195
imp 1635 86
all 1636
imp 1204 86
spec 200 129 906
mp 1638 1639 906
= 459 114
= 1401 1157
* 129 195
= 1404 1643
= 1403 129
imp 1644 1645
spec 1413 114 1414
spec 1646 1 1647
= 1417 461
* 1403 760
= 1650 1
* 978 5
* 1034 17
= 1653 1
* 1199 5
* 1067 1020
* 1656 17
= 1657 1
* 1020 1242
* 1020 17
* 1067 1660
= 1661 1
* 1020 774
* 114 760
* 1067 1664
= 1665 1
* 1660 425
* 1067 114
* 1668 760
= 1669 1326
refl 1667
law 1671
subst 1670 1660 114 906 1672
* 425 1020
* 17 1674
= 1 1669
= 1669 1
* 1513 425
* 114 1067
* 1679 760
= 1680 1
* 1020 425
* 17 1682
* 1067 760
* 114 1684
= 1685 308
* 1 1067
= 1092 1687
spec 63 1020 906
spec 1688 425 1689
refl 1683
law 1691
subst 1686 1682 1674 1690 1692
* 1679 1
* 114 1092
= 1694 1695
* 459 1
* 129 56
= 1697 1698
all 1699
spec 83 17 906
spec 1700 1020 1701
spec 1696 425 1702
subst 1681 1683 1675 1693 1703
spec 1688 17 1689
subst 1670 1660 1513 1705 1672
subst 1677 1678 1675 1704 1706
subst 1676 1667 1675 1707 1672
* 1668 1
* 1067 308
= 1709 1710
* 1533 5
* 1712 1
* 1533 56
= 1713 1714
all 1715
spec 83 1020 906
spec 1716 17 1717
spec 1711 425 1718
subst 1676 1667 1663 1719 1672
subst 1666 1667 1678 1706 1720
subst 1666 1678 1683 1703 1721
subst 1666 1683 1675 1693 1722
subst 1666 1675 1667 1708 1723
subst 1666 1667 1314 1673 1724
= 1661 1092
refl 1659
law 1727
subst 1726 1242 774 906 1728
subst 1662 1663 1314 1725 1729
* 760 1020
* 5 1731
= 1 1661
* 1020 1494
* 1067 1513
= 1735 1
* 5 1199
* 17 1656
= 1738 67
spec 1688 760 1689
refl 1737
law 1741
subst 1739 1199 1731 1740 1742
* 5 1020
* 1744 760
* 1547 1
* 17 1092
= 1746 1747
spec 1342 1020 1343
spec 1748 760 1749
* 1269 760
* 1067 17
* 1752 1020
* 1 1020
= 1753 1754
spec 1688 5 1689
refl 1751
law 1757
subst 1755 1269 1744 1756 1758
= 1 1753
* 1752 1
* 1067 67
= 1761 1762
spec 1716 5 1717
spec 1763 760 1764
subst 1760 1751 1734 1765 1758
subst 1736 1751 1745 1759 1766
subst 1736 1745 1737 1750 1767
subst 1736 1737 1732 1743 1768
= 1046 1754
spec 63 760 906
spec 1770 5 1771
subst 1726 1242 1494 1772 1728
subst 1662 1734 1732 1769 1773
subst 1733 1659 1732 1774 1728
* 1731 5
* 1020 1067
* 1777 17
= 1778 1
* 760 1744
* 1020 1547
= 1781 1
* 1494 1020
* 1513 1
* 17 1046
= 1784 1785
spec 1342 760 1343
spec 1786 1020 1787
* 1242 1020
* 1660 1067
= 1790 1687
refl 1789
law 1792
subst 1791 1242 1494 1772 1793
= 1 1790
* 1660 1
* 1020 67
= 1796 1797
* 1067 5
* 1799 1
* 1067 56
= 1800 1801
all 1802
spec 83 760 906
spec 1803 5 1804
spec 1798 1020 1805
subst 1795 1789 1780 1806 1793
subst 1782 1789 1783 1794 1807
subst 1782 1783 1732 1788 1808
* 760 1269
* 1020 1752
= 1811 1046
refl 1810
law 1813
subst 1812 1269 1744 1756 1814
* 1777 1
* 1020 1092
= 1816 1817
spec 1803 1020 1804
spec 1818 5 1819
subst 1779 1810 1780 1815 1820
subst 1779 1780 1732 1809 1821
* 1 17
= 1657 1823
refl 1655
law 1825
subst 1824 1199 1731 1740 1826
subst 1658 1776 1732 1822 1827
subst 1658 1732 1659 1775 1828
subst 1658 1659 1314 1730 1829
= 1653 1823
imp 1232 1204
+ 1034 1
= 1833 1656
imp 1834 86
imp 1241 1835
imp 1836 86
imp 1837 86
all 1838
imp 1839 86
imp 1237 1840
imp 1841 86
imp 1832 1842
imp 1843 86
= 890 1656
imp 1845 86
all 1846
imp 1847 86
* 1533 1067
= 1046 1849
imp 1850 86
all 1851
imp 1852 86
= 760 0
imp 1854 193
= 252 1020
imp 1856 86
all 1857
imp 1858 86
= 7 1067
imp 1860 86
all 1861
imp 1862 86
+ 1269 1
= 1864 1849
imp 1865 86
imp 1863 1866
imp 1867 86
imp 1868 86
all 1869
imp 1870 86
imp 1859 1871
imp 1872 86
imp 1855 1873
imp 1874 86
imp 1875 1845
imp 1853 1876
= 1092 17
imp 1878 86
all 1879
imp 1880 86
= 1020 0
imp 1882 193
= 252 1067
imp 1884 86
all 1885
imp 1886 86
= 7 1533
imp 1888 86
all 1889
imp 1890 86
+ 1799 1
= 1892 17
imp 1893 86
imp 1891 1894
imp 1895 86
imp 1896 86
all 1897
imp 1898 86
imp 1887 1899
imp 1900 86
imp 1883 1901
imp 1902 86
imp 1903 1047
imp 1881 1904
all 1905
spec 722 425 906
spec 1906 1199 1907
spec 1877 129 1908
= 1046 1533
imp 1910 86
all 1911
imp 1912 86
= 1046 1712
imp 1914 86
all 1915
imp 1916 86
imp 1913 1917
= 1092 66
imp 1919 86
all 1920
imp 1921 86
imp 1881 1922
all 1923
spec 730 425 906
spec 1924 1020 1925
spec 1918 760 1926
mp 1528 906 906
intro 1928
intro 1929
mp 1545 906 1930
intro 1931
dne 1932
mp 1528 1927 1933
mp 1848 1909 1934
mp 1844 1935 906
refl 1652
law 1937
subst 1831 978 1199 1936 1938
subst 1654 1655 1314 1830 1939
* 129 425
* 5 1941
= 1 1653
* 1941 5
* 425 760
* 1945 17
= 1946 1
* 129 1333
* 425 1335
= 1949 1
* 1442 425
spec 1457 425 1458
* 459 425
= 1650 1326
refl 1953
law 1955
subst 1954 459 1442 1462 1956
= 1 1650
* 425 67
= 1417 1959
* 1242 1
* 760 56
= 1961 1962
all 1963
spec 83 129 906
spec 1964 5 1965
spec 1960 425 1966
subst 1958 1953 1948 1967 1956
subst 1950 1953 1951 1957 1968
subst 1950 1951 1942 1952 1969
* 129 426
* 425 1155
= 1972 428
refl 1971
law 1974
subst 1973 426 1333 1348 1975
* 1945 1
* 425 890
= 1977 1978
spec 1964 425 1965
spec 1979 5 1980
subst 1947 1971 1948 1976 1981
subst 1947 1948 1942 1970 1982
spec 1327 129 1328
subst 1831 978 1941 1984 1938
subst 1654 1944 1942 1983 1985
subst 1943 1652 1942 1986 1938
subst 1651 1951 1942 1952 1957
subst 1651 1942 1652 1987 1988
subst 1651 1652 1314 1940 1989
subst 1649 425 195 906 1990
mp 1642 1648 1991
mp 1641 906 1992
intro 1993
gen 1994
mp 1637 1640 1995
intro 1996
dne 1997
mp 387 1634 1998
intro 1999
mp 486 906 2000
intro 2001
gen 2002
mp 1489 1633 2003
intro 2004
dne 2005
mp 390 906 2006
intro 2007
gen 2008
mp 857 906 2009
intro 2010
dne 2011
intro 2012
intro 2013
gen 2014
mp 861 1486 2015
intro 2016
mp 864 1392 2017
intro 2018
mp 867 906 2019
intro 2020
= 1 5
= 808 586
imp 2023 86
imp 806 2024
imp 2025 86
imp 2026 86
all 2027
imp 2028 86
imp 802 2029
imp 2030 86
imp 798 2031
imp 2032 86
= 808 978
imp 2034 86
imp 806 2035
imp 2036 86
imp 2037 86
all 2038
imp 2039 86
imp 802 2040
imp 2041 86
imp 798 2042
imp 2043 86
imp 2044 193
spec 821 528 906
spec 2045 1 2046
imp 193 326
* 5 17
+ 2049 1
= 2050 978
imp 2051 86
imp 336 2052
imp 2053 86
imp 2054 86
all 2055
imp 2056 86
imp 256 2057
imp 2058 86
imp 2048 2059
imp 2060 86
subst 2061 5 0 906 906
mp 2033 2047 2062
refl 1
law 2064
subst 2022 1 0 2063 2065
= 308 0
imp 2067 86
all 2068
imp 2069 86
= 48 5
imp 2071 86
all 2072
imp 2073 86
imp 854 2074
imp 858 2075
all 2076
imp 2077 86
imp 2070 2078
imp 2079 86
= 461 0
imp 2081 86
all 2082
imp 2083 86
spec 94 114 906
mp 2084 906 2085
spec 94 17 906
mp 2070 906 2087
imp 894 854
imp 1264 2089
spec 921 129 922
spec 2090 1 2091
mp 755 906 906
intro 2093
intro 2094
mp 772 906 2095
intro 2096
dne 2097
mp 755 2092 2098
mp 858 2099 906
subst 241 17 0 906 2100
intro 2101
intro 2102
gen 2103
mp 2077 2088 2104
intro 2105
mp 2080 2086 2106
intro 2107
subst 946 0 1 2066 2108
mp 867 906 2109
intro 2110
mp 1133 2021 2111
intro 2112
dne 2113
intro 2114
intro 2115
gen 2116
gen 2117
gen 2118
gen 2119
mp 873 1132 2120
intro 2121
mp 798 906 906
intro 2123
intro 2124
mp 818 906 2125
intro 2126
dne 2127
refl 0
law 2129
mp 797 2128 2130
intro 2131
gen 2132
gen 2133
mp 822 2122 2134
intro 2135
= 56 1664
imp 2137 86
all 2138
imp 2139 86
= 56 1314
imp 2141 86
all 2142
imp 2143 86
* 129 1020
= 56 2145
imp 2146 86
all 2147
imp 2148 86
* 129 760
= 56 2150
imp 2151 86
all 2152
imp 2153 86
imp 2154 241
imp 2149 2155
all 2156
imp 2157 86
imp 2144 2158
imp 2159 86
imp 2160 86
imp 2140 2161
imp 2162 86
imp 2163 86
all 2164
* 425 1067
= 56 2166
imp 2167 86
all 2168
imp 2169 86
imp 2170 365
all 2171
imp 2172 86
imp 241 2173
imp 2174 86
imp 2175 86
imp 2149 2176
imp 2177 86
imp 2178 86
all 2179
imp 2180 86
spec 687 1442 906
spec 2181 1317 2182
= 67 1430
imp 2184 86
all 2185
imp 2186 86
= 308 1314
imp 2188 86
all 2189
imp 2190 86
= 308 1664
imp 2192 86
all 2193
imp 2194 86
mp 2160 906 906
intro 2196
intro 2197
mp 2162 906 2198
intro 2199
dne 2200
mp 2157 906 906
intro 2202
intro 2203
mp 2159 2201 2204
intro 2205
dne 2206
spec 2156 17 2207
= 774 774
spec 2193 425 906
refl 774
law 2211
mp 2209 2210 2212
intro 2213
mp 2195 2208 2214
= 779 779
spec 2189 129 906
refl 779
law 2218
mp 2216 2217 2219
intro 2220
mp 2191 2215 2221
= 308 1941
imp 2223 86
all 2224
imp 2225 86
= 67 1941
imp 2227 86
all 2228
imp 2229 86
imp 398 854
imp 486 2231
spec 921 5 922
spec 2232 1430 2233
= 308 2150
imp 2235 86
all 2236
imp 2237 86
= 308 2145
imp 2239 86
all 2240
imp 2241 86
= 56 1674
imp 2243 86
all 2244
imp 2245 86
imp 2246 360
imp 2170 2247
= 67 2150
imp 2249 86
all 2250
imp 2251 86
all 2248
imp 2253 86
imp 2252 2254
= 67 2145
imp 2256 86
all 2257
imp 2258 86
imp 2255 86
imp 2260 86
imp 2259 2261
mp 2260 906 906
intro 2263
intro 2264
mp 2262 906 2265
intro 2266
dne 2267
mp 2253 906 906
intro 2269
intro 2270
mp 2255 2268 2271
intro 2272
dne 2273
spec 2248 17 2274
mp 2242 2275 906
mp 2238 2276 906
mp 390 2234 2277
= 56 1945
imp 2279 86
all 2280
imp 2281 86
= 1417 426
imp 2283 86
all 2284
imp 2285 86
imp 421 2286
= 1169 1242
imp 2288 86
all 2289
imp 2290 86
imp 421 2291
all 2292
spec 744 114 906
spec 2293 1 2294
spec 2287 129 2295
mp 1509 906 906
intro 2297
intro 2298
mp 1511 906 2299
intro 2300
dne 2301
mp 1506 906 906
intro 2303
intro 2304
mp 1508 2302 2305
intro 2306
dne 2307
spec 1505 1 2308
= 1697 2145
imp 2310 86
all 2311
imp 2312 86
imp 639 86
imp 2286 421
imp 1638 2315
imp 1232 86
imp 2291 421
imp 2317 2318
all 2319
spec 750 114 906
spec 2320 1 2321
spec 2316 760 2322
mp 2314 2323 906
= 1 459
refl 308
law 2326
subst 2325 308 5 906 2327
mp 2259 906 906
intro 2329
intro 2330
mp 2262 906 2331
intro 2332
dne 2333
subst 2170 5 308 2328 2334
mp 2313 2324 2335
mp 1024 2309 2336
= 1697 2150
imp 2338 86
all 2339
imp 2340 86
spec 2316 425 2322
mp 2314 2342 906
mp 2252 906 906
intro 2344
intro 2345
mp 2255 2268 2346
intro 2347
dne 2348
subst 2246 5 308 2328 2349
mp 2341 2343 2350
mp 764 2337 2351
mp 499 2296 2352
subst 2282 308 5 906 2353
mp 2230 2278 2354
mp 2226 906 2355
intro 2356
gen 2357
mp 397 2222 2358
intro 2359
dne 2360
mp 2187 906 2361
intro 2362
gen 2363
mp 2165 2183 2364
intro 2365
dne 2366
mp 788 906 2367
intro 2368
= 1 784
* 1 114
= 2371 0
refl 5
law 2373
subst 327 5 0 906 2374
spec 49 17 906
subst 2372 0 5 2375 2376
refl 2049
law 2378
subst 2370 2049 0 2377 2379
spec 94 1 906
subst 421 0 2049 2380 2381
mp 788 906 2382
intro 2383
mp 1133 2369 2384
intro 2385
dne 2386
intro 2387
intro 2388
intro 2389
gen 2390
gen 2391
gen 2392
gen 2393
gen 2394
mp 796 2136 2395
intro 2396
spec 388 1 906
= 129 195
imp 2399 86
all 2400
spec 200 114 906
mp 2314 2402 906
= 150 17
* 150 195
= 2405 222
* 148 195
= 2407 1157
= 148 114
imp 2408 2409
* 1321 195
= 2411 223
= 1321 5
imp 2412 2413
all 2414
spec 231 150 906
spec 2415 17 2416
spec 2410 1 2417
* 148 1
= 2419 308
* 586 5
* 978 17
= 2422 1
spec 1449 17 1450
subst 2423 148 779 2424 906
= 1 2422
* 1430 5
* 1941 17
= 2428 1
* 114 1442
* 129 774
= 2431 1
* 129 67
= 2419 2433
* 426 1
* 425 56
= 2435 2436
all 2437
spec 83 114 906
spec 2438 5 2439
spec 2434 129 2440
subst 1432 1421 2430 2441 1427
subst 2432 1421 1433 1439 2442
subst 2432 1433 1431 1438 2443
* 114 459
* 129 1403
= 2446 461
refl 2445
law 2448
subst 2447 459 1442 1462 2449
* 1941 1
* 129 428
= 2451 2452
spec 2438 129 2439
spec 2453 5 2454
subst 2429 2445 2430 2450 2455
subst 2429 2430 1431 2444 2456
= 2422 1823
refl 2421
law 2459
subst 2458 586 1430 1451 2460
subst 2423 2427 1431 2457 2461
subst 2426 2421 1431 2462 2460
subst 1423 1431 2421 2463 1440
subst 1423 2421 779 2425 2464
subst 2420 129 195 906 2465
mp 2406 2418 2466
mp 2404 906 2467
intro 2468
gen 2469
mp 2401 2403 2470
intro 2471
dne 2472
mp 418 2398 2473
intro 2474
mp 390 906 2475
intro 2476
gen 2477
mp 740 906 2478
intro 2479
dne 2480
intro 2481
intro 2482
gen 2483
gen 2484
gen 2485
mp 751 2397 2486
intro 2487
* 586 1
= 2489 148
imp 2490 86
all 2491
imp 2492 86
spec 2491 1 906
= 2421 1
* 114 67
* 129 150
= 2497 461
refl 2496
law 2499
subst 2498 67 5 906 2500
* 1 784
= 1 2497
= 2497 1
* 114 1823
* 129 1317
= 2506 1
* 1 528
= 1446 56
refl 2508
law 2510
subst 2509 528 784 1180 2511
* 2371 17
* 1442 1
* 5 461
= 2514 2515
spec 83 1 906
spec 82 114 2517
spec 2516 17 2518
* 308 17
= 1463 2371
spec 1178 1 1179
refl 2520
law 2523
subst 2521 308 2371 2522 2524
= 1 1463
spec 2438 1 2439
spec 1699 17 2527
subst 2526 2520 2505 2528 2524
subst 2507 2520 2513 2525 2529
subst 2507 2513 2508 2519 2530
subst 2507 2508 2502 2512 2531
= 308 2371
spec 63 17 906
spec 2533 1 2534
subst 2498 67 1823 2535 2500
subst 2504 2505 2502 2532 2536
subst 2503 2496 2502 2537 2500
* 784 1
= 2427 1
* 17 2371
= 2430 1
* 1823 114
* 1317 1
* 5 308
= 2544 2545
spec 82 17 2517
spec 2546 114 2547
* 67 114
= 1421 1177
refl 2549
law 2551
subst 2550 67 1823 2535 2552
= 1 1421
spec 1700 1 1701
spec 1341 114 2555
subst 2554 2549 2541 2556 2552
subst 2542 2549 2543 2553 2557
subst 2542 2543 2502 2548 2558
* 17 308
= 2445 308
refl 2560
law 2562
subst 2561 308 2371 2522 2563
* 1430 1
* 114 461
= 2565 2566
spec 1700 114 1701
spec 2567 1 2568
subst 2540 2560 2541 2564 2569
subst 2540 2541 2502 2559 2570
= 2421 61
refl 737
law 2573
subst 2572 528 784 1180 2574
subst 2495 2539 2502 2571 2575
subst 2495 2502 2496 2538 2576
subst 2495 2496 150 2501 2577
mp 738 2494 2578
intro 2579
mp 2493 906 2580
intro 2581
gen 2582
mp 420 906 2583
intro 2584
dne 2585
intro 2586
gen 2587
gen 2588
gen 2589
mp 745 2488 2590
intro 2591
= 428 114
imp 2593 86
all 2594
imp 2595 86
= 1698 17
spec 2594 56 906
* 425 66
= 2599 1
* 1403 5
= 2601 1
= 2601 61
refl 1697
law 2604
subst 2603 459 114 906 2605
subst 2602 308 17 906 2606
= 1 2601
spec 1960 1 1966
subst 2608 1697 1698 2609 2605
subst 2600 1697 17 2607 2610
mp 2597 2598 2611
intro 2612
mp 2596 906 2613
intro 2614
gen 2615
mp 389 906 2616
intro 2617
dne 2618
mp 912 906 2619
intro 2620
gen 2621
mp 389 906 2622
intro 2623
dne 2624
intro 2625
intro 2626
gen 2627
gen 2628
gen 2629
mp 736 2592 2630
intro 2631
= 461 528
imp 2633 86
all 2634
imp 2635 86
* 114 61
= 2637 66
spec 2634 61 906
* 129 2049
= 2640 1
* 308 5
* 459 17
= 2643 1823
refl 2642
law 2645
subst 2644 308 17 906 2646
= 1 2643
spec 1699 5 2527
subst 2648 2642 2637 2649 2646
subst 2641 2642 66 2647 2650
mp 2638 2639 2651
intro 2652
mp 2636 906 2653
intro 2654
gen 2655
mp 389 906 2656
intro 2657
dne 2658
intro 2659
gen 2660
gen 2661
gen 2662
mp 731 2632 2663
intro 2664
= 148 1
= 148 461
imp 639 193
= 596 114
imp 2669 86
imp 595 2670
imp 2671 86
imp 2672 86
all 2673
imp 2674 86
imp 645 2675
imp 2676 86
imp 2668 2677
imp 2678 86
imp 639 326
= 149 114
imp 2681 86
imp 595 2682
imp 2683 86
imp 2684 86
all 2685
imp 2686 86
imp 645 2687
imp 2688 86
imp 2680 2689
imp 2690 86
imp 1204 301
+ 1321 1
= 2693 129
imp 2694 86
imp 1213 2695
imp 2696 86
imp 2697 86
all 2698
imp 2699 86
imp 1209 2700
imp 2701 86
imp 2692 2702
imp 2703 86
= 1214 129
imp 2705 86
imp 1213 2706
imp 2707 86
imp 2708 86
all 2709
imp 2710 86
imp 1209 2711
imp 2712 86
imp 1205 2713
imp 2714 86
imp 2715 602
imp 2704 2716
imp 1232 326
+ 1155 1
= 2719 425
imp 2720 86
imp 1241 2721
imp 2722 86
imp 2723 86
all 2724
imp 2725 86
imp 1237 2726
imp 2727 86
imp 2718 2728
imp 2729 86
= 1243 425
imp 2731 86
imp 1241 2732
imp 2733 86
imp 2734 86
all 2735
imp 2736 86
imp 1237 2737
imp 2738 86
imp 1233 2739
imp 2740 86
imp 2741 106
imp 2730 2742
all 2743
= 529 760
imp 2745 86
imp 527 2746
imp 2747 86
imp 2748 86
all 2749
imp 2750 86
imp 307 2751
imp 2752 86
imp 523 2753
imp 2754 86
= 690 760
imp 2756 86
imp 527 2757
imp 2758 86
imp 2759 86
all 2760
imp 2761 86
imp 307 2762
imp 2763 86
imp 689 2764
imp 2765 86
imp 2766 106
imp 2755 2767
all 2768
all 2769
spec 706 17 906
spec 2770 114 2771
spec 2744 5 2772
spec 2717 1 2773
mp 2691 2774 906
+ 308 0
= 2776 17
imp 2777 86
imp 645 2778
imp 2779 86
imp 1204 326
+ 1403 1
= 2782 129
imp 2783 86
imp 1213 2784
imp 2785 86
imp 2786 86
all 2787
imp 2788 86
imp 1209 2789
imp 2790 86
imp 2781 2791
imp 2792 86
imp 2672 2793
imp 2708 2730
all 2795
= 287 425
imp 2797 86
imp 286 2798
imp 2799 86
imp 2800 2755
all 2801
all 2802
spec 544 17 906
spec 2803 114 2804
spec 2796 1 2805
spec 2794 0 2806
= 0 114
imp 2808 86
= 2 129
imp 2810 86
all 2811
imp 2812 86
= 0 1
imp 2814 86
imp 2815 256
imp 104 2816
spec 212 0 906
spec 2817 114 2818
spec 104 114 906
mp 2813 2819 2820
subst 193 0 114 906 2130
mp 639 906 2822
intro 2823
mp 2809 2821 2824
mp 645 906 2825
+ 459 0
= 2827 1
subst 2325 308 2371 2522 2327
+ 2371 0
add0 2371
law 2831
+ 1 0
= 2827 2833
refl 2776
law 2835
subst 2834 308 2371 2522 2836
subst 2828 2830 2371 2832 2837
subst 2828 2371 308 2829 2838
subst 2828 308 17 906 2839
mp 2777 2826 2840
intro 2841
mp 2780 2807 2842
mp 2679 2775 2843
refl 150
law 2845
subst 2667 5 1 2844 2846
subst 2666 308 17 906 2847
mp 2404 906 2848
intro 2849
* 0 17
= 2851 1
= 807 1
= 807 61
= 1 129
refl 114
law 2856
subst 2855 114 0 906 2857
refl 48
law 2859
subst 2854 0 114 2858 2860
subst 2853 308 17 906 2861
= 1 807
spec 49 1 906
subst 2863 48 0 2864 2860
spec 49 5 906
subst 2852 0 48 2865 2866
subst 2852 48 17 2862 2867
= 148 1823
subst 2869 114 0 906 2846
subst 2666 807 17 2868 2870
mp 2404 906 2871
intro 2872
mp 2314 2850 2873
intro 2874
dne 2875
mp 2404 906 2876
intro 2877
gen 2878
mp 389 906 2879
intro 2880
dne 2881
intro 2882
intro 2883
gen 2884
gen 2885
gen 2886
mp 723 2665 2887
intro 2888
mp 537 906 906
intro 2890
intro 2891
mp 539 906 2892
intro 2893
dne 2894
= 0 17
imp 2896 86
= 2 114
imp 2898 86
all 2899
imp 2900 86
spec 2817 17 2818
spec 104 17 906
mp 2901 2902 2903
subst 193 0 17 906 2130
mp 301 906 2905
intro 2906
mp 2897 2904 2907
mp 307 2895 2908
= 149 425
imp 2910 86
imp 595 2911
imp 2912 86
imp 2913 86
all 2914
imp 2915 86
imp 645 2916
imp 2917 86
imp 2680 2918
mp 2917 906 906
intro 2920
intro 2921
mp 2919 906 2922
intro 2923
dne 2924
mp 645 2925 2825
= 114 17
imp 2927 189
= 171 425
imp 2929 86
all 2930
imp 2931 86
+ 586 5
= 2933 425
imp 2934 86
imp 2932 2935
imp 2936 86
= 581 760
imp 2938 86
all 2939
imp 2940 86
+ 978 17
= 2942 760
imp 2943 86
imp 2941 2944
imp 2945 86
= 2693 760
imp 2947 86
imp 1213 2948
imp 2949 86
= 129 114
imp 2951 603
imp 2952 86
imp 2950 2953
imp 2946 2954
= 560 1020
imp 2956 86
all 2957
imp 2958 86
+ 1034 114
= 2960 1020
imp 2961 86
imp 2959 2962
imp 2963 86
= 1243 1020
imp 2965 86
imp 1241 2966
imp 2967 86
= 425 5
= 114 1
imp 2970 86
imp 2969 2971
imp 2972 86
imp 2968 2973
imp 2964 2974
all 2975
= 581 1067
imp 2977 86
all 2978
imp 2979 86
+ 1199 17
= 2981 1067
imp 2982 86
imp 2980 2983
imp 2984 86
= 1864 1067
imp 2986 86
imp 1863 2987
imp 2988 86
= 760 5
imp 2990 603
imp 2991 86
imp 2989 2992
imp 2985 2993
all 2994
all 2995
= 581 1533
imp 2997 86
all 2998
imp 2999 86
+ 1668 17
= 3001 1533
imp 3002 86
imp 3000 3003
imp 3004 86
= 1892 1533
imp 3006 86
imp 1891 3007
imp 3008 86
imp 3009 605
imp 3005 3010
all 3011
all 3012
all 3013
= 587 1564
imp 3015 86
imp 585 3016
imp 3017 86
= 596 1564
imp 3019 86
imp 595 3020
imp 3021 86
imp 3022 605
imp 3018 3023
all 3024
all 3025
all 3026
all 3027
spec 612 425 906
spec 3028 129 3029
spec 3014 114 3030
spec 2996 5 3031
spec 2976 17 3032
spec 2955 1 3033
mp 2937 3034 906
mp 2913 3035 906
mp 2927 906 906
intro 3037
intro 3038
mp 2928 3036 3039
intro 3040
dne 3041
intro 3042
mp 2910 906 906
intro 3044
intro 3045
mp 2912 906 3046
intro 3047
dne 3048
mp 2910 3043 3049
intro 3050
mp 595 906 906
intro 3052
intro 3053
mp 2912 906 3054
intro 3055
dne 3056
mp 595 3051 3057
intro 3058
mp 2913 3059 906
mp 2927 906 3060
intro 3061
gen 3062
mp 2915 2926 3063
intro 3064
dne 3065
intro 3066
mp 530 906 906
intro 3068
intro 3069
mp 532 906 3070
intro 3071
dne 3072
mp 530 3067 3073
intro 3074
mp 527 906 906
intro 3076
intro 3077
mp 532 906 3078
intro 3079
dne 3080
mp 527 3075 3081
intro 3082
mp 533 3083 906
mp 37 906 3084
intro 3085
gen 3086
mp 535 2909 3087
intro 3088
dne 3089
mp 106 906 3090
intro 3091
mp 689 906 906
intro 3093
intro 3094
mp 700 906 3095
intro 3096
dne 3097
mp 301 3098 906
subst 2022 1 0 3099 2065
mp 523 906 906
intro 3101
intro 3102
mp 539 906 3103
intro 3104
dne 3105
mp 301 3106 906
subst 602 0 1 3100 3107
mp 106 906 3108
intro 3109
mp 746 3092 3110
intro 3111
dne 3112
intro 3113
intro 3114
gen 3115
gen 3116
gen 3117
gen 3118
mp 707 2889 3119
intro 3120
= 25 17
imp 3122 86
all 3123
imp 3124 86
= 115 114
imp 3126 86
all 3127
imp 3128 86
imp 3129 972
= 25 129
imp 3131 86
all 3132
imp 3133 86
imp 3134 682
all 3135
spec 685 5 906
spec 3136 5 3137
spec 3130 1 3138
spec 99 5 906
mp 3125 3139 3140
gen 3141
gen 3142
mp 688 3121 3143
intro 3144
= 25 264
imp 3146 86
all 3147
imp 3148 86
imp 3149 682
all 3150
all 3151
imp 685 3152
all 3153
= 25 0
imp 3155 86
all 3156
imp 3157 86
imp 3158 682
all 3159
all 3160
ind 685
imp 360 242
all 3163
imp 3164 86
imp 89 3165
imp 3166 86
imp 3167 86
imp 241 3168
imp 3169 86
spec 680 1 906
= 67 17
imp 3172 86
all 3173
imp 3174 86
imp 360 360
imp 241 3176
all 3177
imp 3178 86
imp 3175 3179
imp 3180 86
imp 3181 86
imp 421 3182
imp 3183 86
spec 236 5 906
mp 3158 3185 906
subst 327 5 0 3186 2374
spec 250 1 906
subst 3184 0 5 3187 3188
mp 3170 3171 3189
intro 3190
intro 3191
gen 3192
gen 3193
mp 3161 3162 3194
imp 301 2022
= 309 17
imp 3197 86
all 3198
imp 3199 86
imp 3200 86
imp 286 3201
imp 3202 86
imp 307 3203
imp 3204 86
imp 3196 3205
imp 3206 86
imp 3207 86
all 3208
spec 352 1 906
spec 351 5 3210
imp 669 86
all 3212
imp 3213 86
imp 516 86
all 3215
= 8 129
imp 3217 86
all 3218
imp 3219 86
= 25 425
imp 3221 86
all 3222
imp 3223 86
imp 3224 682
= 25 760
imp 3226 86
all 3227
imp 3228 86
imp 3229 682
all 3230
spec 3231 1 906
spec 3225 17 3232
= 7 559
imp 3234 86
all 3235
imp 3236 86
spec 355 1 906
spec 354 114 3238
= 115 559
imp 3240 86
all 3241
imp 3242 86
= 130 5
imp 3244 86
all 3245
imp 3246 86
imp 3247 188
imp 649 3248
= 581 17
imp 3250 86
all 3251
imp 3252 86
= 581 5
imp 3254 86
all 3255
imp 3256 86
imp 110 3257
imp 3253 3258
all 3259
spec 127 195 906
spec 3260 17 3261
spec 3249 264 3262
mp 3204 906 906
intro 3264
intro 3265
mp 3206 906 3266
intro 3267
dne 3268
mp 307 3269 2908
mp 286 906 906
intro 3271
intro 3272
mp 3202 3270 3273
intro 3274
dne 3275
mp 286 3263 3276
mp 3243 3277 906
mp 3237 3239 3278
mp 3220 3233 3279
imp 764 500
all 3281
imp 3282 86
imp 364 3283
imp 3284 86
imp 3285 86
imp 499 3286
imp 3287 86
imp 3288 86
all 3289
imp 3290 86
spec 3289 1 906
= 17 114
imp 1204 3293
+ 428 114
= 3295 129
imp 3296 86
all 3297
imp 3298 86
imp 3299 86
imp 585 3300
imp 3301 86
imp 1209 3302
imp 3303 86
imp 3294 3304
imp 3305 86
imp 764 241
imp 364 3307
all 3308
imp 3309 86
imp 499 3310
imp 3311 86
imp 3312 86
imp 360 3313
imp 3314 86
imp 3315 3288
imp 3306 3316
= 5 129
imp 1232 3318
= 171 760
imp 3320 86
all 3321
imp 3322 86
+ 890 17
= 3324 425
imp 3325 86
all 3326
imp 3327 86
imp 3328 86
imp 3323 3329
imp 3330 86
imp 1237 3331
imp 3332 86
imp 3319 3333
imp 3334 86
imp 1024 241
imp 360 3336
all 3337
imp 3338 86
imp 764 3339
imp 3340 86
imp 3341 86
imp 241 3342
imp 3343 86
imp 1024 3307
all 3345
imp 3346 86
imp 499 3347
imp 3348 86
imp 3349 86
imp 764 3350
imp 3351 86
imp 3344 3352
imp 3335 3353
all 3354
imp 1854 640
= 171 1020
imp 3357 86
all 3358
imp 3359 86
+ 1046 17
= 3361 114
imp 3362 86
all 3363
imp 3364 86
imp 3365 86
imp 3360 3366
imp 3367 86
imp 1859 3368
imp 3369 86
imp 3356 3370
imp 3371 86
imp 1071 241
imp 360 3373
all 3374
imp 3375 86
imp 1024 3376
imp 3377 86
imp 3378 86
imp 241 3379
imp 3380 86
imp 1071 374
all 3382
imp 3383 86
imp 360 3384
imp 3385 86
imp 3386 86
imp 1024 3387
imp 3388 86
imp 3381 3389
imp 3372 3390
all 3391
all 3392
spec 674 114 906
spec 3393 17 3394
spec 3355 5 3395
spec 3317 1 3396
mp 661 3397 906
mp 516 3398 906
mp 669 3292 3399
intro 3400
mp 3291 906 3401
intro 3402
gen 3403
mp 3216 3280 3404
intro 3405
dne 3406
mp 3214 906 3407
intro 3408
gen 3409
mp 3209 3211 3410
intro 3411
dne 3412
mp 682 906 3413
intro 3414
subst 3184 0 5 2375 3188
mp 3170 3171 3416
intro 3417
mp 682 906 3418
intro 3419
mp 1133 3415 3420
intro 3421
dne 3422
intro 3423
gen 3424
gen 3425
intro 3426
gen 3427
mp 3154 3195 3428
mp 686 3145 3429
intro 3430
imp 499 3307
all 3432
imp 3433 86
imp 499 3434
imp 3435 86
imp 3436 86
imp 364 3437
imp 3438 86
imp 3439 3288
imp 764 365
all 3441
imp 3442 86
imp 241 3443
imp 3444 86
imp 3445 86
imp 499 3446
imp 3447 86
imp 360 3307
all 3449
imp 3450 86
imp 499 3451
imp 3452 86
imp 3453 86
imp 241 3454
imp 3455 86
imp 3448 3456
all 3457
spec 385 17 906
spec 3458 114 3459
spec 3440 1 3460
+ 129 428
= 437 3462
imp 3463 86
all 3464
imp 3465 86
imp 3466 86
all 3467
imp 3468 86
+ 129 1242
+ 425 890
= 3470 3471
imp 3472 86
all 3473
imp 3474 86
imp 3475 86
all 3476
imp 3477 86
imp 3315 3439
imp 3478 3479
+ 425 1269
+ 114 1046
= 3481 3482
imp 3483 86
all 3484
imp 3485 86
imp 3486 86
all 3487
imp 3488 86
imp 499 3336
all 3490
imp 3491 86
imp 764 3492
imp 3493 86
imp 3494 86
imp 364 3495
imp 3496 86
imp 3497 3344
imp 3489 3498
all 3499
+ 129 1799
+ 114 1092
= 3501 3502
imp 3503 86
all 3504
imp 3505 86
imp 3506 86
all 3507
imp 3508 86
imp 364 3373
all 3510
imp 3511 86
imp 1024 3512
imp 3513 86
imp 3514 86
imp 360 3515
imp 3516 86
imp 3517 3381
imp 3509 3518
all 3519
all 3520
spec 521 114 906
spec 3521 5 3522
spec 3500 17 3523
spec 3480 1 3524
imp 1204 302
+ 428 5
= 3527 129
imp 3528 86
all 3529
imp 3530 86
imp 3531 86
imp 595 3532
imp 3533 86
imp 1209 3534
imp 3535 86
imp 3526 3536
imp 3537 86
+ 17 1242
= 3539 3471
imp 3540 86
all 3541
imp 3542 86
imp 3543 86
all 3544
imp 3545 86
imp 3538 3546
imp 326 2855
= 337 425
imp 3549 86
all 3550
imp 3551 86
imp 3552 86
imp 336 3553
imp 3554 86
imp 332 3555
imp 3556 86
imp 3548 3557
imp 3558 86
+ 760 308
= 409 3560
imp 3561 86
all 3562
imp 3563 86
imp 3564 86
all 3565
imp 3566 86
imp 3559 3567
all 3568
spec 637 17 906
spec 3569 114 3570
spec 3547 5 3571
mp 661 3572 906
mp 3469 3525 3573
mp 516 3574 906
mp 508 3461 3575
intro 3576
intro 3577
gen 3578
gen 3579
gen 3580
gen 3581
mp 675 3431 3582
intro 3583
imp 701 86
all 3585
imp 2800 86
all 3587
imp 3588 86
imp 332 3589
imp 3590 86
imp 546 3591
imp 3592 86
imp 3593 86
all 3594
imp 3595 86
spec 554 17 906
spec 3596 5 3597
+ 425 461
= 460 3599
imp 3600 86
all 3601
imp 3602 86
imp 3603 86
all 3604
imp 3605 86
spec 3604 1 906
+ 5 67
* 17 0
+ 114 3609
= 3608 3610
spec 629 0 906
= 409 1
+ 150 17
= 3614 1
* 114 0
+ 129 3616
= 1 3617
= 3617 1
+ 114 0
add0 114
law 3621
= 3617 130
mul0 17
law 3624
refl 3610
law 3626
subst 3623 3609 0 3625 3627
subst 3619 3620 114 3622 3628
subst 3618 3610 114 3629 3627
= 5 114
imp 301 3631
= 171 114
imp 3633 86
all 3634
imp 3635 86
+ 308 17
= 3637 129
imp 3638 86
all 3639
imp 3640 86
imp 3641 86
imp 3636 3642
imp 3643 86
imp 307 3644
imp 3645 86
imp 3632 3646
imp 3647 86
imp 2919 86
imp 639 2855
+ 461 5
= 3651 425
imp 3652 86
all 3653
imp 3654 86
imp 3655 86
imp 527 3656
imp 3657 86
imp 645 3658
imp 3659 86
imp 3650 3660
imp 3661 86
imp 3662 691
imp 3649 3663
= 2782 760
imp 3665 86
imp 1213 3666
imp 3667 86
imp 3668 86
all 3669
imp 3670 86
imp 1209 3671
imp 3672 86
imp 2781 3673
imp 3674 86
= 1 425
imp 1204 3676
= 3527 760
imp 3678 86
all 3679
imp 3680 86
imp 3681 86
imp 595 3682
imp 3683 86
imp 1209 3684
imp 3685 86
imp 3677 3686
imp 3687 86
imp 3688 597
imp 3675 3689
all 3690
= 529 1020
imp 3692 86
imp 527 3693
imp 3694 86
imp 3695 86
all 3696
imp 3697 86
imp 307 3698
imp 3699 86
imp 523 3700
imp 3701 86
= 1 760
imp 301 3703
= 309 1020
imp 3705 86
all 3706
imp 3707 86
imp 3708 86
imp 286 3709
imp 3710 86
imp 307 3711
imp 3712 86
imp 3704 3713
imp 3714 86
= 287 760
imp 3715 3716
imp 3702 3717
all 3718
all 3719
spec 625 114 906
spec 3720 17 3721
spec 3691 1 3722
spec 3664 5 3723
mp 701 3724 906
mp 3648 3725 906
subst 3615 114 3610 3630 3726
+ 1823 5
= 1 3614
= 3614 42
refl 337
law 3731
subst 3730 67 1823 2535 3732
subst 3729 337 3728 3733 3732
+ 5 1823
= 25 42
spec 15 5 906
spec 3736 1823 3737
= 409 25
refl 3608
law 3740
subst 3739 67 1823 2535 3741
subst 3613 3735 3728 3738 3742
subst 3613 3728 337 3734 3743
subst 3613 337 3610 3727 3744
mp 3611 3612 3745
intro 3746
mp 631 3607 3747
intro 3748
mp 3606 906 3749
intro 3750
gen 3751
mp 3586 3598 3752
intro 3753
dne 3754
intro 3755
gen 3756
gen 3757
gen 3758
mp 638 3584 3759
intro 3760
= 1183 425
imp 3762 86
imp 595 3763
imp 3764 86
imp 3765 86
all 3766
imp 3767 86
imp 645 3768
imp 3769 86
imp 1182 3770
imp 3771 86
imp 3662 533
imp 3772 3773
imp 645 3774
imp 3688 600
imp 3675 3776
imp 1209 3777
all 3778
imp 3716 86
imp 286 3780
imp 3781 86
imp 3715 3782
imp 3702 3783
imp 307 3784
all 3785
all 3786
spec 619 114 906
spec 3787 17 3788
spec 3779 5 3789
spec 3775 1 3790
mp 307 3791 2908
mp 540 3792 906
mp 320 3793 906
mp 288 906 906
intro 3795
intro 3796
mp 290 3794 3797
intro 3798
dne 3799
mp 288 906 3800
intro 3801
+ 528 5
= 3803 1
mp 303 906 906
intro 3805
intro 3806
mp 319 906 3807
intro 3808
dne 3809
mp 301 3810 906
spec 3 1 906
= 3803 13
= 528 1
= 528 1823
refl 66
law 3816
subst 3815 17 0 906 3817
subst 3814 807 0 2866 3818
refl 287
law 3820
subst 3813 66 0 3819 3821
subst 3804 2 1 3812 3822
subst 3804 1 114 3811 3823
mp 288 906 3824
intro 3825
mp 746 3802 3826
intro 3827
dne 3828
intro 3829
intro 3830
gen 3831
gen 3832
gen 3833
gen 3834
mp 626 3761 3835
intro 3836
mp 307 2895 906
= 3803 129
imp 3839 86
imp 649 3840
imp 3841 86
= 650 425
imp 3843 86
all 3844
imp 3845 86
imp 3846 86
imp 649 3847
imp 3848 86
imp 585 3844
imp 3850 86
+ 978 1
= 3852 760
imp 3853 86
imp 1213 3854
imp 3855 86
imp 640 86
imp 2970 3857
= 1214 760
imp 3859 86
imp 1213 3860
imp 3861 86
= 129 5
imp 3863 603
imp 3864 86
imp 3862 3865
imp 2946 3866
spec 2976 1 3032
spec 3867 17 3868
mp 2937 3869 906
mp 3851 3870 906
mp 640 906 906
intro 3872
intro 3873
mp 3858 3871 3874
intro 3875
dne 3876
subst 3856 5 17 3877 906
intro 3878
mp 585 906 906
mp 3843 3880 906
intro 3881
mp 3851 3879 3882
mp 591 906 3883
intro 3884
gen 3885
mp 3845 906 3886
intro 3887
dne 3888
intro 3889
mp 3846 906 906
intro 3891
intro 3892
mp 3848 906 3893
intro 3894
dne 3895
mp 3846 3890 3896
intro 3897
mp 649 906 906
intro 3899
intro 3900
mp 3848 906 3901
intro 3902
dne 3903
mp 649 3898 3904
intro 3905
imp 639 3318
imp 645 3849
imp 3908 86
imp 3907 3909
mp 3908 906 906
intro 3911
intro 3912
mp 3910 906 3913
intro 3914
dne 3915
mp 645 3916 906
mp 3849 3906 3917
intro 3918
mp 530 3919 3073
intro 3920
mp 527 3921 3081
intro 3922
mp 533 3923 906
mp 3842 906 3924
intro 3925
gen 3926
mp 535 3838 3927
intro 3928
dne 3929
intro 3930
intro 3931
intro 3932
gen 3933
gen 3934
gen 3935
gen 3936
mp 620 3837 3937
intro 3938
spec 257 129 906
= 252 264
imp 3941 86
all 3942
imp 3943 86
= 252 559
imp 3945 86
all 3946
imp 3947 86
= 560 5
imp 3949 86
all 3950
imp 3951 86
imp 3952 256
imp 3948 3953
imp 110 256
imp 332 3955
all 3956
spec 127 51 906
spec 3957 170 3958
spec 3954 129 3959
imp 104 262
spec 177 0 906
spec 3961 17 3962
mp 2901 3963 2903
mp 3944 3960 3964
intro 3880
intro 3966
mp 590 906 3967
intro 3968
dne 3969
mp 585 3965 3970
mp 1209 3940 3971
= 129 17
imp 601 86
imp 3973 3974
imp 3975 86
= 560 6
imp 3977 86
all 3978
imp 3979 86
* 195 129
+ 3981 114
= 3982 760
imp 3983 86
imp 3980 3984
imp 3985 86
* 195 17
+ 3987 5
= 3988 760
imp 3989 86
imp 175 3990
imp 3991 86
= 115 425
imp 3993 86
all 3994
imp 3995 86
+ 425 1
= 3997 114
imp 3998 86
all 3999
imp 4000 86
+ 760 1
= 4002 5
imp 4003 86
all 4004
imp 4005 86
= 8 760
imp 4007 86
all 4008
imp 4009 86
= 425 1
imp 4010 4011
imp 4006 4012
spec 216 129 906
spec 4013 17 4014
= 581 170
imp 4016 86
all 4017
imp 4018 86
* 6 114
+ 4020 17
= 4021 1020
+ 55 129
= 4023 1020
imp 4024 3220
imp 4022 4025
imp 4019 4026
= 560 264
imp 4028 86
all 4029
imp 4030 86
* 170 5
+ 4032 114
= 4033 1067
* 170 1
+ 4035 425
= 4036 1067
imp 4037 206
imp 4034 4038
imp 4031 4039
all 4040
+ 561 1
= 4042 559
imp 4043 86
all 4044
imp 4045 86
* 264 5
+ 4047 129
= 4048 1533
+ 269 17
= 4050 1533
imp 4051 206
imp 4049 4052
imp 4046 4053
all 4054
all 4055
= 567 1564
= 570 1564
imp 4058 206
imp 4057 4059
imp 565 4060
all 4061
all 4062
all 4063
= 567 1592
= 570 1592
imp 4066 206
imp 4065 4067
imp 565 4068
all 4069
all 4070
all 4071
all 4072
spec 579 760 906
spec 4073 1 4074
spec 4064 5 4075
spec 4056 114 4076
spec 4041 17 4077
spec 4027 129 4078
mp 175 4079 906
mp 3989 4080 906
mp 3983 4081 906
mp 4001 4015 4082
= 4042 170
imp 4084 86
all 4085
imp 4086 86
* 6 425
+ 4088 129
= 4089 1020
+ 55 17
= 4091 1020
imp 4092 4010
imp 4090 4093
imp 4087 4094
s 760
+ 4096 1
= 4097 264
imp 4098 86
all 4099
imp 4100 86
+ 4032 425
= 4102 1067
+ 4035 114
= 4104 1067
imp 4105 206
imp 4103 4106
imp 4101 4107
all 4108
s 1020
+ 4110 1
= 4111 559
imp 4112 86
all 4113
imp 4114 86
+ 4047 760
= 4116 1533
imp 4117 4052
imp 4115 4118
all 4119
all 4120
spec 4064 114 4075
spec 4121 5 4122
spec 4109 129 4123
spec 4095 17 4124
mp 3980 4125 906
mp 3983 4126 906
mp 3989 4127 906
mp 3996 4083 4128
mp 3973 906 4129
+ 3981 5
= 3982 4131
+ 1 129
= 4133 42
imp 4134 3973
+ 1 425
= 4136 13
imp 4137 2969
all 4138
spec 46 114 906
spec 4139 5 4140
spec 4135 3981 4141
= 4089 1
= 1020 1
= 4021 4091
refl 129
law 4146
subst 3676 129 17 4129 4147
refl 3988
law 4149
subst 4145 17 129 4148 4150
= 1 4021
subst 4152 3988 760 906 4150
subst 4144 3988 4131 4151 4153
subst 4143 760 4131 4154 906
mp 4132 4142 4155
mp 601 4130 4156
intro 4157
intro 4158
mp 3989 906 906
intro 4160
intro 4161
mp 3991 906 4162
intro 4163
dne 4164
mp 3989 4159 4165
intro 4166
mp 175 906 906
intro 4168
intro 4169
mp 3991 906 4170
intro 4171
dne 4172
mp 175 4167 4173
intro 4174
+ 2371 17
= 4176 1020
imp 4177 86
imp 3257 4178
imp 4179 86
subst 4180 425 195 906 906
mp 3992 4175 4181
intro 4182
mp 3983 906 906
intro 4184
intro 4185
mp 3985 906 4186
intro 4187
dne 4188
mp 3983 4183 4189
intro 4190
mp 3980 906 906
intro 4192
intro 4193
mp 3985 906 4194
intro 4195
dne 4196
mp 3980 4191 4197
intro 4198
= 4042 5
imp 4200 86
all 4201
imp 4202 86
+ 1424 129
= 4204 1020
imp 4205 86
imp 4203 4206
imp 4207 86
subst 4208 425 195 906 906
mp 3986 4199 4209
mp 3976 906 4210
intro 4211
gen 4212
mp 1637 3972 4213
intro 4214
dne 4215
intro 4216
intro 4217
gen 4218
gen 4219
gen 4220
gen 4221
gen 4222
gen 4223
mp 613 3939 4224
intro 4225
* 561 17
+ 4227 129
s 4228
+ 4229 1
= 4230 4228
imp 4231 86
all 4232
imp 4233 86
spec 183 567 906
* 561 5
+ 4236 114
+ 4237 1
= 4238 4228
imp 4239 86
all 4240
imp 4241 86
= 4230 4237
imp 4243 86
all 4244
imp 4245 86
* 4096 114
+ 4247 425
s 4248
+ 4249 1
* 4096 17
+ 4251 129
= 4250 4252
imp 4253 86
all 4254
imp 4255 86
+ 4252 1
= 4257 5
imp 4258 86
all 4259
imp 4260 86
= 4250 5
imp 4262 86
all 4263
imp 4264 86
imp 4261 4265
imp 4256 4266
* 4110 129
+ 4268 760
s 4269
+ 4270 1
= 4271 17
imp 4272 86
all 4273
imp 4274 86
= 4271 5
imp 4276 86
all 4277
imp 4278 86
imp 110 4279
imp 4275 4280
all 4281
s 567
spec 127 4283 906
spec 4282 570 4284
spec 4267 567 4285
+ 4227 561
+ 4287 1
= 4288 4237
imp 4289 86
all 4290
imp 4291 86
= 4230 4287
imp 4293 86
all 4294
imp 4295 86
+ 4247 4096
= 4250 4297
imp 4298 86
all 4299
imp 4300 86
+ 4297 1
= 4302 5
imp 4303 86
all 4304
imp 4305 86
imp 4306 4265
imp 4301 4307
+ 566 559
spec 4282 4309 4284
spec 4308 570 4310
+ 4227 559
+ 4312 1
= 4313 4287
imp 4314 86
all 4315
imp 4316 86
= 4230 4312
imp 4318 86
all 4319
imp 4320 86
+ 4247 561
= 4250 4322
imp 4323 86
all 4324
imp 4325 86
+ 4322 1
= 4327 5
imp 4328 86
all 4329
imp 4330 86
imp 4331 4265
imp 4326 4332
+ 566 264
spec 4282 4334 4284
spec 4333 4309 4335
= 4283 4334
= 4229 1
imp 4338 4265
spec 112 4283 906
spec 4339 4334 4340
= 1 4312
addS 566 114
law 4343
refl 4334
law 4345
subst 4342 4334 4283 4344 4346
mp 4337 4341 4347
mp 4321 4336 4348
+ 4227 1
= 4350 4227
imp 4351 86
all 4352
imp 4353 86
+ 4247 1
= 4355 4247
imp 4356 86
all 4357
imp 4358 86
+ 4247 5
= 4327 4360
imp 4361 86
all 4362
imp 4363 86
imp 4203 4364
imp 4359 4365
+ 4268 1
= 4367 4268
imp 4368 86
all 4369
imp 4370 86
+ 4268 17
+ 4372 1
+ 4268 5
= 4373 4374
imp 4375 86
all 4376
imp 4377 86
imp 110 4378
imp 4371 4379
all 4380
s 1067
* 4382 425
+ 4383 1
= 4384 114
imp 4385 86
all 4386
imp 4387 86
+ 4383 17
+ 4389 1
= 4390 137
imp 4391 86
all 4392
imp 4393 86
imp 110 4394
imp 4388 4395
all 4396
all 4397
spec 146 566 906
spec 4398 566 4399
spec 4381 264 4400
spec 4366 559 4401
spec 99 566 906
mp 4354 4402 4403
mp 565 4404 906
mp 4317 4349 4405
mp 4296 4311 4406
+ 4236 1
= 4408 4237
imp 4409 86
all 4410
imp 4411 86
= 4288 4236
imp 4413 86
all 4414
imp 4415 86
= 4302 4251
imp 4417 86
all 4418
imp 4419 86
+ 4251 1
= 4421 5
imp 4422 86
all 4423
imp 4424 86
imp 4425 4306
imp 4420 4426
+ 4268 4110
+ 4428 1
= 4429 17
imp 4430 86
all 4431
imp 4432 86
= 4429 5
imp 4434 86
all 4435
imp 4436 86
imp 110 4437
imp 4433 4438
all 4439
spec 127 4309 906
spec 4440 569 4441
spec 4427 570 4442
* 561 170
+ 4444 1
= 4445 4236
imp 4446 86
all 4447
imp 4448 86
= 4288 4444
imp 4450 86
all 4451
imp 4452 86
* 4096 264
= 4302 4454
imp 4455 86
all 4456
imp 4457 86
+ 4454 1
= 4459 5
imp 4460 86
all 4461
imp 4462 86
imp 4463 4306
imp 4458 4464
* 559 6
spec 4440 4466 4441
spec 4465 569 4467
= 4309 4466
= 4287 1
imp 4470 4306
spec 112 4309 906
spec 4471 4466 4472
= 1 4444
mulS 559 5
law 4475
refl 4466
law 4477
subst 4474 4466 4309 4476 4478
mp 4469 4473 4479
mp 4453 4468 4480
= 4042 561
imp 4482 86
all 4483
imp 4484 86
= 4097 4096
imp 4486 86
all 4487
imp 4488 86
* 4096 5
= 4459 4490
imp 4491 86
all 4492
imp 4493 86
imp 3257 4494
imp 4489 4495
= 4111 4110
imp 4497 86
all 4498
imp 4499 86
* 4110 17
+ 4501 1
* 4110 5
= 4502 4503
imp 4504 86
all 4505
imp 4506 86
imp 110 4507
imp 4500 4508
all 4509
+ 4382 1
= 4511 114
imp 4512 86
all 4513
imp 4514 86
* 4382 17
+ 4516 1
= 4517 150
imp 4518 86
all 4519
imp 4520 86
imp 110 4521
imp 4515 4522
all 4523
all 4524
spec 159 559 906
spec 4525 559 4526
spec 4510 6 4527
spec 4496 1 4528
spec 99 559 906
mp 4485 4529 4530
mp 188 4531 906
mp 4449 4481 4532
mp 4416 4443 4533
= 570 570
spec 4410 17 906
refl 570
law 4537
mp 4535 4536 4538
intro 4539
mp 4412 4534 4540
mp 4292 4407 4541
mp 4246 4286 4542
= 570 567
= 4237 1
imp 4545 4261
spec 112 570 906
spec 4546 567 4547
= 1 4228
refl 567
law 4550
subst 4549 567 425 906 4551
subst 4545 425 567 4552 906
mp 4544 4548 4553
mp 4242 4543 4554
mp 4234 4235 4555
intro 4556
imp 206 86
spec 557 1 906
spec 556 5 4559
mp 4558 4560 906
mp 188 4557 4561
intro 4562
dne 4563
intro 4564
intro 4565
intro 4566
gen 4567
gen 4568
gen 4569
gen 4570
gen 4571
gen 4572
mp 580 4226 4573
intro 4574
imp 2022 86
spec 212 1 906
spec 211 5 4577
imp 123 86
= 8 114
imp 4580 86
all 4581
imp 4582 86
imp 4579 4583
spec 208 5 906
spec 4584 1 4585
mp 202 4586 906
mp 206 4578 4587
imp 602 123
spec 112 5 906
spec 4589 1 4590
subst 2022 1 5 906 2065
mp 106 4591 4592
mp 110 906 4593
intro 4594
mp 4576 4588 4595
intro 4596
gen 4597
gen 4598
mp 558 4575 4599
intro 4600
= 287 129
imp 4602 86
imp 286 4603
imp 4604 86
imp 4605 86
all 4606
imp 4607 86
imp 4608 86
all 4609
imp 4610 86
imp 256 4611
spec 299 5 906
spec 4612 1 4613
spec 2817 1 2818
spec 104 1 906
mp 104 4615 4616
subst 193 0 1 906 2130
mp 193 906 4618
intro 4619
mp 2815 4617 4620
mp 256 4614 4621
imp 3586 86
imp 600 86
all 4624
imp 4625 86
imp 645 4626
imp 4627 86
imp 2668 4628
imp 4629 86
imp 4630 86
all 4631
imp 4632 86
spec 4631 5 906
imp 533 3772
imp 600 3675
all 4636
imp 3782 3702
all 4638
all 4639
spec 544 114 906
spec 4640 17 4641
spec 4637 5 4642
spec 4635 1 4643
mp 291 4644 906
mp 540 4634 4645
intro 4646
mp 4633 906 4647
intro 4648
gen 4649
mp 293 906 4650
intro 4651
dne 4652
mp 4623 906 4653
intro 4654
gen 4655
mp 296 4622 4656
intro 4657
dne 4658
mp 553 906 4659
intro 4660
imp 193 797
* 5 0
+ 4663 1
= 4664 17
imp 4665 86
imp 336 4666
imp 4667 86
imp 4668 86
all 4669
imp 4670 86
imp 256 4671
imp 4672 86
imp 4662 4673
imp 4674 86
spec 551 0 906
intro 2130
mp 4662 906 4677
imp 256 2815
spec 191 0 906
spec 4679 1 4680
mp 256 4681 906
subst 2022 1 0 906 2065
mp 2814 4682 4683
intro 4684
dne 4685
intro 4686
mp 4672 4678 4687
intro 4688
mp 4675 4676 4689
intro 4690
mp 553 906 4691
intro 4692
mp 194 4661 4693
intro 4694
dne 4695
gen 4696
gen 4697
mp 555 4601 4698
intro 4699
spec 4679 17 4680
= 252 170
imp 4702 86
all 4703
imp 4704 86
imp 188 256
imp 4705 4706
spec 3957 195 3958
spec 4707 17 4708
spec 3961 1 3962
mp 104 4710 4616
mp 262 4709 4711
mp 290 906 3273
intro 4713
dne 4714
mp 286 4712 4715
mp 307 4701 4716
refl 17
law 4718
subst 302 17 0 906 4719
mp 2896 4717 4720
intro 4721
dne 4722
intro 4723
mp 523 906 4724
spec 534 1 906
mp 291 4726 906
intro 4727
intro 4728
mp 537 4725 4729
intro 4730
intro 4731
gen 4732
gen 4733
gen 4734
gen 4735
mp 545 4700 4736
intro 4737
+ 114 66
+ 0 67
= 4739 4740
imp 4741 86
all 4742
imp 4743 86
imp 4744 86
all 4745
imp 4746 86
spec 423 1 906
spec 422 5 4748
+ 129 66
= 4750 4740
imp 4751 86
all 4752
imp 4753 86
imp 4754 86
all 4755
imp 4756 86
+ 129 67
= 4739 4758
imp 4759 86
all 4760
imp 4761 86
imp 4762 86
all 4763
imp 4764 86
+ 129 150
+ 425 308
= 4766 4767
imp 4768 86
all 4769
imp 4770 86
imp 4771 86
all 4772
imp 4773 86
+ 425 150
+ 17 308
= 4775 4776
imp 4777 86
all 4778
imp 4779 86
imp 4780 86
all 4781
imp 4782 86
= 4766 4776
imp 4784 86
all 4785
imp 4786 86
imp 4787 86
all 4788
imp 4789 86
imp 4783 4790
imp 4774 4791
+ 425 459
= 4793 471
imp 4794 86
all 4795
imp 4796 86
imp 4797 86
all 4798
imp 4799 86
= 4793 462
imp 4801 86
all 4802
imp 4803 86
imp 4804 86
all 4805
imp 4806 86
imp 469 4807
imp 4800 4808
all 4809
spec 457 1 906
spec 456 5 4811
spec 4810 17 4812
spec 4792 0 4813
+ 114 67
= 4750 4815
imp 4816 86
all 4817
imp 4818 86
imp 4819 86
all 4820
imp 4821 86
= 409 4767
imp 4823 86
all 4824
imp 4825 86
imp 4826 86
all 4827
imp 4828 86
imp 4783 4829
spec 481 1 906
spec 480 17 4831
spec 4830 5 4832
+ 425 1242
+ 17 890
= 4834 4835
imp 4836 86
all 4837
imp 4838 86
imp 4839 86
all 4840
imp 4841 86
imp 4842 4783
imp 1019 4843
= 308 760
imp 4845 86
all 4846
imp 4847 86
+ 114 1269
+ 17 1046
= 4849 4850
imp 4851 86
all 4852
imp 4853 86
imp 4854 86
all 4855
imp 4856 86
imp 4857 469
imp 4848 4858
all 4859
spec 491 1 906
spec 490 114 4861
spec 4860 17 4862
spec 4844 5 4863
mp 505 906 906
intro 4865
intro 4866
mp 507 906 4867
intro 4868
dne 4869
mp 364 906 906
intro 4871
intro 4872
mp 504 4870 4873
intro 4874
dne 4875
mp 364 4864 4876
mp 436 4877 906
mp 4822 4833 4878
mp 4765 4814 4879
spec 494 1 906
spec 493 17 4881
mp 360 906 906
intro 4883
intro 4884
mp 507 906 4885
intro 4886
dne 4887
mp 360 4882 4888
mp 4757 4880 4889
mp 4747 4749 4890
mp 241 906 4891
mp 364 906 4876
imp 499 1025
all 4894
imp 4895 86
imp 1019 4896
imp 4897 86
imp 4898 86
imp 826 4899
mp 4898 906 906
intro 4901
intro 4902
mp 4900 906 4903
intro 4904
dne 4905
mp 4895 906 906
intro 4907
intro 4908
mp 4897 4906 4909
intro 4910
dne 4911
spec 4894 1 4912
+ 425 66
= 4914 4740
imp 4915 86
all 4916
imp 4917 86
imp 4918 86
all 4919
imp 4920 86
spec 422 114 4748
= 4914 4758
imp 4923 86
all 4924
imp 4925 86
imp 4926 86
all 4927
imp 4928 86
+ 760 150
= 4930 4767
imp 4931 86
all 4932
imp 4933 86
imp 4934 86
all 4935
imp 4936 86
= 4930 4776
imp 4938 86
all 4939
imp 4940 86
imp 4941 86
all 4942
imp 4943 86
imp 4783 4944
imp 4937 4945
+ 1020 459
= 4947 471
imp 4948 86
all 4949
imp 4950 86
imp 4951 86
all 4952
imp 4953 86
= 4947 462
imp 4955 86
all 4956
imp 4957 86
imp 4958 86
all 4959
imp 4960 86
imp 469 4961
imp 4954 4962
all 4963
spec 456 114 4811
spec 4964 17 4965
spec 4946 0 4966
+ 425 67
= 4750 4968
imp 4969 86
all 4970
imp 4971 86
imp 4972 86
all 4973
imp 4974 86
spec 4830 114 4832
= 3481 4850
imp 4977 86
all 4978
imp 4979 86
imp 4980 86
all 4981
imp 4982 86
imp 4983 4783
imp 1015 4984
= 308 1020
imp 4986 86
all 4987
imp 4988 86
+ 114 1799
+ 17 1092
= 4990 4991
imp 4992 86
all 4993
imp 4994 86
imp 4995 86
all 4996
imp 4997 86
imp 4998 469
imp 4989 4999
all 5000
spec 490 129 4861
spec 5001 17 5002
spec 4985 114 5003
mp 499 5004 906
+ 129 890
= 4834 5006
imp 5007 86
all 5008
imp 5009 86
imp 5010 86
all 5011
imp 5012 86
+ 760 1269
= 5014 4850
imp 5015 86
all 5016
imp 5017 86
imp 5018 86
all 5019
imp 5020 86
+ 17 1269
+ 760 1046
= 5022 5023
imp 5024 86
all 5025
imp 5026 86
imp 5027 86
all 5028
imp 5029 86
imp 5021 5030
+ 17 1799
= 5032 3502
imp 5033 86
all 5034
imp 5035 86
imp 5036 86
all 5037
imp 5038 86
imp 4998 5039
all 5040
spec 481 129 906
spec 5041 114 5042
spec 5031 17 5043
mp 5013 5044 906
mp 3478 5005 5045
mp 4975 4976 5046
mp 4929 4967 5047
mp 360 4882 906
mp 4757 5048 5049
mp 4921 4922 5050
mp 364 4913 5051
mp 499 5052 906
intro 5053
intro 5054
gen 5055
mp 510 4893 5056
intro 5057
mp 513 4892 5058
intro 5059
intro 5060
intro 5061
gen 5062
gen 5063
gen 5064
gen 5065
mp 522 4738 5066
intro 5067
+ 0 461
= 460 5069
imp 5070 86
all 5071
imp 5072 86
imp 5073 86
all 5074
imp 5075 86
+ 17 3616
= 5077 410
imp 5078 86
all 5079
imp 5080 86
spec 5074 0 906
+ 5 3609
= 5083 4740
spec 5079 1 906
= 5077 1
= 150 1
+ 0 150
= 1 5088
= 5088 1
+ 0 1823
spec 3 1823 906
= 5088 2
refl 4740
law 5094
subst 5093 67 1823 2535 5095
subst 5090 5091 1823 5092 5096
subst 5089 4740 1823 5097 5095
subst 5087 1823 4740 5098 2535
= 1 150
refl 67
law 5101
subst 5100 67 5 906 5102
subst 602 67 4740 5099 5103
+ 5 0
add0 5
law 5106
= 5077 25
refl 5083
law 5109
subst 5108 3609 0 3625 5110
subst 5086 5105 5 5107 5111
subst 5086 5 4740 5104 5112
mp 5084 5085 5113
intro 5114
mp 5081 5082 5115
intro 5116
mp 5076 906 5117
intro 5118
gen 5119
mp 420 906 5120
intro 5121
dne 5122
intro 5123
gen 5124
gen 5125
mp 495 5068 5126
intro 5127
+ 114 890
= 3470 5129
imp 5130 86
all 5131
imp 5132 86
imp 5133 86
all 5134
imp 5135 86
+ 129 1046
= 3481 5137
imp 5138 86
all 5139
imp 5140 86
imp 5141 86
all 5142
imp 5143 86
+ 760 1799
+ 425 1092
= 5145 5146
imp 5147 86
all 5148
imp 5149 86
imp 5150 86
all 5151
imp 5152 86
* 1020 528
+ 425 5154
= 5155 5137
imp 5156 86
all 5157
imp 5158 86
spec 5151 66 906
* 760 66
+ 129 5161
+ 114 1353
= 5162 5163
spec 5157 67 906
= 5155 1
* 1155 5
+ 129 5167
* 1080 17
+ 425 5169
= 5170 1
+ 425 1155
= 5172 1
= 3470 1
+ 114 1169
* 1080 5
+ 129 5176
= 5177 1
* 1 1335
+ 5179 114
* 1020 150
+ 129 5181
= 1 5182
= 5182 1
+ 114 5179
= 130 4133
spec 15 114 906
spec 5186 5179 5187
= 5182 130
= 5181 1
* 760 1823
* 1020 1317
= 5192 1
* 1 1155
* 5 1080
= 5195 56
spec 1770 17 1771
refl 5194
law 5198
subst 5196 1155 1335 5197 5199
* 1326 17
* 1744 1
* 5 1046
= 5202 5203
spec 82 760 2517
spec 5204 17 5205
* 890 17
* 1269 114
= 5208 2371
spec 1770 1 1771
refl 5207
law 5211
subst 5209 890 1326 5210 5212
= 1 5208
spec 1803 1 1804
spec 1357 17 5215
subst 5214 5207 5191 5216 5212
subst 5193 5207 5201 5213 5217
subst 5193 5201 5194 5206 5218
subst 5193 5194 5179 5200 5219
= 5181 1046
refl 1353
law 5222
subst 5221 67 1823 2535 5223
subst 5190 5191 5179 5220 5224
refl 5163
law 5226
subst 5189 1353 5179 5225 5227
subst 5184 5185 5180 5188 5228
subst 5183 5163 5180 5229 5227
= 5177 130
= 5176 1
* 114 1020
* 5233 5
= 5234 1
* 17 1326
* 114 1744
= 5237 1
* 1823 760
spec 2546 760 2547
* 67 760
* 150 1020
= 5242 1754
refl 5241
law 5244
subst 5243 67 1823 2535 5245
= 1 5242
spec 1341 760 2555
subst 5247 5241 5236 5248 5245
subst 5238 5241 5239 5246 5249
subst 5238 5239 5179 5240 5250
* 114 1269
= 5252 308
refl 1337
law 5254
subst 5253 890 1326 5210 5255
* 5233 1
* 114 1046
= 5257 5258
spec 1700 760 1701
spec 5259 1 5260
subst 5235 1337 5236 5256 5261
subst 5235 5236 5179 5251 5262
= 5176 61
refl 1169
law 5265
subst 5264 1155 1335 5197 5266
subst 5232 1336 5179 5263 5267
refl 5175
law 5269
subst 5231 1169 5179 5268 5270
subst 5178 5185 5180 5188 5271
subst 5178 5180 5163 5230 5272
+ 129 61
= 3470 5274
= 1 1080
refl 1155
law 5277
subst 5276 1155 425 906 5278
refl 429
law 5280
subst 5275 425 1155 5279 5281
subst 5174 5175 5163 5273 5282
subst 5173 429 5163 5283 906
+ 425 1823
= 5170 5285
refl 5168
law 5287
subst 5286 1155 425 906 5288
subst 5171 427 5163 5284 5289
* 5 1335
+ 5291 129
= 1 5170
+ 129 5291
= 3997 4136
spec 15 129 906
spec 5295 5291 5296
= 5170 3997
= 5169 1
* 1335 5
* 5233 17
= 5301 1
* 17 1494
* 114 1513
= 5304 1
* 2049 760
= 2539 2560
spec 1342 17 1343
spec 5307 760 5308
* 66 760
* 528 1020
= 5311 1754
spec 2533 5 2534
refl 5310
law 5314
subst 5312 66 2049 5313 5315
= 1 5311
= 737 2496
spec 1700 5 1701
spec 5318 760 5319
subst 5317 5310 5303 5320 5315
subst 5305 5310 5306 5316 5321
subst 5305 5306 5291 5309 5322
* 17 1242
* 114 1660
= 5325 308
refl 5324
law 5327
subst 5326 1242 1494 1772 5328
spec 5259 5 5260
subst 5302 5324 5303 5329 5330
subst 5302 5303 5291 5323 5331
= 5169 1823
refl 5167
law 5334
subst 5333 1155 1335 5197 5335
subst 5299 5300 5291 5332 5336
subst 5298 5167 5291 5337 5288
subst 5171 5294 5292 5297 5338
subst 5293 5168 5292 5339 5288
= 5155 3997
= 5154 1
* 760 2049
* 1020 784
= 5344 1
* 5 1155
* 17 1080
= 5347 67
refl 5346
law 5349
subst 5348 1155 1335 5197 5350
* 1494 17
spec 1786 17 1787
* 1242 17
* 1660 114
= 5355 2371
refl 5354
law 5357
subst 5356 1242 1494 1772 5358
= 1 5355
spec 1798 17 1805
subst 5360 5354 5343 5361 5358
subst 5345 5354 5352 5359 5362
subst 5345 5352 5346 5353 5363
subst 5345 5346 5291 5351 5364
= 5154 1046
refl 5161
law 5367
subst 5366 66 2049 5313 5368
subst 5342 5343 5291 5365 5369
refl 5162
law 5371
subst 5341 5161 5291 5370 5372
subst 5166 5294 5292 5297 5373
subst 5166 5292 5168 5340 5374
subst 5166 5168 5163 5290 5375
mp 5164 5165 5376
intro 5377
mp 5159 5160 5378
intro 5379
mp 5153 906 5380
intro 5381
gen 5382
mp 432 906 5383
intro 5384
dne 5385
mp 5144 906 5386
intro 5387
gen 5388
mp 435 906 5389
intro 5390
dne 5391
mp 5136 906 5392
intro 5393
gen 5394
mp 485 906 5395
intro 5396
dne 5397
intro 5398
intro 5399
gen 5400
gen 5401
gen 5402
gen 5403
mp 492 5128 5404
intro 5405
spec 3476 1 906
= 462 460
spec 3464 5 906
+ 129 1403
= 1 5410
refl 460
law 5412
subst 5411 460 462 906 5413
mp 5408 5409 5414
intro 5415
mp 3466 5407 5416
intro 5417
mp 3478 906 5418
intro 5419
gen 5420
mp 465 906 5421
intro 5422
dne 5423
mp 3469 906 5424
intro 5425
gen 5426
mp 468 906 5427
intro 5428
dne 5429
intro 5430
gen 5431
gen 5432
gen 5433
mp 482 5406 5434
intro 5435
= 4834 5129
imp 5437 86
all 5438
imp 5439 86
imp 5440 86
all 5441
imp 5442 86
= 5014 5137
imp 5444 86
all 5445
imp 5446 86
imp 5447 86
all 5448
imp 5449 86
+ 1020 1799
= 5451 5146
imp 5452 86
all 5453
imp 5454 86
imp 5455 86
all 5456
imp 5457 86
+ 1067 1712
* 1533 1
+ 760 5460
= 5459 5461
imp 5462 86
all 5463
imp 5464 86
imp 5465 86
all 5466
imp 5467 86
* 1067 135
+ 1020 5469
= 5470 5146
imp 5471 86
all 5472
imp 5473 86
spec 5466 137 906
* 1020 137
+ 760 5476
* 1020 25
+ 129 5478
= 5477 5479
spec 5472 25 906
= 5470 1
+ 760 1080
+ 5483 1269
* 1067 129
+ 1020 5485
+ 5486 1752
= 5487 1
+ 425 1660
+ 5489 1269
+ 760 1668
+ 5491 1752
= 5492 1
+ 3481 1660
+ 760 1752
+ 5495 1668
= 5496 1
+ 5137 1660
+ 425 1799
+ 5499 1668
= 5500 1
+ 1513 129
+ 1754 5502
* 1067 137
+ 425 5504
= 1 5505
= 5505 1
+ 1754 1513
+ 129 5508
* 5 1067
+ 5510 1679
+ 425 5511
= 5512 1
+ 129 1513
+ 1754 5514
+ 425 1679
+ 5510 5516
+ 5510 1
= 5517 5518
spec 5295 1513 5296
refl 5515
law 5521
subst 5519 5514 5502 5520 5522
+ 425 5518
+ 5510 3997
= 5524 5525
+ 760 8
+ 5 4002
= 5527 5528
all 5529
spec 34 129 906
spec 5530 1754 5531
spec 5526 1513 5532
subst 5513 5515 5503 5523 5533
= 5505 3997
= 5504 1
* 1020 42
+ 5 114
* 1067 5538
= 5539 1
+ 1046 1660
+ 1799 1668
= 5542 1
+ 1754 1660
+ 5510 1668
= 5545 5518
refl 5544
law 5547
subst 5546 1660 1513 1705 5548
+ 1 1668
= 5542 5550
spec 1688 1 1689
refl 5541
law 5553
subst 5551 1046 1754 5552 5554
subst 5543 5544 5508 5549 5555
* 1067 8
+ 1799 1092
= 5557 5558
* 1533 8
+ 1712 5460
= 5560 5561
all 5562
spec 71 1020 906
spec 5563 1 5564
spec 5559 17 5565
subst 5540 5541 5508 5556 5566
= 5504 1092
+ 1 114
= 115 5569
spec 15 17 906
spec 5570 1 5571
refl 5478
law 5573
subst 5568 25 42 5572 5574
subst 5536 5537 5508 5567 5575
refl 5479
law 5577
subst 5535 5478 5508 5576 5578
subst 5507 5509 5503 5534 5579
subst 5506 5479 5503 5580 5578
+ 1754 129
+ 5582 1513
+ 5510 425
+ 5584 1679
= 5585 1
+ 5584 1
= 5587 5525
+ 1578 5
+ 5589 1
+ 1578 8
= 5590 5591
all 5592
spec 23 1754 906
spec 5593 129 5594
spec 5588 1513 5595
subst 5586 5515 5503 5523 5596
+ 5582 1660
+ 5584 1668
= 5599 5587
refl 5598
law 5601
subst 5600 1660 1513 1705 5602
= 5500 5550
= 5499 1
+ 129 1754
spec 5295 1754 5296
= 5499 3997
refl 5137
law 5609
subst 5608 1046 1754 5552 5610
subst 5605 5606 5582 5607 5611
refl 5498
law 5613
subst 5604 5137 5582 5612 5614
subst 5501 5598 5583 5603 5615
subst 5501 5583 5503 5597 5616
subst 5501 5503 5479 5581 5617
= 5496 5550
refl 5494
law 5620
subst 5619 3481 5137 906 5621
subst 5497 5498 5479 5618 5622
+ 1513 425
+ 1744 5624
= 1 5496
+ 1744 425
+ 5627 1513
+ 1547 760
+ 5629 1679
= 5630 1
+ 425 1513
+ 1744 5632
+ 760 1679
+ 1547 5634
+ 1547 1
= 5635 5636
+ 1 760
= 4002 5638
spec 15 425 906
spec 5639 1513 5640
refl 5633
law 5642
subst 5637 5632 5624 5641 5643
+ 5629 1
+ 1547 4002
= 5645 5646
* 114 1533
+ 5648 5
+ 5649 1
+ 5648 8
= 5650 5651
all 5652
spec 23 1744 906
spec 5653 425 5654
spec 5647 1513 5655
subst 5631 5633 5625 5644 5656
+ 5627 1660
+ 5629 1668
= 5659 5645
refl 5658
law 5661
subst 5660 1660 1513 1705 5662
= 5495 1
+ 425 1744
spec 5639 1744 5640
= 5495 4002
refl 3481
law 5668
subst 5667 1269 1744 1756 5669
subst 5664 5665 5627 5666 5670
subst 5619 3481 5627 5671 5621
subst 5497 5658 5628 5663 5672
subst 5497 5628 5625 5657 5673
subst 5626 5494 5625 5674 5621
+ 5624 1744
+ 1679 760
+ 5677 1547
= 5678 1
+ 1513 5627
+ 1679 5636
+ 1679 1
+ 1547 5682
= 5681 5683
* 129 1533
+ 5685 8
+ 5685 1
+ 5 5687
= 5686 5688
all 5689
spec 34 1513 906
spec 5690 1744 5691
spec 5684 425 5692
+ 1513 5665
+ 760 1547
+ 1679 5695
= 5696 5682
refl 5694
law 5698
subst 5697 5665 5627 5666 5699
+ 5677 1
+ 1679 4002
= 5701 5702
+ 5685 5
+ 5704 1
= 5705 5686
all 5706
spec 23 1513 906
spec 5707 425 5708
spec 5703 1744 5709
subst 5679 5694 5680 5700 5710
subst 5679 5680 5625 5693 5711
+ 5624 1269
+ 5677 1752
= 5714 5701
refl 5713
law 5716
subst 5715 1269 1744 1756 5717
+ 1 1752
= 5492 5719
= 5491 1
= 5491 4002
refl 5489
law 5723
subst 5722 1660 1513 1705 5724
subst 5721 5632 5624 5641 5725
refl 5490
law 5727
subst 5720 5489 5624 5726 5728
subst 5493 5713 5676 5718 5729
subst 5493 5676 5625 5712 5730
subst 5493 5625 5494 5675 5731
subst 5493 5494 5479 5623 5732
= 5487 5719
refl 5484
law 5735
subst 5734 5483 5489 906 5736
subst 5488 5490 5479 5733 5737
+ 5233 760
+ 1744 5739
= 1 5487
+ 5739 1744
* 129 1067
+ 5743 1020
+ 5744 1547
= 5745 1
+ 1744 760
+ 5233 5747
+ 5743 5636
+ 5743 1
+ 1547 5750
= 5749 5751
* 425 1533
+ 5753 8
+ 5753 1
+ 5 5755
= 5754 5756
all 5757
spec 34 5233 906
spec 5758 1744 5759
spec 5752 760 5760
+ 760 1744
+ 5233 5762
+ 1020 1547
+ 5743 5764
= 5765 5750
+ 1020 1
+ 1 1020
= 5767 5768
spec 15 760 906
spec 5769 1744 5770
refl 5763
law 5772
subst 5766 5762 5747 5771 5773
+ 5744 1
+ 5743 5767
= 5775 5776
+ 5753 5
+ 5778 1
= 5779 5754
all 5780
spec 23 5233 906
spec 5781 760 5782
spec 5777 1744 5783
subst 5746 5763 5748 5774 5784
subst 5746 5748 5740 5761 5785
+ 5739 1269
+ 5744 1752
= 5788 5775
refl 5787
law 5790
subst 5789 1269 1744 1756 5791
= 5486 1
+ 760 5233
spec 5769 5233 5770
= 5486 5767
spec 1688 114 1689
refl 5483
law 5798
subst 5796 1080 5233 5797 5799
subst 5793 5794 5739 5795 5800
subst 5734 5483 5739 5801 5736
subst 5488 5787 5742 5792 5802
subst 5488 5742 5740 5786 5803
subst 5741 5484 5740 5804 5736
+ 1744 5233
+ 760 5806
+ 1547 5743
+ 1020 5808
= 5809 1
+ 1744 5794
+ 1020 5743
+ 1547 5812
= 5813 5636
refl 5811
law 5815
subst 5814 5794 5739 5795 5816
+ 1020 5636
+ 1547 5767
= 5818 5819
+ 1067 8
+ 1067 1
+ 5 5822
= 5821 5823
all 5824
spec 34 760 906
spec 5825 1744 5826
spec 5820 5233 5827
subst 5810 5811 5740 5817 5828
= 5470 5767
= 5469 1
* 1020 5538
+ 17 129
* 1067 5833
= 5834 1
+ 1269 1080
+ 1752 5485
= 5837 1
+ 1744 1080
+ 1547 5485
= 5840 5636
refl 5839
law 5842
subst 5841 1080 5233 5797 5843
+ 1 5485
= 5837 5845
refl 5836
law 5847
subst 5846 1269 1744 1756 5848
subst 5838 5839 5806 5844 5849
* 1067 25
+ 1752 1092
= 5851 5852
spec 5563 5 5564
spec 5853 114 5854
subst 5835 5836 5806 5850 5855
= 5469 1092
spec 5186 5 5187
refl 5476
law 5859
subst 5857 137 5538 5858 5860
subst 5831 5832 5806 5856 5861
refl 5477
law 5863
subst 5830 5476 5806 5862 5864
subst 5482 5807 5740 5829 5865
subst 5482 5740 5484 5805 5866
subst 5482 5484 5479 5738 5867
mp 5480 5481 5868
intro 5869
mp 5474 5475 5870
intro 5871
mp 5468 906 5872
intro 5873
gen 5874
mp 5140 906 5875
intro 5876
dne 5877
mp 5458 906 5878
intro 5879
gen 5880
mp 5143 906 5881
intro 5882
dne 5883
mp 5450 906 5884
intro 5885
gen 5886
mp 432 906 5887
intro 5888
dne 5889
mp 5443 906 5890
intro 5891
gen 5892
mp 435 906 5893
intro 5894
dne 5895
intro 5896
intro 5897
gen 5898
gen 5899
gen 5900
gen 5901
mp 458 5436 5902
intro 5903
+ 114 148
= 461 5905
imp 5906 86
all 5907
imp 5908 86
= 461 148
imp 5910 86
all 5911
imp 5912 86
+ 129 5
= 428 5914
imp 5915 86
all 5916
imp 5917 86
= 428 129
imp 5919 86
all 5920
imp 5921 86
imp 5918 5922
imp 858 5923
= 890 18
imp 5925 86
all 5926
imp 5927 86
imp 5928 1231
imp 894 5929
all 5930
spec 407 114 906
spec 5931 17 5932
spec 5924 150 5933
= 150 150
spec 5911 5 906
mp 5935 5936 2846
intro 5937
mp 5913 5934 5938
= 308 409
spec 5907 1 906
= 459 1
= 1 5905
refl 409
law 5944
subst 5943 409 410 906 5945
+ 0 459
= 1 5947
= 5947 1
+ 0 2371
spec 3 2371 906
= 5947 2
refl 410
law 5953
subst 5952 308 2371 2522 5954
subst 5949 5950 2371 5951 5955
subst 5948 410 2371 5956 5954
subst 5942 2371 410 5957 2522
subst 5942 410 409 5946 5958
mp 5940 5941 5959
intro 5960
mp 5909 5939 5961
mp 486 906 5962
intro 5963
gen 5964
mp 413 906 5965
intro 5966
dne 5967
mp 390 906 5968
intro 5969
gen 5970
mp 416 906 5971
intro 5972
dne 5973
intro 5974
gen 5975
gen 5976
mp 424 5904 5977
intro 5978
+ 5 17
= 308 5980
imp 5981 86
all 5982
imp 5983 86
= 461 18
imp 5985 86
all 5986
imp 5987 86
imp 5988 854
imp 912 5989
= 428 18
imp 5991 86
all 5992
imp 5993 86
imp 5994 858
imp 918 5995
all 5996
spec 402 17 906
spec 5997 1 5998
spec 5990 5 5999
mp 398 6000 906
spec 3736 1 3737
subst 854 8 13 6002 906
mp 5984 6001 6003
intro 6004
intro 6005
gen 6006
gen 6007
gen 6008
mp 408 5979 6009
intro 6010
+ 114 17
= 461 6012
imp 6013 86
all 6014
+ 129 114
+ 6016 1
= 6017 129
imp 6018 86
all 6019
imp 6020 86
spec 94 129 906
subst 894 0 17 4720 6022
intro 6023
= 115 0
imp 6025 86
all 6026
imp 6027 86
spec 236 17 906
+ 114 129
+ 6030 1
+ 0 129
= 6031 6032
imp 6033 86
all 6034
imp 6035 86
+ 5914 1
+ 0 5
= 6037 6038
imp 6039 86
all 6040
imp 6041 86
= 130 0
imp 6043 86
all 6044
imp 6045 86
imp 6042 6046
+ 425 5
+ 6048 1
= 6049 18
imp 6050 86
all 6051
imp 6052 86
= 3997 17
imp 6054 86
all 6055
imp 6056 86
imp 6053 6057
all 6058
spec 168 17 906
spec 6059 0 6060
spec 6047 114 6061
= 6017 6032
imp 6063 86
all 6064
imp 6065 86
= 6031 6016
imp 6067 86
all 6068
imp 6069 86
+ 129 425
+ 6071 1
+ 425 129
= 6072 6073
imp 6074 86
all 6075
imp 6076 86
+ 6073 1
= 6078 5
imp 6079 86
all 6080
imp 6081 86
= 6072 5
imp 6083 86
all 6084
imp 6085 86
imp 6082 6086
imp 6077 6087
+ 0 114
+ 425 760
+ 6090 1
= 6091 17
imp 6092 86
all 6093
imp 6094 86
= 6091 5
imp 6096 86
all 6097
imp 6098 86
imp 110 6099
imp 6095 6100
all 6101
+ 17 114
spec 127 6103 906
spec 6102 6012 6104
spec 6088 6089 6105
= 6103 6012
= 6030 1
imp 6108 6086
spec 112 6103 906
spec 6109 6012 6110
= 1 6016
spec 5186 17 5187
refl 6012
law 6114
subst 6112 6012 6103 6113 6115
mp 6107 6111 6116
mp 6070 6106 6117
= 130 6032
imp 6119 86
all 6120
imp 6121 86
= 6078 425
imp 6123 86
all 6124
imp 6125 86
= 3997 5
imp 6127 86
all 6128
imp 6129 86
imp 6130 6082
imp 6126 6131
+ 760 425
+ 6133 1
= 6134 17
imp 6135 86
all 6136
imp 6137 86
= 6134 5
imp 6139 86
all 6140
imp 6141 86
imp 110 6142
imp 6138 6143
all 6144
spec 127 6012 906
spec 6145 114 6146
spec 6132 6089 6147
mp 6021 6148 906
= 114 6089
= 129 1
imp 6151 6130
spec 112 114 906
spec 6152 6089 6153
= 1 6032
spec 3 114 906
refl 6089
law 6157
subst 6155 6089 114 6156 6158
mp 6150 6154 6159
mp 6122 6149 6160
mp 6066 6118 6161
mp 6036 6062 6162
mp 6028 6029 6163
mp 301 6024 6164
intro 6165
all 2706
imp 6167 86
= 6017 426
imp 6169 86
all 6170
imp 6171 86
= 6078 1155
imp 6173 86
all 6174
imp 6175 86
= 2719 5
imp 6177 86
all 6178
imp 6179 86
imp 6180 6082
imp 6176 6181
spec 6145 461 6146
spec 6182 114 6183
= 6012 461
= 6016 1
imp 6186 6082
spec 112 6012 906
spec 6187 461 6188
= 1 426
refl 461
law 6191
subst 6190 461 6012 906 6192
mp 6185 6189 6193
mp 6172 6184 6194
all 2784
imp 6196 86
= 1214 1403
imp 6198 86
all 6199
imp 6200 86
= 2719 1408
imp 6202 86
all 6203
imp 6204 86
+ 1408 1
= 6206 5
imp 6207 86
all 6208
imp 6209 86
imp 6210 6180
imp 6205 6211
+ 1080 1
= 6213 17
imp 6214 86
all 6215
imp 6216 86
= 6213 5
imp 6218 86
all 6219
imp 6220 86
imp 110 6221
imp 6217 6222
all 6223
spec 127 461 906
spec 6224 459 6225
spec 6212 114 6226
= 3997 425
imp 6228 86
all 6229
imp 6230 86
= 4002 760
imp 6232 86
all 6233
imp 6234 86
= 2719 1242
imp 6236 86
all 6237
imp 6238 86
imp 110 6239
imp 6235 6240
= 5767 1020
imp 6242 86
all 6243
imp 6244 86
+ 1660 1
= 6246 1269
imp 6247 86
all 6248
imp 6249 86
imp 110 6250
imp 6245 6251
all 6252
= 5822 114
imp 6254 86
all 6255
imp 6256 86
+ 1752 1
= 6258 150
imp 6259 86
all 6260
imp 6261 86
imp 110 6262
imp 6257 6263
all 6264
all 6265
spec 159 129 906
spec 6266 129 6267
spec 6253 1 6268
spec 6241 5 6269
spec 99 129 906
mp 6231 6270 6271
mp 206 6272 4587
mp 6201 6227 6273
= 1403 1
imp 6275 6210
spec 112 459 906
spec 6276 114 6277
mp 1641 6278 906
mp 6197 6274 6279
mp 6168 6195 6280
mp 6021 6166 6281
mp 2596 906 6282
intro 6283
= 890 129
imp 6285 86
all 6286
imp 6287 86
spec 6286 1 906
= 3462 6016
+ 1 1242
= 6291 4133
= 1242 129
imp 6292 6293
+ 1 1660
= 6295 13
= 1660 5
imp 6296 6297
all 6298
spec 46 428 906
spec 6299 114 6300
spec 6294 129 6301
= 4834 1
+ 1403 428
+ 1408 1242
= 6305 1
* 425 25
* 760 137
= 6308 1
= 6308 890
refl 6307
law 6311
subst 6310 25 5 906 6312
subst 6309 426 6016 906 6313
= 1 6308
* 760 115
+ 1408 890
= 6316 6317
* 1020 8
+ 1269 1046
= 6319 6320
all 6321
spec 71 425 906
spec 6322 17 6323
spec 6318 1 6324
subst 6315 6307 6304 6325 6312
subst 6306 6307 6016 6314 6326
= 4834 6291
= 1 1408
refl 1403
law 6330
subst 6329 1403 129 906 6331
refl 3462
law 6333
subst 6328 129 1403 6332 6334
subst 6303 6304 6016 6327 6335
mp 6290 6302 6336
mp 2593 6289 6337
intro 6338
mp 6288 906 6339
intro 6340
gen 6341
mp 109 906 6342
intro 6343
dne 6344
mp 2596 906 6345
intro 6346
mp 202 6284 6347
intro 6348
dne 6349
mp 2596 906 6350
intro 6351
gen 6352
mp 6015 906 6353
intro 6354
dne 6355
mp 912 906 6356
intro 6357
gen 6358
mp 389 906 6359
intro 6360
dne 6361
intro 6362
intro 6363
gen 6364
gen 6365
gen 6366
mp 403 6011 6367
intro 6368
mp 370 906 906
intro 6370
intro 6371
mp 372 906 6372
intro 6373
dne 6374
mp 241 906 906
intro 6376
intro 6377
mp 369 6375 6378
intro 6379
dne 6380
mp 241 906 6381
mp 372 906 4885
intro 6383
dne 6384
mp 360 906 6385
mp 833 906 906
intro 6387
intro 6388
mp 835 1139 6389
intro 6390
dne 6391
spec 832 1 6392
mp 364 6393 906
mp 360 6394 906
intro 6395
intro 6396
gen 6397
mp 376 6386 6398
intro 6399
mp 379 6382 6400
intro 6401
intro 6402
gen 6403
gen 6404
gen 6405
mp 386 6369 6406
intro 6407
+ 17 51
+ 6409 1
+ 5 51
= 6410 6411
imp 6412 86
all 6413
imp 6414 86
= 6037 18
imp 6416 86
all 6417
imp 6418 86
= 130 17
imp 6420 86
all 6421
imp 6422 86
imp 6419 6423
all 6424
spec 168 5 906
spec 6425 1 6426
spec 166 51 6427
= 171 6411
imp 6429 86
all 6430
imp 6431 86
= 6410 170
imp 6433 86
all 6434
imp 6435 86
+ 114 51
+ 6437 1
= 6438 264
imp 6439 86
all 6440
imp 6441 86
= 6438 5
imp 6443 86
all 6444
imp 6445 86
imp 3257 6446
imp 6442 6447
+ 1 51
+ 129 51
+ 6450 1
= 6451 17
imp 6452 86
all 6453
imp 6454 86
= 6451 5
imp 6456 86
all 6457
imp 6458 86
imp 110 6459
imp 6455 6460
all 6461
spec 127 6411 906
spec 6462 6 6463
spec 6448 6449 6464
= 6411 6
= 6409 1
imp 6467 6446
spec 112 6411 906
spec 6468 6 6469
+ 51 5
= 1 170
= 170 1
spec 3736 51 3737
= 1 6409
s 5105
+ 17 0
s 6477
= 6478 195
refl 6476
law 6480
subst 6479 5105 5 5107 6481
addS 5 0
law 6483
subst 6467 6476 6 6482 6484
refl 6411
law 6486
subst 6475 6411 6 6485 6487
subst 6473 6411 6471 6474 6488
refl 6
law 6490
subst 6472 6 6471 6489 6491
subst 6467 6471 6 6492 6474
mp 6466 6470 6493
mp 6436 6465 6494
= 7 6411
imp 6496 86
all 6497
imp 6498 86
imp 188 3257
imp 4019 6500
= 560 17
imp 6502 86
all 6503
imp 6504 86
imp 110 3952
imp 6505 6506
all 6507
spec 127 6 906
spec 6508 195 6509
spec 6501 6449 6510
mp 175 6511 906
= 195 6449
= 6 1
imp 6514 188
spec 112 195 906
spec 6515 6449 6516
= 1 6411
spec 15 1 906
spec 14 51 6519
refl 6449
law 6521
subst 6518 6449 252 6520 6522
= 6411 1
s 2833
= 6476 195
add0 1
law 6527
refl 6525
law 6529
subst 6526 2833 1 6528 6530
addS 1 0
law 6532
subst 6524 6525 195 6531 6533
subst 6518 6449 195 6534 6522
subst 6514 6449 252 6520 6535
subst 6514 252 6449 6523 6536
mp 6513 6517 6537
mp 6499 6512 6538
mp 6432 6495 6539
mp 6415 6428 6540
intro 6541
gen 6542
gen 6543
mp 356 6408 6544
intro 6545
imp 320 86
all 6547
imp 6548 86
imp 3662 86
all 6550
imp 6551 86
spec 6550 1 906
imp 533 3662
imp 600 3688
all 6555
imp 3782 3715
all 6557
all 6558
spec 324 114 906
spec 6559 17 6560
spec 6556 5 6561
spec 6554 1 6562
mp 291 6563 906
mp 320 6553 6564
intro 6565
mp 6552 906 6566
intro 6567
gen 6568
mp 293 906 6569
intro 6570
dne 6571
mp 6549 906 6572
intro 6573
gen 6574
mp 296 4622 6575
intro 6576
dne 6577
mp 351 906 6578
intro 6579
= 5 5
imp 193 6581
+ 56 17
= 6583 17
imp 6584 86
all 6585
imp 6586 86
imp 6587 86
imp 188 6588
imp 6589 86
imp 256 6590
imp 6591 86
imp 6582 6592
imp 6593 86
spec 349 5 906
intro 2374
mp 6582 906 6596
mp 6591 6597 4687
intro 6598
mp 6594 6595 6599
intro 6600
mp 351 906 6601
intro 6602
mp 194 6580 6603
intro 6604
dne 6605
gen 6606
gen 6607
mp 353 6546 6608
intro 6609
mp 303 906 4724
mp 286 906 4715
spec 311 5 906
mp 290 906 3797
intro 6614
dne 6615
mp 288 6613 6616
intro 6617
mp 313 6612 6618
intro 6619
intro 6620
mp 317 6611 6621
intro 6622
intro 6623
gen 6624
gen 6625
gen 6626
gen 6627
mp 325 6610 6628
intro 6629
spec 257 1 906
mp 256 6631 906
imp 697 86
all 6633
imp 6634 86
imp 3589 86
all 6636
imp 6637 86
subst 327 5 195 906 2374
= 7 170
imp 6640 86
all 6641
imp 6642 86
+ 4035 5
= 6644 129
imp 6645 86
all 6646
imp 6647 86
imp 6648 86
imp 6643 6649
imp 6650 86
imp 6651 86
all 6652
spec 281 1 906
spec 280 17 6654
+ 4047 1
= 6656 425
imp 6657 86
imp 3237 6658
imp 6659 86
imp 6660 86
all 6661
imp 6662 86
imp 6663 86
all 6664
imp 6665 86
= 7 561
imp 6667 86
all 6668
imp 6669 86
+ 566 1
= 6671 760
imp 6672 86
imp 6670 6673
imp 6674 86
imp 6675 86
all 6676
imp 6677 86
imp 6678 86
all 6679
imp 6680 86
spec 6679 1 906
= 171 264
imp 6683 86
all 6684
imp 6685 86
imp 6686 6646
imp 6687 86
spec 6661 5 906
mp 6686 906 906
mp 6645 6690 906
intro 6691
mp 6688 6689 6692
intro 6693
mp 6663 6682 6694
intro 6695
mp 6681 906 6696
intro 6697
gen 6698
mp 6647 906 6699
intro 6700
dne 6701
intro 6702
mp 6648 906 906
intro 6704
intro 6705
mp 6650 906 6706
intro 6707
dne 6708
mp 6648 6703 6709
intro 6710
mp 6643 906 906
intro 6712
intro 6713
mp 6650 906 6714
intro 6715
dne 6716
mp 6643 6711 6717
intro 6718
mp 6651 6719 906
mp 6666 906 6720
intro 6721
gen 6722
mp 6653 6655 6723
intro 6724
dne 6725
subst 6638 195 5 6639 6726
mp 6635 906 6727
intro 6728
gen 6729
mp 198 6632 6730
intro 6731
dne 6732
intro 6733
gen 6734
gen 6735
mp 300 6630 6736
intro 6737
= 270 170
imp 6739 86
all 6740
imp 6741 86
imp 6742 86
imp 268 6743
imp 6744 86
imp 6745 86
all 6746
imp 6747 86
imp 280 6748
all 6749
= 6644 0
imp 6751 86
all 6752
imp 6753 86
imp 6754 86
imp 6643 6755
imp 6756 86
imp 6757 86
all 6758
imp 6759 86
ind 280
+ 55 0
= 6762 0
imp 6763 86
all 6764
imp 6765 86
imp 6766 86
imp 262 6767
imp 6768 86
spec 6758 0 906
spec 262 1 906
mp 262 906 6771
* 195 0
+ 6773 0
= 6774 0
spec 6764 0 906
* 6 0
+ 6777 0
= 6778 1
mul0 195
law 6780
add0 6773
law 6782
subst 6779 6773 0 6781 6783
mp 6775 6776 6784
intro 6785
mp 6766 6772 6786
intro 6787
mp 6769 6770 6788
intro 6789
mp 6760 6761 6790
+ 569 5
= 6792 264
imp 6793 86
all 6794
imp 6795 86
imp 6796 86
imp 3237 6797
imp 6798 86
imp 6799 86
all 6800
imp 6801 86
mp 274 906 906
intro 6803
intro 6804
mp 276 906 6805
intro 6806
dne 6807
* 561 1
+ 6809 5
= 6810 559
imp 6811 86
all 6812
imp 6813 86
imp 6814 86
imp 6670 6815
imp 6816 86
imp 6817 86
all 6818
imp 6819 86
= 6 264
imp 6821 86
s 170
+ 6823 1
= 6824 559
imp 6825 86
all 6826
imp 6827 86
+ 569 170
= 6829 264
imp 6830 86
all 6831
imp 6832 86
imp 6833 86
imp 6828 6834
imp 6835 86
spec 6818 6 906
= 171 559
imp 6838 86
all 6839
imp 6840 86
imp 6473 86
s 264
+ 6843 1
= 6844 5
imp 6845 86
all 6846
imp 6847 86
imp 6842 6848
imp 3257 6849
spec 212 6 906
spec 6850 264 6851
mp 6841 6852 906
mp 6822 6853 906
mp 6828 906 6854
+ 269 6
= 6856 170
spec 6831 1 906
+ 566 170
= 6859 1
s 270
+ 566 17
s 6862
= 6863 195
refl 6861
law 6865
subst 6864 270 17 906 6866
addS 269 5
law 6868
subst 6860 6861 170 6867 6869
mp 6857 6858 6870
intro 6871
mp 6833 6855 6872
intro 6873
mp 6836 6837 6874
intro 6875
mp 6820 906 6876
intro 6877
+ 569 0
= 6879 264
imp 6880 86
all 6881
imp 6882 86
imp 6883 86
imp 3948 6884
imp 6885 86
spec 6818 0 906
spec 262 114 906
mp 3948 906 6888
* 264 195
+ 6890 0
= 6891 170
spec 6881 195 906
+ 4466 0
= 6894 1
+ 269 264
= 4309 1
+ 61 1
+ 61 170
= 6898 6899
= 1 559
subst 6472 6 264 906 6491
refl 264
law 6903
subst 6901 264 6 6902 6904
+ 55 6
refl 6906
law 6907
subst 6900 6 264 6905 6908
subst 6897 6856 170 6870 6909
mulS 264 1
law 6911
add0 6890
law 6913
subst 6895 6890 6896 6912 6914
subst 6895 6896 170 6910 6915
mp 6892 6893 6916
intro 6917
mp 6883 6889 6918
intro 6919
mp 6886 6887 6920
intro 6921
mp 6820 906 6922
intro 6923
mp 6822 6878 6924
intro 6925
dne 6926
mp 6820 906 6927
intro 6928
gen 6929
mp 273 6808 6930
intro 6931
dne 6932
intro 6933
mp 268 906 906
intro 6935
intro 6936
mp 276 906 6937
intro 6938
dne 6939
mp 268 6934 6940
mp 6802 906 6941
intro 6942
gen 6943
mp 279 906 6944
intro 6945
dne 6946
intro 6947
gen 6948
mp 6750 6791 6949
gen 6950
mp 282 6738 6951
intro 6952
gen 4711
mp 263 6953 6954
intro 6955
spec 200 1 906
mp 194 6957 4685
intro 6958
gen 6959
mp 258 6956 6960
intro 6961
mp 94 906 2381
spec 89 1 906
mp 89 906 6964
intro 906
intro 6966
gen 6967
mp 244 6965 6968
intro 6969
mp 247 6963 6970
intro 6971
gen 6972
mp 251 6962 6973
intro 6974
spec 216 1 906
spec 215 0 6976
mp 235 6977 906
mp 104 6978 4616
intro 6979
gen 6980
mp 237 6975 6981
intro 6982
imp 119 86
= 223 222
= 115 129
imp 6986 86
all 6987
imp 6988 86
= 222 1157
imp 6990 3293
imp 6989 6991
= 1157 223
imp 6993 601
imp 6423 6994
all 6995
spec 228 5 906
spec 6996 17 6997
spec 6992 1 6998
imp 3247 86
imp 7000 3220
spec 208 17 906
spec 7001 5 7002
mp 6984 7003 906
mp 679 6999 7004
* 114 6
= 1 7006
refl 222
law 7008
subst 7007 222 223 906 7009
mp 6985 7005 7010
subst 327 5 17 7011 2374
mp 37 906 7012
intro 7013
= 1157 222
imp 7015 2927
imp 134 7016
= 1643 223
imp 7018 3863
imp 6057 7019
all 7020
spec 228 17 906
spec 7021 5 7022
spec 7017 1 7023
mp 119 7024 906
mp 224 7025 906
mp 37 906 7026
intro 7027
mp 6984 7014 7028
intro 7029
dne 7030
intro 7031
gen 7032
gen 7033
gen 7034
mp 232 6983 7035
intro 7036
* 1 6
= 7038 0
= 129 130
+ 129 0
= 1 7041
refl 3620
law 7043
subst 7042 3620 114 3622 7044
subst 7040 0 1 4683 7045
subst 6151 115 17 906 7046
intro 7047
= 6898 0
= 2050 0
imp 7050 193
spec 220 61 906
spec 7051 1 7052
+ 2049 5
= 7054 1
* 5 170
= 1 7056
mulS 1 5
law 7058
refl 7038
law 7060
subst 7057 7038 6898 7059 7061
subst 7055 7038 0 906 7062
mp 7049 7053 7063
mp 193 7048 7064
intro 7065
+ 7006 7038
+ 7006 0
= 7067 7068
+ 1 7056
= 7070 2833
= 7056 0
imp 7071 7072
* 17 264
+ 1 7074
= 7075 13
= 7074 5
imp 7076 7077
all 7078
spec 46 7038 906
spec 7079 0 7080
spec 7073 7006 7081
* 129 170
+ 7083 7056
= 7084 1
* 115 6
* 5914 170
= 7087 1
* 17 6
* 114 170
= 7090 1
+ 7083 0
= 1 7092
add0 7006
law 7094
refl 7068
law 7096
subst 7093 7068 7006 7095 7097
= 1 7083
refl 7006
law 7100
subst 7099 7006 7089 906 7101
subst 7091 7006 7068 7098 7102
* 1 170
= 7087 7104
refl 7086
law 7106
subst 7105 115 17 906 7107
subst 7088 7089 7068 7103 7108
+ 1317 114
+ 61 7110
+ 1 7111
= 1 7087
* 5569 6471
+ 5 129
+ 51 17
* 7115 7116
= 7117 1
+ 1 61
+ 7119 7110
+ 5 2049
+ 7121 1
+ 5 2050
= 7122 7123
spec 23 1 906
spec 22 61 7125
spec 7124 7110 7126
* 1 6471
* 114 6471
+ 7128 7129
* 5 7116
* 129 7116
+ 7131 7132
= 7133 1
+ 7119 7129
+ 7121 7132
= 7136 7122
= 7132 1
+ 114 1317
spec 5186 1317 5187
* 114 51
+ 7141 150
* 129 51
+ 7143 148
= 7144 1
+ 114 150
+ 129 148
= 7147 130
refl 7146
law 7149
subst 7148 150 1317 1366 7150
+ 1 148
= 7144 7152
spec 53 114 906
refl 7142
law 7155
subst 7153 7141 114 7154 7156
subst 7145 7146 7139 7151 7157
* 129 252
+ 7143 461
= 7159 7160
* 425 8
+ 426 428
= 7162 7163
all 7164
spec 71 114 906
spec 7165 51 7166
spec 7161 5 7167
subst 7138 7142 7139 7158 7168
subst 7138 7139 7110 7140 7169
refl 7135
law 7171
subst 7137 7129 7110 7170 7172
+ 1 7132
= 7133 7174
= 7131 1
+ 52 61
* 5 51
+ 7178 2049
+ 1 2049
= 7179 7180
spec 53 1 906
refl 7177
law 7183
subst 7181 52 1 7182 7184
* 5 252
+ 7178 56
= 7186 7187
spec 71 1 906
spec 70 51 7189
spec 7188 5 7190
subst 7176 7177 7119 7185 7191
refl 7130
law 7193
subst 7175 7128 7119 7192 7194
subst 7134 7135 7120 7173 7195
* 7115 1
+ 56 461
= 7197 7198
spec 77 1 906
spec 76 114 7200
spec 7199 6471 7201
subst 7118 7130 7120 7196 7202
subst 7118 7120 7112 7127 7203
* 5569 6
* 7115 170
= 7206 7197
refl 7205
law 7208
subst 7207 6 6471 6489 7209
spec 5186 1 5187
subst 7105 115 5569 7211 7107
subst 7088 7205 7114 7210 7212
subst 7088 7114 7112 7204 7213
subst 7113 7086 7112 7214 7107
+ 7110 7119
+ 779 129
+ 7217 7121
= 7218 1
+ 61 114
+ 1 7220
+ 1317 7221
+ 2049 129
+ 5 7223
+ 779 7224
= 7225 1
+ 1317 7220
+ 1 7227
+ 779 7223
+ 5 7229
= 7230 8
+ 779 2050
+ 779 1
+ 2049 7233
= 7232 7234
+ 1314 8
+ 1314 1
+ 5 7237
= 7236 7238
all 7239
spec 34 1317 906
spec 7240 61 7241
spec 7235 114 7242
refl 7228
law 7244
subst 7231 7227 7111 7243 7245
+ 779 8
+ 5 7233
= 7247 7248
spec 7240 1 7241
spec 7249 7220 7250
subst 7226 7228 7112 7246 7251
+ 114 7119
+ 1317 7253
+ 129 7121
+ 779 7255
= 7256 7233
= 7255 1
+ 114 61
+ 1 7259
+ 129 2049
+ 5 7261
= 7262 8
spec 5186 61 5187
refl 7260
law 7265
subst 7263 7259 7220 7264 7266
+ 129 8
+ 5 130
= 7268 7269
+ 425 8
+ 5 3997
= 7271 7272
all 7273
spec 34 114 906
spec 7274 1 7275
spec 7270 61 7276
subst 7258 7260 7221 7267 7277
refl 7254
law 7279
subst 7257 7253 7221 7278 7280
+ 7217 1
+ 779 130
= 7282 7283
+ 1314 5
+ 7285 1
= 7286 7236
all 7287
spec 23 1317 906
spec 7288 114 7289
spec 7284 7119 7290
subst 7219 7254 7222 7281 7291
subst 7219 7222 7112 7252 7292
+ 7110 7038
+ 7217 7056
= 7295 7282
= 7056 1
= 7056 56
subst 7298 6 6471 6489 7061
subst 7297 7128 7119 7192 7299
refl 7294
law 7301
subst 7296 7038 7119 7300 7302
= 7084 7070
= 7083 1
= 7083 461
subst 7306 6 6471 6489 7101
subst 7305 7129 7110 7170 7307
refl 7067
law 7309
subst 7304 7006 7110 7308 7310
subst 7085 7294 7216 7303 7311
subst 7085 7216 7112 7293 7312
subst 7085 7112 7086 7215 7313
subst 7085 7086 7068 7109 7314
mp 7069 7082 7315
mp 7039 7066 7316
mp 2927 906 7317
intro 7318
gen 7319
mp 118 906 7320
intro 7321
dne 7322
intro 7323
intro 7324
gen 7325
gen 7326
gen 7327
mp 229 7037 7328
intro 7329
+ 5 195
= 7331 0
= 195 0
imp 7332 7333
imp 219 7334
all 7335
= 2833 0
imp 7337 797
ind 219
mp 7338 7339 4677
= 9 0
nz 8
law 7342
s 18
= 7344 1
+ 17 6
= 1 7346
addS 5 1
law 7348
refl 7331
law 7350
subst 7347 7331 9 7349 7351
subst 7345 7331 0 906 7352
mp 7341 7343 7353
intro 7354
dne 7355
intro 7356
intro 7357
gen 7358
mp 7336 7340 7359
gen 7360
mp 221 7330 7361
intro 7362
= 171 17
imp 7364 86
all 7365
imp 7366 86
spec 183 5 906
spec 6508 1 6509
spec 3259 5 7369
imp 603 3257
imp 123 7371
spec 212 5 906
spec 7372 1 7373
mp 110 7374 906
mp 189 7375 906
mp 188 7370 7376
mp 206 7377 906
mp 7367 7368 7378
intro 7379
dne 7380
intro 7381
intro 7382
gen 7383
gen 7384
mp 217 7363 7385
intro 7386
mp 194 6957 906
= 560 114
imp 7389 86
all 7390
imp 7391 86
spec 7390 1 906
+ 559 5
= 7394 1
= 1 135
refl 137
law 7397
subst 7396 137 17 906 7398
subst 302 17 137 7399 4719
= 7394 130
+ 51 5569
+ 114 195
+ 129 6
= 1 7404
= 7404 1
+ 114 252
+ 129 6471
= 7408 1
+ 51 115
+ 51 5914
= 7411 252
refl 7410
law 7413
subst 7412 115 5569 7211 7414
+ 129 252
+ 51 130
= 7416 7417
spec 7274 51 7275
spec 7418 1 7419
subst 7409 7410 7402 7415 7420
= 7404 130
refl 7403
law 7423
subst 7422 195 252 6536 7424
subst 7406 7407 7402 7421 7425
subst 7405 7403 7402 7426 7424
+ 51 114
+ 7428 1
+ 51 129
+ 7430 5
= 7431 1
+ 7430 1
= 7433 7417
+ 6471 1
+ 51 8
= 7435 7436
all 7437
spec 23 51 906
spec 7438 114 7439
spec 7434 1 7440
subst 7432 7410 7402 7415 7441
= 7394 13
= 559 1
spec 5186 51 5187
= 1 6450
= 6450 1
s 3620
s 7041
= 7449 195
refl 7448
law 7451
subst 7450 3620 114 3622 7452
addS 114 0
law 7454
subst 7447 7448 264 7453 7455
refl 6437
law 7457
subst 7446 6437 264 7456 7458
subst 7444 6437 7428 7445 7459
refl 581
law 7461
subst 7443 264 7428 7460 7462
subst 7395 7429 7402 7442 7463
subst 7395 7402 7403 7427 7464
subst 7401 195 5 6639 7465
subst 7395 137 17 7400 7466
mp 3250 7393 7467
intro 7468
mp 7392 906 7469
intro 7470
gen 7471
mp 198 7388 7472
intro 7473
dne 7474
mp 3253 906 7475
intro 7476
= 114 115
= 1 3620
add0 17
law 7480
refl 6477
law 7482
subst 7479 6477 17 7481 7483
subst 7478 0 1 4683 7484
subst 2970 25 5 906 7485
mp 37 906 7486
intro 7487
dne 7488
mp 3253 906 7489
intro 7490
mp 194 7477 7491
intro 7492
dne 7493
mp 3253 906 7494
intro 7495
gen 7496
mp 109 906 7497
intro 7498
dne 7499
intro 7500
intro 7501
gen 7502
gen 7503
mp 213 7387 7504
intro 7505
imp 188 86
= 8 170
imp 7508 86
all 7509
imp 7510 86
imp 7507 7511
all 7512
imp 208 7513
all 7514
imp 104 86
imp 7516 235
all 7517
ind 208
mp 104 906 4616
intro 7520
dne 7521
intro 7522
gen 7523
mp 7518 7519 7524
= 8 559
imp 7526 86
all 7527
imp 7528 86
spec 177 1 906
spec 176 17 7530
spec 7001 1 906
imp 3247 3980
spec 177 17 906
spec 7533 1 7534
mp 123 7535 906
subst 3952 195 5 6639 7536
mp 3253 906 7537
intro 7538
mp 4579 7532 7539
mp 4583 7531 7540
subst 7529 195 5 6639 7541
mp 3149 906 7542
intro 7543
gen 7544
mp 198 7388 7545
intro 7546
dne 7547
mp 7511 906 7548
intro 7549
= 8 264
imp 7551 86
all 7552
imp 7553 86
spec 104 6 906
subst 7554 0 1 4683 7555
mp 7511 906 7556
intro 7557
mp 194 7550 7558
intro 7559
dne 7560
intro 7561
gen 7562
intro 7563
gen 7564
mp 7515 7525 7565
mp 209 7506 7566
intro 7567
imp 7333 86
= 6 195
imp 7570 86
all 7571
imp 7572 86
imp 7569 7573
imp 200 7574
all 7575
imp 797 86
= 0 195
imp 7578 86
all 7579
imp 7580 86
imp 7577 7581
ind 200
mp 797 906 2130
intro 7584
dne 7585
intro 7586
mp 7582 7583 7587
= 195 195
spec 7571 1 906
refl 195
law 7591
mp 7589 7590 7592
intro 7593
intro 7594
intro 7595
gen 7596
mp 7576 7588 7597
mp 201 7568 7598
intro 7599
mp 188 7370 906
spec 112 1 906
spec 111 5 7602
subst 327 5 1 906 2374
mp 2022 7603 7604
mp 206 7601 7605
mp 7367 7368 7606
intro 7607
intro 7608
gen 7609
gen 7610
mp 192 7600 7611
intro 7612
nz 1
law 7614
= 7331 5105
+ 1 6
= 7617 2833
= 6 0
imp 7618 7619
+ 1 170
= 7621 13
= 170 5
imp 7622 7623
all 7624
spec 46 195 906
spec 7625 0 7626
spec 7620 5 7627
= 7346 1
+ 170 5
= 7630 1
= 1 6477
refl 5105
law 7633
subst 7632 5105 5 5107 7634
subst 7631 5 5105 7635 906
+ 51 13
= 1 7630
+ 7116 5
= 7639 1
+ 51 18
= 7641 252
refl 7436
law 7643
subst 7642 8 13 6002 7644
+ 7116 1
+ 51 25
= 7646 7647
spec 7438 5 7439
spec 7648 1 7649
subst 7640 7436 7637 7645 7650
= 7630 13
refl 7
law 7653
subst 7652 6 6471 6489 7654
subst 7631 7435 7637 7651 7655
subst 7638 7 7637 7656 7654
+ 5 252
+ 17 6471
= 7659 1
+ 17 252
= 7661 7647
+ 114 8
+ 5 115
= 7663 7664
all 7665
spec 34 5 906
spec 7666 51 7667
spec 7662 1 7668
subst 7660 7436 7637 7645 7669
= 7346 25
subst 7671 195 252 6536 7351
subst 7629 7658 7637 7670 7672
subst 7629 7637 7 7657 7673
subst 7629 7 5105 7636 7674
mp 7616 7628 7675
mp 7333 7615 7676
mp 86 906 7677
intro 7678
gen 7679
mp 181 906 7680
intro 7681
dne 7682
intro 7683
gen 7684
mp 184 7613 7685
intro 7686
spec 4017 1 906
+ 264 5
= 7689 195
= 1 137
refl 25
law 7692
subst 7691 25 5 906 7693
subst 327 5 25 7694 2374
= 7689 1
+ 51 42
s 25
s 137
= 1 7699
= 7699 1
+ 42 51
+ 5538 51
= 7703 1
+ 1 7116
= 7658 7436
spec 34 1 906
spec 33 51 7707
spec 7706 17 7708
+ 1 6409
+ 5 6437
= 7711 8
spec 5570 51 5571
refl 7710
law 7714
subst 7712 6409 7116 7713 7715
+ 5538 1
= 7717 7664
spec 22 17 7125
spec 7718 51 7719
subst 7704 7710 7705 7716 7720
subst 7704 7705 7697 7709 7721
s 42
= 1 7703
+ 42 0
s 7725
+ 5538 0
s 7727
= 7728 195
add0 42
law 7730
refl 7726
law 7732
subst 7729 7725 42 7731 7733
addS 42 0
law 7735
subst 7704 7726 7723 7734 7736
refl 7702
law 7738
subst 7724 7702 7723 7737 7739
= 7699 195
refl 7698
law 7742
subst 7741 25 42 5572 7743
subst 7701 7723 7702 7740 7744
subst 7701 7702 7697 7722 7745
subst 7700 7698 7697 7746 7743
+ 7428 5
= 7748 1
+ 51 137
= 7750 252
refl 7647
law 7752
subst 7751 25 42 5572 7753
= 7429 7410
spec 7438 17 7439
spec 7755 1 7756
subst 7749 7647 7697 7754 7757
= 7689 13
= 264 1
= 1 6437
= 6437 1
= 7448 195
refl 6478
law 7764
subst 7763 6477 17 7481 7765
addS 17 0
law 7767
subst 7762 6478 170 7766 7768
refl 6409
law 7770
subst 7761 6409 170 7769 7771
subst 7760 6409 7116 7713 7772
refl 171
law 7774
subst 7759 170 7116 7773 7775
subst 7696 7646 7697 7758 7776
subst 7696 7697 7698 7747 7777
subst 7690 25 5 7695 7778
mp 172 7688 7779
intro 7780
mp 4019 906 7781
intro 7782
gen 7783
mp 109 906 7784
intro 7785
dne 7786
intro 7787
gen 7788
gen 7789
mp 178 7687 7790
intro 7791
spec 132 1 906
+ 115 5
= 7794 18
= 6037 115
= 5914 114
imp 7796 7797
+ 425 17
+ 7799 1
= 7800 8
= 7799 5
imp 7801 7802
all 7803
spec 40 115 906
spec 7804 17 7805
spec 7798 5 7806
+ 5914 17
= 7808 1
+ 1 5538
+ 135 5
= 1 7811
= 7811 1
+ 5833 5
= 7814 1
+ 5 5569
spec 7666 1 7667
spec 32 114 7817
+ 17 5914
= 7819 25
refl 7664
law 7821
subst 7820 115 5569 7211 7822
+ 5833 1
+ 17 130
= 7824 7825
= 161 7663
all 7827
spec 23 5 906
spec 7828 114 7829
spec 7826 1 7830
subst 7815 7664 7816 7823 7831
subst 7815 7816 7810 7818 7832
= 7811 13
refl 161
law 7835
subst 7834 137 5538 5858 7836
subst 7813 7717 7810 7833 7837
subst 7812 161 7810 7838 7836
+ 5569 5
+ 7115 17
= 7841 1
+ 1 137
+ 5 135
= 7844 8
refl 7843
law 7846
subst 7845 137 5538 5858 7847
+ 7115 1
= 7849 7269
spec 22 114 7125
spec 7850 5 7851
subst 7842 7843 7810 7848 7852
= 7808 42
refl 7794
law 7855
subst 7854 115 5569 7211 7856
subst 7809 7840 7810 7853 7857
subst 7809 7810 161 7839 7858
subst 7809 161 18 906 7859
mp 7795 7807 7860
mp 116 7793 7861
intro 7862
mp 134 906 7863
intro 7864
gen 7865
mp 164 906 7866
intro 7867
dne 7868
intro 7869
gen 7870
gen 7871
gen 7872
mp 169 7792 7873
intro 7874
= 2693 148
imp 7876 86
all 7877
imp 7878 86
+ 1323 1
= 7880 1321
imp 7881 86
all 7882
imp 7883 86
+ 1317 461
+ 1321 7885
= 7886 148
spec 7882 7885 906
+ 779 61
+ 1323 7889
= 7890 2371
+ 760 17
= 1 7892
refl 6048
law 7894
subst 7893 6048 129 906 7895
subst 3676 129 6048 7896 4147
* 7892 5
+ 779 7898
+ 1323 7899
* 7892 1
= 7900 7901
= 1 5914
refl 115
law 7904
subst 7903 115 17 906 7905
subst 302 17 115 7906 4719
= 7900 1
+ 1317 1314
+ 1424 7909
+ 61 7910
* 6048 115
* 7892 5914
= 1 7913
= 7913 1
+ 5 425
* 7916 5569
+ 17 760
* 7918 7115
= 7919 1
+ 61 1317
+ 1424 1314
+ 7921 7922
+ 2049 779
+ 1494 2150
+ 7924 7925
= 7926 1
+ 1317 7922
+ 61 7928
+ 779 7925
+ 2049 7930
= 7931 2050
+ 1494 1
+ 779 7933
+ 1494 7233
= 7934 7935
spec 7240 1424 7241
spec 7936 1314 7937
refl 7929
law 7939
subst 7932 7928 7910 7938 7940
+ 7924 1
= 7942 7234
+ 784 5
+ 7944 1
+ 784 8
= 7945 7946
all 7947
spec 23 61 906
spec 7948 1317 7949
spec 7943 7922 7950
subst 7927 7929 7911 7941 7951
* 5 5569
* 425 5569
+ 7953 7954
* 17 7115
* 760 7115
+ 7956 7957
= 7958 1
+ 7921 7954
+ 7924 7957
= 7961 7942
= 7957 1
+ 428 1321
+ 1242 1323
= 7965 1
+ 1424 1321
+ 1494 1323
= 7968 7933
refl 7967
law 7970
subst 7969 1321 1314 1329 7971
+ 1 1323
= 7965 7973
refl 7964
law 7975
subst 7974 428 1424 1621 7976
subst 7966 7967 7922 7972 7977
* 760 8
+ 1242 890
= 7979 7980
spec 6322 1 6323
spec 7981 114 7982
subst 7963 7964 7922 7978 7983
refl 7960
law 7985
subst 7962 7954 7922 7984 7986
+ 1 7957
= 7958 7988
= 7956 1
+ 56 1317
+ 66 779
+ 1 779
= 7992 7993
= 67 1823
spec 63 5 906
spec 7995 1 7996
refl 7991
law 7998
subst 7994 56 61 7997 7999
* 114 8
+ 150 308
= 8001 8002
all 8003
spec 71 5 906
spec 8004 1 8005
spec 69 114 8006
subst 7990 7991 7921 8000 8007
refl 7955
law 8009
subst 7989 7953 7921 8008 8010
subst 7959 7960 7923 7987 8011
* 7918 1
+ 67 890
= 8013 8014
* 137 1
+ 308 56
= 8016 8017
all 8018
spec 77 5 906
spec 8019 425 8020
spec 8015 5569 8021
subst 7920 7955 7923 8012 8022
subst 7920 7923 7911 7952 8023
* 7916 115
* 7918 5914
= 8026 8013
refl 8025
law 8028
subst 8027 115 5569 7211 8029
* 1 5914
= 7913 8031
spec 5639 5 5640
refl 7912
law 8034
subst 8032 6048 7916 8033 8035
subst 7915 8025 7917 8030 8036
subst 7915 7917 7911 8024 8037
subst 7914 7912 7911 8038 8035
+ 1424 1317
+ 61 8040
+ 1314 8041
+ 1494 779
+ 2049 8043
+ 2150 8044
= 8045 1
+ 1314 8040
+ 61 8047
+ 2150 8043
+ 2049 8049
= 8050 2050
= 8049 1
+ 1314 1317
+ 1424 8053
+ 2150 779
+ 1494 8055
= 8056 7933
+ 2150 1
+ 1 2150
= 8058 8059
spec 15 1314 906
spec 8060 1317 8061
refl 8054
law 8063
subst 8057 8053 7909 8062 8064
+ 2150 7933
+ 1494 8058
= 8066 8067
+ 1674 8
+ 1674 1
+ 5 8070
= 8069 8071
all 8072
spec 34 1314 906
spec 8073 1424 8074
spec 8068 1317 8075
subst 8052 8054 7910 8065 8076
refl 8048
law 8078
subst 8051 8047 7910 8077 8079
+ 2150 2050
+ 2049 8058
= 8081 8082
spec 8073 61 8074
spec 8083 8040 8084
subst 8046 8048 7911 8080 8085
* 6048 1
+ 1317 8087
+ 1314 8088
+ 2150 7899
= 8090 8058
= 7899 1
+ 61 1424
+ 1317 8093
+ 2049 1494
+ 779 8095
= 8096 1
+ 1317 1424
+ 61 8098
+ 779 1494
+ 2049 8100
= 8101 2050
= 7233 7993
spec 15 1317 906
spec 8103 1424 8104
refl 8099
law 8106
subst 8102 8098 8040 8105 8107
spec 7235 1424 7242
subst 8097 8099 8041 8108 8109
= 7899 7233
= 7898 1
* 7916 1
* 7918 5
= 8114 1
+ 56 428
+ 66 1242
= 8117 1
+ 61 428
+ 2049 1242
= 8120 2050
refl 8119
law 8122
subst 8121 428 1424 1621 8123
= 8117 6291
refl 8116
law 8126
subst 8125 56 61 7997 8127
subst 8118 8119 8093 8124 8128
spec 8015 1 8021
subst 8115 8116 8093 8129 8130
= 7898 61
refl 8087
law 8133
subst 8132 6048 7916 8033 8134
subst 8112 8113 8093 8131 8135
refl 8088
law 8137
subst 8111 8087 8093 8136 8138
subst 8092 8094 8041 8110 8139
refl 8089
law 8141
subst 8091 8088 8041 8140 8142
+ 1 7899
= 7900 8144
+ 1321 8088
refl 8146
law 8147
subst 8145 1321 1314 1329 8148
subst 7908 8089 8042 8143 8149
subst 7908 8042 7911 8086 8150
subst 7908 7911 7912 8039 8151
subst 7902 115 17 7907 8152
subst 7891 6048 129 7897 8153
mp 7887 7888 8154
intro 8155
mp 7884 906 8156
intro 8157
gen 8158
mp 118 906 8159
intro 8160
dne 8161
mp 7879 906 8162
intro 8163
gen 8164
mp 133 906 8165
intro 8166
dne 8167
intro 8168
intro 8169
gen 8170
gen 8171
gen 8172
gen 8173
mp 160 7875 8174
intro 8175
+ 425 114
+ 8177 1
= 8178 135
imp 8179 86
all 8180
imp 8181 86
+ 760 129
+ 8183 1
= 8184 8177
imp 8185 86
all 8186
imp 8187 86
+ 8177 8
= 8189 135
spec 8186 8 906
+ 8183 18
= 8192 5569
+ 7892 1
= 8192 8194
= 8192 1
+ 114 425
+ 5 8197
+ 1 8198
+ 6048 115
+ 7892 5914
= 1 8201
= 8201 1
+ 7916 5569
+ 7918 7115
= 8205 1
+ 1 8197
+ 5 8207
spec 32 8197 7817
+ 425 5569
+ 5 8210
+ 760 7115
+ 17 8212
= 8213 25
= 8212 1
+ 1 8177
+ 5 8183
= 8217 8
spec 5639 114 5640
refl 8216
law 8220
subst 8218 8177 8197 8219 8221
+ 1020 8
+ 5 5767
= 8223 8224
all 8225
spec 34 425 906
spec 8226 1 8227
spec 5529 114 8228
subst 8215 8216 8207 8222 8229
refl 8211
law 8231
subst 8214 8210 8207 8230 8232
+ 7918 1
+ 17 4002
= 8234 8235
spec 7828 425 7829
spec 8236 5569 8237
subst 8206 8211 8208 8233 8238
subst 8206 8208 8199 8209 8239
+ 7916 115
+ 7918 5914
= 8242 8234
refl 8241
law 8244
subst 8243 115 5569 7211 8245
+ 1 5914
= 8201 8247
refl 8200
law 8249
subst 8248 6048 7916 8033 8250
subst 8203 8241 8204 8246 8251
subst 8203 8204 8199 8240 8252
subst 8202 8200 8199 8253 8250
+ 8197 13
+ 129 760
+ 8256 5980
= 8257 1
+ 1 7916
+ 114 8259
+ 5 7918
+ 129 8261
= 8262 1
+ 114 7916
+ 1 8264
+ 129 7918
+ 5 8266
= 8267 8
+ 129 25
= 8269 7825
spec 7274 5 7275
spec 8270 425 8271
refl 8265
law 8273
subst 8268 8264 8198 8272 8274
spec 7270 7916 7276
subst 8263 8265 8199 8275 8276
+ 425 13
+ 114 8278
+ 760 5980
+ 129 8280
= 8281 130
= 8280 1
+ 1 6048
+ 5 7892
= 8285 8
refl 8284
law 8287
subst 8286 6048 7916 8033 8288
spec 5529 5 8228
subst 8283 8284 8259 8289 8290
refl 8279
law 8292
subst 8282 8278 8259 8291 8293
+ 8256 1
+ 129 4002
= 8295 8296
= 6049 7271
all 8298
spec 23 114 906
spec 8299 425 8300
spec 8297 13 8301
subst 8258 8279 8260 8294 8302
subst 8258 8260 8199 8277 8303
+ 8197 8
+ 8256 18
= 8306 8295
refl 8305
law 8308
subst 8307 8 13 6002 8309
+ 1 18
= 8192 8311
refl 8189
law 8313
subst 8312 8177 8197 8219 8314
subst 8196 8305 8255 8310 8315
subst 8196 8255 8199 8304 8316
subst 8196 8199 8200 8254 8317
subst 8195 115 17 7907 8318
subst 8193 6048 129 7897 8319
mp 8190 8191 8320
intro 8321
mp 8188 906 8322
intro 8323
gen 8324
mp 118 906 8325
intro 8326
dne 8327
mp 8182 906 8328
intro 8329
gen 8330
mp 133 906 8331
intro 8332
dne 8333
intro 8334
intro 8335
gen 8336
gen 8337
gen 8338
gen 8339
mp 147 8176 8340
intro 8341
= 7268 17
spec 3999 8 906
+ 425 18
= 8345 1
= 8345 13
= 1 7799
refl 5914
law 8349
subst 8348 5914 114 906 8350
subst 2855 114 5914 8351 2857
+ 1 7115
+ 7799 5
= 1 8354
= 8354 1
+ 17 425
+ 8357 5
= 8358 1
+ 5 4133
spec 32 129 7817
+ 17 6048
= 8362 25
spec 5295 1 5296
refl 7269
law 8365
subst 8363 130 4133 8364 8366
+ 8357 1
+ 17 3997
= 8368 8369
spec 7828 129 7829
spec 8370 1 8371
subst 8359 7269 8360 8367 8372
subst 8359 8360 8353 8361 8373
= 8354 13
spec 5295 5 5296
refl 6037
law 8377
subst 8375 5914 7115 8376 8378
subst 8356 7849 8353 8374 8379
subst 8355 6037 8353 8380 8378
+ 129 13
+ 425 5980
= 8383 1
+ 5 7799
= 8385 8
refl 8247
law 8387
subst 8386 5914 7115 8376 8388
spec 5530 1 5531
spec 7273 5 8390
subst 8384 8247 8353 8389 8391
= 8345 3997
refl 7268
law 8394
subst 8393 8 13 6002 8395
subst 8346 8382 8353 8392 8396
subst 8346 8353 6037 8381 8397
subst 8347 5914 114 8352 8398
subst 8346 115 17 7907 8399
mp 8343 8344 8400
intro 8401
mp 4001 906 8402
intro 8403
gen 8404
mp 118 906 8405
intro 8406
dne 8407
mp 6423 906 8408
intro 8409
gen 8410
mp 118 906 8411
intro 8412
dne 8413
intro 8414
intro 8415
gen 8416
gen 8417
gen 8418
mp 128 8342 8419
intro 8420
= 5105 1
spec 108 0 906
= 6477 1
subst 8424 5 1 906 5107
mp 8422 8423 8425
intro 8426
intro 8427
gen 8428
gen 8429
mp 113 8421 8430
intro 8431
spec 102 1 906
mp 3 8433 3812
intro 8434
gen 8435
mp 105 8432 8436
intro 8437
= 2833 1
spec 97 0 906
mp 8439 8440 6528
intro 8441
gen 8442
mp 100 8438 8443
intro 8444
* 1 0
= 8446 0
spec 92 0 906
mul0 1
law 8449
mp 8447 8448 8450
intro 8451
gen 8452
mp 95 8445 8453
intro 8454
spec 87 51 906
mp 53 8456 7182
intro 8457
gen 8458
mp 90 8455 8459
intro 8460
* 66 195
* 17 223
= 8462 8463
imp 81 8464
all 8465
* 56 0
* 5 8446
= 8467 8468
ind 81
* 66 0
= 8471 1
= 3609 67
= 1 4663
refl 8446
law 8475
subst 8474 8446 0 8450 8476
refl 4663
law 8478
subst 8473 0 8446 8477 8479
= 1 3609
mul0 5
law 8482
subst 8481 4663 0 8483 8479
subst 2814 4663 8468 8480 8484
mul0 56
law 8486
subst 8472 0 8468 8485 8487
mp 8469 8470 8488
* 528 6
= 8490 1
+ 79 66
* 528 5
+ 8493 528
= 8494 1
+ 80 66
* 114 66
+ 8497 528
= 8498 1
+ 56 5
* 17 8500
+ 66 17
* 114 8502
= 8503 308
= 1 7089
mulS 5 1
law 8506
refl 223
law 8508
subst 8505 223 8500 8507 8509
refl 8501
law 8511
subst 8504 8500 223 8510 8512
= 1 8503
* 114 287
+ 8497 308
= 8515 8516
* 129 8
+ 459 461
= 8518 8519
all 8520
spec 71 17 906
spec 8521 56 8522
spec 8517 5 8523
subst 8514 8501 8496 8524 8512
subst 8499 8501 8463 8513 8525
+ 1 528
= 8494 8527
refl 8492
law 8529
subst 8528 79 80 906 8530
subst 8495 8496 8463 8526 8531
mulS 66 1
law 8533
subst 8491 8492 8463 8532 8534
intro 8535
gen 8536
mp 8466 8489 8537
gen 8538
gen 8539
mp 84 8461 8540
intro 8541
* 6012 5
= 8543 1
* 1 18
* 5 6012
= 8546 1
+ 1823 61
+ 1317 2049
= 8549 1
+ 67 61
+ 150 2049
= 8552 690
spec 63 1 906
spec 62 5 8554
refl 8551
law 8556
subst 8553 61 56 8555 8557
= 8549 7180
spec 62 17 8554
refl 8548
law 8561
subst 8559 1823 67 8560 8562
subst 8550 8551 74 8558 8563
* 5 115
+ 1317 56
= 8565 8566
spec 70 17 7189
spec 8567 5 8568
subst 8547 8548 74 8564 8569
* 6012 1
* 1 6012
= 8571 8572
spec 63 18 906
spec 8573 1 8574
subst 8544 8545 74 8570 8575
gen 8576
gen 8577
gen 8578
mp 78 8542 8579
intro 8580
* 17 7331
+ 66 222
= 8582 8583
imp 69 8584
all 8585
* 5 2833
+ 56 4663
= 8587 8588
ind 69
* 17 5105
= 8591 1
= 66 1
+ 56 0
+ 66 0
= 8595 287
refl 8594
law 8597
subst 8596 0 4663 8484 8598
= 1 8595
add0 56
law 8601
subst 8600 8594 56 8602 8598
subst 8593 8594 8588 8599 8603
= 8591 67
refl 8587
law 8606
subst 8605 2833 1 6528 8607
subst 8592 56 8588 8604 8608
mp 8589 8590 8609
* 114 7346
= 8611 1
* 17 9
* 114 7344
= 8614 1
+ 65 17
* 114 18
+ 8617 114
= 8618 1
+ 68 17
+ 528 150
+ 8621 114
= 8622 1
+ 67 17
+ 66 8624
+ 150 114
+ 528 8626
= 8627 529
mulS 17 1
law 8629
subst 7007 222 8624 8630 7009
refl 8625
law 8632
subst 8628 8624 222 8631 8633
+ 8621 1
+ 528 690
= 8635 8636
+ 2933 1
+ 586 8
= 8638 8639
all 8640
spec 23 66 906
spec 8641 67 8642
spec 8637 17 8643
subst 8623 8625 8583 8634 8644
= 8618 5569
refl 8616
law 8647
subst 8646 65 68 906 8648
subst 8619 8620 8583 8645 8649
mulS 17 8
law 8651
subst 8615 8616 8583 8650 8652
= 8611 308
refl 8582
law 8655
subst 8654 7331 9 7349 8656
subst 8612 8613 8583 8653 8657
intro 8658
gen 8659
mp 8586 8610 8660
gen 8661
gen 8662
mp 72 8581 8663
intro 8664
* 195 5
= 223 8666
imp 62 8667
all 8668
= 8446 48
ind 62
= 4663 1
subst 8672 0 48 2865 8450
mp 8670 8671 8673
= 7089 1
= 8502 1
+ 61 5
* 6 17
= 1 8678
spec 59 1 906
spec 58 5 8680
refl 8666
law 8682
subst 8679 8666 8677 8681 8683
= 8502 42
refl 8500
law 8686
subst 8685 56 61 906 8687
subst 8676 8677 8666 8684 8688
subst 8675 8500 8666 8689 8507
intro 8690
gen 8691
mp 8669 8674 8692
gen 8693
mp 64 8665 8694
intro 8695
* 6 195
+ 223 195
= 8697 8698
imp 58 8699
all 8700
+ 8446 0
= 6773 8702
ind 58
= 6777 1
+ 4663 0
= 1 8706
add0 8446
law 8708
refl 8702
law 8710
subst 8707 8702 8446 8709 8711
subst 2814 8446 8702 8712 8477
subst 8705 0 8702 8713 6781
mp 8703 8704 8714
* 170 6
= 8716 1
+ 4032 170
= 8718 1
+ 57 6
+ 66 5
+ 8721 170
= 8722 1
+ 57 5
s 8724
+ 8721 17
s 8726
= 8727 1
+ 8500 1
s 8729
+ 8502 5
s 8731
= 8732 1
+ 8500 195
+ 8502 6
= 8735 7617
refl 8734
law 8737
subst 8736 8500 223 8510 8738
= 1 8735
addS 8500 1
law 8741
subst 8740 8734 8730 8742 8738
subst 8733 8734 8698 8739 8743
= 8727 195
+ 8721 1
+ 287 5
= 8746 8747
+ 3803 1
+ 529 5
= 8749 8750
all 8751
spec 29 56 906
spec 8752 1 8753
spec 8748 5 8754
refl 8725
law 8756
subst 8745 8724 8729 8755 8757
subst 8728 8730 8698 8744 8758
addS 57 5
law 8760
subst 8723 8725 8698 8759 8761
= 8718 7621
subst 8763 55 57 906 6908
subst 8719 8720 8698 8762 8764
mulS 6 1
law 8766
subst 8717 6906 8698 8765 8767
intro 8768
gen 8769
mp 8701 8715 8770
gen 8771
mp 60 8696 8772
intro 8773
= 7178 1
+ 8446 1
+ 4663 5
= 8777 1
= 8777 13
refl 8776
law 8780
subst 8779 8446 0 8450 8781
subst 8778 2 1 3812 8782
mulS 1 0
law 8784
subst 8775 8776 1 8783 8785
gen 8786
mp 54 8774 8787
intro 8788
* 0 195
= 8790 0
imp 49 8791
all 8792
* 0 0
= 8794 0
ind 49
mul0 0
law 8797
mp 8795 8796 8798
* 0 6
= 8800 1
+ 48 0
+ 807 0
= 8803 1
add0 48
law 8805
subst 8804 48 0 906 8806
mulS 0 1
law 8808
subst 8801 8802 0 8807 8809
intro 8810
gen 8811
mp 8793 8799 8812
mp 50 8789 8813
intro 8814
= 115 25
imp 8816 2927
= 130 8
imp 8818 3863
all 8819
spec 40 17 906
spec 8820 5 8821
spec 8817 1 8822
= 137 1
= 5538 1
spec 14 5 6519
subst 8825 13 8 8826 906
subst 8824 42 8 8827 5572
mp 36 8823 8828
intro 8829
gen 8830
gen 8831
gen 8832
mp 47 8815 8833
intro 8834
+ 17 195
= 8836 7331
imp 8837 37
imp 38 8838
all 8839
= 5105 2833
imp 8841 106
ind 38
subst 8424 2833 1 6528 906
subst 602 5105 1 8844 7635
intro 8845
mp 8842 8843 8846
= 7698 9
inj 25 8
law 8849
+ 114 6
= 8851 1
subst 8852 7331 9 7349 906
= 1 8851
addS 17 1
law 8855
refl 8836
law 8857
subst 8854 8836 7698 8856 8858
subst 7701 8836 9 8853 8859
mp 8848 8850 8860
mp 36 906 8861
intro 8862
intro 8863
gen 8864
mp 8840 8847 8865
gen 8866
gen 8867
mp 41 8835 8868
intro 8869
+ 114 18
= 8871 1
+ 6012 5
= 8873 1
+ 5980 1
+ 6103 1
+ 17 115
= 8876 8877
spec 7828 17 7829
spec 8878 1 8879
= 8873 13
spec 5570 5 5571
refl 19
law 8883
subst 8881 18 5980 8882 8884
subst 8874 8875 31 8880 8885
= 1 8873
+ 6012 1
+ 114 25
= 8888 8889
= 6037 7268
all 8891
spec 23 17 906
spec 8892 5 8893
spec 8890 1 8894
subst 8887 19 20 8895 8884
subst 8872 19 31 8886 8896
gen 8897
gen 8898
gen 8899
mp 35 8870 8900
intro 8901
+ 17 13
+ 137 17
= 1 8904
spec 8892 1 8893
spec 7827 5 8906
refl 26
law 8908
subst 8905 26 8903 8907 8909
= 8871 115
refl 20
law 8912
subst 8911 8 13 6002 8913
subst 8872 8903 26 8910 8914
subst 8874 20 26 8915 8895
gen 8916
gen 8917
gen 8918
mp 30 8902 8919
intro 8920
+ 18 195
+ 17 7331
= 8922 8923
imp 21 8924
all 8925
+ 8 0
+ 5 2833
= 8927 8928
ind 21
+ 18 0
= 8931 1
= 18 25
= 1 5105
refl 2833
law 8935
subst 8934 2833 1 6528 8936
refl 8
law 8938
subst 8933 1 2833 8937 8939
add0 8
law 8941
subst 8932 8 8928 8940 8942
mp 8929 8930 8943
+ 6012 6
= 8945 1
s 19
s 8873
= 8948 1
s 20
s 8871
= 8951 1
+ 17 9
+ 114 7344
= 8954 115
refl 8953
law 8956
subst 8955 9 7331 7352 8957
= 1 8954
addS 17 8
law 8960
subst 8959 8953 8950 8961 8957
subst 8952 8953 8923 8958 8962
= 8948 195
refl 8947
law 8965
subst 8964 19 20 906 8966
subst 8949 8950 8923 8963 8967
addS 18 1
law 8969
subst 8946 8947 8923 8968 8970
intro 8971
gen 8972
mp 8926 8944 8973
gen 8974
gen 8975
mp 24 8921 8976
intro 8977
+ 195 5
= 7331 8979
imp 14 8980
all 8981
= 2833 2
ind 14
= 1 6038
refl 2
law 8986
subst 8985 2 1 3812 8987
subst 8422 1 2 8988 6528
mp 8983 8984 8989
s 13
+ 6 17
= 1 8992
spec 11 1 906
spec 10 5 8994
refl 8979
law 8996
subst 8993 8979 8991 8995 8997
= 7344 195
refl 9
law 9000
subst 8999 8 13 906 9001
subst 7345 8991 8979 8998 9002
subst 7629 9 8979 9003 7349
intro 9004
gen 9005
mp 8982 8990 9006
gen 9007
mp 16 8978 9008
intro 9009
+ 6 195
s 7331
= 9011 9012
imp 10 9013
all 9014
+ 195 0
= 9016 6525
ind 10
+ 6 0
= 9019 1
subst 7570 1 2833 8937 7592
add0 195
law 9022
subst 9020 195 6525 9021 9023
mp 9017 9018 9024
+ 170 6
= 9026 1
s 7
s 7630
= 9029 1
s 9
s 7344
= 9032 195
refl 9031
law 9034
subst 9033 9 7331 7352 9035
= 9029 195
refl 9028
law 9038
subst 9037 7 9 906 9039
subst 9030 9031 9012 9036 9040
addS 6 1
law 9042
subst 9027 9028 9012 9041 9043
intro 9044
gen 9045
mp 9015 9025 9046
gen 9047
mp 12 9010 9048
intro 9049
+ 0 195
= 9051 195
imp 3 9052
all 9053
+ 0 0
= 9055 0
ind 3
add0 0
law 9058
mp 9056 9057 9059
+ 0 6
= 9061 1
s 2
s 6038
= 9064 195
refl 9063
law 9066
subst 9065 2 1 906 9067
addS 0 1
law 9069
subst 9062 9063 195 9068 9070
intro 9071
gen 9072
mp 9054 9060 9073
mp 4 9050 9074"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 10
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 10 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 2 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∃ n4 : Nat, ((n0 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 * n5) = n4)) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (∃ n3 : Nat, ((n1 * n3) = n2)))))) :=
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
