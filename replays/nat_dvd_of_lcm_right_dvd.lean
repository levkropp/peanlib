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
imp 42 14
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
= 428 17
imp 913 86
all 914
imp 915 86
imp 421 858
imp 916 917
= 890 17
imp 919 86
all 920
imp 921 86
imp 421 894
imp 922 923
all 924
spec 735 114 906
spec 925 1 926
spec 918 5 927
mp 854 906 906
intro 929
intro 930
mp 866 906 931
intro 932
dne 933
mp 854 928 934
imp 858 421
imp 894 936
all 937
imp 938 86
imp 854 939
imp 940 86
imp 941 86
imp 858 942
imp 943 86
imp 944 360
spec 945 1 906
mp 867 946 906
mp 241 935 947
mp 912 906 948
intro 949
gen 950
mp 889 908 951
intro 952
dne 953
intro 954
gen 955
gen 956
gen 957
intro 958
imp 499 365
all 960
imp 961 86
imp 241 962
imp 963 86
imp 964 86
imp 364 965
imp 966 86
imp 967 86
all 968
imp 969 86
spec 687 5 906
spec 970 1 971
imp 889 86
imp 850 86
all 974
* 425 129
= 287 976
imp 977 86
imp 286 978
imp 979 86
imp 980 86
all 981
imp 982 86
imp 332 983
imp 984 86
imp 546 985
imp 986 86
imp 987 86
all 988
imp 989 86
spec 554 66 906
spec 990 1 991
imp 944 86
all 993
imp 994 86
spec 993 1 906
= 690 976
imp 997 86
imp 527 998
imp 999 86
imp 1000 86
all 1001
imp 1002 86
imp 307 1003
imp 1004 86
imp 689 1005
imp 1006 86
imp 1007 944
imp 773 1008
= 67 760
imp 1010 86
all 1011
imp 1012 86
= 67 425
imp 1014 86
all 1015
imp 1016 86
v n7
= 56 1018
imp 1019 86
all 1020
imp 1021 86
imp 764 360
imp 1022 1023
all 1024
imp 1025 86
imp 1017 1026
imp 1027 86
imp 1028 86
imp 1013 1029
imp 1030 86
* 760 425
= 287 1032
imp 1033 86
imp 286 1034
imp 1035 86
imp 1036 86
all 1037
imp 1038 86
imp 332 1039
imp 1040 86
imp 546 1041
imp 1042 86
* 1018 1
= 1044 5
imp 1045 86
all 1046
imp 1047 86
imp 894 421
imp 1048 1049
all 1050
imp 1051 86
imp 858 1052
imp 1053 86
imp 1054 86
imp 894 1055
imp 1056 86
imp 1043 1057
imp 1031 1058
all 1059
= 67 1018
imp 1061 86
all 1062
imp 1063 86
v n8
= 56 1065
imp 1066 86
all 1067
imp 1068 86
imp 1069 831
all 1070
imp 1071 86
imp 830 1072
imp 1073 86
imp 1074 86
imp 1064 1075
imp 1076 86
* 1018 114
= 287 1078
imp 1079 86
imp 286 1080
imp 1081 86
imp 1082 86
all 1083
imp 1084 86
imp 332 1085
imp 1086 86
imp 546 1087
imp 1088 86
* 1065 1
= 1090 5
imp 1091 86
all 1092
imp 1093 86
imp 1094 859
all 1095
imp 1096 86
imp 398 1097
imp 1098 86
imp 1099 86
imp 1048 1100
imp 1101 86
imp 1089 1102
imp 1077 1103
all 1104
all 1105
spec 872 114 906
spec 1106 17 1107
spec 1060 5 1108
spec 1009 1 1109
mp 839 1110 906
mp 850 1111 906
mp 867 996 1112
intro 1113
mp 995 906 1114
intro 1115
gen 1116
mp 975 992 1117
intro 1118
dne 1119
mp 973 906 1120
intro 1121
gen 1122
mp 681 972 1123
intro 1124
dne 1125
gen 1126
gen 1127
mp 887 959 1128
intro 1129
imp 326 86
mp 836 906 906
intro 1132
intro 1133
mp 838 906 1134
intro 1135
dne 1136
mp 830 906 906
intro 1138
intro 1139
mp 835 1137 1140
intro 1141
dne 1142
spec 914 1 906
= 114 195
imp 1145 86
all 1146
spec 200 17 906
mp 746 1148 906
= 426 17
* 426 195
= 1151 222
* 760 17
* 1153 195
* 114 195
= 1154 1155
= 1153 114
imp 1156 1157
* 1078 195
= 1159 223
= 1078 5
imp 1160 1161
all 1162
spec 231 426 906
spec 1163 17 1164
spec 1158 1 1165
* 1153 1
= 1167 308
* 1153 129
= 1169 1
* 425 150
* 760 148
= 1172 1
= 1032 1
* 1 129
= 461 1175
spec 63 114 906
spec 1176 17 1177
= 1 586
imp 639 301
+ 586 1
= 1181 1032
imp 1182 86
imp 595 1183
imp 1184 86
imp 1185 86
all 1186
imp 1187 86
imp 645 1188
imp 1189 86
imp 1180 1190
imp 1191 86
= 461 1032
imp 1193 86
all 1194
imp 1195 86
* 1018 760
= 428 1197
imp 1198 86
all 1199
imp 1200 86
= 129 0
imp 1202 193
= 252 425
imp 1204 86
all 1205
imp 1206 86
= 7 760
imp 1208 86
all 1209
imp 1210 86
+ 426 1
= 1212 1197
imp 1213 86
imp 1211 1214
imp 1215 86
imp 1216 86
all 1217
imp 1218 86
imp 1207 1219
imp 1220 86
imp 1203 1221
imp 1222 86
imp 1223 1193
imp 1201 1224
= 425 0
imp 1226 193
= 252 760
imp 1228 86
all 1229
imp 1230 86
= 7 1018
imp 1232 86
all 1233
imp 1234 86
* 760 5
+ 1236 1
= 1237 17
imp 1238 86
imp 1235 1239
imp 1240 86
imp 1241 86
all 1242
imp 1243 86
imp 1231 1244
imp 1245 86
imp 1227 1246
imp 1247 86
imp 1248 855
imp 922 1249
all 1250
spec 722 114 906
spec 1251 976 1252
spec 1225 17 1253
= 461 760
imp 1255 86
all 1256
imp 1257 86
= 428 1018
imp 1259 86
all 1260
imp 1261 86
* 1018 5
= 428 1263
imp 1264 86
all 1265
imp 1266 86
imp 1262 1267
= 890 66
imp 1269 86
all 1270
imp 1271 86
imp 922 1272
all 1273
spec 730 114 906
spec 1274 425 1275
spec 1268 129 1276
= 461 425
imp 1278 86
all 1279
imp 1280 86
imp 764 499
imp 1022 1282
all 1283
imp 1284 86
imp 1281 1285
imp 1286 86
imp 1287 86
imp 1258 1288
mp 1258 906 906
intro 1290
intro 1291
mp 1289 906 1292
intro 1293
dne 1294
mp 1258 1277 1295
mp 1196 1254 1296
mp 1192 1297 906
refl 528
law 1299
subst 1179 528 976 1298 1300
subst 1174 528 784 1178 1301
= 1172 890
refl 1171
law 1304
subst 1303 150 129 906 1305
subst 1173 976 784 1302 1306
* 114 425
* 5 1308
= 1 1172
* 5 114
* 425 1311
* 760 779
= 1313 1
* 425 114
* 5 1315
* 760 129
* 17 1317
= 1318 67
* 1 760
= 890 1320
spec 63 425 906
spec 1321 114 1322
refl 1316
law 1324
subst 1319 1315 1308 1323 1325
* 5 425
* 1327 114
* 17 760
* 1329 1
* 17 890
= 1330 1331
* 150 1
* 114 56
= 1333 1334
all 1335
spec 83 5 906
spec 1336 425 1337
spec 1332 114 1338
* 426 114
= 1169 1175
spec 1321 5 1322
refl 1340
law 1343
subst 1341 426 1327 1342 1344
= 1 1169
* 760 67
= 1167 1347
* 1263 1
* 1018 56
= 1349 1350
all 1351
spec 83 425 906
spec 1352 5 1353
spec 1348 114 1354
subst 1346 1340 1312 1355 1344
subst 1314 1340 1328 1345 1356
subst 1314 1328 1316 1339 1357
subst 1314 1316 1309 1326 1358
spec 1176 5 1177
subst 1303 150 1311 1360 1305
subst 1173 1312 1309 1359 1361
subst 1310 1171 1309 1362 1305
* 1329 129
= 1364 1
subst 1365 1316 1309 1326 1339
subst 1170 1328 1309 1366 1345
subst 1170 1309 1171 1363 1367
subst 1170 1171 784 1307 1368
subst 1168 114 195 906 1369
mp 1152 1166 1370
mp 1150 906 1371
intro 1372
gen 1373
mp 1147 1149 1374
intro 1375
dne 1376
mp 851 1144 1377
intro 1378
mp 916 906 1379
intro 1380
gen 1381
mp 829 1143 1382
intro 1383
dne 1384
mp 854 906 1385
mp 826 906 906
intro 1387
intro 1388
mp 838 906 1389
intro 1390
dne 1391
spec 910 1 906
= 459 17
* 459 195
= 1395 222
* 425 17
* 1397 195
= 1398 1155
= 1397 114
imp 1399 1400
* 760 114
* 1402 195
= 1403 223
= 1402 5
imp 1404 1405
all 1406
spec 231 459 906
spec 1407 17 1408
spec 1401 1 1409
* 1397 1
= 1411 308
* 1397 129
= 1413 1
* 150 129
* 148 425
= 1416 1
* 1 425
= 1416 1418
refl 1415
law 1420
subst 1419 150 425 906 1421
subst 1417 976 784 1302 1422
* 114 129
* 5 1424
= 1 1416
* 1311 129
* 779 1
* 17 461
= 1428 1429
spec 1336 114 1337
spec 1430 129 1431
subst 1419 150 1311 1360 1421
subst 1417 1427 1425 1432 1433
subst 1426 1415 1425 1434 1421
* 5 129
* 1436 114
* 774 129
= 1438 1
* 5 586
* 17 976
= 1441 67
= 428 1418
spec 63 129 906
spec 1443 114 1444
refl 1440
law 1446
subst 1442 586 1424 1445 1447
* 774 1
* 17 428
= 1449 1450
spec 1336 129 1337
spec 1451 114 1452
subst 1439 1440 1425 1448 1453
= 1413 1175
spec 1443 5 1444
* 459 114
refl 1457
law 1458
subst 1455 459 1436 1456 1459
subst 1414 1437 1425 1454 1460
subst 1414 1425 1415 1435 1461
subst 1414 1415 784 1423 1462
subst 1412 114 195 906 1463
mp 1396 1410 1464
mp 1394 906 1465
intro 1466
gen 1467
mp 1147 1149 1468
intro 1469
dne 1470
mp 395 1393 1471
intro 1472
mp 912 906 1473
intro 1474
gen 1475
mp 825 1392 1476
intro 1477
dne 1478
mp 398 906 1479
= 428 1436
imp 1481 86
all 1482
= 428 1327
imp 1484 86
all 1485
imp 1486 86
* 5 760
= 428 1488
imp 1489 86
all 1490
imp 1491 86
imp 1289 86
= 428 760
imp 1494 86
all 1495
imp 1496 86
imp 1022 764
imp 1069 1498
all 1499
imp 1500 86
imp 1497 1501
imp 1502 86
imp 1503 86
imp 1262 1504
imp 1505 86
* 17 1018
= 56 1507
imp 1508 86
all 1509
imp 1510 86
= 56 1329
imp 1512 86
all 1513
imp 1514 86
imp 1515 778
imp 1511 1516
imp 1506 1517
= 890 1065
imp 1519 86
all 1520
imp 1521 86
= 890 1018
imp 1523 86
all 1524
imp 1525 86
v n9
= 56 1527
imp 1528 86
all 1529
imp 1530 86
imp 1069 1022
imp 1531 1532
all 1533
imp 1534 86
imp 1526 1535
imp 1536 86
imp 1537 86
imp 1522 1538
imp 1539 86
* 17 1065
= 56 1541
imp 1542 86
all 1543
imp 1544 86
imp 1511 1515
imp 1545 1546
imp 1540 1547
all 1548
= 308 1527
imp 1550 86
all 1551
imp 1552 86
= 308 1065
imp 1554 86
all 1555
imp 1556 86
v n10
= 56 1558
imp 1559 86
all 1560
imp 1561 86
imp 1531 364
imp 1562 1563
all 1564
imp 1565 86
imp 1557 1566
imp 1567 86
imp 1568 86
imp 1553 1569
imp 1570 86
* 17 1527
= 56 1572
imp 1573 86
all 1574
imp 1575 86
imp 1545 788
imp 1576 1577
imp 1571 1578
all 1579
all 1580
= 308 1558
imp 1582 86
all 1583
imp 1584 86
v n11
= 56 1586
imp 1587 86
all 1588
imp 1589 86
imp 1590 765
all 1591
imp 1592 86
imp 759 1593
imp 1594 86
imp 1595 86
imp 1585 1596
imp 1597 86
* 17 1558
= 56 1599
imp 1600 86
all 1601
imp 1602 86
imp 1603 789
imp 1598 1604
all 1605
all 1606
all 1607
spec 795 425 906
spec 1608 129 1609
spec 1581 114 1610
spec 1549 1 1611
spec 1518 129 1612
mp 1493 1613 906
spec 1321 1 1322
= 1 1236
refl 428
law 1617
subst 1616 428 5 906 1618
subst 602 428 1418 1615 1619
subst 894 5 1418 1620 906
mp 1492 1614 1621
spec 1485 1 906
spec 1443 1 1444
mp 1176 1623 1624
intro 1625
mp 1487 1622 1626
spec 484 1 906
= 425 195
imp 1629 86
all 1630
imp 1202 86
spec 200 129 906
mp 1632 1633 906
= 459 114
= 1395 1155
* 129 195
= 1398 1637
= 1397 129
imp 1638 1639
spec 1407 114 1408
spec 1640 1 1641
= 1411 461
* 1397 760
= 1644 1
* 976 5
* 1032 17
= 1647 1
* 1197 5
* 1065 1018
* 1650 17
= 1651 1
* 1018 1236
* 1018 17
* 1065 1654
= 1655 1
* 1018 774
* 114 760
* 1065 1658
= 1659 1
* 1654 425
* 1065 114
* 1662 760
= 1663 1320
refl 1661
law 1665
subst 1664 1654 114 906 1666
* 425 1018
* 17 1668
= 1 1663
= 1663 1
* 1507 425
* 114 1065
* 1673 760
= 1674 1
* 1018 425
* 17 1676
* 1065 760
* 114 1678
= 1679 308
* 1 1065
= 1090 1681
spec 63 1018 906
spec 1682 425 1683
refl 1677
law 1685
subst 1680 1676 1668 1684 1686
* 1673 1
* 114 1090
= 1688 1689
* 459 1
* 129 56
= 1691 1692
all 1693
spec 83 17 906
spec 1694 1018 1695
spec 1690 425 1696
subst 1675 1677 1669 1687 1697
spec 1682 17 1683
subst 1664 1654 1507 1699 1666
subst 1671 1672 1669 1698 1700
subst 1670 1661 1669 1701 1666
* 1662 1
* 1065 308
= 1703 1704
* 1527 5
* 1706 1
* 1527 56
= 1707 1708
all 1709
spec 83 1018 906
spec 1710 17 1711
spec 1705 425 1712
subst 1670 1661 1657 1713 1666
subst 1660 1661 1672 1700 1714
subst 1660 1672 1677 1697 1715
subst 1660 1677 1669 1687 1716
subst 1660 1669 1661 1702 1717
subst 1660 1661 1308 1667 1718
= 1655 1090
refl 1653
law 1721
subst 1720 1236 774 906 1722
subst 1656 1657 1308 1719 1723
* 760 1018
* 5 1725
= 1 1655
* 1018 1488
* 1065 1507
= 1729 1
* 5 1197
* 17 1650
= 1732 67
spec 1682 760 1683
refl 1731
law 1735
subst 1733 1197 1725 1734 1736
* 5 1018
* 1738 760
* 1541 1
* 17 1090
= 1740 1741
spec 1336 1018 1337
spec 1742 760 1743
* 1263 760
* 1065 17
* 1746 1018
* 1 1018
= 1747 1748
spec 1682 5 1683
refl 1745
law 1751
subst 1749 1263 1738 1750 1752
= 1 1747
* 1746 1
* 1065 67
= 1755 1756
spec 1710 5 1711
spec 1757 760 1758
subst 1754 1745 1728 1759 1752
subst 1730 1745 1739 1753 1760
subst 1730 1739 1731 1744 1761
subst 1730 1731 1726 1737 1762
= 1044 1748
spec 63 760 906
spec 1764 5 1765
subst 1720 1236 1488 1766 1722
subst 1656 1728 1726 1763 1767
subst 1727 1653 1726 1768 1722
* 1725 5
* 1018 1065
* 1771 17
= 1772 1
* 760 1738
* 1018 1541
= 1775 1
* 1488 1018
* 1507 1
* 17 1044
= 1778 1779
spec 1336 760 1337
spec 1780 1018 1781
* 1236 1018
* 1654 1065
= 1784 1681
refl 1783
law 1786
subst 1785 1236 1488 1766 1787
= 1 1784
* 1654 1
* 1018 67
= 1790 1791
* 1065 5
* 1793 1
* 1065 56
= 1794 1795
all 1796
spec 83 760 906
spec 1797 5 1798
spec 1792 1018 1799
subst 1789 1783 1774 1800 1787
subst 1776 1783 1777 1788 1801
subst 1776 1777 1726 1782 1802
* 760 1263
* 1018 1746
= 1805 1044
refl 1804
law 1807
subst 1806 1263 1738 1750 1808
* 1771 1
* 1018 1090
= 1810 1811
spec 1797 1018 1798
spec 1812 5 1813
subst 1773 1804 1774 1809 1814
subst 1773 1774 1726 1803 1815
* 1 17
= 1651 1817
refl 1649
law 1819
subst 1818 1197 1725 1734 1820
subst 1652 1770 1726 1816 1821
subst 1652 1726 1653 1769 1822
subst 1652 1653 1308 1724 1823
= 1647 1817
imp 1226 1202
+ 1032 1
= 1827 1650
imp 1828 86
imp 1235 1829
imp 1830 86
imp 1831 86
all 1832
imp 1833 86
imp 1231 1834
imp 1835 86
imp 1826 1836
imp 1837 86
= 890 1650
imp 1839 86
all 1840
imp 1841 86
* 1527 1065
= 1044 1843
imp 1844 86
all 1845
imp 1846 86
= 760 0
imp 1848 193
= 252 1018
imp 1850 86
all 1851
imp 1852 86
= 7 1065
imp 1854 86
all 1855
imp 1856 86
+ 1263 1
= 1858 1843
imp 1859 86
imp 1857 1860
imp 1861 86
imp 1862 86
all 1863
imp 1864 86
imp 1853 1865
imp 1866 86
imp 1849 1867
imp 1868 86
imp 1869 1839
imp 1847 1870
= 1090 17
imp 1872 86
all 1873
imp 1874 86
= 1018 0
imp 1876 193
= 252 1065
imp 1878 86
all 1879
imp 1880 86
= 7 1527
imp 1882 86
all 1883
imp 1884 86
+ 1793 1
= 1886 17
imp 1887 86
imp 1885 1888
imp 1889 86
imp 1890 86
all 1891
imp 1892 86
imp 1881 1893
imp 1894 86
imp 1877 1895
imp 1896 86
imp 1897 1045
imp 1875 1898
all 1899
spec 722 425 906
spec 1900 1197 1901
spec 1871 129 1902
= 1044 1527
imp 1904 86
all 1905
imp 1906 86
= 1044 1706
imp 1908 86
all 1909
imp 1910 86
imp 1907 1911
= 1090 66
imp 1913 86
all 1914
imp 1915 86
imp 1875 1916
all 1917
spec 730 425 906
spec 1918 1018 1919
spec 1912 760 1920
mp 1522 906 906
intro 1922
intro 1923
mp 1539 906 1924
intro 1925
dne 1926
mp 1522 1921 1927
mp 1842 1903 1928
mp 1838 1929 906
refl 1646
law 1931
subst 1825 976 1197 1930 1932
subst 1648 1649 1308 1824 1933
* 129 425
* 5 1935
= 1 1647
* 1935 5
* 425 760
* 1939 17
= 1940 1
* 129 1327
* 425 1329
= 1943 1
* 1436 425
spec 1451 425 1452
* 459 425
= 1644 1320
refl 1947
law 1949
subst 1948 459 1436 1456 1950
= 1 1644
* 425 67
= 1411 1953
* 1236 1
* 760 56
= 1955 1956
all 1957
spec 83 129 906
spec 1958 5 1959
spec 1954 425 1960
subst 1952 1947 1942 1961 1950
subst 1944 1947 1945 1951 1962
subst 1944 1945 1936 1946 1963
* 129 426
* 425 1153
= 1966 428
refl 1965
law 1968
subst 1967 426 1327 1342 1969
* 1939 1
* 425 890
= 1971 1972
spec 1958 425 1959
spec 1973 5 1974
subst 1941 1965 1942 1970 1975
subst 1941 1942 1936 1964 1976
spec 1321 129 1322
subst 1825 976 1935 1978 1932
subst 1648 1938 1936 1977 1979
subst 1937 1646 1936 1980 1932
subst 1645 1945 1936 1946 1951
subst 1645 1936 1646 1981 1982
subst 1645 1646 1308 1934 1983
subst 1643 425 195 906 1984
mp 1636 1642 1985
mp 1635 906 1986
intro 1987
gen 1988
mp 1631 1634 1989
intro 1990
dne 1991
mp 387 1628 1992
intro 1993
mp 486 906 1994
intro 1995
gen 1996
mp 1483 1627 1997
intro 1998
dne 1999
mp 390 906 2000
intro 2001
gen 2002
mp 857 906 2003
intro 2004
dne 2005
intro 2006
intro 2007
gen 2008
mp 861 1480 2009
intro 2010
mp 864 1386 2011
intro 2012
mp 867 906 2013
intro 2014
= 1 5
= 808 586
imp 2017 86
imp 806 2018
imp 2019 86
imp 2020 86
all 2021
imp 2022 86
imp 802 2023
imp 2024 86
imp 798 2025
imp 2026 86
= 808 976
imp 2028 86
imp 806 2029
imp 2030 86
imp 2031 86
all 2032
imp 2033 86
imp 802 2034
imp 2035 86
imp 798 2036
imp 2037 86
imp 2038 193
spec 821 528 906
spec 2039 1 2040
imp 193 326
* 5 17
+ 2043 1
= 2044 976
imp 2045 86
imp 336 2046
imp 2047 86
imp 2048 86
all 2049
imp 2050 86
imp 256 2051
imp 2052 86
imp 2042 2053
imp 2054 86
subst 2055 5 0 906 906
mp 2027 2041 2056
refl 1
law 2058
subst 2016 1 0 2057 2059
= 308 0
imp 2061 86
all 2062
imp 2063 86
= 48 5
imp 2065 86
all 2066
imp 2067 86
imp 854 2068
imp 858 2069
all 2070
imp 2071 86
imp 2064 2072
imp 2073 86
= 461 0
imp 2075 86
all 2076
imp 2077 86
spec 94 114 906
mp 2078 906 2079
spec 94 17 906
mp 2064 906 2081
imp 894 854
imp 1258 2083
all 918
spec 735 17 906
spec 2085 129 2086
spec 2084 1 2087
mp 755 906 906
intro 2089
intro 2090
mp 772 906 2091
intro 2092
dne 2093
mp 755 2088 2094
mp 858 2095 906
subst 241 17 0 906 2096
intro 2097
intro 2098
gen 2099
mp 2071 2082 2100
intro 2101
mp 2074 2080 2102
intro 2103
subst 944 0 1 2060 2104
mp 867 906 2105
intro 2106
mp 1131 2015 2107
intro 2108
dne 2109
intro 2110
intro 2111
gen 2112
gen 2113
gen 2114
gen 2115
mp 873 1130 2116
intro 2117
mp 798 906 906
intro 2119
intro 2120
mp 818 906 2121
intro 2122
dne 2123
refl 0
law 2125
mp 797 2124 2126
intro 2127
gen 2128
gen 2129
mp 822 2118 2130
intro 2131
= 56 1658
imp 2133 86
all 2134
imp 2135 86
= 56 1308
imp 2137 86
all 2138
imp 2139 86
* 129 1018
= 56 2141
imp 2142 86
all 2143
imp 2144 86
* 129 760
= 56 2146
imp 2147 86
all 2148
imp 2149 86
imp 2150 241
imp 2145 2151
all 2152
imp 2153 86
imp 2140 2154
imp 2155 86
imp 2156 86
imp 2136 2157
imp 2158 86
imp 2159 86
all 2160
* 425 1065
= 56 2162
imp 2163 86
all 2164
imp 2165 86
imp 2166 365
all 2167
imp 2168 86
imp 241 2169
imp 2170 86
imp 2171 86
imp 2145 2172
imp 2173 86
imp 2174 86
all 2175
imp 2176 86
spec 687 1436 906
spec 2177 1311 2178
= 67 1424
imp 2180 86
all 2181
imp 2182 86
= 308 1308
imp 2184 86
all 2185
imp 2186 86
= 308 1658
imp 2188 86
all 2189
imp 2190 86
mp 2156 906 906
intro 2192
intro 2193
mp 2158 906 2194
intro 2195
dne 2196
mp 2153 906 906
intro 2198
intro 2199
mp 2155 2197 2200
intro 2201
dne 2202
spec 2152 17 2203
= 774 774
spec 2189 425 906
refl 774
law 2207
mp 2205 2206 2208
intro 2209
mp 2191 2204 2210
= 779 779
spec 2185 129 906
refl 779
law 2214
mp 2212 2213 2215
intro 2216
mp 2187 2211 2217
= 308 1935
imp 2219 86
all 2220
imp 2221 86
= 67 1935
imp 2223 86
all 2224
imp 2225 86
imp 398 854
imp 486 2227
spec 2085 5 2086
spec 2228 1424 2229
= 308 2146
imp 2231 86
all 2232
imp 2233 86
= 308 2141
imp 2235 86
all 2236
imp 2237 86
= 56 1668
imp 2239 86
all 2240
imp 2241 86
imp 2242 360
imp 2166 2243
= 67 2146
imp 2245 86
all 2246
imp 2247 86
all 2244
imp 2249 86
imp 2248 2250
= 67 2141
imp 2252 86
all 2253
imp 2254 86
imp 2251 86
imp 2256 86
imp 2255 2257
mp 2256 906 906
intro 2259
intro 2260
mp 2258 906 2261
intro 2262
dne 2263
mp 2249 906 906
intro 2265
intro 2266
mp 2251 2264 2267
intro 2268
dne 2269
spec 2244 17 2270
mp 2238 2271 906
mp 2234 2272 906
mp 390 2230 2273
= 56 1939
imp 2275 86
all 2276
imp 2277 86
= 1411 426
imp 2279 86
all 2280
imp 2281 86
imp 421 2282
= 1167 1236
imp 2284 86
all 2285
imp 2286 86
imp 421 2287
all 2288
spec 744 114 906
spec 2289 1 2290
spec 2283 129 2291
mp 1503 906 906
intro 2293
intro 2294
mp 1505 906 2295
intro 2296
dne 2297
mp 1500 906 906
intro 2299
intro 2300
mp 1502 2298 2301
intro 2302
dne 2303
spec 1499 1 2304
= 1691 2141
imp 2306 86
all 2307
imp 2308 86
imp 639 86
imp 2282 421
imp 1632 2311
imp 1226 86
imp 2287 421
imp 2313 2314
all 2315
spec 750 114 906
spec 2316 1 2317
spec 2312 760 2318
mp 2310 2319 906
= 1 459
refl 308
law 2322
subst 2321 308 5 906 2323
mp 2255 906 906
intro 2325
intro 2326
mp 2258 906 2327
intro 2328
dne 2329
subst 2166 5 308 2324 2330
mp 2309 2320 2331
mp 1022 2305 2332
= 1691 2146
imp 2334 86
all 2335
imp 2336 86
spec 2312 425 2318
mp 2310 2338 906
mp 2248 906 906
intro 2340
intro 2341
mp 2251 2264 2342
intro 2343
dne 2344
subst 2242 5 308 2324 2345
mp 2337 2339 2346
mp 764 2333 2347
mp 499 2292 2348
subst 2278 308 5 906 2349
mp 2226 2274 2350
mp 2222 906 2351
intro 2352
gen 2353
mp 397 2218 2354
intro 2355
dne 2356
mp 2183 906 2357
intro 2358
gen 2359
mp 2161 2179 2360
intro 2361
dne 2362
mp 788 906 2363
intro 2364
= 1 784
* 1 114
= 2367 0
refl 5
law 2369
subst 327 5 0 906 2370
spec 49 17 906
subst 2368 0 5 2371 2372
refl 2043
law 2374
subst 2366 2043 0 2373 2375
spec 94 1 906
subst 421 0 2043 2376 2377
mp 788 906 2378
intro 2379
mp 1131 2365 2380
intro 2381
dne 2382
intro 2383
intro 2384
intro 2385
gen 2386
gen 2387
gen 2388
gen 2389
gen 2390
mp 796 2132 2391
intro 2392
spec 388 1 906
= 129 195
imp 2395 86
all 2396
spec 200 114 906
mp 2310 2398 906
= 150 17
* 150 195
= 2401 222
* 148 195
= 2403 1155
= 148 114
imp 2404 2405
* 1315 195
= 2407 223
= 1315 5
imp 2408 2409
all 2410
spec 231 150 906
spec 2411 17 2412
spec 2406 1 2413
* 148 1
= 2415 308
* 586 5
* 976 17
= 2418 1
spec 1443 17 1444
subst 2419 148 779 2420 906
= 1 2418
* 1424 5
* 1935 17
= 2424 1
* 114 1436
* 129 774
= 2427 1
* 129 67
= 2415 2429
* 426 1
* 425 56
= 2431 2432
all 2433
spec 83 114 906
spec 2434 5 2435
spec 2430 129 2436
subst 1426 1415 2426 2437 1421
subst 2428 1415 1427 1433 2438
subst 2428 1427 1425 1432 2439
* 114 459
* 129 1397
= 2442 461
refl 2441
law 2444
subst 2443 459 1436 1456 2445
* 1935 1
* 129 428
= 2447 2448
spec 2434 129 2435
spec 2449 5 2450
subst 2425 2441 2426 2446 2451
subst 2425 2426 1425 2440 2452
= 2418 1817
refl 2417
law 2455
subst 2454 586 1424 1445 2456
subst 2419 2423 1425 2453 2457
subst 2422 2417 1425 2458 2456
subst 1417 1425 2417 2459 1434
subst 1417 2417 779 2421 2460
subst 2416 129 195 906 2461
mp 2402 2414 2462
mp 2400 906 2463
intro 2464
gen 2465
mp 2397 2399 2466
intro 2467
dne 2468
mp 418 2394 2469
intro 2470
mp 390 906 2471
intro 2472
gen 2473
mp 740 906 2474
intro 2475
dne 2476
intro 2477
intro 2478
gen 2479
gen 2480
gen 2481
mp 751 2393 2482
intro 2483
* 586 1
= 2485 148
imp 2486 86
all 2487
imp 2488 86
spec 2487 1 906
= 2417 1
* 114 67
* 129 150
= 2493 461
refl 2492
law 2495
subst 2494 67 5 906 2496
* 1 784
= 1 2493
= 2493 1
* 114 1817
* 129 1311
= 2502 1
* 1 528
= 1440 56
refl 2504
law 2506
subst 2505 528 784 1178 2507
* 2367 17
* 1436 1
* 5 461
= 2510 2511
spec 83 1 906
spec 82 114 2513
spec 2512 17 2514
* 308 17
= 1457 2367
spec 1176 1 1177
refl 2516
law 2519
subst 2517 308 2367 2518 2520
= 1 1457
spec 2434 1 2435
spec 1693 17 2523
subst 2522 2516 2501 2524 2520
subst 2503 2516 2509 2521 2525
subst 2503 2509 2504 2515 2526
subst 2503 2504 2498 2508 2527
= 308 2367
spec 63 17 906
spec 2529 1 2530
subst 2494 67 1817 2531 2496
subst 2500 2501 2498 2528 2532
subst 2499 2492 2498 2533 2496
* 784 1
= 2423 1
* 17 2367
= 2426 1
* 1817 114
* 1311 1
* 5 308
= 2540 2541
spec 82 17 2513
spec 2542 114 2543
* 67 114
= 1415 1175
refl 2545
law 2547
subst 2546 67 1817 2531 2548
= 1 1415
spec 1694 1 1695
spec 1335 114 2551
subst 2550 2545 2537 2552 2548
subst 2538 2545 2539 2549 2553
subst 2538 2539 2498 2544 2554
* 17 308
= 2441 308
refl 2556
law 2558
subst 2557 308 2367 2518 2559
* 1424 1
* 114 461
= 2561 2562
spec 1694 114 1695
spec 2563 1 2564
subst 2536 2556 2537 2560 2565
subst 2536 2537 2498 2555 2566
= 2417 61
refl 737
law 2569
subst 2568 528 784 1178 2570
subst 2491 2535 2498 2567 2571
subst 2491 2498 2492 2534 2572
subst 2491 2492 150 2497 2573
mp 738 2490 2574
intro 2575
mp 2489 906 2576
intro 2577
gen 2578
mp 420 906 2579
intro 2580
dne 2581
intro 2582
gen 2583
gen 2584
gen 2585
mp 745 2484 2586
intro 2587
= 428 114
imp 2589 86
all 2590
imp 2591 86
= 1692 17
spec 2590 56 906
* 425 66
= 2595 1
* 1397 5
= 2597 1
= 2597 61
refl 1691
law 2600
subst 2599 459 114 906 2601
subst 2598 308 17 906 2602
= 1 2597
spec 1954 1 1960
subst 2604 1691 1692 2605 2601
subst 2596 1691 17 2603 2606
mp 2593 2594 2607
intro 2608
mp 2592 906 2609
intro 2610
gen 2611
mp 389 906 2612
intro 2613
dne 2614
mp 912 906 2615
intro 2616
gen 2617
mp 389 906 2618
intro 2619
dne 2620
intro 2621
intro 2622
gen 2623
gen 2624
gen 2625
mp 736 2588 2626
intro 2627
= 461 528
imp 2629 86
all 2630
imp 2631 86
* 114 61
= 2633 66
spec 2630 61 906
* 129 2043
= 2636 1
* 308 5
* 459 17
= 2639 1817
refl 2638
law 2641
subst 2640 308 17 906 2642
= 1 2639
spec 1693 5 2523
subst 2644 2638 2633 2645 2642
subst 2637 2638 66 2643 2646
mp 2634 2635 2647
intro 2648
mp 2632 906 2649
intro 2650
gen 2651
mp 389 906 2652
intro 2653
dne 2654
intro 2655
gen 2656
gen 2657
gen 2658
mp 731 2628 2659
intro 2660
= 148 1
= 148 461
imp 639 193
= 596 114
imp 2665 86
imp 595 2666
imp 2667 86
imp 2668 86
all 2669
imp 2670 86
imp 645 2671
imp 2672 86
imp 2664 2673
imp 2674 86
imp 639 326
= 149 114
imp 2677 86
imp 595 2678
imp 2679 86
imp 2680 86
all 2681
imp 2682 86
imp 645 2683
imp 2684 86
imp 2676 2685
imp 2686 86
imp 1202 301
+ 1315 1
= 2689 129
imp 2690 86
imp 1211 2691
imp 2692 86
imp 2693 86
all 2694
imp 2695 86
imp 1207 2696
imp 2697 86
imp 2688 2698
imp 2699 86
= 1212 129
imp 2701 86
imp 1211 2702
imp 2703 86
imp 2704 86
all 2705
imp 2706 86
imp 1207 2707
imp 2708 86
imp 1203 2709
imp 2710 86
imp 2711 602
imp 2700 2712
imp 1226 326
+ 1153 1
= 2715 425
imp 2716 86
imp 1235 2717
imp 2718 86
imp 2719 86
all 2720
imp 2721 86
imp 1231 2722
imp 2723 86
imp 2714 2724
imp 2725 86
= 1237 425
imp 2727 86
imp 1235 2728
imp 2729 86
imp 2730 86
all 2731
imp 2732 86
imp 1231 2733
imp 2734 86
imp 1227 2735
imp 2736 86
imp 2737 106
imp 2726 2738
all 2739
= 529 760
imp 2741 86
imp 527 2742
imp 2743 86
imp 2744 86
all 2745
imp 2746 86
imp 307 2747
imp 2748 86
imp 523 2749
imp 2750 86
= 690 760
imp 2752 86
imp 527 2753
imp 2754 86
imp 2755 86
all 2756
imp 2757 86
imp 307 2758
imp 2759 86
imp 689 2760
imp 2761 86
imp 2762 106
imp 2751 2763
all 2764
all 2765
spec 706 17 906
spec 2766 114 2767
spec 2740 5 2768
spec 2713 1 2769
mp 2687 2770 906
+ 308 0
= 2772 17
imp 2773 86
imp 645 2774
imp 2775 86
imp 1202 326
+ 1397 1
= 2778 129
imp 2779 86
imp 1211 2780
imp 2781 86
imp 2782 86
all 2783
imp 2784 86
imp 1207 2785
imp 2786 86
imp 2777 2787
imp 2788 86
imp 2668 2789
imp 2704 2726
all 2791
= 287 425
imp 2793 86
imp 286 2794
imp 2795 86
imp 2796 2751
all 2797
all 2798
spec 544 17 906
spec 2799 114 2800
spec 2792 1 2801
spec 2790 0 2802
= 0 114
imp 2804 86
= 2 129
imp 2806 86
all 2807
imp 2808 86
= 0 1
imp 2810 86
imp 2811 256
imp 104 2812
spec 212 0 906
spec 2813 114 2814
spec 104 114 906
mp 2809 2815 2816
subst 193 0 114 906 2126
mp 639 906 2818
intro 2819
mp 2805 2817 2820
mp 645 906 2821
+ 459 0
= 2823 1
subst 2321 308 2367 2518 2323
+ 2367 0
add0 2367
law 2827
+ 1 0
= 2823 2829
refl 2772
law 2831
subst 2830 308 2367 2518 2832
subst 2824 2826 2367 2828 2833
subst 2824 2367 308 2825 2834
subst 2824 308 17 906 2835
mp 2773 2822 2836
intro 2837
mp 2776 2803 2838
mp 2675 2771 2839
refl 150
law 2841
subst 2663 5 1 2840 2842
subst 2662 308 17 906 2843
mp 2400 906 2844
intro 2845
* 0 17
= 2847 1
= 807 1
= 807 61
= 1 129
refl 114
law 2852
subst 2851 114 0 906 2853
refl 48
law 2855
subst 2850 0 114 2854 2856
subst 2849 308 17 906 2857
= 1 807
spec 49 1 906
subst 2859 48 0 2860 2856
spec 49 5 906
subst 2848 0 48 2861 2862
subst 2848 48 17 2858 2863
= 148 1817
subst 2865 114 0 906 2842
subst 2662 807 17 2864 2866
mp 2400 906 2867
intro 2868
mp 2310 2846 2869
intro 2870
dne 2871
mp 2400 906 2872
intro 2873
gen 2874
mp 389 906 2875
intro 2876
dne 2877
intro 2878
intro 2879
gen 2880
gen 2881
gen 2882
mp 723 2661 2883
intro 2884
mp 537 906 906
intro 2886
intro 2887
mp 539 906 2888
intro 2889
dne 2890
= 0 17
imp 2892 86
= 2 114
imp 2894 86
all 2895
imp 2896 86
spec 2813 17 2814
spec 104 17 906
mp 2897 2898 2899
subst 193 0 17 906 2126
mp 301 906 2901
intro 2902
mp 2893 2900 2903
mp 307 2891 2904
= 149 425
imp 2906 86
imp 595 2907
imp 2908 86
imp 2909 86
all 2910
imp 2911 86
imp 645 2912
imp 2913 86
imp 2676 2914
mp 2913 906 906
intro 2916
intro 2917
mp 2915 906 2918
intro 2919
dne 2920
mp 645 2921 2821
= 114 17
imp 2923 189
= 171 425
imp 2925 86
all 2926
imp 2927 86
+ 586 5
= 2929 425
imp 2930 86
imp 2928 2931
imp 2932 86
= 581 760
imp 2934 86
all 2935
imp 2936 86
+ 976 17
= 2938 760
imp 2939 86
imp 2937 2940
imp 2941 86
= 2689 760
imp 2943 86
imp 1211 2944
imp 2945 86
= 129 114
imp 2947 603
imp 2948 86
imp 2946 2949
imp 2942 2950
= 560 1018
imp 2952 86
all 2953
imp 2954 86
+ 1032 114
= 2956 1018
imp 2957 86
imp 2955 2958
imp 2959 86
= 1237 1018
imp 2961 86
imp 1235 2962
imp 2963 86
= 425 5
= 114 1
imp 2966 86
imp 2965 2967
imp 2968 86
imp 2964 2969
imp 2960 2970
all 2971
= 581 1065
imp 2973 86
all 2974
imp 2975 86
+ 1197 17
= 2977 1065
imp 2978 86
imp 2976 2979
imp 2980 86
= 1858 1065
imp 2982 86
imp 1857 2983
imp 2984 86
= 760 5
imp 2986 603
imp 2987 86
imp 2985 2988
imp 2981 2989
all 2990
all 2991
= 581 1527
imp 2993 86
all 2994
imp 2995 86
+ 1662 17
= 2997 1527
imp 2998 86
imp 2996 2999
imp 3000 86
= 1886 1527
imp 3002 86
imp 1885 3003
imp 3004 86
imp 3005 605
imp 3001 3006
all 3007
all 3008
all 3009
= 587 1558
imp 3011 86
imp 585 3012
imp 3013 86
= 596 1558
imp 3015 86
imp 595 3016
imp 3017 86
imp 3018 605
imp 3014 3019
all 3020
all 3021
all 3022
all 3023
spec 612 425 906
spec 3024 129 3025
spec 3010 114 3026
spec 2992 5 3027
spec 2972 17 3028
spec 2951 1 3029
mp 2933 3030 906
mp 2909 3031 906
mp 2923 906 906
intro 3033
intro 3034
mp 2924 3032 3035
intro 3036
dne 3037
intro 3038
mp 2906 906 906
intro 3040
intro 3041
mp 2908 906 3042
intro 3043
dne 3044
mp 2906 3039 3045
intro 3046
mp 595 906 906
intro 3048
intro 3049
mp 2908 906 3050
intro 3051
dne 3052
mp 595 3047 3053
intro 3054
mp 2909 3055 906
mp 2923 906 3056
intro 3057
gen 3058
mp 2911 2922 3059
intro 3060
dne 3061
intro 3062
mp 530 906 906
intro 3064
intro 3065
mp 532 906 3066
intro 3067
dne 3068
mp 530 3063 3069
intro 3070
mp 527 906 906
intro 3072
intro 3073
mp 532 906 3074
intro 3075
dne 3076
mp 527 3071 3077
intro 3078
mp 533 3079 906
mp 37 906 3080
intro 3081
gen 3082
mp 535 2905 3083
intro 3084
dne 3085
mp 106 906 3086
intro 3087
mp 689 906 906
intro 3089
intro 3090
mp 700 906 3091
intro 3092
dne 3093
mp 301 3094 906
subst 2016 1 0 3095 2059
mp 523 906 906
intro 3097
intro 3098
mp 539 906 3099
intro 3100
dne 3101
mp 301 3102 906
subst 602 0 1 3096 3103
mp 106 906 3104
intro 3105
mp 746 3088 3106
intro 3107
dne 3108
intro 3109
intro 3110
gen 3111
gen 3112
gen 3113
gen 3114
mp 707 2885 3115
intro 3116
= 25 17
imp 3118 86
all 3119
imp 3120 86
= 115 114
imp 3122 86
all 3123
imp 3124 86
imp 3125 970
= 25 129
imp 3127 86
all 3128
imp 3129 86
imp 3130 682
all 3131
spec 685 5 906
spec 3132 5 3133
spec 3126 1 3134
spec 99 5 906
mp 3121 3135 3136
gen 3137
gen 3138
mp 688 3117 3139
intro 3140
= 25 264
imp 3142 86
all 3143
imp 3144 86
imp 3145 682
all 3146
all 3147
imp 685 3148
all 3149
= 25 0
imp 3151 86
all 3152
imp 3153 86
imp 3154 682
all 3155
all 3156
ind 685
imp 360 242
all 3159
imp 3160 86
imp 89 3161
imp 3162 86
imp 3163 86
imp 241 3164
imp 3165 86
spec 680 1 906
= 67 17
imp 3168 86
all 3169
imp 3170 86
imp 360 360
imp 241 3172
all 3173
imp 3174 86
imp 3171 3175
imp 3176 86
imp 3177 86
imp 421 3178
imp 3179 86
spec 236 5 906
mp 3154 3181 906
subst 327 5 0 3182 2370
spec 250 1 906
subst 3180 0 5 3183 3184
mp 3166 3167 3185
intro 3186
intro 3187
gen 3188
gen 3189
mp 3157 3158 3190
imp 301 2016
= 309 17
imp 3193 86
all 3194
imp 3195 86
imp 3196 86
imp 286 3197
imp 3198 86
imp 307 3199
imp 3200 86
imp 3192 3201
imp 3202 86
imp 3203 86
all 3204
spec 352 1 906
spec 351 5 3206
imp 669 86
all 3208
imp 3209 86
imp 516 86
all 3211
= 8 129
imp 3213 86
all 3214
imp 3215 86
= 25 425
imp 3217 86
all 3218
imp 3219 86
imp 3220 682
= 25 760
imp 3222 86
all 3223
imp 3224 86
imp 3225 682
all 3226
spec 3227 1 906
spec 3221 17 3228
= 7 559
imp 3230 86
all 3231
imp 3232 86
spec 355 1 906
spec 354 114 3234
= 115 559
imp 3236 86
all 3237
imp 3238 86
= 130 5
imp 3240 86
all 3241
imp 3242 86
imp 3243 188
imp 649 3244
= 581 17
imp 3246 86
all 3247
imp 3248 86
= 581 5
imp 3250 86
all 3251
imp 3252 86
imp 110 3253
imp 3249 3254
all 3255
spec 127 195 906
spec 3256 17 3257
spec 3245 264 3258
mp 3200 906 906
intro 3260
intro 3261
mp 3202 906 3262
intro 3263
dne 3264
mp 307 3265 2904
mp 286 906 906
intro 3267
intro 3268
mp 3198 3266 3269
intro 3270
dne 3271
mp 286 3259 3272
mp 3239 3273 906
mp 3233 3235 3274
mp 3216 3229 3275
imp 764 500
all 3277
imp 3278 86
imp 364 3279
imp 3280 86
imp 3281 86
imp 499 3282
imp 3283 86
imp 3284 86
all 3285
imp 3286 86
spec 3285 1 906
= 17 114
imp 1202 3289
+ 428 114
= 3291 129
imp 3292 86
all 3293
imp 3294 86
imp 3295 86
imp 585 3296
imp 3297 86
imp 1207 3298
imp 3299 86
imp 3290 3300
imp 3301 86
imp 764 241
imp 364 3303
all 3304
imp 3305 86
imp 499 3306
imp 3307 86
imp 3308 86
imp 360 3309
imp 3310 86
imp 3311 3284
imp 3302 3312
= 5 129
imp 1226 3314
= 171 760
imp 3316 86
all 3317
imp 3318 86
+ 890 17
= 3320 425
imp 3321 86
all 3322
imp 3323 86
imp 3324 86
imp 3319 3325
imp 3326 86
imp 1231 3327
imp 3328 86
imp 3315 3329
imp 3330 86
imp 1022 241
imp 360 3332
all 3333
imp 3334 86
imp 764 3335
imp 3336 86
imp 3337 86
imp 241 3338
imp 3339 86
imp 1022 3303
all 3341
imp 3342 86
imp 499 3343
imp 3344 86
imp 3345 86
imp 764 3346
imp 3347 86
imp 3340 3348
imp 3331 3349
all 3350
imp 1848 640
= 171 1018
imp 3353 86
all 3354
imp 3355 86
+ 1044 17
= 3357 114
imp 3358 86
all 3359
imp 3360 86
imp 3361 86
imp 3356 3362
imp 3363 86
imp 1853 3364
imp 3365 86
imp 3352 3366
imp 3367 86
imp 1069 241
imp 360 3369
all 3370
imp 3371 86
imp 1022 3372
imp 3373 86
imp 3374 86
imp 241 3375
imp 3376 86
imp 1069 374
all 3378
imp 3379 86
imp 360 3380
imp 3381 86
imp 3382 86
imp 1022 3383
imp 3384 86
imp 3377 3385
imp 3368 3386
all 3387
all 3388
spec 674 114 906
spec 3389 17 3390
spec 3351 5 3391
spec 3313 1 3392
mp 661 3393 906
mp 516 3394 906
mp 669 3288 3395
intro 3396
mp 3287 906 3397
intro 3398
gen 3399
mp 3212 3276 3400
intro 3401
dne 3402
mp 3210 906 3403
intro 3404
gen 3405
mp 3205 3207 3406
intro 3407
dne 3408
mp 682 906 3409
intro 3410
subst 3180 0 5 2371 3184
mp 3166 3167 3412
intro 3413
mp 682 906 3414
intro 3415
mp 1131 3411 3416
intro 3417
dne 3418
intro 3419
gen 3420
gen 3421
intro 3422
gen 3423
mp 3150 3191 3424
mp 686 3141 3425
intro 3426
imp 499 3303
all 3428
imp 3429 86
imp 499 3430
imp 3431 86
imp 3432 86
imp 364 3433
imp 3434 86
imp 3435 3284
imp 764 365
all 3437
imp 3438 86
imp 241 3439
imp 3440 86
imp 3441 86
imp 499 3442
imp 3443 86
imp 360 3303
all 3445
imp 3446 86
imp 499 3447
imp 3448 86
imp 3449 86
imp 241 3450
imp 3451 86
imp 3444 3452
all 3453
spec 385 17 906
spec 3454 114 3455
spec 3436 1 3456
+ 129 428
= 437 3458
imp 3459 86
all 3460
imp 3461 86
imp 3462 86
all 3463
imp 3464 86
+ 129 1236
+ 425 890
= 3466 3467
imp 3468 86
all 3469
imp 3470 86
imp 3471 86
all 3472
imp 3473 86
imp 3311 3435
imp 3474 3475
+ 425 1263
+ 114 1044
= 3477 3478
imp 3479 86
all 3480
imp 3481 86
imp 3482 86
all 3483
imp 3484 86
imp 499 3332
all 3486
imp 3487 86
imp 764 3488
imp 3489 86
imp 3490 86
imp 364 3491
imp 3492 86
imp 3493 3340
imp 3485 3494
all 3495
+ 129 1793
+ 114 1090
= 3497 3498
imp 3499 86
all 3500
imp 3501 86
imp 3502 86
all 3503
imp 3504 86
imp 364 3369
all 3506
imp 3507 86
imp 1022 3508
imp 3509 86
imp 3510 86
imp 360 3511
imp 3512 86
imp 3513 3377
imp 3505 3514
all 3515
all 3516
spec 521 114 906
spec 3517 5 3518
spec 3496 17 3519
spec 3476 1 3520
imp 1202 302
+ 428 5
= 3523 129
imp 3524 86
all 3525
imp 3526 86
imp 3527 86
imp 595 3528
imp 3529 86
imp 1207 3530
imp 3531 86
imp 3522 3532
imp 3533 86
+ 17 1236
= 3535 3467
imp 3536 86
all 3537
imp 3538 86
imp 3539 86
all 3540
imp 3541 86
imp 3534 3542
imp 326 2851
= 337 425
imp 3545 86
all 3546
imp 3547 86
imp 3548 86
imp 336 3549
imp 3550 86
imp 332 3551
imp 3552 86
imp 3544 3553
imp 3554 86
+ 760 308
= 409 3556
imp 3557 86
all 3558
imp 3559 86
imp 3560 86
all 3561
imp 3562 86
imp 3555 3563
all 3564
spec 637 17 906
spec 3565 114 3566
spec 3543 5 3567
mp 661 3568 906
mp 3465 3521 3569
mp 516 3570 906
mp 508 3457 3571
intro 3572
intro 3573
gen 3574
gen 3575
gen 3576
gen 3577
mp 675 3427 3578
intro 3579
imp 701 86
all 3581
imp 2796 86
all 3583
imp 3584 86
imp 332 3585
imp 3586 86
imp 546 3587
imp 3588 86
imp 3589 86
all 3590
imp 3591 86
spec 554 17 906
spec 3592 5 3593
+ 425 461
= 460 3595
imp 3596 86
all 3597
imp 3598 86
imp 3599 86
all 3600
imp 3601 86
spec 3600 1 906
+ 5 67
* 17 0
+ 114 3605
= 3604 3606
spec 629 0 906
= 409 1
+ 150 17
= 3610 1
* 114 0
+ 129 3612
= 1 3613
= 3613 1
+ 114 0
add0 114
law 3617
= 3613 130
mul0 17
law 3620
refl 3606
law 3622
subst 3619 3605 0 3621 3623
subst 3615 3616 114 3618 3624
subst 3614 3606 114 3625 3623
= 5 114
imp 301 3627
= 171 114
imp 3629 86
all 3630
imp 3631 86
+ 308 17
= 3633 129
imp 3634 86
all 3635
imp 3636 86
imp 3637 86
imp 3632 3638
imp 3639 86
imp 307 3640
imp 3641 86
imp 3628 3642
imp 3643 86
imp 2915 86
imp 639 2851
+ 461 5
= 3647 425
imp 3648 86
all 3649
imp 3650 86
imp 3651 86
imp 527 3652
imp 3653 86
imp 645 3654
imp 3655 86
imp 3646 3656
imp 3657 86
imp 3658 691
imp 3645 3659
= 2778 760
imp 3661 86
imp 1211 3662
imp 3663 86
imp 3664 86
all 3665
imp 3666 86
imp 1207 3667
imp 3668 86
imp 2777 3669
imp 3670 86
= 1 425
imp 1202 3672
= 3523 760
imp 3674 86
all 3675
imp 3676 86
imp 3677 86
imp 595 3678
imp 3679 86
imp 1207 3680
imp 3681 86
imp 3673 3682
imp 3683 86
imp 3684 597
imp 3671 3685
all 3686
= 529 1018
imp 3688 86
imp 527 3689
imp 3690 86
imp 3691 86
all 3692
imp 3693 86
imp 307 3694
imp 3695 86
imp 523 3696
imp 3697 86
= 1 760
imp 301 3699
= 309 1018
imp 3701 86
all 3702
imp 3703 86
imp 3704 86
imp 286 3705
imp 3706 86
imp 307 3707
imp 3708 86
imp 3700 3709
imp 3710 86
= 287 760
imp 3711 3712
imp 3698 3713
all 3714
all 3715
spec 625 114 906
spec 3716 17 3717
spec 3687 1 3718
spec 3660 5 3719
mp 701 3720 906
mp 3644 3721 906
subst 3611 114 3606 3626 3722
+ 1817 5
= 1 3610
= 3610 42
refl 337
law 3727
subst 3726 67 1817 2531 3728
subst 3725 337 3724 3729 3728
+ 5 1817
= 25 42
spec 15 5 906
spec 3732 1817 3733
= 409 25
refl 3604
law 3736
subst 3735 67 1817 2531 3737
subst 3609 3731 3724 3734 3738
subst 3609 3724 337 3730 3739
subst 3609 337 3606 3723 3740
mp 3607 3608 3741
intro 3742
mp 631 3603 3743
intro 3744
mp 3602 906 3745
intro 3746
gen 3747
mp 3582 3594 3748
intro 3749
dne 3750
intro 3751
gen 3752
gen 3753
gen 3754
mp 638 3580 3755
intro 3756
= 1181 425
imp 3758 86
imp 595 3759
imp 3760 86
imp 3761 86
all 3762
imp 3763 86
imp 645 3764
imp 3765 86
imp 1180 3766
imp 3767 86
imp 3658 533
imp 3768 3769
imp 645 3770
imp 3684 600
imp 3671 3772
imp 1207 3773
all 3774
imp 3712 86
imp 286 3776
imp 3777 86
imp 3711 3778
imp 3698 3779
imp 307 3780
all 3781
all 3782
spec 619 114 906
spec 3783 17 3784
spec 3775 5 3785
spec 3771 1 3786
mp 307 3787 2904
mp 540 3788 906
mp 320 3789 906
mp 288 906 906
intro 3791
intro 3792
mp 290 3790 3793
intro 3794
dne 3795
mp 288 906 3796
intro 3797
+ 528 5
= 3799 1
mp 303 906 906
intro 3801
intro 3802
mp 319 906 3803
intro 3804
dne 3805
mp 301 3806 906
spec 3 1 906
= 3799 13
= 528 1
= 528 1817
refl 66
law 3812
subst 3811 17 0 906 3813
subst 3810 807 0 2862 3814
refl 287
law 3816
subst 3809 66 0 3815 3817
subst 3800 2 1 3808 3818
subst 3800 1 114 3807 3819
mp 288 906 3820
intro 3821
mp 746 3798 3822
intro 3823
dne 3824
intro 3825
intro 3826
gen 3827
gen 3828
gen 3829
gen 3830
mp 626 3757 3831
intro 3832
mp 307 2891 906
= 3799 129
imp 3835 86
imp 649 3836
imp 3837 86
= 650 425
imp 3839 86
all 3840
imp 3841 86
imp 3842 86
imp 649 3843
imp 3844 86
imp 585 3840
imp 3846 86
+ 976 1
= 3848 760
imp 3849 86
imp 1211 3850
imp 3851 86
imp 640 86
imp 2966 3853
= 1212 760
imp 3855 86
imp 1211 3856
imp 3857 86
= 129 5
imp 3859 603
imp 3860 86
imp 3858 3861
imp 2942 3862
spec 2972 1 3028
spec 3863 17 3864
mp 2933 3865 906
mp 3847 3866 906
mp 640 906 906
intro 3868
intro 3869
mp 3854 3867 3870
intro 3871
dne 3872
subst 3852 5 17 3873 906
intro 3874
mp 585 906 906
mp 3839 3876 906
intro 3877
mp 3847 3875 3878
mp 591 906 3879
intro 3880
gen 3881
mp 3841 906 3882
intro 3883
dne 3884
intro 3885
mp 3842 906 906
intro 3887
intro 3888
mp 3844 906 3889
intro 3890
dne 3891
mp 3842 3886 3892
intro 3893
mp 649 906 906
intro 3895
intro 3896
mp 3844 906 3897
intro 3898
dne 3899
mp 649 3894 3900
intro 3901
imp 639 3314
imp 645 3845
imp 3904 86
imp 3903 3905
mp 3904 906 906
intro 3907
intro 3908
mp 3906 906 3909
intro 3910
dne 3911
mp 645 3912 906
mp 3845 3902 3913
intro 3914
mp 530 3915 3069
intro 3916
mp 527 3917 3077
intro 3918
mp 533 3919 906
mp 3838 906 3920
intro 3921
gen 3922
mp 535 3834 3923
intro 3924
dne 3925
intro 3926
intro 3927
intro 3928
gen 3929
gen 3930
gen 3931
gen 3932
mp 620 3833 3933
intro 3934
spec 257 129 906
= 252 264
imp 3937 86
all 3938
imp 3939 86
= 252 559
imp 3941 86
all 3942
imp 3943 86
= 560 5
imp 3945 86
all 3946
imp 3947 86
imp 3948 256
imp 3944 3949
imp 110 256
imp 332 3951
all 3952
spec 127 51 906
spec 3953 170 3954
spec 3950 129 3955
imp 104 262
spec 177 0 906
spec 3957 17 3958
mp 2897 3959 2899
mp 3940 3956 3960
intro 3876
intro 3962
mp 590 906 3963
intro 3964
dne 3965
mp 585 3961 3966
mp 1207 3936 3967
= 129 17
imp 601 86
imp 3969 3970
imp 3971 86
= 560 6
imp 3973 86
all 3974
imp 3975 86
* 195 129
+ 3977 114
= 3978 760
imp 3979 86
imp 3976 3980
imp 3981 86
* 195 17
+ 3983 5
= 3984 760
imp 3985 86
imp 175 3986
imp 3987 86
= 115 425
imp 3989 86
all 3990
imp 3991 86
+ 425 1
= 3993 114
imp 3994 86
all 3995
imp 3996 86
+ 760 1
= 3998 5
imp 3999 86
all 4000
imp 4001 86
= 8 760
imp 4003 86
all 4004
imp 4005 86
= 425 1
imp 4006 4007
imp 4002 4008
spec 216 129 906
spec 4009 17 4010
= 581 170
imp 4012 86
all 4013
imp 4014 86
* 6 114
+ 4016 17
= 4017 1018
+ 55 129
= 4019 1018
imp 4020 3216
imp 4018 4021
imp 4015 4022
= 560 264
imp 4024 86
all 4025
imp 4026 86
* 170 5
+ 4028 114
= 4029 1065
* 170 1
+ 4031 425
= 4032 1065
imp 4033 206
imp 4030 4034
imp 4027 4035
all 4036
+ 561 1
= 4038 559
imp 4039 86
all 4040
imp 4041 86
* 264 5
+ 4043 129
= 4044 1527
+ 269 17
= 4046 1527
imp 4047 206
imp 4045 4048
imp 4042 4049
all 4050
all 4051
= 567 1558
= 570 1558
imp 4054 206
imp 4053 4055
imp 565 4056
all 4057
all 4058
all 4059
= 567 1586
= 570 1586
imp 4062 206
imp 4061 4063
imp 565 4064
all 4065
all 4066
all 4067
all 4068
spec 579 760 906
spec 4069 1 4070
spec 4060 5 4071
spec 4052 114 4072
spec 4037 17 4073
spec 4023 129 4074
mp 175 4075 906
mp 3985 4076 906
mp 3979 4077 906
mp 3997 4011 4078
= 4038 170
imp 4080 86
all 4081
imp 4082 86
* 6 425
+ 4084 129
= 4085 1018
+ 55 17
= 4087 1018
imp 4088 4006
imp 4086 4089
imp 4083 4090
s 760
+ 4092 1
= 4093 264
imp 4094 86
all 4095
imp 4096 86
+ 4028 425
= 4098 1065
+ 4031 114
= 4100 1065
imp 4101 206
imp 4099 4102
imp 4097 4103
all 4104
s 1018
+ 4106 1
= 4107 559
imp 4108 86
all 4109
imp 4110 86
+ 4043 760
= 4112 1527
imp 4113 4048
imp 4111 4114
all 4115
all 4116
spec 4060 114 4071
spec 4117 5 4118
spec 4105 129 4119
spec 4091 17 4120
mp 3976 4121 906
mp 3979 4122 906
mp 3985 4123 906
mp 3992 4079 4124
mp 3969 906 4125
+ 3977 5
= 3978 4127
+ 1 129
= 4129 42
imp 4130 3969
+ 1 425
= 4132 13
imp 4133 2965
all 4134
spec 46 114 906
spec 4135 5 4136
spec 4131 3977 4137
= 4085 1
= 1018 1
= 4017 4087
refl 129
law 4142
subst 3672 129 17 4125 4143
refl 3984
law 4145
subst 4141 17 129 4144 4146
= 1 4017
subst 4148 3984 760 906 4146
subst 4140 3984 4127 4147 4149
subst 4139 760 4127 4150 906
mp 4128 4138 4151
mp 601 4126 4152
intro 4153
intro 4154
mp 3985 906 906
intro 4156
intro 4157
mp 3987 906 4158
intro 4159
dne 4160
mp 3985 4155 4161
intro 4162
mp 175 906 906
intro 4164
intro 4165
mp 3987 906 4166
intro 4167
dne 4168
mp 175 4163 4169
intro 4170
+ 2367 17
= 4172 1018
imp 4173 86
imp 3253 4174
imp 4175 86
subst 4176 425 195 906 906
mp 3988 4171 4177
intro 4178
mp 3979 906 906
intro 4180
intro 4181
mp 3981 906 4182
intro 4183
dne 4184
mp 3979 4179 4185
intro 4186
mp 3976 906 906
intro 4188
intro 4189
mp 3981 906 4190
intro 4191
dne 4192
mp 3976 4187 4193
intro 4194
= 4038 5
imp 4196 86
all 4197
imp 4198 86
+ 1418 129
= 4200 1018
imp 4201 86
imp 4199 4202
imp 4203 86
subst 4204 425 195 906 906
mp 3982 4195 4205
mp 3972 906 4206
intro 4207
gen 4208
mp 1631 3968 4209
intro 4210
dne 4211
intro 4212
intro 4213
gen 4214
gen 4215
gen 4216
gen 4217
gen 4218
gen 4219
mp 613 3935 4220
intro 4221
* 561 17
+ 4223 129
s 4224
+ 4225 1
= 4226 4224
imp 4227 86
all 4228
imp 4229 86
spec 183 567 906
* 561 5
+ 4232 114
+ 4233 1
= 4234 4224
imp 4235 86
all 4236
imp 4237 86
= 4226 4233
imp 4239 86
all 4240
imp 4241 86
* 4092 114
+ 4243 425
s 4244
+ 4245 1
* 4092 17
+ 4247 129
= 4246 4248
imp 4249 86
all 4250
imp 4251 86
+ 4248 1
= 4253 5
imp 4254 86
all 4255
imp 4256 86
= 4246 5
imp 4258 86
all 4259
imp 4260 86
imp 4257 4261
imp 4252 4262
* 4106 129
+ 4264 760
s 4265
+ 4266 1
= 4267 17
imp 4268 86
all 4269
imp 4270 86
= 4267 5
imp 4272 86
all 4273
imp 4274 86
imp 110 4275
imp 4271 4276
all 4277
s 567
spec 127 4279 906
spec 4278 570 4280
spec 4263 567 4281
+ 4223 561
+ 4283 1
= 4284 4233
imp 4285 86
all 4286
imp 4287 86
= 4226 4283
imp 4289 86
all 4290
imp 4291 86
+ 4243 4092
= 4246 4293
imp 4294 86
all 4295
imp 4296 86
+ 4293 1
= 4298 5
imp 4299 86
all 4300
imp 4301 86
imp 4302 4261
imp 4297 4303
+ 566 559
spec 4278 4305 4280
spec 4304 570 4306
+ 4223 559
+ 4308 1
= 4309 4283
imp 4310 86
all 4311
imp 4312 86
= 4226 4308
imp 4314 86
all 4315
imp 4316 86
+ 4243 561
= 4246 4318
imp 4319 86
all 4320
imp 4321 86
+ 4318 1
= 4323 5
imp 4324 86
all 4325
imp 4326 86
imp 4327 4261
imp 4322 4328
+ 566 264
spec 4278 4330 4280
spec 4329 4305 4331
= 4279 4330
= 4225 1
imp 4334 4261
spec 112 4279 906
spec 4335 4330 4336
= 1 4308
addS 566 114
law 4339
refl 4330
law 4341
subst 4338 4330 4279 4340 4342
mp 4333 4337 4343
mp 4317 4332 4344
+ 4223 1
= 4346 4223
imp 4347 86
all 4348
imp 4349 86
+ 4243 1
= 4351 4243
imp 4352 86
all 4353
imp 4354 86
+ 4243 5
= 4323 4356
imp 4357 86
all 4358
imp 4359 86
imp 4199 4360
imp 4355 4361
+ 4264 1
= 4363 4264
imp 4364 86
all 4365
imp 4366 86
+ 4264 17
+ 4368 1
+ 4264 5
= 4369 4370
imp 4371 86
all 4372
imp 4373 86
imp 110 4374
imp 4367 4375
all 4376
s 1065
* 4378 425
+ 4379 1
= 4380 114
imp 4381 86
all 4382
imp 4383 86
+ 4379 17
+ 4385 1
= 4386 137
imp 4387 86
all 4388
imp 4389 86
imp 110 4390
imp 4384 4391
all 4392
all 4393
spec 146 566 906
spec 4394 566 4395
spec 4377 264 4396
spec 4362 559 4397
spec 99 566 906
mp 4350 4398 4399
mp 565 4400 906
mp 4313 4345 4401
mp 4292 4307 4402
+ 4232 1
= 4404 4233
imp 4405 86
all 4406
imp 4407 86
= 4284 4232
imp 4409 86
all 4410
imp 4411 86
= 4298 4247
imp 4413 86
all 4414
imp 4415 86
+ 4247 1
= 4417 5
imp 4418 86
all 4419
imp 4420 86
imp 4421 4302
imp 4416 4422
+ 4264 4106
+ 4424 1
= 4425 17
imp 4426 86
all 4427
imp 4428 86
= 4425 5
imp 4430 86
all 4431
imp 4432 86
imp 110 4433
imp 4429 4434
all 4435
spec 127 4305 906
spec 4436 569 4437
spec 4423 570 4438
* 561 170
+ 4440 1
= 4441 4232
imp 4442 86
all 4443
imp 4444 86
= 4284 4440
imp 4446 86
all 4447
imp 4448 86
* 4092 264
= 4298 4450
imp 4451 86
all 4452
imp 4453 86
+ 4450 1
= 4455 5
imp 4456 86
all 4457
imp 4458 86
imp 4459 4302
imp 4454 4460
* 559 6
spec 4436 4462 4437
spec 4461 569 4463
= 4305 4462
= 4283 1
imp 4466 4302
spec 112 4305 906
spec 4467 4462 4468
= 1 4440
mulS 559 5
law 4471
refl 4462
law 4473
subst 4470 4462 4305 4472 4474
mp 4465 4469 4475
mp 4449 4464 4476
= 4038 561
imp 4478 86
all 4479
imp 4480 86
= 4093 4092
imp 4482 86
all 4483
imp 4484 86
* 4092 5
= 4455 4486
imp 4487 86
all 4488
imp 4489 86
imp 3253 4490
imp 4485 4491
= 4107 4106
imp 4493 86
all 4494
imp 4495 86
* 4106 17
+ 4497 1
* 4106 5
= 4498 4499
imp 4500 86
all 4501
imp 4502 86
imp 110 4503
imp 4496 4504
all 4505
+ 4378 1
= 4507 114
imp 4508 86
all 4509
imp 4510 86
* 4378 17
+ 4512 1
= 4513 150
imp 4514 86
all 4515
imp 4516 86
imp 110 4517
imp 4511 4518
all 4519
all 4520
spec 159 559 906
spec 4521 559 4522
spec 4506 6 4523
spec 4492 1 4524
spec 99 559 906
mp 4481 4525 4526
mp 188 4527 906
mp 4445 4477 4528
mp 4412 4439 4529
= 570 570
spec 4406 17 906
refl 570
law 4533
mp 4531 4532 4534
intro 4535
mp 4408 4530 4536
mp 4288 4403 4537
mp 4242 4282 4538
= 570 567
= 4233 1
imp 4541 4257
spec 112 570 906
spec 4542 567 4543
= 1 4224
refl 567
law 4546
subst 4545 567 425 906 4547
subst 4541 425 567 4548 906
mp 4540 4544 4549
mp 4238 4539 4550
mp 4230 4231 4551
intro 4552
imp 206 86
spec 557 1 906
spec 556 5 4555
mp 4554 4556 906
mp 188 4553 4557
intro 4558
dne 4559
intro 4560
intro 4561
intro 4562
gen 4563
gen 4564
gen 4565
gen 4566
gen 4567
gen 4568
mp 580 4222 4569
intro 4570
imp 2016 86
spec 212 1 906
spec 211 5 4573
imp 123 86
= 8 114
imp 4576 86
all 4577
imp 4578 86
imp 4575 4579
spec 208 5 906
spec 4580 1 4581
mp 202 4582 906
mp 206 4574 4583
imp 602 123
spec 112 5 906
spec 4585 1 4586
subst 2016 1 5 906 2059
mp 106 4587 4588
mp 110 906 4589
intro 4590
mp 4572 4584 4591
intro 4592
gen 4593
gen 4594
mp 558 4571 4595
intro 4596
= 287 129
imp 4598 86
imp 286 4599
imp 4600 86
imp 4601 86
all 4602
imp 4603 86
imp 4604 86
all 4605
imp 4606 86
imp 256 4607
spec 299 5 906
spec 4608 1 4609
spec 2813 1 2814
spec 104 1 906
mp 104 4611 4612
subst 193 0 1 906 2126
mp 193 906 4614
intro 4615
mp 2811 4613 4616
mp 256 4610 4617
imp 3582 86
imp 600 86
all 4620
imp 4621 86
imp 645 4622
imp 4623 86
imp 2664 4624
imp 4625 86
imp 4626 86
all 4627
imp 4628 86
spec 4627 5 906
imp 533 3768
imp 600 3671
all 4632
imp 3778 3698
all 4634
all 4635
spec 544 114 906
spec 4636 17 4637
spec 4633 5 4638
spec 4631 1 4639
mp 291 4640 906
mp 540 4630 4641
intro 4642
mp 4629 906 4643
intro 4644
gen 4645
mp 293 906 4646
intro 4647
dne 4648
mp 4619 906 4649
intro 4650
gen 4651
mp 296 4618 4652
intro 4653
dne 4654
mp 553 906 4655
intro 4656
imp 193 797
* 5 0
+ 4659 1
= 4660 17
imp 4661 86
imp 336 4662
imp 4663 86
imp 4664 86
all 4665
imp 4666 86
imp 256 4667
imp 4668 86
imp 4658 4669
imp 4670 86
spec 551 0 906
intro 2126
mp 4658 906 4673
imp 256 2811
spec 191 0 906
spec 4675 1 4676
mp 256 4677 906
subst 2016 1 0 906 2059
mp 2810 4678 4679
intro 4680
dne 4681
intro 4682
mp 4668 4674 4683
intro 4684
mp 4671 4672 4685
intro 4686
mp 553 906 4687
intro 4688
mp 194 4657 4689
intro 4690
dne 4691
gen 4692
gen 4693
mp 555 4597 4694
intro 4695
spec 4675 17 4676
= 252 170
imp 4698 86
all 4699
imp 4700 86
imp 188 256
imp 4701 4702
spec 3953 195 3954
spec 4703 17 4704
spec 3957 1 3958
mp 104 4706 4612
mp 262 4705 4707
mp 290 906 3269
intro 4709
dne 4710
mp 286 4708 4711
mp 307 4697 4712
refl 17
law 4714
subst 302 17 0 906 4715
mp 2892 4713 4716
intro 4717
dne 4718
intro 4719
mp 523 906 4720
spec 534 1 906
mp 291 4722 906
intro 4723
intro 4724
mp 537 4721 4725
intro 4726
intro 4727
gen 4728
gen 4729
gen 4730
gen 4731
mp 545 4696 4732
intro 4733
+ 114 66
+ 0 67
= 4735 4736
imp 4737 86
all 4738
imp 4739 86
imp 4740 86
all 4741
imp 4742 86
spec 423 1 906
spec 422 5 4744
+ 129 66
= 4746 4736
imp 4747 86
all 4748
imp 4749 86
imp 4750 86
all 4751
imp 4752 86
+ 129 67
= 4735 4754
imp 4755 86
all 4756
imp 4757 86
imp 4758 86
all 4759
imp 4760 86
+ 129 150
+ 425 308
= 4762 4763
imp 4764 86
all 4765
imp 4766 86
imp 4767 86
all 4768
imp 4769 86
+ 425 150
+ 17 308
= 4771 4772
imp 4773 86
all 4774
imp 4775 86
imp 4776 86
all 4777
imp 4778 86
= 4762 4772
imp 4780 86
all 4781
imp 4782 86
imp 4783 86
all 4784
imp 4785 86
imp 4779 4786
imp 4770 4787
+ 425 459
= 4789 471
imp 4790 86
all 4791
imp 4792 86
imp 4793 86
all 4794
imp 4795 86
= 4789 462
imp 4797 86
all 4798
imp 4799 86
imp 4800 86
all 4801
imp 4802 86
imp 469 4803
imp 4796 4804
all 4805
spec 457 1 906
spec 456 5 4807
spec 4806 17 4808
spec 4788 0 4809
+ 114 67
= 4746 4811
imp 4812 86
all 4813
imp 4814 86
imp 4815 86
all 4816
imp 4817 86
= 409 4763
imp 4819 86
all 4820
imp 4821 86
imp 4822 86
all 4823
imp 4824 86
imp 4779 4825
spec 481 1 906
spec 480 17 4827
spec 4826 5 4828
+ 425 1236
+ 17 890
= 4830 4831
imp 4832 86
all 4833
imp 4834 86
imp 4835 86
all 4836
imp 4837 86
imp 4838 4779
imp 1017 4839
= 308 760
imp 4841 86
all 4842
imp 4843 86
+ 114 1263
+ 17 1044
= 4845 4846
imp 4847 86
all 4848
imp 4849 86
imp 4850 86
all 4851
imp 4852 86
imp 4853 469
imp 4844 4854
all 4855
spec 491 1 906
spec 490 114 4857
spec 4856 17 4858
spec 4840 5 4859
mp 505 906 906
intro 4861
intro 4862
mp 507 906 4863
intro 4864
dne 4865
mp 364 906 906
intro 4867
intro 4868
mp 504 4866 4869
intro 4870
dne 4871
mp 364 4860 4872
mp 436 4873 906
mp 4818 4829 4874
mp 4761 4810 4875
spec 494 1 906
spec 493 17 4877
mp 360 906 906
intro 4879
intro 4880
mp 507 906 4881
intro 4882
dne 4883
mp 360 4878 4884
mp 4753 4876 4885
mp 4743 4745 4886
mp 241 906 4887
mp 364 906 4872
imp 499 1023
all 4890
imp 4891 86
imp 1017 4892
imp 4893 86
imp 4894 86
imp 826 4895
mp 4894 906 906
intro 4897
intro 4898
mp 4896 906 4899
intro 4900
dne 4901
mp 4891 906 906
intro 4903
intro 4904
mp 4893 4902 4905
intro 4906
dne 4907
spec 4890 1 4908
+ 425 66
= 4910 4736
imp 4911 86
all 4912
imp 4913 86
imp 4914 86
all 4915
imp 4916 86
spec 422 114 4744
= 4910 4754
imp 4919 86
all 4920
imp 4921 86
imp 4922 86
all 4923
imp 4924 86
+ 760 150
= 4926 4763
imp 4927 86
all 4928
imp 4929 86
imp 4930 86
all 4931
imp 4932 86
= 4926 4772
imp 4934 86
all 4935
imp 4936 86
imp 4937 86
all 4938
imp 4939 86
imp 4779 4940
imp 4933 4941
+ 1018 459
= 4943 471
imp 4944 86
all 4945
imp 4946 86
imp 4947 86
all 4948
imp 4949 86
= 4943 462
imp 4951 86
all 4952
imp 4953 86
imp 4954 86
all 4955
imp 4956 86
imp 469 4957
imp 4950 4958
all 4959
spec 456 114 4807
spec 4960 17 4961
spec 4942 0 4962
+ 425 67
= 4746 4964
imp 4965 86
all 4966
imp 4967 86
imp 4968 86
all 4969
imp 4970 86
spec 4826 114 4828
= 3477 4846
imp 4973 86
all 4974
imp 4975 86
imp 4976 86
all 4977
imp 4978 86
imp 4979 4779
imp 1013 4980
= 308 1018
imp 4982 86
all 4983
imp 4984 86
+ 114 1793
+ 17 1090
= 4986 4987
imp 4988 86
all 4989
imp 4990 86
imp 4991 86
all 4992
imp 4993 86
imp 4994 469
imp 4985 4995
all 4996
spec 490 129 4857
spec 4997 17 4998
spec 4981 114 4999
mp 499 5000 906
+ 129 890
= 4830 5002
imp 5003 86
all 5004
imp 5005 86
imp 5006 86
all 5007
imp 5008 86
+ 760 1263
= 5010 4846
imp 5011 86
all 5012
imp 5013 86
imp 5014 86
all 5015
imp 5016 86
+ 17 1263
+ 760 1044
= 5018 5019
imp 5020 86
all 5021
imp 5022 86
imp 5023 86
all 5024
imp 5025 86
imp 5017 5026
+ 17 1793
= 5028 3498
imp 5029 86
all 5030
imp 5031 86
imp 5032 86
all 5033
imp 5034 86
imp 4994 5035
all 5036
spec 481 129 906
spec 5037 114 5038
spec 5027 17 5039
mp 5009 5040 906
mp 3474 5001 5041
mp 4971 4972 5042
mp 4925 4963 5043
mp 360 4878 906
mp 4753 5044 5045
mp 4917 4918 5046
mp 364 4909 5047
mp 499 5048 906
intro 5049
intro 5050
gen 5051
mp 510 4889 5052
intro 5053
mp 513 4888 5054
intro 5055
intro 5056
intro 5057
gen 5058
gen 5059
gen 5060
gen 5061
mp 522 4734 5062
intro 5063
+ 0 461
= 460 5065
imp 5066 86
all 5067
imp 5068 86
imp 5069 86
all 5070
imp 5071 86
+ 17 3612
= 5073 410
imp 5074 86
all 5075
imp 5076 86
spec 5070 0 906
+ 5 3605
= 5079 4736
spec 5075 1 906
= 5073 1
= 150 1
+ 0 150
= 1 5084
= 5084 1
+ 0 1817
spec 3 1817 906
= 5084 2
refl 4736
law 5090
subst 5089 67 1817 2531 5091
subst 5086 5087 1817 5088 5092
subst 5085 4736 1817 5093 5091
subst 5083 1817 4736 5094 2531
= 1 150
refl 67
law 5097
subst 5096 67 5 906 5098
subst 602 67 4736 5095 5099
+ 5 0
add0 5
law 5102
= 5073 25
refl 5079
law 5105
subst 5104 3605 0 3621 5106
subst 5082 5101 5 5103 5107
subst 5082 5 4736 5100 5108
mp 5080 5081 5109
intro 5110
mp 5077 5078 5111
intro 5112
mp 5072 906 5113
intro 5114
gen 5115
mp 420 906 5116
intro 5117
dne 5118
intro 5119
gen 5120
gen 5121
mp 495 5064 5122
intro 5123
+ 114 890
= 3466 5125
imp 5126 86
all 5127
imp 5128 86
imp 5129 86
all 5130
imp 5131 86
+ 129 1044
= 3477 5133
imp 5134 86
all 5135
imp 5136 86
imp 5137 86
all 5138
imp 5139 86
+ 760 1793
+ 425 1090
= 5141 5142
imp 5143 86
all 5144
imp 5145 86
imp 5146 86
all 5147
imp 5148 86
* 1018 528
+ 425 5150
= 5151 5133
imp 5152 86
all 5153
imp 5154 86
spec 5147 66 906
* 760 66
+ 129 5157
+ 114 1347
= 5158 5159
spec 5153 67 906
= 5151 1
* 1153 5
+ 129 5163
* 1078 17
+ 425 5165
= 5166 1
+ 425 1153
= 5168 1
= 3466 1
+ 114 1167
* 1078 5
+ 129 5172
= 5173 1
* 1 1329
+ 5175 114
* 1018 150
+ 129 5177
= 1 5178
= 5178 1
+ 114 5175
= 130 4129
spec 15 114 906
spec 5182 5175 5183
= 5178 130
= 5177 1
* 760 1817
* 1018 1311
= 5188 1
* 1 1153
* 5 1078
= 5191 56
spec 1764 17 1765
refl 5190
law 5194
subst 5192 1153 1329 5193 5195
* 1320 17
* 1738 1
* 5 1044
= 5198 5199
spec 82 760 2513
spec 5200 17 5201
* 890 17
* 1263 114
= 5204 2367
spec 1764 1 1765
refl 5203
law 5207
subst 5205 890 1320 5206 5208
= 1 5204
spec 1797 1 1798
spec 1351 17 5211
subst 5210 5203 5187 5212 5208
subst 5189 5203 5197 5209 5213
subst 5189 5197 5190 5202 5214
subst 5189 5190 5175 5196 5215
= 5177 1044
refl 1347
law 5218
subst 5217 67 1817 2531 5219
subst 5186 5187 5175 5216 5220
refl 5159
law 5222
subst 5185 1347 5175 5221 5223
subst 5180 5181 5176 5184 5224
subst 5179 5159 5176 5225 5223
= 5173 130
= 5172 1
* 114 1018
* 5229 5
= 5230 1
* 17 1320
* 114 1738
= 5233 1
* 1817 760
spec 2542 760 2543
* 67 760
* 150 1018
= 5238 1748
refl 5237
law 5240
subst 5239 67 1817 2531 5241
= 1 5238
spec 1335 760 2551
subst 5243 5237 5232 5244 5241
subst 5234 5237 5235 5242 5245
subst 5234 5235 5175 5236 5246
* 114 1263
= 5248 308
refl 1331
law 5250
subst 5249 890 1320 5206 5251
* 5229 1
* 114 1044
= 5253 5254
spec 1694 760 1695
spec 5255 1 5256
subst 5231 1331 5232 5252 5257
subst 5231 5232 5175 5247 5258
= 5172 61
refl 1167
law 5261
subst 5260 1153 1329 5193 5262
subst 5228 1330 5175 5259 5263
refl 5171
law 5265
subst 5227 1167 5175 5264 5266
subst 5174 5181 5176 5184 5267
subst 5174 5176 5159 5226 5268
+ 129 61
= 3466 5270
= 1 1078
refl 1153
law 5273
subst 5272 1153 425 906 5274
refl 429
law 5276
subst 5271 425 1153 5275 5277
subst 5170 5171 5159 5269 5278
subst 5169 429 5159 5279 906
+ 425 1817
= 5166 5281
refl 5164
law 5283
subst 5282 1153 425 906 5284
subst 5167 427 5159 5280 5285
* 5 1329
+ 5287 129
= 1 5166
+ 129 5287
= 3993 4132
spec 15 129 906
spec 5291 5287 5292
= 5166 3993
= 5165 1
* 1329 5
* 5229 17
= 5297 1
* 17 1488
* 114 1507
= 5300 1
* 2043 760
= 2535 2556
spec 1336 17 1337
spec 5303 760 5304
* 66 760
* 528 1018
= 5307 1748
spec 2529 5 2530
refl 5306
law 5310
subst 5308 66 2043 5309 5311
= 1 5307
= 737 2492
spec 1694 5 1695
spec 5314 760 5315
subst 5313 5306 5299 5316 5311
subst 5301 5306 5302 5312 5317
subst 5301 5302 5287 5305 5318
* 17 1236
* 114 1654
= 5321 308
refl 5320
law 5323
subst 5322 1236 1488 1766 5324
spec 5255 5 5256
subst 5298 5320 5299 5325 5326
subst 5298 5299 5287 5319 5327
= 5165 1817
refl 5163
law 5330
subst 5329 1153 1329 5193 5331
subst 5295 5296 5287 5328 5332
subst 5294 5163 5287 5333 5284
subst 5167 5290 5288 5293 5334
subst 5289 5164 5288 5335 5284
= 5151 3993
= 5150 1
* 760 2043
* 1018 784
= 5340 1
* 5 1153
* 17 1078
= 5343 67
refl 5342
law 5345
subst 5344 1153 1329 5193 5346
* 1488 17
spec 1780 17 1781
* 1236 17
* 1654 114
= 5351 2367
refl 5350
law 5353
subst 5352 1236 1488 1766 5354
= 1 5351
spec 1792 17 1799
subst 5356 5350 5339 5357 5354
subst 5341 5350 5348 5355 5358
subst 5341 5348 5342 5349 5359
subst 5341 5342 5287 5347 5360
= 5150 1044
refl 5157
law 5363
subst 5362 66 2043 5309 5364
subst 5338 5339 5287 5361 5365
refl 5158
law 5367
subst 5337 5157 5287 5366 5368
subst 5162 5290 5288 5293 5369
subst 5162 5288 5164 5336 5370
subst 5162 5164 5159 5286 5371
mp 5160 5161 5372
intro 5373
mp 5155 5156 5374
intro 5375
mp 5149 906 5376
intro 5377
gen 5378
mp 432 906 5379
intro 5380
dne 5381
mp 5140 906 5382
intro 5383
gen 5384
mp 435 906 5385
intro 5386
dne 5387
mp 5132 906 5388
intro 5389
gen 5390
mp 485 906 5391
intro 5392
dne 5393
intro 5394
intro 5395
gen 5396
gen 5397
gen 5398
gen 5399
mp 492 5124 5400
intro 5401
spec 3472 1 906
= 462 460
spec 3460 5 906
+ 129 1397
= 1 5406
refl 460
law 5408
subst 5407 460 462 906 5409
mp 5404 5405 5410
intro 5411
mp 3462 5403 5412
intro 5413
mp 3474 906 5414
intro 5415
gen 5416
mp 465 906 5417
intro 5418
dne 5419
mp 3465 906 5420
intro 5421
gen 5422
mp 468 906 5423
intro 5424
dne 5425
intro 5426
gen 5427
gen 5428
gen 5429
mp 482 5402 5430
intro 5431
= 4830 5125
imp 5433 86
all 5434
imp 5435 86
imp 5436 86
all 5437
imp 5438 86
= 5010 5133
imp 5440 86
all 5441
imp 5442 86
imp 5443 86
all 5444
imp 5445 86
+ 1018 1793
= 5447 5142
imp 5448 86
all 5449
imp 5450 86
imp 5451 86
all 5452
imp 5453 86
+ 1065 1706
* 1527 1
+ 760 5456
= 5455 5457
imp 5458 86
all 5459
imp 5460 86
imp 5461 86
all 5462
imp 5463 86
* 1065 135
+ 1018 5465
= 5466 5142
imp 5467 86
all 5468
imp 5469 86
spec 5462 137 906
* 1018 137
+ 760 5472
* 1018 25
+ 129 5474
= 5473 5475
spec 5468 25 906
= 5466 1
+ 760 1078
+ 5479 1263
* 1065 129
+ 1018 5481
+ 5482 1746
= 5483 1
+ 425 1654
+ 5485 1263
+ 760 1662
+ 5487 1746
= 5488 1
+ 3477 1654
+ 760 1746
+ 5491 1662
= 5492 1
+ 5133 1654
+ 425 1793
+ 5495 1662
= 5496 1
+ 1507 129
+ 1748 5498
* 1065 137
+ 425 5500
= 1 5501
= 5501 1
+ 1748 1507
+ 129 5504
* 5 1065
+ 5506 1673
+ 425 5507
= 5508 1
+ 129 1507
+ 1748 5510
+ 425 1673
+ 5506 5512
+ 5506 1
= 5513 5514
spec 5291 1507 5292
refl 5511
law 5517
subst 5515 5510 5498 5516 5518
+ 425 5514
+ 5506 3993
= 5520 5521
+ 760 8
+ 5 3998
= 5523 5524
all 5525
spec 34 129 906
spec 5526 1748 5527
spec 5522 1507 5528
subst 5509 5511 5499 5519 5529
= 5501 3993
= 5500 1
* 1018 42
+ 5 114
* 1065 5534
= 5535 1
+ 1044 1654
+ 1793 1662
= 5538 1
+ 1748 1654
+ 5506 1662
= 5541 5514
refl 5540
law 5543
subst 5542 1654 1507 1699 5544
+ 1 1662
= 5538 5546
spec 1682 1 1683
refl 5537
law 5549
subst 5547 1044 1748 5548 5550
subst 5539 5540 5504 5545 5551
* 1065 8
+ 1793 1090
= 5553 5554
* 1527 8
+ 1706 5456
= 5556 5557
all 5558
spec 71 1018 906
spec 5559 1 5560
spec 5555 17 5561
subst 5536 5537 5504 5552 5562
= 5500 1090
+ 1 114
= 115 5565
spec 15 17 906
spec 5566 1 5567
refl 5474
law 5569
subst 5564 25 42 5568 5570
subst 5532 5533 5504 5563 5571
refl 5475
law 5573
subst 5531 5474 5504 5572 5574
subst 5503 5505 5499 5530 5575
subst 5502 5475 5499 5576 5574
+ 1748 129
+ 5578 1507
+ 5506 425
+ 5580 1673
= 5581 1
+ 5580 1
= 5583 5521
+ 1572 5
+ 5585 1
+ 1572 8
= 5586 5587
all 5588
spec 23 1748 906
spec 5589 129 5590
spec 5584 1507 5591
subst 5582 5511 5499 5519 5592
+ 5578 1654
+ 5580 1662
= 5595 5583
refl 5594
law 5597
subst 5596 1654 1507 1699 5598
= 5496 5546
= 5495 1
+ 129 1748
spec 5291 1748 5292
= 5495 3993
refl 5133
law 5605
subst 5604 1044 1748 5548 5606
subst 5601 5602 5578 5603 5607
refl 5494
law 5609
subst 5600 5133 5578 5608 5610
subst 5497 5594 5579 5599 5611
subst 5497 5579 5499 5593 5612
subst 5497 5499 5475 5577 5613
= 5492 5546
refl 5490
law 5616
subst 5615 3477 5133 906 5617
subst 5493 5494 5475 5614 5618
+ 1507 425
+ 1738 5620
= 1 5492
+ 1738 425
+ 5623 1507
+ 1541 760
+ 5625 1673
= 5626 1
+ 425 1507
+ 1738 5628
+ 760 1673
+ 1541 5630
+ 1541 1
= 5631 5632
+ 1 760
= 3998 5634
spec 15 425 906
spec 5635 1507 5636
refl 5629
law 5638
subst 5633 5628 5620 5637 5639
+ 5625 1
+ 1541 3998
= 5641 5642
* 114 1527
+ 5644 5
+ 5645 1
+ 5644 8
= 5646 5647
all 5648
spec 23 1738 906
spec 5649 425 5650
spec 5643 1507 5651
subst 5627 5629 5621 5640 5652
+ 5623 1654
+ 5625 1662
= 5655 5641
refl 5654
law 5657
subst 5656 1654 1507 1699 5658
= 5491 1
+ 425 1738
spec 5635 1738 5636
= 5491 3998
refl 3477
law 5664
subst 5663 1263 1738 1750 5665
subst 5660 5661 5623 5662 5666
subst 5615 3477 5623 5667 5617
subst 5493 5654 5624 5659 5668
subst 5493 5624 5621 5653 5669
subst 5622 5490 5621 5670 5617
+ 5620 1738
+ 1673 760
+ 5673 1541
= 5674 1
+ 1507 5623
+ 1673 5632
+ 1673 1
+ 1541 5678
= 5677 5679
* 129 1527
+ 5681 8
+ 5681 1
+ 5 5683
= 5682 5684
all 5685
spec 34 1507 906
spec 5686 1738 5687
spec 5680 425 5688
+ 1507 5661
+ 760 1541
+ 1673 5691
= 5692 5678
refl 5690
law 5694
subst 5693 5661 5623 5662 5695
+ 5673 1
+ 1673 3998
= 5697 5698
+ 5681 5
+ 5700 1
= 5701 5682
all 5702
spec 23 1507 906
spec 5703 425 5704
spec 5699 1738 5705
subst 5675 5690 5676 5696 5706
subst 5675 5676 5621 5689 5707
+ 5620 1263
+ 5673 1746
= 5710 5697
refl 5709
law 5712
subst 5711 1263 1738 1750 5713
+ 1 1746
= 5488 5715
= 5487 1
= 5487 3998
refl 5485
law 5719
subst 5718 1654 1507 1699 5720
subst 5717 5628 5620 5637 5721
refl 5486
law 5723
subst 5716 5485 5620 5722 5724
subst 5489 5709 5672 5714 5725
subst 5489 5672 5621 5708 5726
subst 5489 5621 5490 5671 5727
subst 5489 5490 5475 5619 5728
= 5483 5715
refl 5480
law 5731
subst 5730 5479 5485 906 5732
subst 5484 5486 5475 5729 5733
+ 5229 760
+ 1738 5735
= 1 5483
+ 5735 1738
* 129 1065
+ 5739 1018
+ 5740 1541
= 5741 1
+ 1738 760
+ 5229 5743
+ 5739 5632
+ 5739 1
+ 1541 5746
= 5745 5747
* 425 1527
+ 5749 8
+ 5749 1
+ 5 5751
= 5750 5752
all 5753
spec 34 5229 906
spec 5754 1738 5755
spec 5748 760 5756
+ 760 1738
+ 5229 5758
+ 1018 1541
+ 5739 5760
= 5761 5746
+ 1018 1
+ 1 1018
= 5763 5764
spec 15 760 906
spec 5765 1738 5766
refl 5759
law 5768
subst 5762 5758 5743 5767 5769
+ 5740 1
+ 5739 5763
= 5771 5772
+ 5749 5
+ 5774 1
= 5775 5750
all 5776
spec 23 5229 906
spec 5777 760 5778
spec 5773 1738 5779
subst 5742 5759 5744 5770 5780
subst 5742 5744 5736 5757 5781
+ 5735 1263
+ 5740 1746
= 5784 5771
refl 5783
law 5786
subst 5785 1263 1738 1750 5787
= 5482 1
+ 760 5229
spec 5765 5229 5766
= 5482 5763
spec 1682 114 1683
refl 5479
law 5794
subst 5792 1078 5229 5793 5795
subst 5789 5790 5735 5791 5796
subst 5730 5479 5735 5797 5732
subst 5484 5783 5738 5788 5798
subst 5484 5738 5736 5782 5799
subst 5737 5480 5736 5800 5732
+ 1738 5229
+ 760 5802
+ 1541 5739
+ 1018 5804
= 5805 1
+ 1738 5790
+ 1018 5739
+ 1541 5808
= 5809 5632
refl 5807
law 5811
subst 5810 5790 5735 5791 5812
+ 1018 5632
+ 1541 5763
= 5814 5815
+ 1065 8
+ 1065 1
+ 5 5818
= 5817 5819
all 5820
spec 34 760 906
spec 5821 1738 5822
spec 5816 5229 5823
subst 5806 5807 5736 5813 5824
= 5466 5763
= 5465 1
* 1018 5534
+ 17 129
* 1065 5829
= 5830 1
+ 1263 1078
+ 1746 5481
= 5833 1
+ 1738 1078
+ 1541 5481
= 5836 5632
refl 5835
law 5838
subst 5837 1078 5229 5793 5839
+ 1 5481
= 5833 5841
refl 5832
law 5843
subst 5842 1263 1738 1750 5844
subst 5834 5835 5802 5840 5845
* 1065 25
+ 1746 1090
= 5847 5848
spec 5559 5 5560
spec 5849 114 5850
subst 5831 5832 5802 5846 5851
= 5465 1090
spec 5182 5 5183
refl 5472
law 5855
subst 5853 137 5534 5854 5856
subst 5827 5828 5802 5852 5857
refl 5473
law 5859
subst 5826 5472 5802 5858 5860
subst 5478 5803 5736 5825 5861
subst 5478 5736 5480 5801 5862
subst 5478 5480 5475 5734 5863
mp 5476 5477 5864
intro 5865
mp 5470 5471 5866
intro 5867
mp 5464 906 5868
intro 5869
gen 5870
mp 5136 906 5871
intro 5872
dne 5873
mp 5454 906 5874
intro 5875
gen 5876
mp 5139 906 5877
intro 5878
dne 5879
mp 5446 906 5880
intro 5881
gen 5882
mp 432 906 5883
intro 5884
dne 5885
mp 5439 906 5886
intro 5887
gen 5888
mp 435 906 5889
intro 5890
dne 5891
intro 5892
intro 5893
gen 5894
gen 5895
gen 5896
gen 5897
mp 458 5432 5898
intro 5899
+ 114 148
= 461 5901
imp 5902 86
all 5903
imp 5904 86
= 461 148
imp 5906 86
all 5907
imp 5908 86
+ 129 5
= 428 5910
imp 5911 86
all 5912
imp 5913 86
= 428 129
imp 5915 86
all 5916
imp 5917 86
imp 5914 5918
imp 858 5919
= 890 18
imp 5921 86
all 5922
imp 5923 86
imp 5924 922
imp 894 5925
all 5926
spec 407 114 906
spec 5927 17 5928
spec 5920 150 5929
= 150 150
spec 5907 5 906
mp 5931 5932 2842
intro 5933
mp 5909 5930 5934
= 308 409
spec 5903 1 906
= 459 1
= 1 5901
refl 409
law 5940
subst 5939 409 410 906 5941
+ 0 459
= 1 5943
= 5943 1
+ 0 2367
spec 3 2367 906
= 5943 2
refl 410
law 5949
subst 5948 308 2367 2518 5950
subst 5945 5946 2367 5947 5951
subst 5944 410 2367 5952 5950
subst 5938 2367 410 5953 2518
subst 5938 410 409 5942 5954
mp 5936 5937 5955
intro 5956
mp 5905 5935 5957
mp 486 906 5958
intro 5959
gen 5960
mp 413 906 5961
intro 5962
dne 5963
mp 390 906 5964
intro 5965
gen 5966
mp 416 906 5967
intro 5968
dne 5969
intro 5970
gen 5971
gen 5972
mp 424 5900 5973
intro 5974
+ 5 17
= 308 5976
imp 5977 86
all 5978
imp 5979 86
= 461 18
imp 5981 86
all 5982
imp 5983 86
imp 5984 854
imp 912 5985
= 428 18
imp 5987 86
all 5988
imp 5989 86
imp 5990 858
imp 916 5991
all 5992
spec 402 17 906
spec 5993 1 5994
spec 5986 5 5995
mp 398 5996 906
spec 3732 1 3733
subst 854 8 13 5998 906
mp 5980 5997 5999
intro 6000
intro 6001
gen 6002
gen 6003
gen 6004
mp 408 5975 6005
intro 6006
+ 114 17
= 461 6008
imp 6009 86
all 6010
+ 129 114
+ 6012 1
= 6013 129
imp 6014 86
all 6015
imp 6016 86
spec 94 129 906
subst 894 0 17 4716 6018
intro 6019
= 115 0
imp 6021 86
all 6022
imp 6023 86
spec 236 17 906
+ 114 129
+ 6026 1
+ 0 129
= 6027 6028
imp 6029 86
all 6030
imp 6031 86
+ 5910 1
+ 0 5
= 6033 6034
imp 6035 86
all 6036
imp 6037 86
= 130 0
imp 6039 86
all 6040
imp 6041 86
imp 6038 6042
+ 425 5
+ 6044 1
= 6045 18
imp 6046 86
all 6047
imp 6048 86
= 3993 17
imp 6050 86
all 6051
imp 6052 86
imp 6049 6053
all 6054
spec 168 17 906
spec 6055 0 6056
spec 6043 114 6057
= 6013 6028
imp 6059 86
all 6060
imp 6061 86
= 6027 6012
imp 6063 86
all 6064
imp 6065 86
+ 129 425
+ 6067 1
+ 425 129
= 6068 6069
imp 6070 86
all 6071
imp 6072 86
+ 6069 1
= 6074 5
imp 6075 86
all 6076
imp 6077 86
= 6068 5
imp 6079 86
all 6080
imp 6081 86
imp 6078 6082
imp 6073 6083
+ 0 114
+ 425 760
+ 6086 1
= 6087 17
imp 6088 86
all 6089
imp 6090 86
= 6087 5
imp 6092 86
all 6093
imp 6094 86
imp 110 6095
imp 6091 6096
all 6097
+ 17 114
spec 127 6099 906
spec 6098 6008 6100
spec 6084 6085 6101
= 6099 6008
= 6026 1
imp 6104 6082
spec 112 6099 906
spec 6105 6008 6106
= 1 6012
spec 5182 17 5183
refl 6008
law 6110
subst 6108 6008 6099 6109 6111
mp 6103 6107 6112
mp 6066 6102 6113
= 130 6028
imp 6115 86
all 6116
imp 6117 86
= 6074 425
imp 6119 86
all 6120
imp 6121 86
= 3993 5
imp 6123 86
all 6124
imp 6125 86
imp 6126 6078
imp 6122 6127
+ 760 425
+ 6129 1
= 6130 17
imp 6131 86
all 6132
imp 6133 86
= 6130 5
imp 6135 86
all 6136
imp 6137 86
imp 110 6138
imp 6134 6139
all 6140
spec 127 6008 906
spec 6141 114 6142
spec 6128 6085 6143
mp 6017 6144 906
= 114 6085
= 129 1
imp 6147 6126
spec 112 114 906
spec 6148 6085 6149
= 1 6028
spec 3 114 906
refl 6085
law 6153
subst 6151 6085 114 6152 6154
mp 6146 6150 6155
mp 6118 6145 6156
mp 6062 6114 6157
mp 6032 6058 6158
mp 6024 6025 6159
mp 301 6020 6160
intro 6161
all 2702
imp 6163 86
= 6013 426
imp 6165 86
all 6166
imp 6167 86
= 6074 1153
imp 6169 86
all 6170
imp 6171 86
= 2715 5
imp 6173 86
all 6174
imp 6175 86
imp 6176 6078
imp 6172 6177
spec 6141 461 6142
spec 6178 114 6179
= 6008 461
= 6012 1
imp 6182 6078
spec 112 6008 906
spec 6183 461 6184
= 1 426
refl 461
law 6187
subst 6186 461 6008 906 6188
mp 6181 6185 6189
mp 6168 6180 6190
all 2780
imp 6192 86
= 1212 1397
imp 6194 86
all 6195
imp 6196 86
= 2715 1402
imp 6198 86
all 6199
imp 6200 86
+ 1402 1
= 6202 5
imp 6203 86
all 6204
imp 6205 86
imp 6206 6176
imp 6201 6207
+ 1078 1
= 6209 17
imp 6210 86
all 6211
imp 6212 86
= 6209 5
imp 6214 86
all 6215
imp 6216 86
imp 110 6217
imp 6213 6218
all 6219
spec 127 461 906
spec 6220 459 6221
spec 6208 114 6222
= 3993 425
imp 6224 86
all 6225
imp 6226 86
= 3998 760
imp 6228 86
all 6229
imp 6230 86
= 2715 1236
imp 6232 86
all 6233
imp 6234 86
imp 110 6235
imp 6231 6236
= 5763 1018
imp 6238 86
all 6239
imp 6240 86
+ 1654 1
= 6242 1263
imp 6243 86
all 6244
imp 6245 86
imp 110 6246
imp 6241 6247
all 6248
= 5818 114
imp 6250 86
all 6251
imp 6252 86
+ 1746 1
= 6254 150
imp 6255 86
all 6256
imp 6257 86
imp 110 6258
imp 6253 6259
all 6260
all 6261
spec 159 129 906
spec 6262 129 6263
spec 6249 1 6264
spec 6237 5 6265
spec 99 129 906
mp 6227 6266 6267
mp 206 6268 4583
mp 6197 6223 6269
= 1397 1
imp 6271 6206
spec 112 459 906
spec 6272 114 6273
mp 1635 6274 906
mp 6193 6270 6275
mp 6164 6191 6276
mp 6017 6162 6277
mp 2592 906 6278
intro 6279
= 890 129
imp 6281 86
all 6282
imp 6283 86
spec 6282 1 906
= 3458 6012
+ 1 1236
= 6287 4129
= 1236 129
imp 6288 6289
+ 1 1654
= 6291 13
= 1654 5
imp 6292 6293
all 6294
spec 46 428 906
spec 6295 114 6296
spec 6290 129 6297
= 4830 1
+ 1397 428
+ 1402 1236
= 6301 1
* 425 25
* 760 137
= 6304 1
= 6304 890
refl 6303
law 6307
subst 6306 25 5 906 6308
subst 6305 426 6012 906 6309
= 1 6304
* 760 115
+ 1402 890
= 6312 6313
* 1018 8
+ 1263 1044
= 6315 6316
all 6317
spec 71 425 906
spec 6318 17 6319
spec 6314 1 6320
subst 6311 6303 6300 6321 6308
subst 6302 6303 6012 6310 6322
= 4830 6287
= 1 1402
refl 1397
law 6326
subst 6325 1397 129 906 6327
refl 3458
law 6329
subst 6324 129 1397 6328 6330
subst 6299 6300 6012 6323 6331
mp 6286 6298 6332
mp 2589 6285 6333
intro 6334
mp 6284 906 6335
intro 6336
gen 6337
mp 109 906 6338
intro 6339
dne 6340
mp 2592 906 6341
intro 6342
mp 202 6280 6343
intro 6344
dne 6345
mp 2592 906 6346
intro 6347
gen 6348
mp 6011 906 6349
intro 6350
dne 6351
mp 912 906 6352
intro 6353
gen 6354
mp 389 906 6355
intro 6356
dne 6357
intro 6358
intro 6359
gen 6360
gen 6361
gen 6362
mp 403 6007 6363
intro 6364
mp 370 906 906
intro 6366
intro 6367
mp 372 906 6368
intro 6369
dne 6370
mp 241 906 906
intro 6372
intro 6373
mp 369 6371 6374
intro 6375
dne 6376
mp 241 906 6377
mp 372 906 4881
intro 6379
dne 6380
mp 360 906 6381
mp 833 906 906
intro 6383
intro 6384
mp 835 1137 6385
intro 6386
dne 6387
spec 832 1 6388
mp 364 6389 906
mp 360 6390 906
intro 6391
intro 6392
gen 6393
mp 376 6382 6394
intro 6395
mp 379 6378 6396
intro 6397
intro 6398
gen 6399
gen 6400
gen 6401
mp 386 6365 6402
intro 6403
+ 17 51
+ 6405 1
+ 5 51
= 6406 6407
imp 6408 86
all 6409
imp 6410 86
= 6033 18
imp 6412 86
all 6413
imp 6414 86
= 130 17
imp 6416 86
all 6417
imp 6418 86
imp 6415 6419
all 6420
spec 168 5 906
spec 6421 1 6422
spec 166 51 6423
= 171 6407
imp 6425 86
all 6426
imp 6427 86
= 6406 170
imp 6429 86
all 6430
imp 6431 86
+ 114 51
+ 6433 1
= 6434 264
imp 6435 86
all 6436
imp 6437 86
= 6434 5
imp 6439 86
all 6440
imp 6441 86
imp 3253 6442
imp 6438 6443
+ 1 51
+ 129 51
+ 6446 1
= 6447 17
imp 6448 86
all 6449
imp 6450 86
= 6447 5
imp 6452 86
all 6453
imp 6454 86
imp 110 6455
imp 6451 6456
all 6457
spec 127 6407 906
spec 6458 6 6459
spec 6444 6445 6460
= 6407 6
= 6405 1
imp 6463 6442
spec 112 6407 906
spec 6464 6 6465
+ 51 5
= 1 170
= 170 1
spec 3732 51 3733
= 1 6405
s 5101
+ 17 0
s 6473
= 6474 195
refl 6472
law 6476
subst 6475 5101 5 5103 6477
addS 5 0
law 6479
subst 6463 6472 6 6478 6480
refl 6407
law 6482
subst 6471 6407 6 6481 6483
subst 6469 6407 6467 6470 6484
refl 6
law 6486
subst 6468 6 6467 6485 6487
subst 6463 6467 6 6488 6470
mp 6462 6466 6489
mp 6432 6461 6490
= 7 6407
imp 6492 86
all 6493
imp 6494 86
imp 188 3253
imp 4015 6496
= 560 17
imp 6498 86
all 6499
imp 6500 86
imp 110 3948
imp 6501 6502
all 6503
spec 127 6 906
spec 6504 195 6505
spec 6497 6445 6506
mp 175 6507 906
= 195 6445
= 6 1
imp 6510 188
spec 112 195 906
spec 6511 6445 6512
= 1 6407
spec 15 1 906
spec 14 51 6515
refl 6445
law 6517
subst 6514 6445 252 6516 6518
= 6407 1
s 2829
= 6472 195
add0 1
law 6523
refl 6521
law 6525
subst 6522 2829 1 6524 6526
addS 1 0
law 6528
subst 6520 6521 195 6527 6529
subst 6514 6445 195 6530 6518
subst 6510 6445 252 6516 6531
subst 6510 252 6445 6519 6532
mp 6509 6513 6533
mp 6495 6508 6534
mp 6428 6491 6535
mp 6411 6424 6536
intro 6537
gen 6538
gen 6539
mp 356 6404 6540
intro 6541
imp 320 86
all 6543
imp 6544 86
imp 3658 86
all 6546
imp 6547 86
spec 6546 1 906
imp 533 3658
imp 600 3684
all 6551
imp 3778 3711
all 6553
all 6554
spec 324 114 906
spec 6555 17 6556
spec 6552 5 6557
spec 6550 1 6558
mp 291 6559 906
mp 320 6549 6560
intro 6561
mp 6548 906 6562
intro 6563
gen 6564
mp 293 906 6565
intro 6566
dne 6567
mp 6545 906 6568
intro 6569
gen 6570
mp 296 4618 6571
intro 6572
dne 6573
mp 351 906 6574
intro 6575
= 5 5
imp 193 6577
+ 56 17
= 6579 17
imp 6580 86
all 6581
imp 6582 86
imp 6583 86
imp 188 6584
imp 6585 86
imp 256 6586
imp 6587 86
imp 6578 6588
imp 6589 86
spec 349 5 906
intro 2370
mp 6578 906 6592
mp 6587 6593 4683
intro 6594
mp 6590 6591 6595
intro 6596
mp 351 906 6597
intro 6598
mp 194 6576 6599
intro 6600
dne 6601
gen 6602
gen 6603
mp 353 6542 6604
intro 6605
mp 303 906 4720
mp 286 906 4711
spec 311 5 906
mp 290 906 3793
intro 6610
dne 6611
mp 288 6609 6612
intro 6613
mp 313 6608 6614
intro 6615
intro 6616
mp 317 6607 6617
intro 6618
intro 6619
gen 6620
gen 6621
gen 6622
gen 6623
mp 325 6606 6624
intro 6625
spec 257 1 906
mp 256 6627 906
imp 697 86
all 6629
imp 6630 86
imp 3585 86
all 6632
imp 6633 86
subst 327 5 195 906 2370
= 7 170
imp 6636 86
all 6637
imp 6638 86
+ 4031 5
= 6640 129
imp 6641 86
all 6642
imp 6643 86
imp 6644 86
imp 6639 6645
imp 6646 86
imp 6647 86
all 6648
spec 281 1 906
spec 280 17 6650
+ 4043 1
= 6652 425
imp 6653 86
imp 3233 6654
imp 6655 86
imp 6656 86
all 6657
imp 6658 86
imp 6659 86
all 6660
imp 6661 86
= 7 561
imp 6663 86
all 6664
imp 6665 86
+ 566 1
= 6667 760
imp 6668 86
imp 6666 6669
imp 6670 86
imp 6671 86
all 6672
imp 6673 86
imp 6674 86
all 6675
imp 6676 86
spec 6675 1 906
= 171 264
imp 6679 86
all 6680
imp 6681 86
imp 6682 6642
imp 6683 86
spec 6657 5 906
mp 6682 906 906
mp 6641 6686 906
intro 6687
mp 6684 6685 6688
intro 6689
mp 6659 6678 6690
intro 6691
mp 6677 906 6692
intro 6693
gen 6694
mp 6643 906 6695
intro 6696
dne 6697
intro 6698
mp 6644 906 906
intro 6700
intro 6701
mp 6646 906 6702
intro 6703
dne 6704
mp 6644 6699 6705
intro 6706
mp 6639 906 906
intro 6708
intro 6709
mp 6646 906 6710
intro 6711
dne 6712
mp 6639 6707 6713
intro 6714
mp 6647 6715 906
mp 6662 906 6716
intro 6717
gen 6718
mp 6649 6651 6719
intro 6720
dne 6721
subst 6634 195 5 6635 6722
mp 6631 906 6723
intro 6724
gen 6725
mp 198 6628 6726
intro 6727
dne 6728
intro 6729
gen 6730
gen 6731
mp 300 6626 6732
intro 6733
= 270 170
imp 6735 86
all 6736
imp 6737 86
imp 6738 86
imp 268 6739
imp 6740 86
imp 6741 86
all 6742
imp 6743 86
imp 280 6744
all 6745
= 6640 0
imp 6747 86
all 6748
imp 6749 86
imp 6750 86
imp 6639 6751
imp 6752 86
imp 6753 86
all 6754
imp 6755 86
ind 280
+ 55 0
= 6758 0
imp 6759 86
all 6760
imp 6761 86
imp 6762 86
imp 262 6763
imp 6764 86
spec 6754 0 906
spec 262 1 906
mp 262 906 6767
* 195 0
+ 6769 0
= 6770 0
spec 6760 0 906
* 6 0
+ 6773 0
= 6774 1
mul0 195
law 6776
add0 6769
law 6778
subst 6775 6769 0 6777 6779
mp 6771 6772 6780
intro 6781
mp 6762 6768 6782
intro 6783
mp 6765 6766 6784
intro 6785
mp 6756 6757 6786
+ 569 5
= 6788 264
imp 6789 86
all 6790
imp 6791 86
imp 6792 86
imp 3233 6793
imp 6794 86
imp 6795 86
all 6796
imp 6797 86
mp 274 906 906
intro 6799
intro 6800
mp 276 906 6801
intro 6802
dne 6803
* 561 1
+ 6805 5
= 6806 559
imp 6807 86
all 6808
imp 6809 86
imp 6810 86
imp 6666 6811
imp 6812 86
imp 6813 86
all 6814
imp 6815 86
= 6 264
imp 6817 86
s 170
+ 6819 1
= 6820 559
imp 6821 86
all 6822
imp 6823 86
+ 569 170
= 6825 264
imp 6826 86
all 6827
imp 6828 86
imp 6829 86
imp 6824 6830
imp 6831 86
spec 6814 6 906
= 171 559
imp 6834 86
all 6835
imp 6836 86
imp 6469 86
s 264
+ 6839 1
= 6840 5
imp 6841 86
all 6842
imp 6843 86
imp 6838 6844
imp 3253 6845
spec 212 6 906
spec 6846 264 6847
mp 6837 6848 906
mp 6818 6849 906
mp 6824 906 6850
+ 269 6
= 6852 170
spec 6827 1 906
+ 566 170
= 6855 1
s 270
+ 566 17
s 6858
= 6859 195
refl 6857
law 6861
subst 6860 270 17 906 6862
addS 269 5
law 6864
subst 6856 6857 170 6863 6865
mp 6853 6854 6866
intro 6867
mp 6829 6851 6868
intro 6869
mp 6832 6833 6870
intro 6871
mp 6816 906 6872
intro 6873
+ 569 0
= 6875 264
imp 6876 86
all 6877
imp 6878 86
imp 6879 86
imp 3944 6880
imp 6881 86
spec 6814 0 906
spec 262 114 906
mp 3944 906 6884
* 264 195
+ 6886 0
= 6887 170
spec 6877 195 906
+ 4462 0
= 6890 1
+ 269 264
= 4305 1
+ 61 1
+ 61 170
= 6894 6895
= 1 559
subst 6468 6 264 906 6487
refl 264
law 6899
subst 6897 264 6 6898 6900
+ 55 6
refl 6902
law 6903
subst 6896 6 264 6901 6904
subst 6893 6852 170 6866 6905
mulS 264 1
law 6907
add0 6886
law 6909
subst 6891 6886 6892 6908 6910
subst 6891 6892 170 6906 6911
mp 6888 6889 6912
intro 6913
mp 6879 6885 6914
intro 6915
mp 6882 6883 6916
intro 6917
mp 6816 906 6918
intro 6919
mp 6818 6874 6920
intro 6921
dne 6922
mp 6816 906 6923
intro 6924
gen 6925
mp 273 6804 6926
intro 6927
dne 6928
intro 6929
mp 268 906 906
intro 6931
intro 6932
mp 276 906 6933
intro 6934
dne 6935
mp 268 6930 6936
mp 6798 906 6937
intro 6938
gen 6939
mp 279 906 6940
intro 6941
dne 6942
intro 6943
gen 6944
mp 6746 6787 6945
gen 6946
mp 282 6734 6947
intro 6948
gen 4707
mp 263 6949 6950
intro 6951
spec 200 1 906
mp 194 6953 4681
intro 6954
gen 6955
mp 258 6952 6956
intro 6957
mp 94 906 2377
spec 89 1 906
mp 89 906 6960
intro 906
intro 6962
gen 6963
mp 244 6961 6964
intro 6965
mp 247 6959 6966
intro 6967
gen 6968
mp 251 6958 6969
intro 6970
spec 216 1 906
spec 215 0 6972
mp 235 6973 906
mp 104 6974 4612
intro 6975
gen 6976
mp 237 6971 6977
intro 6978
imp 119 86
= 223 222
= 115 129
imp 6982 86
all 6983
imp 6984 86
= 222 1155
imp 6986 3289
imp 6985 6987
= 1155 223
imp 6989 601
imp 6419 6990
all 6991
spec 228 5 906
spec 6992 17 6993
spec 6988 1 6994
imp 3243 86
imp 6996 3216
spec 208 17 906
spec 6997 5 6998
mp 6980 6999 906
mp 679 6995 7000
* 114 6
= 1 7002
refl 222
law 7004
subst 7003 222 223 906 7005
mp 6981 7001 7006
subst 327 5 17 7007 2370
mp 37 906 7008
intro 7009
= 1155 222
imp 7011 2923
imp 134 7012
= 1637 223
imp 7014 3859
imp 6053 7015
all 7016
spec 228 17 906
spec 7017 5 7018
spec 7013 1 7019
mp 119 7020 906
mp 224 7021 906
mp 37 906 7022
intro 7023
mp 6980 7010 7024
intro 7025
dne 7026
intro 7027
gen 7028
gen 7029
gen 7030
mp 232 6979 7031
intro 7032
* 1 6
= 7034 0
= 129 130
+ 129 0
= 1 7037
refl 3616
law 7039
subst 7038 3616 114 3618 7040
subst 7036 0 1 4679 7041
subst 6147 115 17 906 7042
intro 7043
= 6894 0
= 2044 0
imp 7046 193
spec 220 61 906
spec 7047 1 7048
+ 2043 5
= 7050 1
* 5 170
= 1 7052
mulS 1 5
law 7054
refl 7034
law 7056
subst 7053 7034 6894 7055 7057
subst 7051 7034 0 906 7058
mp 7045 7049 7059
mp 193 7044 7060
intro 7061
+ 7002 7034
+ 7002 0
= 7063 7064
+ 1 7052
= 7066 2829
= 7052 0
imp 7067 7068
* 17 264
+ 1 7070
= 7071 13
= 7070 5
imp 7072 7073
all 7074
spec 46 7034 906
spec 7075 0 7076
spec 7069 7002 7077
* 129 170
+ 7079 7052
= 7080 1
* 115 6
* 5910 170
= 7083 1
* 17 6
* 114 170
= 7086 1
+ 7079 0
= 1 7088
add0 7002
law 7090
refl 7064
law 7092
subst 7089 7064 7002 7091 7093
= 1 7079
refl 7002
law 7096
subst 7095 7002 7085 906 7097
subst 7087 7002 7064 7094 7098
* 1 170
= 7083 7100
refl 7082
law 7102
subst 7101 115 17 906 7103
subst 7084 7085 7064 7099 7104
+ 1311 114
+ 61 7106
+ 1 7107
= 1 7083
* 5565 6467
+ 5 129
+ 51 17
* 7111 7112
= 7113 1
+ 1 61
+ 7115 7106
+ 5 2043
+ 7117 1
+ 5 2044
= 7118 7119
spec 23 1 906
spec 22 61 7121
spec 7120 7106 7122
* 1 6467
* 114 6467
+ 7124 7125
* 5 7112
* 129 7112
+ 7127 7128
= 7129 1
+ 7115 7125
+ 7117 7128
= 7132 7118
= 7128 1
+ 114 1311
spec 5182 1311 5183
* 114 51
+ 7137 150
* 129 51
+ 7139 148
= 7140 1
+ 114 150
+ 129 148
= 7143 130
refl 7142
law 7145
subst 7144 150 1311 1360 7146
+ 1 148
= 7140 7148
spec 53 114 906
refl 7138
law 7151
subst 7149 7137 114 7150 7152
subst 7141 7142 7135 7147 7153
* 129 252
+ 7139 461
= 7155 7156
* 425 8
+ 426 428
= 7158 7159
all 7160
spec 71 114 906
spec 7161 51 7162
spec 7157 5 7163
subst 7134 7138 7135 7154 7164
subst 7134 7135 7106 7136 7165
refl 7131
law 7167
subst 7133 7125 7106 7166 7168
+ 1 7128
= 7129 7170
= 7127 1
+ 52 61
* 5 51
+ 7174 2043
+ 1 2043
= 7175 7176
spec 53 1 906
refl 7173
law 7179
subst 7177 52 1 7178 7180
* 5 252
+ 7174 56
= 7182 7183
spec 71 1 906
spec 70 51 7185
spec 7184 5 7186
subst 7172 7173 7115 7181 7187
refl 7126
law 7189
subst 7171 7124 7115 7188 7190
subst 7130 7131 7116 7169 7191
* 7111 1
+ 56 461
= 7193 7194
spec 77 1 906
spec 76 114 7196
spec 7195 6467 7197
subst 7114 7126 7116 7192 7198
subst 7114 7116 7108 7123 7199
* 5565 6
* 7111 170
= 7202 7193
refl 7201
law 7204
subst 7203 6 6467 6485 7205
spec 5182 1 5183
subst 7101 115 5565 7207 7103
subst 7084 7201 7110 7206 7208
subst 7084 7110 7108 7200 7209
subst 7109 7082 7108 7210 7103
+ 7106 7115
+ 779 129
+ 7213 7117
= 7214 1
+ 61 114
+ 1 7216
+ 1311 7217
+ 2043 129
+ 5 7219
+ 779 7220
= 7221 1
+ 1311 7216
+ 1 7223
+ 779 7219
+ 5 7225
= 7226 8
+ 779 2044
+ 779 1
+ 2043 7229
= 7228 7230
+ 1308 8
+ 1308 1
+ 5 7233
= 7232 7234
all 7235
spec 34 1311 906
spec 7236 61 7237
spec 7231 114 7238
refl 7224
law 7240
subst 7227 7223 7107 7239 7241
+ 779 8
+ 5 7229
= 7243 7244
spec 7236 1 7237
spec 7245 7216 7246
subst 7222 7224 7108 7242 7247
+ 114 7115
+ 1311 7249
+ 129 7117
+ 779 7251
= 7252 7229
= 7251 1
+ 114 61
+ 1 7255
+ 129 2043
+ 5 7257
= 7258 8
spec 5182 61 5183
refl 7256
law 7261
subst 7259 7255 7216 7260 7262
+ 129 8
+ 5 130
= 7264 7265
+ 425 8
+ 5 3993
= 7267 7268
all 7269
spec 34 114 906
spec 7270 1 7271
spec 7266 61 7272
subst 7254 7256 7217 7263 7273
refl 7250
law 7275
subst 7253 7249 7217 7274 7276
+ 7213 1
+ 779 130
= 7278 7279
+ 1308 5
+ 7281 1
= 7282 7232
all 7283
spec 23 1311 906
spec 7284 114 7285
spec 7280 7115 7286
subst 7215 7250 7218 7277 7287
subst 7215 7218 7108 7248 7288
+ 7106 7034
+ 7213 7052
= 7291 7278
= 7052 1
= 7052 56
subst 7294 6 6467 6485 7057
subst 7293 7124 7115 7188 7295
refl 7290
law 7297
subst 7292 7034 7115 7296 7298
= 7080 7066
= 7079 1
= 7079 461
subst 7302 6 6467 6485 7097
subst 7301 7125 7106 7166 7303
refl 7063
law 7305
subst 7300 7002 7106 7304 7306
subst 7081 7290 7212 7299 7307
subst 7081 7212 7108 7289 7308
subst 7081 7108 7082 7211 7309
subst 7081 7082 7064 7105 7310
mp 7065 7078 7311
mp 7035 7062 7312
mp 2923 906 7313
intro 7314
gen 7315
mp 118 906 7316
intro 7317
dne 7318
intro 7319
intro 7320
gen 7321
gen 7322
gen 7323
mp 229 7033 7324
intro 7325
+ 5 195
= 7327 0
= 195 0
imp 7328 7329
imp 219 7330
all 7331
= 2829 0
imp 7333 797
ind 219
mp 7334 7335 4673
= 9 0
nz 8
law 7338
s 18
= 7340 1
+ 17 6
= 1 7342
addS 5 1
law 7344
refl 7327
law 7346
subst 7343 7327 9 7345 7347
subst 7341 7327 0 906 7348
mp 7337 7339 7349
intro 7350
dne 7351
intro 7352
intro 7353
gen 7354
mp 7332 7336 7355
gen 7356
mp 221 7326 7357
intro 7358
= 171 17
imp 7360 86
all 7361
imp 7362 86
spec 183 5 906
spec 6504 1 6505
spec 3255 5 7365
imp 603 3253
imp 123 7367
spec 212 5 906
spec 7368 1 7369
mp 110 7370 906
mp 189 7371 906
mp 188 7366 7372
mp 206 7373 906
mp 7363 7364 7374
intro 7375
dne 7376
intro 7377
intro 7378
gen 7379
gen 7380
mp 217 7359 7381
intro 7382
mp 194 6953 906
= 560 114
imp 7385 86
all 7386
imp 7387 86
spec 7386 1 906
+ 559 5
= 7390 1
= 1 135
refl 137
law 7393
subst 7392 137 17 906 7394
subst 302 17 137 7395 4715
= 7390 130
+ 51 5565
+ 114 195
+ 129 6
= 1 7400
= 7400 1
+ 114 252
+ 129 6467
= 7404 1
+ 51 115
+ 51 5910
= 7407 252
refl 7406
law 7409
subst 7408 115 5565 7207 7410
+ 129 252
+ 51 130
= 7412 7413
spec 7270 51 7271
spec 7414 1 7415
subst 7405 7406 7398 7411 7416
= 7400 130
refl 7399
law 7419
subst 7418 195 252 6532 7420
subst 7402 7403 7398 7417 7421
subst 7401 7399 7398 7422 7420
+ 51 114
+ 7424 1
+ 51 129
+ 7426 5
= 7427 1
+ 7426 1
= 7429 7413
+ 6467 1
+ 51 8
= 7431 7432
all 7433
spec 23 51 906
spec 7434 114 7435
spec 7430 1 7436
subst 7428 7406 7398 7411 7437
= 7390 13
= 559 1
spec 5182 51 5183
= 1 6446
= 6446 1
s 3616
s 7037
= 7445 195
refl 7444
law 7447
subst 7446 3616 114 3618 7448
addS 114 0
law 7450
subst 7443 7444 264 7449 7451
refl 6433
law 7453
subst 7442 6433 264 7452 7454
subst 7440 6433 7424 7441 7455
refl 581
law 7457
subst 7439 264 7424 7456 7458
subst 7391 7425 7398 7438 7459
subst 7391 7398 7399 7423 7460
subst 7397 195 5 6635 7461
subst 7391 137 17 7396 7462
mp 3246 7389 7463
intro 7464
mp 7388 906 7465
intro 7466
gen 7467
mp 198 7384 7468
intro 7469
dne 7470
mp 3249 906 7471
intro 7472
= 114 115
= 1 3616
add0 17
law 7476
refl 6473
law 7478
subst 7475 6473 17 7477 7479
subst 7474 0 1 4679 7480
subst 2966 25 5 906 7481
mp 37 906 7482
intro 7483
dne 7484
mp 3249 906 7485
intro 7486
mp 194 7473 7487
intro 7488
dne 7489
mp 3249 906 7490
intro 7491
gen 7492
mp 109 906 7493
intro 7494
dne 7495
intro 7496
intro 7497
gen 7498
gen 7499
mp 213 7383 7500
intro 7501
imp 188 86
= 8 170
imp 7504 86
all 7505
imp 7506 86
imp 7503 7507
all 7508
imp 208 7509
all 7510
imp 104 86
imp 7512 235
all 7513
ind 208
mp 104 906 4612
intro 7516
dne 7517
intro 7518
gen 7519
mp 7514 7515 7520
= 8 559
imp 7522 86
all 7523
imp 7524 86
spec 177 1 906
spec 176 17 7526
spec 6997 1 906
imp 3243 3976
spec 177 17 906
spec 7529 1 7530
mp 123 7531 906
subst 3948 195 5 6635 7532
mp 3249 906 7533
intro 7534
mp 4575 7528 7535
mp 4579 7527 7536
subst 7525 195 5 6635 7537
mp 3145 906 7538
intro 7539
gen 7540
mp 198 7384 7541
intro 7542
dne 7543
mp 7507 906 7544
intro 7545
= 8 264
imp 7547 86
all 7548
imp 7549 86
spec 104 6 906
subst 7550 0 1 4679 7551
mp 7507 906 7552
intro 7553
mp 194 7546 7554
intro 7555
dne 7556
intro 7557
gen 7558
intro 7559
gen 7560
mp 7511 7521 7561
mp 209 7502 7562
intro 7563
imp 7329 86
= 6 195
imp 7566 86
all 7567
imp 7568 86
imp 7565 7569
imp 200 7570
all 7571
imp 797 86
= 0 195
imp 7574 86
all 7575
imp 7576 86
imp 7573 7577
ind 200
mp 797 906 2126
intro 7580
dne 7581
intro 7582
mp 7578 7579 7583
= 195 195
spec 7567 1 906
refl 195
law 7587
mp 7585 7586 7588
intro 7589
intro 7590
intro 7591
gen 7592
mp 7572 7584 7593
mp 201 7564 7594
intro 7595
mp 188 7366 906
spec 112 1 906
spec 111 5 7598
subst 327 5 1 906 2370
mp 2016 7599 7600
mp 206 7597 7601
mp 7363 7364 7602
intro 7603
intro 7604
gen 7605
gen 7606
mp 192 7596 7607
intro 7608
nz 1
law 7610
= 7327 5101
+ 1 6
= 7613 2829
= 6 0
imp 7614 7615
+ 1 170
= 7617 13
= 170 5
imp 7618 7619
all 7620
spec 46 195 906
spec 7621 0 7622
spec 7616 5 7623
= 7342 1
+ 170 5
= 7626 1
= 1 6473
refl 5101
law 7629
subst 7628 5101 5 5103 7630
subst 7627 5 5101 7631 906
+ 51 13
= 1 7626
+ 7112 5
= 7635 1
+ 51 18
= 7637 252
refl 7432
law 7639
subst 7638 8 13 5998 7640
+ 7112 1
+ 51 25
= 7642 7643
spec 7434 5 7435
spec 7644 1 7645
subst 7636 7432 7633 7641 7646
= 7626 13
refl 7
law 7649
subst 7648 6 6467 6485 7650
subst 7627 7431 7633 7647 7651
subst 7634 7 7633 7652 7650
+ 5 252
+ 17 6467
= 7655 1
+ 17 252
= 7657 7643
+ 114 8
+ 5 115
= 7659 7660
all 7661
spec 34 5 906
spec 7662 51 7663
spec 7658 1 7664
subst 7656 7432 7633 7641 7665
= 7342 25
subst 7667 195 252 6532 7347
subst 7625 7654 7633 7666 7668
subst 7625 7633 7 7653 7669
subst 7625 7 5101 7632 7670
mp 7612 7624 7671
mp 7329 7611 7672
mp 86 906 7673
intro 7674
gen 7675
mp 181 906 7676
intro 7677
dne 7678
intro 7679
gen 7680
mp 184 7609 7681
intro 7682
spec 4013 1 906
+ 264 5
= 7685 195
= 1 137
refl 25
law 7688
subst 7687 25 5 906 7689
subst 327 5 25 7690 2370
= 7685 1
+ 51 42
s 25
s 137
= 1 7695
= 7695 1
+ 42 51
+ 5534 51
= 7699 1
+ 1 7112
= 7654 7432
spec 34 1 906
spec 33 51 7703
spec 7702 17 7704
+ 1 6405
+ 5 6433
= 7707 8
spec 5566 51 5567
refl 7706
law 7710
subst 7708 6405 7112 7709 7711
+ 5534 1
= 7713 7660
spec 22 17 7121
spec 7714 51 7715
subst 7700 7706 7701 7712 7716
subst 7700 7701 7693 7705 7717
s 42
= 1 7699
+ 42 0
s 7721
+ 5534 0
s 7723
= 7724 195
add0 42
law 7726
refl 7722
law 7728
subst 7725 7721 42 7727 7729
addS 42 0
law 7731
subst 7700 7722 7719 7730 7732
refl 7698
law 7734
subst 7720 7698 7719 7733 7735
= 7695 195
refl 7694
law 7738
subst 7737 25 42 5568 7739
subst 7697 7719 7698 7736 7740
subst 7697 7698 7693 7718 7741
subst 7696 7694 7693 7742 7739
+ 7424 5
= 7744 1
+ 51 137
= 7746 252
refl 7643
law 7748
subst 7747 25 42 5568 7749
= 7425 7406
spec 7434 17 7435
spec 7751 1 7752
subst 7745 7643 7693 7750 7753
= 7685 13
= 264 1
= 1 6433
= 6433 1
= 7444 195
refl 6474
law 7760
subst 7759 6473 17 7477 7761
addS 17 0
law 7763
subst 7758 6474 170 7762 7764
refl 6405
law 7766
subst 7757 6405 170 7765 7767
subst 7756 6405 7112 7709 7768
refl 171
law 7770
subst 7755 170 7112 7769 7771
subst 7692 7642 7693 7754 7772
subst 7692 7693 7694 7743 7773
subst 7686 25 5 7691 7774
mp 172 7684 7775
intro 7776
mp 4015 906 7777
intro 7778
gen 7779
mp 109 906 7780
intro 7781
dne 7782
intro 7783
gen 7784
gen 7785
mp 178 7683 7786
intro 7787
spec 132 1 906
+ 115 5
= 7790 18
= 6033 115
= 5910 114
imp 7792 7793
+ 425 17
+ 7795 1
= 7796 8
= 7795 5
imp 7797 7798
all 7799
spec 40 115 906
spec 7800 17 7801
spec 7794 5 7802
+ 5910 17
= 7804 1
+ 1 5534
+ 135 5
= 1 7807
= 7807 1
+ 5829 5
= 7810 1
+ 5 5565
spec 7662 1 7663
spec 32 114 7813
+ 17 5910
= 7815 25
refl 7660
law 7817
subst 7816 115 5565 7207 7818
+ 5829 1
+ 17 130
= 7820 7821
= 161 7659
all 7823
spec 23 5 906
spec 7824 114 7825
spec 7822 1 7826
subst 7811 7660 7812 7819 7827
subst 7811 7812 7806 7814 7828
= 7807 13
refl 161
law 7831
subst 7830 137 5534 5854 7832
subst 7809 7713 7806 7829 7833
subst 7808 161 7806 7834 7832
+ 5565 5
+ 7111 17
= 7837 1
+ 1 137
+ 5 135
= 7840 8
refl 7839
law 7842
subst 7841 137 5534 5854 7843
+ 7111 1
= 7845 7265
spec 22 114 7121
spec 7846 5 7847
subst 7838 7839 7806 7844 7848
= 7804 42
refl 7790
law 7851
subst 7850 115 5565 7207 7852
subst 7805 7836 7806 7849 7853
subst 7805 7806 161 7835 7854
subst 7805 161 18 906 7855
mp 7791 7803 7856
mp 116 7789 7857
intro 7858
mp 134 906 7859
intro 7860
gen 7861
mp 164 906 7862
intro 7863
dne 7864
intro 7865
gen 7866
gen 7867
gen 7868
mp 169 7788 7869
intro 7870
= 2689 148
imp 7872 86
all 7873
imp 7874 86
+ 1317 1
= 7876 1315
imp 7877 86
all 7878
imp 7879 86
+ 1311 461
+ 1315 7881
= 7882 148
spec 7878 7881 906
+ 779 61
+ 1317 7885
= 7886 2367
+ 760 17
= 1 7888
refl 6044
law 7890
subst 7889 6044 129 906 7891
subst 3672 129 6044 7892 4143
* 7888 5
+ 779 7894
+ 1317 7895
* 7888 1
= 7896 7897
= 1 5910
refl 115
law 7900
subst 7899 115 17 906 7901
subst 302 17 115 7902 4715
= 7896 1
+ 1311 1308
+ 1418 7905
+ 61 7906
* 6044 115
* 7888 5910
= 1 7909
= 7909 1
+ 5 425
* 7912 5565
+ 17 760
* 7914 7111
= 7915 1
+ 61 1311
+ 1418 1308
+ 7917 7918
+ 2043 779
+ 1488 2146
+ 7920 7921
= 7922 1
+ 1311 7918
+ 61 7924
+ 779 7921
+ 2043 7926
= 7927 2044
+ 1488 1
+ 779 7929
+ 1488 7229
= 7930 7931
spec 7236 1418 7237
spec 7932 1308 7933
refl 7925
law 7935
subst 7928 7924 7906 7934 7936
+ 7920 1
= 7938 7230
+ 784 5
+ 7940 1
+ 784 8
= 7941 7942
all 7943
spec 23 61 906
spec 7944 1311 7945
spec 7939 7918 7946
subst 7923 7925 7907 7937 7947
* 5 5565
* 425 5565
+ 7949 7950
* 17 7111
* 760 7111
+ 7952 7953
= 7954 1
+ 7917 7950
+ 7920 7953
= 7957 7938
= 7953 1
+ 428 1315
+ 1236 1317
= 7961 1
+ 1418 1315
+ 1488 1317
= 7964 7929
refl 7963
law 7966
subst 7965 1315 1308 1323 7967
+ 1 1317
= 7961 7969
refl 7960
law 7971
subst 7970 428 1418 1615 7972
subst 7962 7963 7918 7968 7973
* 760 8
+ 1236 890
= 7975 7976
spec 6318 1 6319
spec 7977 114 7978
subst 7959 7960 7918 7974 7979
refl 7956
law 7981
subst 7958 7950 7918 7980 7982
+ 1 7953
= 7954 7984
= 7952 1
+ 56 1311
+ 66 779
+ 1 779
= 7988 7989
= 67 1817
spec 63 5 906
spec 7991 1 7992
refl 7987
law 7994
subst 7990 56 61 7993 7995
* 114 8
+ 150 308
= 7997 7998
all 7999
spec 71 5 906
spec 8000 1 8001
spec 69 114 8002
subst 7986 7987 7917 7996 8003
refl 7951
law 8005
subst 7985 7949 7917 8004 8006
subst 7955 7956 7919 7983 8007
* 7914 1
+ 67 890
= 8009 8010
* 137 1
+ 308 56
= 8012 8013
all 8014
spec 77 5 906
spec 8015 425 8016
spec 8011 5565 8017
subst 7916 7951 7919 8008 8018
subst 7916 7919 7907 7948 8019
* 7912 115
* 7914 5910
= 8022 8009
refl 8021
law 8024
subst 8023 115 5565 7207 8025
* 1 5910
= 7909 8027
spec 5635 5 5636
refl 7908
law 8030
subst 8028 6044 7912 8029 8031
subst 7911 8021 7913 8026 8032
subst 7911 7913 7907 8020 8033
subst 7910 7908 7907 8034 8031
+ 1418 1311
+ 61 8036
+ 1308 8037
+ 1488 779
+ 2043 8039
+ 2146 8040
= 8041 1
+ 1308 8036
+ 61 8043
+ 2146 8039
+ 2043 8045
= 8046 2044
= 8045 1
+ 1308 1311
+ 1418 8049
+ 2146 779
+ 1488 8051
= 8052 7929
+ 2146 1
+ 1 2146
= 8054 8055
spec 15 1308 906
spec 8056 1311 8057
refl 8050
law 8059
subst 8053 8049 7905 8058 8060
+ 2146 7929
+ 1488 8054
= 8062 8063
+ 1668 8
+ 1668 1
+ 5 8066
= 8065 8067
all 8068
spec 34 1308 906
spec 8069 1418 8070
spec 8064 1311 8071
subst 8048 8050 7906 8061 8072
refl 8044
law 8074
subst 8047 8043 7906 8073 8075
+ 2146 2044
+ 2043 8054
= 8077 8078
spec 8069 61 8070
spec 8079 8036 8080
subst 8042 8044 7907 8076 8081
* 6044 1
+ 1311 8083
+ 1308 8084
+ 2146 7895
= 8086 8054
= 7895 1
+ 61 1418
+ 1311 8089
+ 2043 1488
+ 779 8091
= 8092 1
+ 1311 1418
+ 61 8094
+ 779 1488
+ 2043 8096
= 8097 2044
= 7229 7989
spec 15 1311 906
spec 8099 1418 8100
refl 8095
law 8102
subst 8098 8094 8036 8101 8103
spec 7231 1418 7238
subst 8093 8095 8037 8104 8105
= 7895 7229
= 7894 1
* 7912 1
* 7914 5
= 8110 1
+ 56 428
+ 66 1236
= 8113 1
+ 61 428
+ 2043 1236
= 8116 2044
refl 8115
law 8118
subst 8117 428 1418 1615 8119
= 8113 6287
refl 8112
law 8122
subst 8121 56 61 7993 8123
subst 8114 8115 8089 8120 8124
spec 8011 1 8017
subst 8111 8112 8089 8125 8126
= 7894 61
refl 8083
law 8129
subst 8128 6044 7912 8029 8130
subst 8108 8109 8089 8127 8131
refl 8084
law 8133
subst 8107 8083 8089 8132 8134
subst 8088 8090 8037 8106 8135
refl 8085
law 8137
subst 8087 8084 8037 8136 8138
+ 1 7895
= 7896 8140
+ 1315 8084
refl 8142
law 8143
subst 8141 1315 1308 1323 8144
subst 7904 8085 8038 8139 8145
subst 7904 8038 7907 8082 8146
subst 7904 7907 7908 8035 8147
subst 7898 115 17 7903 8148
subst 7887 6044 129 7893 8149
mp 7883 7884 8150
intro 8151
mp 7880 906 8152
intro 8153
gen 8154
mp 118 906 8155
intro 8156
dne 8157
mp 7875 906 8158
intro 8159
gen 8160
mp 133 906 8161
intro 8162
dne 8163
intro 8164
intro 8165
gen 8166
gen 8167
gen 8168
gen 8169
mp 160 7871 8170
intro 8171
+ 425 114
+ 8173 1
= 8174 135
imp 8175 86
all 8176
imp 8177 86
+ 760 129
+ 8179 1
= 8180 8173
imp 8181 86
all 8182
imp 8183 86
+ 8173 8
= 8185 135
spec 8182 8 906
+ 8179 18
= 8188 5565
+ 7888 1
= 8188 8190
= 8188 1
+ 114 425
+ 5 8193
+ 1 8194
+ 6044 115
+ 7888 5910
= 1 8197
= 8197 1
+ 7912 5565
+ 7914 7111
= 8201 1
+ 1 8193
+ 5 8203
spec 32 8193 7813
+ 425 5565
+ 5 8206
+ 760 7111
+ 17 8208
= 8209 25
= 8208 1
+ 1 8173
+ 5 8179
= 8213 8
spec 5635 114 5636
refl 8212
law 8216
subst 8214 8173 8193 8215 8217
+ 1018 8
+ 5 5763
= 8219 8220
all 8221
spec 34 425 906
spec 8222 1 8223
spec 5525 114 8224
subst 8211 8212 8203 8218 8225
refl 8207
law 8227
subst 8210 8206 8203 8226 8228
+ 7914 1
+ 17 3998
= 8230 8231
spec 7824 425 7825
spec 8232 5565 8233
subst 8202 8207 8204 8229 8234
subst 8202 8204 8195 8205 8235
+ 7912 115
+ 7914 5910
= 8238 8230
refl 8237
law 8240
subst 8239 115 5565 7207 8241
+ 1 5910
= 8197 8243
refl 8196
law 8245
subst 8244 6044 7912 8029 8246
subst 8199 8237 8200 8242 8247
subst 8199 8200 8195 8236 8248
subst 8198 8196 8195 8249 8246
+ 8193 13
+ 129 760
+ 8252 5976
= 8253 1
+ 1 7912
+ 114 8255
+ 5 7914
+ 129 8257
= 8258 1
+ 114 7912
+ 1 8260
+ 129 7914
+ 5 8262
= 8263 8
+ 129 25
= 8265 7821
spec 7270 5 7271
spec 8266 425 8267
refl 8261
law 8269
subst 8264 8260 8194 8268 8270
spec 7266 7912 7272
subst 8259 8261 8195 8271 8272
+ 425 13
+ 114 8274
+ 760 5976
+ 129 8276
= 8277 130
= 8276 1
+ 1 6044
+ 5 7888
= 8281 8
refl 8280
law 8283
subst 8282 6044 7912 8029 8284
spec 5525 5 8224
subst 8279 8280 8255 8285 8286
refl 8275
law 8288
subst 8278 8274 8255 8287 8289
+ 8252 1
+ 129 3998
= 8291 8292
= 6045 7267
all 8294
spec 23 114 906
spec 8295 425 8296
spec 8293 13 8297
subst 8254 8275 8256 8290 8298
subst 8254 8256 8195 8273 8299
+ 8193 8
+ 8252 18
= 8302 8291
refl 8301
law 8304
subst 8303 8 13 5998 8305
+ 1 18
= 8188 8307
refl 8185
law 8309
subst 8308 8173 8193 8215 8310
subst 8192 8301 8251 8306 8311
subst 8192 8251 8195 8300 8312
subst 8192 8195 8196 8250 8313
subst 8191 115 17 7903 8314
subst 8189 6044 129 7893 8315
mp 8186 8187 8316
intro 8317
mp 8184 906 8318
intro 8319
gen 8320
mp 118 906 8321
intro 8322
dne 8323
mp 8178 906 8324
intro 8325
gen 8326
mp 133 906 8327
intro 8328
dne 8329
intro 8330
intro 8331
gen 8332
gen 8333
gen 8334
gen 8335
mp 147 8172 8336
intro 8337
= 7264 17
spec 3995 8 906
+ 425 18
= 8341 1
= 8341 13
= 1 7795
refl 5910
law 8345
subst 8344 5910 114 906 8346
subst 2851 114 5910 8347 2853
+ 1 7111
+ 7795 5
= 1 8350
= 8350 1
+ 17 425
+ 8353 5
= 8354 1
+ 5 4129
spec 32 129 7813
+ 17 6044
= 8358 25
spec 5291 1 5292
refl 7265
law 8361
subst 8359 130 4129 8360 8362
+ 8353 1
+ 17 3993
= 8364 8365
spec 7824 129 7825
spec 8366 1 8367
subst 8355 7265 8356 8363 8368
subst 8355 8356 8349 8357 8369
= 8350 13
spec 5291 5 5292
refl 6033
law 8373
subst 8371 5910 7111 8372 8374
subst 8352 7845 8349 8370 8375
subst 8351 6033 8349 8376 8374
+ 129 13
+ 425 5976
= 8379 1
+ 5 7795
= 8381 8
refl 8243
law 8383
subst 8382 5910 7111 8372 8384
spec 5526 1 5527
spec 7269 5 8386
subst 8380 8243 8349 8385 8387
= 8341 3993
refl 7264
law 8390
subst 8389 8 13 5998 8391
subst 8342 8378 8349 8388 8392
subst 8342 8349 6033 8377 8393
subst 8343 5910 114 8348 8394
subst 8342 115 17 7903 8395
mp 8339 8340 8396
intro 8397
mp 3997 906 8398
intro 8399
gen 8400
mp 118 906 8401
intro 8402
dne 8403
mp 6419 906 8404
intro 8405
gen 8406
mp 118 906 8407
intro 8408
dne 8409
intro 8410
intro 8411
gen 8412
gen 8413
gen 8414
mp 128 8338 8415
intro 8416
= 5101 1
spec 108 0 906
= 6473 1
subst 8420 5 1 906 5103
mp 8418 8419 8421
intro 8422
intro 8423
gen 8424
gen 8425
mp 113 8417 8426
intro 8427
spec 102 1 906
mp 3 8429 3808
intro 8430
gen 8431
mp 105 8428 8432
intro 8433
= 2829 1
spec 97 0 906
mp 8435 8436 6524
intro 8437
gen 8438
mp 100 8434 8439
intro 8440
* 1 0
= 8442 0
spec 92 0 906
mul0 1
law 8445
mp 8443 8444 8446
intro 8447
gen 8448
mp 95 8441 8449
intro 8450
spec 87 51 906
mp 53 8452 7178
intro 8453
gen 8454
mp 90 8451 8455
intro 8456
* 66 195
* 17 223
= 8458 8459
imp 81 8460
all 8461
* 56 0
* 5 8442
= 8463 8464
ind 81
* 66 0
= 8467 1
= 3605 67
= 1 4659
refl 8442
law 8471
subst 8470 8442 0 8446 8472
refl 4659
law 8474
subst 8469 0 8442 8473 8475
= 1 3605
mul0 5
law 8478
subst 8477 4659 0 8479 8475
subst 2810 4659 8464 8476 8480
mul0 56
law 8482
subst 8468 0 8464 8481 8483
mp 8465 8466 8484
* 528 6
= 8486 1
+ 79 66
* 528 5
+ 8489 528
= 8490 1
+ 80 66
* 114 66
+ 8493 528
= 8494 1
+ 56 5
* 17 8496
+ 66 17
* 114 8498
= 8499 308
= 1 7085
mulS 5 1
law 8502
refl 223
law 8504
subst 8501 223 8496 8503 8505
refl 8497
law 8507
subst 8500 8496 223 8506 8508
= 1 8499
* 114 287
+ 8493 308
= 8511 8512
* 129 8
+ 459 461
= 8514 8515
all 8516
spec 71 17 906
spec 8517 56 8518
spec 8513 5 8519
subst 8510 8497 8492 8520 8508
subst 8495 8497 8459 8509 8521
+ 1 528
= 8490 8523
refl 8488
law 8525
subst 8524 79 80 906 8526
subst 8491 8492 8459 8522 8527
mulS 66 1
law 8529
subst 8487 8488 8459 8528 8530
intro 8531
gen 8532
mp 8462 8485 8533
gen 8534
gen 8535
mp 84 8457 8536
intro 8537
* 6008 5
= 8539 1
* 1 18
* 5 6008
= 8542 1
+ 1817 61
+ 1311 2043
= 8545 1
+ 67 61
+ 150 2043
= 8548 690
spec 63 1 906
spec 62 5 8550
refl 8547
law 8552
subst 8549 61 56 8551 8553
= 8545 7176
spec 62 17 8550
refl 8544
law 8557
subst 8555 1817 67 8556 8558
subst 8546 8547 74 8554 8559
* 5 115
+ 1311 56
= 8561 8562
spec 70 17 7185
spec 8563 5 8564
subst 8543 8544 74 8560 8565
* 6008 1
* 1 6008
= 8567 8568
spec 63 18 906
spec 8569 1 8570
subst 8540 8541 74 8566 8571
gen 8572
gen 8573
gen 8574
mp 78 8538 8575
intro 8576
* 17 7327
+ 66 222
= 8578 8579
imp 69 8580
all 8581
* 5 2829
+ 56 4659
= 8583 8584
ind 69
* 17 5101
= 8587 1
= 66 1
+ 56 0
+ 66 0
= 8591 287
refl 8590
law 8593
subst 8592 0 4659 8480 8594
= 1 8591
add0 56
law 8597
subst 8596 8590 56 8598 8594
subst 8589 8590 8584 8595 8599
= 8587 67
refl 8583
law 8602
subst 8601 2829 1 6524 8603
subst 8588 56 8584 8600 8604
mp 8585 8586 8605
* 114 7342
= 8607 1
* 17 9
* 114 7340
= 8610 1
+ 65 17
* 114 18
+ 8613 114
= 8614 1
+ 68 17
+ 528 150
+ 8617 114
= 8618 1
+ 67 17
+ 66 8620
+ 150 114
+ 528 8622
= 8623 529
mulS 17 1
law 8625
subst 7003 222 8620 8626 7005
refl 8621
law 8628
subst 8624 8620 222 8627 8629
+ 8617 1
+ 528 690
= 8631 8632
+ 2929 1
+ 586 8
= 8634 8635
all 8636
spec 23 66 906
spec 8637 67 8638
spec 8633 17 8639
subst 8619 8621 8579 8630 8640
= 8614 5565
refl 8612
law 8643
subst 8642 65 68 906 8644
subst 8615 8616 8579 8641 8645
mulS 17 8
law 8647
subst 8611 8612 8579 8646 8648
= 8607 308
refl 8578
law 8651
subst 8650 7327 9 7345 8652
subst 8608 8609 8579 8649 8653
intro 8654
gen 8655
mp 8582 8606 8656
gen 8657
gen 8658
mp 72 8577 8659
intro 8660
* 195 5
= 223 8662
imp 62 8663
all 8664
= 8442 48
ind 62
= 4659 1
subst 8668 0 48 2861 8446
mp 8666 8667 8669
= 7085 1
= 8498 1
+ 61 5
* 6 17
= 1 8674
spec 59 1 906
spec 58 5 8676
refl 8662
law 8678
subst 8675 8662 8673 8677 8679
= 8498 42
refl 8496
law 8682
subst 8681 56 61 906 8683
subst 8672 8673 8662 8680 8684
subst 8671 8496 8662 8685 8503
intro 8686
gen 8687
mp 8665 8670 8688
gen 8689
mp 64 8661 8690
intro 8691
* 6 195
+ 223 195
= 8693 8694
imp 58 8695
all 8696
+ 8442 0
= 6769 8698
ind 58
= 6773 1
+ 4659 0
= 1 8702
add0 8442
law 8704
refl 8698
law 8706
subst 8703 8698 8442 8705 8707
subst 2810 8442 8698 8708 8473
subst 8701 0 8698 8709 6777
mp 8699 8700 8710
* 170 6
= 8712 1
+ 4028 170
= 8714 1
+ 57 6
+ 66 5
+ 8717 170
= 8718 1
+ 57 5
s 8720
+ 8717 17
s 8722
= 8723 1
+ 8496 1
s 8725
+ 8498 5
s 8727
= 8728 1
+ 8496 195
+ 8498 6
= 8731 7613
refl 8730
law 8733
subst 8732 8496 223 8506 8734
= 1 8731
addS 8496 1
law 8737
subst 8736 8730 8726 8738 8734
subst 8729 8730 8694 8735 8739
= 8723 195
+ 8717 1
+ 287 5
= 8742 8743
+ 3799 1
+ 529 5
= 8745 8746
all 8747
spec 29 56 906
spec 8748 1 8749
spec 8744 5 8750
refl 8721
law 8752
subst 8741 8720 8725 8751 8753
subst 8724 8726 8694 8740 8754
addS 57 5
law 8756
subst 8719 8721 8694 8755 8757
= 8714 7617
subst 8759 55 57 906 6904
subst 8715 8716 8694 8758 8760
mulS 6 1
law 8762
subst 8713 6902 8694 8761 8763
intro 8764
gen 8765
mp 8697 8711 8766
gen 8767
mp 60 8692 8768
intro 8769
= 7174 1
+ 8442 1
+ 4659 5
= 8773 1
= 8773 13
refl 8772
law 8776
subst 8775 8442 0 8446 8777
subst 8774 2 1 3808 8778
mulS 1 0
law 8780
subst 8771 8772 1 8779 8781
gen 8782
mp 54 8770 8783
intro 8784
* 0 195
= 8786 0
imp 49 8787
all 8788
* 0 0
= 8790 0
ind 49
mul0 0
law 8793
mp 8791 8792 8794
* 0 6
= 8796 1
+ 48 0
+ 807 0
= 8799 1
add0 48
law 8801
subst 8800 48 0 906 8802
mulS 0 1
law 8804
subst 8797 8798 0 8803 8805
intro 8806
gen 8807
mp 8789 8795 8808
mp 50 8785 8809
intro 8810
= 115 25
imp 8812 2923
= 130 8
imp 8814 3859
all 8815
spec 40 17 906
spec 8816 5 8817
spec 8813 1 8818
= 137 1
= 5534 1
spec 14 5 6515
subst 8821 13 8 8822 906
subst 8820 42 8 8823 5568
mp 36 8819 8824
intro 8825
gen 8826
gen 8827
gen 8828
mp 47 8811 8829
intro 8830
+ 17 195
= 8832 7327
imp 8833 37
imp 38 8834
all 8835
= 5101 2829
imp 8837 106
ind 38
subst 8420 2829 1 6524 906
subst 602 5101 1 8840 7631
intro 8841
mp 8838 8839 8842
= 7694 9
inj 25 8
law 8845
+ 114 6
= 8847 1
subst 8848 7327 9 7345 906
= 1 8847
addS 17 1
law 8851
refl 8832
law 8853
subst 8850 8832 7694 8852 8854
subst 7697 8832 9 8849 8855
mp 8844 8846 8856
mp 36 906 8857
intro 8858
intro 8859
gen 8860
mp 8836 8843 8861
gen 8862
gen 8863
mp 41 8831 8864
intro 8865
+ 114 18
= 8867 1
+ 6008 5
= 8869 1
+ 5976 1
+ 6099 1
+ 17 115
= 8872 8873
spec 7824 17 7825
spec 8874 1 8875
= 8869 13
spec 5566 5 5567
refl 19
law 8879
subst 8877 18 5976 8878 8880
subst 8870 8871 31 8876 8881
= 1 8869
+ 6008 1
+ 114 25
= 8884 8885
= 6033 7264
all 8887
spec 23 17 906
spec 8888 5 8889
spec 8886 1 8890
subst 8883 19 20 8891 8880
subst 8868 19 31 8882 8892
gen 8893
gen 8894
gen 8895
mp 35 8866 8896
intro 8897
+ 17 13
+ 137 17
= 1 8900
spec 8888 1 8889
spec 7823 5 8902
refl 26
law 8904
subst 8901 26 8899 8903 8905
= 8867 115
refl 20
law 8908
subst 8907 8 13 5998 8909
subst 8868 8899 26 8906 8910
subst 8870 20 26 8911 8891
gen 8912
gen 8913
gen 8914
mp 30 8898 8915
intro 8916
+ 18 195
+ 17 7327
= 8918 8919
imp 21 8920
all 8921
+ 8 0
+ 5 2829
= 8923 8924
ind 21
+ 18 0
= 8927 1
= 18 25
= 1 5101
refl 2829
law 8931
subst 8930 2829 1 6524 8932
refl 8
law 8934
subst 8929 1 2829 8933 8935
add0 8
law 8937
subst 8928 8 8924 8936 8938
mp 8925 8926 8939
+ 6008 6
= 8941 1
s 19
s 8869
= 8944 1
s 20
s 8867
= 8947 1
+ 17 9
+ 114 7340
= 8950 115
refl 8949
law 8952
subst 8951 9 7327 7348 8953
= 1 8950
addS 17 8
law 8956
subst 8955 8949 8946 8957 8953
subst 8948 8949 8919 8954 8958
= 8944 195
refl 8943
law 8961
subst 8960 19 20 906 8962
subst 8945 8946 8919 8959 8963
addS 18 1
law 8965
subst 8942 8943 8919 8964 8966
intro 8967
gen 8968
mp 8922 8940 8969
gen 8970
gen 8971
mp 24 8917 8972
intro 8973
+ 195 5
= 7327 8975
imp 14 8976
all 8977
= 2829 2
ind 14
= 1 6034
refl 2
law 8982
subst 8981 2 1 3808 8983
subst 8418 1 2 8984 6524
mp 8979 8980 8985
s 13
+ 6 17
= 1 8988
spec 11 1 906
spec 10 5 8990
refl 8975
law 8992
subst 8989 8975 8987 8991 8993
= 7340 195
refl 9
law 8996
subst 8995 8 13 906 8997
subst 7341 8987 8975 8994 8998
subst 7625 9 8975 8999 7345
intro 9000
gen 9001
mp 8978 8986 9002
gen 9003
mp 16 8974 9004
intro 9005
+ 6 195
s 7327
= 9007 9008
imp 10 9009
all 9010
+ 195 0
= 9012 6521
ind 10
+ 6 0
= 9015 1
subst 7566 1 2829 8933 7588
add0 195
law 9018
subst 9016 195 6521 9017 9019
mp 9013 9014 9020
+ 170 6
= 9022 1
s 7
s 7626
= 9025 1
s 9
s 7340
= 9028 195
refl 9027
law 9030
subst 9029 9 7327 7348 9031
= 9025 195
refl 9024
law 9034
subst 9033 7 9 906 9035
subst 9026 9027 9008 9032 9036
addS 6 1
law 9038
subst 9023 9024 9008 9037 9039
intro 9040
gen 9041
mp 9011 9021 9042
gen 9043
mp 12 9006 9044
intro 9045
+ 0 195
= 9047 195
imp 3 9048
all 9049
+ 0 0
= 9051 0
ind 3
add0 0
law 9054
mp 9052 9053 9055
+ 0 6
= 9057 1
s 2
s 6034
= 9060 195
refl 9059
law 9062
subst 9061 2 1 906 9063
addS 0 1
law 9065
subst 9058 9059 195 9064 9066
intro 9067
gen 9068
mp 9050 9056 9069
mp 4 9046 9070"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∃ n4 : Nat, ((n0 * n4) = n3)) ∧ ((∃ n4 : Nat, ((n1 * n4) = n3)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 * n5) = n4)) → ((∃ n5 : Nat, ((n1 * n5) = n4)) → (∃ n5 : Nat, ((n3 * n5) = n4))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (∃ n3 : Nat, ((n0 * n3) = n2)))))) :=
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
