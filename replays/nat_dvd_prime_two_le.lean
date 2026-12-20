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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 34 35
imp 35 34
imp 37 7
imp 36 38
imp 39 7
imp 30 40
imp 26 41
all 42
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
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
= 7 5
imp 117 89
all 118
imp 119 89
imp 120 89
all 121
s 17
+ 123 1
= 124 5
imp 125 89
all 126
imp 127 89
imp 94 89
imp 128 129
all 130
all 131
= 1 5
= 59 17
imp 134 89
all 135
imp 136 89
imp 133 137
imp 137 133
hyp
= 1 51
imp 141 89
= 59 102
imp 143 89
all 144
imp 145 89
= 1 17
imp 142 147
imp 146 148
s 51
+ 150 1
= 151 17
imp 152 89
all 153
imp 154 89
all 149
imp 156 89
imp 155 157
mp 156 140 140
intro 159
intro 160
mp 158 140 161
intro 162
dne 163
spec 149 1 164
mp 137 165 140
= 51 1
= 151 5
imp 168 89
all 169
imp 170 89
imp 167 89
imp 171 172
spec 131 51 140
spec 173 1 174
mp 171 175 140
refl 1
law 177
subst 133 1 51 140 178
mp 167 176 179
intro 180
mp 142 166 181
intro 182
mp 139 140 183
= 70 5
imp 185 89
all 186
imp 187 89
spec 92 1 140
subst 188 1 5 140 189
intro 190
mp 138 184 191
intro 192
intro 193
intro 194
gen 195
gen 196
intro 197
= 124 17
imp 199 89
all 200
imp 201 89
spec 121 5 140
= 8 17
imp 204 89
all 205
imp 206 89
s 102
+ 208 1
= 209 17
imp 210 89
all 211
imp 212 89
= 209 5
imp 214 89
all 215
imp 216 89
imp 98 217
imp 213 218
v n4
s 220
+ 221 1
= 222 17
imp 223 89
all 224
imp 225 89
= 222 5
imp 227 89
all 228
imp 229 89
imp 98 230
imp 226 231
all 232
spec 115 6 140
spec 233 1 234
spec 219 5 235
mp 128 236 140
spec 100 1 140
spec 99 5 238
refl 5
law 240
subst 147 5 1 140 241
mp 133 239 242
mp 207 237 243
mp 202 203 244
intro 245
intro 246
gen 247
gen 248
mp 132 198 249
intro 250
s 1
= 252 0
nz 1
law 254
+ 5 252
+ 5 0
= 256 257
+ 1 6
+ 1 0
= 259 260
= 6 0
imp 261 262
+ 1 123
= 264 13
= 123 5
imp 265 266
all 267
spec 46 252 140
spec 268 0 269
spec 263 5 270
+ 17 6
= 272 1
+ 123 5
= 274 1
+ 17 0
= 1 276
add0 5
law 278
refl 257
law 280
subst 277 257 5 279 281
subst 275 5 257 282 140
+ 51 13
= 1 274
+ 51 5
+ 286 1
+ 51 17
+ 288 5
= 289 1
+ 51 8
+ 51 18
+ 51 1
= 292 293
= 25 42
spec 15 5 140
spec 295 1 296
refl 291
law 298
subst 294 8 13 297 299
+ 288 1
+ 51 25
= 301 302
= 287 291
all 304
spec 23 51 140
spec 305 5 306
spec 303 1 307
subst 290 291 284 300 308
= 274 13
= 123 1
+ 5 51
spec 295 51 296
+ 17 51
= 1 314
= 314 1
s 257
s 276
= 318 252
refl 317
law 320
subst 319 257 5 279 321
addS 5 0
law 323
subst 316 317 6 322 324
refl 312
law 326
subst 315 312 6 325 327
subst 311 312 286 313 328
refl 7
law 330
subst 310 6 286 329 331
subst 275 287 284 309 332
subst 285 7 284 333 331
+ 5 293
+ 17 286
= 336 1
+ 17 293
= 338 302
+ 102 8
+ 5 103
= 340 341
all 342
spec 34 5 140
spec 343 51 344
spec 339 1 345
subst 337 291 284 300 346
= 272 25
= 6 1
+ 1 51
spec 15 1 140
spec 14 51 351
= 1 312
= 312 1
s 260
= 317 252
add0 1
law 357
refl 355
law 359
subst 356 260 1 358 360
addS 1 0
law 362
subst 354 355 252 361 363
refl 350
law 365
subst 353 350 252 364 366
subst 349 350 293 352 367
refl 256
law 369
subst 348 252 293 368 370
subst 273 335 284 347 371
subst 273 284 7 334 372
subst 273 7 257 283 373
mp 258 271 374
mp 253 255 375
mp 89 140 376
intro 377
gen 378
mp 119 140 379
intro 380
dne 381
intro 382
gen 383
mp 122 251 384
intro 385
+ 220 1
= 387 17
imp 388 89
all 389
imp 390 89
v n5
+ 392 1
= 393 102
imp 394 89
all 395
imp 396 89
+ 220 8
= 398 17
spec 395 8 140
+ 392 18
= 401 1
= 1 102
+ 220 5
= 1 404
refl 103
law 406
subst 405 103 17 140 407
refl 17
law 409
subst 403 17 103 408 410
= 401 13
= 1 220
+ 392 17
= 1 414
refl 404
law 416
subst 415 404 102 140 417
refl 102
law 419
subst 413 102 404 418 420
+ 5 220
+ 1 422
+ 404 1
+ 414 5
= 1 425
= 425 1
+ 422 1
+ 17 392
+ 429 5
= 430 1
+ 1 220
+ 5 432
spec 343 1 344
spec 32 220 434
+ 5 387
+ 392 5
+ 17 437
= 438 25
+ 1 392
= 393 440
spec 15 220 140
spec 441 1 442
refl 436
law 444
subst 439 387 432 443 445
+ 429 1
+ 17 393
= 447 448
+ 102 5
+ 450 1
= 451 340
all 452
spec 23 5 140
spec 453 220 454
spec 449 1 455
subst 431 436 433 446 456
subst 431 433 423 435 457
= 425 13
spec 441 5 442
refl 424
law 461
subst 459 404 422 460 462
subst 427 428 423 458 463
subst 426 424 423 464 462
+ 220 13
+ 5 17
+ 392 467
= 468 1
+ 1 404
+ 5 414
= 471 8
refl 470
law 473
subst 472 404 422 460 474
+ 392 8
+ 5 393
= 476 477
v n6
+ 479 8
+ 479 1
+ 5 481
= 480 482
all 483
spec 34 220 140
spec 484 1 485
spec 478 5 486
subst 469 470 423 475 487
= 401 393
refl 398
law 490
subst 489 8 13 297 491
subst 402 466 423 488 492
subst 402 423 424 465 493
subst 412 404 102 421 494
subst 402 103 17 411 495
mp 399 400 496
intro 497
mp 397 140 498
intro 499
gen 500
mp 106 140 501
intro 502
dne 503
mp 391 140 504
intro 505
gen 506
mp 106 140 507
intro 508
dne 509
intro 510
intro 511
gen 512
gen 513
gen 514
mp 116 386 515
intro 516
= 257 1
spec 96 0 140
= 276 1
subst 520 5 1 140 279
mp 518 519 521
intro 522
intro 523
gen 524
gen 525
mp 101 517 526
intro 527
spec 90 51 140
spec 53 1 140
mp 53 529 530
intro 531
gen 532
mp 93 528 533
intro 534
* 69 252
* 5 252
* 17 537
= 536 538
imp 84 539
all 540
* 59 0
* 1 0
* 5 543
= 542 544
ind 84
* 69 0
= 547 1
= 0 1
* 5 0
* 17 0
= 551 70
= 1 550
mul0 1
law 554
refl 543
law 556
subst 553 543 0 555 557
refl 550
law 559
subst 552 0 543 558 560
= 1 551
mul0 5
law 563
subst 562 550 0 564 560
subst 549 550 544 561 565
mul0 59
law 567
subst 548 0 544 566 568
mp 545 546 569
* 102 17
* 571 6
= 572 1
+ 82 69
* 571 5
+ 575 571
= 576 1
+ 83 69
* 102 69
+ 579 571
= 580 1
+ 59 5
* 17 582
+ 69 17
* 102 584
* 102 1
= 585 586
* 17 6
= 1 588
mulS 5 1
law 590
refl 537
law 592
subst 589 537 582 591 593
refl 583
law 595
subst 587 582 537 594 596
= 1 585
+ 69 1
* 102 599
+ 579 586
= 600 601
* 220 8
* 220 5
* 220 1
+ 604 605
= 603 606
all 607
spec 74 17 140
spec 608 59 609
spec 602 5 610
subst 598 583 578 611 596
subst 581 583 538 597 612
+ 1 571
= 576 614
refl 574
law 616
subst 615 82 83 140 617
subst 577 578 538 613 618
mulS 69 1
law 620
subst 573 574 538 619 621
intro 622
gen 623
mp 541 570 624
gen 625
gen 626
mp 87 535 627
intro 628
+ 102 17
* 630 5
= 631 1
* 1 18
* 5 630
= 634 1
* 1 17
+ 636 64
* 5 102
* 5 17
+ 638 639
= 640 1
+ 70 64
* 102 5
+ 643 639
+ 643 1
= 644 645
spec 66 1 140
spec 65 5 647
refl 642
law 649
subst 646 64 59 648 650
+ 1 639
= 640 652
spec 65 17 647
refl 637
law 655
subst 653 636 70 654 656
subst 641 642 77 651 657
* 5 103
+ 638 59
= 659 660
spec 74 1 140
spec 73 17 662
spec 661 5 663
subst 635 637 77 658 664
* 630 1
* 1 630
= 666 667
spec 66 18 140
spec 668 1 669
subst 632 633 77 665 670
gen 671
gen 672
gen 673
mp 81 629 674
intro 675
* 17 256
* 17 252
+ 69 678
= 677 679
imp 72 680
all 681
* 5 260
+ 59 550
= 683 684
ind 72
* 17 257
= 687 1
= 69 1
+ 59 0
+ 69 0
= 691 599
refl 690
law 693
subst 692 0 550 565 694
= 1 691
add0 59
law 697
subst 696 690 59 698 694
subst 689 690 684 695 699
= 687 70
refl 683
law 702
subst 701 260 1 358 703
subst 688 59 684 700 704
mp 685 686 705
* 102 272
= 707 1
* 17 9
s 18
* 102 710
= 711 1
+ 68 17
* 102 18
+ 714 102
= 715 1
+ 71 17
+ 571 643
+ 718 102
= 719 1
+ 70 17
+ 69 721
+ 643 102
+ 571 723
+ 571 1
= 724 725
* 102 6
= 1 727
mulS 17 1
law 729
refl 678
law 731
subst 728 678 721 730 732
refl 722
law 734
subst 726 721 678 733 735
+ 718 1
+ 571 645
= 737 738
* 220 102
+ 740 5
+ 741 1
+ 740 8
= 742 743
all 744
spec 23 69 140
spec 745 70 746
spec 739 17 747
subst 720 722 679 736 748
+ 1 102
= 715 750
refl 713
law 752
subst 751 68 71 140 753
subst 716 717 679 749 754
mulS 17 8
law 756
subst 712 713 679 755 757
= 707 586
addS 5 1
law 760
refl 677
law 762
subst 759 256 9 761 763
subst 708 709 679 758 764
intro 765
gen 766
mp 682 706 767
gen 768
gen 769
mp 75 676 770
intro 771
* 252 5
= 537 773
imp 65 774
all 775
= 543 48
ind 65
= 550 1
* 0 5
= 1 780
spec 49 1 140
refl 48
law 783
subst 781 48 0 782 784
subst 779 0 48 785 555
mp 777 778 786
= 588 1
= 584 1
+ 64 5
* 6 17
= 1 791
spec 62 1 140
spec 61 5 793
refl 773
law 795
subst 792 773 790 794 796
= 584 42
refl 582
law 799
subst 798 59 64 140 800
subst 789 790 773 797 801
subst 788 582 773 802 591
intro 803
gen 804
mp 776 787 805
gen 806
mp 67 772 807
intro 808
* 6 252
+ 537 252
= 810 811
imp 61 812
all 813
* 252 0
+ 543 0
= 815 816
ind 61
* 6 0
= 819 1
+ 550 0
= 1 821
add0 543
law 823
refl 816
law 825
subst 822 816 543 824 826
subst 549 543 816 827 558
mul0 252
law 829
subst 820 0 816 828 830
mp 817 818 831
* 123 6
= 833 1
+ 58 6
* 123 5
+ 836 123
= 837 1
+ 60 6
+ 69 5
+ 840 123
= 841 1
+ 60 5
s 843
+ 840 17
s 845
= 846 1
+ 582 1
s 848
+ 584 5
s 850
= 851 1
+ 582 252
+ 584 6
= 854 259
refl 853
law 856
subst 855 582 537 594 857
= 1 854
addS 582 1
law 860
subst 859 853 849 861 857
subst 852 853 811 858 862
= 846 252
+ 840 1
+ 599 5
= 865 866
+ 571 5
+ 868 1
+ 725 5
= 869 870
all 871
spec 29 59 140
spec 872 1 873
spec 867 5 874
refl 844
law 876
subst 864 843 848 875 877
subst 847 849 811 863 878
addS 60 5
law 880
subst 842 844 811 879 881
= 837 264
refl 835
law 884
subst 883 58 60 140 885
subst 838 839 811 882 886
mulS 6 1
law 888
subst 834 835 811 887 889
intro 890
gen 891
mp 814 832 892
gen 893
mp 63 809 894
intro 895
* 51 252
= 897 252
imp 56 898
all 899
* 51 0
= 901 0
ind 56
mul0 51
law 904
mp 902 903 905
* 51 6
= 907 1
+ 55 51
* 51 5
+ 910 51
= 911 1
+ 55 0
s 913
+ 910 0
s 915
= 916 1
s 55
s 910
= 919 252
refl 918
law 921
subst 920 55 1 140 922
= 916 252
add0 55
law 925
refl 914
law 927
subst 924 913 55 926 928
subst 917 918 252 923 929
addS 55 0
law 931
subst 912 914 252 930 932
mulS 51 1
law 934
subst 908 909 252 933 935
intro 936
gen 937
mp 900 906 938
mp 57 896 939
intro 940
* 5 51
= 942 1
+ 543 1
+ 550 5
= 945 1
spec 3 1 140
= 945 13
refl 944
law 949
subst 948 543 0 555 950
subst 946 2 1 947 951
mulS 1 0
law 953
subst 943 944 1 952 954
gen 955
mp 54 941 956
intro 957
* 0 252
= 959 0
imp 49 960
all 961
* 0 0
= 963 0
ind 49
mul0 0
law 966
mp 964 965 967
* 0 6
= 969 1
+ 48 0
+ 780 0
= 972 1
add0 48
law 974
subst 973 48 0 140 975
mulS 0 1
law 977
subst 970 971 0 976 978
intro 979
gen 980
mp 962 968 981
mp 50 958 982
intro 983
= 103 25
= 102 17
imp 985 986
= 387 8
= 220 5
imp 988 989
all 990
spec 40 17 140
spec 991 5 992
spec 987 1 993
= 450 1
+ 5 102
= 996 1
spec 14 5 351
subst 997 13 8 998 140
= 103 750
spec 15 17 140
spec 1000 1 1001
subst 995 42 8 999 1002
mp 36 994 1003
intro 1004
gen 1005
gen 1006
gen 1007
mp 47 984 1008
intro 1009
+ 17 252
= 1011 256
imp 1012 37
imp 38 1013
all 1014
= 257 260
imp 1016 94
ind 38
= 17 1
subst 520 260 1 358 140
subst 1019 257 1 1020 282
intro 1021
mp 1017 1018 1022
s 25
= 1024 9
inj 25 8
law 1026
s 450
= 1028 1
+ 102 6
= 1030 1
subst 1031 256 9 761 140
= 1 1030
addS 17 1
law 1034
refl 1011
law 1036
subst 1033 1011 1024 1035 1037
subst 1029 1011 9 1032 1038
mp 1025 1027 1039
mp 36 140 1040
intro 1041
intro 1042
gen 1043
mp 1015 1023 1044
gen 1045
gen 1046
mp 41 1010 1047
intro 1048
+ 102 18
= 1050 1
+ 630 5
= 1052 1
+ 467 1
+ 17 102
+ 1055 1
+ 17 103
= 1056 1057
spec 453 17 454
spec 1058 1 1059
= 1052 13
spec 1000 5 1001
refl 19
law 1063
subst 1061 18 467 1062 1064
subst 1053 1054 31 1060 1065
= 1 1052
+ 630 1
+ 102 25
= 1068 1069
= 424 398
all 1071
spec 23 17 140
spec 1072 5 1073
spec 1070 1 1074
subst 1067 19 20 1075 1064
subst 1051 19 31 1066 1076
gen 1077
gen 1078
gen 1079
mp 35 1049 1080
intro 1081
+ 17 13
+ 450 17
= 1 1084
spec 1072 1 1073
spec 452 5 1086
refl 26
law 1088
subst 1085 26 1083 1087 1089
= 1050 103
refl 20
law 1092
subst 1091 8 13 297 1093
subst 1051 1083 26 1090 1094
subst 1053 20 26 1095 1075
gen 1096
gen 1097
gen 1098
mp 30 1082 1099
intro 1100
+ 18 252
+ 17 256
= 1102 1103
imp 21 1104
all 1105
+ 8 0
+ 5 260
= 1107 1108
ind 21
+ 18 0
= 1111 1
= 18 25
= 1 257
refl 260
law 1115
subst 1114 260 1 358 1116
refl 8
law 1118
subst 1113 1 260 1117 1119
add0 8
law 1121
subst 1112 8 1108 1120 1122
mp 1109 1110 1123
+ 630 6
= 1125 1
s 19
s 1052
= 1128 1
s 20
s 1050
= 1131 1
+ 17 9
+ 102 710
= 1134 103
= 1 272
subst 1136 256 9 761 370
refl 1133
law 1138
subst 1135 9 256 1137 1139
= 1 1134
addS 17 8
law 1142
subst 1141 1133 1130 1143 1139
subst 1132 1133 1103 1140 1144
= 1128 252
refl 1127
law 1147
subst 1146 19 20 140 1148
subst 1129 1130 1103 1145 1149
addS 18 1
law 1151
subst 1126 1127 1103 1150 1152
intro 1153
gen 1154
mp 1106 1124 1155
gen 1156
gen 1157
mp 24 1101 1158
intro 1159
+ 252 5
= 256 1161
imp 14 1162
all 1163
= 260 2
ind 14
+ 0 5
= 1 1167
refl 2
law 1169
subst 1168 2 1 947 1170
subst 518 1 2 1171 358
mp 1165 1166 1172
= 710 1
s 13
+ 6 17
= 1 1176
spec 11 1 140
spec 10 5 1178
refl 1161
law 1180
subst 1177 1161 1175 1179 1181
= 710 252
refl 9
law 1184
subst 1183 8 13 140 1185
subst 1174 1175 1161 1182 1186
subst 273 9 1161 1187 761
intro 1188
gen 1189
mp 1164 1173 1190
gen 1191
mp 16 1160 1192
intro 1193
+ 6 252
s 256
= 1195 1196
imp 10 1197
all 1198
+ 252 0
= 1200 355
ind 10
+ 6 0
= 1203 1
= 6 252
refl 252
law 1206
subst 1205 1 260 1117 1207
add0 252
law 1209
subst 1204 252 355 1208 1210
mp 1201 1202 1211
+ 123 6
= 1213 1
s 7
s 274
= 1216 1
s 9
s 710
= 1219 252
refl 1218
law 1221
subst 1220 9 256 1137 1222
= 1216 252
refl 1215
law 1225
subst 1224 7 9 140 1226
subst 1217 1218 1196 1223 1227
addS 6 1
law 1229
subst 1214 1215 1196 1228 1230
intro 1231
gen 1232
mp 1199 1212 1233
gen 1234
mp 12 1194 1235
intro 1236
+ 0 252
= 1238 252
imp 3 1239
all 1240
+ 0 0
= 1242 0
ind 3
add0 0
law 1245
mp 1243 1244 1246
+ 0 6
= 1248 1
s 2
s 1167
= 1251 252
refl 1250
law 1253
subst 1252 2 1 140 1254
addS 0 1
law 1256
subst 1249 1250 252 1255 1257
intro 1258
gen 1259
mp 1241 1247 1260
mp 4 1237 1261"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (n1 = n0)) → (((n1 = n0) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (((∃ n2 : Nat, ((n1 * n2) = n0)) → (n1 = n0)) ∧ ((n1 = n0) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) :=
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
