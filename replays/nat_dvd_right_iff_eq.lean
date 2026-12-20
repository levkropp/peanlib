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
  peanis_table% "v n3
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
* 9 1
= 10 3
imp 11 5
all 12
imp 13 5
imp 8 14
imp 14 8
imp 16 5
imp 15 17
imp 18 5
all 19
= 3 1
imp 20 21
imp 21 20
imp 23 5
imp 22 24
imp 25 5
all 26
all 27"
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
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
* 127 17
+ 133 1
* 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
= 7 5
imp 146 89
all 147
imp 148 89
imp 149 89
all 150
= 1 0
imp 152 89
s 1
= 5 154
imp 155 89
all 156
imp 157 89
imp 153 158
all 159
imp 104 89
s 17
+ 162 1
= 163 5
imp 164 89
all 165
imp 166 89
imp 161 167
imp 108 168
all 169
all 170
= 8 17
imp 172 89
all 173
imp 174 89
imp 175 104
imp 108 176
all 177
all 178
+ 51 1
= 180 5
imp 181 89
all 182
imp 183 89
= 25 69
imp 185 89
all 186
imp 187 89
imp 184 188
all 189
all 190
= 70 5
imp 192 89
all 193
imp 194 89
imp 153 108
imp 195 196
all 197
all 198
= 48 5
imp 200 89
all 201
imp 202 89
imp 203 152
all 204
= 59 17
imp 206 89
all 207
imp 208 89
imp 209 104
imp 195 210
all 211
all 212
* 112 1
= 214 5
imp 215 89
all 216
imp 217 89
imp 218 195
imp 195 218
imp 220 89
imp 219 221
imp 222 89
all 223
imp 104 224
imp 224 104
hyp
= 59 112
imp 228 89
all 229
imp 230 89
= 17 1
imp 231 232
imp 218 233
spec 212 5 227
spec 234 1 235
imp 195 92
imp 92 195
imp 238 89
imp 237 239
spec 223 1 227
mp 238 227 227
intro 242
intro 243
mp 240 241 244
intro 245
dne 246
spec 92 1 227
mp 92 247 248
mp 195 236 249
= 70 17
imp 251 89
all 252
imp 253 89
imp 254 209
imp 209 254
imp 256 89
imp 255 257
spec 223 5 227
mp 255 227 227
intro 260
intro 261
mp 258 259 262
intro 263
dne 264
spec 92 5 227
mp 254 265 266
mp 209 250 267
intro 268
mp 226 227 269
subst 209 17 5 227 227
intro 271
mp 219 227 272
= 1 112
refl 17
law 275
subst 274 17 5 227 276
subst 209 5 17 277 227
intro 278
mp 220 273 279
intro 280
gen 281
intro 282
mp 225 270 283
intro 284
gen 285
gen 286
intro 287
= 5 0
imp 289 89
= 8 112
imp 291 89
all 292
imp 293 89
imp 294 232
imp 121 295
spec 178 5 227
spec 296 1 297
imp 153 121
imp 218 299
spec 198 5 227
spec 300 1 301
mp 195 302 227
mp 153 303 227
mp 108 298 304
spec 198 1 227
spec 197 5 306
mp 209 307 227
mp 290 308 227
mp 175 305 309
mp 104 227 310
intro 311
= 1 5
= 1 17
refl 5
law 315
subst 314 5 0 227 316
subst 104 0 5 317 227
intro 318
= 48 17
imp 320 89
all 321
imp 322 89
spec 204 5 227
subst 231 1 0 227 227
mp 323 324 325
mp 289 319 326
refl 1
law 328
subst 313 1 5 327 329
mp 104 227 330
intro 331
mp 153 312 332
intro 333
dne 334
mp 104 227 335
intro 336
subst 313 1 0 227 329
subst 232 0 1 338 227
intro 339
spec 204 1 227
subst 209 5 0 227 227
mp 203 341 342
mp 152 340 343
mp 104 227 344
intro 345
mp 290 337 346
intro 347
dne 348
intro 349
intro 350
gen 351
gen 352
mp 213 288 353
intro 354
spec 49 1 227
* 0 5
= 1 357
refl 48
law 359
subst 358 48 5 227 360
subst 232 48 0 356 361
mp 289 227 362
intro 363
gen 364
mp 202 227 365
intro 366
dne 367
intro 368
gen 369
mp 205 355 370
intro 371
+ 135 1
= 373 17
imp 374 89
all 375
imp 376 89
= 113 135
imp 378 89
all 379
imp 380 89
= 128 133
imp 382 89
all 383
imp 384 89
= 134 5
imp 386 89
all 387
imp 388 89
= 128 5
imp 390 89
all 391
imp 392 89
imp 389 393
imp 385 394
v n5
+ 396 1
= 397 17
imp 398 89
all 399
imp 400 89
= 397 5
imp 402 89
all 403
imp 404 89
imp 108 405
imp 401 406
all 407
spec 125 17 227
spec 408 70 409
spec 395 5 410
* 127 5
= 128 412
imp 413 89
all 414
imp 415 89
imp 184 416
spec 190 17 227
spec 417 1 418
= 0 1
imp 420 89
imp 421 184
imp 102 422
spec 170 0 227
spec 423 1 424
spec 102 1 227
mp 102 425 426
refl 0
law 428
subst 152 0 1 227 429
mp 152 227 430
intro 431
mp 421 427 432
mp 184 419 433
mp 381 411 434
= 135 1
imp 436 389
spec 110 70 227
spec 437 5 438
mp 192 439 227
mp 377 435 440
intro 441
* 17 0
mul0 17
law 444
= 135 214
refl 70
law 447
subst 446 1 0 227 448
subst 436 443 0 445 449
= 1 135
subst 451 70 5 227 448
subst 232 70 0 450 452
mp 289 227 453
intro 454
mp 153 442 455
mp 117 227 456
intro 457
gen 458
mp 194 227 459
intro 460
dne 461
intro 462
intro 463
gen 464
gen 465
mp 199 372 466
intro 467
* 17 51
+ 469 1
= 470 69
imp 471 89
all 472
imp 473 89
= 25 469
imp 475 89
all 476
imp 477 89
* 112 51
= 113 479
imp 480 89
all 481
imp 482 89
+ 479 1
= 484 5
imp 485 89
all 486
imp 487 89
imp 488 121
imp 483 489
= 128 17
imp 491 89
all 492
imp 493 89
imp 108 393
imp 494 495
all 496
* 5 51
spec 125 5 227
spec 497 498 499
spec 490 59 500
= 5 498
imp 232 121
spec 110 5 227
spec 503 498 504
= 1 469
spec 53 5 227
refl 498
law 508
subst 506 498 5 507 509
mp 502 505 510
mp 478 501 511
= 25 17
imp 513 89
all 514
imp 515 89
= 113 112
imp 517 89
all 518
imp 519 89
= 484 135
imp 521 89
all 522
imp 523 89
imp 184 524
imp 520 525
= 128 127
imp 527 89
all 528
imp 529 89
= 134 412
imp 531 89
all 532
imp 533 89
imp 108 534
imp 530 535
all 536
= 397 112
imp 538 89
all 539
imp 540 89
* 396 17
+ 542 1
= 543 135
imp 544 89
all 545
imp 546 89
imp 108 547
imp 541 548
all 549
all 550
spec 144 5 227
spec 551 5 552
spec 537 51 553
spec 526 1 554
spec 97 5 227
mp 516 555 556
mp 184 557 227
mp 474 512 558
intro 559
gen 560
gen 561
mp 191 468 562
intro 563
= 163 17
imp 565 89
all 566
imp 567 89
spec 150 5 227
s 112
+ 570 1
= 571 17
imp 572 89
all 573
imp 574 89
= 571 5
imp 576 89
all 577
imp 578 89
imp 108 579
imp 575 580
s 127
+ 582 1
= 583 17
imp 584 89
all 585
imp 586 89
= 583 5
imp 588 89
all 589
imp 590 89
imp 108 591
imp 587 592
all 593
spec 125 6 227
spec 594 1 595
spec 581 5 596
imp 232 89
imp 598 579
imp 121 599
spec 170 5 227
spec 600 1 601
mp 108 602 227
mp 161 603 227
mp 167 597 604
mp 175 605 227
mp 568 569 606
intro 607
dne 608
intro 609
intro 610
gen 611
gen 612
mp 179 564 613
intro 614
spec 159 1 227
mp 153 616 227
= 583 112
imp 618 89
all 619
imp 620 89
spec 619 1 227
+ 582 5
= 623 1
+ 112 5
+ 127 17
= 1 626
refl 625
law 628
subst 627 625 17 227 629
subst 274 17 625 630 276
= 623 128
subst 314 5 154 227 316
+ 1 112
+ 51 634
+ 112 154
+ 127 6
= 1 637
= 637 1
+ 112 180
+ 51 5
+ 127 641
= 642 1
+ 51 113
+ 127 5
+ 51 645
= 646 180
+ 1 127
= 128 648
spec 15 112 227
spec 649 1 650
refl 644
law 652
subst 647 113 634 651 653
+ 127 180
+ 51 128
= 655 656
+ 396 8
+ 5 397
= 658 659
all 660
spec 34 112 227
spec 661 51 662
spec 657 1 663
subst 643 644 635 654 664
= 637 128
= 6 1
+ 1 51
spec 15 1 227
spec 14 51 669
+ 5 51
= 1 671
= 671 1
+ 1 0
s 674
+ 5 0
s 676
= 677 154
add0 1
law 679
refl 675
law 681
subst 678 674 1 680 682
addS 1 0
law 684
subst 673 675 154 683 685
refl 668
law 687
subst 672 668 154 686 688
subst 667 668 180 670 689
refl 636
law 691
subst 666 154 180 690 692
subst 639 640 635 665 693
subst 638 636 635 694 692
+ 51 112
+ 696 1
+ 51 127
+ 698 5
= 699 1
+ 698 1
= 701 656
+ 641 1
+ 51 8
= 703 704
all 705
spec 23 51 227
spec 706 112 707
spec 702 1 708
subst 700 644 635 654 709
= 623 13
= 582 1
+ 112 51
spec 649 51 650
+ 127 51
= 1 715
= 715 1
+ 112 0
s 718
+ 127 0
s 720
= 721 154
add0 112
law 723
refl 719
law 725
subst 722 718 112 724 726
addS 112 0
law 728
subst 717 719 570 727 729
refl 713
law 731
subst 716 713 570 730 732
subst 712 713 696 714 733
refl 571
law 735
subst 711 570 696 734 736
subst 624 697 635 710 737
subst 624 635 636 695 738
subst 632 154 5 633 739
subst 624 625 17 631 740
mp 572 622 741
intro 742
mp 621 227 743
intro 744
gen 745
mp 157 617 746
intro 747
dne 748
mp 575 227 749
intro 750
= 112 1
= 112 113
= 1 718
+ 17 0
add0 17
law 756
refl 755
law 758
subst 754 755 17 757 759
subst 753 0 1 338 760
subst 752 25 5 227 761
mp 37 227 762
intro 763
dne 764
mp 575 227 765
intro 766
mp 153 751 767
intro 768
dne 769
mp 575 227 770
intro 771
gen 772
mp 107 227 773
intro 774
dne 775
intro 776
intro 777
gen 778
gen 779
mp 171 615 780
intro 781
= 154 0
imp 783 89
= 6 154
imp 785 89
all 786
imp 787 89
imp 784 788
imp 159 789
all 790
= 0 0
imp 792 89
= 0 154
imp 794 89
all 795
imp 796 89
imp 793 797
ind 159
mp 792 227 429
intro 800
dne 801
intro 802
mp 798 799 803
= 154 154
spec 786 1 227
refl 154
law 807
mp 805 806 808
intro 809
intro 810
intro 811
gen 812
mp 791 804 813
mp 160 782 814
intro 815
nz 1
law 817
+ 5 154
= 819 676
+ 1 6
= 821 674
= 6 0
imp 822 823
+ 1 162
= 825 13
= 162 5
imp 826 827
all 828
spec 46 154 227
spec 829 0 830
spec 824 5 831
+ 17 6
= 833 1
+ 162 5
= 835 1
= 1 755
add0 5
law 838
refl 676
law 840
subst 837 676 5 839 841
subst 836 5 676 842 227
+ 51 13
= 1 835
+ 51 17
+ 846 5
= 847 1
+ 51 18
= 849 180
= 25 42
spec 15 5 227
spec 851 1 852
refl 704
law 854
subst 850 8 13 853 855
+ 846 1
+ 51 25
= 857 858
spec 706 5 707
spec 859 1 860
subst 848 704 844 856 861
= 835 13
= 162 1
spec 851 51 852
+ 17 51
= 1 866
= 866 1
s 755
= 869 154
refl 677
law 871
subst 870 676 5 839 872
addS 5 0
law 874
subst 868 677 6 873 875
refl 671
law 877
subst 867 671 6 876 878
subst 864 671 641 865 879
refl 7
law 881
subst 863 6 641 880 882
subst 836 703 844 862 883
subst 845 7 844 884 882
+ 5 180
+ 17 641
= 887 1
+ 17 180
= 889 858
+ 112 8
+ 5 113
= 891 892
all 893
spec 34 5 227
spec 894 51 895
spec 890 1 896
subst 888 704 844 856 897
= 833 25
refl 819
law 900
subst 899 154 180 690 901
subst 834 886 844 898 902
subst 834 844 7 885 903
subst 834 7 676 843 904
mp 820 832 905
mp 783 818 906
mp 89 227 907
intro 908
gen 909
mp 148 227 910
intro 911
dne 912
intro 913
gen 914
mp 151 816 915
intro 916
* 396 112
+ 918 1
= 919 133
imp 920 89
all 921
imp 922 89
v n6
* 924 127
+ 925 1
= 926 918
imp 927 89
all 928
imp 929 89
* 5 112
* 127 1
+ 931 932
+ 918 933
= 934 133
spec 928 933 227
* 17 127
+ 937 64
+ 925 938
* 1 112
= 939 940
+ 396 5
= 1 396
+ 924 17
= 1 944
refl 942
law 946
subst 945 942 127 227 947
refl 127
law 949
subst 943 127 942 948 950
* 944 5
+ 937 952
+ 925 953
* 944 1
= 954 955
= 1 645
refl 113
law 958
subst 957 113 17 227 959
subst 274 17 113 960 276
= 954 1
* 1 396
* 112 396
+ 931 964
+ 963 965
+ 64 966
* 942 113
* 944 645
= 1 969
= 969 1
+ 5 396
* 972 634
+ 17 924
+ 5 127
* 974 975
= 976 1
+ 64 931
+ 963 964
+ 978 979
* 5 17
+ 981 937
* 5 924
* 127 924
+ 983 984
+ 982 985
= 986 1
+ 931 979
+ 64 988
+ 937 985
+ 981 990
+ 981 1
= 991 992
+ 983 1
+ 937 994
+ 937 1
+ 983 996
= 995 997
+ 964 8
+ 964 1
+ 5 1000
= 999 1001
all 1002
spec 34 931 227
spec 1003 963 1004
spec 998 964 1005
refl 989
law 1007
subst 993 988 966 1006 1008
+ 982 1
+ 981 996
= 1010 1011
* 17 112
+ 1013 5
+ 1014 1
+ 1013 8
= 1015 1016
all 1017
spec 23 64 227
spec 1018 931 1019
spec 1012 979 1020
subst 987 989 967 1009 1021
* 5 634
* 396 634
+ 1023 1024
* 17 975
* 924 975
+ 1026 1027
= 1028 1
+ 978 1024
+ 982 1027
= 1031 1010
= 1027 1
* 396 1
+ 1034 918
* 924 5
+ 1036 925
= 1037 1
+ 963 918
+ 983 925
= 1040 994
* 924 1
* 1 924
= 1042 1043
spec 66 396 227
spec 1044 112 1045
refl 1039
law 1047
subst 1041 918 964 1046 1048
+ 1 925
= 1037 1050
spec 1044 1 1045
refl 1035
law 1053
subst 1051 1034 963 1052 1054
subst 1038 1039 979 1049 1055
* 924 8
+ 1036 1042
= 1057 1058
v n7
* 1060 8
* 1060 5
* 1060 1
+ 1062 1063
= 1061 1064
all 1065
spec 74 396 227
spec 1066 1 1067
spec 1059 112 1068
subst 1033 1035 979 1056 1069
refl 1030
law 1071
subst 1032 1024 979 1070 1072
+ 1 1027
= 1028 1074
= 1026 1
+ 59 931
+ 69 937
+ 1 937
= 1078 1079
* 1 17
= 70 1081
spec 66 5 227
spec 1082 1 1083
refl 1077
law 1085
subst 1080 59 64 1084 1086
* 112 8
+ 135 214
= 1088 1089
all 1090
spec 74 5 227
spec 1091 1 1092
spec 72 112 1093
subst 1076 1077 978 1087 1094
refl 1025
law 1096
subst 1075 1023 978 1095 1097
subst 1029 1030 980 1073 1098
* 974 1
+ 70 1042
= 1100 1101
* 625 1
+ 214 59
= 1103 1104
all 1105
spec 80 5 227
spec 1106 396 1107
spec 1102 634 1108
subst 977 1025 980 1099 1109
subst 977 980 967 1022 1110
* 972 113
* 974 645
= 1113 1100
refl 1112
law 1115
subst 1114 113 634 651 1116
* 1 645
= 969 1118
+ 924 1
+ 1 924
= 1120 1121
spec 15 396 227
spec 1122 5 1123
refl 968
law 1125
subst 1119 942 972 1124 1126
subst 971 1112 973 1117 1127
subst 971 973 967 1111 1128
subst 970 968 967 1129 1126
+ 963 931
+ 64 1131
+ 964 1132
+ 983 937
+ 981 1134
+ 984 1135
= 1136 1
+ 964 1131
+ 64 1138
+ 984 1134
+ 981 1140
= 1141 992
= 1140 1
+ 964 931
+ 963 1144
+ 984 937
+ 983 1146
= 1147 994
+ 984 1
+ 1 984
= 1149 1150
spec 15 964 227
spec 1151 931 1152
refl 1145
law 1154
subst 1148 1144 965 1153 1155
+ 984 994
+ 983 1149
= 1157 1158
* 396 1060
+ 1160 8
+ 1160 1
+ 5 1162
= 1161 1163
all 1164
spec 34 964 227
spec 1165 963 1166
spec 1159 931 1167
subst 1143 1145 966 1156 1168
refl 1139
law 1170
subst 1142 1138 966 1169 1171
+ 984 992
+ 981 1149
= 1173 1174
spec 1165 64 1166
spec 1175 1131 1176
subst 1137 1139 967 1172 1177
* 942 1
+ 931 1179
+ 964 1180
+ 984 953
= 1182 1149
= 953 1
+ 64 963
+ 931 1185
+ 981 983
+ 937 1187
= 1188 1
+ 931 963
+ 64 1190
+ 937 983
+ 981 1192
= 1193 992
= 996 1079
spec 15 931 227
spec 1195 963 1196
refl 1191
law 1198
subst 1194 1190 1131 1197 1199
+ 937 992
= 1201 1011
spec 1003 64 1004
spec 1202 963 1203
subst 1189 1191 1132 1200 1204
= 953 996
= 952 1
* 972 1
* 974 5
= 1209 1
+ 59 1034
+ 69 1036
= 1212 1
+ 64 1034
+ 981 1036
= 1215 992
refl 1214
law 1217
subst 1216 1034 963 1052 1218
+ 1 1036
= 1212 1220
refl 1211
law 1222
subst 1221 59 64 1084 1223
subst 1213 1214 1185 1219 1224
spec 1102 1 1108
subst 1210 1211 1185 1225 1226
= 952 64
refl 1179
law 1229
subst 1228 942 972 1124 1230
subst 1207 1208 1185 1227 1231
refl 1180
law 1233
subst 1206 1179 1185 1232 1234
subst 1184 1186 1132 1205 1235
refl 1181
law 1237
subst 1183 1180 1132 1236 1238
+ 1 953
= 954 1240
+ 918 1180
refl 1242
law 1243
subst 1241 918 964 1046 1244
subst 962 1181 1133 1239 1245
subst 962 1133 967 1178 1246
subst 962 967 968 1130 1247
subst 956 113 17 961 1248
subst 941 942 127 951 1249
mp 935 936 1250
intro 1251
mp 930 227 1252
intro 1253
gen 1254
mp 116 227 1255
intro 1256
dne 1257
mp 923 227 1258
intro 1259
gen 1260
mp 131 227 1261
intro 1262
dne 1263
intro 1264
intro 1265
gen 1266
gen 1267
gen 1268
gen 1269
mp 145 917 1270
intro 1271
+ 127 8
= 1273 17
spec 539 8 227
+ 396 18
= 1276 1
= 1276 13
= 1 127
+ 396 17
= 1 1280
refl 645
law 1282
subst 1281 645 112 227 1283
refl 112
law 1285
subst 1279 112 645 1284 1286
+ 1 975
+ 645 1
+ 1280 5
= 1 1290
= 1290 1
+ 975 1
+ 17 396
+ 1294 5
= 1295 1
+ 5 648
spec 894 1 895
spec 32 127 1298
+ 5 128
+ 17 942
= 1301 25
+ 1 396
= 397 1303
spec 15 127 227
spec 1304 1 1305
refl 1300
law 1307
subst 1302 128 648 1306 1308
+ 1294 1
+ 17 397
= 1310 1311
+ 625 1
= 1313 891
all 1314
spec 23 5 227
spec 1315 127 1316
spec 1312 1 1317
subst 1296 1300 1297 1309 1318
subst 1296 1297 1288 1299 1319
= 1290 13
spec 1304 5 1305
refl 1289
law 1323
subst 1321 645 975 1322 1324
subst 1292 1293 1288 1320 1325
subst 1291 1289 1288 1326 1324
+ 127 13
+ 5 17
+ 396 1329
= 1330 1
+ 1 645
+ 5 1280
= 1333 8
refl 1332
law 1335
subst 1334 645 975 1322 1336
+ 924 8
+ 5 1120
= 1338 1339
all 1340
spec 34 127 227
spec 1341 1 1342
spec 660 5 1343
subst 1331 1332 1288 1337 1344
= 1276 397
refl 1273
law 1347
subst 1346 8 13 853 1348
subst 1277 1328 1288 1345 1349
subst 1277 1288 1289 1327 1350
subst 1278 645 112 1287 1351
subst 1277 113 17 961 1352
mp 1274 1275 1353
intro 1354
mp 541 227 1355
intro 1356
gen 1357
mp 116 227 1358
intro 1359
dne 1360
mp 494 227 1361
intro 1362
gen 1363
mp 116 227 1364
intro 1365
dne 1366
intro 1367
intro 1368
gen 1369
gen 1370
gen 1371
mp 126 1272 1372
intro 1373
= 676 1
spec 106 0 227
= 755 1
subst 1377 5 1 227 839
mp 1375 1376 1378
intro 1379
intro 1380
gen 1381
gen 1382
mp 111 1374 1383
intro 1384
spec 100 1 227
spec 3 1 227
mp 3 1386 1387
intro 1388
gen 1389
mp 103 1385 1390
intro 1391
= 674 1
spec 95 0 227
mp 1393 1394 680
intro 1395
gen 1396
mp 98 1392 1397
intro 1398
spec 90 51 227
spec 53 1 227
mp 53 1400 1401
intro 1402
gen 1403
mp 93 1399 1404
intro 1405
* 69 154
* 5 154
* 17 1408
= 1407 1409
imp 84 1410
all 1411
* 59 0
* 1 0
* 5 1414
= 1413 1415
ind 84
* 69 0
= 1418 1
* 5 0
= 443 70
= 1 1420
mul0 1
law 1423
refl 1414
law 1425
subst 1422 1414 0 1424 1426
refl 1420
law 1428
subst 1421 0 1414 1427 1429
= 1 443
mul0 5
law 1432
subst 1431 1420 0 1433 1429
subst 420 1420 1415 1430 1434
mul0 59
law 1436
subst 1419 0 1415 1435 1437
mp 1416 1417 1438
* 112 17
* 1440 6
= 1441 1
+ 82 69
* 1440 5
+ 1444 1440
= 1445 1
+ 83 69
* 112 69
+ 1448 1440
= 1449 1
+ 59 5
* 17 1451
+ 69 17
* 112 1453
= 1454 214
* 17 6
= 1 1456
mulS 5 1
law 1458
refl 1408
law 1460
subst 1457 1408 1451 1459 1461
refl 1452
law 1463
subst 1455 1451 1408 1462 1464
= 1 1454
+ 69 1
* 112 1467
+ 1448 214
= 1468 1469
* 127 8
+ 412 932
= 1471 1472
all 1473
spec 74 17 227
spec 1474 59 1475
spec 1470 5 1476
subst 1466 1452 1447 1477 1464
subst 1450 1452 1409 1465 1478
+ 1 1440
= 1445 1480
refl 1443
law 1482
subst 1481 82 83 227 1483
subst 1446 1447 1409 1479 1484
mulS 69 1
law 1486
subst 1442 1443 1409 1485 1487
intro 1488
gen 1489
mp 1412 1439 1490
gen 1491
gen 1492
mp 87 1406 1493
intro 1494
+ 112 17
* 1496 5
= 1497 1
* 1 18
* 5 1496
= 1500 1
+ 1081 64
+ 931 981
= 1503 1
+ 70 64
+ 135 981
= 1506 373
spec 66 1 227
spec 65 5 1508
refl 1505
law 1510
subst 1507 64 59 1509 1511
+ 1 981
= 1503 1513
spec 65 17 1508
refl 1502
law 1516
subst 1514 1081 70 1515 1517
subst 1504 1505 77 1512 1518
* 5 113
+ 931 59
= 1520 1521
spec 74 1 227
spec 73 17 1523
spec 1522 5 1524
subst 1501 1502 77 1519 1525
* 1496 1
* 1 1496
= 1527 1528
spec 66 18 227
spec 1529 1 1530
subst 1498 1499 77 1526 1531
gen 1532
gen 1533
gen 1534
mp 81 1495 1535
intro 1536
* 17 819
* 17 154
+ 69 1539
= 1538 1540
imp 72 1541
all 1542
* 5 674
+ 59 1420
= 1544 1545
ind 72
* 17 676
= 1548 1
= 69 1
+ 59 0
+ 69 0
= 1552 1467
refl 1551
law 1554
subst 1553 0 1420 1434 1555
= 1 1552
add0 59
law 1558
subst 1557 1551 59 1559 1555
subst 1550 1551 1545 1556 1560
= 1548 70
refl 1544
law 1563
subst 1562 674 1 680 1564
subst 1549 59 1545 1561 1565
mp 1546 1547 1566
* 112 833
= 1568 1
* 17 9
s 18
* 112 1571
= 1572 1
+ 68 17
* 112 18
+ 1575 112
= 1576 1
+ 71 17
+ 1440 135
+ 1579 112
= 1580 1
+ 70 17
+ 69 1582
+ 135 112
+ 1440 1584
+ 1440 1
= 1585 1586
* 112 6
= 1 1588
mulS 17 1
law 1590
refl 1539
law 1592
subst 1589 1539 1582 1591 1593
refl 1583
law 1595
subst 1587 1582 1539 1594 1596
+ 1579 1
+ 1440 373
= 1598 1599
* 127 112
+ 1601 5
+ 1602 1
+ 1601 8
= 1603 1604
all 1605
spec 23 69 227
spec 1606 70 1607
spec 1600 17 1608
subst 1581 1583 1540 1597 1609
= 1576 634
refl 1574
law 1612
subst 1611 68 71 227 1613
subst 1577 1578 1540 1610 1614
mulS 17 8
law 1616
subst 1573 1574 1540 1615 1617
= 1568 214
addS 5 1
law 1620
refl 1538
law 1622
subst 1619 819 9 1621 1623
subst 1569 1570 1540 1618 1624
intro 1625
gen 1626
mp 1543 1567 1627
gen 1628
gen 1629
mp 75 1537 1630
intro 1631
* 154 5
= 1408 1633
imp 65 1634
all 1635
= 1414 48
ind 65
= 1420 1
subst 358 48 0 356 360
subst 1639 0 48 1640 1424
mp 1637 1638 1641
= 1456 1
= 1453 1
+ 64 5
* 6 17
= 1 1646
spec 62 1 227
spec 61 5 1648
refl 1633
law 1650
subst 1647 1633 1645 1649 1651
= 1453 42
refl 1451
law 1654
subst 1653 59 64 227 1655
subst 1644 1645 1633 1652 1656
subst 1643 1451 1633 1657 1459
intro 1658
gen 1659
mp 1636 1642 1660
gen 1661
mp 67 1632 1662
intro 1663
* 6 154
+ 1408 154
= 1665 1666
imp 61 1667
all 1668
* 154 0
+ 1414 0
= 1670 1671
ind 61
* 6 0
= 1674 1
+ 1420 0
= 1 1676
add0 1414
law 1678
refl 1671
law 1680
subst 1677 1671 1414 1679 1681
subst 420 1414 1671 1682 1427
mul0 154
law 1684
subst 1675 0 1671 1683 1685
mp 1672 1673 1686
* 162 6
= 1688 1
+ 58 6
* 162 5
+ 1691 162
= 1692 1
+ 60 6
+ 69 5
+ 1695 162
= 1696 1
+ 60 5
s 1698
+ 1695 17
s 1700
= 1701 1
+ 1451 1
s 1703
+ 1453 5
s 1705
= 1706 1
+ 1451 154
+ 1453 6
= 1709 821
refl 1708
law 1711
subst 1710 1451 1408 1462 1712
= 1 1709
addS 1451 1
law 1715
subst 1714 1708 1704 1716 1712
subst 1707 1708 1666 1713 1717
= 1701 154
+ 1695 1
+ 1467 5
= 1720 1721
+ 1440 5
+ 1723 1
+ 1586 5
= 1724 1725
all 1726
spec 29 59 227
spec 1727 1 1728
spec 1722 5 1729
refl 1699
law 1731
subst 1719 1698 1703 1730 1732
subst 1702 1704 1666 1718 1733
addS 60 5
law 1735
subst 1697 1699 1666 1734 1736
= 1692 825
refl 1690
law 1739
subst 1738 58 60 227 1740
subst 1693 1694 1666 1737 1741
mulS 6 1
law 1743
subst 1689 1690 1666 1742 1744
intro 1745
gen 1746
mp 1669 1687 1747
gen 1748
mp 63 1664 1749
intro 1750
* 51 154
= 1752 154
imp 56 1753
all 1754
* 51 0
= 1756 0
ind 56
mul0 51
law 1759
mp 1757 1758 1760
* 51 6
= 1762 1
+ 55 51
* 51 5
+ 1765 51
= 1766 1
+ 55 0
s 1768
+ 1765 0
s 1770
= 1771 1
s 55
s 1765
= 1774 154
refl 1773
law 1776
subst 1775 55 1 227 1777
= 1771 154
add0 55
law 1780
refl 1769
law 1782
subst 1779 1768 55 1781 1783
subst 1772 1773 154 1778 1784
addS 55 0
law 1786
subst 1767 1769 154 1785 1787
mulS 51 1
law 1789
subst 1763 1764 154 1788 1790
intro 1791
gen 1792
mp 1755 1761 1793
mp 57 1751 1794
intro 1795
= 498 1
+ 1414 1
+ 1420 5
= 1799 1
= 1799 13
refl 1798
law 1802
subst 1801 1414 0 1424 1803
subst 1800 2 1 1387 1804
mulS 1 0
law 1806
subst 1797 1798 1 1805 1807
gen 1808
mp 54 1796 1809
intro 1810
* 0 154
= 1812 0
imp 49 1813
all 1814
* 0 0
= 1816 0
ind 49
mul0 0
law 1819
mp 1817 1818 1820
* 0 6
= 1822 1
+ 48 0
+ 357 0
= 1825 1
add0 48
law 1827
subst 1826 48 0 227 1828
mulS 0 1
law 1830
subst 1823 1824 0 1829 1831
intro 1832
gen 1833
mp 1815 1821 1834
mp 50 1811 1835
intro 1836
= 113 25
= 112 17
imp 1838 1839
= 128 8
= 127 5
imp 1841 1842
all 1843
spec 40 17 227
spec 1844 5 1845
spec 1840 1 1846
= 625 1
+ 5 112
= 1849 1
spec 14 5 669
subst 1850 13 8 1851 227
= 113 634
spec 15 17 227
spec 1853 1 1854
subst 1848 42 8 1852 1855
mp 36 1847 1856
intro 1857
gen 1858
gen 1859
gen 1860
mp 47 1837 1861
intro 1862
+ 17 154
= 1864 819
imp 1865 37
imp 38 1866
all 1867
= 676 674
imp 1869 104
ind 38
subst 1377 674 1 680 227
subst 232 676 1 1872 842
intro 1873
mp 1870 1871 1874
s 25
= 1876 9
inj 25 8
law 1878
s 625
= 1880 1
+ 112 6
= 1882 1
subst 1883 819 9 1621 227
= 1 1882
addS 17 1
law 1886
refl 1864
law 1888
subst 1885 1864 1876 1887 1889
subst 1881 1864 9 1884 1890
mp 1877 1879 1891
mp 36 227 1892
intro 1893
intro 1894
gen 1895
mp 1868 1875 1896
gen 1897
gen 1898
mp 41 1863 1899
intro 1900
+ 112 18
= 1902 1
+ 1496 5
= 1904 1
+ 1329 1
+ 17 112
+ 1907 1
+ 17 113
= 1908 1909
spec 1315 17 1316
spec 1910 1 1911
= 1904 13
spec 1853 5 1854
refl 19
law 1915
subst 1913 18 1329 1914 1916
subst 1905 1906 31 1912 1917
= 1 1904
+ 1496 1
+ 112 25
= 1920 1921
= 1289 1273
all 1923
spec 23 17 227
spec 1924 5 1925
spec 1922 1 1926
subst 1919 19 20 1927 1916
subst 1903 19 31 1918 1928
gen 1929
gen 1930
gen 1931
mp 35 1901 1932
intro 1933
+ 17 13
+ 625 17
= 1 1936
spec 1924 1 1925
spec 1314 5 1938
refl 26
law 1940
subst 1937 26 1935 1939 1941
= 1902 113
refl 20
law 1944
subst 1943 8 13 853 1945
subst 1903 1935 26 1942 1946
subst 1905 20 26 1947 1927
gen 1948
gen 1949
gen 1950
mp 30 1934 1951
intro 1952
+ 18 154
+ 17 819
= 1954 1955
imp 21 1956
all 1957
+ 8 0
+ 5 674
= 1959 1960
ind 21
+ 18 0
= 1963 1
= 18 25
= 1 676
refl 674
law 1967
subst 1966 674 1 680 1968
refl 8
law 1970
subst 1965 1 674 1969 1971
add0 8
law 1973
subst 1964 8 1960 1972 1974
mp 1961 1962 1975
+ 1496 6
= 1977 1
s 19
s 1904
= 1980 1
s 20
s 1902
= 1983 1
+ 17 9
+ 112 1571
= 1986 113
= 1 833
subst 1988 819 9 1621 901
refl 1985
law 1990
subst 1987 9 819 1989 1991
= 1 1986
addS 17 8
law 1994
subst 1993 1985 1982 1995 1991
subst 1984 1985 1955 1992 1996
= 1980 154
refl 1979
law 1999
subst 1998 19 20 227 2000
subst 1981 1982 1955 1997 2001
addS 18 1
law 2003
subst 1978 1979 1955 2002 2004
intro 2005
gen 2006
mp 1958 1976 2007
gen 2008
gen 2009
mp 24 1953 2010
intro 2011
+ 154 5
= 819 2013
imp 14 2014
all 2015
= 674 2
ind 14
+ 0 5
= 1 2019
refl 2
law 2021
subst 2020 2 1 1387 2022
subst 1375 1 2 2023 680
mp 2017 2018 2024
= 1571 1
s 13
+ 6 17
= 1 2028
spec 11 1 227
spec 10 5 2030
refl 2013
law 2032
subst 2029 2013 2027 2031 2033
= 1571 154
refl 9
law 2036
subst 2035 8 13 227 2037
subst 2026 2027 2013 2034 2038
subst 834 9 2013 2039 1621
intro 2040
gen 2041
mp 2016 2025 2042
gen 2043
mp 16 2012 2044
intro 2045
+ 6 154
s 819
= 2047 2048
imp 10 2049
all 2050
+ 154 0
= 2052 675
ind 10
+ 6 0
= 2055 1
subst 785 1 674 1969 808
add0 154
law 2058
subst 2056 154 675 2057 2059
mp 2053 2054 2060
+ 162 6
= 2062 1
s 7
s 835
= 2065 1
s 9
s 1571
= 2068 154
refl 2067
law 2070
subst 2069 9 819 1989 2071
= 2065 154
refl 2064
law 2074
subst 2073 7 9 227 2075
subst 2066 2067 2048 2072 2076
addS 6 1
law 2078
subst 2063 2064 2048 2077 2079
intro 2080
gen 2081
mp 2051 2061 2082
gen 2083
mp 12 2046 2084
intro 2085
+ 0 154
= 2087 154
imp 3 2088
all 2089
+ 0 0
= 2091 0
ind 3
add0 0
law 2094
mp 2092 2093 2095
+ 0 6
= 2097 1
s 2
s 2019
= 2100 154
refl 2099
law 2102
subst 2101 2 1 227 2103
addS 0 1
law 2105
subst 2098 2099 154 2104 2106
intro 2107
gen 2108
mp 2090 2096 2109
mp 4 2086 2110"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → False)) → False)) → (n0 = n1)) → (((n0 = n1) → (∀ n2 : Nat, (((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)) → ((((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)) → False)) → False))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, ((n1 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2))))) → (n0 = n1)) ∧ ((n0 = n1) → (∀ n2 : Nat, (((∃ n3 : Nat, ((n0 * n3) = n2)) → (∃ n3 : Nat, ((n1 * n3) = n2))) ∧ ((∃ n3 : Nat, ((n1 * n3) = n2)) → (∃ n3 : Nat, ((n0 * n3) = n2))))))))) :=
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
