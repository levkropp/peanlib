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
+ 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
+ 9 1
= 10 0
imp 8 11
+ 3 1
= 13 0
imp 14 5
all 15
imp 16 5
z
= 1 18
imp 17 19
imp 20 5
imp 12 21
imp 22 5
* 3 1
= 24 9
imp 25 5
all 26
imp 27 5
imp 23 28
all 29
imp 19 5
= 2 9
imp 32 5
all 33
imp 34 5
imp 31 35
imp 30 36
imp 36 30
imp 38 5
imp 37 39
imp 40 5
all 41
all 42"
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
+ 123 17
+ 129 1
+ 108 5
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
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 80
all 158
imp 159 80
imp 104 160
all 161
all 162
= 7 5
imp 164 80
all 165
imp 166 80
imp 167 80
all 168
= 1 0
imp 170 80
s 1
= 5 172
imp 173 80
all 174
imp 175 80
imp 171 176
all 177
imp 104 80
= 8 17
imp 180 80
all 181
imp 182 80
imp 179 183
all 184
all 185
imp 100 80
= 156 5
imp 188 80
all 189
imp 190 80
imp 187 191
imp 104 192
all 193
all 194
imp 183 100
imp 104 196
all 197
all 198
= 25 108
imp 200 80
all 201
imp 202 80
imp 203 180
imp 113 170
imp 205 80
imp 204 206
imp 207 80
imp 208 80
all 209
imp 210 80
all 211
all 212
+ 51 1
= 214 5
imp 215 80
all 216
imp 217 80
= 25 66
imp 219 80
all 220
imp 221 80
imp 218 222
all 223
all 224
= 67 5
imp 226 80
all 227
imp 228 80
imp 171 104
imp 229 230
all 231
all 232
= 2 17
imp 234 80
all 235
imp 236 80
imp 237 95
= 25 0
imp 239 80
all 240
imp 241 80
imp 242 170
imp 243 80
imp 238 244
imp 245 80
= 1 5
imp 246 247
all 248
all 249
* 108 1
= 251 5
imp 252 80
all 253
imp 254 80
imp 208 255
all 256
imp 230 257
imp 257 230
hyp
= 25 123
imp 261 80
all 262
imp 263 80
= 8 108
imp 264 265
= 124 17
imp 267 80
all 268
imp 269 80
imp 270 170
imp 271 80
imp 266 272
imp 273 80
imp 274 80
all 275
imp 276 80
spec 212 5 260
spec 277 1 278
= 7 108
imp 280 80
all 281
imp 282 80
spec 168 1 260
= 156 123
imp 285 80
all 286
imp 287 80
= 124 5
imp 289 80
all 290
imp 291 80
imp 292 191
imp 288 293
s 108
+ 295 1
= 296 17
imp 297 80
all 298
imp 299 80
= 296 5
imp 301 80
all 302
imp 303 80
imp 104 304
imp 300 305
all 306
spec 121 172 260
spec 307 17 308
spec 294 1 309
mp 283 310 260
* 123 1
= 312 5
imp 313 80
all 314
imp 315 80
imp 171 292
imp 316 317
spec 232 17 260
spec 318 1 319
= 109 123
imp 321 80
all 322
imp 323 80
imp 324 200
imp 128 170
imp 326 80
imp 325 327
imp 328 80
imp 329 316
spec 330 1 260
mp 208 331 260
mp 255 320 332
mp 171 333 260
mp 117 311 334
mp 167 284 335
intro 336
= 108 1
imp 338 292
spec 106 17 260
spec 339 5 340
= 18 1
+ 5 0
add0 5
law 344
= 18 25
refl 8
law 347
subst 346 1 0 260 348
subst 342 343 5 345 349
= 1 18
subst 351 8 17 260 348
subst 338 8 5 350 352
mp 37 341 353
mp 113 260 354
intro 355
mp 171 337 356
intro 357
+ 51 5
+ 359 1
= 360 108
imp 361 80
all 362
imp 363 80
= 7 359
imp 365 80
all 366
imp 367 80
+ 51 17
= 156 369
imp 370 80
all 371
imp 372 80
+ 369 1
= 374 5
imp 375 80
all 376
imp 377 80
imp 378 191
imp 373 379
spec 307 214 308
spec 380 17 381
= 172 214
= 6 1
imp 384 191
spec 106 172 260
spec 385 214 386
+ 1 51
spec 15 1 260
spec 14 51 389
+ 5 51
= 1 391
= 391 1
+ 1 0
s 394
s 343
= 396 172
add0 1
law 398
refl 395
law 400
subst 397 394 1 399 401
addS 1 0
law 403
subst 393 395 172 402 404
refl 388
law 406
subst 392 388 172 405 407
subst 384 388 214 390 408
mp 383 387 409
mp 368 382 410
= 19 108
imp 412 80
all 413
imp 414 80
= 360 18
imp 416 80
all 417
imp 418 80
+ 108 17
= 374 420
imp 421 80
all 422
imp 423 80
+ 420 1
= 425 5
imp 426 80
all 427
imp 428 80
imp 429 378
imp 424 430
+ 51 108
+ 432 1
= 433 17
imp 434 80
all 435
imp 436 80
= 433 5
imp 438 80
all 439
imp 440 80
imp 104 441
imp 437 442
all 443
spec 121 214 260
spec 444 8 445
spec 431 17 446
= 214 17
imp 448 80
all 449
imp 450 80
= 214 108
imp 452 80
all 453
imp 454 80
= 374 131
imp 456 80
all 457
imp 458 80
imp 104 459
imp 455 460
= 214 123
imp 462 80
all 463
imp 464 80
+ 123 5
= 374 466
imp 467 80
all 468
imp 469 80
imp 104 470
imp 465 471
all 472
all 461
all 474
spec 140 51 260
spec 475 5 476
spec 473 1 477
spec 461 1 478
= 0 5
imp 480 80
= 0 1
imp 482 80
imp 483 218
imp 98 484
spec 194 0 260
spec 485 5 486
spec 98 5 260
mp 237 487 488
= 5 0
refl 0
law 491
subst 170 0 5 260 492
mp 490 260 493
intro 494
mp 481 489 495
mp 451 479 496
spec 93 1 260
mp 93 497 498
mp 419 447 499
imp 342 429
spec 106 8 260
spec 501 17 502
mp 180 503 260
mp 415 500 504
mp 364 411 505
mp 283 358 506
intro 507
mp 204 260 260
intro 509
intro 510
mp 207 260 511
intro 512
dne 513
mp 203 514 260
mp 180 508 515
intro 516
imp 113 80
imp 292 80
= 8 123
imp 520 80
all 521
imp 522 80
imp 519 523
spec 185 17 260
spec 524 5 525
mp 518 526 260
mp 203 517 527
mp 80 260 528
intro 529
gen 530
mp 210 279 531
intro 532
dne 533
intro 534
dne 535
intro 536
intro 537
mp 259 260 538
imp 490 80
mp 205 260 260
intro 541
intro 542
mp 207 260 543
intro 544
dne 545
mp 540 260 260
mp 113 546 547
refl 1
law 549
subst 247 1 0 548 550
spec 88 17 260
subst 316 0 1 551 552
mp 255 260 553
intro 554
= 2 108
imp 556 80
all 557
imp 558 80
imp 559 234
= 109 0
imp 561 80
all 562
imp 563 80
imp 564 170
imp 565 80
imp 560 566
imp 567 80
= 2 123
imp 569 80
all 570
imp 571 80
imp 572 556
= 124 0
imp 574 80
all 575
imp 576 80
imp 577 170
imp 578 80
imp 573 579
imp 580 80
= 1 108
imp 581 582
spec 249 17 260
spec 583 1 584
= 13 108
imp 523 586
imp 292 490
imp 588 80
imp 587 589
imp 590 80
subst 591 5 0 260 260
mp 568 585 592
subst 247 1 17 593 550
spec 83 17 260
subst 316 17 1 594 595
mp 255 260 596
intro 597
mp 540 555 598
intro 599
dne 600
intro 601
gen 602
intro 603
mp 258 539 604
intro 605
gen 606
gen 607
intro 608
mp 238 260 260
intro 610
intro 611
mp 245 260 612
intro 613
dne 614
mp 237 615 488
+ 0 5
= 1 617
spec 3 1 260
refl 2
law 620
subst 618 2 1 619 621
subst 100 2 5 616 622
intro 623
gen 624
gen 625
mp 250 609 626
intro 627
+ 144 1
= 629 17
imp 630 80
all 631
imp 632 80
= 109 144
imp 634 80
all 635
imp 636 80
= 124 142
imp 638 80
all 639
imp 640 80
= 143 5
imp 642 80
all 643
imp 644 80
imp 645 292
imp 641 646
v n5
+ 648 1
= 649 17
imp 650 80
all 651
imp 652 80
= 649 5
imp 654 80
all 655
imp 656 80
imp 104 657
imp 653 658
all 659
spec 121 17 260
spec 660 67 661
spec 647 5 662
* 123 5
= 124 664
imp 665 80
all 666
imp 667 80
imp 218 668
spec 224 17 260
spec 669 1 670
spec 485 1 486
spec 98 1 260
mp 98 672 673
subst 170 0 1 260 492
mp 170 260 675
intro 676
mp 483 674 677
mp 218 671 678
mp 637 663 679
= 144 1
imp 681 645
spec 106 67 260
spec 682 5 683
mp 226 684 260
mp 633 680 685
intro 686
= 17 1
* 17 0
mul0 17
law 690
= 144 251
refl 67
law 693
subst 692 1 0 260 694
subst 681 689 0 691 695
= 1 144
subst 697 67 5 260 694
subst 688 67 0 696 698
mp 490 260 699
intro 700
mp 171 687 701
mp 113 260 702
intro 703
gen 704
mp 228 260 705
intro 706
dne 707
intro 708
intro 709
gen 710
gen 711
mp 233 628 712
intro 713
* 17 51
+ 715 1
= 716 66
imp 717 80
all 718
imp 719 80
= 25 715
imp 721 80
all 722
imp 723 80
* 108 51
= 109 725
imp 726 80
all 727
imp 728 80
+ 725 1
= 730 5
imp 731 80
all 732
imp 733 80
imp 734 117
imp 729 735
imp 104 292
imp 270 737
all 738
* 5 51
spec 121 5 260
spec 739 740 741
spec 736 56 742
= 5 740
imp 688 117
spec 106 5 260
spec 745 740 746
= 1 715
spec 53 5 260
refl 740
law 750
subst 748 740 5 749 751
mp 744 747 752
mp 724 743 753
= 25 17
imp 755 80
all 756
imp 757 80
= 109 108
imp 759 80
all 760
imp 761 80
= 730 144
imp 763 80
all 764
imp 765 80
imp 218 766
imp 762 767
= 124 123
imp 769 80
all 770
imp 771 80
= 143 664
imp 773 80
all 774
imp 775 80
imp 104 776
imp 772 777
all 778
= 649 108
imp 780 80
all 781
imp 782 80
* 648 17
+ 784 1
= 785 144
imp 786 80
all 787
imp 788 80
imp 104 789
imp 783 790
all 791
all 792
spec 153 5 260
spec 793 5 794
spec 779 51 795
spec 768 1 796
spec 93 5 260
mp 758 797 798
mp 218 799 260
mp 720 754 800
intro 801
gen 802
gen 803
mp 225 714 804
intro 805
imp 117 80
imp 265 80
all 808
imp 809 80
imp 807 810
spec 185 5 260
spec 811 1 812
mp 179 813 260
imp 329 80
all 815
imp 816 80
spec 815 1 260
intro 260
mp 204 260 819
mp 113 260 260
intro 821
dne 822
intro 823
mp 205 820 824
intro 825
mp 208 818 826
intro 827
mp 817 260 828
intro 829
gen 830
mp 182 814 831
intro 832
dne 833
mp 211 260 834
intro 835
= 394 5
imp 183 837
= 0 0
imp 104 839
imp 840 80
imp 838 841
imp 842 80
spec 209 0 260
= 343 1
spec 198 1 260
spec 197 5 846
mp 183 847 260
mp 104 848 260
subst 845 1 5 849 399
intro 850
mp 838 260 851
intro 492
mp 840 852 853
intro 854
mp 843 844 855
intro 856
mp 211 260 857
intro 858
mp 179 836 859
intro 860
dne 861
gen 862
gen 863
mp 213 806 864
intro 865
= 156 17
imp 867 80
all 868
imp 869 80
spec 168 5 260
s 123
+ 872 1
= 873 17
imp 874 80
all 875
imp 876 80
= 873 5
imp 878 80
all 879
imp 880 80
imp 104 881
imp 877 882
all 883
spec 121 6 260
spec 884 1 885
spec 306 5 886
imp 688 80
imp 888 304
imp 117 889
spec 194 5 260
spec 890 1 891
mp 104 892 260
mp 187 893 260
mp 191 887 894
mp 183 895 260
mp 870 871 896
intro 897
dne 898
intro 899
intro 900
gen 901
gen 902
mp 199 866 903
intro 904
spec 177 1 260
mp 171 906 260
= 873 108
imp 908 80
all 909
imp 910 80
spec 909 1 260
+ 872 5
= 913 1
= 1 129
refl 131
law 916
subst 915 131 17 260 917
refl 17
law 919
subst 582 17 131 918 920
= 913 124
= 1 17
refl 5
law 924
subst 923 5 172 260 925
+ 1 108
+ 51 927
+ 108 172
+ 123 6
= 1 930
= 930 1
+ 108 214
+ 123 359
= 934 1
+ 51 109
+ 51 466
= 937 214
+ 1 123
= 124 939
spec 15 108 260
spec 940 1 941
refl 936
law 943
subst 938 109 927 942 944
+ 123 214
+ 51 124
= 946 947
+ 648 8
+ 5 649
= 949 950
all 951
spec 34 108 260
spec 952 51 953
spec 948 1 954
subst 935 936 928 945 955
= 930 124
refl 929
law 958
subst 957 172 214 409 959
subst 932 933 928 956 960
subst 931 929 928 961 959
+ 51 123
+ 963 5
= 964 1
+ 963 1
= 966 947
+ 51 8
= 360 968
all 969
spec 23 51 260
spec 970 108 971
spec 967 1 972
subst 965 936 928 945 973
= 913 13
= 872 1
+ 108 51
spec 940 51 941
+ 123 51
= 1 979
= 979 1
+ 108 0
s 982
+ 123 0
s 984
= 985 172
add0 108
law 987
refl 983
law 989
subst 986 982 108 988 990
addS 108 0
law 992
subst 981 983 295 991 993
refl 977
law 995
subst 980 977 295 994 996
subst 976 977 432 978 997
refl 296
law 999
subst 975 295 432 998 1000
subst 914 433 928 974 1001
subst 914 928 929 962 1002
subst 922 172 5 926 1003
subst 914 131 17 921 1004
mp 297 912 1005
intro 1006
mp 911 260 1007
intro 1008
gen 1009
mp 175 907 1010
intro 1011
dne 1012
mp 300 260 1013
intro 1014
= 108 109
subst 247 1 0 260 550
= 1 982
+ 17 0
add0 17
law 1020
refl 1019
law 1022
subst 1018 1019 17 1021 1023
subst 1016 0 1 1017 1024
subst 338 25 5 260 1025
mp 37 260 1026
intro 1027
dne 1028
mp 300 260 1029
intro 1030
mp 171 1015 1031
intro 1032
dne 1033
mp 300 260 1034
intro 1035
gen 1036
mp 103 260 1037
intro 1038
dne 1039
intro 1040
intro 1041
gen 1042
gen 1043
mp 195 905 1044
intro 1045
imp 191 80
= 8 155
imp 1048 80
all 1049
imp 1050 80
imp 1047 1051
all 1052
imp 185 1053
all 1054
imp 98 80
= 8 0
imp 1057 80
all 1058
imp 1059 80
imp 1056 1060
all 1061
ind 185
mp 98 260 673
intro 1064
dne 1065
intro 1066
gen 1067
mp 1062 1063 1068
= 25 295
imp 1070 80
all 1071
imp 1072 80
= 8 872
imp 1074 80
all 1075
imp 1076 80
spec 162 1 260
spec 161 17 1078
spec 524 1 260
= 873 6
imp 1081 80
all 1082
imp 1083 80
imp 292 1084
spec 162 17 260
spec 1085 1 1086
mp 117 1087 260
subst 881 172 5 926 1088
mp 300 260 1089
intro 1090
mp 807 1080 1091
mp 810 1079 1092
subst 1077 172 5 926 1093
mp 1073 260 1094
intro 1095
gen 1096
mp 175 907 1097
intro 1098
dne 1099
mp 1051 260 1100
intro 1101
= 8 295
imp 1103 80
all 1104
imp 1105 80
spec 98 6 260
subst 1106 0 1 1017 1107
mp 1051 260 1108
intro 1109
mp 171 1102 1110
intro 1111
dne 1112
intro 1113
gen 1114
intro 1115
gen 1116
mp 1055 1069 1117
mp 186 1046 1118
intro 1119
= 172 0
imp 1121 80
= 6 172
imp 1123 80
all 1124
imp 1125 80
imp 1122 1126
imp 177 1127
all 1128
imp 839 80
= 0 172
imp 1131 80
all 1132
imp 1133 80
imp 1130 1134
ind 177
mp 839 260 492
intro 1137
dne 1138
intro 1139
mp 1135 1136 1140
= 172 172
spec 1124 1 260
refl 172
law 1144
mp 1142 1143 1145
intro 1146
intro 1147
intro 1148
gen 1149
mp 1129 1141 1150
mp 178 1120 1151
intro 1152
nz 1
law 1154
+ 5 172
= 1156 343
+ 1 6
= 1158 394
= 6 0
imp 1159 1160
+ 1 155
= 1162 13
= 155 5
imp 1163 1164
all 1165
spec 46 172 260
spec 1166 0 1167
spec 1161 5 1168
+ 17 6
= 1170 1
+ 155 5
= 1172 1
= 1 1019
refl 343
law 1175
subst 1174 343 5 345 1176
subst 1173 5 343 1177 260
+ 51 13
= 1 1172
+ 369 5
= 1181 1
+ 51 18
= 1183 214
= 25 42
spec 15 5 260
spec 1185 1 1186
refl 968
law 1188
subst 1184 8 13 1187 1189
+ 51 25
= 374 1191
spec 970 5 971
spec 1192 1 1193
subst 1182 968 1179 1190 1194
= 1172 13
= 155 1
spec 1185 51 1186
+ 17 51
= 1 1199
= 1199 1
s 1019
= 1202 172
refl 396
law 1204
subst 1203 343 5 345 1205
addS 5 0
law 1207
subst 1201 396 6 1206 1208
refl 391
law 1210
subst 1200 391 6 1209 1211
subst 1197 391 359 1198 1212
refl 7
law 1214
subst 1196 6 359 1213 1215
subst 1173 360 1179 1195 1216
subst 1180 7 1179 1217 1215
+ 5 214
+ 17 359
= 1220 1
+ 17 214
= 1222 1191
+ 108 8
+ 5 109
= 1224 1225
all 1226
spec 34 5 260
spec 1227 51 1228
spec 1223 1 1229
subst 1221 968 1179 1190 1230
= 1170 25
refl 1156
law 1233
subst 1232 172 214 409 1234
subst 1171 1219 1179 1231 1235
subst 1171 1179 7 1218 1236
subst 1171 7 343 1178 1237
mp 1157 1169 1238
mp 1121 1155 1239
mp 80 260 1240
intro 1241
gen 1242
mp 166 260 1243
intro 1244
dne 1245
intro 1246
gen 1247
mp 169 1153 1248
intro 1249
= 296 155
imp 1251 80
all 1252
imp 1253 80
spec 1252 1 260
+ 295 5
= 1256 172
= 1 131
refl 25
law 1259
subst 1258 25 5 260 1260
subst 923 5 25 1261 925
= 1256 1
+ 51 42
s 25
s 131
= 1 1266
= 1266 1
+ 42 51
+ 5 108
+ 1270 51
= 1271 1
+ 1 369
= 1219 968
spec 34 1 260
spec 33 51 1275
spec 1274 17 1276
+ 1 1199
+ 5 977
= 1279 8
= 109 927
spec 15 17 260
spec 1281 51 1282
refl 1278
law 1284
subst 1280 1199 369 1283 1285
+ 1270 1
= 1287 1225
spec 23 1 260
spec 22 17 1289
spec 1288 51 1290
subst 1272 1278 1273 1286 1291
subst 1272 1273 1264 1277 1292
s 42
= 1 1271
+ 42 0
s 1296
+ 1270 0
s 1298
= 1299 172
add0 42
law 1301
refl 1297
law 1303
subst 1300 1296 42 1302 1304
addS 42 0
law 1306
subst 1272 1297 1294 1305 1307
refl 1269
law 1309
subst 1295 1269 1294 1308 1310
= 1266 172
spec 1281 1 1282
refl 1265
law 1314
subst 1312 25 42 1313 1315
subst 1268 1294 1269 1311 1316
subst 1268 1269 1264 1293 1317
subst 1267 1265 1264 1318 1315
+ 432 5
= 1320 1
+ 51 131
= 1322 214
refl 1191
law 1324
subst 1323 25 42 1313 1325
= 433 936
spec 970 17 971
spec 1327 1 1328
subst 1321 1191 1264 1326 1329
= 1256 13
= 295 1
= 1 977
= 977 1
= 983 172
refl 1202
law 1336
subst 1335 1019 17 1021 1337
addS 17 0
law 1339
subst 1334 1202 155 1338 1340
refl 1199
law 1342
subst 1333 1199 155 1341 1343
subst 1332 1199 369 1283 1344
refl 156
law 1346
subst 1331 155 369 1345 1347
subst 1263 374 1264 1330 1348
subst 1263 1264 1265 1319 1349
subst 1257 25 5 1262 1350
mp 157 1255 1351
intro 1352
mp 1254 260 1353
intro 1354
gen 1355
mp 103 260 1356
intro 1357
dne 1358
intro 1359
gen 1360
gen 1361
mp 163 1250 1362
intro 1363
* 648 108
+ 1365 1
= 1366 142
imp 1367 80
all 1368
imp 1369 80
v n6
* 1371 123
+ 1372 1
= 1373 1365
imp 1374 80
all 1375
imp 1376 80
* 5 108
+ 1378 312
+ 1365 1379
= 1380 142
spec 1375 1379 260
* 17 123
+ 1383 61
+ 1372 1384
* 1 108
= 1385 1386
+ 648 5
= 1 648
+ 1371 17
= 1 1390
refl 1388
law 1392
subst 1391 1388 123 260 1393
refl 123
law 1395
subst 1389 123 1388 1394 1396
* 1390 5
+ 1383 1398
+ 1372 1399
* 1390 1
= 1400 1401
= 1 466
refl 109
law 1404
subst 1403 109 17 260 1405
subst 582 17 109 1406 920
= 1400 1
* 1 648
* 108 648
+ 1378 1410
+ 1409 1411
+ 61 1412
* 1388 109
* 1390 466
= 1 1415
= 1415 1
+ 5 648
* 1418 927
+ 17 1371
+ 5 123
* 1420 1421
= 1422 1
+ 61 1378
+ 1409 1410
+ 1424 1425
* 5 17
+ 1427 1383
* 5 1371
* 123 1371
+ 1429 1430
+ 1428 1431
= 1432 1
+ 1378 1425
+ 61 1434
+ 1383 1431
+ 1427 1436
+ 1427 1
= 1437 1438
+ 1429 1
+ 1383 1440
+ 1383 1
+ 1429 1442
= 1441 1443
+ 1410 8
+ 1410 1
+ 5 1446
= 1445 1447
all 1448
spec 34 1378 260
spec 1449 1409 1450
spec 1444 1410 1451
refl 1435
law 1453
subst 1439 1434 1412 1452 1454
+ 1428 1
+ 1427 1442
= 1456 1457
* 17 108
+ 1459 5
+ 1460 1
+ 1459 8
= 1461 1462
all 1463
spec 23 61 260
spec 1464 1378 1465
spec 1458 1425 1466
subst 1433 1435 1413 1455 1467
* 5 927
* 648 927
+ 1469 1470
* 17 1421
* 1371 1421
+ 1472 1473
= 1474 1
+ 1424 1470
+ 1428 1473
= 1477 1456
= 1473 1
* 648 1
+ 1480 1365
* 1371 5
+ 1482 1372
= 1483 1
+ 1409 1365
+ 1429 1372
= 1486 1440
* 1371 1
* 1 1371
= 1488 1489
spec 63 648 260
spec 1490 108 1491
refl 1485
law 1493
subst 1487 1365 1410 1492 1494
+ 1 1372
= 1483 1496
spec 1490 1 1491
refl 1481
law 1499
subst 1497 1480 1409 1498 1500
subst 1484 1485 1425 1495 1501
* 1371 8
+ 1482 1488
= 1503 1504
v n7
* 1506 8
* 1506 5
* 1506 1
+ 1508 1509
= 1507 1510
all 1511
spec 71 648 260
spec 1512 1 1513
spec 1505 108 1514
subst 1479 1481 1425 1502 1515
refl 1476
law 1517
subst 1478 1470 1425 1516 1518
+ 1 1473
= 1474 1520
= 1472 1
+ 56 1378
+ 66 1383
+ 1 1383
= 1524 1525
* 1 17
= 67 1527
spec 63 5 260
spec 1528 1 1529
refl 1523
law 1531
subst 1526 56 61 1530 1532
* 108 8
+ 144 251
= 1534 1535
all 1536
spec 71 5 260
spec 1537 1 1538
spec 69 108 1539
subst 1522 1523 1424 1533 1540
refl 1471
law 1542
subst 1521 1469 1424 1541 1543
subst 1475 1476 1426 1519 1544
* 1420 1
+ 67 1488
= 1546 1547
* 131 1
+ 251 56
= 1549 1550
all 1551
spec 77 5 260
spec 1552 648 1553
spec 1548 927 1554
subst 1423 1471 1426 1545 1555
subst 1423 1426 1413 1468 1556
* 1418 109
* 1420 466
= 1559 1546
refl 1558
law 1561
subst 1560 109 927 942 1562
* 1 466
= 1415 1564
+ 1371 1
+ 1 1371
= 1566 1567
spec 15 648 260
spec 1568 5 1569
refl 1414
law 1571
subst 1565 1388 1418 1570 1572
subst 1417 1558 1419 1563 1573
subst 1417 1419 1413 1557 1574
subst 1416 1414 1413 1575 1572
+ 1409 1378
+ 61 1577
+ 1410 1578
+ 1429 1383
+ 1427 1580
+ 1430 1581
= 1582 1
+ 1410 1577
+ 61 1584
+ 1430 1580
+ 1427 1586
= 1587 1438
= 1586 1
+ 1410 1378
+ 1409 1590
+ 1430 1383
+ 1429 1592
= 1593 1440
+ 1430 1
+ 1 1430
= 1595 1596
spec 15 1410 260
spec 1597 1378 1598
refl 1591
law 1600
subst 1594 1590 1411 1599 1601
+ 1430 1440
+ 1429 1595
= 1603 1604
* 648 1506
+ 1606 8
+ 1606 1
+ 5 1608
= 1607 1609
all 1610
spec 34 1410 260
spec 1611 1409 1612
spec 1605 1378 1613
subst 1589 1591 1412 1602 1614
refl 1585
law 1616
subst 1588 1584 1412 1615 1617
+ 1430 1438
+ 1427 1595
= 1619 1620
spec 1611 61 1612
spec 1621 1577 1622
subst 1583 1585 1413 1618 1623
* 1388 1
+ 1378 1625
+ 1410 1626
+ 1430 1399
= 1628 1595
= 1399 1
+ 61 1409
+ 1378 1631
+ 1427 1429
+ 1383 1633
= 1634 1
+ 1378 1409
+ 61 1636
+ 1383 1429
+ 1427 1638
= 1639 1438
= 1442 1525
spec 15 1378 260
spec 1641 1409 1642
refl 1637
law 1644
subst 1640 1636 1577 1643 1645
+ 1383 1438
= 1647 1457
spec 1449 61 1450
spec 1648 1409 1649
subst 1635 1637 1578 1646 1650
= 1399 1442
= 1398 1
* 1418 1
* 1420 5
= 1655 1
+ 56 1480
+ 66 1482
= 1658 1
+ 61 1480
+ 1427 1482
= 1661 1438
refl 1660
law 1663
subst 1662 1480 1409 1498 1664
+ 1 1482
= 1658 1666
refl 1657
law 1668
subst 1667 56 61 1530 1669
subst 1659 1660 1631 1665 1670
spec 1548 1 1554
subst 1656 1657 1631 1671 1672
= 1398 61
refl 1625
law 1675
subst 1674 1388 1418 1570 1676
subst 1653 1654 1631 1673 1677
refl 1626
law 1679
subst 1652 1625 1631 1678 1680
subst 1630 1632 1578 1651 1681
refl 1627
law 1683
subst 1629 1626 1578 1682 1684
+ 1 1399
= 1400 1686
+ 1365 1626
refl 1688
law 1689
subst 1687 1365 1410 1492 1690
subst 1408 1627 1579 1685 1691
subst 1408 1579 1413 1624 1692
subst 1408 1413 1414 1576 1693
subst 1402 109 17 1407 1694
subst 1387 1388 123 1397 1695
mp 1381 1382 1696
intro 1697
mp 1377 260 1698
intro 1699
gen 1700
mp 112 260 1701
intro 1702
dne 1703
mp 1370 260 1704
intro 1705
gen 1706
mp 127 260 1707
intro 1708
dne 1709
intro 1710
intro 1711
gen 1712
gen 1713
gen 1714
gen 1715
mp 154 1364 1716
intro 1717
+ 648 108
+ 1719 1
= 1720 129
imp 1721 80
all 1722
imp 1723 80
+ 1371 123
+ 1725 1
= 1726 1719
imp 1727 80
all 1728
imp 1729 80
+ 1719 8
= 1731 129
spec 1728 8 260
+ 1725 18
= 1734 927
+ 1390 1
= 1734 1736
= 1734 1
+ 108 648
+ 5 1739
+ 1 1740
+ 1388 109
+ 1390 466
= 1 1743
= 1743 1
+ 1418 927
+ 1420 1421
= 1747 1
+ 1 1739
+ 5 1749
spec 1227 1 1228
spec 32 1739 1751
+ 648 927
+ 5 1753
+ 1371 1421
+ 17 1755
= 1756 25
= 1755 1
+ 1 1719
+ 5 1725
= 1760 8
spec 1568 108 1569
refl 1759
law 1763
subst 1761 1719 1739 1762 1764
+ 1371 8
+ 5 1566
= 1766 1767
+ 1506 8
+ 1506 1
+ 5 1770
= 1769 1771
all 1772
spec 34 648 260
spec 1773 1 1774
spec 1768 108 1775
subst 1758 1759 1749 1765 1776
refl 1754
law 1778
subst 1757 1753 1749 1777 1779
+ 1420 1
+ 17 1566
= 1781 1782
+ 131 1
= 1784 1224
all 1785
spec 23 5 260
spec 1786 648 1787
spec 1783 927 1788
subst 1748 1754 1750 1780 1789
subst 1748 1750 1741 1752 1790
+ 1418 109
+ 1420 466
= 1793 1781
refl 1792
law 1795
subst 1794 109 927 942 1796
+ 1 466
= 1743 1798
refl 1742
law 1800
subst 1799 1388 1418 1570 1801
subst 1745 1792 1746 1797 1802
subst 1745 1746 1741 1791 1803
subst 1744 1742 1741 1804 1801
+ 1739 13
+ 123 1371
+ 5 17
+ 1807 1808
= 1809 1
+ 1 1418
+ 108 1811
+ 5 1420
+ 123 1813
= 1814 1
+ 108 1418
+ 1 1816
+ 123 1420
+ 5 1818
= 1819 8
+ 123 25
+ 17 124
= 1821 1822
spec 952 5 953
spec 1823 648 1824
refl 1817
law 1826
subst 1820 1816 1740 1825 1827
+ 123 8
+ 5 124
= 1829 1830
spec 952 1 953
spec 1831 1418 1832
subst 1815 1817 1741 1828 1833
+ 648 13
+ 108 1835
+ 1371 1808
+ 123 1837
= 1838 124
= 1837 1
+ 1 1388
+ 5 1390
= 1842 8
refl 1841
law 1844
subst 1843 1388 1418 1570 1845
spec 1768 5 1775
subst 1840 1841 1811 1846 1847
refl 1836
law 1849
subst 1839 1835 1811 1848 1850
+ 1807 1
+ 123 1566
= 1852 1853
+ 1388 1
= 1855 949
all 1856
spec 23 108 260
spec 1857 648 1858
spec 1854 13 1859
subst 1810 1836 1812 1851 1860
subst 1810 1812 1741 1834 1861
+ 1739 8
+ 1807 18
= 1864 1852
refl 1863
law 1866
subst 1865 8 13 1187 1867
+ 1 18
= 1734 1869
refl 1731
law 1871
subst 1870 1719 1739 1762 1872
subst 1738 1863 1806 1868 1873
subst 1738 1806 1741 1862 1874
subst 1738 1741 1742 1805 1875
subst 1737 109 17 1407 1876
subst 1735 1388 123 1397 1877
mp 1732 1733 1878
intro 1879
mp 1730 260 1880
intro 1881
gen 1882
mp 112 260 1883
intro 1884
dne 1885
mp 1724 260 1886
intro 1887
gen 1888
mp 127 260 1889
intro 1890
dne 1891
intro 1892
intro 1893
gen 1894
gen 1895
gen 1896
gen 1897
mp 141 1718 1898
intro 1899
= 1829 17
spec 781 8 260
+ 648 18
= 1903 1
= 1903 13
= 1 123
+ 648 17
= 1 1907
refl 466
law 1909
subst 1908 466 108 260 1910
refl 108
law 1912
subst 1906 108 466 1911 1913
+ 1 1421
+ 466 1
+ 1907 5
= 1 1917
= 1917 1
+ 1421 1
+ 17 648
+ 1921 5
= 1922 1
+ 5 939
spec 32 123 1751
+ 17 1388
= 1926 25
+ 1 648
= 649 1928
spec 15 123 260
spec 1929 1 1930
refl 1830
law 1932
subst 1927 124 939 1931 1933
+ 1921 1
+ 17 649
= 1935 1936
spec 1786 123 1787
spec 1937 1 1938
subst 1923 1830 1924 1934 1939
subst 1923 1924 1915 1925 1940
= 1917 13
spec 1929 5 1930
refl 1916
law 1944
subst 1942 466 1421 1943 1945
subst 1919 1920 1915 1941 1946
subst 1918 1916 1915 1947 1945
+ 123 13
+ 648 1808
= 1950 1
+ 5 1907
= 1952 8
refl 1798
law 1954
subst 1953 466 1421 1943 1955
all 1768
spec 34 123 260
spec 1957 1 1958
spec 951 5 1959
subst 1951 1798 1915 1956 1960
= 1903 649
refl 1829
law 1963
subst 1962 8 13 1187 1964
subst 1904 1949 1915 1961 1965
subst 1904 1915 1916 1948 1966
subst 1905 466 108 1914 1967
subst 1904 109 17 1407 1968
mp 1901 1902 1969
intro 1970
mp 783 260 1971
intro 1972
gen 1973
mp 112 260 1974
intro 1975
dne 1976
mp 270 260 1977
intro 1978
gen 1979
mp 112 260 1980
intro 1981
dne 1982
intro 1983
intro 1984
gen 1985
gen 1986
gen 1987
mp 122 1900 1988
intro 1989
spec 102 0 260
= 1019 1
subst 1992 5 1 260 345
mp 845 1991 1993
intro 1994
intro 1995
gen 1996
gen 1997
mp 107 1990 1998
intro 1999
spec 96 1 260
mp 3 2001 619
intro 2002
gen 2003
mp 99 2000 2004
intro 2005
= 394 1
spec 91 0 260
mp 2007 2008 399
intro 2009
gen 2010
mp 94 2006 2011
intro 2012
* 1 0
= 2014 0
spec 86 0 260
mul0 1
law 2017
mp 2015 2016 2018
intro 2019
gen 2020
mp 89 2013 2021
intro 2022
spec 81 51 260
spec 53 1 260
mp 53 2024 2025
intro 2026
gen 2027
mp 84 2023 2028
intro 2029
* 420 5
= 2031 1
* 1 18
* 5 420
= 2034 1
+ 1527 61
+ 1378 1427
= 2037 1
+ 67 61
+ 144 1427
= 2040 629
spec 63 1 260
spec 62 5 2042
refl 2039
law 2044
subst 2041 61 56 2043 2045
+ 1 1427
= 2037 2047
spec 62 17 2042
refl 2036
law 2050
subst 2048 1527 67 2049 2051
subst 2038 2039 74 2046 2052
* 5 109
+ 1378 56
= 2054 2055
spec 71 1 260
spec 70 17 2057
spec 2056 5 2058
subst 2035 2036 74 2053 2059
* 420 1
* 1 420
= 2061 2062
spec 63 18 260
spec 2063 1 2064
subst 2032 2033 74 2060 2065
gen 2066
gen 2067
gen 2068
mp 78 2030 2069
intro 2070
* 17 1156
* 17 172
+ 66 2073
= 2072 2074
imp 69 2075
all 2076
* 5 394
* 5 0
+ 56 2079
= 2078 2080
ind 69
* 17 343
= 2083 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2087 2088
= 1 689
mul0 5
law 2091
refl 2079
law 2093
subst 2090 2079 0 2092 2094
refl 2086
law 2096
subst 2089 0 2079 2095 2097
= 1 2087
add0 56
law 2100
subst 2099 2086 56 2101 2097
subst 2085 2086 2080 2098 2102
= 2083 67
refl 2078
law 2105
subst 2104 394 1 399 2106
subst 2084 56 2080 2103 2107
mp 2081 2082 2108
* 108 1170
= 2110 1
* 17 9
s 18
* 108 2113
= 2114 1
+ 65 17
* 108 18
+ 2117 108
= 2118 1
+ 68 17
* 108 17
+ 2121 144
+ 2122 108
= 2123 1
+ 67 17
+ 66 2125
+ 144 108
+ 2121 2127
+ 2121 1
= 2128 2129
* 108 6
= 1 2131
mulS 17 1
law 2133
refl 2073
law 2135
subst 2132 2073 2125 2134 2136
refl 2126
law 2138
subst 2130 2125 2073 2137 2139
+ 2122 1
+ 2121 629
= 2141 2142
* 123 108
+ 2144 5
+ 2145 1
+ 2144 8
= 2146 2147
all 2148
spec 23 66 260
spec 2149 67 2150
spec 2143 17 2151
subst 2124 2126 2074 2140 2152
= 2118 927
refl 2116
law 2155
subst 2154 65 68 260 2156
subst 2119 2120 2074 2153 2157
mulS 17 8
law 2159
subst 2115 2116 2074 2158 2160
= 2110 251
addS 5 1
law 2163
refl 2072
law 2165
subst 2162 1156 9 2164 2166
subst 2111 2112 2074 2161 2167
intro 2168
gen 2169
mp 2077 2109 2170
gen 2171
gen 2172
mp 72 2071 2173
intro 2174
* 5 172
* 172 5
= 2176 2177
imp 62 2178
all 2179
= 2014 48
ind 62
= 2079 1
* 0 5
= 1 2184
spec 49 1 260
refl 48
law 2187
subst 2185 48 0 2186 2188
subst 2183 0 48 2189 2018
mp 2181 2182 2190
* 17 6
= 2192 1
+ 56 5
+ 66 17
= 2195 1
+ 61 5
* 6 17
= 1 2198
spec 59 1 260
spec 58 5 2200
refl 2177
law 2202
subst 2199 2177 2197 2201 2203
= 2195 42
refl 2194
law 2206
subst 2205 56 61 260 2207
subst 2196 2197 2177 2204 2208
mulS 5 1
law 2210
subst 2193 2194 2177 2209 2211
intro 2212
gen 2213
mp 2180 2191 2214
gen 2215
mp 64 2175 2216
intro 2217
* 6 172
+ 2176 172
= 2219 2220
imp 58 2221
all 2222
* 172 0
+ 2014 0
= 2224 2225
ind 58
* 6 0
= 2228 1
+ 2079 0
= 1 2230
add0 2014
law 2232
refl 2225
law 2234
subst 2231 2225 2014 2233 2235
= 1 2079
refl 2014
law 2238
subst 2237 2014 0 2018 2239
subst 482 2014 2225 2236 2240
mul0 172
law 2242
subst 2229 0 2225 2241 2243
mp 2226 2227 2244
* 155 6
= 2246 1
+ 55 6
* 155 5
+ 2249 155
= 2250 1
+ 57 6
+ 66 5
+ 2253 155
= 2254 1
+ 57 5
s 2256
+ 2253 17
s 2258
= 2259 1
+ 2194 1
s 2261
+ 2195 5
s 2263
= 2264 1
+ 2194 172
+ 2195 6
= 2267 1158
= 1 2192
refl 2176
law 2270
subst 2269 2176 2194 2211 2271
refl 2266
law 2273
subst 2268 2194 2176 2272 2274
= 1 2267
addS 2194 1
law 2277
subst 2276 2266 2262 2278 2274
subst 2265 2266 2220 2275 2279
= 2259 172
+ 2253 1
+ 2088 5
= 2282 2283
+ 2121 5
+ 2285 1
+ 2129 5
= 2286 2287
all 2288
spec 29 56 260
spec 2289 1 2290
spec 2284 5 2291
refl 2257
law 2293
subst 2281 2256 2261 2292 2294
subst 2260 2262 2220 2280 2295
addS 57 5
law 2297
subst 2255 2257 2220 2296 2298
= 2250 1162
refl 2248
law 2301
subst 2300 55 57 260 2302
subst 2251 2252 2220 2299 2303
mulS 6 1
law 2305
subst 2247 2248 2220 2304 2306
intro 2307
gen 2308
mp 2223 2245 2309
gen 2310
mp 60 2218 2311
intro 2312
= 740 1
+ 2014 1
+ 2079 5
= 2316 1
= 2316 13
refl 2315
law 2319
subst 2318 2014 0 2018 2320
subst 2317 2 1 619 2321
mulS 1 0
law 2323
subst 2314 2315 1 2322 2324
gen 2325
mp 54 2313 2326
intro 2327
* 0 172
= 2329 0
imp 49 2330
all 2331
* 0 0
= 2333 0
ind 49
mul0 0
law 2336
mp 2334 2335 2337
* 0 6
= 2339 1
+ 48 0
+ 2184 0
= 2342 1
add0 48
law 2344
subst 2343 48 0 260 2345
mulS 0 1
law 2347
subst 2340 2341 0 2346 2348
intro 2349
gen 2350
mp 2332 2338 2351
mp 50 2328 2352
intro 2353
= 109 25
= 108 17
imp 2355 2356
= 124 8
= 123 5
imp 2358 2359
all 2360
spec 40 17 260
spec 2361 5 2362
spec 2357 1 2363
= 131 1
= 1270 1
spec 14 5 389
subst 2366 13 8 2367 260
subst 2365 42 8 2368 1313
mp 36 2364 2369
intro 2370
gen 2371
gen 2372
gen 2373
mp 47 2354 2374
intro 2375
+ 17 172
= 2377 1156
imp 2378 37
imp 38 2379
all 2380
= 343 394
imp 2382 100
ind 38
subst 1992 394 1 399 260
subst 688 343 1 2385 1177
intro 2386
mp 2383 2384 2387
= 1265 9
inj 25 8
law 2390
+ 108 6
= 2392 1
subst 2393 1156 9 2164 260
= 1 2392
addS 17 1
law 2396
refl 2377
law 2398
subst 2395 2377 1265 2397 2399
subst 1268 2377 9 2394 2400
mp 2389 2391 2401
mp 36 260 2402
intro 2403
intro 2404
gen 2405
mp 2381 2388 2406
gen 2407
gen 2408
mp 41 2376 2409
intro 2410
+ 108 18
= 2412 1
+ 420 5
= 2414 1
+ 1808 1
+ 17 108
+ 2417 1
+ 17 109
= 2418 2419
spec 1786 17 1787
spec 2420 1 2421
= 2414 13
spec 1281 5 1282
refl 19
law 2425
subst 2423 18 1808 2424 2426
subst 2415 2416 31 2422 2427
= 1 2414
+ 108 25
= 425 2430
= 1916 1829
all 2432
spec 23 17 260
spec 2433 5 2434
spec 2431 1 2435
subst 2429 19 20 2436 2426
subst 2413 19 31 2428 2437
gen 2438
gen 2439
gen 2440
mp 35 2411 2441
intro 2442
+ 17 13
+ 131 17
= 1 2445
spec 2433 1 2434
spec 1785 5 2447
refl 26
law 2449
subst 2446 26 2444 2448 2450
= 2412 109
refl 20
law 2453
subst 2452 8 13 1187 2454
subst 2413 2444 26 2451 2455
subst 2415 20 26 2456 2436
gen 2457
gen 2458
gen 2459
mp 30 2443 2460
intro 2461
+ 18 172
+ 17 1156
= 2463 2464
imp 21 2465
all 2466
+ 8 0
+ 5 394
= 2468 2469
ind 21
+ 18 0
= 2472 1
= 1 343
refl 394
law 2475
subst 2474 394 1 399 2476
subst 346 1 394 2477 348
add0 8
law 2479
subst 2473 8 2469 2478 2480
mp 2470 2471 2481
+ 420 6
= 2483 1
s 19
s 2414
= 2486 1
s 20
s 2412
= 2489 1
+ 17 9
+ 108 2113
= 2492 109
= 1 1170
subst 2494 1156 9 2164 1234
refl 2491
law 2496
subst 2493 9 1156 2495 2497
= 1 2492
addS 17 8
law 2500
subst 2499 2491 2488 2501 2497
subst 2490 2491 2464 2498 2502
= 2486 172
refl 2485
law 2505
subst 2504 19 20 260 2506
subst 2487 2488 2464 2503 2507
addS 18 1
law 2509
subst 2484 2485 2464 2508 2510
intro 2511
gen 2512
mp 2467 2482 2513
gen 2514
gen 2515
mp 24 2462 2516
intro 2517
+ 172 5
= 1156 2519
imp 14 2520
all 2521
= 394 2
ind 14
subst 845 1 2 622 399
mp 2523 2524 2525
= 2113 1
s 13
+ 6 17
= 1 2529
spec 11 1 260
spec 10 5 2531
refl 2519
law 2533
subst 2530 2519 2528 2532 2534
= 2113 172
refl 9
law 2537
subst 2536 8 13 260 2538
subst 2527 2528 2519 2535 2539
subst 1171 9 2519 2540 2164
intro 2541
gen 2542
mp 2522 2526 2543
gen 2544
mp 16 2518 2545
intro 2546
+ 6 172
s 1156
= 2548 2549
imp 10 2550
all 2551
+ 172 0
= 2553 395
ind 10
+ 6 0
= 2556 1
subst 1123 1 394 2477 1145
add0 172
law 2559
subst 2557 172 395 2558 2560
mp 2554 2555 2561
+ 155 6
= 2563 1
s 7
s 1172
= 2566 1
s 9
s 2113
= 2569 172
refl 2568
law 2571
subst 2570 9 1156 2495 2572
= 2566 172
refl 2565
law 2575
subst 2574 7 9 260 2576
subst 2567 2568 2549 2573 2577
addS 6 1
law 2579
subst 2564 2565 2549 2578 2580
intro 2581
gen 2582
mp 2552 2562 2583
gen 2584
mp 12 2547 2585
intro 2586
+ 0 172
= 2588 172
imp 3 2589
all 2590
+ 0 0
= 2592 0
ind 3
add0 0
law 2595
mp 2593 2594 2596
+ 0 6
= 2598 1
s 2
s 617
= 2601 172
refl 2600
law 2603
subst 2602 2 1 260 2604
addS 0 1
law 2606
subst 2599 2600 172 2605 2607
intro 2608
gen 2609
mp 2591 2597 2610
mp 4 2587 2611"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → (((n1 = 0) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → (((((n1 = 0) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False)) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, ((n0 * n3) = n2)))) → (((n1 = 0) → False) → (∃ n2 : Nat, ((n0 + n2) = n1)))) ∧ ((((n1 = 0) → False) → (∃ n2 : Nat, ((n0 + n2) = n1))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))) → (∃ n3 : Nat, ((n0 * n3) = n2)))))))) :=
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
