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
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
v n1
= 9 10
imp 8 11
= 9 0
imp 13 5
all 14
imp 15 5
z
= 1 17
imp 16 18
imp 19 5
imp 12 20
imp 21 5
* 0 1
= 23 10
imp 24 5
all 25
imp 26 5
imp 22 27
all 28
* 3 1
= 30 10
imp 31 5
all 32
imp 33 5
imp 34 5
+ 10 1
= 36 3
imp 37 5
all 38
imp 39 5
imp 35 40
imp 29 41
imp 41 29
imp 43 5
imp 42 44
imp 45 5
all 46
all 47"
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
= 25 108
imp 197 80
all 198
imp 199 80
imp 200 177
imp 113 167
imp 202 80
imp 201 203
imp 204 80
imp 205 80
all 206
imp 207 80
all 208
all 209
* 108 1
= 211 17
imp 212 80
all 213
imp 214 80
= 211 5
imp 216 80
all 217
imp 218 80
= 211 18
imp 220 80
all 221
imp 222 80
imp 219 223
imp 215 224
all 225
all 226
all 227
= 8 0
imp 229 80
all 230
imp 231 80
imp 232 167
all 233
imp 223 219
imp 215 235
all 236
all 237
all 238
* 123 1
= 240 108
imp 241 80
all 242
imp 243 80
= 240 17
imp 245 80
all 246
imp 247 80
= 240 5
imp 249 80
all 250
imp 251 80
imp 205 252
imp 248 253
imp 244 254
all 255
all 256
all 257
all 258
= 67 5
imp 260 80
all 261
imp 262 80
imp 263 80
imp 264 180
imp 113 101
imp 200 167
imp 267 80
imp 266 268
imp 269 80
imp 270 219
all 271
imp 265 272
imp 272 265
hyp
imp 270 80
all 276
spec 209 1 275
spec 208 5 278
mp 266 275 275
intro 280
intro 281
mp 269 275 282
intro 283
dne 284
imp 200 80
imp 117 80
= 8 108
imp 288 80
all 289
imp 290 80
imp 287 291
spec 182 5 275
spec 292 17 293
mp 286 294 275
mp 113 285 295
= 211 108
imp 297 80
all 298
imp 299 80
= 240 123
imp 301 80
all 302
imp 303 80
+ 123 5
= 240 305
imp 306 80
all 307
imp 308 80
imp 252 309
imp 304 310
v n5
* 312 1
= 313 17
imp 314 80
all 315
imp 316 80
= 313 5
imp 318 80
all 319
imp 320 80
= 313 18
imp 322 80
all 323
imp 324 80
imp 321 325
imp 317 326
all 327
spec 227 17 275
spec 328 17 329
spec 311 1 330
spec 83 17 275
mp 300 331 332
mp 219 333 275
subst 252 25 5 296 334
mp 215 275 335
intro 336
imp 128 110
= 109 123
imp 339 80
all 340
imp 341 80
imp 342 167
imp 343 80
imp 338 344
imp 345 80
imp 346 252
spec 347 1 275
mp 270 348 275
mp 219 337 349
mp 80 275 350
intro 351
gen 352
mp 277 279 353
intro 354
dne 355
intro 356
dne 357
intro 358
intro 359
mp 274 275 360
imp 215 80
= 1 5
mp 267 275 275
intro 364
intro 365
mp 269 275 366
intro 367
dne 368
mp 362 275 275
mp 200 369 370
refl 1
law 372
subst 363 1 0 371 373
spec 88 17 275
subst 252 0 1 374 375
mp 219 275 376
intro 377
imp 304 347
imp 244 379
= 313 123
imp 381 80
all 382
imp 383 80
= 25 123
imp 385 80
all 386
imp 387 80
imp 388 288
= 124 17
imp 390 80
all 391
imp 392 80
imp 393 167
imp 394 80
imp 389 395
imp 396 80
imp 397 321
imp 317 398
imp 384 399
all 400
v n6
* 402 1
= 403 108
imp 404 80
all 405
imp 406 80
= 403 17
imp 408 80
all 409
imp 410 80
= 403 5
imp 412 80
all 413
imp 414 80
imp 205 415
imp 411 416
imp 407 417
all 418
all 419
spec 258 17 275
spec 420 5 421
spec 401 17 422
spec 380 1 423
mp 215 424 275
mp 300 425 332
mp 270 426 275
mp 219 275 427
intro 428
mp 362 378 429
intro 430
dne 431
intro 432
gen 433
intro 434
mp 273 361 435
intro 436
gen 437
gen 438
intro 439
imp 113 80
= 240 18
imp 442 80
all 443
imp 444 80
= 313 108
imp 446 80
all 447
imp 448 80
= 313 142
imp 450 80
all 451
imp 452 80
imp 453 321
imp 449 454
= 403 18
imp 456 80
all 457
imp 458 80
imp 459 415
imp 411 460
all 461
spec 238 108 275
spec 462 5 463
spec 455 1 464
mp 248 465 275
= 1 18
mp 201 275 275
intro 468
intro 469
mp 204 275 470
intro 471
dne 472
= 124 5
imp 474 80
all 475
imp 476 80
imp 477 80
= 8 123
imp 479 80
all 480
imp 481 80
imp 478 482
spec 182 17 275
spec 483 5 484
mp 441 485 275
mp 200 473 486
refl 8
law 488
subst 467 8 17 487 489
subst 321 17 8 490 275
mp 445 466 491
mp 252 275 492
intro 493
mp 202 275 275
intro 495
intro 496
mp 204 275 497
intro 498
dne 499
mp 113 500 275
subst 363 1 0 501 373
spec 88 108 275
subst 321 0 1 502 503
mp 252 275 504
intro 505
mp 441 494 506
intro 507
dne 508
intro 509
intro 510
intro 511
gen 512
gen 513
gen 514
gen 515
mp 259 440 516
intro 517
+ 108 17
= 240 519
imp 520 80
all 521
+ 123 108
+ 523 1
= 524 123
imp 525 80
all 526
imp 527 80
= 17 0
= 1 108
refl 17
law 531
subst 530 17 0 275 532
spec 88 123 275
subst 415 0 17 533 534
intro 535
= 109 0
imp 537 80
all 538
imp 539 80
spec 233 17 275
+ 108 123
+ 542 1
+ 0 123
= 543 544
imp 545 80
all 546
imp 547 80
+ 305 1
+ 0 5
= 549 550
imp 551 80
all 552
imp 553 80
= 124 0
imp 555 80
all 556
imp 557 80
imp 554 558
+ 312 5
+ 560 1
= 561 18
imp 562 80
all 563
imp 564 80
+ 312 1
= 566 17
imp 567 80
all 568
imp 569 80
imp 565 570
all 571
spec 150 17 275
spec 572 0 573
spec 559 108 574
= 524 544
imp 576 80
all 577
imp 578 80
= 543 523
imp 580 80
all 581
imp 582 80
+ 123 312
+ 584 1
+ 312 123
= 585 586
imp 587 80
all 588
imp 589 80
+ 586 1
= 591 5
imp 592 80
all 593
imp 594 80
= 585 5
imp 596 80
all 597
imp 598 80
imp 595 599
imp 590 600
+ 0 108
+ 312 402
+ 603 1
= 604 17
imp 605 80
all 606
imp 607 80
= 604 5
imp 609 80
all 610
imp 611 80
imp 104 612
imp 608 613
all 614
+ 17 108
spec 121 616 275
spec 615 519 617
spec 601 602 618
= 616 519
= 542 1
imp 621 599
spec 106 616 275
spec 622 519 623
= 1 523
+ 1 123
= 124 626
spec 15 108 275
spec 627 17 628
refl 519
law 630
subst 625 519 616 629 631
mp 620 624 632
mp 583 619 633
= 124 544
imp 635 80
all 636
imp 637 80
= 591 312
imp 639 80
all 640
imp 641 80
= 566 5
imp 643 80
all 644
imp 645 80
imp 646 595
imp 642 647
+ 402 312
+ 649 1
= 650 17
imp 651 80
all 652
imp 653 80
= 650 5
imp 655 80
all 656
imp 657 80
imp 104 658
imp 654 659
all 660
spec 121 519 275
spec 661 108 662
spec 648 602 663
mp 528 664 275
= 108 602
= 123 1
imp 667 646
spec 106 108 275
spec 668 602 669
= 1 544
spec 3 108 275
refl 602
law 673
subst 671 602 108 672 674
mp 666 670 675
mp 638 665 676
mp 579 634 677
mp 548 575 678
mp 540 541 679
mp 529 536 680
intro 681
* 312 5
+ 683 1
= 684 123
imp 685 80
all 686
imp 687 80
= 524 683
imp 689 80
all 690
imp 691 80
* 402 17
= 591 693
imp 694 80
all 695
imp 696 80
+ 693 1
= 698 5
imp 699 80
all 700
imp 701 80
imp 702 595
imp 697 703
spec 661 240 662
spec 704 108 705
= 519 240
= 523 1
imp 708 595
spec 106 519 275
spec 709 240 710
= 1 683
refl 240
law 713
subst 712 240 519 275 714
mp 707 711 715
mp 692 706 716
* 312 17
+ 718 1
= 719 123
imp 720 80
all 721
imp 722 80
= 684 718
imp 724 80
all 725
imp 726 80
* 402 108
= 698 728
imp 729 80
all 730
imp 731 80
+ 728 1
= 733 5
imp 734 80
all 735
imp 736 80
imp 737 702
imp 732 738
v n7
* 740 108
+ 741 1
= 742 17
imp 743 80
all 744
imp 745 80
= 742 5
imp 747 80
all 748
imp 749 80
imp 104 750
imp 746 751
all 752
* 123 5
spec 121 240 275
spec 753 754 755
spec 739 108 756
= 566 312
imp 758 80
all 759
imp 760 80
+ 402 1
= 762 402
imp 763 80
all 764
imp 765 80
* 402 5
= 698 767
imp 768 80
all 769
imp 770 80
imp 104 771
imp 766 772
+ 740 1
= 774 740
imp 775 80
all 776
imp 777 80
* 740 17
+ 779 1
* 740 5
= 780 781
imp 782 80
all 783
imp 784 80
imp 104 785
imp 778 786
all 787
v n8
+ 789 1
= 790 108
imp 791 80
all 792
imp 793 80
* 789 17
+ 795 1
= 796 131
imp 797 80
all 798
imp 799 80
imp 104 800
imp 794 801
all 802
all 803
spec 140 123 275
spec 804 123 805
spec 788 1 806
spec 773 5 807
spec 93 123 275
mp 761 808 809
spec 292 1 293
mp 176 811 275
mp 180 810 812
mp 727 757 813
= 754 108
= 718 1
imp 816 737
spec 106 754 275
spec 817 108 818
mp 815 819 275
mp 723 814 820
mp 688 717 821
mp 528 682 822
mp 449 275 823
intro 824
= 403 123
imp 826 80
all 827
imp 828 80
spec 827 1 275
+ 123 313
= 831 523
+ 1 767
= 833 626
= 767 123
imp 834 835
+ 1 779
= 837 13
= 779 5
imp 838 839
all 840
spec 46 313 275
spec 841 108 842
spec 836 123 843
+ 312 767
= 845 1
+ 718 313
+ 728 767
= 848 1
* 312 25
* 402 142
= 851 1
= 851 403
refl 850
law 854
subst 853 25 5 275 855
subst 852 683 523 275 856
= 1 851
* 402 109
+ 728 403
= 859 860
* 740 8
* 740 1
+ 781 863
= 862 864
all 865
spec 71 312 275
spec 866 17 867
spec 861 1 868
subst 858 850 847 869 855
subst 849 850 523 857 870
= 845 833
= 1 728
refl 718
law 874
subst 873 718 123 275 875
refl 831
law 877
subst 872 123 718 876 878
subst 846 847 523 871 879
mp 832 844 880
mp 446 830 881
intro 882
mp 829 275 883
intro 884
gen 885
mp 103 275 886
intro 887
dne 888
mp 449 275 889
intro 890
mp 176 825 891
intro 892
dne 893
mp 449 275 894
intro 895
gen 896
mp 522 275 897
intro 898
dne 899
mp 248 275 900
intro 901
gen 902
mp 214 275 903
intro 904
dne 905
intro 906
intro 907
gen 908
gen 909
gen 910
mp 239 518 911
intro 912
spec 195 1 275
spec 194 0 914
mp 232 915 275
spec 98 1 275
mp 98 916 917
intro 918
gen 919
mp 234 913 920
intro 921
imp 522 80
= 313 523
imp 924 80
all 925
imp 926 80
* 123 8
= 928 519
spec 925 8 275
* 312 18
= 931 1
+ 754 240
+ 718 683
= 934 1
+ 108 240
+ 123 683
= 937 124
refl 936
law 939
subst 938 240 17 275 940
+ 1 683
= 934 942
refl 933
law 944
subst 943 754 108 275 945
subst 935 936 519 941 946
= 850 847
* 402 8
+ 767 403
= 949 950
all 951
spec 71 123 275
spec 952 5 953
spec 948 1 954
subst 932 933 519 947 955
mp 929 930 956
intro 957
mp 927 275 958
intro 959
gen 960
mp 247 275 961
intro 962
dne 963
mp 923 275 964
intro 965
gen 966
mp 214 275 967
intro 968
dne 969
intro 970
intro 971
gen 972
gen 973
gen 974
mp 228 922 975
intro 976
imp 342 197
imp 128 167
imp 979 80
imp 978 980
imp 981 80
imp 982 80
all 983
imp 984 80
spec 983 1 275
intro 275
mp 201 275 987
mp 113 275 275
intro 989
dne 990
intro 991
mp 202 988 992
intro 993
mp 205 986 994
intro 995
mp 985 275 996
intro 997
gen 998
mp 179 812 999
intro 1000
dne 1001
mp 208 275 1002
intro 1003
+ 1 0
= 1005 5
imp 180 1006
= 0 0
imp 104 1008
imp 1009 80
imp 1007 1010
imp 1011 80
spec 206 0 275
+ 5 0
= 1014 1
spec 194 5 914
mp 180 1016 275
mp 104 1017 275
add0 1
law 1019
subst 1015 1 5 1018 1020
intro 1021
mp 1007 275 1022
refl 0
law 1024
intro 1025
mp 1009 1023 1026
intro 1027
mp 1012 1013 1028
intro 1029
mp 208 275 1030
intro 1031
mp 176 1004 1032
intro 1033
dne 1034
gen 1035
gen 1036
mp 210 977 1037
intro 1038
= 153 17
imp 1040 80
all 1041
imp 1042 80
spec 165 5 275
s 108
+ 1045 1
= 1046 17
imp 1047 80
all 1048
imp 1049 80
= 1046 5
imp 1051 80
all 1052
imp 1053 80
imp 104 1054
imp 1050 1055
s 123
+ 1057 1
= 1058 17
imp 1059 80
all 1060
imp 1061 80
= 1058 5
imp 1063 80
all 1064
imp 1065 80
imp 104 1066
imp 1062 1067
all 1068
spec 121 6 275
spec 1069 1 1070
spec 1056 5 1071
= 17 1
imp 1073 80
imp 1074 1054
imp 117 1075
spec 191 5 275
spec 1076 1 1077
mp 104 1078 275
mp 184 1079 275
mp 188 1072 1080
mp 180 1081 275
mp 1043 1044 1082
intro 1083
dne 1084
intro 1085
intro 1086
gen 1087
gen 1088
mp 196 1039 1089
intro 1090
spec 174 1 275
mp 168 1092 275
= 1058 108
imp 1094 80
all 1095
imp 1096 80
spec 1095 1 275
+ 1057 5
= 1099 1
+ 123 17
= 1 1101
refl 142
law 1103
subst 1102 142 17 275 1104
subst 530 17 142 1105 532
= 1099 124
= 1 17
refl 5
law 1109
subst 1108 5 169 275 1110
+ 1 108
+ 51 1112
+ 108 169
+ 123 6
= 1 1115
= 1115 1
+ 51 1
+ 108 1118
+ 51 5
+ 123 1120
= 1121 1
+ 51 109
+ 51 305
= 1124 1118
spec 627 1 628
refl 1123
law 1127
subst 1125 109 1112 1126 1128
+ 123 1118
+ 51 124
= 1130 1131
+ 312 8
+ 5 566
= 1133 1134
all 1135
spec 34 108 275
spec 1136 51 1137
spec 1132 1 1138
subst 1122 1123 1113 1129 1139
= 1115 124
= 6 1
+ 1 51
spec 15 1 275
spec 14 51 1144
+ 5 51
= 1 1146
= 1146 1
s 1005
s 1014
= 1150 169
refl 1149
law 1152
subst 1151 1005 1 1020 1153
addS 1 0
law 1155
subst 1148 1149 169 1154 1156
refl 1143
law 1158
subst 1147 1143 169 1157 1159
subst 1142 1143 1118 1145 1160
refl 1114
law 1162
subst 1141 169 1118 1161 1163
subst 1117 1119 1113 1140 1164
subst 1116 1114 1113 1165 1163
+ 51 108
+ 1167 1
+ 51 123
+ 1169 5
= 1170 1
+ 1169 1
= 1172 1131
+ 1120 1
+ 51 8
= 1174 1175
all 1176
spec 23 51 275
spec 1177 108 1178
spec 1173 1 1179
subst 1171 1123 1113 1129 1180
= 1099 13
= 1057 1
+ 108 51
spec 627 51 628
+ 123 51
= 1 1186
= 1186 1
+ 108 0
s 1189
+ 123 0
s 1191
= 1192 169
add0 108
law 1194
refl 1190
law 1196
subst 1193 1189 108 1195 1197
addS 108 0
law 1199
subst 1188 1190 1045 1198 1200
refl 1184
law 1202
subst 1187 1184 1045 1201 1203
subst 1183 1184 1167 1185 1204
refl 1046
law 1206
subst 1182 1045 1167 1205 1207
subst 1100 1168 1113 1181 1208
subst 1100 1113 1114 1166 1209
subst 1107 169 5 1111 1210
subst 1100 142 17 1106 1211
mp 1047 1098 1212
intro 1213
mp 1097 275 1214
intro 1215
gen 1216
mp 172 1093 1217
intro 1218
dne 1219
mp 1050 275 1220
intro 1221
= 108 1
= 108 109
subst 363 1 0 275 373
= 1 1189
+ 17 0
add0 17
law 1228
refl 1227
law 1230
subst 1226 1227 17 1229 1231
subst 1224 0 1 1225 1232
subst 1223 25 5 275 1233
mp 37 275 1234
intro 1235
dne 1236
mp 1050 275 1237
intro 1238
mp 168 1222 1239
intro 1240
dne 1241
mp 1050 275 1242
intro 1243
gen 1244
mp 103 275 1245
intro 1246
dne 1247
intro 1248
intro 1249
gen 1250
gen 1251
mp 192 1091 1252
intro 1253
imp 188 80
= 8 152
imp 1256 80
all 1257
imp 1258 80
imp 1255 1259
all 1260
imp 182 1261
all 1262
imp 98 80
imp 1264 232
all 1265
ind 182
mp 98 275 917
intro 1268
dne 1269
intro 1270
gen 1271
mp 1266 1267 1272
= 25 1045
imp 1274 80
all 1275
imp 1276 80
= 8 1057
imp 1278 80
all 1279
imp 1280 80
spec 159 1 275
spec 158 17 1282
spec 483 1 275
= 1058 6
imp 1285 80
all 1286
imp 1287 80
imp 477 1288
spec 159 17 275
spec 1289 1 1290
mp 117 1291 275
subst 1066 169 5 1111 1292
mp 1050 275 1293
intro 1294
mp 287 1284 1295
mp 291 1283 1296
subst 1281 169 5 1111 1297
mp 1277 275 1298
intro 1299
gen 1300
mp 172 1093 1301
intro 1302
dne 1303
mp 1259 275 1304
intro 1305
= 8 1045
imp 1307 80
all 1308
imp 1309 80
spec 98 6 275
subst 1310 0 1 1225 1311
mp 1259 275 1312
intro 1313
mp 168 1306 1314
intro 1315
dne 1316
intro 1317
gen 1318
intro 1319
gen 1320
mp 1263 1273 1321
mp 183 1254 1322
intro 1323
= 169 0
imp 1325 80
= 6 169
imp 1327 80
all 1328
imp 1329 80
imp 1326 1330
imp 174 1331
all 1332
imp 1008 80
= 0 169
imp 1335 80
all 1336
imp 1337 80
imp 1334 1338
ind 174
mp 1008 275 1025
intro 1341
dne 1342
intro 1343
mp 1339 1340 1344
= 169 169
spec 1328 1 275
refl 169
law 1348
mp 1346 1347 1349
intro 1350
intro 1351
intro 1352
gen 1353
mp 1333 1345 1354
mp 175 1324 1355
intro 1356
nz 1
law 1358
+ 5 169
= 1360 1014
+ 1 6
= 1362 1005
= 6 0
imp 1363 1364
+ 1 152
= 1366 13
= 152 5
imp 1367 1368
all 1369
spec 46 169 275
spec 1370 0 1371
spec 1365 5 1372
+ 17 6
= 1374 1
+ 152 5
= 1376 1
= 1 1227
add0 5
law 1379
refl 1014
law 1381
subst 1378 1014 5 1380 1382
subst 1377 5 1014 1383 275
+ 51 13
= 1 1376
+ 51 17
+ 1387 5
= 1388 1
+ 51 18
= 1390 1118
= 25 42
spec 15 5 275
spec 1392 1 1393
refl 1175
law 1395
subst 1391 8 13 1394 1396
+ 1387 1
+ 51 25
= 1398 1399
spec 1177 5 1178
spec 1400 1 1401
subst 1389 1175 1385 1397 1402
= 1376 13
= 152 1
spec 1392 51 1393
+ 17 51
= 1 1407
= 1407 1
s 1227
= 1410 169
refl 1150
law 1412
subst 1411 1014 5 1380 1413
addS 5 0
law 1415
subst 1409 1150 6 1414 1416
refl 1146
law 1418
subst 1408 1146 6 1417 1419
subst 1405 1146 1120 1406 1420
refl 7
law 1422
subst 1404 6 1120 1421 1423
subst 1377 1174 1385 1403 1424
subst 1386 7 1385 1425 1423
+ 5 1118
+ 17 1120
= 1428 1
+ 17 1118
= 1430 1399
+ 108 8
+ 5 109
= 1432 1433
all 1434
spec 34 5 275
spec 1435 51 1436
spec 1431 1 1437
subst 1429 1175 1385 1397 1438
= 1374 25
refl 1360
law 1441
subst 1440 169 1118 1161 1442
subst 1375 1427 1385 1439 1443
subst 1375 1385 7 1426 1444
subst 1375 7 1014 1384 1445
mp 1361 1373 1446
mp 1325 1359 1447
mp 80 275 1448
intro 1449
gen 1450
mp 163 275 1451
intro 1452
dne 1453
intro 1454
gen 1455
mp 166 1357 1456
intro 1457
= 1046 152
imp 1459 80
all 1460
imp 1461 80
spec 1460 1 275
+ 1045 5
= 1464 169
= 1 142
refl 25
law 1467
subst 1466 25 5 275 1468
subst 1108 5 25 1469 1110
= 1464 1
+ 51 42
s 25
s 142
= 1 1474
= 1474 1
+ 42 51
+ 5 108
+ 1478 51
= 1479 1
+ 1 1387
= 1427 1175
spec 34 1 275
spec 33 51 1483
spec 1482 17 1484
+ 1 1407
+ 5 1184
= 1487 8
= 109 1112
spec 15 17 275
spec 1489 51 1490
refl 1486
law 1492
subst 1488 1407 1387 1491 1493
+ 1478 1
= 1495 1433
spec 23 1 275
spec 22 17 1497
spec 1496 51 1498
subst 1480 1486 1481 1494 1499
subst 1480 1481 1472 1485 1500
s 42
= 1 1479
+ 42 0
s 1504
+ 1478 0
s 1506
= 1507 169
add0 42
law 1509
refl 1505
law 1511
subst 1508 1504 42 1510 1512
addS 42 0
law 1514
subst 1480 1505 1502 1513 1515
refl 1477
law 1517
subst 1503 1477 1502 1516 1518
= 1474 169
spec 1489 1 1490
refl 1473
law 1522
subst 1520 25 42 1521 1523
subst 1476 1502 1477 1519 1524
subst 1476 1477 1472 1501 1525
subst 1475 1473 1472 1526 1523
+ 1167 5
= 1528 1
+ 51 142
= 1530 1118
refl 1399
law 1532
subst 1531 25 42 1521 1533
= 1168 1123
spec 1177 17 1178
spec 1535 1 1536
subst 1529 1399 1472 1534 1537
= 1464 13
= 1045 1
= 1 1184
= 1184 1
= 1190 169
refl 1410
law 1544
subst 1543 1227 17 1229 1545
addS 17 0
law 1547
subst 1542 1410 152 1546 1548
refl 1407
law 1550
subst 1541 1407 152 1549 1551
subst 1540 1407 1387 1491 1552
refl 153
law 1554
subst 1539 152 1387 1553 1555
subst 1471 1398 1472 1538 1556
subst 1471 1472 1473 1527 1557
subst 1465 25 5 1470 1558
mp 154 1463 1559
intro 1560
mp 1462 275 1561
intro 1562
gen 1563
mp 103 275 1564
intro 1565
dne 1566
intro 1567
gen 1568
gen 1569
mp 160 1458 1570
intro 1571
spec 126 1 275
+ 109 5
= 1574 18
= 549 109
= 305 108
imp 1576 1577
+ 312 17
+ 1579 1
= 1580 8
= 1579 5
imp 1581 1582
all 1583
spec 40 109 275
spec 1584 17 1585
spec 1578 5 1586
+ 305 17
= 1588 1
+ 1 1478
+ 1101 5
= 1 1591
= 1591 1
+ 17 123
+ 1594 5
= 1595 1
+ 5 1112
spec 1435 1 1436
spec 32 108 1598
+ 17 305
= 1600 25
refl 1433
law 1602
subst 1601 109 1112 1126 1603
+ 1594 1
+ 17 124
= 1605 1606
= 143 1432
all 1608
spec 23 5 275
spec 1609 108 1610
spec 1607 1 1611
subst 1596 1433 1597 1604 1612
subst 1596 1597 1590 1599 1613
= 1591 13
spec 627 5 628
refl 143
law 1617
subst 1615 142 1478 1616 1618
subst 1593 1495 1590 1614 1619
subst 1592 143 1590 1620 1618
+ 1112 5
+ 5 123
+ 1623 17
= 1624 1
+ 1 142
+ 5 1101
= 1627 8
refl 1626
law 1629
subst 1628 142 1478 1616 1630
+ 1623 1
+ 5 124
= 1632 1633
spec 22 108 1497
spec 1634 5 1635
subst 1625 1626 1590 1631 1636
= 1588 42
refl 1574
law 1639
subst 1638 109 1112 1126 1640
subst 1589 1622 1590 1637 1641
subst 1589 1590 143 1621 1642
subst 1589 143 18 275 1643
mp 1575 1587 1644
mp 110 1573 1645
intro 1646
mp 128 275 1647
intro 1648
gen 1649
mp 146 275 1650
intro 1651
dne 1652
intro 1653
gen 1654
gen 1655
gen 1656
mp 151 1572 1657
intro 1658
* 312 108
+ 1660 1
= 1661 129
imp 1662 80
all 1663
imp 1664 80
* 402 123
+ 1666 1
= 1667 1660
imp 1668 80
all 1669
imp 1670 80
* 5 108
+ 1672 240
+ 1660 1673
= 1674 129
spec 1669 1673 275
* 17 123
+ 1677 61
+ 1666 1678
* 1 108
= 1679 1680
= 1 312
+ 402 17
= 1 1683
refl 560
law 1685
subst 1684 560 123 275 1686
refl 123
law 1688
subst 1682 123 560 1687 1689
* 1683 5
+ 1677 1691
+ 1666 1692
* 1683 1
= 1693 1694
= 1 305
refl 109
law 1697
subst 1696 109 17 275 1698
subst 530 17 109 1699 532
= 1693 1
* 1 312
* 108 312
+ 1672 1703
+ 1702 1704
+ 61 1705
* 560 109
* 1683 305
= 1 1708
= 1708 1
+ 5 312
* 1711 1112
+ 17 402
* 1713 1623
= 1714 1
+ 61 1672
+ 1702 1703
+ 1716 1717
* 5 17
+ 1719 1677
* 5 402
* 123 402
+ 1721 1722
+ 1720 1723
= 1724 1
+ 1672 1717
+ 61 1726
+ 1677 1723
+ 1719 1728
+ 1719 1
= 1729 1730
+ 1721 1
+ 1677 1732
+ 1677 1
+ 1721 1734
= 1733 1735
+ 1703 8
+ 1703 1
+ 5 1738
= 1737 1739
all 1740
spec 34 1672 275
spec 1741 1702 1742
spec 1736 1703 1743
refl 1727
law 1745
subst 1731 1726 1705 1744 1746
+ 1720 1
+ 1719 1734
= 1748 1749
* 17 108
+ 1751 5
+ 1752 1
+ 1751 8
= 1753 1754
all 1755
spec 23 61 275
spec 1756 1672 1757
spec 1750 1717 1758
subst 1725 1727 1706 1747 1759
* 5 1112
* 312 1112
+ 1761 1762
* 17 1623
* 402 1623
+ 1764 1765
= 1766 1
+ 1716 1762
+ 1720 1765
= 1769 1748
= 1765 1
+ 313 1660
+ 767 1666
= 1773 1
+ 1702 1660
+ 1721 1666
= 1776 1732
* 1 402
= 403 1778
spec 63 312 275
spec 1779 108 1780
refl 1775
law 1782
subst 1777 1660 1703 1781 1783
+ 1 1666
= 1773 1785
spec 1779 1 1780
refl 1772
law 1788
subst 1786 313 1702 1787 1789
subst 1774 1775 1717 1784 1790
spec 866 1 867
spec 951 108 1792
subst 1771 1772 1717 1791 1793
refl 1768
law 1795
subst 1770 1762 1717 1794 1796
+ 1 1765
= 1766 1798
= 1764 1
+ 56 1672
+ 66 1677
+ 1 1677
= 1802 1803
* 1 17
= 67 1805
spec 63 5 275
spec 1806 1 1807
refl 1801
law 1809
subst 1804 56 61 1808 1810
* 108 8
+ 131 211
= 1812 1813
all 1814
spec 71 5 275
spec 1815 1 1816
spec 69 108 1817
subst 1800 1801 1716 1811 1818
refl 1763
law 1820
subst 1799 1761 1716 1819 1821
subst 1767 1768 1718 1797 1822
* 1713 1
+ 67 403
= 1824 1825
* 142 1
+ 211 56
= 1827 1828
all 1829
spec 77 5 275
spec 1830 312 1831
spec 1826 1112 1832
subst 1715 1763 1718 1823 1833
subst 1715 1718 1706 1760 1834
* 1711 109
* 1713 305
= 1837 1824
refl 1836
law 1839
subst 1838 109 1112 1126 1840
* 1 305
= 1708 1842
+ 1 402
= 762 1844
spec 15 312 275
spec 1845 5 1846
refl 1707
law 1848
subst 1843 560 1711 1847 1849
subst 1710 1836 1712 1841 1850
subst 1710 1712 1706 1835 1851
subst 1709 1707 1706 1852 1849
+ 1702 1672
+ 61 1854
+ 1703 1855
+ 1721 1677
+ 1719 1857
+ 1722 1858
= 1859 1
+ 1703 1854
+ 61 1861
+ 1722 1857
+ 1719 1863
= 1864 1730
= 1863 1
+ 1703 1672
+ 1702 1867
+ 1722 1677
+ 1721 1869
= 1870 1732
+ 1722 1
+ 1 1722
= 1872 1873
spec 15 1703 275
spec 1874 1672 1875
refl 1868
law 1877
subst 1871 1867 1704 1876 1878
+ 1722 1732
+ 1721 1872
= 1880 1881
* 312 740
+ 1883 8
+ 1883 1
+ 5 1885
= 1884 1886
all 1887
spec 34 1703 275
spec 1888 1702 1889
spec 1882 1672 1890
subst 1866 1868 1705 1879 1891
refl 1862
law 1893
subst 1865 1861 1705 1892 1894
+ 1722 1730
+ 1719 1872
= 1896 1897
spec 1888 61 1889
spec 1898 1854 1899
subst 1860 1862 1706 1895 1900
* 560 1
+ 1672 1902
+ 1703 1903
+ 1722 1692
= 1905 1872
= 1692 1
+ 61 1702
+ 1672 1908
+ 1719 1721
+ 1677 1910
= 1911 1
+ 1672 1702
+ 61 1913
+ 1677 1721
+ 1719 1915
= 1916 1730
= 1734 1803
spec 15 1672 275
spec 1918 1702 1919
refl 1914
law 1921
subst 1917 1913 1854 1920 1922
+ 1677 1730
= 1924 1749
spec 1741 61 1742
spec 1925 1702 1926
subst 1912 1914 1855 1923 1927
= 1692 1734
= 1691 1
* 1711 1
* 1713 5
= 1932 1
+ 56 313
+ 66 767
= 1935 1
+ 61 313
+ 1719 767
= 1938 1730
refl 1937
law 1940
subst 1939 313 1702 1787 1941
= 1935 833
refl 1934
law 1944
subst 1943 56 61 1808 1945
subst 1936 1937 1908 1942 1946
spec 1826 1 1832
subst 1933 1934 1908 1947 1948
= 1691 61
refl 1902
law 1951
subst 1950 560 1711 1847 1952
subst 1930 1931 1908 1949 1953
refl 1903
law 1955
subst 1929 1902 1908 1954 1956
subst 1907 1909 1855 1928 1957
refl 1904
law 1959
subst 1906 1903 1855 1958 1960
+ 1 1692
= 1693 1962
+ 1660 1903
refl 1964
law 1965
subst 1963 1660 1703 1781 1966
subst 1701 1904 1856 1961 1967
subst 1701 1856 1706 1901 1968
subst 1701 1706 1707 1853 1969
subst 1695 109 17 1700 1970
subst 1681 560 123 1690 1971
mp 1675 1676 1972
intro 1973
mp 1671 275 1974
intro 1975
gen 1976
mp 112 275 1977
intro 1978
dne 1979
mp 1665 275 1980
intro 1981
gen 1982
mp 127 275 1983
intro 1984
dne 1985
intro 1986
intro 1987
gen 1988
gen 1989
gen 1990
gen 1991
mp 141 1659 1992
intro 1993
= 566 108
imp 1995 80
all 1996
imp 1997 80
+ 123 8
= 1999 17
spec 1996 8 275
+ 312 18
= 2002 1
= 2002 13
= 1 123
= 1 1579
refl 305
law 2007
subst 2006 305 108 275 2008
refl 108
law 2010
subst 2005 108 305 2009 2011
+ 1 1623
+ 1579 5
= 1 2014
= 2014 1
+ 17 312
+ 2017 5
= 2018 1
+ 5 626
spec 32 123 1598
+ 17 560
= 2022 25
+ 1 312
= 566 2024
spec 15 123 275
spec 2025 1 2026
refl 1633
law 2028
subst 2023 124 626 2027 2029
+ 2017 1
+ 17 566
= 2031 2032
spec 1609 123 1610
spec 2033 1 2034
subst 2019 1633 2020 2030 2035
subst 2019 2020 2013 2021 2036
= 2014 13
spec 2025 5 2026
refl 549
law 2040
subst 2038 305 1623 2039 2041
subst 2016 1632 2013 2037 2042
subst 2015 549 2013 2043 2041
+ 123 13
+ 5 17
+ 312 2046
= 2047 1
+ 1 305
+ 5 1579
= 2050 8
refl 2049
law 2052
subst 2051 305 1623 2039 2053
+ 402 8
+ 5 762
= 2055 2056
all 2057
spec 34 123 275
spec 2058 1 2059
spec 1135 5 2060
subst 2048 2049 2013 2054 2061
= 2002 566
refl 1999
law 2064
subst 2063 8 13 1394 2065
subst 2003 2045 2013 2062 2066
subst 2003 2013 549 2044 2067
subst 2004 305 108 2012 2068
subst 2003 109 17 1700 2069
mp 2000 2001 2070
intro 2071
mp 1998 275 2072
intro 2073
gen 2074
mp 112 275 2075
intro 2076
dne 2077
mp 393 275 2078
intro 2079
gen 2080
mp 112 275 2081
intro 2082
dne 2083
intro 2084
intro 2085
gen 2086
gen 2087
gen 2088
mp 122 1994 2089
intro 2090
spec 102 0 275
= 1227 1
subst 2093 5 1 275 1380
mp 1015 2092 2094
intro 2095
intro 2096
gen 2097
gen 2098
mp 107 2091 2099
intro 2100
spec 96 1 275
spec 3 1 275
mp 3 2102 2103
intro 2104
gen 2105
mp 99 2101 2106
intro 2107
= 1005 1
spec 91 0 275
mp 2109 2110 1020
intro 2111
gen 2112
mp 94 2108 2113
intro 2114
* 1 0
= 2116 0
spec 86 0 275
mul0 1
law 2119
mp 2117 2118 2120
intro 2121
gen 2122
mp 89 2115 2123
intro 2124
spec 81 51 275
spec 53 1 275
mp 53 2126 2127
intro 2128
gen 2129
mp 84 2125 2130
intro 2131
* 519 5
= 2133 1
* 1 18
* 5 519
= 2136 1
+ 1805 61
+ 1672 1719
= 2139 1
+ 67 61
+ 131 1719
+ 131 1
= 2142 2143
spec 63 1 275
spec 62 5 2145
refl 2141
law 2147
subst 2144 61 56 2146 2148
+ 1 1719
= 2139 2150
spec 62 17 2145
refl 2138
law 2153
subst 2151 1805 67 2152 2154
subst 2140 2141 74 2149 2155
* 5 109
+ 1672 56
= 2157 2158
spec 71 1 275
spec 70 17 2160
spec 2159 5 2161
subst 2137 2138 74 2156 2162
* 519 1
* 1 519
= 2164 2165
spec 63 18 275
spec 2166 1 2167
subst 2134 2135 74 2163 2168
gen 2169
gen 2170
gen 2171
mp 78 2132 2172
intro 2173
* 17 1360
* 17 169
+ 66 2176
= 2175 2177
imp 69 2178
all 2179
* 5 1005
* 5 0
+ 56 2182
= 2181 2183
ind 69
* 17 1014
= 2186 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2190 2191
* 17 0
= 1 2193
mul0 5
law 2195
refl 2182
law 2197
subst 2194 2182 0 2196 2198
refl 2189
law 2200
subst 2192 0 2182 2199 2201
= 1 2190
add0 56
law 2204
subst 2203 2189 56 2205 2201
subst 2188 2189 2183 2202 2206
= 2186 67
refl 2181
law 2209
subst 2208 1005 1 1020 2210
subst 2187 56 2183 2207 2211
mp 2184 2185 2212
* 108 1374
= 2214 1
* 17 9
s 18
* 108 2217
= 2218 1
+ 65 17
* 108 18
+ 2221 108
= 2222 1
+ 68 17
* 108 17
+ 2225 131
+ 2226 108
= 2227 1
+ 67 17
+ 66 2229
+ 131 108
+ 2225 2231
+ 2225 1
= 2232 2233
* 108 6
= 1 2235
mulS 17 1
law 2237
refl 2176
law 2239
subst 2236 2176 2229 2238 2240
refl 2230
law 2242
subst 2234 2229 2176 2241 2243
+ 2226 1
+ 2225 2143
= 2245 2246
* 123 108
+ 2248 5
+ 2249 1
+ 2248 8
= 2250 2251
all 2252
spec 23 66 275
spec 2253 67 2254
spec 2247 17 2255
subst 2228 2230 2177 2244 2256
= 2222 1112
refl 2220
law 2259
subst 2258 65 68 275 2260
subst 2223 2224 2177 2257 2261
mulS 17 8
law 2263
subst 2219 2220 2177 2262 2264
= 2214 211
addS 5 1
law 2267
refl 2175
law 2269
subst 2266 1360 9 2268 2270
subst 2215 2216 2177 2265 2271
intro 2272
gen 2273
mp 2180 2213 2274
gen 2275
gen 2276
mp 72 2174 2277
intro 2278
* 5 169
* 169 5
= 2280 2281
imp 62 2282
all 2283
= 2116 48
ind 62
= 2182 1
* 0 5
= 1 2288
spec 49 1 275
refl 48
law 2291
subst 2289 48 0 2290 2292
subst 2287 0 48 2293 2120
mp 2285 2286 2294
* 17 6
= 2296 1
+ 56 5
+ 66 17
= 2299 1
+ 61 5
* 6 17
= 1 2302
spec 59 1 275
spec 58 5 2304
refl 2281
law 2306
subst 2303 2281 2301 2305 2307
= 2299 42
refl 2298
law 2310
subst 2309 56 61 275 2311
subst 2300 2301 2281 2308 2312
mulS 5 1
law 2314
subst 2297 2298 2281 2313 2315
intro 2316
gen 2317
mp 2284 2295 2318
gen 2319
mp 64 2279 2320
intro 2321
* 6 169
+ 2280 169
= 2323 2324
imp 58 2325
all 2326
* 169 0
+ 2116 0
= 2328 2329
ind 58
* 6 0
= 2332 1
= 0 1
+ 2182 0
= 1 2335
add0 2116
law 2337
refl 2329
law 2339
subst 2336 2329 2116 2338 2340
= 1 2182
refl 2116
law 2343
subst 2342 2116 0 2120 2344
subst 2334 2116 2329 2341 2345
mul0 169
law 2347
subst 2333 0 2329 2346 2348
mp 2330 2331 2349
* 152 6
= 2351 1
+ 55 6
* 152 5
+ 2354 152
= 2355 1
+ 57 6
+ 66 5
+ 2358 152
= 2359 1
+ 57 5
s 2361
+ 2358 17
s 2363
= 2364 1
+ 2298 1
s 2366
+ 2299 5
s 2368
= 2369 1
+ 2298 169
+ 2299 6
= 2372 1362
= 1 2296
refl 2280
law 2375
subst 2374 2280 2298 2315 2376
refl 2371
law 2378
subst 2373 2298 2280 2377 2379
= 1 2372
addS 2298 1
law 2382
subst 2381 2371 2367 2383 2379
subst 2370 2371 2324 2380 2384
= 2364 169
+ 2358 1
+ 2191 5
= 2387 2388
+ 2225 5
+ 2390 1
+ 2233 5
= 2391 2392
all 2393
spec 29 56 275
spec 2394 1 2395
spec 2389 5 2396
refl 2362
law 2398
subst 2386 2361 2366 2397 2399
subst 2365 2367 2324 2385 2400
addS 57 5
law 2402
subst 2360 2362 2324 2401 2403
= 2355 1366
refl 2353
law 2406
subst 2405 55 57 275 2407
subst 2356 2357 2324 2404 2408
mulS 6 1
law 2410
subst 2352 2353 2324 2409 2411
intro 2412
gen 2413
mp 2327 2350 2414
gen 2415
mp 60 2322 2416
intro 2417
* 5 51
= 2419 1
+ 2116 1
+ 2182 5
= 2422 1
= 2422 13
refl 2421
law 2425
subst 2424 2116 0 2120 2426
subst 2423 2 1 2103 2427
mulS 1 0
law 2429
subst 2420 2421 1 2428 2430
gen 2431
mp 54 2418 2432
intro 2433
* 0 169
= 2435 0
imp 49 2436
all 2437
* 0 0
= 2439 0
ind 49
mul0 0
law 2442
mp 2440 2441 2443
* 0 6
= 2445 1
+ 48 0
+ 2288 0
= 2448 1
add0 48
law 2450
subst 2449 48 0 275 2451
mulS 0 1
law 2453
subst 2446 2447 0 2452 2454
intro 2455
gen 2456
mp 2438 2444 2457
mp 50 2434 2458
intro 2459
= 109 25
= 108 17
imp 2461 2462
= 124 8
= 123 5
imp 2464 2465
all 2466
spec 40 17 275
spec 2467 5 2468
spec 2463 1 2469
= 142 1
= 1478 1
spec 14 5 1144
subst 2472 13 8 2473 275
subst 2471 42 8 2474 1521
mp 36 2470 2475
intro 2476
gen 2477
gen 2478
gen 2479
mp 47 2460 2480
intro 2481
+ 17 169
= 2483 1360
imp 2484 37
imp 38 2485
all 2486
= 1014 1005
imp 2488 100
ind 38
subst 2093 1005 1 1020 275
subst 1073 1014 1 2491 1383
intro 2492
mp 2489 2490 2493
= 1473 9
inj 25 8
law 2496
+ 108 6
= 2498 1
subst 2499 1360 9 2268 275
= 1 2498
addS 17 1
law 2502
refl 2483
law 2504
subst 2501 2483 1473 2503 2505
subst 1476 2483 9 2500 2506
mp 2495 2497 2507
mp 36 275 2508
intro 2509
intro 2510
gen 2511
mp 2487 2494 2512
gen 2513
gen 2514
mp 41 2482 2515
intro 2516
+ 108 18
= 2518 1
+ 519 5
= 2520 1
+ 2046 1
+ 616 1
+ 17 109
= 2523 2524
spec 1609 17 1610
spec 2525 1 2526
= 2520 13
spec 1489 5 1490
refl 19
law 2530
subst 2528 18 2046 2529 2531
subst 2521 2522 31 2527 2532
= 1 2520
+ 519 1
+ 108 25
= 2535 2536
= 549 1999
all 2538
spec 23 17 275
spec 2539 5 2540
spec 2537 1 2541
subst 2534 19 20 2542 2531
subst 2519 19 31 2533 2543
gen 2544
gen 2545
gen 2546
mp 35 2517 2547
intro 2548
+ 17 13
+ 142 17
= 1 2551
spec 2539 1 2540
spec 1608 5 2553
refl 26
law 2555
subst 2552 26 2550 2554 2556
= 2518 109
refl 20
law 2559
subst 2558 8 13 1394 2560
subst 2519 2550 26 2557 2561
subst 2521 20 26 2562 2542
gen 2563
gen 2564
gen 2565
mp 30 2549 2566
intro 2567
+ 18 169
+ 17 1360
= 2569 2570
imp 21 2571
all 2572
+ 8 0
+ 5 1005
= 2574 2575
ind 21
+ 18 0
= 2578 1
= 18 25
= 1 1014
refl 1005
law 2582
subst 2581 1005 1 1020 2583
subst 2580 1 1005 2584 489
add0 8
law 2586
subst 2579 8 2575 2585 2587
mp 2576 2577 2588
+ 519 6
= 2590 1
s 19
s 2520
= 2593 1
s 20
s 2518
= 2596 1
+ 17 9
+ 108 2217
= 2599 109
= 1 1374
subst 2601 1360 9 2268 1442
refl 2598
law 2603
subst 2600 9 1360 2602 2604
= 1 2599
addS 17 8
law 2607
subst 2606 2598 2595 2608 2604
subst 2597 2598 2570 2605 2609
= 2593 169
refl 2592
law 2612
subst 2611 19 20 275 2613
subst 2594 2595 2570 2610 2614
addS 18 1
law 2616
subst 2591 2592 2570 2615 2617
intro 2618
gen 2619
mp 2573 2589 2620
gen 2621
gen 2622
mp 24 2568 2623
intro 2624
+ 169 5
= 1360 2626
imp 14 2627
all 2628
= 1005 2
ind 14
= 1 550
refl 2
law 2633
subst 2632 2 1 2103 2634
subst 1015 1 2 2635 1020
mp 2630 2631 2636
= 2217 1
s 13
+ 6 17
= 1 2640
spec 11 1 275
spec 10 5 2642
refl 2626
law 2644
subst 2641 2626 2639 2643 2645
= 2217 169
refl 9
law 2648
subst 2647 8 13 275 2649
subst 2638 2639 2626 2646 2650
subst 1375 9 2626 2651 2268
intro 2652
gen 2653
mp 2629 2637 2654
gen 2655
mp 16 2625 2656
intro 2657
+ 6 169
s 1360
= 2659 2660
imp 10 2661
all 2662
+ 169 0
= 2664 1149
ind 10
+ 6 0
= 2667 1
subst 1327 1 1005 2584 1349
add0 169
law 2670
subst 2668 169 1149 2669 2671
mp 2665 2666 2672
+ 152 6
= 2674 1
s 7
s 1376
= 2677 1
s 9
s 2217
= 2680 169
refl 2679
law 2682
subst 2681 9 1360 2602 2683
= 2677 169
refl 2676
law 2686
subst 2685 7 9 275 2687
subst 2678 2679 2660 2684 2688
addS 6 1
law 2690
subst 2675 2676 2660 2689 2691
intro 2692
gen 2693
mp 2663 2673 2694
gen 2695
mp 12 2658 2696
intro 2697
+ 0 169
= 2699 169
imp 3 2700
all 2701
+ 0 0
= 2703 0
ind 3
add0 0
law 2706
mp 2704 2705 2707
+ 0 6
= 2709 1
s 2
s 550
= 2712 169
refl 2711
law 2714
subst 2713 2 1 275 2715
addS 0 1
law 2717
subst 2710 2711 169 2716 2718
intro 2719
gen 2720
mp 2702 2708 2721
mp 4 2698 2722"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False))) → ((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False))) → ((((((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → ((n0 + n2) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = 0)) → False)) → False) → ((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False)))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∃ n3 : Nat, ((n0 * n3) = n2)))) → (((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∃ n2 : Nat, ((n1 + n2) = n0)))) ∧ ((((∃ n2 : Nat, ((n0 * n2) = n1)) → False) → (∃ n2 : Nat, ((n1 + n2) = n0))) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = n1)) → ((n0 + n2) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = 0))) → (∃ n3 : Nat, ((n0 * n3) = n2)))))))) :=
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
