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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 1 4
s 10
= 3 11
imp 12 6
all 13
imp 14 6
v n2
* 2 11
+ 17 0
= 16 18
imp 19 6
all 20
imp 21 6
imp 22 6
imp 15 23
imp 24 6
s 16
+ 26 2
v n6
= 27 28
imp 29 6
all 30
imp 31 6
s 4
+ 33 2
v n3
* 26 35
s 36
= 34 37
imp 38 6
all 39
imp 40 6
v n4
* 2 37
+ 43 4
= 42 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 41 49
imp 50 6
* 4 2
v n7
= 52 53
imp 54 6
all 55
imp 56 6
= 52 35
imp 58 6
all 59
imp 60 6
= 2 1
imp 61 62
imp 57 63
all 64
s 33
+ 66 2
s 26
* 68 35
s 69
= 67 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 33
= 42 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
imp 65 83
imp 65 6
= 34 70
imp 86 6
all 87
imp 88 6
+ 75 4
= 42 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 89 95
imp 96 6
imp 85 97
imp 98 6
imp 84 99
imp 100 6
imp 51 101
imp 32 102
all 103
all 104
s 35
+ 106 2
s 42
* 108 4
s 109
= 107 110
imp 111 6
all 112
imp 113 6
* 2 110
+ 115 35
= 16 116
imp 117 6
all 118
imp 119 6
imp 120 6
imp 114 121
imp 122 6
imp 123 6
imp 105 124
imp 125 6
imp 126 6
imp 25 127
imp 128 6
imp 129 6
all 130
imp 131 6
imp 132 6
all 133
imp 134 6
+ 4 2
= 136 1
imp 137 6
all 138
imp 139 6
imp 135 140
all 141
s 1
= 52 143
imp 144 6
all 145
imp 146 6
imp 142 147
imp 9 148
all 149"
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
imp 201 89
imp 253 219
all 254
all 255
+ 51 1
* 51 5
s 258
= 257 259
imp 260 89
all 261
imp 262 89
* 1 259
+ 264 0
= 17 265
imp 266 89
all 267
imp 268 89
imp 269 89
imp 263 270
imp 271 89
= 184 0
imp 273 89
all 274
imp 275 89
* 183 127
s 277
= 7 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 5
= 142 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
v n6
= 59 292
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
= 1 51
imp 300 301
imp 296 302
all 303
s 6
+ 305 1
s 183
* 307 127
s 308
= 306 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 6
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
imp 304 322
imp 304 89
= 7 309
imp 325 89
all 326
imp 327 89
+ 314 5
= 142 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 328 334
imp 335 89
imp 324 336
imp 337 89
imp 323 338
imp 339 89
imp 291 340
imp 276 341
all 342
all 343
imp 272 89
imp 344 345
imp 346 89
imp 347 89
imp 272 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
all 356
= 257 6
imp 358 89
all 359
imp 360 89
all 361
= 257 17
imp 363 89
all 364
imp 365 89
= 257 5
imp 367 89
all 368
imp 369 89
= 257 69
imp 371 89
all 372
imp 373 89
imp 370 374
imp 366 375
all 376
all 377
* 127 1
= 379 17
imp 380 89
all 381
imp 382 89
= 379 69
imp 384 89
all 385
imp 386 89
imp 383 387
all 388
all 389
all 390
imp 188 123
all 392
all 393
= 25 69
imp 395 89
all 396
imp 397 89
imp 370 398
all 399
all 400
= 8 127
imp 402 89
all 403
imp 404 89
= 59 17
imp 406 89
all 407
imp 408 89
imp 405 409
imp 370 410
all 411
imp 136 89
imp 412 413
imp 414 89
imp 415 89
imp 370 416
imp 417 89
imp 418 89
all 419
imp 420 89
all 421
all 422
s 127
= 7 424
imp 425 89
all 426
imp 427 89
* 424 1
+ 429 5
= 430 17
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
imp 437 89
all 438
imp 439 89
all 440
all 441
* 278 1
+ 443 5
= 444 142
imp 445 89
all 446
imp 447 89
imp 448 89
imp 282 449
imp 450 89
imp 451 291
all 452
all 453
all 454
all 455
imp 291 89
all 457
imp 458 89
all 459
all 460
all 461
imp 370 212
all 463
* 5 5
* 5 465
s 466
= 58 467
imp 468 89
all 469
imp 470 89
imp 370 471
all 472
* 127 17
* 474 59
* 163 70
= 475 476
all 477
all 478
all 479
all 480
= 257 142
imp 482 89
all 483
imp 484 89
= 8 142
imp 486 89
all 487
imp 488 89
v n5
= 59 490
imp 491 89
all 492
imp 493 89
imp 489 494
imp 370 495
all 496
= 25 127
imp 498 89
all 499
imp 500 89
* 183 490
s 502
* 503 5
* 424 490
s 505
* 506 1
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
imp 249 515
imp 501 516
imp 497 517
imp 485 518
all 519
all 520
all 521
all 522
s 70
* 5 524
+ 525 1
* 17 526
s 527
s 69
* 529 524
= 528 530
all 531
all 532
all 533
imp 219 300
imp 370 535
all 536
= 7 127
imp 538 89
all 539
imp 540 89
* 6 142
s 542
* 543 1
* 424 142
s 545
* 546 17
s 547
= 544 548
imp 549 89
all 550
imp 551 89
imp 541 552
all 553
imp 554 89
all 555
imp 556 89
imp 537 557
imp 366 558
all 559
all 560
s 429
+ 474 5
* 562 563
+ 17 564
* 1 563
+ 566 17
* 567 424
+ 568 5
= 565 569
all 570
all 571
all 572
all 573
= 184 546
imp 575 89
all 576
imp 577 89
* 1 546
+ 579 17
= 490 580
imp 581 89
all 582
imp 583 89
imp 584 89
imp 578 585
imp 586 89
* 546 1
= 588 5
imp 589 89
all 590
imp 591 89
+ 490 5
= 593 580
imp 594 89
all 595
imp 596 89
imp 597 89
imp 578 598
imp 599 89
imp 592 600
imp 587 601
all 602
all 603
all 604
all 605
all 606
= 257 127
imp 608 89
all 609
imp 610 89
= 59 142
imp 612 89
all 613
imp 614 89
imp 405 615
imp 370 616
all 617
= 5 580
imp 619 89
all 620
imp 621 89
imp 622 89
imp 578 623
imp 624 89
= 184 490
imp 626 89
all 627
imp 628 89
* 183 292
s 630
= 7 631
imp 632 89
all 633
imp 634 89
v n7
* 1 631
+ 637 5
= 636 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 635 643
imp 644 89
= 127 638
imp 646 89
all 647
imp 648 89
imp 649 89
imp 635 650
imp 651 89
imp 645 652
imp 629 653
all 654
all 655
imp 656 89
imp 625 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 405 662
imp 618 663
imp 611 664
all 665
all 666
all 667
all 668
imp 291 489
all 670
all 671
all 672
all 673
s 142
+ 675 1
s 490
= 676 677
imp 678 89
all 679
imp 680 89
* 675 5
+ 682 127
= 683 490
* 675 1
+ 685 17
= 686 490
imp 687 219
imp 684 688
imp 681 689
all 690
all 691
all 692
all 693
all 694
all 695
= 184 424
imp 697 89
all 698
imp 699 89
+ 429 17
= 701 142
imp 702 89
all 703
imp 704 89
imp 705 89
imp 700 706
imp 707 89
= 430 142
imp 709 89
all 710
imp 711 89
imp 712 89
imp 428 713
imp 714 89
imp 715 119
imp 708 716
all 717
all 718
all 719
all 720
imp 291 451
all 722
all 723
all 724
all 725
= 7 546
imp 727 89
all 728
imp 729 89
+ 579 5
= 490 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
imp 738 119
imp 587 739
all 740
all 741
all 742
all 743
all 744
= 143 5
imp 746 89
all 747
imp 748 89
* 183 142
s 750
= 7 751
imp 752 89
all 753
imp 754 89
* 1 751
+ 756 5
= 127 757
imp 758 89
all 759
imp 760 89
imp 761 89
imp 755 762
imp 763 89
imp 645 764
imp 629 765
all 766
all 767
imp 768 89
all 769
imp 770 89
imp 749 771
imp 412 772
imp 370 773
all 774
all 775
all 776
all 777
+ 424 1
s 682
= 779 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 127
= 17 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
= 184 292
imp 794 89
all 795
imp 796 89
* 183 636
s 798
= 7 799
imp 800 89
all 801
imp 802 89
v n8
* 1 799
+ 805 5
= 804 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 803 811
imp 812 89
imp 813 291
imp 797 814
all 815
all 816
imp 817 89
imp 793 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
all 826
all 827
all 828
all 829
* 183 804
s 831
= 7 832
imp 833 89
all 834
imp 835 89
v n9
* 1 832
+ 838 5
= 837 839
imp 840 89
all 841
imp 842 89
imp 843 89
imp 836 844
imp 845 89
imp 846 645
imp 629 847
all 848
all 849
= 184 127
imp 851 89
all 852
imp 853 89
= 490 757
imp 855 89
all 856
imp 857 89
imp 858 89
imp 755 859
imp 860 89
imp 861 645
imp 854 862
imp 850 863
all 864
all 865
all 866
all 867
all 868
all 869
all 870
= 59 804
imp 872 89
all 873
imp 874 89
imp 875 302
all 876
imp 877 322
imp 877 89
imp 879 336
imp 880 89
imp 878 881
imp 882 89
imp 291 883
imp 797 884
all 885
all 886
imp 793 89
imp 887 888
imp 889 89
imp 890 89
imp 272 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 615 302
all 900
imp 901 89
s 292
= 184 903
imp 904 89
all 905
imp 906 89
imp 907 884
all 908
all 909
s 675
* 911 5
s 912
= 779 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 127
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 926 89
imp 910 927
imp 928 89
imp 929 89
imp 272 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 902 938
imp 899 939
all 940
all 941
all 942
s 424
+ 944 1
= 945 913
imp 946 89
all 947
imp 948 89
+ 918 424
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 910 958
imp 959 89
imp 960 89
imp 272 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 901 969
imp 899 970
all 971
all 972
all 973
imp 899 89
all 975
imp 976 89
all 977
all 978
+ 69 1
= 980 127
imp 981 89
imp 541 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 370 990
all 991
all 992
= 17 0
= 5 0
imp 994 995
= 7 142
imp 997 89
all 998
imp 999 89
+ 474 1
= 1001 142
imp 1002 89
imp 1000 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 611 1008
imp 1009 89
imp 996 1010
imp 1011 89
imp 984 1012
all 1013
all 1014
all 1015
all 1016
imp 995 206
imp 366 987
imp 1019 89
imp 1018 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
all 1025
all 1026
= 1 127
imp 994 1028
+ 379 5
= 1030 142
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 541 1035
imp 1036 89
imp 611 1037
imp 1038 89
imp 1029 1039
imp 1040 89
imp 984 1041
all 1042
all 1043
all 1044
all 1045
= 1 17
imp 995 1047
+ 70 5
= 1049 127
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 249 1054
imp 1055 89
imp 366 1056
imp 1057 89
imp 1048 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
all 1063
all 1064
s 51
= 1066 0
= 1 5
imp 1067 1068
= 257 1066
imp 1070 89
all 1071
imp 1072 89
= 7 1066
imp 1074 89
all 1075
imp 1076 89
* 1066 1
+ 1078 5
= 1079 17
imp 1080 89
all 1081
imp 1082 89
imp 1083 89
imp 1077 1084
imp 1085 89
imp 1073 1086
imp 1087 89
imp 1069 1088
imp 1089 89
imp 207 301
imp 1090 1091
all 1092
all 1093
+ 1 1
= 5 1095
imp 1096 89
all 1097
imp 1098 89
= 1078 5
imp 1100 89
all 1101
imp 1102 89
imp 1099 1103
imp 1103 1099
imp 1105 89
imp 1104 1106
imp 1107 89
all 1108
imp 231 89
all 1110
imp 1111 89
imp 1112 206
all 1113
= 379 18
imp 1115 89
all 1116
imp 1117 89
= 379 5
imp 1119 89
all 1120
imp 1121 89
imp 1118 1122
imp 383 1123
all 1124
all 1125
all 1126
imp 1118 383
imp 1122 1128
all 1129
all 1130
all 1131
+ 17 163
+ 0 379
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
= 70 5
imp 1142 89
all 1143
imp 1144 89
imp 1141 1145
all 1146
all 1147
* 142 5
+ 127 1149
* 142 1
+ 17 1151
= 1150 1152
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
+ 17 1149
+ 127 1151
= 1160 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1159 1168
all 1169
all 1170
all 1171
= 779 490
imp 1173 89
all 1174
imp 1175 89
* 142 127
+ 1177 17
= 1178 490
imp 1179 89
imp 1176 1180
imp 1181 89
= 7 490
imp 1183 89
all 1184
imp 1185 89
+ 1149 1
= 1187 490
imp 1188 89
imp 1186 1189
imp 1190 89
= 127 5
= 17 1
imp 1193 89
imp 1192 1194
imp 1195 89
imp 1191 1196
imp 1182 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
imp 1041 984
imp 1012 1205
imp 611 1206
all 1207
all 1208
all 1209
all 1210
imp 1041 981
imp 1012 1212
all 1213
all 1214
all 1215
all 1216
+ 142 379
= 1133 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1060 1225
all 1226
all 1227
all 1228
imp 207 123
imp 1145 1230
all 1231
all 1232
+ 17 142
* 490 5
+ 1234 1235
+ 17 127
* 490 1
+ 1237 1238
= 1236 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
+ 142 1235
+ 127 1238
= 1247 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1246 1255
all 1256
all 1257
all 1258
all 1259
imp 1255 1246
all 1261
all 1262
all 1263
all 1264
imp 1145 1141
all 1266
all 1267
+ 127 17
+ 1269 1151
= 1150 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 1122
imp 1122 1277
imp 1279 89
imp 1278 1280
imp 1281 89
all 1282
all 1283
all 1284
+ 1237 1
= 1286 5
imp 1287 89
all 1288
imp 1289 89
imp 201 1290
imp 1159 1291
all 1292
all 1293
all 1294
+ 5 127
= 184 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 123
imp 1159 1301
all 1302
all 1303
all 1304
imp 541 119
imp 854 1306
imp 1159 1307
all 1308
all 1309
all 1310
+ 127 1235
+ 17 1238
= 1312 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
= 1247 1313
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1320 1327
imp 1255 1328
all 1329
all 1330
all 1331
all 1332
+ 17 379
= 1133 1334
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
all 1341
all 1342
* 0 5
+ 127 1344
+ 17 48
= 1345 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 119
imp 119 1353
imp 1355 89
imp 1354 1356
imp 1357 89
all 1358
all 1359
= 142 0
= 5 127
imp 1361 1362
= 257 490
imp 1364 89
all 1365
imp 1366 89
+ 1238 17
= 1368 142
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 629 1373
imp 1374 89
imp 1367 1375
imp 1376 89
imp 1363 1377
imp 1378 89
imp 1361 1047
+ 1238 5
= 1381 127
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1186 1386
imp 1387 89
imp 1367 1388
imp 1389 89
imp 1380 1390
imp 1391 89
* 292 5
+ 490 1393
* 292 1
+ 142 1395
= 1394 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 119
imp 119 1403
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1392 1408
imp 1379 1409
all 1410
all 1411
all 1412
all 1413
all 1414
imp 994 1362
+ 379 17
= 1417 142
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 854 1422
imp 1423 89
imp 611 1424
imp 1425 89
imp 1416 1426
imp 1427 89
imp 1041 119
imp 1428 1429
all 1430
all 1431
all 1432
all 1433
= 1049 0
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 249 1439
imp 1440 89
imp 366 1441
imp 1442 89
imp 1018 1443
imp 1444 89
imp 1445 206
all 1446
all 1447
= 70 127
imp 1449 89
all 1450
imp 1451 89
imp 206 1452
imp 1452 206
imp 1454 89
imp 1453 1455
imp 1456 89
imp 1060 1457
all 1458
all 1459
all 1460
+ 142 69
+ 127 70
= 1462 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 995 1028
= 1049 142
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 249 1476
imp 1477 89
imp 366 1478
imp 1479 89
imp 1471 1480
imp 1481 89
imp 1482 1047
all 1483
imp 201 1484
imp 1470 1485
all 1486
all 1487
all 1488
imp 1090 206
all 1490
imp 1099 1491
imp 1491 1099
imp 1493 89
imp 1492 1494
imp 1495 89
all 1496
imp 1099 89
imp 1090 301
all 1499
imp 1498 1500
imp 1500 1498
imp 1502 89
imp 1501 1503
imp 1504 89
all 1505
* 1066 5
+ 1507 51
= 1078 1508
imp 1509 89
all 1510
all 1511
imp 1511 89
imp 1513 89
all 1514
= 1508 1095
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
+ 1078 51
= 5 1522
imp 1523 89
all 1524
imp 1525 89
imp 1498 1526
imp 1526 1498
imp 1528 89
imp 1527 1529
imp 1530 89
all 1531
+ 1066 1
= 1533 5
imp 1534 89
all 1535
imp 1536 89
imp 301 89
imp 1538 1068
imp 409 1539
all 1540
imp 1541 89
imp 1537 1542
imp 1543 89
imp 1544 89
imp 1068 89
imp 1546 89
imp 1538 1547
imp 1548 89
imp 1549 89
imp 409 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1545 1555
imp 1537 1556
all 1557
= 48 5
imp 1559 89
all 1560
imp 1561 89
imp 1562 206
all 1563
imp 995 89
imp 207 1565
imp 1145 1566
all 1567
all 1568
imp 249 89
imp 1537 1570
imp 1571 89
imp 1572 89
imp 409 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1545 1578
imp 1537 1579
all 1580
imp 1145 1122
imp 383 1582
all 1583
all 1584
all 1585
* 0 0
+ 1587 1
= 1588 0
imp 1589 89
all 1590
imp 1591 89
* 51 51
= 257 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
s 465
+ 1601 1
* 6 6
= 1602 1603
imp 1604 89
all 1605
imp 1606 89
all 1607
+ 465 1
= 1609 465
imp 1610 89
all 1611
imp 1612 89
imp 1607 89
imp 1613 1614
imp 1615 89
all 1616
= 1609 17
imp 1618 89
all 1619
imp 1620 89
= 184 1603
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1621 1626
imp 1627 89
= 1609 424
imp 1629 89
all 1630
imp 1631 89
= 945 1603
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1632 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1628 1642
all 1643
all 1644
imp 1628 89
all 1646
imp 1647 89
all 1648
= 5 51
imp 1650 89
imp 202 1545
imp 1651 1652
imp 1145 1653
all 1654
all 1655
= 1533 17
imp 1657 89
all 1658
imp 1659 89
imp 201 1545
imp 1660 1661
imp 1145 1662
all 1663
all 1664
= 676 127
imp 1666 89
all 1667
imp 1668 89
s 161
+ 1670 1
= 1671 163
imp 1672 89
all 1673
imp 1674 89
imp 123 1675
imp 366 1676
imp 1669 1677
all 1678
all 1679
all 1680
all 1681
= 7 465
imp 1683 89
all 1684
imp 1685 89
imp 1537 1686
all 1687
imp 1628 249
imp 1660 1689
all 1690
all 1691
all 1689
imp 1537 1693
all 1694
* 17 17
+ 1696 1
= 1697 127
imp 1698 89
all 1699
imp 1700 89
= 1609 127
imp 1702 89
all 1703
imp 1704 89
= 779 1603
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1705 1710
imp 1711 89
imp 1712 123
imp 1701 1713
all 1714
all 1715
all 1716
all 1713
imp 409 89
imp 1718 1719
imp 1537 1720
all 1721
imp 1722 89
imp 1537 1723
imp 1724 89
imp 1544 1725
imp 1725 1544
imp 1727 89
imp 1726 1728
imp 1729 89
all 1730
imp 300 89
imp 219 1732
imp 1537 1733
all 1734
imp 1538 1047
imp 300 1736
all 1737
imp 1738 89
imp 1660 1739
imp 1740 89
imp 1735 1741
imp 1625 1742
imp 1660 1743
all 1744
all 1745
= 1533 1066
imp 1747 89
all 1748
imp 1749 89
= 59 1066
imp 1751 89
all 1752
imp 1753 89
= 1 1066
imp 1538 1755
imp 1754 1756
all 1757
imp 1758 89
imp 1750 1759
imp 1760 89
imp 1544 1719
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1538 1766
all 1767
imp 1103 89
imp 1526 1769
all 1770
= 17 1522
imp 1772 89
all 1773
imp 1774 89
imp 1145 1775
imp 1526 1776
all 1777
all 1778
imp 1755 89
imp 1780 1526
imp 1544 1781
all 1782
s 1066
+ 1784 1
= 1785 5
imp 1786 89
all 1787
imp 1788 89
s 1784
* 1790 1
= 1791 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1526 89
imp 409 1797
imp 1798 89
imp 1799 89
imp 1544 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1796 1805
imp 1789 1806
all 1807
imp 501 216
imp 132 206
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
all 1816
all 1817
+ 127 1507
+ 17 1078
= 1819 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 17 1095
imp 1828 89
all 1829
imp 1830 89
imp 1831 1099
imp 1099 1831
imp 1833 89
imp 1832 1834
imp 1835 89
imp 1827 1836
imp 1836 1827
imp 1838 89
imp 1837 1839
imp 1840 89
all 1841
all 1842
= 1151 5
imp 1844 89
all 1845
imp 1846 89
imp 1255 1847
imp 1847 1255
imp 1849 89
imp 1848 1850
imp 1851 89
imp 120 1852
all 1853
all 1854
all 1855
all 1856
imp 1813 1099
all 1858
imp 1859 1836
imp 1836 1859
imp 1861 89
imp 1860 1862
imp 1863 89
imp 219 1864
all 1865
all 1866
imp 1797 1099
imp 1099 1797
imp 1869 89
imp 1868 1870
imp 1871 89
all 1872
imp 1775 1526
imp 1526 1775
imp 1875 89
imp 1874 1876
imp 1877 89
imp 1859 1878
imp 1878 1859
imp 1880 89
imp 1879 1881
imp 1882 89
imp 219 1883
all 1884
all 1885
imp 1526 1859
imp 1775 1887
all 1888
all 1889
imp 366 367
= 25 51
imp 1892 89
all 1893
imp 1894 89
imp 1895 206
imp 1896 89
imp 1891 1897
imp 1898 89
imp 1899 1099
all 1900
imp 1780 1901
imp 1544 1902
all 1903
= 5 1066
imp 1905 89
imp 1145 1906
imp 1526 1907
all 1908
all 1909
= 7 69
imp 1911 89
all 1912
imp 1913 89
imp 207 1914
imp 1741 1915
all 1916
all 1917
= 59 636
imp 1919 89
all 1920
imp 1921 89
imp 1922 302
all 1923
imp 1924 322
imp 1924 89
imp 1926 336
imp 1927 89
imp 1925 1928
imp 1929 89
imp 291 1930
imp 276 1931
all 1932
all 1933
= 779 259
imp 1935 89
all 1936
imp 1937 89
+ 264 127
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 1946 89
imp 1934 1947
imp 1948 89
imp 1949 89
imp 272 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 206
all 1959
all 1960
= 184 636
imp 1962 89
all 1963
imp 1964 89
= 59 837
imp 1966 89
all 1967
imp 1968 89
imp 1969 302
all 1970
imp 1971 322
imp 1971 89
imp 1973 336
imp 1974 89
imp 1972 1975
imp 1976 89
imp 291 1977
imp 1965 1978
all 1979
all 1980
* 677 5
s 1982
= 779 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 127
= 17 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 89
imp 1981 1997
imp 1998 89
imp 1999 89
imp 272 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 615 301
imp 494 2009
all 2010
imp 2011 209
imp 2011 89
imp 2013 119
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 2008 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 938 2023
all 2024
all 2025
all 2026
= 676 1983
imp 2028 89
all 2029
imp 2030 89
+ 1988 142
= 17 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2031 2037
imp 2038 89
imp 2039 89
imp 1981 2040
imp 2041 89
imp 2042 89
imp 272 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2008 119
imp 2051 2052
all 2053
all 2054
all 2055
all 2056
s 636
= 184 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 1978
all 2063
all 2064
s 677
* 2066 5
s 2067
= 779 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 127
= 17 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
imp 2081 89
imp 2065 2082
imp 2083 89
imp 2084 89
imp 272 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
= 1 6
imp 2011 2094
imp 2013 1068
imp 2096 89
imp 2095 2097
imp 2098 89
imp 2093 2099
imp 2051 2100
all 2101
all 2102
all 2103
all 2104
imp 409 301
imp 300 2106
all 2107
imp 615 2106
all 2109
imp 2108 2110
imp 383 2111
all 2112
all 2113
all 2114
imp 409 302
all 2116
imp 2108 2117
all 2118
all 2119
imp 409 409
imp 102 2121
all 2122
imp 2123 89
imp 92 2124
imp 2125 89
imp 2126 89
imp 102 2127
imp 2128 89
all 2129
imp 300 409
imp 615 2131
all 2132
imp 2133 89
imp 409 2134
imp 2135 89
imp 2136 89
imp 300 2137
imp 2138 89
imp 615 409
imp 300 2140
all 2141
imp 2142 89
imp 300 2143
imp 2144 89
imp 2145 89
imp 409 2146
imp 2147 89
imp 2139 2148
all 2149
all 2150
all 2151
= 1151 127
imp 2153 89
all 2154
imp 2155 89
imp 1159 1320
imp 2156 2157
all 2158
all 2159
all 2160
all 2161
imp 494 409
imp 615 2163
all 2164
imp 2165 89
imp 615 2166
imp 2167 89
imp 2168 89
imp 300 2169
imp 2170 89
imp 300 2163
all 2172
imp 2173 89
imp 615 2174
imp 2175 89
imp 2176 89
imp 409 2177
imp 2178 89
imp 2171 2179
imp 1255 2180
all 2181
all 2182
all 2183
all 2184
= 127 0
= 5 17
imp 2186 2187
= 184 142
imp 2189 89
all 2190
imp 2191 89
+ 1151 17
= 2193 127
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 485 2200
imp 2201 89
imp 2188 2202
imp 2203 89
imp 494 2140
all 2205
imp 2206 89
imp 300 2207
imp 2208 89
imp 2209 89
imp 615 2210
imp 2211 89
imp 2179 2212
imp 2204 2213
all 2214
all 2215
all 2216
all 2217
imp 2139 89
all 2219
imp 2220 89
imp 501 2221
all 2222
all 2223
all 2224
all 2221
all 2226
* 474 1
= 2228 163
imp 2229 89
all 2230
imp 2231 89
imp 1145 2232
all 2233
all 2234
all 2235
imp 994 89
imp 2232 1145
imp 2237 2238
all 2239
all 2240
all 2241
= 379 490
imp 2243 89
all 2244
imp 2245 89
= 379 142
imp 2247 89
all 2248
imp 2249 89
imp 494 615
imp 296 2251
all 2252
imp 2253 89
imp 2250 2254
imp 2255 89
imp 2256 89
imp 2246 2257
imp 2258 89
* 17 490
= 59 2260
imp 2261 89
all 2262
imp 2263 89
* 17 142
= 59 2265
imp 2266 89
all 2267
imp 2268 89
* 17 127
= 59 2270
imp 2271 89
all 2272
imp 2273 89
imp 2269 2274
imp 2264 2275
imp 2259 2276
all 2277
all 2278
all 2279
all 2280
all 2281
imp 119 1145
all 2283
all 2284
= 55 17
imp 2286 89
all 2287
imp 2288 89
= 59 51
imp 2290 89
all 2291
imp 2292 89
imp 409 2293
imp 300 2294
all 2295
imp 2296 89
imp 97 2297
imp 2298 89
imp 2299 89
imp 2289 2300
imp 2301 89
imp 2108 2302
all 2303
all 2304
= 59 474
imp 2306 89
all 2307
imp 2308 89
imp 2309 300
imp 300 2309
imp 2311 89
imp 2310 2312
imp 2313 89
imp 2117 2314
all 2315
all 2316
all 2317
imp 409 2009
all 2319
imp 2309 409
imp 409 2309
imp 2322 89
imp 2321 2323
imp 2324 89
imp 2320 2325
all 2326
all 2327
all 2328
= 59 1177
imp 2330 89
all 2331
imp 2332 89
imp 2333 2106
all 2334
imp 2108 89
imp 2110 2336
imp 2337 89
imp 2335 2338
imp 2338 2335
imp 2340 89
imp 2339 2341
imp 2342 89
all 2343
all 2344
all 2345
= 1533 127
imp 2347 89
all 2348
imp 2349 89
imp 1538 1028
imp 615 2351
all 2352
imp 2353 89
imp 2350 2354
imp 2355 89
imp 383 89
* 837 636
= 184 2358
imp 2359 89
all 2360
imp 2361 89
v n10
* 2363 837
= 59 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 302
all 2369
imp 2370 322
imp 2370 89
imp 2372 336
imp 2373 89
imp 2371 2374
imp 2375 89
imp 291 2376
imp 2362 2377
all 2378
all 2379
* 636 490
s 2381
* 2382 5
s 2383
= 676 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 142
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
imp 2397 89
imp 2380 2398
imp 2399 89
imp 2400 89
imp 272 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2362 1978
all 2410
all 2411
+ 142 127
s 2413
+ 2414 1
= 2415 2384
imp 2416 89
all 2417
imp 2418 89
+ 2389 2413
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 2412 2428
imp 2429 89
imp 2430 89
imp 272 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2008 2439
imp 2409 2440
all 2441
all 2442
s 2358
= 184 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 2377
all 2449
all 2450
s 2382
* 2452 5
s 2453
= 676 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 142
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 89
imp 2451 2468
imp 2469 89
imp 2470 89
imp 272 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2448 1978
all 2480
all 2481
= 2415 2454
imp 2483 89
all 2484
imp 2485 89
+ 2459 2413
= 17 2487
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
imp 2486 2492
imp 2493 89
imp 2494 89
imp 2482 2495
imp 2496 89
imp 2497 89
imp 272 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2093 2506
imp 2479 2507
all 2508
all 2509
imp 2443 2510
imp 2357 2511
imp 2356 2512
all 2513
all 2514
all 2515
imp 494 302
all 2517
= 184 804
imp 2519 89
all 2520
imp 2521 89
v n11
* 2523 2363
= 59 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 302
all 2529
imp 2530 322
imp 2530 89
imp 2532 336
imp 2533 89
imp 2531 2534
imp 2535 89
imp 291 2536
imp 2522 2537
all 2538
all 2539
* 903 5
s 2541
= 676 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 142
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2540 2556
imp 2557 89
imp 2558 89
imp 272 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
= 59 2363
imp 2568 89
all 2569
imp 2570 89
imp 2571 302
all 2572
imp 2573 322
imp 2573 89
imp 2575 336
imp 2576 89
imp 2574 2577
imp 2578 89
imp 291 2579
imp 1965 2580
all 2581
all 2582
imp 2583 1997
imp 2584 89
imp 2585 89
imp 272 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2522 2580
all 2595
all 2596
= 2415 2542
imp 2598 89
all 2599
imp 2600 89
+ 2547 2413
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2597 2610
imp 2611 89
imp 2612 89
imp 272 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2594 2621
imp 2567 2622
all 2623
all 2624
s 804
= 184 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 2537
all 2631
all 2632
s 903
* 2634 5
s 2635
= 676 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 142
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
imp 2649 89
imp 2633 2650
imp 2651 89
imp 2652 89
imp 272 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2630 2580
all 2662
all 2663
= 2415 2636
imp 2665 89
all 2666
imp 2667 89
+ 2641 2413
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 2664 2677
imp 2678 89
imp 2679 89
imp 272 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2594 2688
imp 2661 2689
all 2690
all 2691
imp 2625 2692
imp 2518 2693
all 2694
all 2695
all 2696
all 2697
* 2363 804
+ 2699 2058
= 184 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 2537
all 2705
all 2706
* 804 292
+ 2708 677
s 2709
* 2710 5
s 2711
= 676 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 142
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
imp 2725 89
imp 2707 2726
imp 2727 89
imp 2728 89
imp 272 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
= 779 2636
imp 2738 89
all 2739
imp 2740 89
+ 2641 127
= 17 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2741 2747
imp 2748 89
imp 2749 89
imp 2664 2750
imp 2751 89
imp 2752 89
imp 272 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2704 2580
all 2762
all 2763
= 2415 2712
imp 2765 89
all 2766
imp 2767 89
+ 2717 2413
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
imp 2764 2777
imp 2778 89
imp 2779 89
imp 272 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2761 2788
imp 2737 2789
all 2790
all 2791
imp 1000 2792
all 2793
imp 2443 2794
imp 2357 2795
imp 2356 2796
all 2797
all 2798
all 2799
imp 1145 89
all 2443
imp 2801 2802
imp 1741 2803
all 2804
all 2805
imp 1122 1118
imp 383 2807
all 2808
all 2809
all 2810
= 59 1269
imp 2812 89
all 2813
imp 2814 89
imp 2815 301
imp 300 2816
all 2817
imp 2818 2108
imp 2108 2818
imp 2820 89
imp 2819 2821
imp 2822 89
all 2823
all 2824
imp 797 1931
all 2826
all 2827
imp 2828 888
imp 2829 89
imp 2830 89
imp 272 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 797 1978
all 2840
all 2841
imp 2842 888
imp 2843 89
imp 2844 89
imp 272 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
+ 804 292
= 184 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 1978
all 2859
all 2860
+ 490 127
s 2862
+ 2863 1
+ 292 142
s 2865
* 2866 5
s 2867
= 2864 2868
imp 2869 89
all 2870
imp 2871 89
* 1 2868
+ 2873 2862
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2872 2879
imp 2880 89
imp 2881 89
imp 2861 2882
imp 2883 89
imp 2884 89
imp 272 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2853 2893
all 2894
all 2895
imp 2839 2896
all 2897
all 2898
* 490 636
= 184 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 884
all 2905
all 2906
* 127 142
s 2908
+ 2909 1
* 127 490
s 2911
* 2912 5
s 2913
= 2910 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 2908
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2907 2928
imp 2929 89
imp 2930 89
imp 272 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
all 2939
imp 2839 2940
all 2941
all 2942
= 1533 142
imp 2944 89
all 2945
imp 2946 89
= 1 142
imp 1538 2948
imp 494 2949
all 2950
imp 2951 89
imp 2947 2952
imp 2953 89
imp 2156 89
imp 1965 884
all 2956
all 2957
imp 2958 2040
imp 2959 89
imp 2960 89
imp 272 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 804 636
= 184 2970
imp 2971 89
all 2972
imp 2973 89
* 837 804
= 59 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 302
all 2980
imp 2981 322
imp 2981 89
imp 2983 336
imp 2984 89
imp 2982 2985
imp 2986 89
imp 291 2987
imp 2974 2988
all 2989
all 2990
* 292 490
s 2992
* 2993 5
s 2994
= 779 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 127
= 17 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
imp 3008 89
imp 2991 3009
imp 3010 89
imp 3011 89
imp 272 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
= 13 163
imp 3020 3021
imp 2969 3022
imp 2955 3023
imp 2954 3024
all 3025
all 3026
all 3027
all 3028
= 208 127
= 2910 2995
imp 3031 89
all 3032
imp 3033 89
+ 3000 2908
= 17 3035
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
imp 3034 3040
imp 3041 89
imp 3042 89
imp 2991 3043
imp 3044 89
imp 3045 89
imp 272 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3030 3054
imp 2969 3055
imp 2955 3056
imp 2954 3057
all 3058
all 3059
all 3060
all 3061
imp 797 2988
all 3063
all 3064
imp 3065 888
imp 3066 89
imp 3067 89
imp 272 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 899 3076
all 3077
all 3078
imp 1145 3079
all 3080
all 3081
imp 102 302
all 3083
imp 3084 322
imp 3084 89
imp 3086 336
imp 3087 89
imp 3085 3088
imp 3089 89
imp 291 3090
imp 276 3091
all 3092
all 3093
imp 3094 1947
imp 3095 89
imp 3096 89
imp 272 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 206
all 3106
imp 3020 1145
imp 2969 3108
all 3109
all 3110
all 3111
all 3112
imp 2522 1978
all 3114
all 3115
imp 3116 2556
imp 3117 89
imp 3118 89
imp 272 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 2958 1997
imp 3128 89
imp 3129 89
imp 272 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 1145
imp 3127 3139
all 3140
all 3141
imp 1145 3142
all 3143
all 3144
imp 409 119
imp 1145 3146
all 3147
all 3148
imp 2293 301
all 3150
imp 2293 89
imp 1544 3152
all 3153
imp 2293 2106
all 3155
imp 89 89
imp 3156 3157
imp 3157 3156
imp 3159 89
imp 3158 3160
imp 3161 89
all 3162
imp 409 3150
all 3164
imp 3165 3157
imp 3157 3165
imp 3167 89
imp 3166 3168
imp 3169 89
all 3170
imp 2839 1099
all 3172
imp 1789 3173
all 3174
= 0 1522
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
= 184 1066
imp 3181 89
all 3182
imp 3183 89
imp 1754 302
all 3185
imp 3186 322
imp 3186 89
imp 3188 336
imp 3189 89
imp 3187 3190
imp 3191 89
imp 291 3192
imp 3184 3193
all 3194
all 3195
* 1784 5
s 3197
= 779 3198
imp 3199 89
all 3200
imp 3201 89
* 1 3198
+ 3203 127
= 17 3204
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 3202 3209
imp 3210 89
imp 3211 89
imp 3196 3212
imp 3213 89
imp 3214 89
imp 272 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 301
all 3224
= 184 51
imp 3226 89
all 3227
imp 3228 89
imp 2293 302
all 3230
imp 3231 322
imp 3231 89
imp 3233 336
imp 3234 89
imp 3232 3235
imp 3236 89
imp 291 3237
imp 3229 3238
all 3239
all 3240
s 1507
= 779 3242
imp 3243 89
all 3244
imp 3245 89
* 1 3242
+ 3247 127
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3246 3253
imp 3254 89
imp 3255 89
imp 3241 3256
imp 3257 89
imp 3258 89
imp 272 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 301
all 3268
imp 1651 1905
imp 2839 301
imp 3270 3271
all 3272
all 3273
imp 2839 1526
all 3275
imp 3276 1756
imp 1756 3276
imp 3278 89
imp 3277 3279
imp 3280 89
all 3281
all 3271
imp 3283 1756
imp 1756 3283
imp 3285 89
imp 3284 3286
imp 3287 89
all 3288
imp 2858 2580
all 3290
all 3291
= 779 2868
imp 3293 89
all 3294
imp 3295 89
+ 2873 127
= 17 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3296 3302
imp 3303 89
imp 3304 89
imp 3292 3305
imp 3306 89
imp 3307 89
imp 272 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
= 8 1269
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 136 3321
imp 3322 89
imp 3316 3323
all 3324
all 3325
imp 899 3326
all 3327
all 3328
all 3329
imp 2597 2556
imp 3331 89
imp 3332 89
imp 272 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 2594 123
imp 3341 3342
imp 147 3343
all 3344
all 3345
all 3346
all 3347
all 3348
imp 2839 370
imp 366 3350
all 3351
all 3352
hyp
spec 3288 1 3354
mp 3284 3354 3354
intro 3356
intro 3357
mp 3287 3355 3358
intro 3359
dne 3360
= 8 51
imp 3362 89
all 3363
imp 3364 89
spec 229 1 3354
spec 228 51 3366
imp 3138 3365
spec 3368 1 3354
mp 2839 3369 3354
mp 3365 3367 3370
imp 3138 370
imp 611 3372
spec 3352 5 3354
spec 3373 1 3374
mp 366 3375 3354
mp 2839 3376 3354
mp 370 3371 3377
intro 3378
gen 3379
mp 3283 3361 3380
mp 1538 3381 3354
spec 92 1 3354
subst 1145 1 1066 3382 3383
mp 1754 3354 3384
intro 3385
* 1 1066
= 3387 1066
spec 1752 1066 3354
refl 1
law 3390
subst 1068 1 51 3354 3391
* 51 1066
= 3393 1
+ 51 51
= 1 3395
= 3395 1
+ 51 0
s 3398
= 3399 208
add0 51
law 3401
refl 3399
law 3403
subst 3400 3398 51 3402 3404
addS 51 0
law 3406
subst 3397 3399 1066 3405 3407
refl 3395
law 3409
subst 3396 3395 1066 3408 3410
refl 1066
law 3412
subst 1755 1066 3395 3411 3413
* 51 3395
= 3415 1
+ 1593 1593
= 3417 1
+ 51 1593
= 3419 257
spec 56 51 3354
refl 3419
law 3422
subst 3420 1593 51 3421 3423
+ 1 1593
= 3417 3425
refl 3417
law 3427
subst 3426 1593 51 3421 3428
subst 3418 3419 3395 3424 3429
* 51 257
+ 1593 55
= 3431 3432
* 51 8
+ 258 55
= 3434 3435
all 3436
spec 74 51 3354
spec 3437 51 3438
spec 3433 51 3439
subst 3416 3417 3395 3430 3440
= 3393 55
refl 3393
law 3443
subst 3442 1066 3395 3411 3444
subst 3394 3415 3395 3441 3445
subst 3394 3395 1066 3414 3446
subst 3388 51 1 3392 3447
mp 3388 3389 3448
intro 3449
mp 1754 3354 3450
intro 3451
mp 1538 3386 3452
intro 3453
dne 3454
intro 3455
intro 3456
gen 3457
intro 3458
imp 3184 1931
all 3460
all 3461
= 1533 3198
imp 3463 89
all 3464
imp 3465 89
+ 3203 51
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3466 3472
imp 3473 89
imp 3474 89
imp 3462 3475
imp 3476 89
imp 3477 89
imp 272 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3184 884
all 3487
all 3488
imp 3489 3475
imp 3490 89
imp 3491 89
imp 272 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 3372
imp 2350 3501
imp 3184 1978
all 3503
all 3504
= 676 3198
imp 3506 89
all 3507
imp 3508 89
+ 3203 142
= 17 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 3509 3515
imp 3516 89
imp 3517 89
imp 3505 3518
imp 3519 89
imp 3520 89
imp 272 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
= 779 2542
imp 3530 89
all 3531
imp 3532 89
+ 2547 127
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3533 3539
imp 3540 89
imp 3541 89
imp 3116 3542
imp 3543 89
imp 3544 89
imp 272 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 123
imp 3529 3554
imp 2947 3555
all 3556
imp 3184 2580
all 3558
all 3559
imp 3560 3518
imp 3561 89
imp 3562 89
imp 272 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 3342
imp 2350 3572
all 3573
all 3574
= 59 2523
imp 3576 89
all 3577
imp 3578 89
imp 3579 302
all 3580
imp 3581 322
imp 3581 89
imp 3583 336
imp 3584 89
imp 3582 3585
imp 3586 89
imp 291 3587
imp 2522 3588
all 3589
all 3590
imp 3591 2556
imp 3592 89
imp 3593 89
imp 272 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 1965 3588
all 3603
all 3604
imp 3605 1997
imp 3606 89
imp 3607 89
imp 272 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 123
imp 3602 3617
imp 147 3618
all 3619
all 3620
all 3621
spec 3348 5 3354
spec 3622 1066 3623
spec 3575 5 3624
spec 3557 51 3625
spec 3502 1 3626
mp 1660 3627 3354
imp 300 3150
all 3629
imp 3229 1931
all 3631
all 3632
= 257 3242
imp 3634 89
all 3635
imp 3636 89
+ 3247 0
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
imp 3645 89
imp 3633 3646
imp 3647 89
imp 3648 89
imp 272 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3229 884
all 3658
all 3659
imp 3660 3256
imp 3661 89
imp 3662 89
imp 272 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 615 3150
all 3672
= 945 3198
imp 3674 89
all 3675
imp 3676 89
+ 3203 424
= 17 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3677 3683
imp 3684 89
imp 3685 89
imp 3489 3686
imp 3687 89
imp 3688 89
imp 272 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3673 3697
imp 3671 3698
imp 907 1978
all 3700
all 3701
imp 3702 958
imp 3703 89
imp 3704 89
imp 272 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 2518 3713
imp 2853 3714
all 3715
spec 973 5 3354
spec 3716 51 3717
spec 3699 0 3718
imp 102 301
imp 300 3720
all 3721
imp 3722 89
imp 1934 345
imp 3724 89
imp 3725 89
imp 272 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 276 884
all 3735
all 3736
imp 3737 1947
imp 3738 89
imp 3739 89
imp 272 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 615 3720
all 3749
imp 3750 89
imp 3751 3671
imp 3748 3752
imp 2518 89
imp 3702 927
imp 3755 89
imp 3756 89
imp 272 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3754 3765
imp 2853 3766
all 3767
spec 942 5 3354
spec 3768 0 3769
spec 3753 0 3770
spec 356 5 3354
mp 3734 3771 3772
= 51 5
= 51 1
imp 3775 89
imp 1537 3776
spec 204 51 3354
spec 3777 5 3778
mp 1660 3779 3354
refl 5
law 3781
subst 1047 5 51 3354 3782
mp 3774 3780 3783
intro 3784
= 70 0
imp 3786 89
all 3787
imp 3788 89
= 70 17
imp 3790 89
all 3791
imp 3792 89
spec 3721 5 3354
spec 92 5 3354
mp 3793 3794 3795
spec 102 5 3354
mp 3789 3796 3797
mp 1650 3785 3798
intro 3799
mp 3723 3773 3800
mp 3657 3719 3801
imp 3630 3157
imp 3157 3630
imp 3804 89
imp 3803 3805
spec 3170 5 3354
mp 3804 3354 3354
intro 3808
intro 3809
mp 3806 3807 3810
intro 3811
dne 3812
intro 3354
mp 3157 3813 3814
mp 3630 3802 3815
mp 3486 3628 3816
mp 2839 3817 3354
intro 3818
imp 3774 89
imp 3776 1537
imp 370 3821
spec 225 51 3354
spec 3822 5 3823
mp 366 3824 3354
refl 51
law 3826
subst 301 51 5 3354 3827
mp 1650 3354 3828
intro 3829
mp 3820 3825 3830
mp 1660 3819 3831
mp 370 3354 3832
intro 3833
imp 3775 370
spec 125 51 3354
spec 3835 1 3836
spec 3268 1 3354
imp 629 341
all 3839
all 3840
* 424 5
s 3842
= 676 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 142
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
imp 3856 89
imp 3841 3857
imp 3858 89
imp 3859 89
imp 272 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
subst 3868 5 51 3354 3354
mp 3267 3838 3869
subst 1068 1 51 3870 3391
mp 3775 3837 3871
mp 370 3354 3872
intro 3873
mp 1651 3834 3874
intro 3875
dne 3876
intro 3877
intro 3878
gen 3879
gen 3880
mp 3353 3459 3881
intro 3882
= 25 150
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 132 3888
+ 837 490
= 184 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 3588
all 3895
all 3896
+ 636 127
s 3898
* 3899 5
s 3900
= 676 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 142
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
imp 3914 89
imp 3897 3915
imp 3916 89
imp 3917 89
imp 272 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
+ 2363 292
= 184 3927
imp 3928 89
all 3929
imp 3930 89
v n12
= 59 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 302
all 3937
imp 3938 322
imp 3938 89
imp 3940 336
imp 3941 89
imp 3939 3942
imp 3943 89
imp 291 3944
imp 3931 3945
all 3946
all 3947
+ 804 142
s 3949
* 3950 5
s 3951
= 779 3952
imp 3953 89
all 3954
imp 3955 89
* 1 3952
+ 3957 127
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3956 3963
imp 3964 89
imp 3965 89
imp 3948 3966
imp 3967 89
imp 3968 89
imp 272 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
= 8 148
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 749 3982
imp 3983 89
imp 3977 3984
+ 2523 292
= 184 3986
imp 3987 89
all 3988
imp 3989 89
v n13
= 59 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 302
all 3996
imp 3997 322
imp 3997 89
imp 3999 336
imp 4000 89
imp 3998 4001
imp 4002 89
imp 291 4003
imp 3990 4004
all 4005
all 4006
+ 837 142
s 4008
* 4009 5
s 4010
= 779 4011
imp 4012 89
all 4013
imp 4014 89
* 1 4011
+ 4016 127
= 17 4017
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
imp 4024 89
imp 4007 4025
imp 4026 89
imp 4027 89
imp 272 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
+ 490 1
= 4037 5
imp 4038 89
all 4039
imp 4040 89
+ 490 17
= 8 4042
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 4041 4047
imp 4048 89
imp 4036 4049
all 4050
= 184 837
imp 4052 89
all 4053
imp 4054 89
imp 4055 3588
all 4056
all 4057
+ 677 1
* 2058 5
s 4060
= 4059 4061
imp 4062 89
all 4063
imp 4064 89
* 1 4061
+ 4066 490
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4065 4072
imp 4073 89
imp 4074 89
imp 4058 4075
imp 4076 89
imp 4077 89
imp 272 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
= 184 2363
imp 4087 89
all 4088
imp 4089 89
imp 4090 3945
all 4091
all 4092
* 2626 5
s 4094
= 779 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 127
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
imp 4108 89
imp 4093 4109
imp 4110 89
imp 4111 89
imp 272 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
+ 3932 292
= 184 4121
imp 4122 89
all 4123
imp 4124 89
v n14
= 59 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 302
all 4131
imp 4132 322
imp 4132 89
imp 4134 336
imp 4135 89
imp 4133 4136
imp 4137 89
imp 291 4138
imp 4125 4139
all 4140
all 4141
+ 2363 142
s 4143
* 4144 5
s 4145
= 779 4146
imp 4147 89
all 4148
imp 4149 89
* 1 4146
+ 4151 127
= 17 4152
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
imp 4150 4157
imp 4158 89
imp 4159 89
imp 4142 4160
imp 4161 89
imp 4162 89
imp 272 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 3323
all 4172
all 4173
imp 4120 4174
imp 797 4004
all 4176
all 4177
imp 4178 888
imp 4179 89
imp 4180 89
imp 272 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
v n15
= 59 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 302
all 4195
imp 4196 322
imp 4196 89
imp 4198 336
imp 4199 89
imp 4197 4200
imp 4201 89
imp 291 4202
imp 2858 4203
all 4204
all 4205
imp 4206 3305
imp 4207 89
imp 4208 89
imp 272 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 3323
all 4218
all 4219
imp 4189 4220
all 4221
spec 3329 490 3354
spec 4222 142 4223
spec 4175 17 4224
mp 4086 4225 3354
spec 4051 1 4226
spec 3985 5 4227
imp 629 3945
all 4229
all 4230
= 4059 3843
imp 4232 89
all 4233
imp 4234 89
+ 3848 490
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 4231 4244
imp 4245 89
imp 4246 89
imp 272 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
= 1 593
refl 143
law 4257
subst 4256 143 127 3354 4258
subst 4255 127 143 4259 3354
mp 3926 4228 4260
mp 132 3354 3354
intro 4262
intro 4263
mp 3889 4261 4264
intro 4265
dne 4266
mp 132 3354 4267
intro 4268
gen 4269
mp 146 3354 4270
intro 4271
dne 4272
intro 4273
intro 4274
intro 4275
gen 4276
gen 4277
gen 4278
gen 4279
gen 4280
mp 3349 3883 4281
intro 4282
+ 804 903
= 184 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 2580
all 4289
all 4290
+ 292 675
s 4292
* 4293 5
s 4294
= 779 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 127
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 89
imp 4291 4309
imp 4310 89
imp 4311 89
imp 272 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
+ 127 183
= 8 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 136 4326
imp 4327 89
imp 4320 4328
all 4329
imp 3325 4330
all 4331
+ 636 0
= 184 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 1978
all 4338
all 4339
+ 490 0
s 4341
* 4342 5
s 4343
= 779 4344
imp 4345 89
all 4346
imp 4347 89
* 1 4344
+ 4349 127
= 17 4350
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
imp 4348 4355
imp 4356 89
imp 4357 89
imp 4340 4358
imp 4359 89
imp 4360 89
imp 272 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
+ 17 0
= 8 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 123 4375
imp 4376 89
imp 4369 4377
all 4378
ind 3325
imp 1193 136
spec 125 5 3354
spec 4381 1 4382
= 4059 2542
imp 4384 89
all 4385
imp 4386 89
+ 2547 490
= 17 4388
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4387 4393
imp 4394 89
imp 4395 89
imp 2597 4396
imp 4397 89
imp 4398 89
imp 272 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 2597 3542
imp 4408 89
imp 4409 89
imp 272 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 1193
imp 4407 4419
= 676 4061
imp 4421 89
all 4422
imp 4423 89
+ 4066 142
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
imp 4058 4433
imp 4434 89
imp 4435 89
imp 272 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
= 779 4061
imp 4445 89
all 4446
imp 4447 89
+ 4066 127
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 89
imp 4058 4457
imp 4458 89
imp 4459 89
imp 272 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 119
imp 4444 4469
all 4470
imp 1965 3945
all 4472
all 4473
imp 4474 2040
imp 4475 89
imp 4476 89
imp 272 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4474 1997
imp 4486 89
imp 4487 89
imp 272 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 119
imp 4485 4497
all 4498
all 4499
spec 2056 127 3354
spec 4500 17 4501
spec 4471 5 4502
spec 4420 1 4503
mp 2051 4504 3354
imp 629 2580
all 4506
all 4507
imp 4508 3857
imp 4509 89
imp 4510 89
imp 272 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
add0 17
law 4520
subst 4519 4370 17 4521 3354
mp 2008 4505 4522
mp 119 4383 4523
mp 123 3354 4524
+ 5 0
= 1 4526
spec 125 1 3354
spec 124 4526 4528
= 1 4370
add0 5
law 4531
refl 4526
law 4533
subst 4530 4526 5 4532 4534
subst 1047 5 1 4523 3782
subst 119 5 4526 4535 4536
mp 4527 4529 4537
mp 4374 4525 4538
intro 4539
intro 4540
gen 4541
mp 4379 4380 4542
+ 837 636
= 184 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 3588
all 4549
all 4550
+ 636 490
s 4552
* 4553 5
s 4554
= 779 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 127
= 17 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 4551 4569
imp 4570 89
imp 4571 89
imp 272 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 797 3945
all 4583
all 4584
imp 4585 888
imp 4586 89
imp 4587 89
imp 272 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
spec 978 142 3354
spec 4599 150 4600
= 143 17
imp 4602 89
all 4603
imp 4604 89
+ 142 424
= 25 4606
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
imp 4605 4611
imp 4612 89
= 8 2413
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 749 4618
imp 4619 89
= 59 2865
imp 4621 89
all 4622
imp 4623 89
imp 4624 301
imp 1922 4625
all 4626
imp 4627 89
+ 490 675
= 8 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4041 4634
imp 4635 89
imp 4627 209
imp 4628 119
imp 4638 89
imp 4637 4639
s 4544
= 184 4641
imp 4642 89
all 4643
imp 4644 89
imp 4645 3588
all 4646
all 4647
s 4553
* 4649 5
s 4650
= 676 4651
imp 4652 89
all 4653
imp 4654 89
* 1 4651
+ 4656 142
= 17 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4655 4662
imp 4663 89
imp 4664 89
imp 4648 4665
imp 4666 89
imp 4667 89
imp 272 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
+ 2363 804
= 184 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 3945
all 4682
all 4683
s 2854
* 4685 5
s 4686
= 676 4687
imp 4688 89
all 4689
imp 4690 89
* 1 4687
+ 4692 142
= 17 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4691 4698
imp 4699 89
imp 4700 89
imp 4684 4701
imp 4702 89
imp 4703 89
imp 272 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
s 4677
= 184 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 3945
all 4718
all 4719
s 4685
* 4721 5
s 4722
= 779 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 127
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 4736 89
imp 4720 4737
imp 4738 89
imp 4739 89
imp 272 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
= 59 4552
imp 4749 89
all 4750
imp 4751 89
imp 4752 301
imp 875 4753
all 4754
imp 4755 2094
imp 4755 89
imp 4757 1068
imp 4758 89
imp 4756 4759
imp 4760 89
imp 4748 4761
imp 4712 4762
+ 2523 837
= 184 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 4004
all 4769
all 4770
* 4641 5
s 4772
= 676 4773
imp 4774 89
all 4775
imp 4776 89
* 1 4773
+ 4778 142
= 17 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4777 4784
imp 4785 89
imp 4786 89
imp 4771 4787
imp 4788 89
imp 4789 89
imp 272 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
s 4764
= 184 4799
imp 4800 89
all 4801
imp 4802 89
imp 4803 4004
all 4804
all 4805
s 4641
* 4807 5
s 4808
= 779 4809
imp 4810 89
all 4811
imp 4812 89
* 1 4809
+ 4814 127
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4813 4820
imp 4821 89
imp 4822 89
imp 4806 4823
imp 4824 89
imp 4825 89
imp 272 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
= 59 2854
imp 4835 89
all 4836
imp 4837 89
imp 4838 301
imp 1969 4839
all 4840
imp 4841 2094
imp 4841 89
imp 4843 1068
imp 4844 89
imp 4842 4845
imp 4846 89
imp 4834 4847
imp 4798 4848
all 4849
imp 1965 4139
all 4851
all 4852
imp 4853 2040
imp 4854 89
imp 4855 89
imp 272 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 2062 4139
all 4865
all 4866
imp 4867 2082
imp 4868 89
imp 4869 89
imp 272 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 2571 2009
all 4879
imp 4880 2094
imp 4880 89
imp 4882 1068
imp 4883 89
imp 4881 4884
imp 4885 89
imp 4878 4886
imp 4864 4887
all 4888
all 4889
spec 2104 490 3354
spec 4890 148 4891
spec 4850 1 4892
spec 4763 5 4893
mp 4580 4894 3354
+ 142 183
s 148
+ 490 424
= 4898 1
+ 51 1234
= 1 2863
= 2863 1
+ 1234 51
+ 127 490
+ 4904 51
= 4905 1
+ 51 142
+ 17 4907
+ 127 257
+ 51 128
= 4909 4910
+ 142 8
+ 5 143
= 4912 4913
all 4914
spec 34 17 3354
spec 4915 51 4916
spec 4911 142 4917
+ 142 51
+ 17 4919
+ 490 51
+ 127 4921
= 4922 128
+ 1 490
= 4037 4924
spec 15 142 3354
spec 4925 51 4926
refl 4920
law 4928
subst 4923 4919 4907 4927 4929
+ 4904 1
+ 127 4037
= 4931 4932
+ 142 5
+ 4934 1
= 4935 4912
all 4936
spec 23 17 3354
spec 4937 142 4938
spec 4933 51 4939
subst 4906 4920 4908 4930 4940
subst 4906 4908 4900 4918 4941
s 1234
= 1 4905
+ 1234 0
s 4945
+ 4904 0
s 4947
= 4948 208
add0 1234
law 4950
refl 4946
law 4952
subst 4949 4945 1234 4951 4953
addS 1234 0
law 4955
subst 4906 4946 4943 4954 4956
refl 4903
law 4958
subst 4944 4903 4943 4957 4959
= 2863 208
spec 4925 17 4926
refl 4897
law 4963
subst 4961 148 1234 4962 4964
subst 4902 4943 4903 4960 4965
subst 4902 4903 4900 4942 4966
subst 4901 4897 4900 4967 4964
+ 51 17
+ 142 4969
+ 51 127
+ 490 4971
= 4972 1
+ 51 148
+ 51 2862
= 4975 257
refl 4974
law 4977
subst 4976 148 1234 4962 4978
+ 490 257
+ 51 4037
= 4980 4981
+ 292 8
+ 292 1
+ 5 4984
= 4983 4985
all 4986
spec 34 142 3354
spec 4987 51 4988
spec 4982 17 4989
subst 4973 4974 4900 4979 4990
= 4898 4037
= 424 1
+ 17 51
+ 1 127
= 128 4995
spec 15 17 3354
spec 4996 51 4997
+ 127 51
= 1 4999
= 4999 1
s 4370
+ 127 0
s 5003
= 5004 208
refl 5002
law 5006
subst 5005 4370 17 4521 5007
addS 17 0
law 5009
subst 5001 5002 183 5008 5010
refl 4994
law 5012
subst 5000 4994 183 5011 5013
subst 4993 4994 4969 4998 5014
refl 4896
law 5016
subst 4992 183 4969 5015 5017
subst 4899 4970 4900 4991 5018
subst 4899 4900 4897 4968 5019
subst 4255 4896 4897 5020 3354
mp 4676 4895 5021
mp 4638 3354 3354
intro 5023
intro 5024
mp 4640 5022 5025
intro 5026
dne 5027
mp 4628 5028 3354
subst 1047 5 1 5029 3782
= 8 4606
imp 5031 89
all 5032
imp 5033 89
mp 749 3354 3354
+ 2413 1
= 5036 4606
imp 5037 89
all 5038
imp 5039 89
+ 490 142
= 25 5041
imp 5042 89
all 5043
imp 5044 89
+ 5041 1
= 5046 5
imp 5047 89
all 5048
imp 5049 89
imp 5050 123
imp 5045 5051
spec 140 1 3354
spec 139 1269 5053
spec 5052 4321 5054
mp 4617 5055 3354
= 128 424
imp 5057 89
all 5058
imp 5059 89
= 143 142
imp 5061 89
all 5062
imp 5063 89
= 4037 490
imp 5065 89
all 5066
imp 5067 89
= 5046 593
imp 5069 89
all 5070
imp 5071 89
imp 749 5072
imp 5068 5073
= 4984 292
imp 5075 89
all 5076
imp 5077 89
+ 292 17
+ 5079 1
+ 292 5
= 5080 5081
imp 5082 89
all 5083
imp 5084 89
imp 123 5085
imp 5078 5086
all 5087
+ 636 1
= 5089 127
imp 5090 89
all 5091
imp 5092 89
+ 636 17
+ 5094 1
= 5095 150
imp 5096 89
all 5097
imp 5098 89
imp 123 5099
imp 5093 5100
all 5101
all 5102
spec 159 127 3354
spec 5103 127 5104
spec 5088 17 5105
spec 5074 183 5106
spec 107 127 3354
mp 5064 5107 5108
spec 117 17 3354
mp 5060 5109 5110
mp 5040 5056 5111
mp 5034 5035 5112
intro 5113
subst 4636 1 5 5030 5114
mp 4613 3354 5115
intro 5116
mp 4637 3354 3354
intro 5118
intro 5119
mp 4640 5022 5120
intro 5121
dne 5122
mp 4627 5123 3354
subst 1047 5 208 5124 3782
= 7 4606
imp 5126 89
all 5127
imp 5128 89
= 143 6
imp 5130 89
all 5131
imp 5132 89
= 4037 17
imp 5134 89
all 5135
imp 5136 89
imp 123 4041
imp 5137 5138
= 4984 17
imp 5140 89
all 5141
imp 5142 89
= 4984 5
imp 5144 89
all 5145
imp 5146 89
imp 123 5147
imp 5143 5148
all 5149
spec 140 127 3354
spec 5150 1 5151
spec 5139 208 5152
mp 749 5153 3354
spec 117 1 3354
mp 117 5154 5155
mp 5133 3354 5156
= 7 6
imp 5158 89
all 5159
imp 5160 89
= 184 183
imp 5162 89
all 5163
imp 5164 89
imp 201 201
imp 5165 5166
= 779 17
imp 5168 89
all 5169
imp 5170 89
= 779 5
imp 5172 89
all 5173
imp 5174 89
imp 123 5175
imp 5171 5176
all 5177
spec 140 208 3354
spec 5178 208 5179
spec 5167 4321 5180
= 208 208
= 6 1
imp 5183 201
spec 125 208 3354
spec 5184 208 5185
refl 208
law 5187
mp 5182 5186 5188
mp 5161 5181 5189
= 2415 4606
imp 5191 89
all 5192
imp 5193 89
= 7 2414
imp 5195 89
all 5196
imp 5197 89
s 5041
= 184 5199
imp 5200 89
all 5201
imp 5202 89
+ 5199 1
= 5204 5
imp 5205 89
all 5206
imp 5207 89
imp 5208 201
imp 5203 5209
s 1269
spec 5178 5211 5179
spec 5210 4321 5212
spec 190 1 3354
spec 189 1269 5214
mp 4617 5215 3354
mp 5198 5213 5216
= 5211 4321
= 2414 1
imp 5219 5208
spec 125 5211 3354
spec 5220 4321 5221
+ 51 1237
= 1 4606
= 4606 1
+ 127 4969
+ 142 4971
= 5227 1
+ 51 1269
+ 51 2413
= 5230 257
+ 1 142
= 143 5232
spec 15 127 3354
spec 5233 17 5234
refl 5229
law 5236
subst 5231 1269 1237 5235 5237
+ 142 257
+ 51 143
= 5239 5240
+ 490 8
+ 5 4037
= 5242 5243
all 5244
spec 34 127 3354
spec 5245 51 5246
spec 5241 17 5247
subst 5228 5229 5223 5238 5248
= 4606 143
refl 4321
law 5251
subst 5250 183 4969 5015 5252
subst 5225 5226 5223 5249 5253
subst 5224 4321 5223 5254 5252
+ 1237 51
+ 127 142
+ 5257 51
= 5258 1
+ 17 4971
spec 4911 127 4917
+ 17 4999
+ 127 4919
= 5263 128
spec 5233 51 5234
refl 5262
law 5266
subst 5264 4999 4971 5265 5267
+ 5257 1
+ 127 143
= 5269 5270
spec 4937 127 4938
spec 5271 51 5272
subst 5259 5262 5260 5268 5273
subst 5259 5260 5223 5261 5274
s 1237
= 1 5258
+ 1237 0
s 5278
+ 5257 0
s 5280
= 5281 208
add0 1237
law 5283
refl 5279
law 5285
subst 5282 5278 1237 5284 5286
addS 1237 0
law 5288
subst 5259 5279 5276 5287 5289
refl 5256
law 5291
subst 5277 5256 5276 5290 5292
= 2414 208
refl 5211
law 5295
subst 5294 1269 1237 5235 5296
subst 5219 5276 5256 5293 5297
subst 5219 5256 5223 5275 5298
subst 5219 5223 4321 5255 5299
mp 5218 5222 5300
mp 5194 5217 5301
mp 5129 5190 5302
mp 5129 5157 5303
intro 5304
subst 4636 208 5 5125 5305
mp 4613 3354 5306
intro 5307
mp 4628 5117 5308
intro 5309
dne 5310
intro 5311
mp 4617 3354 3354
intro 5313
intro 5314
mp 4619 3354 5315
intro 5316
dne 5317
mp 4617 5312 5318
intro 5319
intro 5035
intro 5321
mp 4619 3354 5322
intro 5323
dne 5324
mp 749 5320 5325
intro 5326
= 779 4687
imp 5328 89
all 5329
imp 5330 89
+ 4692 127
= 17 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5331 5337
imp 5338 89
imp 5339 89
imp 4684 5340
imp 5341 89
imp 5342 89
imp 272 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
= 8 5041
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 4041 5356
imp 5357 89
imp 5351 5358
spec 5359 1 3354
mp 4580 5360 3354
mp 4620 5327 5361
mp 4613 3354 5362
intro 5363
gen 5364
mp 4582 4601 5365
intro 5366
dne 5367
intro 5368
gen 5369
intro 5370
gen 5371
mp 4332 4543 5372
intro 5373
gen 5374
gen 5375
gen 5376
mp 3330 4283 5377
intro 5378
spec 3281 1 3354
mp 3277 3354 3354
intro 5381
intro 5382
mp 3280 5380 5383
intro 5384
dne 5385
imp 3138 301
spec 5387 1 3354
mp 2839 5388 3354
subst 1068 1 51 5389 3391
* 1066 0
+ 5391 51
= 51 5392
= 51 1522
imp 5394 89
spec 5395 0 3354
= 1 5392
= 5392 1
+ 0 51
spec 3 51 3354
+ 1 51
= 5392 5401
= 5391 1
* 3395 0
mul0 3395
law 5405
* 1 0
= 5391 5407
refl 5391
law 5409
subst 5408 1066 3395 3411 5410
subst 5403 5404 0 5406 5411
refl 5392
law 5413
subst 5402 5391 0 5412 5414
subst 5398 5399 51 5400 5415
subst 5397 5392 51 5416 5414
mp 5393 5396 5417
intro 5418
subst 1526 51 1 5390 5419
intro 5420
gen 5421
mp 3276 5386 5422
intro 5423
mp 3284 3354 5424
= 17 51
imp 5426 89
= 17 1066
imp 5427 5428
imp 5429 5387
spec 3273 5 3354
spec 5430 1 5431
mp 3270 5432 3354
mp 2839 5433 3354
intro 5434
gen 5435
intro 5436
mp 3285 5425 5437
intro 5438
gen 5439
mp 3289 5379 5440
intro 5441
= 8 1066
imp 5443 89
all 5444
imp 5445 89
spec 228 1066 3366
imp 1789 89
imp 5448 5446
spec 255 1066 3354
spec 5449 1 5450
imp 2839 89
all 5452
spec 978 1 3354
spec 977 1 5454
spec 1531 1 3354
mp 1528 3354 3354
intro 5457
intro 5458
mp 1530 5456 5459
intro 5460
dne 5461
imp 3138 1526
spec 5463 1 3354
mp 2839 5464 3354
mp 1526 5462 5465
imp 3138 1099
= 1785 17
imp 5468 89
all 5469
imp 5470 89
spec 3174 5 3354
mp 5471 5472 3354
spec 5467 1 5473
mp 2839 5474 3354
mp 1099 5466 5475
mp 89 3354 5476
intro 5477
gen 5478
mp 5453 5455 5479
intro 5480
dne 5481
intro 5482
mp 5448 5451 5483
mp 5446 5447 5484
spec 3822 1 3823
= 0 1
imp 5487 89
imp 5488 370
imp 112 5489
spec 225 0 3354
spec 5490 1 5491
spec 112 1 3354
mp 112 5492 5493
= 257 3843
imp 5495 89
all 5496
imp 5497 89
+ 3848 0
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 3841 5507
imp 5508 89
imp 5509 89
imp 272 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
spec 3275 0 3354
subst 1068 1 0 3354 3391
spec 356 0 3354
subst 5518 0 1 5520 5521
mp 5518 5519 5522
mp 3179 3354 5523
intro 5524
refl 0
law 5526
subst 206 0 1 3354 5527
mp 206 5525 5528
intro 5529
mp 5488 5494 5530
mp 370 5486 5531
subst 301 51 1 3354 3827
mp 301 3354 5533
intro 5534
mp 3776 5532 5535
mp 1537 5485 5536
intro 5537
intro 5538
mp 3277 3354 5539
subst 1068 1 51 5434 3391
subst 1526 51 1 5541 5419
intro 5542
gen 5543
intro 5544
mp 3278 5540 5545
intro 5546
gen 5547
mp 3282 5442 5548
intro 5549
spec 3224 1 3354
mp 1651 3354 3354
subst 3868 5 1066 5552 3354
mp 3223 5551 5553
mp 301 3354 5554
intro 5555
mp 301 3354 3870
intro 5557
mp 1651 5556 5558
intro 5559
dne 5560
intro 5561
intro 5562
gen 5563
gen 5564
mp 3274 5550 5565
intro 5566
= 1533 3242
imp 5568 89
all 5569
imp 5570 89
+ 3247 51
= 17 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5571 5577
imp 5578 89
imp 5579 89
imp 3241 5580
imp 5581 89
imp 5582 89
imp 272 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
= 676 3242
imp 5592 89
all 5593
imp 5594 89
+ 3247 142
= 17 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 89
imp 3241 5604
imp 5605 89
imp 5606 89
imp 272 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 3267 119
imp 5615 5616
all 5617
imp 1965 3238
all 5619
all 5620
imp 5621 2040
imp 5622 89
imp 5623 89
imp 272 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5621 1997
imp 5633 89
imp 5634 89
imp 272 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 119
imp 5632 5644
all 5645
all 5646
spec 2056 51 3354
spec 5647 51 5648
spec 5618 1 5649
spec 5617 51 5650
mp 3267 5651 3354
imp 2293 3720
all 5653
imp 276 3238
all 5655
all 5656
imp 5657 345
imp 5658 89
imp 5659 89
imp 272 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5657 1947
imp 5669 89
imp 5670 89
imp 272 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
= 945 3242
imp 5680 89
all 5681
imp 5682 89
+ 3247 424
= 17 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5683 5689
imp 5690 89
imp 5691 89
imp 3241 5692
imp 5693 89
imp 5694 89
imp 272 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5654 5703
imp 5679 5704
imp 797 3238
all 5706
all 5707
imp 5708 888
imp 5709 89
imp 5710 89
imp 272 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 907 3238
all 5720
all 5721
imp 5722 958
imp 5723 89
imp 5724 89
imp 272 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 3231 5733
imp 5719 5734
all 5735
spec 973 51 3354
spec 5736 0 5737
spec 5705 0 5738
spec 356 51 3354
mp 5668 5739 5740
imp 5654 3157
imp 3157 5654
imp 5743 89
imp 5742 5744
spec 3162 0 3354
mp 5743 3354 3354
intro 5747
intro 5748
mp 5745 5746 5749
intro 5750
dne 5751
mp 3157 5752 3814
mp 5654 5741 5753
mp 5591 5652 5754
intro 5755
gen 5756
mp 3269 5567 5757
intro 5758
imp 3196 3475
imp 5760 89
imp 5761 89
imp 272 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 3196 3518
imp 5771 89
imp 5772 89
imp 272 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 3223 119
imp 5781 5782
all 5783
imp 1965 3193
all 5785
all 5786
imp 5787 2040
imp 5788 89
imp 5789 89
imp 272 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5787 1997
imp 5799 89
imp 5800 89
imp 272 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 119
imp 5798 5810
all 5811
all 5812
spec 2056 1066 3354
spec 5813 1066 5814
spec 5784 1 5815
spec 5783 51 5816
mp 3223 5817 3354
imp 1754 3150
all 5819
imp 3229 3193
all 5821
all 5822
imp 5823 3646
imp 5824 89
imp 5825 89
imp 272 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5823 3256
imp 5835 89
imp 5836 89
imp 272 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
imp 3196 3686
imp 5846 89
imp 5847 89
imp 272 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5820 5856
imp 5845 5857
imp 797 3193
all 5859
all 5860
imp 5861 888
imp 5862 89
imp 5863 89
imp 272 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 907 3193
all 5873
all 5874
imp 5875 958
imp 5876 89
imp 5877 89
imp 272 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 3186 5886
imp 5872 5887
all 5888
spec 973 1066 3354
spec 5889 51 5890
spec 5858 0 5891
imp 1754 3720
all 5893
imp 5894 89
imp 276 3193
all 5896
all 5897
imp 5898 345
imp 5899 89
imp 5900 89
imp 272 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5898 1947
imp 5910 89
imp 5911 89
imp 272 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
imp 5895 5845
imp 5920 5921
imp 5875 927
imp 5923 89
imp 5924 89
imp 272 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 3188 5933
imp 5872 5934
all 5935
spec 942 1066 3354
spec 5936 0 5937
spec 5922 0 5938
spec 356 1066 3354
mp 5909 5939 5940
= 1066 51
= 51 1066
spec 3777 1066 3778
spec 107 1066 3354
mp 1750 5944 5945
subst 1755 1066 51 3354 3413
mp 5943 5946 5947
intro 5948
= 1078 0
imp 5950 89
all 5951
imp 5952 89
= 1078 1066
imp 5954 89
all 5955
imp 5956 89
spec 5893 1066 3354
spec 92 1066 3354
mp 5957 5958 5959
spec 102 1066 3354
mp 5953 5960 5961
mp 5942 5949 5962
intro 5963
mp 5895 5941 5964
mp 5834 5892 5965
imp 5820 3157
imp 3157 5820
imp 5968 89
imp 5967 5969
spec 3170 1066 3354
mp 5968 3354 3354
intro 5972
intro 5973
mp 5970 5971 5974
intro 5975
dne 5976
mp 3157 5977 3814
mp 5820 5966 5978
mp 5770 5818 5979
intro 5980
gen 5981
mp 3225 5759 5982
intro 5983
= 0 1095
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5989 3179
imp 3179 5989
imp 5991 89
imp 5990 5992
spec 1531 0 3354
mp 5991 3354 3354
intro 5995
intro 5996
mp 5993 5994 5997
intro 5998
dne 5999
mp 3179 6000 3354
+ 0 0
= 0 6002
spec 5986 0 3354
= 1 6002
add0 0
law 6006
refl 6002
law 6008
subst 6005 6002 0 6007 6009
mp 6003 6004 6010
intro 6011
mp 5988 6001 6012
intro 6013
mp 3180 5984 6014
intro 6015
= 1791 17
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 300 1797
imp 6022 89
imp 6023 89
imp 1544 6024
imp 6025 89
imp 6026 89
all 6027
spec 1807 5 3354
mp 5471 6029 3354
mp 6021 6030 3354
imp 1899 89
all 6032
spec 1817 1 3354
spec 1816 51 6034
= 127 1095
imp 6036 89
all 6037
imp 6038 89
= 1078 127
imp 6040 89
all 6041
imp 6042 89
imp 6039 6043
imp 6043 6039
imp 6045 89
imp 6044 6046
spec 1108 17 3354
mp 6045 3354 3354
intro 6049
intro 6050
mp 6047 6048 6051
intro 6052
dne 6053
= 1078 17
imp 6055 89
all 6056
imp 6057 89
imp 1145 1103
imp 6058 6059
all 6060
spec 1585 1066 3354
spec 6061 1 6062
spec 6060 17 6063
spec 1108 1 3354
mp 1104 3354 3354
intro 6066
intro 6067
mp 1107 6065 6068
intro 6069
dne 6070
imp 611 363
= 128 51
imp 6073 89
all 6074
imp 6075 89
imp 6076 206
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 1099
spec 1903 5 3354
mp 1741 6082 3354
imp 5428 89
imp 1122 6084
imp 1526 6085
spec 1909 5 3354
spec 6086 5 6087
mp 1775 6088 3354
mp 3793 6089 3795
mp 1906 6083 6090
spec 6081 1 6091
mp 1899 6092 3354
mp 1099 6071 6093
mp 1103 6064 6094
imp 3116 4396
imp 6096 89
imp 6097 89
imp 272 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 4055 2580
all 6107
all 6108
imp 6109 4457
imp 6110 89
imp 6111 89
imp 272 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 1145
imp 2969 6121
imp 4090 3588
all 6123
all 6124
imp 6125 4109
imp 6126 89
imp 6127 89
imp 272 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 1145
imp 3127 6137
all 6138
= 70 142
imp 6140 89
all 6141
imp 6142 89
imp 6109 4433
imp 6144 89
imp 6145 89
imp 272 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6154 3139
all 6155
all 6156
imp 1122 6157
spec 3144 5 3354
spec 6158 127 6159
mp 6143 6160 3354
spec 6139 1 6161
spec 6122 17 6162
* 5 51
spec 53 5 3354
* 636 51
= 184 6166
imp 6167 89
all 6168
imp 6169 89
* 804 51
= 59 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 302
all 6176
imp 6177 322
imp 6177 89
imp 6179 336
imp 6180 89
imp 6178 6181
imp 6182 89
imp 291 6183
imp 6170 6184
all 6185
all 6186
* 490 51
s 6188
* 6189 5
s 6190
= 779 6191
imp 6192 89
all 6193
imp 6194 89
* 1 6191
+ 6196 127
= 17 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6195 6202
imp 6203 89
imp 6204 89
imp 6187 6205
imp 6206 89
imp 6207 89
imp 272 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
spec 53 1 3354
= 208 5
= 70 51
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
= 379 51
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
= 208 17
* 127 51
s 6230
+ 6231 1
= 6232 6191
imp 6233 89
all 6234
imp 6235 89
+ 6196 6230
= 17 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6236 6242
imp 6243 89
imp 6244 89
imp 6187 6245
imp 6246 89
imp 6247 89
imp 272 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6229 6256
imp 5591 6257
imp 6228 6258
imp 2356 6259
= 1151 51
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
= 184 6171
imp 6266 89
all 6267
imp 6268 89
* 837 51
= 59 6270
imp 6271 89
all 6272
imp 6273 89
imp 6274 302
all 6275
imp 6276 322
imp 6276 89
imp 6278 336
imp 6279 89
imp 6277 6280
imp 6281 89
imp 291 6282
imp 6269 6283
all 6284
all 6285
* 292 51
s 6287
* 6288 5
s 6289
= 2910 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 2908
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
imp 6303 89
imp 6286 6304
imp 6305 89
imp 6306 89
imp 272 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 3030 6315
imp 5615 6316
imp 6265 6317
imp 2954 6318
all 6319
= 1533 490
imp 6321 89
all 6322
imp 6323 89
= 1 490
imp 1538 6325
imp 296 6326
all 6327
imp 6328 89
imp 6324 6329
imp 6330 89
= 1238 127
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
= 208 142
= 59 2699
imp 6338 89
all 6339
imp 6340 89
imp 6341 302
all 6342
imp 6343 322
imp 6343 89
imp 6345 336
imp 6346 89
imp 6344 6347
imp 6348 89
imp 291 6349
imp 2362 6350
all 6351
all 6352
= 2910 2384
imp 6354 89
all 6355
imp 6356 89
+ 2389 2908
= 17 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6357 6363
imp 6364 89
imp 6365 89
imp 6353 6366
imp 6367 89
imp 6368 89
imp 272 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6337 6377
imp 2969 6378
imp 6336 6379
imp 6331 6380
all 6381
all 6382
spec 3061 5 3354
spec 6383 51 6384
spec 6320 51 6385
spec 6260 1 6386
mp 1741 6387 3354
spec 3153 5 3354
mp 1741 6389 3354
mp 6223 6388 6390
mp 5591 6391 5754
mp 1891 3354 3354
intro 6393
intro 6394
mp 1898 3354 6395
intro 6396
dne 6397
imp 1537 370
imp 1073 6399
imp 123 370
imp 366 6401
all 6402
spec 140 51 3354
spec 6403 1066 6404
spec 6400 5 6405
spec 117 51 3354
mp 1073 6406 6407
mp 1660 3354 3354
intro 6409
intro 6410
mp 1740 3354 6411
intro 6412
dne 6413
mp 1660 6408 6414
mp 366 6398 6415
spec 15 1 3354
spec 14 51 6417
+ 5 51
= 1 6419
= 6419 1
+ 1 0
s 6422
s 4526
= 6424 208
add0 1
law 6426
refl 6423
law 6428
subst 6425 6422 1 6427 6429
addS 1 0
law 6431
subst 6421 6423 208 6430 6432
refl 5401
law 6434
subst 6420 5401 208 6433 6435
subst 5183 5401 257 6418 6436
subst 5183 257 5 6416 6437
mp 6218 6392 6438
subst 6216 52 1 6217 6439
subst 3868 6164 5 6165 6440
mp 2839 6163 6441
mp 6106 6442 3354
mp 300 6095 6443
mp 6043 6054 6444
mp 6039 3354 6445
intro 6446
gen 6447
mp 6033 6035 6448
intro 6449
dne 6450
intro 6451
mp 1526 3354 3354
intro 6453
intro 6454
mp 6022 3354 6455
intro 6456
dne 6457
mp 1526 6452 6458
intro 6459
mp 300 3354 3354
intro 6461
intro 6462
mp 6022 3354 6463
intro 6464
dne 6465
mp 300 6460 6466
intro 6467
mp 6023 3354 3354
intro 6469
intro 6470
mp 6025 3354 6471
intro 6472
dne 6473
mp 6023 6468 6474
intro 6475
mp 1544 3354 3354
intro 6477
intro 6478
mp 6025 3354 6479
intro 6480
dne 6481
mp 1544 6476 6482
intro 6483
mp 6026 6484 3354
mp 1831 3354 6485
intro 6486
gen 6487
mp 6028 6031 6488
intro 6489
dne 6490
mp 1099 3354 6491
intro 6492
mp 1105 3354 3354
intro 6494
intro 6495
mp 1107 6065 6496
intro 6497
dne 6498
= 184 1790
imp 6500 89
all 6501
imp 6502 89
= 59 1790
imp 6504 89
all 6505
imp 6506 89
imp 6507 302
all 6508
imp 6509 322
imp 6509 89
imp 6511 336
imp 6512 89
imp 6510 6513
imp 6514 89
imp 291 6515
imp 6503 6516
all 6517
all 6518
s 1790
* 6520 5
s 6521
= 1785 6522
imp 6523 89
all 6524
imp 6525 89
* 1 6522
+ 6527 1066
= 17 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6526 6533
imp 6534 89
imp 6535 89
imp 6519 6536
imp 6537 89
imp 6538 89
imp 272 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 3138 1103
imp 6547 6548
= 676 6522
imp 6550 89
all 6551
imp 6552 89
+ 6527 142
= 17 6554
imp 6555 89
all 6556
imp 6557 89
imp 6558 89
imp 6553 6559
imp 6560 89
imp 6561 89
imp 6519 6562
imp 6563 89
imp 6564 89
imp 272 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 3553 1145
imp 6573 6574
all 6575
imp 6573 3139
all 6577
all 6578
imp 1795 6579
spec 3144 1790 3354
spec 6580 5 6581
mp 6020 6582 3354
spec 6576 1066 6583
spec 6549 1 6584
= 1785 3843
imp 6586 89
all 6587
imp 6588 89
+ 3848 1066
= 17 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6589 6595
imp 6596 89
imp 6597 89
imp 3841 6598
imp 6599 89
imp 6600 89
imp 272 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
* 1066 1066
= 6610 1
+ 51 3395
+ 51 6612
= 1 1790
= 1790 1
+ 6612 51
= 6616 1
+ 3395 51
+ 51 6618
= 6619 257
+ 3395 1
+ 51 257
= 6621 6622
+ 51 5
+ 6624 1
+ 51 8
= 6625 6626
all 6627
spec 23 51 3354
spec 6628 51 6629
spec 6623 51 6630
refl 6619
law 6632
subst 6620 6618 6612 6631 6633
+ 6612 1
+ 51 6621
= 6635 6636
spec 6628 3395 6629
spec 6637 51 6638
subst 6617 6619 6613 6634 6639
s 6612
= 1 6616
+ 6612 0
s 6643
= 6644 208
add0 6612
law 6646
refl 6644
law 6648
subst 6645 6643 6612 6647 6649
addS 6612 0
law 6651
subst 6617 6644 6641 6650 6652
refl 6616
law 6654
subst 6642 6616 6641 6653 6655
= 1790 208
= 1784 1
s 3395
= 1 6618
= 6618 1
+ 3395 0
s 6662
= 6663 208
add0 3395
law 6665
refl 6663
law 6667
subst 6664 6662 3395 6666 6668
addS 3395 0
law 6670
subst 6661 6663 6659 6669 6671
refl 6618
law 6673
subst 6660 6618 6659 6672 6674
= 1784 208
refl 1784
law 6677
subst 6676 1066 3395 3411 6678
subst 6658 6659 6618 6675 6679
subst 6658 6618 6612 6631 6680
refl 1790
law 6682
subst 6657 1784 6612 6681 6683
subst 6615 6641 6616 6656 6684
subst 6615 6616 6613 6640 6685
subst 6614 1790 6613 6686 6683
* 3395 3395
= 6688 1
+ 3395 3395
spec 6623 3395 6630
+ 3415 3415
= 6692 1
+ 3395 3415
= 6694 6621
refl 6694
law 6696
subst 6695 3415 3395 3441 6697
+ 1 3415
= 6692 6699
refl 6692
law 6701
subst 6700 3415 3395 3441 6702
subst 6693 6694 6690 6698 6703
* 3395 1
+ 55 55
= 6705 6706
* 6624 1
+ 55 59
= 6708 6709
all 6710
spec 80 51 3354
spec 6711 51 6712
spec 6707 3395 6713
subst 6689 6692 6690 6704 6714
subst 6689 6690 6613 6691 6715
* 3395 1066
= 6717 6705
refl 6717
law 6719
subst 6718 1066 3395 3411 6720
= 6610 3387
refl 6610
law 6723
subst 6722 1066 3395 3411 6724
subst 6611 6717 6688 6721 6725
subst 6611 6688 6613 6716 6726
subst 6611 6613 1790 6687 6727
= 184 6610
imp 6729 89
all 6730
imp 6731 89
= 59 6610
imp 6733 89
all 6734
imp 6735 89
imp 6736 302
all 6737
imp 6738 322
imp 6738 89
imp 6740 336
imp 6741 89
imp 6739 6742
imp 6743 89
imp 291 6744
imp 6732 6745
all 6746
all 6747
s 6610
* 6749 5
s 6750
= 779 6751
imp 6752 89
all 6753
imp 6754 89
* 1 6751
+ 6756 127
= 17 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6755 6762
imp 6763 89
imp 6764 89
imp 6748 6765
imp 6766 89
imp 6767 89
imp 272 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
* 1066 51
= 6777 1
* 3395 51
= 6779 1
spec 6707 51 6713
subst 6780 3417 3395 3430 6781
= 6777 52
refl 6777
law 6784
subst 6783 1066 3395 3411 6785
subst 6778 6779 3395 6782 6786
subst 6778 3395 1066 3414 6787
imp 6732 3193
all 6789
all 6790
s 6777
+ 6792 1
= 6793 6751
imp 6794 89
all 6795
imp 6796 89
+ 6756 6777
= 17 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6797 6803
imp 6804 89
imp 6805 89
imp 6791 6806
imp 6807 89
imp 6808 89
imp 272 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6791 6765
imp 6818 89
imp 6819 89
imp 272 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 6776
imp 797 6745
all 6830
all 6831
imp 6832 888
imp 6833 89
imp 6834 89
imp 272 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 5872 6843
all 6844
* 1066 804
= 59 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 302
all 6851
imp 6852 322
imp 6852 89
imp 6854 336
imp 6855 89
imp 6853 6856
imp 6857 89
imp 291 6858
imp 797 6859
all 6860
all 6861
imp 6862 888
imp 6863 89
imp 6864 89
imp 272 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 899 6873
all 6874
all 6875
imp 1103 6876
spec 3081 1066 3354
spec 6877 1066 6878
mp 5957 6879 5959
spec 6845 6610 6880
spec 6829 6777 6881
* 490 1066
= 184 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 3193
all 6888
all 6889
* 127 1066
s 6891
* 6892 5
s 6893
= 6232 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 6230
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6907 89
imp 6890 6908
imp 6909 89
imp 6910 89
imp 272 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
= 2910 6894
imp 6920 89
all 6921
imp 6922 89
+ 6899 2908
= 17 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6923 6929
imp 6930 89
imp 6931 89
imp 6890 6932
imp 6933 89
imp 6934 89
imp 272 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
all 6943
imp 3223 6944
spec 2942 1066 3354
spec 6945 51 6946
mp 5770 6947 5979
spec 6919 1066 6948
mp 6817 6882 6949
subst 6776 6777 1066 6788 6950
subst 6609 6610 1790 6728 6951
mp 6547 6585 6952
mp 2839 6953 3354
mp 1103 6499 6954
mp 1099 3354 6955
intro 6956
mp 6021 6493 6957
intro 6958
dne 6959
intro 6960
gen 6961
intro 6962
gen 6963
mp 3175 6016 6964
intro 6965
intro 3814
mp 3166 3354 6967
spec 3150 1 3354
mp 2293 6969 3354
intro 6970
intro 6971
gen 6972
intro 6973
mp 3167 6968 6974
intro 6975
gen 6976
mp 3171 6966 6977
intro 6978
mp 3158 3354 6967
mp 3159 6980 6974
intro 6981
gen 6982
mp 3163 6979 6983
intro 6984
spec 3777 1 3778
mp 1537 3354 3354
intro 6987
intro 6988
mp 1543 3354 6989
intro 6990
dne 6991
mp 1537 6986 6992
mp 3775 6993 3392
intro 6994
mp 301 6995 6970
intro 6996
intro 6997
gen 6998
mp 3154 6985 6999
intro 7000
spec 3148 1 3354
spec 3147 51 7002
mp 2293 7003 3354
spec 97 1 3354
mp 97 7004 7005
intro 7006
gen 7007
mp 3151 7001 7008
intro 7009
imp 405 1193
imp 136 7011
spec 229 5 3354
spec 7012 1 7013
imp 207 136
imp 1122 7015
spec 1232 5 3354
spec 7016 1 7017
mp 1145 7018 3354
mp 207 7019 3354
mp 123 7014 7020
spec 1232 1 3354
spec 1231 5 7022
mp 409 7023 3354
mp 1565 7024 3354
mp 219 7021 7025
mp 119 3354 7026
intro 7027
subst 1047 5 0 3354 3782
subst 119 0 5 7029 3354
intro 7030
= 48 17
imp 7032 89
all 7033
imp 7034 89
spec 1563 5 3354
subst 300 1 0 3354 3354
mp 7035 7036 7037
mp 995 7031 7038
subst 1068 1 5 7039 3391
mp 119 3354 7040
intro 7041
mp 207 7028 7042
intro 7043
dne 7044
mp 119 3354 7045
intro 7046
subst 1193 0 1 5520 3354
intro 7048
spec 1563 1 3354
subst 409 5 0 3354 3354
mp 1562 7050 7051
mp 206 7049 7052
mp 119 3354 7053
intro 7054
mp 1565 7047 7055
intro 7056
dne 7057
intro 7058
intro 7059
gen 7060
gen 7061
mp 3149 7010 7062
intro 7063
* 490 837
= 184 7065
imp 7066 89
all 7067
imp 7068 89
* 292 2363
= 59 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 302
all 7075
imp 7076 322
imp 7076 89
imp 7078 336
imp 7079 89
imp 7077 7080
imp 7081 89
imp 291 7082
imp 7069 7083
all 7084
all 7085
* 127 636
s 7087
* 7088 5
s 7089
= 676 7090
imp 7091 89
all 7092
imp 7093 89
* 1 7090
+ 7095 142
= 17 7096
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 7094 7101
imp 7102 89
imp 7103 89
imp 7086 7104
imp 7105 89
imp 7106 89
imp 272 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 6109 4075
imp 7116 89
imp 7117 89
imp 272 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
+ 903 1
= 7127 4095
imp 7128 89
all 7129
imp 7130 89
+ 4100 292
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 6125 7140
imp 7141 89
imp 7142 89
imp 272 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 184 7070
imp 7152 89
all 7153
imp 7154 89
* 636 2523
= 59 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 302
all 7161
imp 7162 322
imp 7162 89
imp 7164 336
imp 7165 89
imp 7163 7166
imp 7167 89
imp 291 7168
imp 7155 7169
all 7170
all 7171
* 142 804
s 7173
* 7174 5
s 7175
= 779 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 127
= 17 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
imp 7189 89
imp 7172 7190
imp 7191 89
imp 7192 89
imp 272 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 1847
imp 7151 7202
= 184 2523
imp 7204 89
all 7205
imp 7206 89
imp 7207 3945
all 7208
all 7209
s 837
* 7211 5
s 7212
= 676 7213
imp 7214 89
all 7215
imp 7216 89
* 1 7213
+ 7218 142
= 17 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
imp 7226 89
imp 7210 7227
imp 7228 89
imp 7229 89
imp 272 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
= 184 7156
imp 7239 89
all 7240
imp 7241 89
* 804 3932
= 59 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 302
all 7248
imp 7249 322
imp 7249 89
imp 7251 336
imp 7252 89
imp 7250 7253
imp 7254 89
imp 291 7255
imp 7242 7256
all 7257
all 7258
s 7065
* 7260 5
s 7261
= 779 7262
imp 7263 89
all 7264
imp 7265 89
* 1 7262
+ 7267 127
= 17 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7266 7273
imp 7274 89
imp 7275 89
imp 7259 7276
imp 7277 89
imp 7278 89
imp 272 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 1145
imp 7238 7288
all 7289
spec 3112 1 3354
spec 3111 142 7291
spec 7290 17 7292
spec 7203 5 7293
mp 7126 7294 3354
imp 3841 4244
imp 7296 89
imp 7297 89
imp 272 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
* 1 142
= 142 1
* 1 490
= 1238 7309
spec 66 142 3354
spec 7310 1 7311
= 1 1235
refl 1151
law 7314
subst 7313 1151 127 3354 7315
subst 7308 1151 7307 7312 7316
subst 7306 127 7307 7317 3354
mp 7115 7295 7318
mp 383 3354 7319
intro 7320
gen 7321
mp 2155 3354 7322
intro 7323
dne 7324
intro 7325
intro 7326
gen 7327
gen 7328
intro 7329
gen 7330
gen 7331
mp 3145 7064 7332
intro 7333
imp 249 3112
all 7335
all 7336
= 7 183
imp 7338 89
all 7339
imp 7340 89
imp 7341 3112
spec 7336 208 3354
spec 7342 1 7343
spec 107 208 3354
mp 5161 7344 7345
gen 7346
intro 7347
all 7342
imp 7336 7349
all 7350
= 7 0
imp 7352 89
all 7353
imp 7354 89
imp 7355 3112
all 7356
ind 7336
spec 196 1 3354
imp 112 201
imp 276 7360
spec 5178 0 5179
spec 7361 1 7362
mp 7355 7363 3354
mp 112 7364 5493
mp 195 7359 7365
intro 7366
dne 7367
intro 7368
gen 7369
mp 7357 7358 7370
spec 1767 1 3354
mp 1538 7372 3354
= 779 2384
imp 7374 89
all 7375
imp 7376 89
+ 2389 127
= 17 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7377 7383
imp 7384 89
imp 7385 89
imp 6353 7386
imp 7387 89
imp 7388 89
imp 272 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 7397 1145
imp 2969 7398
all 7399
all 7400
all 7401
* 2363 636
= 184 7403
imp 7404 89
all 7405
imp 7406 89
* 2523 804
= 59 7408
imp 7409 89
all 7410
imp 7411 89
imp 7412 302
all 7413
imp 7414 322
imp 7414 89
imp 7416 336
imp 7417 89
imp 7415 7418
imp 7419 89
imp 291 7420
imp 7407 7421
all 7422
all 7423
* 804 490
s 7425
* 7426 5
s 7427
= 779 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 127
= 17 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7441 89
imp 7424 7442
imp 7443 89
imp 7444 89
imp 272 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 1145
imp 2969 7454
all 7455
all 7456
all 7457
= 184 2975
imp 7459 89
all 7460
imp 7461 89
imp 7462 2377
all 7463
all 7464
* 636 292
s 7466
* 7467 5
s 7468
= 779 7469
imp 7470 89
all 7471
imp 7472 89
* 1 7469
+ 7474 127
= 17 7475
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
imp 7473 7480
imp 7481 89
imp 7482 89
imp 7465 7483
imp 7484 89
imp 7485 89
imp 272 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 797 2537
all 7497
all 7498
imp 7499 888
imp 7500 89
imp 7501 89
imp 272 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
spec 978 474 3354
spec 7513 474 7514
* 490 142
= 1395 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
= 292 208
imp 7522 89
all 7523
= 490 0
imp 7525 89
spec 213 490 3354
= 0 490
= 257 292
imp 7529 89
all 7530
imp 7531 89
imp 370 5488
spec 204 0 3354
spec 7533 490 7534
= 1533 292
imp 7536 89
all 7537
imp 7538 89
spec 6400 490 6405
mp 1073 7540 6407
= 1 292
imp 1538 7542
imp 1922 7543
all 7544
imp 7545 89
imp 7539 7546
mp 7539 3354 3354
intro 7548
intro 7549
mp 7547 3354 7550
intro 7551
dne 7552
mp 7539 7541 7553
mp 7532 7535 7554
refl 490
law 7556
subst 7542 490 0 3354 7557
mp 7528 7555 7558
intro 7559
mp 7526 7527 7560
= 1238 5
imp 7562 89
all 7563
imp 7564 89
* 2523 2364
= 184 7566
imp 7567 89
all 7568
imp 7569 89
* 3932 2524
= 59 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 302
all 7576
imp 7577 322
imp 7577 89
imp 7579 336
imp 7580 89
imp 7578 7581
imp 7582 89
imp 291 7583
imp 7570 7584
all 7585
all 7586
* 837 2970
s 7588
* 7589 5
s 7590
= 4059 7591
imp 7592 89
all 7593
imp 7594 89
* 1 7591
+ 7596 490
= 17 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7595 7602
imp 7603 89
imp 7604 89
imp 7587 7605
imp 7606 89
imp 7607 89
imp 272 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
= 2910 7591
imp 7617 89
all 7618
imp 7619 89
+ 7596 2908
= 17 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7620 7626
imp 7627 89
imp 7628 89
imp 7587 7629
imp 7630 89
imp 7631 89
imp 272 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
= 184 7571
imp 7641 89
all 7642
imp 7643 89
* 3932 2523
* 3991 7645
= 59 7646
imp 7647 89
all 7648
imp 7649 89
imp 7650 302
all 7651
imp 7652 322
imp 7652 89
imp 7654 336
imp 7655 89
imp 7653 7656
imp 7657 89
imp 291 7658
imp 7644 7659
all 7660
all 7661
* 142 490
s 7663
+ 7664 1
* 2363 2975
s 7666
* 7667 5
s 7668
= 7665 7669
imp 7670 89
all 7671
imp 7672 89
* 1 7669
+ 7674 7663
= 17 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7673 7680
imp 7681 89
imp 7682 89
imp 7662 7683
imp 7684 89
imp 7685 89
imp 272 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
= 779 7669
imp 7695 89
all 7696
imp 7697 89
+ 7674 127
= 17 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7698 7704
imp 7705 89
imp 7706 89
imp 7662 7707
imp 7708 89
imp 7709 89
imp 272 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
* 5 17
= 7719 1
imp 7718 7720
imp 7694 7721
= 184 7646
imp 7723 89
all 7724
imp 7725 89
* 3991 3932
* 4126 7727
= 59 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 302
all 7733
imp 7734 322
imp 7734 89
imp 7736 336
imp 7737 89
imp 7735 7738
imp 7739 89
imp 291 7740
imp 7726 7741
all 7742
all 7743
s 7566
* 7745 5
s 7746
= 676 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 142
= 17 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
imp 7760 89
imp 7744 7761
imp 7762 89
imp 7763 89
imp 272 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
= 779 7747
imp 7773 89
all 7774
imp 7775 89
+ 7752 127
= 17 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7776 7782
imp 7783 89
imp 7784 89
imp 7744 7785
imp 7786 89
imp 7787 89
imp 272 7788
imp 7789 89
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 119
imp 7772 7797
all 7798
* 4126 3991
* 4190 7800
= 59 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 302
all 7806
imp 7807 322
imp 7807 89
imp 7809 336
imp 7810 89
imp 7808 7811
imp 7812 89
imp 291 7813
imp 1965 7814
all 7815
all 7816
imp 7817 2040
imp 7818 89
imp 7819 89
imp 272 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7817 1997
imp 7829 89
imp 7830 89
imp 272 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 119
imp 7828 7840
all 7841
all 7842
* 292 7516
spec 2056 7844 3354
spec 7843 7844 7845
spec 7799 64 7846
spec 7722 17 7847
= 208 292
= 184 2364
imp 7850 89
all 7851
imp 7852 89
imp 7853 2537
all 7854
all 7855
s 2970
* 7857 5
s 7858
= 676 7859
imp 7860 89
all 7861
imp 7862 89
* 1 7859
+ 7864 142
= 17 7865
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 7863 7870
imp 7871 89
imp 7872 89
imp 7856 7873
imp 7874 89
imp 7875 89
imp 272 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
* 636 1
= 7885 2992
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
= 1533 636
imp 7891 89
all 7892
imp 7893 89
= 1 636
imp 1538 7895
imp 875 7896
all 7897
imp 7898 89
imp 7894 7899
imp 7900 89
= 1533 804
imp 7902 89
all 7903
imp 7904 89
= 1 804
imp 1538 7906
imp 1969 7907
all 7908
imp 7909 89
imp 7905 7910
imp 7911 89
* 804 1
= 7913 7466
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
= 184 2524
imp 7919 89
all 7920
imp 7921 89
= 59 7645
imp 7923 89
all 7924
imp 7925 89
imp 7926 302
all 7927
imp 7928 322
imp 7928 89
imp 7930 336
imp 7931 89
imp 7929 7932
imp 7933 89
imp 291 7934
imp 7922 7935
all 7936
all 7937
s 2975
* 7939 5
s 7940
= 4059 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 490
= 17 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
imp 7954 89
imp 7938 7955
imp 7956 89
imp 7957 89
imp 272 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
= 208 636
+ 2912 1
= 7968 7669
imp 7969 89
all 7970
imp 7971 89
+ 7674 2911
= 17 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7972 7978
imp 7979 89
imp 7980 89
imp 7662 7981
imp 7982 89
imp 7983 89
imp 272 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7967 7992
imp 7966 7993
imp 7918 7994
imp 7912 7995
= 1533 837
imp 7997 89
all 7998
imp 7999 89
= 1 837
imp 1538 8001
imp 2571 8002
all 8003
imp 8004 89
imp 8000 8005
imp 8006 89
* 837 1
= 8008 2970
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
= 184 7645
imp 8014 89
all 8015
imp 8016 89
= 59 7727
imp 8018 89
all 8019
imp 8020 89
imp 8021 302
all 8022
imp 8023 322
imp 8023 89
imp 8025 336
imp 8026 89
imp 8024 8027
imp 8028 89
imp 291 8029
imp 8017 8030
all 8031
all 8032
s 2364
* 8034 5
s 8035
= 676 8036
imp 8037 89
all 8038
imp 8039 89
* 1 8036
+ 8041 142
= 17 8042
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
imp 8040 8047
imp 8048 89
imp 8049 89
imp 8033 8050
imp 8051 89
imp 8052 89
imp 272 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
= 208 804
= 2910 7747
imp 8063 89
all 8064
imp 8065 89
+ 7752 2908
= 17 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 8066 8072
imp 8073 89
imp 8074 89
imp 7744 8075
imp 8076 89
imp 8077 89
imp 272 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8062 8086
imp 8061 8087
imp 8013 8088
imp 8007 8089
all 8090
= 1533 2363
imp 8092 89
all 8093
imp 8094 89
= 1 2363
imp 1538 8096
imp 3579 8097
all 8098
imp 8099 89
imp 8095 8100
imp 8101 89
* 2363 1
= 8103 127
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
= 208 837
* 4126 636
= 184 8110
imp 8111 89
all 8112
imp 8113 89
* 4190 804
= 59 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 302
all 8120
imp 8121 322
imp 8121 89
imp 8123 336
imp 8124 89
imp 8122 8125
imp 8126 89
imp 291 8127
imp 8114 8128
all 8129
all 8130
* 3932 490
s 8132
* 8133 5
s 8134
= 2910 8135
imp 8136 89
all 8137
imp 8138 89
* 1 8135
+ 8140 2908
= 17 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8139 8146
imp 8147 89
imp 8148 89
imp 8131 8149
imp 8150 89
imp 8151 89
imp 272 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8109 8160
imp 2969 8161
imp 8108 8162
imp 8102 8163
all 8164
all 8165
spec 3061 292 3354
spec 8166 7516 8167
spec 8091 5 8168
spec 7996 1 8169
mp 7901 8170 3354
mp 7890 8171 3354
mp 7884 8172 3354
refl 292
law 8174
subst 7895 292 208 3354 8175
mp 7849 8173 8176
mp 7640 7848 8177
= 7127 3843
imp 8179 89
all 8180
imp 8181 89
+ 3848 292
= 17 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8182 8188
imp 8189 89
imp 8190 89
imp 3841 8191
imp 8192 89
imp 8193 89
imp 272 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
* 2992 142
* 7466 490
= 8204 1
* 490 292
* 142 8206
* 636 2992
= 1 8208
= 8208 1
* 292 7663
* 636 8206
= 8212 1
* 142 2992
* 490 7466
= 8215 1238
* 1 636
= 7885 8217
spec 66 292 3354
spec 8218 490 8219
refl 8214
law 8221
subst 8216 2992 8206 8220 8222
* 142 292
* 8224 490
* 2900 1
* 490 7885
= 8226 8227
* 1393 1
* 292 59
= 8229 8230
all 8231
spec 86 142 3354
spec 8232 292 8233
spec 8228 490 8234
* 292 142
* 8236 490
* 2381 292
* 1 292
= 8238 8239
spec 8218 142 8219
refl 8237
law 8242
subst 8240 8236 8224 8241 8243
= 1 8238
* 2381 1
* 636 1238
= 8246 8247
* 804 5
* 8249 1
* 804 59
= 8250 8251
all 8252
spec 86 292 3354
spec 8253 142 8254
spec 8248 490 8255
subst 8245 8237 8211 8256 8243
subst 8213 8237 8225 8244 8257
subst 8213 8225 8214 8235 8258
subst 8213 8214 8207 8223 8259
= 8208 7885
= 1395 8239
spec 66 490 3354
spec 8262 142 8263
refl 7844
law 8265
subst 8261 7516 7663 8264 8266
subst 8210 8211 8207 8260 8267
subst 8209 7844 8207 8268 8266
* 8206 142
* 292 636
* 8271 490
= 8272 1
* 490 8224
* 292 2900
= 8275 1
* 7663 292
* 8206 1
* 490 1395
= 8278 8279
spec 8232 490 8233
spec 8280 292 8281
* 7516 292
* 2992 636
= 8284 8217
refl 8283
law 8286
subst 8285 7516 7663 8264 8287
= 1 8284
* 2992 1
* 292 1238
= 8290 8291
* 636 5
* 8293 1
* 636 59
= 8294 8295
all 8296
spec 86 490 3354
spec 8297 142 8298
spec 8292 292 8299
subst 8289 8283 8274 8300 8287
subst 8276 8283 8277 8288 8301
subst 8276 8277 8207 8282 8302
* 490 8236
* 292 2381
= 8305 1395
refl 8304
law 8307
subst 8306 8236 8224 8241 8308
* 8271 1
* 292 7885
= 8310 8311
spec 8297 292 8298
spec 8312 142 8313
subst 8273 8304 8274 8309 8314
subst 8273 8274 8207 8303 8315
= 8204 7309
refl 8203
law 8318
subst 8317 2992 8206 8220 8319
subst 8205 8270 8207 8316 8320
subst 8205 8207 7844 8269 8321
subst 8202 8203 7844 8322 3354
mp 7616 8178 8323
* 1 17
= 70 8325
spec 66 5 3354
spec 8326 1 8327
= 1151 17
imp 8329 89
all 8330
imp 8331 89
= 1238 163
imp 8333 89
all 8334
imp 8335 89
imp 6335 8336
= 1395 17
imp 8338 89
all 8339
imp 8340 89
= 1395 69
imp 8342 89
all 8343
imp 8344 89
imp 8341 8345
all 8346
spec 390 127 3354
spec 8347 5 8348
spec 8337 1 8349
= 7127 4061
imp 8351 89
all 8352
imp 8353 89
+ 4066 292
= 17 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 8354 8360
imp 8361 89
imp 8362 89
imp 6109 8363
imp 8364 89
imp 8365 89
imp 272 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
+ 2058 1
= 8375 4095
imp 8376 89
all 8377
imp 8378 89
+ 4100 636
= 17 8380
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
imp 8379 8385
imp 8386 89
imp 8387 89
imp 6125 8388
imp 8389 89
imp 8390 89
imp 272 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
= 779 7941
imp 8400 89
all 8401
imp 8402 89
+ 7946 127
= 17 8404
imp 8405 89
all 8406
imp 8407 89
imp 8408 89
imp 8403 8409
imp 8410 89
imp 8411 89
imp 7938 8412
imp 8413 89
imp 8414 89
imp 272 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 7565
imp 8399 8424
= 779 8036
imp 8426 89
all 8427
imp 8428 89
+ 8041 127
= 17 8430
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8429 8435
imp 8436 89
imp 8437 89
imp 8033 8438
imp 8439 89
imp 8440 89
imp 272 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 1145
imp 7238 8450
all 8451
* 3991 636
= 184 8453
imp 8454 89
all 8455
imp 8456 89
* 4126 804
= 59 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 302
all 8463
imp 8464 322
imp 8464 89
imp 8466 336
imp 8467 89
imp 8465 8468
imp 8469 89
imp 291 8470
imp 8457 8471
all 8472
all 8473
* 2523 490
s 8475
* 8476 5
s 8477
= 779 8478
imp 8479 89
all 8480
imp 8481 89
* 1 8478
+ 8483 127
= 17 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8482 8489
imp 8490 89
imp 8491 89
imp 8474 8492
imp 8493 89
imp 8494 89
imp 272 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 1145
imp 2969 8504
all 8505
all 8506
spec 8507 142 3354
spec 8452 127 8508
spec 8425 5 8509
mp 8374 8510 3354
mp 7884 8511 3354
mp 8332 8350 8512
subst 7565 59 64 8328 8513
subst 7565 64 17 8324 8514
mp 2156 3354 8515
intro 8516
gen 8517
mp 7524 7561 8518
intro 8519
dne 8520
mp 383 3354 8521
intro 8522
= 184 7666
imp 8524 89
all 8525
imp 8526 89
= 59 7566
imp 8528 89
all 8529
imp 8530 89
imp 8531 302
all 8532
imp 8533 322
imp 8533 89
imp 8535 336
imp 8536 89
imp 8534 8537
imp 8538 89
imp 291 8539
imp 8527 8540
all 8541
all 8542
* 804 7466
s 8544
* 8545 5
s 8546
= 676 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 142
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
imp 8560 89
imp 8543 8561
imp 8562 89
imp 8563 89
imp 272 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
* 804 127
s 8573
+ 8574 1
= 8575 8547
imp 8576 89
all 8577
imp 8578 89
+ 8552 8573
= 17 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8579 8585
imp 8586 89
imp 8587 89
imp 8543 8588
imp 8589 89
imp 8590 89
imp 272 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
* 837 142
s 8600
+ 8601 1
= 8602 7591
imp 8603 89
all 8604
imp 8605 89
+ 7596 8600
= 17 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8606 8612
imp 8613 89
imp 8614 89
imp 7587 8615
imp 8616 89
imp 8617 89
imp 272 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
= 779 7591
imp 8627 89
all 8628
imp 8629 89
+ 7596 127
= 17 8631
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 8630 8636
imp 8637 89
imp 8638 89
imp 7587 8639
imp 8640 89
imp 8641 89
imp 272 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
= 1393 1
imp 8650 8651
imp 8626 8652
= 676 7669
imp 8654 89
all 8655
imp 8656 89
+ 7674 142
= 17 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8657 8663
imp 8664 89
imp 8665 89
imp 7662 8666
imp 8667 89
imp 8668 89
imp 272 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 7718 119
imp 8677 8678
all 8679
imp 1965 7741
all 8681
all 8682
imp 8683 2040
imp 8684 89
imp 8685 89
imp 272 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8683 1997
imp 8695 89
imp 8696 89
imp 272 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 119
imp 8694 8706
all 8707
all 8708
* 490 1177
spec 2056 8710 3354
spec 8709 8710 8711
spec 8680 1238 8712
spec 8653 5 8713
imp 8527 2377
all 8715
all 8716
imp 8717 8588
imp 8718 89
imp 8719 89
imp 272 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 7570 2537
all 8729
all 8730
imp 8731 8639
imp 8732 89
imp 8733 89
imp 272 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 8650
imp 797 7935
all 8744
all 8745
imp 8746 888
imp 8747 89
imp 8748 89
imp 272 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 797 7659
all 8758
all 8759
imp 8760 888
imp 8761 89
imp 8762 89
imp 272 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8757 8771
all 8772
= 7885 5
imp 8774 89
all 8775
imp 8776 89
imp 797 8471
all 8778
all 8779
imp 8780 888
imp 8781 89
imp 8782 89
imp 272 8783
imp 8784 89
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
all 8789
imp 8790 89
imp 899 8791
all 8792
all 8793
imp 8777 8794
spec 3081 490 3354
spec 8795 1177 8796
mp 7520 8797 3354
spec 8773 8710 8798
spec 8743 1238 8799
* 490 2364
= 184 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 2537
all 8806
all 8807
* 127 2970
s 8809
* 8810 5
s 8811
= 2910 8812
imp 8813 89
all 8814
imp 8815 89
* 1 8812
+ 8817 2908
= 17 8818
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 8816 8823
imp 8824 89
imp 8825 89
imp 8808 8826
imp 8827 89
imp 8828 89
imp 272 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
= 779 7859
imp 8838 89
all 8839
imp 8840 89
+ 7864 127
= 17 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8841 8847
imp 8848 89
imp 8849 89
imp 7856 8850
imp 8851 89
imp 8852 89
imp 272 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
* 490 2524
= 184 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 7935
all 8867
all 8868
* 127 2975
s 8870
* 8871 5
s 8872
= 2910 8873
imp 8874 89
all 8875
imp 8876 89
* 1 8873
+ 8878 2908
= 17 8879
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
imp 8877 8884
imp 8885 89
imp 8886 89
imp 8869 8887
imp 8888 89
imp 8889 89
imp 272 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
all 8898
imp 8861 8899
spec 2942 1177 3354
spec 8900 1 8901
mp 7494 8902 3354
spec 8837 490 8903
mp 8728 8800 8904
mp 8599 8714 8905
* 7516 127
= 8203 1
* 127 7663
= 1 7844
= 7844 1
* 490 2908
= 8211 1
* 127 7516
= 8214 1151
refl 8914
law 8916
subst 8915 7516 7663 8264 8917
* 2911 142
* 8224 1
* 142 1395
= 8920 8921
* 1235 1
* 490 59
= 8923 8924
all 8925
spec 86 127 3354
spec 8926 490 8927
spec 8922 142 8928
* 490 127
* 8930 142
= 8237 7309
spec 8262 127 8263
refl 8931
law 8934
subst 8932 8930 2911 8933 8935
= 1 8237
* 8236 1
* 292 1151
= 8938 8939
spec 8297 127 8298
spec 8940 142 8941
subst 8937 8931 8912 8942 8935
subst 8913 8931 8919 8936 8943
subst 8913 8919 8914 8929 8944
subst 8913 8914 8909 8918 8945
= 7844 1395
spec 7310 127 7311
refl 8710
law 8949
subst 8947 1177 2908 8948 8950
subst 8911 8912 8909 8946 8951
subst 8910 8710 8909 8952 8950
* 7663 127
= 8270 1
* 142 2911
= 8274 1
* 2908 490
* 7663 1
* 142 1238
= 8959 8960
spec 8926 142 8927
spec 8961 490 8962
* 1177 490
= 8283 8239
refl 8964
law 8966
subst 8965 1177 2908 8948 8967
= 1 8283
* 7516 1
* 490 1151
= 8970 8971
spec 8232 127 8233
spec 8972 490 8973
subst 8969 8964 8956 8974 8967
subst 8957 8964 8958 8968 8975
subst 8957 8958 8909 8963 8976
* 142 8930
= 8304 1238
refl 8978
law 8980
subst 8979 8930 2911 8933 8981
spec 8280 127 8281
subst 8955 8978 8956 8982 8983
subst 8955 8956 8909 8977 8984
= 8203 7307
refl 8907
law 8987
subst 8986 7516 7663 8264 8988
subst 8908 8954 8909 8985 8989
subst 8908 8909 8710 8953 8990
subst 7306 8907 8710 8991 3354
mp 8572 8906 8992
= 1 1393
spec 8262 1 8263
refl 1238
law 8996
subst 8994 1238 7309 8995 8997
= 1151 69
imp 8999 89
all 9000
imp 9001 89
imp 8332 9002
= 1238 17
imp 9004 89
all 9005
imp 9006 89
= 1238 69
imp 9008 89
all 9009
imp 9010 89
imp 9007 9011
all 9012
spec 390 17 3354
spec 9013 1 9014
spec 9003 490 9015
imp 8861 1847
imp 8374 9017
= 676 4095
imp 9019 89
all 9020
imp 9021 89
+ 4100 142
= 17 9023
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9022 9028
imp 9029 89
imp 9030 89
imp 6125 9031
imp 9032 89
imp 9033 89
imp 272 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 8423 1145
imp 9042 9043
all 9044
* 3932 636
= 184 9046
imp 9047 89
all 9048
imp 9049 89
* 3991 804
= 59 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 302
all 9056
imp 9057 322
imp 9057 89
imp 9059 336
imp 9060 89
imp 9058 9061
imp 9062 89
imp 291 9063
imp 9050 9064
all 9065
all 9066
* 2363 490
s 9068
* 9069 5
s 9070
= 779 9071
imp 9072 89
all 9073
imp 9074 89
* 1 9071
+ 9076 127
= 17 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9075 9082
imp 9083 89
imp 9084 89
imp 9067 9085
imp 9086 89
imp 9087 89
imp 272 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 1145
imp 2969 9097
all 9098
all 9099
spec 9100 127 3354
spec 9045 17 9101
spec 9018 1 9102
mp 6106 9103 3354
mp 7494 9104 3354
mp 1122 9016 9105
subst 1847 7309 1238 8998 9106
subst 1847 1238 5 8993 9107
mp 383 3354 9108
intro 9109
mp 7521 8523 9110
intro 9111
dne 9112
mp 383 3354 9113
intro 9114
gen 9115
mp 7496 7515 9116
intro 9117
dne 9118
intro 9119
intro 9120
gen 9121
gen 9122
gen 9123
subst 3112 59 17 3354 9124
intro 9125
imp 1000 3112
spec 9127 1 3354
= 7 163
imp 9129 89
all 9130
imp 9131 89
imp 207 9132
imp 2356 9133
spec 1917 5 3354
spec 9134 1 9135
mp 1741 9136 3354
mp 207 9137 3354
subst 201 59 17 3354 9138
mp 541 9128 9139
mp 3112 9126 9140
intro 9141
spec 1568 1 3354
spec 1567 17 9143
= 64 17
spec 298 5 3354
= 1 69
refl 59
law 9148
subst 9147 59 64 8328 9149
subst 7720 59 17 3354 9150
mp 9145 9146 9151
intro 9152
mp 300 9144 9153
mp 2237 9154 3354
mp 207 9142 9155
mp 7458 3354 9156
intro 9157
gen 9158
mp 408 3354 9159
intro 9160
dne 9161
intro 9162
mp 409 3354 3354
intro 9164
intro 9165
mp 1762 3354 9166
intro 9167
dne 9168
mp 409 9163 9169
intro 9170
mp 1762 3354 6479
intro 9172
dne 9173
mp 1544 9171 9174
intro 9175
mp 1763 9176 3354
mp 7402 3354 9177
intro 9178
gen 9179
mp 1765 7373 9180
intro 9181
dne 9182
mp 3112 3354 9183
intro 9184
imp 3553 1193
imp 6106 9186
imp 6120 119
imp 6154 9188
all 9189
imp 3605 2040
imp 9191 89
imp 9192 89
imp 272 9193
imp 9194 89
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 3616 119
imp 9201 9202
all 9203
all 9204
spec 2056 17 3354
spec 9205 17 9206
spec 9190 5 9207
spec 9187 1 9208
mp 2969 9209 3354
* 51 17
spec 56 17 3354
subst 3868 9211 17 9212 3354
mp 3138 9210 9213
subst 1122 5 1 9214 3795
intro 9215
intro 9216
gen 9217
gen 9218
gen 9219
subst 3112 51 1 3392 9220
mp 3112 3354 9221
intro 9222
mp 1538 9185 9223
intro 9224
dne 9225
mp 3112 3354 9226
intro 9227
spec 3106 1 3354
* 0 17
spec 49 17 3354
subst 3868 9230 0 9231 3354
mp 3105 9229 9232
subst 1068 1 0 9233 3391
subst 1122 0 1 9234 3797
intro 9235
intro 9236
gen 9237
gen 9238
gen 9239
subst 3112 0 1 5520 9240
mp 3112 3354 9241
intro 9242
mp 207 9228 9243
intro 9244
dne 9245
intro 9246
imp 136 201
imp 854 9248
spec 5178 5 5179
spec 9249 17 9250
mp 249 9251 3354
= 779 6
imp 9253 89
all 9254
imp 9255 89
imp 9256 136
spec 393 5 3354
spec 9257 17 9258
mp 700 9259 3354
mp 501 9252 9260
mp 541 9128 9261
intro 9262
gen 9263
mp 7336 9247 9264
intro 9265
gen 9266
intro 9267
gen 9268
mp 7351 7371 9269
mp 7337 7348 9270
mp 3113 7334 9271
intro 9272
imp 3094 345
imp 9274 89
imp 9275 89
imp 272 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
= 676 259
imp 9285 89
all 9286
imp 9287 89
+ 264 142
= 17 9289
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9288 9294
imp 9295 89
imp 9296 89
imp 3094 9297
imp 9298 89
imp 9299 89
imp 272 9300
imp 9301 89
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 3105 119
imp 9308 9309
all 9310
imp 1965 3091
all 9312
all 9313
imp 9314 2040
imp 9315 89
imp 9316 89
imp 272 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
imp 9314 1997
imp 9326 89
imp 9327 89
imp 272 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 9336 119
imp 9325 9337
all 9338
all 9339
spec 2056 0 3354
spec 9340 0 9341
spec 9311 1 9342
spec 9310 0 9343
mp 3105 9344 3354
mp 9284 9345 5521
intro 9346
gen 9347
mp 3107 9273 9348
intro 9349
imp 907 2988
all 9351
all 9352
imp 9353 927
imp 9354 89
imp 9355 89
imp 272 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 938 9364
all 9365
imp 3078 9366
all 9367
= 59 2970
imp 9369 89
all 9370
imp 9371 89
imp 9372 302
all 9373
imp 9374 322
imp 9374 89
imp 9376 336
imp 9377 89
imp 9375 9378
imp 9379 89
imp 291 9380
imp 276 9381
all 9382
all 9383
imp 9384 1947
imp 9385 89
imp 9386 89
imp 272 9387
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 1958 9395
all 9396
ind 3078
imp 276 2988
all 9399
all 9400
imp 9401 1947
imp 9402 89
imp 9403 89
imp 272 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 3737 345
imp 9413 89
imp 9414 89
imp 272 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 3748 5487
imp 9423 9424
imp 276 1978
all 9426
all 9427
imp 9428 9297
imp 9429 89
imp 9430 89
imp 272 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9428 1947
imp 9440 89
imp 9441 89
imp 272 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 119
imp 9439 9451
all 9452
imp 2583 2040
imp 9454 89
imp 9455 89
imp 272 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 2594 119
imp 9464 9465
all 9466
all 9467
spec 2056 5 3354
spec 9468 0 9469
spec 9453 0 9470
spec 9425 1 9471
mp 3734 9472 3772
mp 1958 9473 3354
spec 356 69 3354
subst 9412 0 1 9474 9475
intro 9476
gen 9477
mp 9397 9398 9478
imp 2008 89
all 9480
imp 797 2580
all 9482
all 9483
imp 9484 888
imp 9485 89
imp 9486 89
imp 272 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
spec 978 17 3354
spec 9498 5 9499
imp 2062 2377
all 9501
all 9502
= 676 2068
imp 9504 89
all 9505
imp 9506 89
+ 2073 142
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
imp 9515 89
imp 9503 9516
imp 9517 89
imp 9518 89
imp 272 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 1965 2377
all 9528
all 9529
imp 9530 1997
imp 9531 89
imp 9532 89
imp 272 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 2633 2750
imp 9542 89
imp 9543 89
imp 272 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 2065 9516
imp 9553 89
imp 9554 89
imp 272 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 494 301
imp 296 9564
all 9565
imp 9566 2094
imp 9566 89
imp 9568 1068
imp 9569 89
imp 9567 9570
imp 9571 89
imp 2761 9572
imp 3341 9573
= 184 7211
imp 9575 89
all 9576
imp 9577 89
imp 9578 3588
all 9579
all 9580
s 2058
* 9582 5
s 9583
= 779 9584
imp 9585 89
all 9586
imp 9587 89
* 1 9584
+ 9589 127
= 17 9590
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 9588 9595
imp 9596 89
imp 9597 89
imp 9581 9598
imp 9599 89
imp 9600 89
imp 272 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 296 301
imp 1922 9610
all 9611
imp 9612 2094
imp 9612 89
imp 9614 1068
imp 9615 89
imp 9613 9616
imp 9617 89
imp 9609 9618
imp 4444 9619
all 9620
imp 2062 3945
all 9622
all 9623
imp 9624 2082
imp 9625 89
imp 9626 89
imp 272 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
imp 875 2009
all 9636
imp 9637 2094
imp 9637 89
imp 9639 1068
imp 9640 89
imp 9638 9641
imp 9642 89
imp 9635 9643
imp 4485 9644
all 9645
all 9646
spec 2104 127 3354
spec 9647 17 9648
spec 9621 1 9649
spec 9574 5 9650
mp 2008 9651 3354
mp 9563 9652 3354
mp 2014 3354 3354
intro 9654
intro 9655
mp 2016 9653 9656
intro 9657
dne 9658
mp 2013 9659 3354
subst 1047 5 1 9660 3782
= 59 2992
imp 9662 89
all 9663
imp 9664 89
imp 9665 2009
all 9666
imp 9667 89
imp 2540 3542
imp 9669 89
imp 9670 89
imp 272 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
= 59 7466
imp 9680 89
all 9681
imp 9682 89
imp 9683 9564
all 9684
imp 9685 89
imp 9686 9552
imp 9679 9687
imp 907 7935
all 9689
all 9690
imp 9691 927
imp 9692 89
imp 9693 89
imp 272 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9376 9702
imp 8757 9703
all 9704
spec 942 1177 3354
spec 9705 17 9706
spec 9688 1 9707
mp 9541 9708 3354
= 1151 7516
imp 9710 89
all 9711
imp 9712 89
= 1238 2992
imp 9714 89
all 9715
imp 9716 89
imp 9683 2106
all 9718
imp 296 2106
all 9720
imp 9719 9721
imp 9717 9722
imp 1922 2106
all 9724
imp 2108 9725
imp 8341 9726
all 9727
spec 2114 127 3354
spec 9728 1177 9729
spec 9723 17 9730
= 2908 1177
spec 9711 142 3354
= 1 7516
refl 1177
law 9735
subst 9734 1177 2908 8948 9736
mp 9732 9733 9737
intro 9738
mp 9713 9731 9739
mp 9667 9740 3354
mp 2011 3354 9741
intro 9742
mp 9668 9709 9743
subst 9552 1 5 9661 9744
mp 9527 3354 9745
intro 9746
mp 2012 3354 3354
intro 9748
intro 9749
mp 2016 9653 9750
intro 9751
dne 9752
mp 2011 9753 3354
subst 1047 5 208 9754 3782
= 945 2636
imp 9756 89
all 9757
imp 9758 89
+ 2641 424
= 17 9760
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
imp 9759 9765
imp 9766 89
imp 9767 89
imp 2633 9768
imp 9769 89
imp 9770 89
imp 272 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9685 9779
imp 9679 9780
imp 9691 958
imp 9782 89
imp 9783 89
imp 272 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9374 9792
imp 8757 9793
all 9794
spec 973 1177 3354
spec 9795 17 9796
spec 9781 1 9797
mp 9541 9798 3354
imp 296 2009
all 9800
imp 9801 2013
imp 9802 89
imp 9667 9803
imp 9803 9667
imp 9805 89
imp 9804 9806
imp 9721 89
imp 9725 9808
imp 9809 89
imp 9719 9810
imp 9810 9719
imp 9812 89
imp 9811 9813
imp 9814 89
= 59 8573
imp 9816 89
all 9817
imp 9818 89
imp 9819 2106
all 9820
imp 875 2106
all 9822
imp 9823 2336
imp 9824 89
imp 9821 9825
imp 9825 9821
imp 9827 89
imp 9826 9828
imp 9829 89
all 9830
spec 2345 142 3354
spec 9831 127 9832
spec 9815 17 9833
mp 9805 3354 3354
intro 9835
intro 9836
mp 9807 9834 9837
intro 9838
dne 9839
= 1238 142
imp 9841 89
all 9842
imp 9843 89
= 1395 490
imp 9845 89
all 9846
imp 9847 89
imp 9721 9725
imp 9848 9849
= 7885 17
imp 9851 89
all 9852
imp 9853 89
imp 2108 9823
imp 9854 9855
all 9856
spec 2114 142 3354
spec 9857 127 9858
spec 9850 17 9859
mp 9844 9860 3354
mp 2011 9861 3354
mp 9801 3354 9862
mp 2011 9863 3354
intro 9864
mp 9803 9840 9865
mp 9667 9799 9866
subst 9552 208 5 9755 9867
mp 9527 3354 9868
intro 9869
mp 2013 9747 9870
intro 9871
dne 9872
intro 9873
imp 4418 9679
spec 9875 1 3354
mp 2008 9876 3354
mp 9541 9874 9877
mp 9527 3354 9878
intro 9879
gen 9880
mp 9481 9500 9881
intro 9882
dne 9883
intro 9884
gen 9885
intro 9886
gen 9887
mp 9368 9479 9888
intro 9889
gen 9890
gen 9891
mp 3082 9350 9892
intro 9893
= 7665 7469
imp 9895 89
all 9896
imp 9897 89
+ 7474 7663
= 17 9899
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
imp 9898 9904
imp 9905 89
imp 9906 89
imp 7465 9907
imp 9908 89
imp 9909 89
imp 272 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
+ 7719 17
= 42 9919
+ 2270 1
= 8 9921
= 5 2270
imp 9922 9923
spec 40 1 3354
spec 39 7719 9925
spec 9924 17 9926
= 1296 1
* 1 127
+ 2270 127
= 9929 9930
= 1 183
refl 6
law 9933
subst 9932 6 142 3354 9934
refl 142
law 9936
subst 6325 142 6 9935 9937
= 277 1
* 6624 17
* 4969 127
= 9941 1
+ 17 7719
spec 4996 7719 4997
+ 9211 7719
* 51 127
+ 9946 2270
+ 1 2270
= 9947 9948
refl 9945
law 9950
subst 9949 9211 17 9212 9951
* 4969 1
+ 55 70
= 9953 9954
spec 6711 5 6712
spec 9955 17 9956
subst 9942 9945 9943 9952 9957
subst 9942 9943 9919 9944 9958
= 277 9929
= 183 1
= 25 42
spec 15 5 3354
spec 9962 51 9963
= 1 4994
= 4994 1
= 5002 208
refl 6424
law 9968
subst 9967 4526 5 4532 9969
addS 5 0
law 9971
subst 9966 6424 6 9970 9972
refl 6419
law 9974
subst 9965 6419 6 9973 9975
subst 9961 6419 6624 9964 9976
* 6 17
refl 9978
law 9979
subst 9960 6 6624 9977 9980
subst 9939 9940 9919 9959 9981
subst 9931 6 142 9938 9982
imp 9844 89
imp 7547 89
imp 9848 89
= 4995 8930
imp 8861 9987
imp 8374 9988
imp 9986 9989
imp 9985 9990
= 7885 292
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
= 13 1393
imp 8423 9997
imp 9042 9998
imp 9996 9999
imp 7901 10000
all 10001
= 7913 127
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
= 13 8293
imp 9096 10008
imp 2969 10009
imp 10007 10010
imp 7912 10011
all 10012
all 10013
spec 3028 142 3354
spec 10014 127 10015
spec 10002 17 10016
spec 9991 1 10017
mp 6331 10018 3354
mp 9984 10019 3354
mp 6106 10020 3354
mp 7494 10021 3354
subst 9928 161 9919 9983 10022
mp 9920 9927 10023
subst 8861 1 7719 10024 3354
mp 9918 3354 10025
intro 10026
gen 10027
mp 7496 7515 10028
intro 10029
dne 10030
intro 10031
intro 10032
intro 10033
intro 10034
gen 10035
gen 10036
gen 10037
gen 10038
mp 3062 9894 10039
intro 10040
imp 2974 884
all 10042
all 10043
s 8236
+ 10045 1
= 10046 2995
imp 10047 89
all 10048
imp 10049 89
+ 3000 8236
= 17 10051
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 10050 10056
imp 10057 89
imp 10058 89
imp 10044 10059
imp 10060 89
imp 10061 89
imp 272 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
s 5257
+ 10071 1
= 10072 2995
imp 10073 89
all 10074
imp 10075 89
+ 3000 5257
= 17 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
imp 10084 89
imp 10044 10085
imp 10086 89
imp 10087 89
imp 272 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 7462 1978
all 10097
all 10098
+ 142 490
s 10100
+ 10101 1
= 10102 7469
imp 10103 89
all 10104
imp 10105 89
+ 7474 10100
= 17 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 10106 10112
imp 10113 89
imp 10114 89
imp 10099 10115
imp 10116 89
imp 10117 89
imp 272 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
imp 10099 7483
imp 10127 89
imp 10128 89
imp 272 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
+ 5 17
= 10138 1
imp 10137 10139
imp 10126 10140
imp 7853 2580
all 10142
all 10143
imp 10144 7873
imp 10145 89
imp 10146 89
imp 272 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10144 8850
imp 10156 89
imp 10157 89
imp 272 10158
imp 10159 89
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 119
imp 10155 10167
all 10168
spec 9205 474 9206
spec 10169 13 10170
spec 10141 163 10171
= 676 7469
imp 10173 89
all 10174
imp 10175 89
+ 7474 142
= 17 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10176 10182
imp 10183 89
imp 10184 89
imp 7465 10185
imp 10186 89
imp 10187 89
imp 272 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
= 2415 7469
imp 10197 89
all 10198
imp 10199 89
+ 7474 2413
= 17 10201
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 10200 10206
imp 10207 89
imp 10208 89
imp 10099 10209
imp 10210 89
imp 10211 89
imp 272 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
imp 3553 10220
imp 10196 10221
= 2415 7859
imp 10223 89
all 10224
imp 10225 89
+ 7864 2413
= 17 10227
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 10226 10232
imp 10233 89
imp 10234 89
imp 10144 10235
imp 10236 89
imp 10237 89
imp 272 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 6120 10246
imp 7884 10247
all 10248
* 2523 636
= 184 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 7935
all 10255
all 10256
* 837 490
s 10258
* 10259 5
s 10260
= 676 10261
imp 10262 89
all 10263
imp 10264 89
* 1 10261
+ 10266 142
= 17 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10265 10272
imp 10273 89
imp 10274 89
imp 10257 10275
imp 10276 89
imp 10277 89
imp 272 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10254 3588
all 10287
all 10288
= 2415 10261
imp 10290 89
all 10291
imp 10292 89
+ 10266 2413
= 17 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10293 10299
imp 10300 89
imp 10301 89
imp 10289 10302
imp 10303 89
imp 10304 89
imp 272 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 3616 10313
imp 10286 10314
all 10315
all 10316
imp 7565 89
* 3991 837
= 59 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 302
all 10324
imp 10325 322
imp 10325 89
imp 10327 336
imp 10328 89
imp 10326 10329
imp 10330 89
imp 291 10331
imp 9050 10332
all 10333
all 10334
= 676 9071
imp 10336 89
all 10337
imp 10338 89
+ 9076 142
= 17 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 10339 10345
imp 10346 89
imp 10347 89
imp 10335 10348
imp 10349 89
imp 10350 89
imp 272 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
all 10357
imp 10358 89
imp 9050 1978
all 10360
all 10361
= 2415 9071
imp 10363 89
all 10364
imp 10365 89
+ 9076 2413
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10366 10372
imp 10373 89
imp 10374 89
imp 10362 10375
imp 10376 89
imp 10377 89
imp 272 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
imp 2008 10386
imp 10359 10387
all 10388
all 10389
all 10390
imp 10318 10391
imp 6331 10392
spec 2805 127 3354
spec 10393 17 10394
mp 2954 10395 3354
mp 2955 10396 3354
spec 10317 17 10397
spec 10249 1 10398
spec 10222 5 10399
mp 3020 10400 3354
mp 2969 10401 3354
mp 10096 10172 10402
* 490 804
= 184 10404
imp 10405 89
all 10406
imp 10407 89
imp 10408 1978
all 10409
all 10410
* 127 292
s 10412
* 10413 5
s 10414
= 7968 10415
imp 10416 89
all 10417
imp 10418 89
* 1 10415
+ 10420 2911
= 17 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 10419 10426
imp 10427 89
imp 10428 89
imp 10411 10429
imp 10430 89
imp 10431 89
imp 272 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 7069 2580
all 10441
all 10442
= 2910 7090
imp 10444 89
all 10445
imp 10446 89
+ 7095 2908
= 17 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10447 10453
imp 10454 89
imp 10455 89
imp 10443 10456
imp 10457 89
imp 10458 89
imp 272 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
all 10467
imp 3553 10468
spec 2942 17 3354
spec 10469 5 10470
mp 2969 10471 3354
spec 10440 127 10472
mp 10070 10403 10473
intro 10474
intro 10475
intro 10476
intro 10477
gen 10478
gen 10479
gen 10480
gen 10481
mp 3029 10041 10482
intro 10483
* 677 636
= 184 10485
imp 10486 89
all 10487
imp 10488 89
imp 10489 884
all 10490
all 10491
+ 546 1
* 506 5
s 10494
= 10493 10495
imp 10496 89
all 10497
imp 10498 89
* 1 10495
+ 10500 545
= 17 10501
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
imp 10499 10506
imp 10507 89
imp 10508 89
imp 10492 10509
imp 10510 89
imp 10511 89
imp 272 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
all 10518
imp 10519 89
imp 2939 10520
all 10521
* 0 292
= 184 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 1931
all 10528
all 10529
* 0 127
s 10531
+ 10532 1
* 0 142
s 10534
* 10535 5
s 10536
= 10533 10537
imp 10538 89
all 10539
imp 10540 89
* 1 10537
+ 10542 10531
= 17 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 10541 10548
imp 10549 89
imp 10550 89
imp 10530 10551
imp 10552 89
imp 10553 89
imp 272 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
ind 2939
imp 629 884
all 10564
all 10565
+ 10535 1
= 10567 3843
imp 10568 89
all 10569
imp 10570 89
+ 3848 10534
= 17 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10571 10577
imp 10578 89
imp 10579 89
imp 10566 10580
imp 10581 89
imp 10582 89
imp 272 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
= 1 9230
spec 49 5 3354
refl 1344
law 10594
subst 10592 1344 0 10593 10595
= 1 1344
spec 49 1 3354
refl 48
law 10599
subst 10597 48 0 10598 10600
subst 3748 0 48 10601 3772
subst 10591 0 1344 10596 10602
mp 10562 10563 10603
imp 629 1978
all 10605
all 10606
* 675 490
s 10608
+ 10609 1
= 10610 3843
imp 10611 89
all 10612
imp 10613 89
+ 3848 10608
= 17 10615
imp 10616 89
all 10617
imp 10618 89
imp 10619 89
imp 10614 10620
imp 10621 89
imp 10622 89
imp 10607 10623
imp 10624 89
imp 10625 89
imp 272 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
+ 17 8325
* 208 17
* 5 127
+ 127 10637
= 10638 1
+ 8325 17
* 6 127
= 1 10641
= 10641 1
* 257 17
* 6624 127
= 10645 1
spec 4996 8325 4997
+ 9211 8325
+ 9946 10637
+ 1 10637
= 10649 10650
refl 10648
law 10652
subst 10651 9211 17 9212 10653
spec 6711 1 6712
spec 6710 17 10655
subst 10646 10648 10635 10654 10656
subst 10646 10635 10640 10647 10657
= 10641 9929
refl 10636
law 10660
subst 10659 208 257 6437 10661
subst 10643 10644 10640 10658 10662
subst 10642 10636 10640 10663 10661
subst 10639 10640 10636 10664 10647
* 292 804
+ 804 10666
= 184 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 1978
all 10672
all 10673
+ 292 8224
s 10675
* 10676 5
s 10677
= 779 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 127
= 17 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
imp 10691 89
imp 10674 10692
imp 10693 89
imp 10694 89
imp 272 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
+ 5 64
* 208 5
= 9943 1
+ 64 5
= 1 9978
= 9978 1
* 257 5
= 9940 1
spec 9962 64 9963
+ 258 64
+ 1 7719
= 9945 10714
spec 56 5 3354
refl 10713
law 10717
subst 10715 258 5 10716 10718
spec 6710 5 10655
subst 10711 10713 10704 10719 10720
subst 10711 10704 10707 10712 10721
= 9978 8325
refl 10705
law 10724
subst 10723 208 257 6437 10725
subst 10709 10710 10707 10722 10726
subst 10708 10705 10707 10727 10725
subst 10706 10707 10705 10728 10712
= 184 10666
imp 10730 89
all 10731
imp 10732 89
imp 10733 1978
all 10734
all 10735
s 8224
* 10737 5
s 10738
= 779 10739
imp 10740 89
all 10741
imp 10742 89
* 1 10739
+ 10744 127
= 17 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10743 10750
imp 10751 89
imp 10752 89
imp 10736 10753
imp 10754 89
imp 10755 89
imp 272 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
= 2864 10678
imp 10765 89
all 10766
imp 10767 89
+ 10683 2862
= 17 10769
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 10768 10774
imp 10775 89
imp 10776 89
imp 10674 10777
imp 10778 89
imp 10779 89
imp 272 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10764 10788
+ 837 292
= 184 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 2580
all 10795
all 10796
+ 292 127
s 10798
+ 10799 1
+ 636 142
s 10801
* 10802 5
s 10803
= 10800 10804
imp 10805 89
all 10806
imp 10807 89
* 1 10804
+ 10809 10798
= 17 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10808 10815
imp 10816 89
imp 10817 89
imp 10797 10818
imp 10819 89
imp 10820 89
imp 272 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 9495 10829
all 10830
imp 797 3588
all 10832
all 10833
imp 10834 888
imp 10835 89
imp 10836 89
imp 272 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 3931 3588
all 10846
all 10847
= 2864 3952
imp 10849 89
all 10850
imp 10851 89
+ 3957 2862
= 17 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10852 10858
imp 10859 89
imp 10860 89
imp 10848 10861
imp 10862 89
imp 10863 89
imp 272 10864
imp 10865 89
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
all 10870
imp 10871 89
imp 10845 10872
all 10873
all 10874
imp 3553 10875
spec 2898 17 3354
spec 10876 5 10877
mp 2969 10878 3354
spec 10831 8325 10879
spec 10789 64 10880
mp 2939 10881 3354
subst 10703 10704 10705 10729 10882
subst 10634 10635 10636 10665 10883
intro 10884
gen 10885
mp 10522 10604 10886
intro 10887
gen 10888
gen 10889
mp 2943 10484 10890
intro 10891
imp 4288 1978
all 10893
all 10894
= 2864 4295
imp 10896 89
all 10897
imp 10898 89
+ 4300 2862
= 17 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10899 10905
imp 10906 89
imp 10907 89
imp 10895 10908
imp 10909 89
imp 10910 89
imp 272 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 3765 10919
all 10920
imp 2895 10921
all 10922
imp 4337 884
all 10924
all 10925
= 2415 4344
imp 10927 89
all 10928
imp 10929 89
+ 4349 2413
= 17 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10930 10936
imp 10937 89
imp 10938 89
imp 10926 10939
imp 10940 89
imp 10941 89
imp 272 10942
imp 10943 89
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
all 10948
imp 10949 89
imp 3748 10950
all 10951
ind 2895
+ 804 0
= 184 10954
imp 10955 89
all 10956
imp 10957 89
imp 10958 1978
all 10959
all 10960
+ 292 0
s 10962
* 10963 5
s 10964
= 2864 10965
imp 10966 89
all 10967
imp 10968 89
* 1 10965
+ 10970 2862
= 17 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10969 10976
imp 10977 89
imp 10978 89
imp 10961 10979
imp 10980 89
imp 10981 89
imp 272 10982
imp 10983 89
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
imp 9428 345
imp 10991 89
imp 10992 89
imp 272 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 9450 5487
imp 11001 11002
imp 276 2580
all 11004
all 11005
imp 11006 9297
imp 11007 89
imp 11008 89
imp 272 11009
imp 11010 89
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11006 1947
imp 11018 89
imp 11019 89
imp 272 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 119
imp 11017 11029
all 11030
spec 9205 0 9206
spec 11031 0 11032
spec 11003 1 11033
spec 356 17 3354
mp 9423 11034 11035
mp 3748 11036 3354
+ 4342 1
= 11038 3843
imp 11039 89
all 11040
imp 11041 89
+ 3848 4341
= 17 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 11042 11048
imp 11049 89
imp 11050 89
imp 10607 11051
imp 11052 89
imp 11053 89
imp 272 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
= 1 5003
refl 4370
law 11064
subst 11063 4370 17 4521 11065
subst 3553 5 4526 4535 3354
subst 11062 17 4370 11066 11067
subst 10990 0 1 11037 11068
intro 11069
gen 11070
mp 10952 10953 11071
imp 2594 89
all 11073
imp 10845 89
all 11075
imp 11076 89
spec 978 127 3354
spec 11077 5 11078
+ 837 2058
= 184 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 2580
all 11085
all 11086
+ 2866 1
+ 636 677
s 11089
* 11090 5
s 11091
= 11088 11092
imp 11093 89
all 11094
imp 11095 89
* 1 11092
+ 11097 2865
= 17 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 11096 11103
imp 11104 89
imp 11105 89
imp 11087 11106
imp 11107 89
imp 11108 89
imp 272 11109
imp 11110 89
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
all 11115
imp 11116 89
imp 4548 2580
all 11118
all 11119
= 10800 4555
imp 11121 89
all 11122
imp 11123 89
+ 4560 10798
= 17 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
imp 11132 89
imp 11120 11133
imp 11134 89
imp 11135 89
imp 272 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 9801 89
+ 2363 2626
= 184 11146
imp 11147 89
all 11148
imp 11149 89
imp 11150 3588
all 11151
all 11152
+ 3899 1
s 4284
* 11155 5
s 11156
= 11154 11157
imp 11158 89
all 11159
imp 11160 89
* 1 11157
+ 11162 3898
= 17 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11161 11168
imp 11169 89
imp 11170 89
imp 11153 11171
imp 11172 89
imp 11173 89
imp 272 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 9801 209
imp 11145 119
imp 11184 89
imp 11183 11185
imp 2062 2580
all 11187
all 11188
imp 11189 9516
imp 11190 89
imp 11191 89
imp 272 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
imp 11199 89
imp 2630 3588
all 11201
all 11202
imp 11203 2750
imp 11204 89
imp 11205 89
imp 272 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 1922 9564
all 11215
imp 11216 2094
imp 11216 89
imp 11218 1068
imp 11219 89
imp 11217 11220
imp 11221 89
imp 11214 11222
imp 3602 11223
imp 4055 3945
all 11225
all 11226
imp 11227 4433
imp 11228 89
imp 11229 89
imp 272 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
imp 9578 3945
all 11239
all 11240
imp 11241 9598
imp 11242 89
imp 11243 89
imp 272 11244
imp 11245 89
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 875 9610
all 11253
imp 11254 2094
imp 11254 89
imp 11256 1068
imp 11257 89
imp 11255 11258
imp 11259 89
imp 11252 11260
imp 11238 11261
all 11262
imp 1965 4004
all 11264
all 11265
imp 11266 2040
imp 11267 89
imp 11268 89
imp 272 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 2062 4004
all 11278
all 11279
imp 11280 2082
imp 11281 89
imp 11282 89
imp 272 11283
imp 11284 89
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 1969 2009
all 11292
imp 11293 2094
imp 11293 89
imp 11295 1068
imp 11296 89
imp 11294 11297
imp 11298 89
imp 11291 11299
imp 11277 11300
all 11301
all 11302
spec 2104 142 3354
spec 11303 17 11304
spec 11263 1 11305
spec 11224 5 11306
mp 2594 11307 3354
mp 11200 11308 3354
mp 11184 3354 3354
intro 11310
intro 11311
mp 11186 11309 11312
intro 11313
dne 11314
mp 11145 11315 3354
subst 1047 5 1 11316 3782
imp 629 3588
all 11318
all 11319
+ 10802 1
= 11321 3843
imp 11322 89
all 11323
imp 11324 89
+ 3848 10801
= 17 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 11325 11331
imp 11332 89
imp 11333 89
imp 11320 11334
imp 11335 89
imp 11336 89
imp 272 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
= 1 4898
subst 11346 4896 4900 5019 5017
subst 4902 4900 4896 11347 4967
imp 4717 3588
all 11349
all 11350
imp 11351 4737
imp 11352 89
imp 11353 89
imp 272 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
refl 128
law 11363
imp 296 4625
all 11365
imp 11366 89
imp 4681 3588
all 11368
all 11369
imp 11370 5340
imp 11371 89
imp 11372 89
imp 272 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 1922 4753
all 11382
imp 11383 89
imp 11384 11362
imp 11381 11385
imp 907 3945
all 11387
all 11388
imp 11389 927
imp 11390 89
imp 11391 89
imp 272 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 879 11400
imp 4596 11401
all 11402
spec 942 142 3354
spec 11403 148 11404
spec 11386 128 11405
mp 11144 11406 3354
imp 11366 9801
imp 9801 11366
imp 11409 89
imp 11408 11410
= 59 5094
imp 11412 89
all 11413
imp 11414 89
imp 11415 301
imp 1922 11416
all 11417
imp 11418 9725
imp 9725 11418
imp 11420 89
imp 11419 11421
imp 11422 89
spec 2824 142 3354
spec 11423 17 11424
mp 11408 3354 3354
intro 11426
intro 11427
mp 11411 11425 11428
intro 11429
dne 11430
mp 11366 11431 3354
mp 9801 3354 11432
intro 11433
mp 11367 11407 11434
subst 11362 128 128 11364 11435
subst 11345 4897 4896 11348 11436
subst 11182 1 5 11317 11437
mp 11117 3354 11438
intro 11439
mp 11183 3354 3354
intro 11441
intro 11442
mp 11186 11309 11443
intro 11444
dne 11445
mp 9801 11446 3354
subst 1047 5 208 11447 3782
+ 636 675
s 11449
+ 11450 1
= 11451 3843
imp 11452 89
all 11453
imp 11454 89
+ 3848 11449
= 17 11456
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11455 11461
imp 11462 89
imp 11463 89
imp 11320 11464
imp 11465 89
imp 11466 89
imp 272 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
s 128
+ 127 208
s 4934
= 11478 1
+ 51 4995
+ 142 6
= 1 11481
= 11481 1
+ 142 6624
= 11484 1
+ 51 4934
= 11486 257
spec 5233 1 5234
refl 4910
law 11489
subst 11487 128 4995 11488 11490
spec 5241 1 5247
subst 11485 4910 11480 11491 11492
= 11481 143
refl 11477
law 11495
subst 11494 208 257 6437 11496
subst 11483 4909 11480 11493 11497
subst 11482 11477 11480 11498 11496
+ 4995 51
+ 5 142
+ 11501 51
= 11502 1
+ 1 4971
+ 5 257
= 11505 6626
spec 34 1 3354
spec 33 51 11507
spec 11506 127 11508
+ 1 4999
+ 5 4919
= 11511 8
refl 11510
law 11513
subst 11512 4999 4971 5265 11514
+ 11501 1
= 11516 4913
spec 23 1 3354
spec 22 127 11518
spec 11517 51 11519
subst 11503 11510 11504 11515 11520
subst 11503 11504 11480 11509 11521
s 4995
= 1 11502
+ 4995 0
s 11525
+ 11501 0
s 11527
= 11528 208
add0 4995
law 11530
refl 11526
law 11532
subst 11529 11525 4995 11531 11533
addS 4995 0
law 11535
subst 11503 11526 11523 11534 11536
refl 11500
law 11538
subst 11524 11500 11523 11537 11539
= 11478 208
refl 11476
law 11542
subst 11541 128 4995 11488 11543
subst 11479 11523 11500 11540 11544
subst 11479 11500 11480 11522 11545
subst 11479 11480 11477 11499 11546
= 945 4723
imp 11548 89
all 11549
imp 11550 89
+ 4728 424
= 17 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11551 11557
imp 11558 89
imp 11559 89
imp 11351 11560
imp 11561 89
imp 11562 89
imp 272 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11383 11571
imp 11381 11572
imp 11389 958
imp 11574 89
imp 11575 89
imp 272 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 877 11584
imp 4596 11585
all 11586
spec 973 142 3354
spec 11587 148 11588
spec 11573 128 11589
mp 11144 11590 3354
mp 11409 3354 3354
intro 11592
intro 11593
mp 11411 11425 11594
intro 11595
dne 11596
mp 9801 11597 3354
mp 11366 11591 11598
subst 11362 11476 11477 11547 11599
subst 11475 4897 4896 11348 11600
subst 11182 208 5 11448 11601
mp 11117 3354 11602
intro 11603
mp 11145 11440 11604
intro 11605
dne 11606
intro 11607
imp 3591 3542
imp 11609 89
imp 11610 89
imp 272 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
= 11154 4687
imp 11620 89
all 11621
imp 11622 89
+ 4692 3898
= 17 11624
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
imp 11623 11629
imp 11630 89
imp 11631 89
imp 11370 11632
imp 11633 89
imp 11634 89
imp 272 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11619 11643
spec 11644 1 3354
mp 2594 11645 3354
mp 11144 11608 11646
mp 11117 3354 11647
intro 11648
gen 11649
mp 11074 11079 11650
intro 11651
dne 11652
intro 11653
gen 11654
intro 11655
gen 11656
mp 10923 11072 11657
intro 11658
gen 11659
gen 11660
mp 2899 10892 11661
intro 11662
= 59 2413
imp 11664 89
all 11665
imp 11666 89
imp 11667 301
imp 615 11668
spec 11669 1 3354
mp 300 11670 3354
= 70 4934
imp 11672 89
all 11673
imp 11674 89
imp 1145 11675
imp 6143 11676
spec 2810 1 3354
spec 2809 17 11678
spec 11677 5 11679
mp 300 11680 3354
mp 409 11681 3354
mp 2815 11671 11682
intro 11683
intro 11684
gen 11685
intro 11686
mp 2819 3354 11687
spec 900 1 3354
mp 300 11689 3354
imp 11675 1145
imp 6143 11691
spec 1126 1 3354
spec 1125 17 11693
spec 11692 5 11694
mp 300 11695 3354
mp 2815 11696 3354
mp 409 11690 11697
intro 11698
intro 11699
gen 11700
intro 11701
mp 2820 11688 11702
intro 11703
gen 11704
gen 11705
mp 2825 11663 11706
intro 11707
= 1151 1269
imp 11709 89
all 11710
imp 11711 89
= 1238 2413
imp 11713 89
all 11714
imp 11715 89
* 142 8
= 11717 1269
spec 11714 8 3354
* 490 18
= 11720 1
+ 1149 1151
* 490 17
+ 11723 1235
= 11724 1
= 1247 143
refl 1161
law 11727
subst 11726 1151 17 3354 11728
+ 1 1235
= 11724 11730
refl 11722
law 11732
subst 11731 1149 127 3354 11733
subst 11725 1161 1269 11729 11734
* 490 25
+ 11723 1238
= 11736 11737
* 292 8
+ 1393 1395
= 11739 11740
all 11741
spec 74 142 3354
spec 11742 5 11743
spec 11738 1 11744
subst 11721 11722 1269 11735 11745
mp 11718 11719 11746
intro 11747
mp 11716 3354 11748
intro 11749
gen 11750
mp 8331 3354 11751
intro 11752
dne 11753
mp 11712 3354 11754
intro 11755
gen 11756
mp 382 3354 11757
intro 11758
dne 11759
intro 11760
intro 11761
gen 11762
gen 11763
gen 11764
mp 2811 11708 11765
intro 11766
* 837 2058
= 184 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 2377
all 11773
all 11774
* 636 677
s 11776
* 11777 5
s 11778
= 676 11779
imp 11780 89
all 11781
imp 11782 89
* 1 11779
+ 11784 142
= 17 11785
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
imp 11783 11790
imp 11791 89
imp 11792 89
imp 11775 11793
imp 11794 89
imp 11795 89
imp 272 11796
imp 11797 89
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
all 11802
imp 11803 89
imp 11772 1978
all 11805
all 11806
= 2415 11779
imp 11808 89
all 11809
imp 11810 89
+ 11784 2413
= 17 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11811 11817
imp 11818 89
imp 11819 89
imp 11807 11820
imp 11821 89
imp 11822 89
imp 272 11823
imp 11824 89
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 2093 11831
imp 11804 11832
all 11833
all 11834
imp 2443 11835
all 11836
* 804 0
= 184 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 2988
all 11843
all 11844
* 292 0
s 11846
* 11847 5
s 11848
= 676 11849
imp 11850 89
all 11851
imp 11852 89
* 1 11849
+ 11854 142
= 17 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11853 11860
imp 11861 89
imp 11862 89
imp 11845 11863
imp 11864 89
imp 11865 89
imp 272 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11842 884
all 11875
all 11876
= 2415 11849
imp 11878 89
all 11879
imp 11880 89
+ 11854 2413
= 17 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11881 11887
imp 11888 89
imp 11889 89
imp 11877 11890
imp 11891 89
imp 11892 89
imp 272 11893
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
imp 3748 11901
imp 11874 11902
all 11903
all 11904
ind 2443
imp 9530 2040
imp 11907 89
imp 11908 89
imp 272 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
= 2415 1983
imp 11918 89
all 11919
imp 11920 89
+ 1988 2413
= 17 11922
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 11921 11927
imp 11928 89
imp 11929 89
imp 1981 11930
imp 11931 89
imp 11932 89
imp 272 11933
imp 11934 89
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 9450 11941
imp 11917 11942
all 11943
all 11944
* 5 0
* 17 0
= 1 11947
mul0 5
law 11949
refl 11946
law 11951
subst 11948 11946 0 11950 11952
= 1 18
= 13 5
imp 9401 9297
imp 11956 89
imp 11957 89
imp 272 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 276 2377
all 11967
all 11968
imp 11969 1947
imp 11970 89
imp 11971 89
imp 272 11972
imp 11973 89
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 206
spec 1960 474 3354
spec 11981 5 11982
mp 11966 11983 3354
subst 1047 5 0 11984 3782
spec 3 1 3354
subst 11955 0 5 11985 11986
refl 8
law 11988
subst 11954 8 1 11987 11989
subst 9450 1 8 11990 3354
intro 11991
intro 11992
gen 11993
gen 11994
subst 11945 0 11946 11953 11995
mp 11905 11906 11996
= 127 208
imp 11998 89
all 11999
spec 213 17 3354
= 0 17
spec 7533 17 7534
spec 6400 17 6405
mp 1073 12004 6407
mp 2350 3354 3354
intro 12006
intro 12007
mp 2355 3354 12008
intro 12009
dne 12010
mp 2350 12005 12011
mp 611 12003 12012
refl 17
law 12014
subst 1028 17 0 3354 12015
mp 12002 12013 12016
intro 12017
mp 2237 12001 12018
* 2363 2626
= 184 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 2537
all 12025
all 12026
* 804 903
s 12028
* 12029 5
s 12030
= 676 12031
imp 12032 89
all 12033
imp 12034 89
* 1 12031
+ 12036 142
= 17 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 12035 12042
imp 12043 89
imp 12044 89
imp 12027 12045
imp 12046 89
imp 12047 89
imp 272 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
all 12054
imp 12055 89
imp 12024 2580
all 12057
all 12058
= 2415 12031
imp 12060 89
all 12061
imp 12062 89
+ 12036 2413
= 17 12064
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 12063 12069
imp 12070 89
imp 12071 89
imp 12059 12072
imp 12073 89
imp 12074 89
imp 272 12075
imp 12076 89
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 2761 12083
imp 12056 12084
all 12085
all 12086
imp 1965 7935
all 12088
all 12089
imp 12090 2040
imp 12091 89
imp 12092 89
imp 272 12093
imp 12094 89
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
imp 3605 11930
imp 12102 89
imp 12103 89
imp 272 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
all 12110
imp 12111 89
imp 9609 12112
imp 12101 12113
all 12114
all 12115
+ 163 208
* 127 6
+ 8325 6
* 1 183
= 12119 12120
refl 127
law 12122
subst 2948 127 208 3354 12123
+ 9978 6
= 12125 1
+ 1 10707
+ 51 12127
* 208 6
* 6 183
= 1 12130
= 12130 1
* 257 6624
* 6624 4969
= 12134 1
+ 1 64
+ 6624 12136
+ 5 7719
+ 4969 12138
= 12139 1
+ 5 12136
+ 51 12141
+ 17 12138
+ 51 12143
= 12144 257
= 12143 1
+ 1 10704
+ 5 9943
= 12148 8
refl 12147
law 12150
subst 12149 10704 10707 10712 12151
+ 127 8
+ 5 128
= 12153 12154
all 12155
spec 34 5 3354
spec 12156 1 12157
spec 32 64 12158
subst 12146 12147 12127 12152 12159
refl 12142
law 12161
subst 12145 12141 12127 12160 12162
+ 4969 1
+ 51 25
= 12164 12165
spec 6628 5 6629
spec 12166 12136 12167
subst 12140 12142 12128 12163 12168
* 51 6624
* 1 6624
+ 12170 12171
* 51 4969
* 5 4969
+ 12173 12174
= 12175 1
+ 6624 12171
+ 4969 12174
= 12178 12164
= 12174 1
+ 52 64
+ 6164 7719
= 12182 10714
refl 12181
law 12184
subst 12183 52 1 6217 12185
* 5 257
+ 6164 59
= 12187 12188
spec 74 1 3354
spec 73 51 12190
spec 12189 5 12191
subst 12180 12181 12136 12186 12192
refl 12177
law 12194
subst 12179 12171 12136 12193 12195
+ 1 12174
= 12175 12197
= 12173 1
+ 1593 258
+ 1593 9211
= 12201 1
+ 51 258
+ 51 9211
= 12204 257
refl 12203
law 12206
subst 12205 258 5 10716 12207
+ 1 9211
= 12201 12209
refl 12200
law 12211
subst 12210 1593 51 3421 12212
subst 12202 12203 6624 12208 12213
spec 3433 5 3439
subst 12199 12200 6624 12214 12215
refl 12172
law 12217
subst 12198 12170 6624 12216 12218
subst 12176 12177 12137 12196 12219
spec 6710 6624 10655
subst 12135 12172 12137 12220 12221
subst 12135 12137 12128 12169 12222
* 257 6
* 6624 183
= 12225 6708
refl 12224
law 12227
subst 12226 6 6624 9977 12228
= 12130 12120
refl 12129
law 12231
subst 12230 208 257 6437 12232
subst 12132 12224 12133 12229 12233
subst 12132 12133 12128 12223 12234
subst 12131 12129 12128 12235 12232
+ 10707 257
+ 9919 6624
= 12238 1
+ 51 13
+ 64 12240
+ 51 10138
+ 7719 12242
= 12243 1
+ 64 13
+ 51 12245
+ 7719 10138
+ 51 12247
= 12248 257
+ 7719 8
+ 7719 1
+ 5 12251
= 12250 12252
+ 2270 8
+ 5 9921
= 12254 12255
all 12256
spec 34 64 3354
spec 12257 1 12258
spec 12253 5 12259
refl 12246
law 12261
subst 12249 12245 12127 12260 12262
+ 7719 257
+ 51 12251
= 12264 12265
spec 12257 51 12258
spec 12266 13 12267
subst 12244 12246 12128 12263 12268
+ 64 11505
+ 17 6624
+ 7719 12271
= 12272 12251
= 12271 1
+ 51 18
= 12275 257
spec 9962 1 9963
refl 6626
law 12278
subst 12276 8 13 12277 12279
+ 17 257
= 12281 12165
spec 12156 51 12157
spec 12282 1 12283
subst 12274 6626 12240 12280 12284
refl 12270
law 12286
subst 12273 11505 12240 12285 12287
+ 9919 1
+ 7719 25
= 12289 12290
+ 2270 5
+ 12292 1
= 12293 12254
all 12294
spec 23 64 3354
spec 12295 5 12296
spec 12291 257 12297
subst 12239 12270 12241 12288 12298
subst 12239 12241 12128 12269 12299
+ 10707 208
+ 9919 6
= 12302 12289
refl 12301
law 12304
subst 12303 208 257 6437 12305
+ 1 6
= 12125 12307
+ 10705 208
refl 12309
law 12310
subst 12308 10705 10707 10727 12311
subst 12126 12301 12237 12306 12312
subst 12126 12237 12128 12300 12313
subst 12126 12128 12129 12236 12314
subst 12121 208 127 12124 12315
* 2523 837
+ 12317 2058
= 184 12318
imp 12319 89
all 12320
imp 12321 89
imp 12322 7935
all 12323
all 12324
+ 2358 677
s 12326
* 12327 5
s 12328
= 676 12329
imp 12330 89
all 12331
imp 12332 89
* 1 12329
+ 12334 142
= 17 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12333 12340
imp 12341 89
imp 12342 89
imp 12325 12343
imp 12344 89
imp 12345 89
imp 272 12346
imp 12347 89
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
imp 12322 3588
all 12355
all 12356
= 2415 12329
imp 12358 89
all 12359
imp 12360 89
+ 12334 2413
= 17 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12361 12367
imp 12368 89
imp 12369 89
imp 12357 12370
imp 12371 89
imp 12372 89
imp 272 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 9609 12381
imp 12354 12382
all 12383
all 12384
imp 1186 12385
= 184 2699
imp 12387 89
all 12388
imp 12389 89
imp 12390 2537
all 12391
all 12392
s 2708
* 12394 5
s 12395
= 676 12396
imp 12397 89
all 12398
imp 12399 89
* 1 12396
+ 12401 142
= 17 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12400 12407
imp 12408 89
imp 12409 89
imp 12393 12410
imp 12411 89
imp 12412 89
imp 272 12413
imp 12414 89
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
all 12419
imp 12420 89
imp 12390 2580
all 12422
all 12423
= 2415 12396
imp 12425 89
all 12426
imp 12427 89
+ 12401 2413
= 17 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
imp 12436 89
imp 12424 12437
imp 12438 89
imp 12439 89
imp 272 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 4418 12448
imp 12421 12449
all 12450
all 12451
= 7 292
imp 12453 89
all 12454
imp 12455 89
* 3932 804
+ 12457 2058
= 184 12458
imp 12459 89
all 12460
imp 12461 89
imp 12462 8030
all 12463
all 12464
* 2363 292
+ 12466 677
s 12467
* 12468 5
s 12469
= 676 12470
imp 12471 89
all 12472
imp 12473 89
* 1 12470
+ 12475 142
= 17 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12474 12481
imp 12482 89
imp 12483 89
imp 12465 12484
imp 12485 89
imp 12486 89
imp 272 12487
imp 12488 89
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
all 12493
imp 12494 89
imp 2630 3945
all 12496
all 12497
imp 12498 2750
imp 12499 89
imp 12500 89
imp 272 12501
imp 12502 89
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
all 12507
imp 12508 89
imp 12462 3945
all 12510
all 12511
= 2415 12470
imp 12513 89
all 12514
imp 12515 89
+ 12475 2413
= 17 12517
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 12516 12522
imp 12523 89
imp 12524 89
imp 12512 12525
imp 12526 89
imp 12527 89
imp 272 12528
imp 12529 89
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12509 12536
imp 12495 12537
all 12538
all 12539
imp 12456 12540
all 12541
imp 10317 12542
imp 9984 12543
imp 6331 12544
imp 8341 89
= 7 636
imp 12547 89
all 12548
imp 12549 89
+ 9051 2058
= 184 12551
imp 12552 89
all 12553
imp 12554 89
* 4126 2363
= 59 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 302
all 12561
imp 12562 322
imp 12562 89
imp 12564 336
imp 12565 89
imp 12563 12566
imp 12567 89
imp 291 12568
imp 12555 12569
all 12570
all 12571
* 2523 292
+ 12573 677
s 12574
* 12575 5
s 12576
= 676 12577
imp 12578 89
all 12579
imp 12580 89
* 1 12577
+ 12582 142
= 17 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12581 12588
imp 12589 89
imp 12590 89
imp 12572 12591
imp 12592 89
imp 12593 89
imp 272 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
all 12600
imp 12601 89
imp 12555 2580
all 12603
all 12604
= 2415 12577
imp 12606 89
all 12607
imp 12608 89
+ 12582 2413
= 17 12610
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
imp 12609 12615
imp 12616 89
imp 12617 89
imp 12605 12618
imp 12619 89
imp 12620 89
imp 272 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 2761 12629
imp 12602 12630
all 12631
all 12632
imp 12550 12633
all 12634
imp 10390 12635
imp 12546 12636
imp 9985 12637
all 12638
spec 2799 127 3354
spec 12639 17 12640
spec 12545 5 12641
mp 2954 12642 3354
mp 2955 12643 3354
mp 12452 12644 3354
spec 12386 1 12645
spec 5184 127 5185
mp 3030 12647 12124
mp 1000 12646 12648
subst 12116 12117 12118 12316 12649
mp 12087 3354 12650
intro 12651
gen 12652
mp 12000 12019 12653
intro 12654
dne 12655
intro 12656
gen 12657
mp 11837 11997 12658
intro 12659
intro 12660
gen 12661
gen 12662
mp 2806 11767 12663
intro 12664
= 306 142
imp 12666 89
all 12667
imp 12668 89
+ 2699 9582
= 184 12670
imp 12671 89
all 12672
imp 12673 89
imp 12674 2537
all 12675
all 12676
+ 2708 2066
s 12678
* 12679 5
s 12680
= 676 12681
imp 12682 89
all 12683
imp 12684 89
* 1 12681
+ 12686 142
= 17 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12685 12692
imp 12693 89
imp 12694 89
imp 12677 12695
imp 12696 89
imp 12697 89
imp 272 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12674 2580
all 12707
all 12708
= 2415 12681
imp 12710 89
all 12711
imp 12712 89
+ 12686 2413
= 17 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12713 12719
imp 12720 89
imp 12721 89
imp 12709 12722
imp 12723 89
imp 12724 89
imp 272 12725
imp 12726 89
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
imp 2761 12733
imp 12706 12734
all 12735
all 12736
imp 12669 12737
imp 2793 12738
all 12739
+ 2358 51
= 184 12741
imp 12742 89
all 12743
imp 12744 89
imp 12745 2377
all 12746
all 12747
+ 2381 51
s 12749
* 12750 5
s 12751
= 676 12752
imp 12753 89
all 12754
imp 12755 89
* 1 12752
+ 12757 142
= 17 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
imp 12765 89
imp 12748 12766
imp 12767 89
imp 12768 89
imp 272 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12745 1978
all 12778
all 12779
= 2415 12752
imp 12781 89
all 12782
imp 12783 89
+ 12757 2413
= 17 12785
imp 12786 89
all 12787
imp 12788 89
imp 12789 89
imp 12784 12790
imp 12791 89
imp 12792 89
imp 12780 12793
imp 12794 89
imp 12795 89
imp 272 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 2093 12804
imp 12777 12805
all 12806
all 12807
imp 611 12808
ind 2793
imp 1965 2537
all 12811
all 12812
imp 12813 2040
imp 12814 89
imp 12815 89
imp 272 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 2583 11930
imp 12825 89
imp 12826 89
imp 272 12827
imp 12828 89
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 2761 12835
imp 12824 12836
all 12837
all 12838
+ 70 51
s 163
= 12841 1
+ 51 8325
+ 163 51
= 1 12844
= 12844 1
+ 8325 51
+ 10637 1
= 12848 10650
spec 15 8325 3354
spec 12849 51 12850
= 12844 5401
= 379 9929
spec 66 17 3354
spec 12853 1 12854
refl 12840
law 12856
subst 12852 70 8325 12855 12857
subst 12846 12847 12843 12851 12858
subst 12845 12840 12843 12859 12857
s 8325
+ 10637 51
= 1 12862
= 12862 1
+ 8325 0
s 12865
+ 10637 0
s 12867
= 12868 208
add0 8325
law 12870
refl 12866
law 12872
subst 12869 12865 8325 12871 12873
addS 8325 0
law 12875
subst 12864 12866 12861 12874 12876
refl 12847
law 12878
subst 12863 12847 12861 12877 12879
= 12841 208
refl 524
law 12882
subst 12881 70 8325 12855 12883
subst 12842 12861 12847 12880 12884
subst 12842 12847 12843 12851 12885
subst 12842 12843 12840 12860 12886
imp 7407 2537
all 12888
all 12889
= 676 7428
imp 12891 89
all 12892
imp 12893 89
+ 7433 142
= 17 12895
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 12894 12900
imp 12901 89
imp 12902 89
imp 12890 12903
imp 12904 89
imp 12905 89
imp 272 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
all 12912
imp 12913 89
imp 7407 2580
all 12915
all 12916
= 2415 7428
imp 12918 89
all 12919
imp 12920 89
+ 7433 2413
= 17 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12921 12927
imp 12928 89
imp 12929 89
imp 12917 12930
imp 12931 89
imp 12932 89
imp 272 12933
imp 12934 89
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
all 12939
imp 12940 89
imp 2594 12941
imp 12914 12942
all 12943
all 12944
s 7403
= 184 12946
imp 12947 89
all 12948
imp 12949 89
imp 12950 2537
all 12951
all 12952
s 7426
* 12954 5
s 12955
= 676 12956
imp 12957 89
all 12958
imp 12959 89
* 1 12956
+ 12961 142
= 17 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 12960 12967
imp 12968 89
imp 12969 89
imp 12953 12970
imp 12971 89
imp 12972 89
imp 272 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 11189 2082
imp 12982 89
imp 12983 89
imp 272 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 12950 2580
all 12993
all 12994
= 2415 12956
imp 12996 89
all 12997
imp 12998 89
+ 12961 2413
= 17 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12999 13005
imp 13006 89
imp 13007 89
imp 12995 13008
imp 13009 89
imp 13010 89
imp 272 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 12992 13019
imp 12981 13020
all 13021
all 13022
imp 12945 13023
imp 2955 13024
imp 2954 13025
imp 9007 89
* 3932 837
= 59 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 302
all 13033
imp 13034 322
imp 13034 89
imp 13036 336
imp 13037 89
imp 13035 13038
imp 13039 89
imp 291 13040
imp 10254 13041
all 13042
all 13043
imp 13044 10275
imp 13045 89
imp 13046 89
imp 272 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 10254 1978
all 13056
all 13057
imp 13058 10302
imp 13059 89
imp 13060 89
imp 272 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 2008 13069
imp 13055 13070
all 13071
all 13072
s 10250
= 184 13074
imp 13075 89
all 13076
imp 13077 89
imp 13078 13041
all 13079
all 13080
s 10259
* 13082 5
s 13083
= 676 13084
imp 13085 89
all 13086
imp 13087 89
* 1 13084
+ 13089 142
= 17 13090
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 13088 13095
imp 13096 89
imp 13097 89
imp 13081 13098
imp 13099 89
imp 13100 89
imp 272 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 13078 1978
all 13110
all 13111
= 2415 13084
imp 13113 89
all 13114
imp 13115 89
+ 13089 2413
= 17 13117
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 13116 13122
imp 13123 89
imp 13124 89
imp 13112 13125
imp 13126 89
imp 13127 89
imp 272 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 2093 13136
imp 13109 13137
all 13138
all 13139
imp 13073 13140
imp 13027 13141
imp 6331 13142
all 13143
spec 2515 17 3354
spec 13144 5 13145
spec 13026 1 13146
mp 2356 13147 3354
mp 2357 13148 3354
mp 2443 13149 3354
subst 12839 524 12840 12887 13150
intro 13151
mp 12809 12810 13152
s 12117
s 208
+ 163 13155
+ 161 6
s 13157
= 13158 1
+ 51 10650
+ 51 13160
+ 161 305
= 1 13162
= 13162 1
+ 10637 6622
+ 51 6624
+ 2265 13166
= 13167 1
+ 10637 257
+ 51 13169
+ 2265 6624
+ 51 13171
= 13172 257
= 13171 1
+ 51 12848
+ 2265 5
+ 51 13176
= 13177 257
+ 2265 1
+ 1 2265
= 13179 13180
spec 15 10637 3354
spec 13181 1 13182
refl 13175
law 13184
subst 13178 12848 10650 13183 13185
+ 2265 257
+ 51 13179
= 13187 13188
+ 2911 8
+ 2911 1
+ 5 13191
= 13190 13192
all 13193
spec 34 10637 3354
spec 13194 51 13195
spec 13189 1 13196
subst 13174 13175 13160 13186 13197
refl 13170
law 13199
subst 13173 13169 13160 13198 13200
spec 13189 257 13196
subst 13168 13170 13161 13201 13202
+ 10637 13155
+ 2265 305
= 13205 13179
= 305 1
+ 257 51
+ 6624 51
= 13209 1
+ 51 5401
+ 51 6419
= 13212 257
refl 13211
law 13214
subst 13213 5401 257 6418 13215
spec 6628 1 6629
spec 6627 51 13217
subst 13210 13211 6622 13216 13218
s 257
= 1 13209
+ 257 0
s 13222
+ 6624 0
s 13224
= 13225 208
add0 257
law 13227
refl 13223
law 13229
subst 13226 13222 257 13228 13230
addS 257 0
law 13232
subst 13210 13223 13220 13231 13233
refl 13208
law 13235
subst 13221 13208 13220 13234 13236
= 305 208
refl 13155
law 13239
subst 13238 208 257 6437 13240
subst 13207 13220 13208 13237 13241
subst 13207 13208 6622 13219 13242
refl 13204
law 13244
subst 13206 13155 6622 13243 13245
+ 1 305
= 13162 13247
= 1151 7307
spec 66 127 3354
spec 13249 5 13250
refl 13156
law 13252
subst 13248 163 10637 13251 13253
subst 13164 13204 13165 13246 13254
subst 13164 13165 13161 13203 13255
subst 13163 13156 13161 13256 13253
+ 13160 51
+ 5 2265
+ 51 13259
+ 13260 51
= 13261 1
+ 10650 51
+ 51 13263
+ 13259 51
+ 51 13265
= 13266 257
= 13265 1
+ 51 10637
+ 1 13269
spec 11506 10637 11508
+ 1 12862
+ 2265 51
+ 5 13273
= 13274 8
spec 13181 51 13182
refl 13272
law 13277
subst 13275 12862 13269 13276 13278
+ 13259 1
+ 5 13179
= 13280 13281
spec 22 10637 11518
spec 13282 51 13283
subst 13268 13272 13270 13279 13284
subst 13268 13270 13160 13271 13285
refl 13264
law 13287
subst 13267 13263 13160 13286 13288
+ 13260 1
+ 51 13280
= 13290 13291
spec 6628 10650 6629
spec 13292 51 13293
subst 13262 13264 13161 13289 13294
s 13160
= 1 13261
+ 13160 0
s 13298
+ 13260 0
s 13300
= 13301 208
add0 13160
law 13303
refl 13299
law 13305
subst 13302 13298 13160 13304 13306
addS 13160 0
law 13308
subst 13262 13299 13296 13307 13309
refl 13258
law 13311
subst 13297 13258 13296 13310 13312
= 13158 208
= 13157 1
+ 10637 208
+ 2265 6
= 13317 13179
refl 13316
law 13319
subst 13318 208 257 6437 13320
= 13157 12307
refl 12117
law 13323
subst 13322 163 10637 13251 13324
subst 13315 13316 13169 13321 13325
subst 13315 13169 13160 13198 13326
refl 13154
law 13328
subst 13314 12117 13160 13327 13329
subst 13159 13296 13258 13313 13330
subst 13159 13258 13161 13295 13331
subst 13159 13161 13156 13257 13332
+ 8930 183
= 59 13334
imp 13335 89
all 13336
imp 13337 89
imp 13338 301
imp 494 13339
all 13340
+ 8236 424
= 59 13342
imp 13343 89
all 13344
imp 13345 89
imp 13346 301
imp 296 13347
all 13348
+ 12317 2626
= 184 13350
imp 13351 89
all 13352
imp 13353 89
imp 13354 7935
all 13355
all 13356
+ 2358 903
s 13358
* 13359 5
s 13360
= 676 13361
imp 13362 89
all 13363
imp 13364 89
* 1 13361
+ 13366 142
= 17 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
imp 13365 13372
imp 13373 89
imp 13374 89
imp 13357 13375
imp 13376 89
imp 13377 89
imp 272 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
all 13384
imp 13385 89
imp 13354 3588
all 13387
all 13388
= 2415 13361
imp 13390 89
all 13391
imp 13392 89
+ 13366 2413
= 17 13394
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 13393 13399
imp 13400 89
imp 13401 89
imp 13389 13402
imp 13403 89
imp 13404 89
imp 272 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 3616 13413
imp 13386 13414
all 13415
all 13416
s 13350
= 184 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 7935
all 13423
all 13424
s 13359
* 13426 5
s 13427
= 676 13428
imp 13429 89
all 13430
imp 13431 89
* 1 13428
+ 13433 142
= 17 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 13432 13439
imp 13440 89
imp 13441 89
imp 13425 13442
imp 13443 89
imp 13444 89
imp 272 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
imp 13422 3588
all 13454
all 13455
= 2415 13428
imp 13457 89
all 13458
imp 13459 89
+ 13433 2413
= 17 13461
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
imp 13460 13466
imp 13467 89
imp 13468 89
imp 13456 13469
imp 13470 89
imp 13471 89
imp 272 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
all 13478
imp 13479 89
imp 3616 13480
imp 13453 13481
all 13482
all 13483
imp 13417 13484
imp 13349 13485
imp 2522 8030
all 13487
all 13488
imp 13489 2556
imp 13490 89
imp 13491 89
imp 272 13492
imp 13493 89
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
imp 2522 3945
all 13501
all 13502
imp 13503 2610
imp 13504 89
imp 13505 89
imp 272 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 4496 13514
imp 13500 13515
all 13516
all 13517
imp 2630 8030
all 13519
all 13520
imp 13521 2650
imp 13522 89
imp 13523 89
imp 272 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 12498 2677
imp 13533 89
imp 13534 89
imp 272 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 4496 13543
imp 13532 13544
all 13545
all 13546
imp 13518 13547
imp 1924 13548
all 13549
imp 2522 12569
all 13551
all 13552
imp 13553 2556
imp 13554 89
imp 13555 89
imp 272 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 2622
all 13565
all 13566
imp 2630 12569
all 13568
all 13569
imp 13570 2650
imp 13571 89
imp 13572 89
imp 272 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13581 2689
all 13582
all 13583
imp 13567 13584
imp 877 13585
all 13586
all 13587
spec 2697 127 3354
spec 13588 17 13589
spec 13550 12117 13590
spec 13486 6 13591
= 1238 13334
imp 13593 89
all 13594
imp 13595 89
+ 307 1
= 13597 183
imp 13598 89
all 13599
imp 13600 89
spec 196 6 3354
= 4037 183
imp 13603 89
all 13604
imp 13605 89
= 13597 490
imp 13607 89
all 13608
imp 13609 89
= 945 292
imp 13611 89
all 13612
imp 13613 89
= 945 5
imp 13615 89
all 13616
imp 13617 89
imp 5147 13618
imp 13614 13619
+ 911 1
= 13621 17
imp 13622 89
all 13623
imp 13624 89
= 13621 5
imp 13626 89
all 13627
imp 13628 89
imp 123 13629
imp 13625 13630
all 13631
spec 140 305 3354
spec 13632 142 13633
spec 13620 6 13634
mp 13610 13635 3354
= 6 0
imp 13637 89
= 1238 183
imp 13639 89
all 13640
imp 13641 89
= 1395 5
imp 13643 89
all 13644
imp 13645 89
imp 207 5147
imp 13646 13647
spec 1232 142 3354
spec 13648 6 13649
= 1238 8930
imp 13651 89
all 13652
imp 13653 89
= 1395 8236
imp 13655 89
all 13656
imp 13657 89
+ 8236 5
= 1395 13659
imp 13660 89
all 13661
imp 13662 89
imp 13663 13646
imp 13658 13664
= 7885 18
imp 13666 89
all 13667
imp 13668 89
imp 13669 8777
imp 9854 13670
all 13671
spec 1126 142 3354
spec 13672 161 13673
spec 13665 6 13674
= 161 161
spec 13652 17 3354
refl 161
law 13678
mp 13676 13677 13679
intro 13680
mp 13654 13675 13681
mp 13596 13682 3354
mp 13642 13650 13683
nz 5
law 13685
mp 13638 13684 13686
mp 13606 13636 13687
mp 13601 13602 13688
intro 13689
mp 6328 3354 3354
intro 13691
intro 13692
mp 6330 3354 13693
intro 13694
dne 13695
spec 6327 1 13696
mp 494 13697 3354
mp 1538 13698 3354
subst 13346 1 142 13699 3354
mp 13596 13690 13700
intro 13701
dne 13702
intro 13703
intro 13704
gen 13705
mp 13341 13592 13706
= 7 305
imp 13708 89
all 13709
imp 13710 89
= 184 307
imp 13712 89
all 13713
imp 13714 89
= 13597 5
imp 13716 89
all 13717
imp 13718 89
imp 13719 201
imp 13715 13720
spec 5178 13155 5179
spec 13721 127 13722
spec 189 208 5214
mp 117 13724 5155
mp 13711 13723 13725
mp 12669 13726 3354
mp 1000 3354 13727
mp 2792 13707 13728
subst 12116 13154 13156 13333 13729
intro 13730
intro 13731
gen 13732
mp 12740 13153 13733
intro 13734
intro 13735
intro 13736
gen 13737
gen 13738
gen 13739
mp 2800 12665 13740
intro 13741
imp 4055 7935
all 13743
all 13744
imp 13745 4457
imp 13746 89
imp 13747 89
imp 272 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 797 8030
all 13759
all 13760
imp 13761 888
imp 13762 89
imp 13763 89
imp 272 13764
imp 13765 89
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
spec 978 7516 3354
spec 13775 127 13776
= 5204 9584
imp 13778 89
all 13779
imp 13780 89
+ 9589 5041
= 17 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13781 13787
imp 13788 89
imp 13789 89
imp 9581 13790
imp 13791 89
imp 13792 89
imp 272 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
= 10072 4061
imp 13802 89
all 13803
imp 13804 89
+ 4066 5257
= 17 13806
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 13805 13811
imp 13812 89
imp 13813 89
imp 4058 13814
imp 13815 89
imp 13816 89
imp 272 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
s 2363
= 184 13826
imp 13827 89
all 13828
imp 13829 89
imp 13830 3945
all 13831
all 13832
s 2626
* 13834 5
s 13835
= 779 13836
imp 13837 89
all 13838
imp 13839 89
* 1 13836
+ 13841 127
= 17 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
imp 13849 89
imp 13833 13850
imp 13851 89
imp 13852 89
imp 272 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
= 10138 42
imp 9372 9610
all 13863
imp 13864 89
= 17 208
imp 13864 13866
imp 13865 1193
imp 13868 89
imp 13867 13869
imp 9578 7935
all 13871
all 13872
= 4059 9584
imp 13874 89
all 13875
imp 13876 89
+ 9589 490
= 17 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13877 13883
imp 13884 89
imp 13885 89
imp 13873 13886
imp 13887 89
imp 13888 89
imp 272 13889
imp 13890 89
imp 13891 89
all 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 4090 8030
all 13898
all 13899
imp 13900 9031
imp 13901 89
imp 13902 89
imp 272 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13830 8030
all 13912
all 13913
imp 13914 13850
imp 13915 89
imp 13916 89
imp 272 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 1922 301
imp 2979 13926
all 13927
imp 13928 2094
imp 13928 89
imp 13930 1068
imp 13931 89
imp 13929 13932
imp 13933 89
imp 13925 13934
imp 13911 13935
= 59 7800
imp 13937 89
all 13938
imp 13939 89
imp 13940 302
all 13941
imp 13942 322
imp 13942 89
imp 13944 336
imp 13945 89
imp 13943 13946
imp 13947 89
imp 291 13948
imp 7207 13949
all 13950
all 13951
imp 13952 7227
imp 13953 89
imp 13954 89
imp 272 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
all 13961
imp 13962 89
s 2523
= 184 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 13949
all 13969
all 13970
s 7211
* 13972 5
s 13973
= 779 13974
imp 13975 89
all 13976
imp 13977 89
* 1 13974
+ 13979 127
= 17 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13978 13985
imp 13986 89
imp 13987 89
imp 13971 13988
imp 13989 89
imp 13990 89
imp 272 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 875 301
imp 2368 14000
all 14001
imp 14002 2094
imp 14002 89
imp 14004 1068
imp 14005 89
imp 14003 14006
imp 14007 89
imp 13999 14008
imp 13963 14009
all 14010
* 4190 4126
= 59 14012
imp 14013 89
all 14014
imp 14015 89
imp 14016 302
all 14017
imp 14018 322
imp 14018 89
imp 14020 336
imp 14021 89
imp 14019 14022
imp 14023 89
imp 291 14024
imp 1965 14025
all 14026
all 14027
imp 14028 2040
imp 14029 89
imp 14030 89
imp 272 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 2062 14025
all 14040
all 14041
imp 14042 2082
imp 14043 89
imp 14044 89
imp 272 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 2528 2009
all 14054
imp 14055 2094
imp 14055 89
imp 14057 1068
imp 14058 89
imp 14056 14059
imp 14060 89
imp 14053 14061
imp 14039 14062
all 14063
all 14064
spec 2104 2992 3354
spec 14065 142 14066
spec 14011 1 14067
spec 13936 17 14068
mp 13756 14069 3354
mp 13897 14070 3354
mp 13868 3354 3354
intro 14072
intro 14073
mp 13870 14071 14074
intro 14075
dne 14076
= 1395 7466
imp 14078 89
all 14079
imp 14080 89
= 7885 2970
imp 14082 89
all 14083
imp 14084 89
imp 2979 2106
all 14086
imp 14087 9823
imp 14085 14088
= 7913 17
imp 14090 89
all 14091
imp 14092 89
imp 1969 2106
all 14094
imp 2108 14095
imp 14093 14096
all 14097
spec 2114 490 3354
spec 14098 2992 14099
spec 14089 142 14100
= 8206 2992
spec 14079 292 3354
= 1 7466
refl 2992
law 14105
subst 14104 2992 8206 8220 14106
mp 14102 14103 14107
intro 14108
mp 14081 14101 14109
mp 13864 14110 3354
mp 9612 3354 14111
intro 14112
mp 13865 14077 14113
subst 1028 17 1 14114 12015
refl 13
law 14116
subst 13862 1 17 14115 14117
imp 875 13926
all 14119
imp 14120 89
imp 14121 13861
imp 4120 14122
imp 907 4004
all 14124
all 14125
imp 14126 927
imp 14127 89
imp 14128 89
imp 272 14129
imp 14130 89
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
all 14135
imp 14136 89
imp 1973 14137
imp 4189 14138
all 14139
spec 942 490 3354
spec 14140 142 14141
spec 14123 13 14142
mp 13825 14143 3354
mp 9614 14144 3354
subst 13861 13 18 14118 14145
mp 13801 3354 14146
intro 14147
s 13
s 10138
= 14150 42
mp 13867 3354 3354
intro 14152
intro 14153
mp 13870 14071 14154
intro 14155
dne 14156
imp 11254 9614
imp 14158 89
imp 13864 14159
imp 14159 13864
imp 14161 89
imp 14160 14162
imp 9823 89
imp 14095 14164
imp 14165 89
imp 14087 14166
imp 14166 14087
imp 14168 89
imp 14167 14169
imp 14170 89
* 2363 127
= 59 14172
imp 14173 89
all 14174
imp 14175 89
imp 14176 2106
all 14177
imp 2571 2106
all 14179
imp 14180 2336
imp 14181 89
imp 14178 14182
imp 14182 14178
imp 14184 89
imp 14183 14185
imp 14186 89
all 14187
spec 2345 292 3354
spec 14188 490 14189
spec 14171 142 14190
mp 14161 3354 3354
intro 14192
intro 14193
mp 14163 14191 14194
intro 14195
dne 14196
mp 11254 3354 3354
mp 9612 14198 3354
intro 14199
mp 14159 14197 14200
mp 13864 14157 14201
subst 1028 17 208 14202 12015
= 14150 1
+ 208 5
+ 6 17
= 1 14206
= 14206 1
+ 257 5
spec 6627 5 13217
= 14206 42
refl 14205
law 14212
subst 14211 208 257 6437 14213
subst 14208 14209 12240 14210 14214
subst 14207 14205 12240 14215 14213
+ 13 51
+ 10138 51
= 14218 1
+ 1 6624
spec 11506 5 11508
+ 1 6419
+ 5 4994
= 14223 8
refl 14222
law 14225
subst 14224 6419 6624 9964 14226
+ 10138 1
= 14228 31
spec 22 5 11518
spec 14229 51 14230
subst 14219 14222 14220 14227 14231
subst 14219 14220 12240 14221 14232
= 1 14218
+ 13 0
s 14235
+ 10138 0
s 14237
= 14238 208
add0 13
law 14240
refl 14236
law 14242
subst 14239 14235 13 14241 14243
addS 13 0
law 14245
subst 14219 14236 14149 14244 14246
refl 14217
law 14248
subst 14234 14217 14149 14247 14249
subst 14204 14217 12240 14233 14250
subst 14204 12240 14205 14216 14251
subst 14151 208 17 14203 14252
= 945 13836
imp 14254 89
all 14255
imp 14256 89
+ 13841 424
= 17 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14257 14263
imp 14264 89
imp 14265 89
imp 13833 14266
imp 14267 89
imp 14268 89
imp 272 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
imp 14120 14277
imp 4120 14278
imp 14126 958
imp 14280 89
imp 14281 89
imp 272 14282
imp 14283 89
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
imp 1971 14290
imp 4189 14291
all 14292
spec 973 490 3354
spec 14293 142 14294
spec 14279 13 14295
mp 13825 14296 3354
mp 9612 14297 3354
subst 13861 14149 18 14253 14298
mp 13801 3354 14299
intro 14300
mp 9614 14148 14301
intro 14302
dne 14303
intro 14304
imp 11227 4457
imp 14306 89
imp 14307 89
imp 272 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
all 14314
imp 14315 89
= 2415 4095
imp 14317 89
all 14318
imp 14319 89
+ 4100 2413
= 17 14321
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 14320 14326
imp 14327 89
imp 14328 89
imp 4093 14329
imp 14330 89
imp 14331 89
imp 272 14332
imp 14333 89
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
imp 14316 14340
imp 13911 14341
imp 4090 4004
all 14343
all 14344
imp 14345 4109
imp 14346 89
imp 14347 89
imp 272 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 7207 4004
all 14357
all 14358
= 2415 7213
imp 14360 89
all 14361
imp 14362 89
+ 7218 2413
= 17 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14363 14369
imp 14370 89
imp 14371 89
imp 14359 14372
imp 14373 89
imp 14374 89
imp 272 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14356 14383
imp 13963 14384
all 14385
spec 14386 1 3354
spec 14342 5 14387
mp 13756 14388 3354
mp 3602 14389 3354
mp 13825 14305 14390
mp 13801 3354 14391
intro 14392
gen 14393
mp 13758 13777 14394
intro 14395
dne 14396
intro 14397
intro 14398
gen 14399
gen 14400
intro 14401
intro 14402
gen 14403
gen 14404
gen 14405
gen 14406
mp 2698 13742 14407
intro 14408
= 779 12396
imp 14410 89
all 14411
imp 14412 89
+ 12401 127
= 17 14414
imp 14415 89
all 14416
imp 14417 89
imp 14418 89
imp 14413 14419
imp 14420 89
imp 14421 89
imp 12393 14422
imp 14423 89
imp 14424 89
imp 272 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 14430 89
all 14431
imp 14432 89
imp 14433 89
all 14434
imp 8757 89
all 14436
imp 14437 89
spec 978 1177 3354
spec 14438 161 14439
s 2699
= 184 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 2580
all 14446
all 14447
s 12394
* 14449 5
s 14450
= 5204 14451
imp 14452 89
all 14453
imp 14454 89
* 1 14451
+ 14456 5041
= 17 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14455 14462
imp 14463 89
imp 14464 89
imp 14448 14465
imp 14466 89
imp 14467 89
imp 272 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 4468 89
all 14477
spec 4599 127 4600
s 12317
= 184 14480
imp 14481 89
all 14482
imp 14483 89
imp 14484 3588
all 14485
all 14486
+ 292 490
s 14488
+ 14489 1
s 2444
* 14491 5
s 14492
= 14490 14493
imp 14494 89
all 14495
imp 14496 89
* 1 14493
+ 14498 14488
= 17 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 14497 14504
imp 14505 89
imp 14506 89
imp 14487 14507
imp 14508 89
imp 14509 89
imp 272 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
= 184 12317
imp 14519 89
all 14520
imp 14521 89
imp 14522 3588
all 14523
all 14524
* 2444 5
s 14526
= 2415 14527
imp 14528 89
all 14529
imp 14530 89
* 1 14527
+ 14532 2413
= 17 14533
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 14531 14538
imp 14539 89
imp 14540 89
imp 14525 14541
imp 14542 89
imp 14543 89
imp 272 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
* 3932 2363
s 14553
= 184 14554
imp 14555 89
all 14556
imp 14557 89
imp 14558 3945
all 14559
all 14560
s 14441
* 14562 5
s 14563
= 779 14564
imp 14565 89
all 14566
imp 14567 89
* 1 14564
+ 14569 127
= 17 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14568 14575
imp 14576 89
imp 14577 89
imp 14561 14578
imp 14579 89
imp 14580 89
imp 272 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
= 18 4995
= 59 2708
imp 14591 89
all 14592
imp 14593 89
imp 14594 301
imp 9372 14595
all 14596
imp 14597 89
= 127 6
imp 14597 14599
imp 14598 1192
imp 14601 89
imp 14600 14602
imp 14484 7935
all 14604
all 14605
= 7127 14493
imp 14607 89
all 14608
imp 14609 89
+ 14498 292
= 17 14611
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
imp 14610 14616
imp 14617 89
imp 14618 89
imp 14606 14619
imp 14620 89
imp 14621 89
imp 272 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14522 7935
all 14631
all 14632
= 676 14527
imp 14634 89
all 14635
imp 14636 89
+ 14532 142
= 17 14638
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 14637 14643
imp 14644 89
imp 14645 89
imp 14633 14646
imp 14647 89
imp 14648 89
imp 272 14649
imp 14650 89
imp 14651 89
all 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
= 184 14553
imp 14658 89
all 14659
imp 14660 89
imp 14661 8030
all 14662
all 14663
* 14441 5
s 14665
= 4059 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 490
= 17 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
imp 14679 89
imp 14664 14680
imp 14681 89
imp 14682 89
imp 272 14683
imp 14684 89
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14558 8030
all 14692
all 14693
imp 14694 14578
imp 14695 89
imp 14696 89
imp 272 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
= 59 2358
imp 14706 89
all 14707
imp 14708 89
imp 14709 301
imp 2979 14710
all 14711
imp 14712 9932
imp 14712 89
imp 14714 1047
imp 14715 89
imp 14713 14716
imp 14717 89
imp 14705 14718
imp 14691 14719
* 3991 2523
= 184 14721
imp 14722 89
all 14723
imp 14724 89
imp 14725 13949
all 14726
all 14727
* 14480 5
s 14729
= 676 14730
imp 14731 89
all 14732
imp 14733 89
* 1 14730
+ 14735 142
= 17 14736
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 14734 14741
imp 14742 89
imp 14743 89
imp 14728 14744
imp 14745 89
imp 14746 89
imp 272 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
all 14753
imp 14754 89
s 14721
= 184 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 13949
all 14761
all 14762
s 14480
* 14764 5
s 14765
= 779 14766
imp 14767 89
all 14768
imp 14769 89
* 1 14766
+ 14771 127
= 17 14772
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14770 14777
imp 14778 89
imp 14779 89
imp 14763 14780
imp 14781 89
imp 14782 89
imp 272 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 6341 301
imp 2368 14792
all 14793
imp 14794 2094
imp 14794 89
imp 14796 1068
imp 14797 89
imp 14795 14798
imp 14799 89
imp 14791 14800
imp 14755 14801
all 14802
spec 14065 8236 14066
spec 14803 5 14804
spec 14720 127 14805
mp 14657 14806 3354
mp 14630 14807 3354
mp 14601 3354 3354
intro 14809
intro 14810
mp 14603 14808 14811
intro 14812
dne 14813
= 7885 2381
imp 14815 89
all 14816
imp 14817 89
= 292 51
= 51 292
spec 3777 292 3778
mp 7894 3354 3354
intro 14822
intro 14823
mp 7900 3354 14824
intro 14825
dne 14826
mp 7894 14821 14827
subst 7895 292 51 3354 8175
mp 14820 14828 14829
intro 14830
= 7885 636
imp 14832 89
all 14833
imp 14834 89
imp 875 14595
= 7885 7466
imp 14837 89
all 14838
imp 14839 89
= 7913 2970
imp 14841 89
all 14842
imp 14843 89
imp 14087 14095
imp 14844 14845
= 8008 17
imp 14847 89
all 14848
imp 14849 89
imp 2108 14180
imp 14850 14851
all 14852
spec 2114 292 3354
spec 14853 2992 14854
spec 14846 8236 14855
= 2992 2992
spec 14838 490 3354
mp 14857 14858 14106
intro 14859
mp 14840 14856 14860
mp 14597 14861 3354
spec 14836 292 14862
spec 92 292 3354
mp 14835 14863 14864
mp 14818 14865 3354
mp 14819 14831 14866
intro 14867
= 8236 8236
spec 14816 142 3354
refl 8236
law 14871
mp 14869 14870 14872
intro 14873
mp 14818 14868 14874
intro 14875
mp 14598 14814 14876
subst 2948 127 5 14877 12123
= 18 25
imp 9612 13866
imp 9614 1193
imp 14881 89
imp 14880 14882
imp 9581 13886
imp 14884 89
imp 14885 89
imp 272 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 4093 9031
imp 14895 89
imp 14896 89
imp 272 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 14120 2094
imp 14121 1068
imp 14907 89
imp 14906 14908
imp 14909 89
imp 13861 14910
imp 14905 14911
imp 14359 7227
imp 14913 89
imp 14914 89
imp 272 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 13968 4004
all 14924
all 14925
imp 14926 13988
imp 14927 89
imp 14928 89
imp 272 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 1969 14000
all 14938
imp 14939 2094
imp 14939 89
imp 14941 1068
imp 14942 89
imp 14940 14943
imp 14944 89
imp 14937 14945
imp 14923 14946
all 14947
spec 4890 142 4891
spec 14948 1 14949
spec 14912 17 14950
mp 4468 14951 3354
mp 14894 14952 3354
mp 14881 3354 3354
intro 14954
intro 14955
mp 14883 14953 14956
intro 14957
dne 14958
mp 9614 14959 3354
subst 1028 17 1 14960 12015
subst 14879 1 17 14961 11989
subst 14590 5 127 14878 14962
imp 1922 14595
all 14964
imp 14965 89
imp 14661 3945
all 14967
all 14968
= 779 14666
imp 14970 89
all 14971
imp 14972 89
+ 14671 127
= 17 14974
imp 14975 89
all 14976
imp 14977 89
imp 14978 89
imp 14973 14979
imp 14980 89
imp 14981 89
imp 14969 14982
imp 14983 89
imp 14984 89
imp 272 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
imp 14990 89
all 14991
imp 14992 89
imp 875 14710
all 14994
imp 14995 89
imp 14996 14589
imp 14993 14997
spec 14140 8236 14141
spec 14998 8 14999
mp 14552 15000 3354
imp 296 13926
all 15002
imp 409 13926
all 15004
imp 9725 15005
spec 2119 142 3354
spec 15006 490 15007
imp 14594 13926
all 15009
= 1238 2381
imp 15011 89
all 15012
imp 15013 89
= 1395 2708
imp 15015 89
all 15016
imp 15017 89
imp 14709 2106
all 15019
imp 15020 9725
imp 15018 15021
spec 9857 8236 9858
spec 15022 490 15023
= 8224 8236
spec 15012 292 3354
= 1 2381
subst 15027 8236 8224 8241 14872
mp 15025 15026 15028
intro 15029
mp 15014 15024 15030
imp 409 14000
all 15032
imp 9823 15033
spec 2119 490 3354
spec 15034 8236 15035
mp 14965 15036 3354
mp 15010 15031 15037
mp 15003 15008 15038
mp 9612 3354 15039
intro 15040
mp 14966 15001 15041
subst 14589 8 1269 14963 15042
mp 14518 3354 15043
intro 15044
s 18
= 15046 4995
= 15046 25
mp 14880 3354 3354
intro 15049
intro 15050
mp 14883 14953 15051
intro 15052
dne 15053
mp 9612 15054 3354
subst 1028 17 208 15055 12015
= 15046 1
+ 5 208
+ 17 6
= 1 15059
= 15059 1
= 15059 25
refl 15058
law 15063
subst 15062 208 257 6437 15064
subst 15061 11505 12240 12285 15065
subst 15060 15058 12240 15066 15064
= 15046 208
refl 9
law 15069
subst 15068 8 13 12277 15070
subst 15057 14149 14217 14250 15071
subst 15057 14217 12240 14233 15072
subst 15057 12240 15058 15067 15073
subst 15048 208 17 15056 15074
subst 15047 5 127 14878 15075
= 945 14564
imp 15077 89
all 15078
imp 15079 89
+ 14569 424
= 17 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15080 15086
imp 15087 89
imp 15088 89
imp 14561 15089
imp 15090 89
imp 15091 89
imp 272 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
imp 14995 15100
imp 14993 15101
spec 14293 8236 14294
spec 15102 8 15103
mp 14552 15104 3354
imp 409 14710
all 15106
imp 15020 15107
spec 2119 8236 3354
spec 15108 490 15109
imp 15003 89
imp 14120 15111
imp 15112 89
imp 15010 15113
imp 15113 15010
imp 15115 89
imp 15114 15116
imp 9725 89
imp 14095 15118
imp 15119 89
imp 15020 15120
imp 15120 15020
imp 15122 89
imp 15121 15123
imp 15124 89
spec 14188 142 14189
spec 15125 490 15126
mp 15115 3354 3354
intro 15128
intro 15129
mp 15117 15127 15130
intro 15131
dne 15132
= 7913 636
imp 15134 89
all 15135
imp 15136 89
mp 7909 3354 3354
intro 15138
intro 15139
mp 7911 3354 15140
intro 15141
dne 15142
spec 7908 1 15143
mp 875 15144 3354
mp 1538 15145 3354
subst 875 1 636 15146 3354
mp 15137 3354 15147
intro 15148
dne 15149
intro 15150
intro 15151
gen 15152
mp 14120 3354 15153
spec 15034 142 15035
mp 9612 15155 3354
mp 15003 15154 15156
intro 15157
mp 15113 15133 15158
mp 15010 15110 15159
mp 14965 15105 15160
subst 14589 9 1269 15076 15161
mp 14518 3354 15162
intro 15163
mp 9614 15045 15164
intro 15165
dne 15166
intro 15167
= 2864 14666
imp 15169 89
all 15170
imp 15171 89
+ 14671 2862
= 17 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 15172 15178
imp 15179 89
imp 15180 89
imp 14969 15181
imp 15182 89
imp 15183 89
imp 272 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
imp 4120 15192
imp 14691 15193
= 779 7213
imp 15195 89
all 15196
imp 15197 89
+ 7218 127
= 17 15199
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15198 15204
imp 15205 89
imp 15206 89
imp 14359 15207
imp 15208 89
imp 15209 89
imp 272 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
imp 14725 4004
all 15219
all 15220
= 2415 14730
imp 15222 89
all 15223
imp 15224 89
+ 14735 2413
= 17 15226
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 15225 15231
imp 15232 89
imp 15233 89
imp 15221 15234
imp 15235 89
imp 15236 89
imp 272 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 15242 89
all 15243
imp 15244 89
imp 15218 15245
imp 14755 15246
all 15247
spec 15248 5 3354
spec 15194 1 15249
mp 14657 15250 3354
mp 4468 15251 3354
mp 14552 15168 15252
mp 14518 3354 15253
intro 15254
gen 15255
mp 14478 14479 15256
intro 15257
dne 15258
mp 14476 3354 15259
intro 15260
gen 15261
mp 14435 14440 15262
intro 15263
dne 15264
intro 15265
intro 15266
gen 15267
gen 15268
intro 15269
intro 15270
intro 15271
gen 15272
gen 15273
gen 15274
mp 2516 14409 15275
intro 15276
= 379 474
imp 15278 89
all 15279
imp 15280 89
= 1151 1177
imp 15282 89
all 15283
imp 15284 89
= 59 7516
imp 15286 89
all 15287
imp 15288 89
imp 15289 2106
all 15290
imp 494 2106
all 15292
imp 15291 15293
imp 15285 15294
imp 2108 9721
imp 9007 15296
all 15297
spec 2114 17 3354
spec 15298 69 15299
spec 15295 1 15300
= 69 69
spec 15279 5 3354
refl 69
law 15304
mp 15302 15303 15305
intro 15306
mp 15281 15301 15307
mp 2335 15308 3354
mp 2110 3354 15309
= 70 474
imp 15311 89
all 15312
imp 15313 89
= 379 1177
imp 15315 89
all 15316
imp 15317 89
imp 15291 2110
imp 15318 15319
imp 2108 15293
imp 8332 15321
all 15322
spec 2114 5 3354
spec 15323 69 15324
spec 15320 1 15325
= 7719 69
spec 15312 17 3354
= 1 474
spec 12853 5 12854
subst 15329 69 7719 15330 15305
mp 15327 15328 15331
intro 15332
mp 15314 15326 15333
mp 2335 15334 3354
mp 2108 15310 15335
intro 15336
intro 15337
mp 2339 3354 15338
imp 2333 300
imp 300 2333
imp 15341 89
imp 15340 15342
imp 409 9564
all 15344
imp 409 9610
all 15346
imp 15289 615
imp 615 15289
imp 15349 89
imp 15348 15350
imp 15351 89
imp 15347 15352
* 292 17
= 59 15354
imp 15355 89
all 15356
imp 15357 89
imp 15358 409
imp 409 15358
imp 15360 89
imp 15359 15361
imp 15362 89
imp 15005 15363
all 15364
spec 2328 127 3354
spec 15365 17 15366
spec 15353 1 15367
imp 300 9564
all 15369
imp 2110 2108
imp 1452 15371
spec 2114 1 3354
spec 2113 5 15373
spec 15372 127 15374
mp 409 15375 3354
imp 9721 15347
spec 2119 127 3354
spec 15377 5 15378
mp 2518 15379 3354
mp 15370 15376 15380
mp 15345 15368 15381
mp 15340 3354 3354
intro 15383
intro 15384
mp 15343 15382 15385
intro 15386
dne 15387
mp 2333 15388 3354
mp 300 11689 15389
mp 409 15390 3354
intro 15391
intro 15392
gen 15393
intro 15394
mp 2108 3354 3354
intro 15396
intro 15397
mp 2337 3354 15398
intro 15399
dne 15400
mp 2108 15395 15401
intro 15402
mp 2110 3354 3354
intro 15404
intro 15405
mp 2337 3354 15406
intro 15407
dne 15408
mp 2110 15403 15409
intro 15410
mp 2338 15411 3354
intro 15412
mp 2340 15339 15413
intro 15414
gen 15415
gen 15416
gen 15417
mp 2346 15277 15418
intro 15419
imp 2274 409
imp 409 2274
imp 15422 89
imp 15421 15423
= 59 2908
imp 15425 89
all 15426
imp 15427 89
imp 15428 300
imp 300 15428
imp 15430 89
imp 15429 15431
imp 15432 89
imp 15345 15433
= 59 161
imp 15435 89
all 15436
imp 15437 89
imp 15438 615
imp 615 15438
imp 15440 89
imp 15439 15441
imp 15442 89
imp 2117 15443
all 15444
spec 2317 5 3354
spec 15445 17 15446
spec 15434 1 15447
mp 2320 15448 3354
mp 15421 3354 3354
intro 15450
intro 15451
mp 15424 15449 15452
intro 15453
dne 15454
subst 1145 69 7719 15330 3354
mp 2274 15455 15456
intro 15457
mp 2321 3354 15458
= 70 163
imp 15460 89
all 15461
imp 15462 89
imp 1452 15463
spec 390 1 3354
spec 389 5 15465
spec 15464 17 15466
mp 409 15467 3354
subst 1145 7719 69 15331 15468
intro 15469
mp 2322 15459 15470
intro 15471
intro 15472
gen 15473
gen 15474
gen 15475
mp 2329 15420 15476
intro 15477
* 17 51
spec 53 17 3354
= 59 163
imp 15481 89
all 15482
imp 15483 89
imp 300 2293
imp 409 15485
all 15486
imp 15487 89
imp 2289 15488
imp 15489 89
imp 15490 89
imp 97 15491
imp 15492 89
= 55 127
imp 15494 89
all 15495
imp 15496 89
imp 615 2293
imp 300 15498
all 15499
imp 15500 89
imp 15497 15501
imp 15502 89
imp 15503 89
imp 2289 15504
imp 15505 89
* 142 51
= 59 15507
imp 15508 89
all 15509
imp 15510 89
imp 2333 15511
imp 15438 15512
imp 15506 15513
= 55 142
imp 15515 89
all 15516
imp 15517 89
imp 494 2293
imp 615 15519
all 15520
imp 15521 89
imp 15518 15522
imp 15523 89
imp 15524 89
imp 15497 15525
imp 15526 89
= 59 15479
imp 15528 89
all 15529
imp 15530 89
imp 2269 15531
imp 2274 15532
imp 15527 15533
all 15534
imp 296 615
imp 494 15536
all 15537
imp 15538 89
imp 2246 15539
imp 15540 89
imp 15541 89
imp 2250 15542
imp 15543 89
imp 2264 2274
imp 2269 15545
imp 15544 15546
all 15547
all 15548
spec 2281 1 3354
spec 2280 5 15550
spec 15549 51 15551
spec 15535 17 15552
spec 15514 1 15553
spec 2304 1 3354
spec 2303 5 15555
mp 2117 15556 3354
mp 15493 15554 15557
= 8325 70
spec 15482 17 3354
= 1 163
refl 70
law 15562
subst 15561 70 8325 12855 15563
mp 15559 15560 15564
intro 15565
mp 15484 15558 15566
mp 2309 15567 3354
subst 1145 15479 17 15480 15568
intro 15569
mp 2310 3354 15570
= 70 1149
imp 15572 89
all 15573
imp 15574 89
imp 6143 15575
spec 389 17 15465
spec 15576 5 15577
mp 300 15578 3354
intro 15579
mp 2311 15571 15580
intro 15581
intro 15582
gen 15583
gen 15584
gen 15585
mp 2318 15478 15586
intro 15587
spec 97 5 3354
mp 2289 3354 15589
mp 97 3354 7005
spec 2284 1 3354
spec 2283 51 15592
mp 409 11690 3354
mp 301 15593 15594
intro 15595
intro 15596
gen 15597
mp 2296 15591 15598
intro 15599
mp 2299 15590 15600
intro 15601
intro 15602
gen 15603
gen 15604
mp 2305 15588 15605
intro 15606
subst 1122 5 1 3354 3795
intro 15608
gen 15609
gen 15610
mp 2285 15607 15611
intro 15612
= 59 10412
imp 15614 89
all 15615
imp 15616 89
= 59 2911
imp 15618 89
all 15619
imp 15620 89
* 142 636
= 59 15622
imp 15623 89
all 15624
imp 15625 89
= 59 8224
imp 15627 89
all 15628
imp 15629 89
imp 15630 409
imp 15626 15631
all 15632
imp 15633 89
imp 15621 15634
imp 15635 89
imp 15636 89
imp 15617 15637
imp 15638 89
imp 15639 89
all 15640
= 59 10404
imp 15642 89
all 15643
imp 15644 89
imp 15645 2131
all 15646
imp 15647 89
imp 409 15648
imp 15649 89
imp 15650 89
imp 15626 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
* 5 142
spec 2226 15657 3354
spec 15656 10637 15658
= 70 2908
imp 15660 89
all 15661
imp 15662 89
= 379 2911
imp 15664 89
all 15665
imp 15666 89
= 379 10412
imp 15668 89
all 15669
imp 15670 89
mp 15636 3354 3354
intro 15672
intro 15673
mp 15638 3354 15674
intro 15675
dne 15676
mp 15633 3354 3354
intro 15678
intro 15679
mp 15635 15677 15680
intro 15681
dne 15682
spec 15632 17 15683
= 2260 2260
spec 15669 490 3354
refl 2260
law 15687
mp 15685 15686 15688
intro 15689
mp 15671 15684 15690
= 2265 2265
spec 15665 142 3354
refl 2265
law 15694
mp 15692 15693 15695
intro 15696
mp 15667 15691 15697
= 379 7663
imp 15699 89
all 15700
imp 15701 89
= 70 7663
imp 15703 89
all 15704
imp 15705 89
imp 1122 1847
imp 2156 15707
imp 1145 7565
imp 9007 15709
all 15710
spec 1585 17 3354
spec 15711 5 15712
spec 15708 2908 15713
= 379 8224
imp 15715 89
all 15716
imp 15717 89
= 379 15622
imp 15719 89
all 15720
imp 15721 89
= 59 2900
imp 15723 89
all 15724
imp 15725 89
imp 15726 300
imp 15645 15727
= 70 8224
imp 15729 89
all 15730
imp 15731 89
all 15728
imp 15733 89
imp 15732 15734
= 70 15622
imp 15736 89
all 15737
imp 15738 89
imp 15735 89
imp 15740 89
imp 15739 15741
mp 15740 3354 3354
intro 15743
intro 15744
mp 15742 3354 15745
intro 15746
dne 15747
mp 15733 3354 3354
intro 15749
intro 15750
mp 15735 15748 15751
intro 15752
dne 15753
spec 15728 17 15754
mp 15722 15755 3354
mp 15718 15756 3354
mp 383 15714 15757
= 59 8206
imp 15759 89
all 15760
imp 15761 89
* 11723 1
= 15763 1235
imp 15764 89
all 15765
imp 15766 89
imp 1145 15767
* 15354 1
= 15769 1393
imp 15770 89
all 15771
imp 15772 89
imp 1145 15773
all 15774
spec 2235 127 3354
spec 15775 1 15776
spec 15768 142 15777
imp 1922 296
imp 875 15779
= 1238 292
imp 15781 89
all 15782
imp 15783 89
all 15780
imp 15785 89
imp 15784 15786
= 1238 636
imp 15788 89
all 15789
imp 15790 89
imp 15787 89
imp 15792 89
imp 15791 15793
mp 15792 3354 3354
intro 15795
intro 15796
mp 15794 3354 15797
intro 15798
dne 15799
mp 15785 3354 3354
intro 15801
intro 15802
mp 15787 15800 15803
intro 15804
dne 15805
spec 15780 1 15806
* 1149 1
= 15808 15622
imp 15809 89
all 15810
imp 15811 89
imp 2186 89
imp 1361 89
imp 15767 1145
imp 15814 15815
imp 15773 1145
imp 7526 15817
all 15818
spec 2241 127 3354
spec 15819 1 15820
spec 15816 292 15821
mp 15813 15822 3354
= 1 1149
refl 379
law 15825
subst 15824 379 5 3354 15826
mp 15739 3354 3354
intro 15828
intro 15829
mp 15742 3354 15830
intro 15831
dne 15832
subst 15645 5 379 15827 15833
mp 15812 15823 15834
mp 1922 15807 15835
= 15808 8224
imp 15837 89
all 15838
imp 15839 89
spec 15816 490 15821
mp 15813 15841 3354
mp 15732 3354 3354
intro 15843
intro 15844
mp 15735 15748 15845
intro 15846
dne 15847
subst 15726 5 379 15827 15848
mp 15840 15842 15849
mp 296 15836 15850
mp 494 15778 15851
subst 15762 379 5 3354 15852
mp 15706 15758 15853
mp 15702 3354 15854
intro 15855
gen 15856
mp 1121 15698 15857
intro 15858
dne 15859
mp 15663 3354 15860
intro 15861
gen 15862
mp 15641 15659 15863
intro 15864
dne 15865
mp 2274 3354 15866
intro 15867
= 1 2270
= 9929 0
subst 15870 0 5 7029 9231
refl 7719
law 15872
subst 15869 7719 0 15871 15873
spec 102 1 3354
subst 1145 0 7719 15874 15875
mp 2274 3354 15876
intro 15877
mp 1565 15868 15878
intro 15879
dne 15880
intro 15881
intro 15882
intro 15883
gen 15884
gen 15885
gen 15886
gen 15887
gen 15888
mp 2282 15613 15889
intro 15890
spec 381 1 3354
= 142 208
imp 15893 89
all 15894
spec 213 127 3354
mp 15813 15896 3354
= 163 17
* 163 208
= 15899 235
* 161 208
* 127 208
= 15901 15902
= 161 127
imp 15903 15904
* 8930 208
= 15906 236
= 8930 5
imp 15907 15908
all 15909
spec 244 163 3354
spec 15910 17 15911
spec 15905 1 15912
* 161 1
= 15914 379
* 161 490
= 15916 1
* 1177 5
* 7516 17
= 15919 1
spec 7310 17 7311
subst 15920 161 2265 15921 3354
* 5 2908
= 1 15919
* 2908 5
* 7663 17
= 15926 1
* 127 15657
* 142 2260
= 15929 1
* 10637 142
* 2265 1
* 17 1151
= 15932 15933
* 163 1
* 127 59
= 15935 15936
all 15937
spec 86 5 3354
spec 15938 127 15939
spec 15934 142 15940
* 163 142
= 15916 7309
refl 15942
law 15944
subst 15943 163 10637 13251 15945
= 1 15916
* 142 70
= 15914 15948
spec 8926 5 8927
spec 15949 142 15950
subst 15947 15942 15928 15951 15945
subst 15930 15942 15931 15946 15952
subst 15930 15931 15923 15941 15953
* 127 1149
* 142 11723
= 15956 1151
spec 7310 5 7311
refl 15955
law 15959
subst 15957 1149 15657 15958 15960
spec 8961 5 8962
subst 15927 15955 15928 15961 15962
subst 15927 15928 15923 15954 15963
= 15919 8325
refl 15918
law 15966
subst 15965 1177 2908 8948 15967
subst 15920 15925 15923 15964 15968
subst 15924 15918 15923 15969 15967
subst 15917 15931 15923 15941 15946
subst 15917 15923 15918 15970 15971
subst 15917 15918 2265 15922 15972
subst 15915 142 208 3354 15973
mp 15900 15913 15974
mp 15898 3354 15975
intro 15976
gen 15977
mp 15895 15897 15978
intro 15979
dne 15980
mp 1142 15892 15981
intro 15982
mp 383 3354 15983
intro 15984
gen 15985
mp 2231 3354 15986
intro 15987
dne 15988
intro 15989
intro 15990
gen 15991
gen 15992
gen 15993
mp 2242 15891 15994
intro 15995
* 1177 1
= 15997 161
imp 15998 89
all 15999
imp 16000 89
spec 15999 1 3354
= 15918 1
* 127 70
* 142 163
= 16005 1151
refl 16004
law 16007
subst 16006 70 5 3354 16008
* 1 2270
= 1 16005
= 16005 1
* 127 8325
* 142 10637
= 16014 1
* 1 474
* 5 1177
= 16017 59
spec 13249 17 13250
refl 16016
law 16020
subst 16018 474 2270 16019 16021
* 9929 17
* 15657 1
* 5 1151
= 16024 16025
spec 86 1 3354
spec 85 127 16027
spec 16026 17 16028
* 379 17
* 1149 127
= 16031 9929
spec 13249 1 13250
refl 16030
law 16034
subst 16032 379 9929 16033 16035
= 1 16031
* 142 59
= 15808 16038
spec 8926 1 8927
spec 16039 17 16040
subst 16037 16030 16013 16041 16035
subst 16015 16030 16023 16036 16042
subst 16015 16023 16016 16029 16043
subst 16015 16016 16010 16022 16044
subst 16006 70 8325 12855 16008
subst 16012 16013 16010 16045 16046
subst 16011 16004 16010 16047 16008
* 2270 1
= 15925 1
* 17 9929
= 15928 1
* 8325 127
* 10637 1
* 5 379
= 16054 16055
spec 85 17 16027
spec 16056 127 16057
* 70 127
= 15942 7307
refl 16059
law 16061
subst 16060 70 8325 12855 16062
= 1 15942
all 16039
spec 86 17 3354
spec 16065 1 16066
spec 15937 127 16067
subst 16064 16059 16051 16068 16062
subst 16052 16059 16053 16063 16069
subst 16052 16053 16010 16058 16070
* 17 379
= 15955 379
refl 16072
law 16074
subst 16073 379 9929 16033 16075
* 2908 1
* 127 1151
= 16077 16078
spec 16065 127 16066
spec 16079 1 16080
subst 16050 16072 16051 16076 16081
subst 16050 16051 16010 16071 16082
= 15918 64
refl 2228
law 16085
subst 16084 474 2270 16019 16086
subst 16003 16049 16010 16083 16087
subst 16003 16010 16004 16048 16088
subst 16003 16004 163 16009 16089
mp 2229 16002 16090
intro 16091
mp 16001 3354 16092
intro 16093
gen 16094
mp 1144 3354 16095
intro 16096
dne 16097
intro 16098
gen 16099
gen 16100
gen 16101
mp 2236 15996 16102
intro 16103
= 25 17
imp 16105 89
all 16106
imp 16107 89
= 128 127
imp 16109 89
all 16110
imp 16111 89
imp 494 2131
all 16113
imp 16114 89
imp 409 16115
imp 16116 89
imp 16117 89
imp 615 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 16112 16123
= 25 142
imp 16125 89
all 16126
imp 16127 89
imp 16128 2221
all 16129
spec 2224 5 3354
spec 16130 5 16131
spec 16124 1 16132
spec 107 5 3354
mp 16108 16133 16134
gen 16135
gen 16136
mp 2227 16104 16137
intro 16138
= 25 424
imp 16140 89
all 16141
imp 16142 89
imp 16143 2221
all 16144
all 16145
imp 2224 16146
all 16147
= 25 0
imp 16149 89
all 16150
imp 16151 89
imp 16152 2221
all 16153
all 16154
ind 2224
imp 300 2121
all 16157
imp 16158 89
imp 92 16159
imp 16160 89
imp 16161 89
imp 409 16162
imp 16163 89
spec 2219 1 3354
imp 300 300
imp 409 16166
all 16167
imp 16168 89
imp 3793 16169
imp 16170 89
imp 16171 89
imp 1145 16172
imp 16173 89
spec 1113 5 3354
mp 16152 16175 3354
subst 1047 5 0 16176 3782
spec 2129 1 3354
subst 16174 0 5 16177 16178
mp 16164 16165 16179
intro 16180
intro 16181
gen 16182
gen 16183
mp 16155 16156 16184
imp 994 1068
= 1030 17
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
imp 541 16191
imp 16192 89
imp 611 16193
imp 16194 89
imp 16186 16195
imp 16196 89
imp 16197 89
all 16198
spec 1064 1 3354
spec 1063 5 16200
imp 2212 89
all 16202
imp 16203 89
imp 2179 89
all 16205
= 25 490
imp 16207 89
all 16208
imp 16209 89
imp 16210 2221
= 25 292
imp 16212 89
all 16213
imp 16214 89
imp 16215 2221
all 16216
spec 16217 1 3354
spec 16211 17 16218
= 7 675
imp 16220 89
all 16221
imp 16222 89
spec 393 1 3354
spec 392 127 16224
= 128 675
imp 16226 89
all 16227
imp 16228 89
imp 749 201
imp 2192 16230
spec 5178 17 5179
spec 16231 424 16232
mp 16194 3354 3354
intro 16234
intro 16235
mp 16196 3354 16236
intro 16237
dne 16238
imp 12002 89
= 2 127
imp 16241 89
all 16242
imp 16243 89
spec 5490 17 5491
spec 112 17 3354
mp 16244 16245 16246
subst 206 0 17 3354 5527
mp 994 3354 16248
intro 16249
mp 16240 16247 16250
mp 611 16239 16251
mp 541 3354 3354
intro 16253
intro 16254
mp 16192 16252 16255
intro 16256
dne 16257
mp 541 16233 16258
mp 16229 16259 3354
mp 16223 16225 16260
mp 489 16219 16261
imp 296 2163
all 16263
imp 16264 89
imp 615 16265
imp 16266 89
imp 16267 89
imp 494 16268
imp 16269 89
imp 16270 89
all 16271
imp 16272 89
spec 16271 1 3354
= 17 127
imp 1361 16275
+ 1238 127
= 16277 142
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
imp 1176 16282
imp 16283 89
imp 1367 16284
imp 16285 89
imp 16276 16286
imp 16287 89
imp 296 409
imp 615 16289
all 16290
imp 16291 89
imp 494 16292
imp 16293 89
imp 16294 89
imp 300 16295
imp 16296 89
imp 16297 16270
imp 16288 16298
= 5 142
imp 7525 16300
+ 1395 17
= 16302 490
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 797 16307
imp 16308 89
imp 7532 16309
imp 16310 89
imp 16301 16311
imp 16312 89
imp 1922 409
imp 300 16314
all 16315
imp 16316 89
imp 296 16317
imp 16318 89
imp 16319 89
imp 409 16320
imp 16321 89
imp 1922 16289
all 16323
imp 16324 89
imp 494 16325
imp 16326 89
imp 16327 89
imp 296 16328
imp 16329 89
imp 16322 16330
imp 16313 16331
all 16332
= 292 0
imp 16334 2187
= 257 636
imp 16336 89
all 16337
imp 16338 89
+ 7885 17
= 16340 127
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 1965 16345
imp 16346 89
imp 16339 16347
imp 16348 89
imp 16335 16349
imp 16350 89
imp 875 409
imp 300 16352
all 16353
imp 16354 89
imp 1922 16355
imp 16356 89
imp 16357 89
imp 409 16358
imp 16359 89
imp 875 2140
all 16361
imp 16362 89
imp 300 16363
imp 16364 89
imp 16365 89
imp 1922 16366
imp 16367 89
imp 16360 16368
imp 16351 16369
all 16370
all 16371
spec 2217 127 3354
spec 16372 17 16373
spec 16333 5 16374
spec 16299 1 16375
mp 2204 16376 3354
mp 2179 16377 3354
mp 2212 16274 16378
intro 16379
mp 16273 3354 16380
intro 16381
gen 16382
mp 16206 16262 16383
intro 16384
dne 16385
mp 16204 3354 16386
intro 16387
gen 16388
mp 16199 16201 16389
intro 16390
dne 16391
mp 2221 3354 16392
intro 16393
subst 16174 0 5 7029 16178
mp 16164 16165 16395
intro 16396
mp 2221 3354 16397
intro 16398
mp 1565 16394 16399
intro 16400
dne 16401
intro 16402
gen 16403
gen 16404
intro 16405
gen 16406
mp 16148 16185 16407
mp 2225 16139 16408
intro 16409
imp 494 16289
all 16411
imp 16412 89
imp 494 16413
imp 16414 89
imp 16415 89
imp 615 16416
imp 16417 89
imp 16418 16270
imp 296 2131
all 16420
imp 16421 89
imp 409 16422
imp 16423 89
imp 16424 89
imp 494 16425
imp 16426 89
imp 300 16289
all 16428
imp 16429 89
imp 494 16430
imp 16431 89
imp 16432 89
imp 409 16433
imp 16434 89
imp 16427 16435
all 16436
spec 2151 17 3354
spec 16437 127 16438
spec 16419 1 16439
+ 142 1238
= 1312 16441
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 16447 89
+ 142 1393
+ 490 1395
= 16449 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 16297 16418
imp 16457 16458
+ 490 8293
+ 127 7885
= 16460 16461
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
imp 16467 89
imp 494 16314
all 16469
imp 16470 89
imp 296 16471
imp 16472 89
imp 16473 89
imp 615 16474
imp 16475 89
imp 16476 16322
imp 16468 16477
all 16478
+ 142 8249
+ 127 7913
= 16480 16481
imp 16482 89
all 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 615 16352
all 16489
imp 16490 89
imp 1922 16491
imp 16492 89
imp 16493 89
imp 300 16494
imp 16495 89
imp 16496 16360
imp 16488 16497
all 16498
all 16499
spec 2184 127 3354
spec 16500 5 16501
spec 16479 17 16502
spec 16459 1 16503
imp 1361 1028
= 1381 142
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 1186 16510
imp 16511 89
imp 1367 16512
imp 16513 89
imp 16505 16514
imp 16515 89
+ 17 1393
= 16517 16450
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
imp 16516 16524
imp 995 2948
= 1049 490
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 249 16531
imp 16532 89
imp 366 16533
imp 16534 89
imp 16526 16535
imp 16536 89
+ 292 379
= 1133 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 16537 16545
all 16546
spec 1228 17 3354
spec 16547 127 16548
spec 16525 5 16549
mp 2204 16550 3354
mp 16448 16504 16551
mp 2179 16552 3354
mp 2171 16440 16553
intro 16554
intro 16555
gen 16556
gen 16557
gen 16558
gen 16559
mp 2218 16410 16560
intro 16561
+ 127 69
+ 0 70
= 16563 16564
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
spec 1147 1 3354
spec 1146 5 16572
= 1462 16564
imp 16574 89
all 16575
imp 16576 89
imp 16577 89
all 16578
imp 16579 89
+ 142 70
= 16563 16581
imp 16582 89
all 16583
imp 16584 89
imp 16585 89
all 16586
imp 16587 89
+ 142 163
+ 490 379
= 16589 16590
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
all 16595
imp 16596 89
+ 490 163
= 16598 1334
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
= 16589 1334
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 16605 16612
imp 16597 16613
+ 490 1149
= 16615 1161
imp 16616 89
all 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
= 16615 1152
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
all 16627
imp 16628 89
imp 1159 16629
imp 16622 16630
all 16631
spec 1332 1 3354
spec 1331 5 16633
spec 16632 17 16634
spec 16614 0 16635
= 1133 16590
imp 16637 89
all 16638
imp 16639 89
imp 16640 89
all 16641
imp 16642 89
imp 16605 16643
spec 1171 1 3354
spec 1170 17 16645
spec 16644 5 16646
= 70 490
imp 16648 89
all 16649
imp 16650 89
+ 17 1395
= 1394 16652
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 16605
imp 16651 16660
= 379 292
imp 16662 89
all 16663
imp 16664 89
+ 127 8293
+ 17 7885
= 16666 16667
imp 16668 89
all 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 16674 1159
imp 16665 16675
all 16676
spec 2161 1 3354
spec 2160 127 16678
spec 16677 17 16679
spec 16661 5 16680
mp 2168 3354 3354
intro 16682
intro 16683
mp 2170 3354 16684
intro 16685
dne 16686
mp 615 3354 3354
intro 16688
intro 16689
mp 2167 16687 16690
intro 16691
dne 16692
mp 615 16681 16693
mp 1255 16694 3354
mp 1470 16647 16695
mp 16588 16636 16696
spec 1267 1 3354
spec 1266 17 16698
mp 2170 3354 6463
intro 16700
dne 16701
mp 300 16699 16702
mp 16580 16697 16703
mp 16571 16573 16704
mp 409 3354 16705
mp 615 3354 16693
imp 296 300
imp 494 16708
all 16709
imp 16710 89
imp 16651 16711
imp 16712 89
imp 16713 89
imp 6143 16714
mp 16713 3354 3354
intro 16716
intro 16717
mp 16715 3354 16718
intro 16719
dne 16720
mp 16710 3354 3354
intro 16722
intro 16723
mp 16712 16721 16724
intro 16725
dne 16726
spec 16709 1 16727
+ 490 69
= 16729 16564
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
all 16734
imp 16735 89
spec 1146 127 16572
= 16729 16581
imp 16738 89
all 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
+ 292 163
= 16745 16590
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
= 16745 1334
imp 16753 89
all 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16605 16759
imp 16752 16760
+ 636 1149
= 16762 1161
imp 16763 89
all 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
= 16762 1152
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 1159 16776
imp 16769 16777
all 16778
spec 1331 127 16633
spec 16779 17 16780
spec 16761 0 16781
+ 490 70
= 1462 16783
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
spec 16644 127 16646
= 70 292
imp 16792 89
all 16793
imp 16794 89
= 16460 16667
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
imp 16802 16605
imp 16795 16803
= 379 636
imp 16805 89
all 16806
imp 16807 89
+ 127 8249
+ 17 7913
= 16809 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
imp 16817 1159
imp 16808 16818
all 16819
spec 2160 142 16678
spec 16820 17 16821
spec 16804 127 16822
mp 494 16823 3354
+ 292 8293
= 16825 16667
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
+ 17 8293
+ 292 7885
= 16833 16834
imp 16835 89
all 16836
imp 16837 89
imp 16838 89
all 16839
imp 16840 89
imp 16832 16841
+ 17 8249
= 16843 16481
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
all 16848
imp 16849 89
imp 16817 16850
all 16851
spec 1171 142 3354
spec 16852 127 16853
spec 16842 17 16854
mp 1403 16855 3354
mp 16457 16824 16856
mp 16790 16791 16857
mp 16744 16782 16858
mp 300 16699 3354
mp 16580 16859 16860
mp 16736 16737 16861
mp 615 16728 16862
mp 494 16863 3354
intro 16864
intro 16865
gen 16866
mp 2173 16707 16867
intro 16868
mp 2176 16706 16869
intro 16870
intro 16871
intro 16872
gen 16873
gen 16874
gen 16875
gen 16876
mp 2185 16562 16877
intro 16878
+ 127 1395
= 16449 16880
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
+ 142 7885
= 16460 16888
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
+ 292 8249
+ 490 7913
= 16896 16897
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
* 636 474
+ 490 16905
= 16906 16888
imp 16907 89
all 16908
imp 16909 89
spec 16902 69 3354
* 292 69
+ 142 16912
* 292 70
+ 127 16914
= 16913 16915
spec 16908 70 3354
= 16906 1
* 15354 5
+ 142 16919
* 636 127
* 16921 17
+ 490 16922
= 16923 1
+ 490 15354
= 16925 1
= 16449 1
+ 127 15769
* 16921 5
+ 142 16929
= 16930 1
* 17 292
* 1 16932
+ 16933 127
* 636 163
+ 142 16935
= 1 16936
= 16936 1
+ 127 16933
spec 5233 16933 5234
= 16936 143
= 16935 1
* 292 8325
* 636 10637
= 16944 1
* 1 15354
* 5 16921
= 16947 59
spec 8218 17 8219
refl 16946
law 16950
subst 16948 15354 16932 16949 16951
* 8239 17
* 5 636
* 16954 1
* 5 7885
= 16955 16956
spec 85 292 16027
spec 16957 17 16958
* 1395 17
* 8293 127
= 16961 9929
spec 8218 1 8219
refl 16960
law 16964
subst 16962 1395 8239 16963 16965
= 1 16961
spec 8253 1 8254
spec 8296 17 16968
subst 16967 16960 16943 16969 16965
subst 16945 16960 16953 16966 16970
subst 16945 16953 16946 16959 16971
subst 16945 16946 16933 16952 16972
= 16935 7885
refl 16914
law 16975
subst 16974 70 8325 12855 16976
subst 16942 16943 16933 16973 16977
refl 16915
law 16979
subst 16941 16914 16933 16978 16980
subst 16938 16939 16934 16940 16981
subst 16937 16915 16934 16982 16980
= 16930 143
= 16929 1
* 16932 1
* 7087 5
= 16987 1
* 17 8239
* 127 16954
= 16990 1
* 8325 292
spec 16056 292 16057
* 70 292
* 163 636
= 16995 8217
refl 16994
law 16997
subst 16996 70 8325 12855 16998
= 1 16995
spec 15937 292 16067
subst 17000 16994 16989 17001 16998
subst 16991 16994 16992 16999 17002
subst 16991 16992 16933 16993 17003
* 17 1395
* 127 8293
= 17006 379
refl 17005
law 17008
subst 17007 1395 8239 16963 17009
* 7087 1
* 127 7885
= 17011 17012
spec 16065 292 16066
spec 17013 1 17014
subst 16988 17005 16989 17010 17015
subst 16988 16989 16933 17004 17016
= 16929 64
refl 15769
law 17019
subst 17018 15354 16932 16949 17020
subst 16985 16986 16933 17017 17021
refl 16928
law 17023
subst 16984 15769 16933 17022 17024
subst 16931 16939 16934 16940 17025
subst 16931 16934 16915 16983 17026
+ 142 64
= 16449 17028
= 1 16921
refl 15354
law 17031
subst 17030 15354 490 3354 17032
refl 1248
law 17034
subst 17029 490 15354 17033 17035
subst 16927 16928 16915 17027 17036
subst 16926 1248 16915 17037 3354
+ 490 8325
= 16923 17039
refl 16920
law 17041
subst 17040 15354 490 3354 17042
subst 16924 1247 16915 17038 17043
* 5 16932
+ 17045 142
= 1 16923
+ 142 17045
spec 4925 17045 4926
= 16923 4037
= 16922 1
* 16932 5
* 7087 17
= 17053 1
* 5 292
* 17 17055
* 17 636
* 127 17057
= 17058 1
* 7719 292
= 16049 16072
spec 15938 17 15939
spec 17061 292 17062
* 69 292
* 474 636
= 17065 8217
refl 17064
law 17067
subst 17066 69 7719 15330 17068
= 1 17065
= 2228 16004
spec 16065 5 16066
spec 17071 292 17072
subst 17070 17064 17056 17073 17068
subst 17059 17064 17060 17069 17074
subst 17059 17060 17045 17063 17075
* 17 1393
* 636 17
* 127 17078
= 17079 379
spec 8218 5 8219
refl 17077
law 17082
subst 17080 1393 17055 17081 17083
spec 17013 5 17014
subst 17054 17077 17056 17084 17085
subst 17054 17056 17045 17076 17086
= 16922 8325
refl 16919
law 17089
subst 17088 15354 16932 16949 17090
subst 17051 17052 17045 17087 17091
subst 17050 16919 17045 17092 17042
subst 16924 17048 17046 17049 17093
subst 17047 16920 17046 17094 17042
= 16906 4037
= 16905 1
* 292 7719
* 636 2270
= 17099 1
* 5 15354
* 17 16921
= 17102 70
refl 17101
law 17104
subst 17103 15354 16932 16949 17105
* 17055 17
* 17057 1
* 17 7885
= 17108 17109
spec 15938 292 15939
spec 17110 17 17111
* 1393 17
* 17078 127
= 17114 9929
refl 17113
law 17116
subst 17115 1393 17055 17081 17117
= 1 17114
* 17078 1
* 636 70
= 17120 17121
spec 8253 5 8254
spec 17122 17 17123
subst 17119 17113 17098 17124 17117
subst 17100 17113 17107 17118 17125
subst 17100 17107 17101 17112 17126
subst 17100 17101 17045 17106 17127
= 16905 7885
refl 16912
law 17130
subst 17129 69 7719 15330 17131
subst 17097 17098 17045 17128 17132
refl 16913
law 17134
subst 17096 16912 17045 17133 17135
subst 16918 17048 17046 17049 17136
subst 16918 17046 16920 17095 17137
subst 16918 16920 16915 17044 17138
mp 16916 16917 17139
intro 17140
mp 16910 16911 17141
intro 17142
mp 16904 3354 17143
intro 17144
gen 17145
mp 1251 3354 17146
intro 17147
dne 17148
mp 16895 3354 17149
intro 17150
gen 17151
mp 1254 3354 17152
intro 17153
dne 17154
mp 16887 3354 17155
intro 17156
gen 17157
mp 2155 3354 17158
intro 17159
dne 17160
intro 17161
intro 17162
gen 17163
gen 17164
gen 17165
gen 17166
mp 2162 16879 17167
intro 17168
mp 2136 3354 3354
intro 17170
intro 17171
mp 2138 3354 17172
intro 17173
dne 17174
mp 2135 17175 9166
intro 17176
dne 17177
mp 409 3354 17178
mp 2138 3354 6463
intro 17180
dne 17181
mp 300 3354 17182
imp 615 300
imp 494 17184
all 17185
imp 17186 89
imp 1452 17187
imp 17188 89
imp 17189 89
imp 6143 17190
mp 17189 3354 3354
intro 17192
intro 17193
mp 17191 3354 17194
intro 17195
dne 17196
mp 17186 3354 3354
intro 17198
intro 17199
mp 17188 17197 17200
intro 17201
dne 17202
spec 17185 1 17203
mp 615 17204 3354
mp 300 17205 3354
intro 17206
intro 17207
gen 17208
mp 2142 17183 17209
intro 17210
mp 2145 17179 17211
intro 17212
intro 17213
gen 17214
gen 17215
gen 17216
mp 2152 17169 17217
intro 17218
mp 102 3354 15875
mp 92 3354 3383
gen 6967
mp 2123 17221 17222
intro 17223
mp 2126 17220 17224
intro 17225
gen 17226
mp 2130 17219 17227
intro 17228
intro 15594
intro 17230
gen 17231
intro 17232
gen 17233
gen 17234
mp 2120 17229 17235
intro 17236
imp 7565 1145
imp 16651 17238
spec 1585 1 3354
spec 1584 127 17240
spec 17239 17 17241
mp 615 17242 3354
mp 2156 17243 3354
mp 300 11689 17244
mp 409 17245 3354
intro 17246
intro 17247
gen 17248
intro 17249
intro 17250
gen 17251
gen 17252
gen 17253
mp 2115 17237 17254
intro 17255
= 13621 2068
imp 17257 89
all 17258
imp 17259 89
+ 2073 675
= 17 17261
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
imp 17260 17266
imp 17267 89
imp 17268 89
imp 2065 17269
imp 17270 89
imp 17271 89
imp 272 17272
imp 17273 89
imp 17274 89
all 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
imp 2664 2650
imp 17281 89
imp 17282 89
imp 272 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 2761 119
imp 17291 17292
= 676 9584
imp 17294 89
all 17295
imp 17296 89
+ 9589 142
= 17 17298
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 17297 17303
imp 17304 89
imp 17305 89
imp 9581 17306
imp 17307 89
imp 17308 89
imp 272 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 17314 89
all 17315
imp 17316 89
imp 9609 119
imp 17317 17318
all 17319
spec 4500 183 4501
spec 17320 1 17321
spec 17293 6 17322
mp 2093 17323 3354
imp 2664 9768
imp 17325 89
imp 17326 89
imp 272 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 9566 17335
imp 4418 17336
imp 907 3588
all 17338
all 17339
imp 17340 958
imp 17341 89
imp 17342 89
imp 272 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 1924 17351
imp 10845 17352
all 17353
spec 973 127 3354
spec 17354 17 17355
spec 17337 5 17356
mp 2051 17357 3354
mp 2011 17358 3354
mp 17280 17324 17359
intro 17360
mp 2095 3354 17361
spec 17293 5 17322
mp 2093 17363 3354
imp 9568 2761
imp 4418 17365
imp 17340 927
imp 17367 89
imp 17368 89
imp 272 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 1926 17377
imp 10845 17378
all 17379
spec 942 127 3354
spec 17380 17 17381
spec 17366 5 17382
mp 2051 17383 3354
mp 2013 17384 3354
mp 9563 17364 17385
intro 17386
mp 2096 17362 17387
intro 17388
intro 17389
intro 17390
gen 17391
gen 17392
gen 17393
gen 17394
mp 2105 17256 17395
intro 17396
imp 2093 119
imp 9563 17398
all 17399
all 17400
imp 2055 17401
all 17402
imp 3737 9297
imp 17404 89
imp 17405 89
imp 272 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 3748 119
imp 17414 17415
all 17416
all 17417
ind 2055
imp 9450 206
spec 1960 17 3354
spec 17420 1 17421
mp 3748 17422 3354
subst 1068 1 0 17423 3391
spec 17420 5 17421
mp 17414 17425 3354
subst 1193 0 1 17424 17426
intro 17427
intro 17428
gen 17429
gen 17430
mp 17418 17419 17431
imp 9566 13866
imp 9568 1193
imp 17434 89
imp 17433 17435
imp 17436 89
imp 17437 89
imp 4418 17438
imp 17439 89
imp 17440 89
all 17441
imp 9612 209
imp 9614 119
imp 17444 89
imp 17443 17445
imp 17446 89
imp 17447 89
imp 4468 17448
imp 17449 89
imp 17450 89
all 17451
imp 17452 89
imp 2761 17453
imp 9637 209
imp 9639 119
imp 17456 89
imp 17455 17457
imp 17458 89
imp 17459 89
imp 4496 17460
imp 17461 89
imp 17462 89
all 17463
imp 17464 89
imp 17377 17465
all 17466
spec 2026 127 3354
spec 17467 17 17468
spec 17454 5 17469
mp 9563 17470 3354
imp 14883 89
imp 17472 89
imp 4468 17473
imp 17474 89
imp 17475 89
all 17476
imp 14120 209
imp 14121 119
imp 17479 89
imp 17478 17480
imp 17481 89
imp 17482 89
imp 4120 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 9609 17488
imp 11266 1997
imp 17490 89
imp 17491 89
imp 272 17492
imp 17493 89
imp 17494 89
all 17495
imp 17496 89
imp 17497 89
all 17498
imp 17499 89
imp 11293 209
imp 11295 119
imp 17502 89
imp 17501 17503
imp 17504 89
imp 17505 89
imp 17500 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 11400 17511
all 17512
spec 2026 142 3354
spec 17513 127 17514
spec 17489 5 17515
mp 17291 17516 3354
= 127 17
mp 14883 3354 14956
intro 17519
dne 17520
mp 9614 17521 3354
subst 1028 17 1 17522 12015
= 4059 4095
imp 17524 89
all 17525
imp 17526 89
+ 4100 490
= 17 17528
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 17527 17533
imp 17534 89
imp 17535 89
imp 4093 17536
imp 17537 89
imp 17538 89
imp 272 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
imp 4120 1193
imp 17547 17548
imp 15218 119
imp 14923 17550
all 17551
spec 17552 5 3354
spec 17549 1 17553
mp 4444 17554 3354
mp 4468 17555 3354
subst 1193 1 17 17523 17556
imp 9612 14599
imp 9614 1192
imp 17559 89
imp 17558 17560
mp 17559 3354 3354
intro 17562
intro 17563
mp 17561 3354 17564
intro 17565
dne 17566
mp 9614 17567 3354
subst 7308 5 17 17557 17568
mp 17518 3354 17569
intro 17570
mp 14883 3354 15051
intro 17572
dne 17573
mp 9612 17574 3354
subst 1028 17 208 17575 12015
= 183 208
subst 17577 5 1 17556 9934
subst 9961 208 17 17576 17578
mp 17558 3354 3354
intro 17580
intro 17581
mp 17561 3354 17582
intro 17583
dne 17584
mp 9612 17585 3354
subst 7308 6 17 17579 17586
mp 17518 3354 17587
intro 17588
mp 9614 17571 17589
intro 17590
dne 17591
intro 17592
mp 17472 3354 3354
intro 17594
intro 17595
mp 17474 3354 17596
intro 17597
dne 17598
mp 17472 17593 17599
intro 17600
mp 4468 3354 3354
intro 17602
intro 17603
mp 17474 3354 17604
intro 17605
dne 17606
mp 4468 17601 17607
intro 17608
mp 17475 17609 3354
mp 17518 3354 17610
intro 17611
gen 17612
mp 17477 17517 17613
intro 17614
dne 17615
intro 17616
mp 17437 3354 3354
intro 17618
intro 17619
mp 17439 3354 17620
intro 17621
dne 17622
mp 17437 17617 17623
intro 17624
mp 4418 3354 3354
intro 17626
intro 17627
mp 17439 3354 17628
intro 17629
dne 17630
mp 4418 17625 17631
intro 17632
mp 17440 17633 3354
mp 37 3354 17634
intro 17635
gen 17636
mp 17442 17471 17637
intro 17638
dne 17639
intro 17640
intro 17641
gen 17642
gen 17643
intro 17644
gen 17645
mp 17403 17432 17646
gen 17647
mp 2057 17397 17648
intro 17649
imp 17442 89
imp 9612 11998
= 127 1
imp 9614 17653
imp 17654 89
imp 17652 17655
imp 17656 89
imp 17657 89
imp 4468 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
* 677 17
s 17664
= 7 17665
imp 17666 89
all 17667
imp 17668 89
* 1 17665
+ 17670 5
= 127 17671
imp 17672 89
all 17673
imp 17674 89
imp 17675 89
imp 17669 17676
imp 17677 89
imp 17678 89
all 17679
= 490 284
imp 17681 89
all 17682
imp 17683 89
imp 17684 89
imp 282 17685
imp 17686 89
imp 17687 89
all 17688
imp 17689 89
all 17690
spec 461 5 3354
spec 17691 1 17692
spec 459 127 17693
imp 14120 15893
imp 14121 7308
imp 17696 89
imp 17695 17697
imp 17698 89
imp 17699 89
imp 4120 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
spec 17703 1 3354
= 142 265
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 263 17711
imp 17712 89
= 292 284
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 282 17718
imp 17719 89
= 292 315
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
imp 313 17725
imp 17726 89
imp 2573 17727
= 292 329
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 328 17733
imp 17734 89
imp 2575 17735
imp 17736 89
imp 17728 17737
imp 17738 89
imp 17720 17739
imp 2522 17740
all 17741
all 17742
= 184 2542
imp 17744 89
all 17745
imp 17746 89
+ 2547 17
= 142 17748
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
imp 17747 17753
imp 17754 89
imp 17755 89
imp 17743 17756
imp 17757 89
imp 17758 89
imp 17713 17759
imp 17760 89
imp 17761 89
all 17762
imp 17763 89
spec 4466 17 3354
s 9211
= 257 17766
imp 17767 89
all 17768
imp 17769 89
* 1 17766
+ 17771 0
= 127 17772
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
imp 17770 17777
imp 17778 89
* 307 142
s 17780
= 306 17781
imp 17782 89
all 17783
imp 17784 89
* 1 17781
+ 17786 6
= 490 17787
imp 17788 89
all 17789
imp 17790 89
imp 17791 89
imp 17785 17792
imp 17793 89
imp 1971 17794
= 7 17781
imp 17796 89
all 17797
imp 17798 89
+ 17786 5
= 490 17800
imp 17801 89
all 17802
imp 17803 89
imp 17804 89
imp 17799 17805
imp 17806 89
imp 1973 17807
imp 17808 89
imp 17795 17809
imp 17810 89
imp 861 17811
imp 1965 17812
all 17813
all 17814
imp 17815 17679
imp 17816 89
imp 17817 89
imp 17779 17818
imp 17819 89
spec 17762 5 3354
mp 17779 3354 3354
= 779 2626
imp 17823 89
all 17824
imp 17825 89
= 7 506
imp 17827 89
all 17828
imp 17829 89
* 1 506
+ 17831 5
= 292 17832
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
imp 17830 17837
imp 17838 89
* 944 490
s 17840
= 306 17841
imp 17842 89
all 17843
imp 17844 89
* 1 17841
+ 17846 6
= 292 17847
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
imp 17845 17852
imp 17853 89
imp 4880 17854
= 7 17841
imp 17856 89
all 17857
imp 17858 89
+ 17846 5
= 292 17860
imp 17861 89
all 17862
imp 17863 89
imp 17864 89
imp 17859 17865
imp 17866 89
imp 4882 17867
imp 17868 89
imp 17855 17869
imp 17870 89
imp 17839 17871
imp 17826 17872
* 307 292
s 17874
= 306 17875
imp 17876 89
all 17877
imp 17878 89
* 1 17875
+ 17880 6
= 636 17881
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 17879 17886
imp 17887 89
imp 3581 17888
= 7 17875
imp 17890 89
all 17891
imp 17892 89
+ 17880 5
= 636 17894
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
imp 17893 17899
imp 17900 89
imp 3583 17901
imp 17902 89
imp 17889 17903
imp 17904 89
imp 645 17905
imp 9578 17906
all 17907
spec 17908 5 3354
spec 17873 1 17909
= 5089 2058
imp 17911 89
all 17912
imp 17913 89
= 779 804
imp 17915 89
all 17916
imp 17917 89
+ 804 1
= 17919 5
imp 17920 89
all 17921
imp 17922 89
imp 17923 5175
imp 17918 17924
= 676 17
imp 17926 89
all 17927
imp 17928 89
= 676 5
imp 17930 89
all 17931
imp 17932 89
imp 123 17933
imp 17929 17934
all 17935
spec 140 6 3354
spec 17936 292 17937
spec 17925 903 17938
mp 1965 17939 3354
spec 117 292 3354
mp 17914 17940 17941
mp 2062 17910 17942
mp 861 17943 3354
intro 17944
intro 17945
gen 17946
gen 17947
mp 17815 3354 17948
mp 17678 17949 3354
intro 17950
mp 17817 17822 17951
intro 17952
mp 17820 17821 17953
intro 17954
mp 17764 17765 17955
intro 17956
mp 4468 3354 17957
* 2066 17
s 17959
= 306 17960
imp 17961 89
all 17962
imp 17963 89
* 1 17960
+ 17965 6
= 127 17966
imp 17967 89
all 17968
imp 17969 89
imp 17970 89
imp 17964 17971
imp 17972 89
= 676 17960
imp 17974 89
all 17975
imp 17976 89
+ 17965 142
= 127 17978
imp 17979 89
all 17980
imp 17981 89
imp 17982 89
imp 17977 17983
imp 17984 89
* 2634 127
s 17986
= 4059 17987
imp 17988 89
all 17989
imp 17990 89
* 1 17987
+ 17992 490
= 142 17993
imp 17994 89
all 17995
imp 17996 89
imp 17997 89
imp 17991 17998
imp 17999 89
= 7 17987
imp 18001 89
all 18002
imp 18003 89
+ 17992 5
= 142 18005
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 18004 18010
imp 18011 89
imp 18012 7308
imp 18000 18013
* 9582 142
s 18015
= 184 18016
imp 18017 89
all 18018
imp 18019 89
* 1 18016
+ 18021 17
= 490 18022
imp 18023 89
all 18024
imp 18025 89
imp 18026 89
imp 18020 18027
imp 18028 89
= 7 18016
imp 18030 89
all 18031
imp 18032 89
+ 18021 5
= 490 18034
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 18033 18039
imp 18040 89
imp 18041 119
imp 18029 18042
all 18043
= 184 506
imp 18045 89
all 18046
imp 18047 89
+ 17831 17
= 292 18049
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
imp 18048 18054
imp 18055 89
imp 17839 119
imp 18056 18057
all 18058
all 18059
= 636 580
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 578 18065
imp 18066 89
= 636 731
imp 18068 89
all 18069
imp 18070 89
imp 18071 89
imp 730 18072
imp 18073 89
imp 18074 119
imp 18067 18075
all 18076
all 18077
all 18078
spec 744 17 3354
spec 18079 5 18080
spec 18060 675 18081
spec 18044 127 18082
spec 18014 208 18083
mp 17985 18084 3354
imp 9612 17973
= 7 17960
imp 18087 89
all 18088
imp 18089 89
+ 17965 5
= 127 18091
imp 18092 89
all 18093
imp 18094 89
imp 18095 89
imp 18090 18096
imp 18097 89
imp 9614 18098
imp 18099 89
imp 18086 18100
= 4059 677
imp 18102 89
all 18103
imp 18104 89
= 7127 903
imp 18106 89
all 18107
imp 18108 89
* 903 127
s 18110
= 7 18111
imp 18112 89
all 18113
imp 18114 89
* 1 18111
+ 18116 5
= 142 18117
imp 18118 89
all 18119
imp 18120 89
imp 18121 89
imp 18115 18122
imp 18123 89
= 306 17987
imp 18125 89
all 18126
imp 18127 89
+ 17992 6
= 142 18129
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 18128 18134
imp 18135 89
imp 14120 18136
imp 14121 18012
imp 18138 89
imp 18137 18139
imp 18140 89
imp 18124 18141
imp 18109 18142
imp 2062 17812
all 18144
spec 18145 142 3354
spec 18143 1 18146
spec 107 675 3354
mp 18105 18147 18148
mp 17678 18149 3354
mp 18086 3354 3354
intro 18151
intro 18152
mp 18101 18150 18153
intro 18154
dne 18155
mp 9612 18156 3354
mp 17973 18085 18157
intro 18158
mp 17652 3354 18159
spec 18014 1 18083
mp 17985 18161 3354
mp 18099 3354 3354
intro 18163
intro 18164
mp 18101 18150 18165
intro 18166
dne 18167
mp 9614 18168 3354
mp 18098 18162 18169
intro 18170
mp 17654 18160 18171
intro 18172
mp 17657 17958 18173
intro 18174
mp 17660 17706 18175
intro 18176
mp 17705 3354 18177
intro 18178
gen 18179
mp 17680 17694 18180
intro 18181
dne 18182
intro 18183
mp 926 3354 3354
intro 18185
intro 18186
mp 928 3354 18187
intro 18188
dne 18189
mp 926 18184 18190
intro 18191
mp 910 3354 3354
intro 18193
intro 18194
mp 928 3354 18195
intro 18196
dne 18197
mp 910 18192 18198
intro 18199
mp 929 3354 3354
intro 18201
intro 18202
mp 931 3354 18203
intro 18204
dne 18205
mp 929 18200 18206
intro 18207
mp 272 3354 3354
intro 18209
intro 18210
mp 931 3354 18211
intro 18212
dne 18213
mp 272 18208 18214
intro 18215
mp 932 18216 3354
mp 17663 3354 18217
intro 18218
gen 18219
mp 934 3354 18220
intro 18221
dne 18222
mp 17651 3354 18223
intro 18224
gen 18225
mp 937 3354 18226
intro 18227
dne 18228
intro 18229
gen 18230
gen 18231
gen 18232
mp 2027 17650 18233
intro 18234
= 676 17766
imp 18236 89
all 18237
imp 18238 89
+ 17771 142
= 127 18240
imp 18241 89
all 18242
imp 18243 89
imp 18244 89
imp 18239 18245
imp 18246 89
= 7 17766
imp 18248 89
all 18249
imp 18250 89
+ 17771 5
= 127 18252
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
imp 18251 18257
imp 18258 89
imp 18259 17653
imp 18247 18260
s 9946
= 184 18262
imp 18263 89
all 18264
imp 18265 89
* 1 18262
+ 18267 17
= 142 18268
imp 18269 89
all 18270
imp 18271 89
imp 18272 89
imp 18266 18273
imp 18274 89
= 7 18262
imp 18276 89
all 18277
imp 18278 89
+ 18267 5
= 142 18280
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
imp 18279 18285
imp 18286 89
imp 18287 119
imp 18275 18288
all 18289
= 292 580
imp 18291 89
all 18292
imp 18293 89
imp 18294 89
imp 578 18295
imp 18296 89
= 292 731
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
imp 730 18302
imp 18303 89
imp 18304 119
imp 18297 18305
all 18306
all 18307
all 18308
spec 744 5 3354
spec 18309 1 18310
spec 742 0 18311
spec 18290 17 18312
spec 18261 0 18313
mp 1946 18314 3354
mp 272 18315 3354
intro 18316
mp 1946 3354 3354
intro 18318
intro 18319
mp 1948 3354 18320
intro 18321
dne 18322
mp 1946 18317 18323
intro 18324
mp 1934 3354 3354
intro 18326
intro 18327
mp 1948 3354 18328
intro 18329
dne 18330
mp 1934 18325 18331
intro 18332
mp 1949 3354 3354
intro 18334
intro 18335
mp 1951 3354 18336
intro 18337
dne 18338
mp 1949 18333 18339
intro 18340
mp 1951 3354 18211
intro 18342
dne 18343
mp 272 18341 18344
intro 18345
mp 1952 18346 3354
mp 994 3354 18347
intro 18348
gen 18349
mp 1954 3354 18350
intro 18351
dne 18352
mp 995 3354 18353
intro 18354
gen 18355
mp 1957 3354 18356
intro 18357
dne 18358
intro 18359
gen 18360
gen 18361
mp 1961 18235 18362
intro 18363
+ 259 1
= 18365 69
imp 18366 89
all 18367
imp 18368 89
= 7 259
imp 18370 89
all 18371
imp 18372 89
= 184 17766
imp 18374 89
all 18375
imp 18376 89
+ 17766 1
= 18378 5
imp 18379 89
all 18380
imp 18381 89
imp 18382 201
imp 18377 18383
s 55
spec 5178 18385 5179
spec 18384 59 18386
= 208 18385
spec 5184 18385 5185
= 1 259
= 259 1
= 259 208
spec 56 1 3354
refl 18385
law 18394
subst 18392 55 1 18393 18395
subst 18391 208 5401 6436 18396
subst 18391 5401 257 6418 18397
subst 18390 18385 257 18398 18395
subst 5183 257 18385 18399 6437
mp 18388 18389 18400
mp 18373 18387 18401
= 980 69
imp 18403 89
all 18404
imp 18405 89
= 18378 474
imp 18407 89
all 18408
imp 18409 89
= 1001 5
imp 18411 89
all 18412
imp 18413 89
imp 18414 18382
imp 18410 18415
+ 18262 1
= 18417 17
imp 18418 89
all 18419
imp 18420 89
= 18417 5
imp 18422 89
all 18423
imp 18424 89
imp 123 18425
imp 18421 18426
all 18427
spec 140 18385 3354
spec 18428 59 18429
spec 18416 59 18430
= 18378 163
imp 18432 89
all 18433
imp 18434 89
imp 123 18435
imp 366 18436
imp 2350 18437
= 18378 1149
imp 18439 89
all 18440
imp 18441 89
imp 123 18442
imp 366 18443
imp 2947 18444
all 18445
all 18438
all 18447
spec 1681 51 3354
spec 18448 5 18449
spec 18446 1 18450
spec 18438 1 18451
mp 1660 18452 6414
mp 206 3354 5528
intro 18454
mp 5488 5494 18455
mp 370 18453 18456
spec 107 1 3354
mp 107 18457 18458
mp 18369 18431 18459
= 59 59
= 69 1
imp 18462 18414
spec 125 59 3354
spec 18463 59 18464
mp 18461 18465 9149
mp 18406 18460 18466
mp 18369 18402 18467
intro 18468
intro 18469
gen 18470
gen 18471
mp 1918 18364 18472
intro 18473
spec 1770 1 3354
mp 1526 18475 3354
subst 409 5 1066 3354 3354
mp 1103 18476 18477
intro 18478
intro 18479
intro 18480
gen 18481
gen 18482
mp 1910 18474 18483
intro 18484
all 5395
imp 18486 89
spec 1889 1 3354
spec 1888 51 18488
mp 1527 3354 3354
intro 18490
intro 18491
mp 1530 5456 18492
intro 18493
dne 18494
imp 5942 89
mp 1541 3354 3354
intro 18497
intro 18498
mp 1543 3354 18499
intro 18500
dne 18501
spec 1540 1066 18502
mp 1099 6071 3354
mp 1103 18503 18504
mp 1750 3354 3354
intro 18506
intro 18507
mp 1760 3354 18508
intro 18509
dne 18510
mp 1750 5944 18511
mp 5943 18512 5947
intro 18513
mp 18496 18505 18514
subst 1755 1066 1 18515 3413
mp 1755 3354 18516
intro 18517
mp 1498 18495 18518
mp 1526 18489 18519
mp 18487 18520 5419
intro 18521
intro 18522
gen 18523
mp 1904 18485 18524
intro 18525
imp 501 89
mp 1810 3354 3354
intro 18528
intro 18529
mp 1812 3354 18530
intro 18531
dne 18532
imp 413 405
spec 221 5 3354
spec 18534 17 18535
mp 18527 18536 3354
mp 132 18533 18537
subst 1068 1 0 18538 3391
subst 1099 0 1 18539 6012
mp 1099 3354 18540
intro 18541
= 128 142
imp 18543 89
all 18544
imp 18545 89
imp 18546 498
imp 147 206
imp 18548 89
imp 18547 18549
imp 18550 89
imp 18551 1099
= 127 1522
imp 18553 89
all 18554
imp 18555 89
imp 18556 1775
imp 1775 18556
imp 18558 89
imp 18557 18559
imp 18560 89
all 18552
imp 18562 18561
imp 18561 18562
imp 18564 89
imp 18563 18565
imp 16210 486
imp 5137 206
imp 18568 89
imp 18567 18569
imp 18570 89
imp 18571 1099
all 18572
= 142 1522
imp 18574 89
all 18575
imp 18576 89
imp 18577 1526
imp 1526 18577
imp 18579 89
imp 18578 18580
imp 18581 89
imp 18573 18582
imp 18582 18573
imp 18584 89
imp 18583 18585
imp 18586 89
imp 489 18587
spec 1885 17 3354
spec 18588 5 18589
mp 501 18590 3354
mp 18564 3354 3354
intro 18592
intro 18593
mp 18566 18591 18594
intro 18595
dne 18596
mp 18557 3354 3814
mp 18558 18598 3814
intro 18599
mp 18561 18597 18600
spec 18552 1 18601
mp 1813 18602 3354
mp 1099 3354 18603
intro 18604
mp 18527 18542 18605
intro 18606
dne 18607
intro 18608
gen 18609
intro 18610
intro 18611
gen 18612
gen 18613
mp 1890 18526 18614
intro 18615
imp 1831 89
imp 18617 1775
imp 1775 18617
imp 18619 89
imp 18618 18620
spec 1531 5 3354
mp 18619 3354 3354
intro 18623
intro 18624
mp 18621 18622 18625
intro 18626
dne 18627
mp 1775 18628 3354
imp 16128 402
imp 4605 206
imp 18631 89
imp 18630 18632
imp 18633 89
imp 18634 1099
all 18635
imp 6039 1099
imp 1099 6039
imp 18638 89
imp 18637 18639
imp 18640 89
imp 18636 18641
imp 18641 18636
imp 18643 89
imp 18642 18644
imp 18645 89
imp 405 18646
spec 1866 5 3354
spec 18647 1 18648
mp 219 18649 3354
mp 1860 3354 3354
intro 18651
intro 18652
mp 1863 18650 18653
intro 18654
dne 18655
mp 1859 18656 3354
mp 1833 3354 3354
intro 18658
intro 18659
mp 1835 18657 18660
intro 18661
dne 18662
mp 1099 18663 3354
mp 1831 18629 18664
intro 18665
mp 1498 18495 18666
intro 18667
mp 1874 3354 18668
mp 18618 3354 3354
intro 18670
intro 18671
mp 18621 18622 18672
intro 18673
dne 18674
mp 1526 5462 3354
mp 1832 3354 3354
intro 18677
intro 18678
mp 1835 18657 18679
intro 18680
dne 18681
mp 1831 18682 3354
mp 1099 18676 18683
intro 18684
mp 18617 18675 18685
intro 18686
mp 1875 18669 18687
intro 18688
intro 18689
mp 1879 3354 18690
mp 1861 3354 3354
intro 18692
intro 18693
mp 1863 18650 18694
intro 18695
dne 18696
spec 1872 1 3354
mp 1868 3354 3354
intro 18699
intro 18700
mp 1871 18698 18701
intro 18702
dne 18703
mp 1831 18629 3354
intro 18705
mp 1875 3354 3354
intro 18707
intro 18708
mp 1877 3354 18709
intro 18710
dne 18711
mp 1526 18712 3354
mp 1775 18706 18713
intro 18714
mp 1797 18704 18715
intro 18716
mp 1832 3354 18717
imp 1775 89
imp 18719 1831
imp 1831 18719
imp 18721 89
imp 18720 18722
spec 1872 5 3354
mp 18720 3354 3354
intro 18725
intro 18726
mp 18723 18724 18727
intro 18728
dne 18729
mp 1099 18676 3354
intro 18731
mp 1874 3354 3354
intro 18733
intro 18734
mp 1877 3354 18735
intro 18736
dne 18737
mp 1775 18738 3354
mp 1526 18732 18739
intro 18740
mp 18719 18730 18741
intro 18742
mp 1833 18718 18743
intro 18744
mp 1836 18697 18745
intro 18746
mp 1880 18691 18747
intro 18748
intro 18749
gen 18750
gen 18751
mp 1886 18616 18752
intro 18753
mp 1498 18495 3354
mp 1526 3354 18755
intro 18756
dne 18757
intro 18758
mp 1868 3354 18759
intro 18732
mp 1869 18760 18761
intro 18762
gen 18763
mp 1873 18754 18764
intro 18765
imp 18634 89
all 18767
imp 18768 89
spec 1817 5 3354
spec 18769 1 18770
imp 6039 1831
imp 1831 6039
imp 18773 89
imp 18772 18774
imp 18775 89
+ 142 1507
+ 127 1078
= 18777 18778
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 18776
imp 18776 18785
imp 18787 89
imp 18786 18788
+ 490 1507
= 18790 1820
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
= 142 1095
imp 18798 89
all 18799
imp 18800 89
imp 18801 1099
imp 1099 18801
imp 18803 89
imp 18802 18804
imp 18805 89
imp 18797 18806
imp 18806 18797
imp 18808 89
imp 18807 18809
imp 18810 89
spec 1842 17 3354
spec 18811 5 18812
mp 18786 3354 3354
intro 18814
intro 18815
mp 18789 18813 18816
intro 18817
dne 18818
+ 142 1078
= 1819 18820
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
= 18777 1820
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
all 18832
imp 18833 89
+ 17 1507
= 18835 18820
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
imp 18834 18842
= 18835 18778
imp 18844 89
all 18845
imp 18846 89
imp 18847 89
all 18848
imp 18849 89
imp 1827 18850
all 18851
spec 1171 1066 3354
spec 18852 5 18853
spec 18843 17 18854
imp 18827 1103
imp 1103 18827
imp 18857 89
imp 18856 18858
+ 490 1078
= 18777 18860
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18867 1103
imp 1103 18867
imp 18869 89
imp 18868 18870
imp 18871 89
imp 498 18872
= 18790 18778
imp 18874 89
all 18875
imp 18876 89
imp 18877 89
all 18878
imp 18879 89
imp 18880 1103
imp 1103 18880
imp 18882 89
imp 18881 18883
imp 18884 89
imp 133 18885
all 18886
imp 18785 1103
imp 1103 18785
imp 18889 89
imp 18888 18890
imp 18891 89
imp 120 18892
all 18893
all 18894
spec 1856 1066 3354
spec 18895 5 18896
spec 18887 17 18897
spec 18873 1 18898
mp 1809 3354 3354
intro 18900
intro 18901
mp 1812 3354 18902
intro 18903
dne 18904
mp 501 18905 3354
mp 216 18899 18906
mp 18857 3354 3354
intro 18908
intro 18909
mp 18859 18907 18910
intro 18911
dne 18912
spec 18552 1 3354
mp 1813 18914 3354
mp 1099 6071 18915
mp 1103 18913 18916
mp 18827 18855 18917
mp 18785 18819 18918
mp 18776 3354 18919
intro 18920
gen 18921
mp 1815 18771 18922
intro 18923
dne 18924
intro 18925
mp 1860 3354 18926
mp 18856 3354 3354
intro 18928
intro 18929
mp 18859 18907 18930
intro 18931
dne 18932
= 18835 18860
imp 18934 89
all 18935
imp 18936 89
imp 18937 89
all 18938
imp 18939 89
imp 18797 18940
spec 18852 17 18853
spec 18941 5 18942
mp 18787 3354 3354
intro 18944
intro 18945
mp 18789 18813 18946
intro 18947
dne 18948
mp 18776 18949 3354
mp 18785 18943 18950
mp 18827 18933 18951
mp 1103 6499 18952
intro 18953
gen 18954
intro 18955
mp 1861 18927 18956
intro 18957
intro 18958
gen 18959
gen 18960
mp 1867 18766 18961
intro 18962
+ 148 1238
= 1247 18964
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 1847
imp 1847 18971
imp 18973 89
imp 18972 18974
+ 4042 1395
= 1394 18976
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18983 7565
imp 7565 18983
imp 18985 89
imp 18984 18986
imp 18987 89
+ 1269 7885
= 16666 18989
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 13646
imp 13646 18996
imp 18998 89
imp 18997 18999
imp 19000 89
all 19001
spec 1284 127 3354
spec 19002 17 19003
spec 18988 1 19004
mp 18972 3354 3354
intro 19006
intro 19007
mp 18975 19005 19008
intro 19009
dne 19010
= 1 150
refl 25
law 19013
subst 19012 25 5 3354 19014
subst 16659 5 25 19015 3354
mp 18971 19011 19016
intro 19017
mp 1848 3354 19018
mp 18973 3354 3354
intro 19020
intro 19021
mp 18975 19005 19022
intro 19023
dne 19024
mp 1847 19025 3354
subst 16659 25 5 3354 19026
intro 19027
mp 1849 19019 19028
intro 19029
intro 19030
gen 19031
gen 19032
gen 19033
gen 19034
mp 1857 18963 19035
intro 19036
+ 0 1078
= 18835 19038
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
imp 19045 1103
spec 1147 1066 3354
spec 19046 1 19047
= 1819 19038
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
all 19053
imp 19054 89
imp 18834 1827
imp 18827 19056
imp 1827 18834
imp 18785 19058
all 19059
all 19060
spec 1332 1066 3354
spec 19061 1 19062
spec 19060 5 19063
spec 19057 0 19064
spec 18843 1 18854
mp 1827 19066 3354
mp 18850 19065 19067
imp 1103 19045
spec 1267 1066 3354
spec 19069 5 19070
imp 1831 6058
imp 6058 1831
imp 19073 89
imp 19072 19074
spec 1108 5 3354
mp 19072 3354 3354
intro 19077
intro 19078
mp 19075 19076 19079
intro 19080
dne 19081
mp 1831 19082 3354
mp 6058 19071 19083
mp 19055 19068 19084
mp 19045 19048 19085
mp 1103 6499 19086
intro 19087
mp 1832 3354 19088
mp 19073 3354 3354
intro 19090
intro 19091
mp 19075 19076 19092
intro 19093
dne 19094
spec 19046 5 19047
imp 1827 18797
imp 18880 19097
all 19098
spec 19061 5 19062
spec 19099 1 19100
spec 19059 0 19101
spec 18852 1 18853
spec 18851 5 19103
mp 18850 19104 19067
mp 1827 19102 19105
spec 19069 1 19070
mp 1103 19107 18504
mp 19045 19106 19108
mp 19055 19096 19109
mp 6058 19095 19110
intro 19111
mp 1833 19089 19112
intro 19113
intro 19114
mp 1837 3354 19115
+ 51 1507
= 19117 1820
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
+ 51 1078
= 1819 19125
imp 19126 89
all 19127
imp 19128 89
imp 19129 89
all 19130
imp 19131 89
= 18777 19125
imp 19133 89
all 19134
imp 19135 89
imp 19136 89
all 19137
imp 19138 89
imp 19124 18834
imp 19139 19140
spec 19099 51 19100
spec 19141 1 19142
imp 1067 1047
= 1079 127
imp 19145 89
all 19146
imp 19147 89
imp 19148 89
imp 1077 19149
imp 19150 89
imp 1073 19151
imp 19152 89
imp 19144 19153
imp 19154 89
imp 19155 89
all 19156
imp 1482 89
all 19158
imp 19159 89
spec 1064 5 3354
spec 19160 1066 19161
imp 1067 1028
= 1079 142
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 1077 19168
imp 19169 89
imp 1073 19170
imp 19171 89
imp 19163 19172
imp 19173 89
imp 19174 301
imp 6039 89
all 19175
imp 19176 19177
imp 19177 19176
imp 19179 89
imp 19178 19180
spec 1505 17 3354
mp 19178 3354 3354
intro 19183
intro 19184
mp 19181 19182 19185
intro 19186
dne 19187
mp 19176 19188 3354
spec 19175 1 19189
mp 19155 19190 3354
spec 18851 17 19103
imp 19174 18940
spec 16547 1066 16548
spec 19193 1 19194
mp 19155 19195 3354
mp 18842 19192 19196
subst 18797 1 51 19191 19197
mp 19139 3354 19198
intro 19199
gen 19200
mp 19157 19162 19201
intro 19202
dne 19203
mp 19132 19143 19204
= 18835 19125
imp 19206 89
all 19207
imp 19208 89
imp 19209 89
all 19210
imp 19211 89
spec 18851 51 19103
imp 1090 89
all 19214
spec 1063 1066 16200
imp 19155 301
all 19217
imp 18617 19218
imp 19218 18617
imp 19220 89
imp 19219 19221
spec 1505 5 3354
mp 19219 3354 3354
intro 19224
intro 19225
mp 19222 19223 19226
intro 19227
dne 19228
mp 18773 3354 3354
intro 19230
intro 19231
mp 18775 3354 19232
intro 19233
dne 19234
mp 1831 19235 3354
mp 6039 3354 19236
intro 19237
mp 18617 19229 19238
spec 19217 1 19239
mp 1090 19240 3354
imp 19155 18842
imp 1482 16643
all 19243
spec 1228 5 3354
spec 19244 1066 19245
spec 19242 1 19246
mp 1090 19247 3354
mp 18850 19104 19248
subst 18834 1 51 19241 19249
mp 19132 3354 19250
intro 19251
gen 19252
mp 19215 19216 19253
intro 19254
dne 19255
mp 19212 19213 19256
mp 19124 19205 19257
mp 1827 3354 19258
intro 19259
+ 0 1507
= 19261 1820
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
= 18777 19038
imp 19269 89
all 19270
imp 19271 89
imp 19272 89
all 19273
imp 19274 89
imp 19268 18834
imp 19275 19276
spec 19099 0 19100
spec 19277 1 19278
mp 19055 19279 19084
spec 18851 0 19103
mp 1835 3354 18679
intro 19282
dne 19283
mp 1831 19284 3354
mp 1099 6071 19285
mp 1103 19107 19286
mp 19045 19281 19287
mp 19268 19280 19288
mp 1827 3354 19289
intro 19290
mp 18617 19260 19291
intro 19292
dne 19293
intro 19294
mp 1838 19116 19295
intro 19296
gen 19297
gen 19298
mp 1843 19037 19299
intro 19300
spec 18534 1 18535
mp 215 19302 3354
imp 18551 89
all 19304
imp 19305 89
spec 19304 1 3354
mp 1809 3354 3814
dne 4263
intro 19309
mp 1810 19308 19310
intro 19311
mp 1813 19307 19312
intro 19313
mp 19306 3354 19314
intro 19315
gen 19316
mp 218 19303 19317
intro 19318
dne 19319
mp 1816 3354 19320
intro 19321
= 6422 5
imp 219 19323
= 0 0
imp 123 19325
imp 19326 89
imp 19324 19327
imp 19328 89
spec 1814 0 3354
= 4526 1
spec 228 5 3366
mp 219 19332 3354
mp 123 19333 3354
subst 19331 1 5 19334 6427
intro 19335
mp 19324 3354 19336
intro 5527
mp 19326 19337 19338
intro 19339
mp 19329 19330 19340
intro 19341
mp 1816 3354 19342
intro 19343
mp 215 19322 19344
intro 19345
dne 19346
gen 19347
gen 19348
mp 1818 19301 19349
intro 19350
= 1533 1784
imp 19352 89
all 19353
imp 19354 89
imp 1789 1537
imp 19355 19356
imp 123 1537
imp 1660 19358
all 19359
spec 140 1066 3354
spec 19360 1784 19361
spec 19357 1 19362
= 1533 6
imp 19364 89
all 19365
imp 19366 89
imp 370 19367
spec 190 51 3354
spec 19368 1066 19369
mp 1073 19370 6407
mp 19355 19363 19371
mp 1789 19372 3354
mp 1537 6986 19373
mp 3775 19374 3392
intro 19375
mp 1538 7372 19376
imp 6028 89
spec 6027 1 3354
spec 1778 1 3354
spec 1777 5 19380
mp 6058 3354 19083
intro 19382
mp 18617 18675 19383
mp 1775 19381 19384
mp 409 19385 3354
mp 1526 9164 19386
intro 19387
mp 1799 6477 19388
intro 19389
mp 1802 19379 19390
intro 19391
intro 19392
mp 409 19393 9169
intro 19394
mp 1544 19395 9174
intro 19396
mp 1763 19397 3354
mp 19378 3354 19398
intro 19399
gen 19400
mp 1765 19377 19401
intro 19402
dne 19403
mp 1805 3354 19404
intro 19405
= 1066 5
= 1066 1
imp 19408 89
imp 1789 19409
spec 204 1066 3354
spec 19410 5 19411
mp 5471 19412 3354
= 1 1507
subst 5954 51 1 3392 6788
refl 1078
law 19416
subst 19414 1078 1066 19415 19417
subst 19408 1078 5 3354 19418
mp 19407 19413 19419
intro 19420
mp 1538 7372 19421
imp 615 1797
imp 19423 89
imp 19424 89
imp 1544 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
spec 19428 1 3354
imp 1122 1145
imp 1452 19432
spec 1584 5 17240
spec 19433 17 19434
mp 409 19435 3354
* 5 1066
= 19437 17
spec 1450 1066 3354
* 17 1066
= 19440 1
+ 5 5
* 1066 17
= 1 19443
= 19443 1
* 3395 5
* 3395 17
= 19447 1
+ 258 258
+ 9211 9211
= 19450 1
+ 5 258
+ 17 9211
= 19453 25
refl 19452
law 19455
subst 19454 258 5 10716 19456
= 19450 12209
refl 19449
law 19459
subst 19458 258 5 10716 19460
subst 19451 19452 19442 19457 19461
spec 6707 5 6713
subst 19448 19449 19442 19462 19463
= 19443 8325
refl 1507
law 19466
subst 19465 1066 3395 3411 19467
subst 19445 19446 19442 19464 19468
subst 19444 1507 19442 19469 19467
* 5 3395
* 17 3395
= 19472 1
+ 6164 6164
+ 15479 15479
= 19475 1
+ 5 6164
+ 17 15479
= 19478 25
refl 19477
law 19480
subst 19479 6164 5 6165 19481
+ 1 15479
= 19475 19483
refl 19474
law 19485
subst 19484 6164 5 6165 19486
subst 19476 19477 19442 19482 19487
* 17 257
+ 15479 70
= 19489 19490
* 127 8
+ 163 379
= 19492 19493
all 19494
spec 74 5 3354
spec 19495 51 19496
spec 19491 51 19497
subst 19473 19474 19442 19488 19498
= 19440 70
refl 19437
law 19501
subst 19500 1066 3395 3411 19502
subst 19441 19471 19442 19499 19503
subst 19441 19442 1507 19470 19504
subst 19441 1507 17 3354 19505
mp 19438 19439 19506
intro 19507
mp 1452 19436 19508
mp 300 3354 19509
spec 1782 1 3354
mp 1544 19511 3354
= 1791 127
imp 19513 89
all 19514
imp 19515 89
= 1791 142
imp 19517 89
all 19518
imp 19519 89
spec 19518 1 3354
* 1790 5
= 19522 1
* 1066 59
* 1066 69
= 19525 1
= 19525 1078
refl 19524
law 19528
subst 19527 59 17 3354 19529
subst 19526 19443 127 3354 19530
= 1 19525
* 1066 64
= 19533 19522
subst 1047 5 1066 3354 3782
* 1066 1507
= 19536 1
+ 1 1095
+ 1 19538
= 1 19522
* 6613 1
* 6613 5
= 19542 1
* 6612 1
+ 55 19544
* 6612 5
+ 258 19546
= 19547 1
+ 1 19544
+ 5 19546
= 19550 8
= 19546 1
+ 55 6705
+ 258 19446
= 19554 1
+ 1 6705
+ 5 19446
= 19557 8
= 19446 1
= 19449 1
+ 1 55
= 19452 8
refl 19561
law 19563
subst 19562 55 1 18393 19564
+ 1 258
= 19449 19566
refl 6706
law 19568
subst 19567 55 1 18393 19569
subst 19560 19561 1095 19565 19570
spec 6707 1 6713
subst 19559 6706 1095 19571 19572
refl 19556
law 19574
subst 19558 6705 1095 19573 19575
+ 1 19446
= 19554 19577
refl 19553
law 19579
subst 19578 55 1 18393 19580
subst 19555 19556 19538 19576 19581
= 19544 19553
spec 6711 3395 6712
spec 19583 1 19584
subst 19552 19553 19538 19582 19585
refl 19549
law 19587
subst 19551 19544 19538 19586 19588
+ 1 19546
= 19547 19590
refl 19545
law 19592
subst 19591 55 1 18393 19593
subst 19548 19549 19539 19589 19594
= 19541 19545
spec 6711 6612 6712
spec 19596 1 19597
subst 19543 19545 19539 19595 19598
= 19522 64
refl 1791
law 19601
subst 19600 1790 6613 6686 19602
subst 19523 19541 19539 19599 19603
subst 19540 1791 19539 19604 19602
* 3395 1095
* 3395 19442
= 19607 1
+ 1095 1095
+ 19442 1
+ 5 8
= 19610 19611
spec 22 1 11518
spec 19612 1095 19613
* 51 1095
+ 19615 19615
* 51 19442
+ 19617 19617
= 19618 1
+ 1095 19615
+ 19442 19617
= 19621 19610
= 19617 1
spec 3437 1 3438
spec 3436 1 19624
subst 19623 6706 1095 19571 19625
refl 19620
law 19627
subst 19622 19615 1095 19626 19628
+ 1 19617
= 19618 19630
refl 19616
law 19632
subst 19631 19615 1095 19626 19633
subst 19619 19620 19609 19629 19634
spec 6707 1095 6713
subst 19608 19616 19609 19635 19636
subst 19608 19609 19539 19614 19637
* 3395 1078
* 3395 1507
= 19640 6705
= 1507 1
= 1507 64
subst 19643 1066 3395 3411 19417
subst 19642 6705 1095 19573 19644
refl 19639
law 19646
subst 19641 1078 1095 19645 19647
* 1 1507
= 19536 19649
* 1066 1078
refl 19651
law 19652
subst 19650 1066 3395 3411 19653
subst 19537 19639 19606 19648 19654
subst 19537 19606 19539 19638 19655
subst 19537 19539 1791 19605 19656
subst 19534 1066 5 19535 19657
subst 19532 19524 1791 19658 19529
subst 19523 19524 127 19531 19659
mp 19513 19521 19660
intro 19661
mp 19520 3354 19662
intro 19663
gen 19664
mp 408 3354 19665
intro 19666
dne 19667
mp 19516 3354 19668
intro 19669
mp 1780 19512 19670
mp 1526 19510 19671
intro 19672
mp 6023 6477 19673
intro 19674
mp 6026 19431 19675
intro 19676
intro 19677
mp 409 19678 9169
intro 19679
mp 1544 19680 9174
intro 19681
mp 1763 19682 3354
mp 19430 3354 19683
intro 19684
gen 19685
mp 1765 19422 19686
intro 19687
dne 19688
mp 19378 3354 19689
intro 19690
gen 19691
mp 1102 3354 19692
intro 19693
dne 19694
mp 1805 3354 19695
intro 19696
mp 1769 19406 19697
intro 19698
dne 19699
intro 19700
intro 19701
gen 19702
mp 1808 19351 19703
intro 19704
intro 18519
intro 19706
gen 19707
mp 1783 19705 19708
intro 19709
imp 1122 1103
imp 6043 19711
spec 6061 5 6062
spec 19712 1 19713
mp 6058 19714 19083
mp 1145 19715 3354
mp 1103 18476 19716
intro 19717
mp 18617 18675 19718
intro 19719
intro 19720
gen 19721
gen 19722
mp 1779 19710 19723
intro 19724
mp 1103 6499 3354
mp 1099 18676 19726
intro 19727
intro 19728
gen 19729
mp 1771 19725 19730
intro 19731
imp 249 1767
all 19733
all 19734
imp 7341 1767
spec 19734 208 3354
spec 19736 1 19737
mp 5161 19738 7345
gen 19739
intro 19740
all 19736
imp 19734 19742
all 19743
imp 7355 1767
all 19745
ind 19734
mp 19746 19747 7370
spec 1580 1 3354
mp 370 5486 18456
mp 3776 19750 5535
mp 1537 19749 19751
mp 1545 19752 3354
imp 1544 1732
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
imp 541 1767
spec 19759 1 3354
mp 249 19760 3354
mp 1537 6986 3354
mp 3775 19762 3392
intro 19763
mp 1538 19761 19764
imp 615 89
imp 1544 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
spec 19769 1 3354
mp 1452 19436 3354
mp 300 6477 19773
intro 19774
mp 19755 19772 19775
intro 19776
intro 19777
mp 409 19778 9169
intro 19779
mp 1544 19780 9174
intro 19781
mp 1763 19782 3354
mp 19771 3354 19783
intro 19784
gen 19785
mp 1765 19765 19786
intro 19787
dne 19788
intro 19789
mp 249 3354 3354
intro 19791
intro 19792
mp 1571 3354 19793
intro 19794
dne 19795
mp 249 19790 19796
intro 19797
mp 1571 3354 6989
intro 19799
dne 19800
mp 1537 19798 19801
intro 19802
mp 1572 3354 3354
intro 19804
intro 19805
mp 1574 3354 19806
intro 19807
dne 19808
mp 1572 19803 19809
intro 19810
mp 1574 3354 9166
intro 19812
dne 19813
mp 409 19811 19814
intro 19815
mp 1575 19816 3354
mp 19758 3354 19817
intro 19818
gen 19819
mp 1577 19753 19820
intro 19821
dne 19822
mp 1766 3354 19823
intro 19824
imp 92 89
imp 1544 19826
imp 19827 89
spec 1764 1 3354
mp 92 6477 3383
intro 19830
mp 19828 19829 19831
intro 19832
mp 1766 3354 19833
intro 19834
mp 1545 19825 19835
intro 19836
dne 19837
mp 1766 3354 19838
intro 19839
imp 1761 1769
imp 19841 89
spec 1764 1066 3354
mp 1761 3354 3354
subst 1103 0 1 5520 5961
mp 1103 19844 19845
intro 19846
mp 19842 19843 19847
intro 19848
mp 1766 3354 19849
intro 19850
mp 207 19840 19851
intro 19852
dne 19853
intro 19854
intro 19855
imp 1000 1767
spec 19857 1 3354
mp 541 19858 9261
intro 19859
gen 19860
mp 19734 19856 19861
intro 19862
gen 19863
intro 19864
gen 19865
mp 19744 19748 19866
mp 19735 19741 19867
mp 1768 19732 19868
intro 19869
imp 1754 89
imp 3365 19871
imp 1537 19872
all 19873
= 1785 6610
imp 19875 89
all 19876
imp 19877 89
= 1785 1603
imp 19879 89
all 19880
imp 19881 89
imp 219 19871
imp 1537 19883
all 19884
imp 19885 1761
imp 19882 19886
imp 1750 19887
spec 1745 1066 3354
spec 19888 51 19889
+ 1066 0
= 19891 1066
spec 1748 0 3354
= 19891 1
= 19891 6422
refl 19891
law 19896
subst 19895 1066 3395 3411 19897
subst 19894 6662 3395 6666 19898
subst 19894 3395 1066 3414 19899
mp 19892 19893 19900
intro 19901
mp 1750 19890 19902
+ 1784 51
= 19904 6610
spec 19876 51 3354
= 19904 1
= 1 6610
subst 19908 6610 6613 6727 6724
= 19904 5401
refl 19904
law 19911
subst 19910 1784 6612 6681 19912
subst 19907 6616 6613 6640 19913
subst 19907 6613 6610 19909 19914
mp 19905 19906 19915
intro 19916
mp 19878 19903 19917
= 1533 51
imp 19919 89
all 19920
imp 19921 89
spec 196 51 3354
spec 19360 1 19361
spec 19359 51 19924
mp 1537 19925 3354
mp 3365 19926 3354
mp 19922 19923 19927
intro 19928
intro 19929
intro 19930
gen 19931
mp 19874 19918 19932
mp 1761 19870 19933
intro 19934
= 1609 142
imp 19936 89
all 19937
imp 19938 89
= 676 1603
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 19939 19944
imp 19945 89
imp 19946 123
all 19947
imp 19948 1732
imp 1537 19949
all 19950
imp 19951 89
imp 1660 19952
imp 19953 89
imp 1741 19954
imp 19954 1741
imp 19956 89
imp 19955 19957
spec 1730 5 3354
mp 19956 3354 3354
intro 19960
intro 19961
mp 19958 19959 19962
intro 19963
dne 19964
imp 405 19766
imp 1537 19966
spec 19967 1 3354
mp 1537 19968 3354
imp 5175 89
imp 19970 405
spec 255 5 3354
spec 19971 1 19972
imp 19946 89
all 19974
spec 1648 17 3354
= 676 142
imp 19977 89
all 19978
imp 19979 89
spec 196 127 3354
* 424 424
+ 19982 1
= 19983 142
imp 19984 89
all 19985
imp 19986 89
= 676 19982
imp 19988 89
all 19989
imp 19990 89
* 675 675
= 4059 19992
imp 19993 89
all 19994
imp 19995 89
+ 19992 1
= 19997 5
imp 19998 89
all 19999
imp 20000 89
= 4059 5
imp 20002 89
all 20003
imp 20004 89
imp 20001 20005
imp 19996 20006
= 7127 17
imp 20008 89
all 20009
imp 20010 89
= 7127 5
imp 20012 89
all 20013
imp 20014 89
imp 123 20015
imp 20011 20016
all 20017
* 183 183
spec 140 424 3354
spec 20018 20019 20020
spec 20007 127 20021
mp 19991 20022 3354
= 19983 465
imp 20024 89
all 20025
imp 20026 89
= 19997 1696
imp 20028 89
all 20029
imp 20030 89
= 1697 5
imp 20032 89
all 20033
imp 20034 89
imp 20035 20001
imp 20031 20036
* 677 677
+ 20038 1
= 20039 17
imp 20040 89
all 20041
imp 20042 89
= 20039 5
imp 20044 89
all 20045
imp 20046 89
imp 123 20047
imp 20043 20048
all 20049
* 1 1
spec 140 20019 3354
spec 20050 20051 20052
spec 20037 127 20053
= 19997 69
imp 20055 89
all 20056
imp 20057 89
imp 17933 20058
imp 17929 20059
= 4059 127
imp 20061 89
all 20062
imp 20063 89
+ 17664 1
= 20065 163
imp 20066 89
all 20067
imp 20068 89
imp 123 20069
imp 20064 20070
all 20071
= 7127 127
imp 20073 89
all 20074
imp 20075 89
* 903 17
+ 20077 1
= 20078 163
imp 20079 89
all 20080
imp 20081 89
imp 123 20082
imp 20076 20083
all 20084
all 20085
spec 172 183 3354
spec 20086 1 20087
spec 20072 183 20088
spec 20060 1 20089
imp 136 17933
imp 1669 20091
= 4059 17
imp 20093 89
all 20094
imp 20095 89
imp 123 20005
imp 20096 20097
all 20098
spec 140 183 3354
spec 20099 5 20100
spec 20092 1 20101
mp 5171 20102 3354
= 1609 490
imp 20104 89
all 20105
imp 20106 89
= 4059 1603
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 20107 20112
imp 20113 89
imp 20114 136
spec 20115 1 3354
mp 19946 20116 3354
mp 123 20103 20117
mp 5175 20090 20118
mp 5175 20119 20118
mp 20027 20054 20120
mp 19939 3354 3354
intro 20122
intro 20123
mp 19945 3354 20124
intro 20125
dne 20126
mp 19939 20121 20127
mp 19987 20023 20128
mp 19980 19981 20129
mp 89 3354 20130
intro 20131
gen 20132
mp 19975 19976 20133
intro 20134
dne 20135
intro 20136
mp 253 19973 20137
mp 219 19969 20138
mp 300 20139 3354
intro 20140
intro 20141
intro 20142
gen 20143
mp 19951 6409 20144
intro 20145
mp 19954 19965 20146
intro 20147
intro 20148
intro 20149
gen 20150
gen 20151
mp 1746 19935 20152
intro 20153
mp 1537 3354 6992
imp 1712 89
all 20156
spec 1648 5 3354
imp 5175 1545
imp 2350 20159
imp 1122 20160
spec 1664 5 3354
spec 20161 17 20162
mp 1452 20163 3354
mp 1660 20164 3354
= 779 183
imp 20166 89
all 20167
imp 20168 89
imp 201 5175
imp 20169 20170
spec 17936 208 17937
spec 20171 17 20172
imp 136 9256
spec 190 5 3354
spec 20174 1 20175
imp 19946 136
spec 20177 1 3354
mp 1712 20178 3354
mp 123 20176 20179
mp 188 20173 20180
imp 19946 1000
spec 1694 17 3354
mp 2350 20183 12011
spec 20182 1 20184
mp 1712 20185 3354
mp 541 20181 20186
mp 854 20165 20187
mp 2356 20188 3354
mp 89 3354 20189
intro 20190
gen 20191
mp 20157 20158 20192
intro 20193
dne 20194
intro 20195
intro 20196
intro 20197
gen 20198
mp 1722 20155 20199
intro 20200
intro 20201
mp 1726 3354 20202
mp 1537 19749 3354
mp 1545 20204 3354
imp 20114 123
all 20206
imp 20207 19766
imp 1537 20208
spec 20209 1 3354
mp 2350 12005 3354
mp 611 12003 20211
mp 12002 20212 12016
intro 20213
mp 2237 9154 20214
mp 206 20215 5528
intro 20216
mp 5488 5494 20217
mp 370 5486 20218
imp 5175 1194
spec 204 5 3354
spec 20220 17 20221
mp 854 20222 3354
subst 3790 51 1 3392 6165
subst 9147 59 5 20224 9149
subst 1193 59 17 3354 20225
mp 2187 20223 20226
intro 20227
mp 301 20228 5533
intro 20229
mp 3776 20219 20230
mp 1537 20210 20231
= 1697 142
imp 20233 89
all 20234
imp 20235 89
* 127 127
+ 20237 1
= 20238 490
imp 20239 89
all 20240
imp 20241 89
imp 20242 20115
= 1697 292
imp 20244 89
all 20245
imp 20246 89
= 1609 292
imp 20248 89
all 20249
imp 20250 89
= 7127 1603
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
imp 20251 20256
imp 20257 89
imp 20258 123
imp 20247 20259
all 20260
spec 1716 127 3354
spec 20261 5 20262
spec 20243 1 20263
all 1003
imp 20265 89
= 1697 474
imp 20267 89
all 20268
imp 20269 89
= 20238 1177
imp 20271 89
all 20272
imp 20273 89
+ 1177 1
= 20275 5
imp 20276 89
all 20277
imp 20278 89
= 20238 5
imp 20280 89
all 20281
imp 20282 89
imp 20279 20283
imp 20274 20284
* 142 142
+ 20286 1
= 20287 17
imp 20288 89
all 20289
imp 20290 89
= 20287 5
imp 20292 89
all 20293
imp 20294 89
imp 123 20295
imp 20291 20296
all 20297
spec 140 465 3354
spec 20298 69 20299
spec 20285 127 20300
= 20238 1149
imp 20302 89
all 20303
imp 20304 89
imp 136 20305
imp 18546 20306
= 143 490
imp 20308 89
all 20309
imp 20310 89
= 162 1235
imp 20312 89
all 20313
imp 20314 89
imp 123 20315
imp 20311 20316
all 20317
= 4037 127
imp 20319 89
all 20320
imp 20321 89
+ 11723 1
= 20323 163
imp 20324 89
all 20325
imp 20326 89
imp 123 20327
imp 20322 20328
all 20329
all 20330
spec 172 5 3354
spec 20331 17 20332
spec 20318 5 20333
spec 20307 5 20334
imp 132 89
imp 749 89
imp 20337 489
spec 221 17 3354
spec 20338 5 20339
mp 20336 20340 3354
mp 501 20335 20341
mp 16108 20342 16134
mp 20270 20301 20343
= 69 127
= 474 1
imp 20346 20279
spec 125 69 3354
spec 20347 127 20348
mp 20345 20349 3354
mp 20266 20344 20350
mp 20236 20264 20351
mp 19946 20352 3354
intro 20353
gen 20354
mp 19948 20232 20355
mp 300 20356 9153
mp 89 3354 20357
intro 20358
all 20177
spec 20209 5 3354
mp 1660 20361 3354
= 20238 142
imp 20363 89
all 20364
imp 20365 89
= 20287 490
imp 20367 89
all 20368
imp 20369 89
imp 20114 749
imp 20370 20371
spec 20261 17 20262
spec 20372 1 20373
= 20238 474
imp 20375 89
all 20376
imp 20377 89
= 20287 1177
imp 20379 89
all 20380
imp 20381 89
imp 20279 20295
imp 20382 20383
* 490 490
+ 20385 1
= 20386 17
imp 20387 89
all 20388
imp 20389 89
= 20386 5
imp 20391 89
all 20392
imp 20393 89
imp 123 20394
imp 20390 20395
all 20396
spec 140 1696 3354
spec 20397 69 20398
spec 20384 127 20399
= 20287 1149
imp 20401 89
all 20402
imp 20403 89
imp 749 20404
imp 5064 20405
= 20323 1235
imp 20407 89
all 20408
imp 20409 89
imp 123 20410
imp 5068 20411
all 20412
= 4984 127
imp 20414 89
all 20415
imp 20416 89
+ 15354 1
= 20418 163
imp 20419 89
all 20420
imp 20421 89
imp 123 20422
imp 20417 20423
all 20424
all 20425
spec 172 17 3354
spec 20426 17 20427
spec 20413 17 20428
spec 20406 5 20429
spec 107 17 3354
mp 16112 20430 20431
mp 132 20432 3354
mp 20378 20400 20433
mp 20266 20434 20350
mp 20366 20374 20435
mp 19946 20436 3354
intro 20437
gen 20438
mp 20360 20362 20439
mp 1452 20440 3354
mp 89 3354 20441
intro 20442
mp 215 20359 20443
intro 20444
dne 20445
mp 89 3354 20446
intro 20447
gen 20448
mp 408 3354 20449
intro 20450
dne 20451
intro 20452
mp 249 20453 19796
intro 20454
mp 1537 20455 19801
intro 20456
mp 1572 20457 19809
intro 20458
mp 409 20459 19814
intro 20460
mp 1575 20461 3354
mp 89 3354 20462
intro 20463
gen 20464
mp 1577 20205 20465
intro 20466
dne 20467
intro 20468
dne 20469
intro 20470
mp 1722 3354 3354
intro 20472
intro 20473
mp 1724 3354 20474
intro 20475
dne 20476
mp 1722 20471 20477
intro 20478
mp 1724 3354 6989
intro 20480
dne 20481
mp 1537 20479 20482
intro 20483
mp 1725 20484 3354
intro 20485
mp 1727 20203 20486
intro 20487
gen 20488
mp 1731 20154 20489
intro 20490
spec 255 1 3354
spec 254 5 20492
= 779 127
imp 20494 89
all 20495
imp 20496 89
spec 196 17 3354
+ 1603 1
= 20499 127
imp 20500 89
all 20501
imp 20502 89
= 676 20019
imp 20504 89
all 20505
imp 20506 89
+ 20019 1
= 20508 5
imp 20509 89
all 20510
imp 20511 89
imp 20512 17933
imp 20507 20513
* 208 208
spec 20099 20515 20100
spec 20514 17 20516
mp 1709 3354 3354
intro 20518
intro 20519
mp 1711 3354 20520
intro 20521
dne 20522
mp 1709 20517 20523
= 20499 1696
imp 20525 89
all 20526
imp 20527 89
= 20508 20237
imp 20529 89
all 20530
imp 20531 89
imp 20283 20512
imp 20532 20533
= 19983 17
imp 20535 89
all 20536
imp 20537 89
= 19983 5
imp 20539 89
all 20540
imp 20541 89
imp 123 20542
imp 20538 20543
all 20544
spec 140 20515 3354
spec 20545 465 20546
spec 20534 17 20547
= 20508 163
imp 20549 89
all 20550
imp 20551 89
imp 201 20552
imp 854 20553
= 779 142
imp 20555 89
all 20556
imp 20557 89
* 424 17
+ 20559 1
= 20560 1149
imp 20561 89
all 20562
imp 20563 89
imp 123 20564
imp 20558 20565
all 20566
* 675 17
+ 20568 1
= 20569 163
imp 20570 89
all 20571
imp 20572 89
imp 123 20573
imp 1669 20574
all 20575
all 20576
spec 172 208 3354
spec 20577 5 20578
spec 20567 208 20579
spec 20554 5 20580
mp 249 20581 3354
mp 249 20582 3354
mp 20528 20548 20583
mp 1701 20584 3354
mp 20503 20524 20585
mp 20497 20498 20586
intro 20587
mp 1570 20493 20588
intro 20589
intro 20590
gen 20591
gen 20592
gen 20593
mp 1717 20491 20594
intro 20595
imp 1712 541
imp 2350 20597
spec 1691 5 3354
spec 20598 1 20599
mp 1660 20600 3354
mp 1628 20601 3354
intro 20602
gen 20603
intro 20604
gen 20605
mp 1695 20596 20606
intro 20607
imp 413 541
spec 251 5 3354
spec 20609 1 20610
= 184 17
imp 20612 89
all 20613
imp 20614 89
spec 196 5 3354
= 1697 17
imp 20617 89
all 20618
imp 20619 89
= 184 1696
imp 20621 89
all 20622
imp 20623 89
= 779 20237
imp 20625 89
all 20626
imp 20627 89
imp 20283 5175
imp 20628 20629
spec 17936 465 17937
spec 20630 5 20631
spec 1687 5 3354
mp 1660 20633 3354
mp 20624 20632 20634
= 1697 465
imp 20636 89
all 20637
imp 20638 89
= 20238 1696
imp 20640 89
all 20641
imp 20642 89
imp 20035 20283
imp 20643 20644
spec 20298 20051 20299
spec 20645 5 20646
= 20238 69
imp 20648 89
all 20649
imp 20650 89
imp 136 20651
imp 132 20652
spec 20331 1 20332
spec 170 5 20654
spec 20653 1 20655
mp 123 20656 3354
mp 123 20657 3354
mp 20639 20647 20658
mp 1621 3354 3354
intro 20660
intro 20661
mp 1627 3354 20662
intro 20663
dne 20664
mp 1621 20659 20665
mp 20620 20635 20666
mp 20615 20616 20667
intro 20668
mp 215 20611 20669
intro 20670
intro 20671
gen 20672
gen 20673
mp 1692 20608 20674
intro 20675
= 18365 465
imp 20677 89
all 20678
imp 20679 89
spec 18384 20051 18386
mp 18373 20681 18401
= 18378 1696
imp 20683 89
all 20684
imp 20685 89
imp 20035 18382
imp 20686 20687
spec 18428 20051 18429
spec 20688 20051 20689
= 18378 69
imp 20691 89
all 20692
imp 20693 89
imp 123 20694
imp 366 20695
imp 1660 20696
spec 18448 1 18449
spec 18447 1 20698
spec 20697 1 20699
mp 1537 20700 3354
spec 6400 1 6405
mp 1073 20702 6407
mp 1537 20703 3354
mp 370 20701 20704
mp 107 20705 18458
mp 20680 20690 20706
= 20051 20051
= 465 1
imp 20709 20035
spec 125 20051 3354
spec 20710 20051 20711
refl 20051
law 20713
mp 20708 20712 20714
mp 1613 20707 20715
mp 20680 20682 20716
intro 20717
gen 20718
mp 1688 20676 20719
intro 20720
= 1671 20568
imp 20722 89
all 20723
imp 20724 89
s 8930
+ 20726 1
* 677 127
= 20727 20728
imp 20729 89
all 20730
imp 20731 89
+ 20728 1
= 20733 5
imp 20734 89
all 20735
imp 20736 89
= 20727 5
imp 20738 89
all 20739
imp 20740 89
imp 20737 20741
imp 20732 20742
= 10046 17
imp 20744 89
all 20745
imp 20746 89
= 10046 5
imp 20748 89
all 20749
imp 20750 89
imp 123 20751
imp 20747 20752
all 20753
spec 140 12841 3354
spec 20754 3842 20755
spec 20743 70 20756
+ 161 51
+ 20758 1
= 20759 20568
imp 20760 89
all 20761
imp 20762 89
= 1671 20758
imp 20764 89
all 20765
imp 20766 89
+ 8930 51
= 20727 20768
imp 20769 89
all 20770
imp 20771 89
+ 20768 1
= 20773 5
imp 20774 89
all 20775
imp 20776 89
imp 20777 20741
imp 20772 20778
spec 20754 12844 20755
spec 20779 3842 20780
= 12841 12844
= 1670 1
imp 20783 20741
spec 125 12841 3354
spec 20784 12844 20785
= 1 20758
= 20758 1
= 20758 5401
refl 12844
law 20790
subst 20789 163 10637 13251 20791
subst 20788 12862 13269 13276 20792
subst 20787 12844 13269 20793 20791
s 10637
= 1 13273
= 13273 1
+ 2265 0
s 20798
= 20799 208
add0 10637
law 20801
refl 12868
law 20803
subst 20800 12867 10637 20802 20804
addS 10637 0
law 20806
subst 20797 12868 20795 20805 20807
refl 12862
law 20809
subst 20796 12862 20795 20808 20810
= 1670 208
refl 12841
law 20813
subst 20812 163 10637 13251 20814
subst 20783 20795 12862 20811 20815
subst 20783 12862 13269 13276 20816
subst 20783 13269 12844 20794 20817
mp 20782 20786 20818
mp 20767 20781 20819
+ 161 17
+ 20821 1
= 20822 20568
imp 20823 89
all 20824
imp 20825 89
= 20759 20821
imp 20827 89
all 20828
imp 20829 89
+ 8930 127
= 20773 20831
imp 20832 89
all 20833
imp 20834 89
+ 20831 1
= 20836 5
imp 20837 89
all 20838
imp 20839 89
imp 20840 20777
imp 20835 20841
+ 8236 51
+ 20843 1
= 20844 17
imp 20845 89
all 20846
imp 20847 89
= 20844 5
imp 20849 89
all 20850
imp 20851 89
imp 123 20852
imp 20848 20853
all 20854
+ 163 5
spec 140 12844 3354
spec 20855 20856 20857
spec 20842 3842 20858
= 162 161
imp 20860 89
all 20861
imp 20862 89
+ 8930 1
= 20864 8930
imp 20865 89
all 20866
imp 20867 89
+ 8930 5
= 20773 20869
imp 20870 89
all 20871
imp 20872 89
imp 370 20873
imp 20868 20874
+ 8236 1
= 20876 8236
imp 20877 89
all 20878
imp 20879 89
+ 8236 17
+ 20881 1
= 20882 13659
imp 20883 89
all 20884
imp 20885 89
imp 123 20886
imp 20880 20887
all 20888
+ 2381 1
= 20890 127
imp 20891 89
all 20892
imp 20893 89
+ 2381 17
+ 20895 1
= 20896 150
imp 20897 89
all 20898
imp 20899 89
imp 123 20900
imp 20894 20901
all 20902
all 20903
spec 159 163 3354
spec 20904 163 20905
spec 20889 51 20906
spec 20875 5 20907
spec 107 163 3354
mp 20863 20908 20909
mp 366 20910 3354
mp 20830 20859 20911
= 20856 3842
= 20821 1
imp 20914 20840
spec 125 20856 3354
spec 20915 3842 20916
+ 5 10637
= 1 20568
= 20568 1
* 4971 5
* 4907 17
= 20922 1
+ 258 163
+ 9211 161
= 20925 1
+ 5 163
+ 17 161
= 20928 25
refl 20927
law 20930
subst 20929 163 10637 13251 20931
+ 1 161
= 20925 20933
refl 20924
law 20935
subst 20934 258 5 10716 20936
subst 20926 20927 20918 20932 20937
* 4907 1
+ 55 1151
= 20939 20940
spec 6711 127 6712
spec 20941 5 20942
subst 20923 20924 20918 20938 20943
= 20568 8325
= 675 1
= 1 4919
= 4919 1
+ 142 0
s 20949
= 20950 208
add0 127
law 20952
refl 5004
law 20954
subst 20951 5003 127 20953 20955
addS 127 0
law 20957
subst 20948 5004 424 20956 20958
refl 4999
law 20960
subst 20947 4999 424 20959 20961
subst 20946 4999 4971 5265 20962
refl 3842
law 20964
subst 20945 424 4971 20963 20965
subst 20920 20921 20918 20944 20966
subst 20919 3842 20918 20967 20965
+ 10637 5
spec 13181 5 13182
= 20821 42
refl 20856
law 20972
subst 20971 163 10637 13251 20973
subst 20914 20969 20918 20970 20974
subst 20914 20918 3842 20968 20975
mp 20913 20917 20976
mp 20826 20912 20977
mp 20763 20820 20978
mp 20725 20757 20979
= 4059 142
imp 20981 89
all 20982
imp 20983 89
= 20733 1149
imp 20985 89
all 20986
imp 20987 89
imp 136 20988
imp 20984 20989
= 7127 490
imp 20991 89
all 20992
imp 20993 89
= 20078 1235
imp 20995 89
all 20996
imp 20997 89
imp 123 20998
imp 20994 20999
all 21000
= 8375 127
imp 21002 89
all 21003
imp 21004 89
* 2058 17
+ 21006 1
= 21007 163
imp 21008 89
all 21009
imp 21010 89
imp 123 21011
imp 21005 21012
all 21013
all 21014
spec 172 424 3354
spec 21015 17 21016
spec 21001 5 21017
spec 20990 1 21018
mp 1669 21019 3354
mp 123 21020 3354
mp 20573 20980 21021
intro 21022
intro 21023
intro 21024
gen 21025
gen 21026
gen 21027
gen 21028
mp 1682 20721 21029
intro 21030
imp 1194 1545
imp 5427 21032
imp 1122 21033
spec 1655 5 3354
spec 21034 1 21035
mp 1145 21036 3354
mp 1651 21037 3785
spec 20220 1 20221
mp 201 21039 3354
mp 202 21038 21040
intro 21041
intro 21042
intro 21043
gen 21044
gen 21045
mp 1665 21031 21046
intro 21047
spec 1540 5 18502
mp 1145 21049 3354
mp 1651 21050 3354
mp 119 3354 21051
intro 21052
intro 21053
intro 21054
intro 21055
gen 21056
gen 21057
mp 1656 21048 21058
intro 21059
= 1609 183
imp 21061 89
all 21062
imp 21063 89
= 13597 1603
imp 21065 89
all 21066
imp 21067 89
imp 21068 89
imp 21064 21069
imp 21070 89
imp 21071 89
all 21072
imp 21073 89
imp 1648 21074
all 21075
= 1609 0
imp 21077 89
all 21078
imp 21079 89
= 257 1603
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
imp 21080 21085
imp 21086 89
imp 21087 89
all 21088
imp 21089 89
ind 1648
spec 21088 0 3354
mp 1600 21092 3354
intro 21093
mp 21090 21091 21094
= 1609 675
imp 21096 89
all 21097
imp 21098 89
= 13621 1603
imp 21100 89
all 21101
imp 21102 89
imp 21103 89
imp 21099 21104
imp 21105 89
imp 21106 89
all 21107
imp 21108 89
imp 1712 21109
spec 1644 5 3354
spec 21110 1 21111
mp 1628 21112 3354
mp 1642 3354 21113
intro 21114
gen 21115
mp 1647 3354 21116
intro 21117
dne 21118
intro 21119
gen 21120
mp 21076 21095 21121
mp 1649 21060 21122
intro 21123
= 20499 183
imp 21125 89
all 21126
imp 21127 89
* 305 305
= 13597 21129
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
imp 21128 21134
imp 21135 89
spec 1640 208 3354
* 307 307
= 7 21138
imp 21139 89
all 21140
imp 21141 89
imp 21142 89
imp 20512 21143
imp 21144 89
= 8 20019
imp 21146 89
all 21147
imp 21148 89
= 1603 1
imp 21149 21150
imp 20512 21151
spec 229 20515 3354
spec 21152 6 21153
imp 13618 89
= 8 424
imp 21156 89
all 21157
imp 21158 89
imp 21155 21159
spec 255 6 3354
spec 21160 20515 21161
mp 21069 21162 3354
mp 21128 21154 21163
mp 1625 3354 3354
intro 21165
intro 21166
mp 1627 3354 21167
intro 21168
dne 21169
mp 1625 21164 21170
spec 1616 208 3354
subst 21145 20515 6 21171 21172
mp 21136 21137 21173
intro 21174
mp 1642 3354 21175
intro 21176
spec 1640 1 3354
= 25 183
imp 21179 89
all 21180
imp 21181 89
imp 136 20035
imp 1701 21183
= 20238 17
imp 21185 89
all 21186
imp 21187 89
imp 123 20283
imp 21188 21189
all 21190
spec 140 20051 3354
spec 21191 5 21192
spec 21184 6 21193
mp 1621 21194 20665
spec 117 5 3354
mp 21182 21195 21196
mp 21064 3354 21197
mp 21068 21198 3354
intro 21199
mp 21071 21178 21200
intro 21201
mp 1642 3354 21202
intro 21203
mp 21069 21177 21204
intro 21205
dne 21206
intro 21207
gen 21208
gen 21209
mp 1645 21124 21210
intro 21211
spec 107 20051 3354
mp 1613 3354 21213
spec 1607 1 3354
mp 1607 21214 21215
intro 21216
gen 21217
mp 1617 21212 21218
intro 21219
s 20051
+ 21221 1095
= 21222 20515
spec 1605 1095 3354
+ 1601 19442
= 21225 1
+ 1 20051
+ 1 21227
+ 51 21228
= 1 1603
* 257 257
* 6624 6624
= 21232 1
+ 257 21227
spec 6627 21227 13217
* 1 257
+ 3431 21236
* 5 6624
+ 12170 21238
= 21239 1
+ 257 21236
+ 6624 21238
= 21242 6625
= 21238 1
+ 52 20051
+ 6164 465
+ 1 465
= 21246 21247
refl 21245
law 21249
subst 21248 52 1 6217 21250
spec 12189 1 12191
subst 21244 21245 21227 21251 21252
refl 21241
law 21254
subst 21243 21236 21227 21253 21255
+ 1 21238
= 21239 21257
= 12170 1
= 12200 1
+ 51 55
= 12203 257
refl 21261
law 21263
subst 21262 55 1 18393 21264
= 12200 19566
refl 3432
law 21267
subst 21266 1593 51 3421 21268
subst 21260 21261 257 21265 21269
spec 3433 1 3439
subst 21259 3432 257 21270 21271
refl 21237
law 21273
subst 21258 3431 257 21272 21274
subst 21240 21241 21234 21256 21275
spec 6710 257 10655
subst 21233 21237 21234 21276 21277
subst 21233 21234 21229 21235 21278
* 257 208
* 6624 6
= 21281 6708
refl 21280
law 21283
subst 21282 208 257 6437 21284
* 1 6
= 1603 21286
refl 20515
law 21288
subst 21287 208 257 6437 21289
subst 21150 21280 21231 21285 21290
subst 21150 21231 21229 21279 21291
subst 21230 20515 21229 21292 21289
+ 51 20051
+ 21294 1095
+ 51 465
+ 21296 19442
= 21297 1
+ 20051 1095
+ 51 21299
+ 465 19442
+ 51 21301
= 21302 257
= 21301 1
+ 20051 1
+ 1 21305
+ 465 5
+ 5 21307
= 21308 8
= 1609 21247
spec 15 20051 3354
spec 21310 1 21311
refl 21306
law 21313
subst 21309 21305 21227 21312 21314
+ 465 8
+ 5 1609
= 21316 21317
+ 1696 8
+ 5 1697
= 21319 21320
all 21321
spec 34 20051 3354
spec 21322 1 21323
spec 21318 1 21324
subst 21304 21306 21228 21315 21325
refl 21300
law 21327
subst 21303 21299 21228 21326 21328
+ 21296 1
+ 51 1609
= 21330 21331
spec 6628 20051 6629
spec 21332 1095 21333
subst 21298 21300 21229 21329 21334
+ 1 19442
= 21225 21336
= 1601 1
+ 20051 51
spec 21310 51 21311
+ 465 51
= 1 21341
= 21341 1
+ 20051 0
s 21344
+ 465 0
s 21346
= 21347 208
add0 20051
law 21349
refl 21345
law 21351
subst 21348 21344 20051 21350 21352
addS 20051 0
law 21354
subst 21343 21345 21221 21353 21355
refl 21339
law 21357
subst 21342 21339 21221 21356 21358
subst 21338 21339 21294 21340 21359
refl 21222
law 21361
subst 21337 21221 21294 21360 21362
subst 21226 21295 21229 21335 21363
subst 21226 21229 20515 21293 21364
mp 21223 21224 21365
intro 21366
gen 21367
mp 1608 21220 21368
intro 21369
+ 1587 0
= 21371 0
spec 1590 0 3354
= 21371 1
= 21371 6422
mul0 0
law 21376
refl 21371
law 21378
subst 21375 1587 0 21377 21379
subst 21374 6002 0 6007 21380
mp 21372 21373 21381
intro 21382
mp 1592 3354 21383
= 3398 1593
spec 1595 0 3354
= 3398 1
= 1 1593
refl 1593
law 21389
subst 21388 1593 51 3421 21390
subst 21387 51 1593 21391 3402
mp 21385 21386 21392
intro 21393
mp 1597 21384 21394
intro 21395
mp 1600 21370 21396
intro 21397
= 16038 17
spec 6333 59 3354
* 490 69
= 21401 1
* 11723 5
= 21403 1
= 21403 64
refl 15808
law 21406
subst 21405 1149 127 3354 21407
subst 21404 379 17 3354 21408
= 1 21403
* 490 70
= 15763 21411
spec 8232 5 8233
spec 21412 1 21413
subst 21410 15808 16038 21414 21407
subst 21402 15808 17 21409 21415
mp 21399 21400 21416
intro 21417
mp 6335 3354 21418
intro 21419
gen 21420
mp 382 3354 21421
intro 21422
dne 21423
mp 8332 3354 21424
intro 21425
gen 21426
mp 382 3354 21427
intro 21428
dne 21429
intro 21430
intro 21431
gen 21432
gen 21433
gen 21434
mp 1586 21398 21435
intro 21436
spec 1557 1 3354
mp 1537 21438 3354
mp 1545 21439 3354
imp 541 89
imp 1537 21441
imp 21442 89
imp 21443 89
imp 300 21444
imp 21445 89
imp 21446 89
all 21447
imp 21448 89
spec 21447 1 3354
spec 1567 5 9143
mp 409 21451 3354
= 0 5
spec 7533 5 7534
mp 1660 6408 3354
mp 366 21454 21455
mp 21453 21456 7029
intro 21457
mp 1565 21452 21458
mp 206 21459 5528
intro 21460
mp 5488 5494 21461
mp 370 5486 21462
mp 3776 21463 5535
mp 1537 3354 21464
spec 225 1 3354
spec 224 5 21466
mp 1565 7024 21458
mp 219 21467 21468
mp 1546 21469 3354
mp 249 21465 21470
intro 21471
mp 1572 9164 21472
intro 21473
mp 1575 21450 21474
intro 21475
intro 21476
mp 1546 3354 3354
intro 21478
intro 21479
mp 1548 3354 21480
intro 21481
dne 21482
mp 1546 21477 21483
intro 21484
mp 1538 3354 3354
intro 21486
intro 21487
mp 1548 3354 21488
intro 21489
dne 21490
mp 1538 21485 21491
intro 21492
mp 1549 3354 3354
intro 21494
intro 21495
mp 1551 3354 21496
intro 21497
dne 21498
mp 1549 21493 21499
intro 21500
mp 1551 3354 9166
intro 21502
dne 21503
mp 409 21501 21504
intro 21505
mp 1552 21506 3354
mp 21449 3354 21507
intro 21508
gen 21509
mp 1554 21440 21510
intro 21511
dne 21512
intro 21513
intro 21514
gen 21515
mp 1581 21437 21516
intro 21517
mp 206 3354 7052
intro 21519
intro 21520
intro 21521
gen 21522
gen 21523
mp 1569 21518 21524
intro 21525
subst 10597 48 5 3354 10600
subst 1193 48 0 10598 21527
mp 995 3354 21528
intro 21529
gen 21530
mp 1561 3354 21531
intro 21532
dne 21533
intro 21534
gen 21535
mp 1564 21526 21536
intro 21537
imp 1047 89
imp 21539 89
imp 1538 21540
imp 21541 89
imp 21542 89
imp 300 21543
imp 21544 89
imp 21545 89
all 21546
imp 21547 89
spec 21546 1 3354
mp 1546 21486 3354
intro 21550
mp 1549 9164 21551
intro 21552
mp 1552 21549 21553
intro 21554
mp 21548 3354 21555
intro 21556
dne 21557
intro 21558
intro 21559
gen 21560
mp 1541 6987 21561
intro 21562
mp 1544 3354 21563
intro 21564
dne 21565
intro 21566
intro 21567
gen 21568
mp 1558 21538 21569
intro 21570
imp 1067 206
+ 1507 1
= 21573 17
imp 21574 89
imp 1077 21575
imp 21576 89
imp 21577 89
all 21578
imp 21579 89
imp 1073 21580
imp 21581 89
imp 21572 21582
imp 21583 89
imp 21584 89
all 21585
spec 1026 1 3354
spec 1025 1066 21587
= 17 1508
spec 18554 5 3354
+ 19443 51
= 1 21591
= 21591 1
imp 1067 995
+ 19443 1
= 21595 127
imp 21596 89
imp 1077 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
imp 1073 21602
imp 21603 89
imp 21594 21604
imp 21605 89
imp 1067 994
* 1066 127
+ 21608 1
= 21609 142
imp 21610 89
imp 1077 21611
imp 21612 89
imp 21613 89
all 21614
imp 21615 89
imp 1073 21616
imp 21617 89
imp 21607 21618
imp 21619 89
imp 19174 21596
imp 21620 21621
= 21595 490
imp 21623 89
imp 1077 21624
imp 21625 89
imp 21626 89
all 21627
imp 21628 89
imp 1073 21629
imp 21630 89
imp 21594 21631
imp 21632 89
imp 1067 2948
= 1079 490
imp 21635 89
all 21636
imp 21637 89
imp 21638 89
imp 1077 21639
imp 21640 89
imp 1073 21641
imp 21642 89
imp 21634 21643
imp 21644 89
= 21573 142
imp 21645 21646
imp 21633 21647
all 21648
= 1001 292
imp 21650 89
imp 1000 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 611 21656
imp 21657 89
imp 996 21658
imp 21659 89
imp 994 6325
= 1030 292
imp 21662 89
all 21663
imp 21664 89
imp 21665 89
imp 541 21666
imp 21667 89
imp 611 21668
imp 21669 89
imp 21661 21670
imp 21671 89
= 980 490
imp 21672 21673
imp 21660 21674
all 21675
all 21676
spec 1216 17 3354
spec 21677 1066 21678
spec 21649 5 21679
spec 21622 1 21680
mp 21606 21681 3354
mp 19155 21682 3354
= 21591 21595
subst 1068 1 51 19191 3391
refl 1508
law 21686
subst 21684 51 1 21685 21687
subst 21593 21573 17 21683 21688
subst 21592 1508 17 21689 21687
mp 21589 21590 21690
intro 21691
mp 18556 3354 21692
intro 21693
gen 21694
mp 19157 19162 21695
intro 21696
dne 21697
mp 1775 3354 21698
intro 21699
gen 21700
mp 21586 21588 21701
intro 21702
dne 21703
intro 21704
mp 1527 3354 21705
subst 1047 5 1522 3354 3782
spec 1520 1 3354
subst 1498 1522 5 21707 21708
mp 18617 3354 21709
intro 21710
gen 21711
mp 1525 3354 21712
intro 21713
dne 21714
intro 21715
mp 1528 21706 21716
intro 21717
gen 21718
mp 1532 21571 21719
intro 21720
spec 1514 1 3354
imp 1519 1513
imp 1513 1519
imp 21724 89
imp 21723 21725
spec 1108 1522 3354
mp 21723 3354 3354
intro 21728
intro 21729
mp 21726 21727 21730
intro 21731
dne 21732
mp 1519 21733 3354
mp 1513 21722 21734
intro 21735
gen 21736
mp 1521 21721 21737
intro 21738
= 1078 21591
imp 21740 89
spec 1511 5 3354
spec 21741 1 21742
mp 1509 21743 3354
mp 89 3354 21744
intro 21745
gen 21746
mp 1511 3354 21747
intro 21748
dne 21749
intro 21750
gen 21751
mp 1515 21739 21752
intro 21753
imp 219 89
s 21591
+ 21756 1
= 21757 21591
imp 21758 89
all 21759
imp 21760 89
spec 196 1508 3354
+ 21591 1
= 21763 21591
imp 21764 89
all 21765
imp 21766 89
+ 21608 51
s 21768
+ 21769 1
= 21770 21768
imp 21771 89
all 21772
imp 21773 89
+ 21768 1
= 21775 5
imp 21776 89
all 21777
imp 21778 89
= 21770 5
imp 21780 89
all 21781
imp 21782 89
imp 21779 21783
imp 21774 21784
* 1066 142
+ 21786 51
s 21787
+ 21788 1
= 21789 17
imp 21790 89
all 21791
imp 21792 89
= 21789 5
imp 21794 89
all 21795
imp 21796 89
imp 123 21797
imp 21793 21798
all 21799
s 1508
spec 140 21801 3354
spec 21800 1508 21802
spec 21785 1508 21803
* 1066 183
+ 21805 1
= 21806 21591
imp 21807 89
all 21808
imp 21809 89
= 21757 21805
imp 21811 89
all 21812
imp 21813 89
* 1066 424
= 21770 21815
imp 21816 89
all 21817
imp 21818 89
+ 21815 1
= 21820 5
imp 21821 89
all 21822
imp 21823 89
imp 21824 21783
imp 21819 21825
* 1066 6
spec 21800 21827 21802
spec 21826 1508 21828
= 21801 21827
= 21756 1
imp 21831 21783
spec 125 21801 3354
spec 21832 21827 21833
+ 51 19442
+ 51 21835
= 1 21805
= 21805 1
* 3395 6624
* 3395 4969
= 21840 1
+ 6624 6624
+ 4969 4969
= 21843 1
+ 5 6624
+ 51 21845
+ 17 4969
+ 51 21847
= 21848 257
spec 12282 5 12283
refl 21846
law 21851
subst 21849 21845 21835 21850 21852
spec 12166 6624 12167
subst 21844 21846 21836 21853 21854
+ 12170 12170
+ 12173 12173
= 21857 1
+ 6624 12170
+ 4969 12173
= 21860 12164
refl 21859
law 21862
subst 21861 12170 6624 12216 21863
+ 1 12173
= 21857 21865
refl 21856
law 21867
subst 21866 12170 6624 12216 21868
subst 21858 21859 21842 21864 21869
spec 6707 6624 6713
subst 21841 21856 21842 21870 21871
subst 21841 21842 21836 21855 21872
* 3395 6
* 3395 183
= 21875 6705
refl 21874
law 21877
subst 21876 6 6624 9977 21878
= 21805 12120
refl 21827
law 21881
subst 21880 1066 3395 3411 21882
subst 21838 21874 21839 21879 21883
subst 21838 21839 21836 21873 21884
subst 21837 21827 21836 21885 21882
+ 21835 51
+ 17 17
+ 51 21888
+ 21889 51
= 21890 1
+ 19442 51
+ 51 21892
+ 21888 51
+ 51 21894
= 21895 257
= 21894 1
+ 5 6419
+ 17 4994
= 21899 25
refl 21898
law 21901
subst 21900 6419 6624 9964 21902
+ 21888 1
+ 17 25
= 21904 21905
= 174 12153
all 21907
spec 23 5 3354
spec 21908 5 21909
spec 21906 51 21910
subst 21897 21898 21845 21903 21911
subst 21897 21845 21835 21850 21912
refl 21893
law 21914
subst 21896 21892 21835 21913 21915
+ 21889 1
+ 51 21904
= 21917 21918
spec 6628 19442 6629
spec 21919 51 21920
subst 21891 21893 21836 21916 21921
s 21835
= 1 21890
+ 21835 0
s 21925
+ 21889 0
s 21927
= 21928 208
add0 21835
law 21930
refl 21926
law 21932
subst 21929 21925 21835 21931 21933
addS 21835 0
law 21935
subst 21891 21926 21923 21934 21936
refl 21887
law 21938
subst 21924 21887 21923 21937 21939
= 21756 208
= 21591 5401
subst 21942 1507 19442 19469 21687
subst 21593 21892 21835 21913 21943
refl 21801
law 21945
subst 21941 1508 21835 21944 21946
subst 21831 21923 21887 21940 21947
subst 21831 21887 21836 21922 21948
subst 21831 21836 21827 21886 21949
mp 21830 21834 21950
mp 21814 21829 21951
= 21573 21591
imp 21953 89
all 21954
imp 21955 89
= 21806 1507
imp 21957 89
all 21958
imp 21959 89
= 21820 19443
imp 21961 89
all 21962
imp 21963 89
= 21595 5
imp 21965 89
all 21966
imp 21967 89
imp 21968 21824
imp 21964 21969
* 1066 675
+ 21971 1
= 21972 17
imp 21973 89
all 21974
imp 21975 89
= 21972 5
imp 21977 89
all 21978
imp 21979 89
imp 123 21980
imp 21976 21981
all 21982
spec 140 21827 3354
spec 21983 1078 21984
spec 21970 1508 21985
= 21820 1507
imp 21987 89
all 21988
imp 21989 89
imp 5175 21990
imp 1750 21991
= 21595 1507
imp 21993 89
all 21994
imp 21995 89
imp 123 21996
imp 1750 21997
all 21998
= 21595 163
imp 22000 89
all 22001
imp 22002 89
imp 123 22003
imp 2350 22004
all 22005
all 22006
spec 172 1066 3354
spec 22007 1066 22008
spec 21999 6 22009
spec 21992 1 22010
mp 1750 22011 5945
spec 251 1 3354
spec 250 5 22013
mp 21755 22014 3354
mp 201 22012 22015
mp 21960 21986 22016
imp 19642 21968
spec 125 1078 3354
spec 22018 1508 22019
mp 1509 22020 3354
mp 21956 22017 22021
mp 21810 21952 22022
mp 21761 21804 22023
spec 107 1508 3354
mp 21767 22024 22025
mp 21761 21762 22026
mp 89 3354 22027
intro 22028
s 19443
+ 22030 1
= 22031 19443
imp 22032 89
all 22033
imp 22034 89
spec 196 1507 3354
= 21595 19443
imp 22037 89
all 22038
imp 22039 89
s 21608
+ 22041 1
= 22042 21608
imp 22043 89
all 22044
imp 22045 89
= 21609 5
imp 22047 89
all 22048
imp 22049 89
= 22042 5
imp 22051 89
all 22052
imp 22053 89
imp 22050 22054
imp 22046 22055
s 21786
+ 22057 1
= 22058 17
imp 22059 89
all 22060
imp 22061 89
= 22058 5
imp 22063 89
all 22064
imp 22065 89
imp 123 22066
imp 22062 22067
all 22068
spec 140 3242 3354
spec 22069 1507 22070
spec 22056 1507 22071
= 21573 19443
imp 22073 89
all 22074
imp 22075 89
= 22031 1507
imp 22077 89
all 22078
imp 22079 89
= 22042 19443
imp 22081 89
all 22082
imp 22083 89
imp 21968 22054
imp 22084 22085
spec 22069 1078 22070
spec 22086 1507 22087
= 3242 1078
= 22030 1
imp 22090 22054
spec 125 3242 3354
spec 22091 1078 22092
subst 19414 1078 1508 3354 19417
subst 21592 1508 21835 21944 21687
s 19442
= 1 21894
+ 19442 0
s 22098
+ 21888 0
s 22100
= 22101 208
add0 19442
law 22103
refl 22099
law 22105
subst 22102 22098 19442 22104 22106
addS 19442 0
law 22108
subst 21897 22099 22096 22107 22109
refl 21892
law 22111
subst 22097 21892 22096 22110 22112
= 22030 208
refl 3242
law 22115
subst 22114 1507 19442 19469 22116
subst 22090 22096 21892 22113 22117
subst 22090 21892 21835 21913 22118
subst 22090 21835 1508 22095 22119
subst 22090 1508 1078 22094 22120
mp 22089 22093 22121
mp 22080 22088 22122
spec 21999 1 22009
spec 21998 5 22124
mp 1750 22125 5945
mp 219 22126 3354
mp 22076 22123 22127
mp 22035 22072 22128
spec 107 1507 3354
mp 22040 22129 22130
mp 22035 22036 22131
mp 89 3354 22132
intro 22133
mp 21755 22029 22134
intro 22135
dne 22136
intro 22137
gen 22138
gen 22139
mp 1512 21754 22140
intro 22141
imp 19155 1091
spec 1093 5 3354
spec 22143 1 22144
mp 1090 22145 3354
imp 206 6058
imp 6058 206
imp 22148 89
imp 22147 22149
imp 206 6043
imp 6043 206
imp 22152 89
imp 22151 22153
imp 22154 89
imp 19155 22155
imp 206 6143
imp 6143 206
imp 22158 89
imp 22157 22159
imp 22160 89
imp 1482 22161
all 22162
spec 1460 5 3354
spec 22163 1066 22164
spec 22156 1 22165
mp 1090 22166 3354
mp 22147 3354 3354
intro 22168
intro 22169
mp 22150 22167 22170
intro 22171
dne 22172
mp 206 22173 3354
mp 6058 19095 22174
mp 1831 3354 22175
intro 22176
mp 207 22146 22177
intro 22178
gen 22179
intro 22180
mp 1501 3354 22181
= 0 51
= 257 51
imp 22184 89
all 22185
imp 22186 89
spec 7533 51 7534
spec 361 0 3354
mp 22187 22188 22189
spec 19217 1 3354
mp 1090 22191 3354
imp 19155 206
all 22193
imp 1831 22194
imp 22194 1831
imp 22196 89
imp 22195 22197
spec 1496 5 3354
mp 22195 3354 3354
intro 22200
intro 22201
mp 22198 22199 22202
intro 22203
dne 22204
mp 1831 22205 3354
spec 22193 1 22206
mp 1090 22207 3354
subst 1068 1 0 22208 3391
subst 5487 1 51 22192 22209
mp 22183 22190 22210
mp 89 3354 22211
intro 22212
gen 22213
mp 19215 19216 22214
intro 22215
dne 22216
intro 22217
intro 22218
mp 1502 22182 22219
intro 22220
gen 22221
mp 1506 22142 22222
intro 22223
imp 1060 206
all 22225
imp 370 22226
imp 16571 22227
spec 1488 1 3354
spec 1487 0 22229
spec 22228 1066 22230
mp 19045 22231 19108
= 3395 1066
spec 1071 51 3354
mp 22233 22234 3414
intro 22235
mp 1073 22232 22236
intro 22237
mp 1492 3354 22238
spec 22193 1 3354
mp 1090 22240 3354
subst 18834 1 0 22241 19249
mp 19055 3354 22242
intro 22243
gen 22244
mp 19215 19216 22245
intro 22246
dne 22247
mp 19045 19048 22248
mp 1103 6499 22249
intro 22250
mp 1493 22239 22251
intro 22252
gen 22253
mp 1497 22224 22254
intro 22255
imp 1000 119
imp 2192 22257
imp 1320 22258
all 22259
spec 1310 5 3354
spec 22260 1 22261
spec 1308 17 22262
= 16598 1218
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
all 22268
imp 22269 89
+ 292 1151
= 1150 22271
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
all 22276
imp 22277 89
+ 292 1149
= 22279 1152
imp 22280 89
all 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 22286 1159
imp 22278 22287
+ 127 1393
= 22289 16652
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
all 22294
imp 22295 89
= 16449 16652
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
all 22301
imp 22302 89
imp 22296 22303
imp 16887 22304
all 22305
all 22306
spec 1332 5 3354
spec 22307 1 22308
spec 1330 127 22309
spec 22288 17 22310
imp 994 2948
= 1030 490
imp 22313 89
all 22314
imp 22315 89
imp 22316 89
imp 541 22317
imp 22318 89
imp 611 22319
imp 22320 89
imp 22312 22321
imp 22322 89
= 1160 22271
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22323 22330
imp 995 6325
= 1049 292
imp 22333 89
all 22334
imp 22335 89
imp 22336 89
imp 249 22337
imp 22338 89
imp 366 22339
imp 22340 89
imp 22332 22341
imp 22342 89
+ 636 379
= 1133 22344
imp 22345 89
all 22346
imp 22347 89
imp 22348 89
all 22349
imp 22350 89
imp 22343 22351
all 22352
spec 1228 127 3354
spec 22353 5 22354
spec 22331 1 22355
mp 1482 22356 3354
mp 16643 22311 22357
mp 22270 22358 3354
mp 1225 22263 22359
mp 1479 3354 3354
intro 22361
intro 22362
mp 1481 3354 22363
intro 22364
dne 22365
= 257 424
imp 22367 89
all 22368
imp 22369 89
= 257 675
imp 22371 89
all 22372
imp 22373 89
imp 17933 370
imp 22374 22375
spec 6403 183 6404
spec 22376 5 22377
imp 112 361
spec 190 0 3354
spec 22379 17 22380
mp 16244 22381 16246
mp 22370 22378 22382
mp 5171 22383 3354
mp 366 22366 22384
mp 1477 22385 19793
intro 22386
dne 22387
mp 249 22360 22388
mp 5171 22389 3354
intro 22390
gen 22391
intro 22392
intro 22393
gen 22394
gen 22395
gen 22396
mp 1489 22256 22397
intro 22398
= 16589 1134
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
+ 0 1151
= 1160 22407
imp 22408 89
all 22409
imp 22410 89
imp 22411 89
all 22412
imp 22413 89
imp 22414 1122
spec 1147 5 3354
spec 22415 17 22416
+ 17 1235
= 22418 1248
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 1320 22425
all 22426
spec 1171 5 3354
spec 22427 1 22428
spec 1169 17 22429
+ 490 1151
= 1160 22431
imp 22432 89
all 22433
imp 22434 89
imp 22435 89
all 22436
imp 22437 89
imp 1041 22438
spec 16547 5 16548
spec 22439 1 22440
mp 1060 22441 3354
mp 1225 22430 22442
subst 16629 1 0 3354 22443
mp 22406 22417 22444
intro 22445
mp 1453 3354 22446
imp 994 206
= 1030 0
imp 22449 89
all 22450
imp 22451 89
imp 22452 89
imp 541 22453
imp 22454 89
imp 611 22455
imp 22456 89
imp 22448 22457
imp 22458 89
imp 22459 89
all 22460
imp 1445 89
all 22462
imp 22463 89
spec 1064 0 3354
spec 22464 5 22465
imp 2186 206
+ 1151 5
= 22468 0
imp 22469 89
all 22470
imp 22471 89
imp 22472 89
imp 1000 22473
imp 22474 89
imp 485 22475
imp 22476 89
imp 22467 22477
imp 22478 89
imp 22479 206
spec 1447 17 3354
spec 22480 1 22481
mp 22459 22482 3354
= 16615 22407
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
all 22488
imp 22489 89
imp 22490 119
imp 119 22490
imp 22492 89
imp 22491 22493
= 17 142
imp 2186 22495
+ 1151 127
= 22497 490
imp 22498 89
all 22499
imp 22500 89
imp 22501 89
imp 20558 22502
imp 22503 89
imp 485 22504
imp 22505 89
imp 22496 22506
imp 22507 89
+ 292 1235
+ 0 1238
= 22509 22510
imp 22511 89
all 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 22517 1193
imp 1193 22517
imp 22519 89
imp 22518 22520
imp 22521 89
imp 22479 22522
imp 22508 22523
= 5 490
imp 1361 22525
= 1368 292
imp 22527 89
all 22528
imp 22529 89
imp 22530 89
imp 629 22531
imp 22532 89
imp 1367 22533
imp 22534 89
imp 22526 22535
imp 22536 89
imp 1361 206
= 1381 0
imp 22539 89
all 22540
imp 22541 89
imp 22542 89
imp 1186 22543
imp 22544 89
imp 1367 22545
imp 22546 89
imp 22538 22547
imp 22548 89
+ 636 1393
+ 0 1395
= 22550 22551
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
all 22556
imp 22557 89
imp 22558 119
imp 119 22558
imp 22560 89
imp 22559 22561
imp 22562 89
imp 22549 22563
imp 22537 22564
all 22565
= 5 292
imp 7525 22567
= 16302 636
imp 22569 89
all 22570
imp 22571 89
imp 22572 89
imp 797 22573
imp 22574 89
imp 7532 22575
imp 22576 89
imp 22568 22577
imp 22578 89
imp 7525 1047
+ 1395 5
= 22581 127
imp 22582 89
all 22583
imp 22584 89
imp 22585 89
imp 12456 22586
imp 22587 89
imp 7532 22588
imp 22589 89
imp 22580 22590
imp 22591 89
+ 804 8293
= 22593 16888
imp 22594 89
all 22595
imp 22596 89
imp 22597 89
all 22598
imp 22599 89
imp 22600 119
imp 119 22600
imp 22602 89
imp 22601 22603
imp 22604 89
imp 22592 22605
imp 22579 22606
all 22607
all 22608
imp 16334 1362
= 16340 142
imp 22611 89
all 22612
imp 22613 89
imp 22614 89
imp 1965 22615
imp 22616 89
imp 16339 22617
imp 22618 89
imp 22610 22619
imp 22620 89
imp 16334 1047
+ 7885 5
= 22623 127
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
imp 12550 22628
imp 22629 89
imp 16339 22630
imp 22631 89
imp 22622 22632
imp 22633 89
+ 490 8249
+ 142 7913
= 22635 22636
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 22643 119
imp 119 22643
imp 22645 89
imp 22644 22646
imp 22647 89
imp 22634 22648
imp 22621 22649
all 22650
all 22651
all 22652
spec 1414 17 3354
spec 22653 127 22654
spec 22609 0 22655
spec 22566 5 22656
spec 22524 1 22657
mp 1428 22658 3354
mp 22459 22659 3354
mp 22491 3354 3354
intro 22661
intro 22662
mp 22494 22660 22663
intro 22664
dne 22665
= 22418 22510
imp 22667 89
all 22668
imp 22669 89
imp 22670 89
all 22671
imp 22672 89
imp 1847 22673
spec 1267 17 3354
spec 22674 127 22675
mp 2250 22676 3354
mp 22490 22666 22677
subst 1193 1 0 22483 22678
mp 995 3354 22679
intro 22680
gen 22681
mp 22461 22466 22682
intro 22683
dne 22684
intro 22685
mp 1454 22447 22686
intro 22687
intro 22688
gen 22689
gen 22690
gen 22691
mp 1461 22399 22692
intro 22693
imp 995 19325
+ 70 0
= 22696 0
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 366 22701
imp 22702 89
imp 366 22703
imp 22704 89
imp 22695 22705
imp 22706 89
= 1417 0
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
imp 854 22712
imp 22713 89
imp 611 22714
imp 22715 89
imp 996 22716
imp 22717 89
imp 22459 119
imp 22718 22719
imp 2186 995
= 2193 0
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
imp 2192 22726
imp 22727 89
imp 485 22728
imp 22729 89
imp 22721 22730
imp 22731 89
imp 22479 119
imp 22732 22733
all 22734
all 22720
all 22736
spec 1433 0 3354
spec 22737 5 22738
spec 22735 1 22739
spec 22720 0 22740
mp 1445 22741 3354
mp 22695 3354 19338
mp 366 3354 3354
+ 11946 0
= 22745 0
spec 22698 0 3354
+ 11947 0
= 22748 1
= 22748 6422
refl 22745
law 22751
subst 22750 11946 0 11950 22752
subst 22749 6002 0 6007 22753
mp 22746 22747 22754
intro 22755
mp 22700 22744 22756
intro 22757
intro 22758
mp 22704 22743 22759
intro 22760
mp 22707 22742 22761
intro 22762
gen 22763
gen 22764
mp 1448 22694 22765
intro 22766
imp 20558 1419
imp 22768 89
= 2193 490
imp 22770 89
all 22771
imp 22772 89
imp 22773 89
imp 2192 22774
imp 22775 89
imp 1176 22771
imp 22777 89
imp 17518 89
imp 119 22779
= 676 490
imp 22781 89
all 22782
imp 22783 89
+ 1149 127
= 22785 490
imp 22786 89
imp 22784 22787
imp 22788 89
= 4059 292
imp 22790 89
all 22791
imp 22792 89
+ 11723 142
= 22794 292
imp 22795 89
imp 22793 22796
imp 22797 89
+ 1235 1
= 22799 292
imp 22800 89
imp 12456 22801
imp 22802 89
imp 7308 89
imp 37 22804
imp 22805 89
imp 22803 22806
imp 22798 22807
= 7127 636
imp 22809 89
all 22810
imp 22811 89
* 292 127
+ 22813 490
= 22814 636
imp 22815 89
imp 22812 22816
imp 22817 89
+ 1393 1
= 22819 636
imp 22820 89
imp 12550 22821
imp 22822 89
= 490 1
imp 22824 89
imp 1192 22825
imp 22826 89
imp 22823 22827
imp 22818 22828
all 22829
* 636 142
+ 22831 17
= 22832 804
imp 22833 89
imp 17918 22834
imp 22835 89
= 7 804
imp 22837 89
all 22838
imp 22839 89
+ 8293 1
= 22841 804
imp 22842 89
imp 22840 22843
imp 22844 89
= 142 5
imp 22846 1194
imp 22847 89
imp 22845 22848
imp 22836 22849
all 22850
all 22851
= 779 837
imp 22853 89
all 22854
imp 22855 89
+ 8573 17
= 22857 837
imp 22858 89
imp 22856 22859
imp 22860 89
= 7 837
imp 22862 89
all 22863
imp 22864 89
+ 8249 1
= 22866 837
imp 22867 89
imp 22865 22868
imp 22869 89
imp 22870 1196
imp 22861 22871
all 22872
all 22873
all 22874
= 1178 2363
imp 22876 89
imp 1176 22877
imp 22878 89
= 1187 2363
imp 22880 89
imp 1186 22881
imp 22882 89
imp 22883 1196
imp 22879 22884
all 22885
all 22886
all 22887
all 22888
spec 1203 490 3354
spec 22889 142 22890
spec 22875 5 22891
spec 22852 127 22892
spec 22830 1 22893
spec 22808 17 22894
mp 22789 22895 3354
mp 22778 22896 3354
mp 17518 3354 3354
intro 22898
intro 22899
mp 22780 22897 22900
intro 22901
dne 22902
intro 22903
mp 1176 3354 3354
mp 22770 22905 3354
intro 22906
mp 22778 22904 22907
mp 17518 3354 22908
intro 22909
gen 22910
mp 22772 3354 22911
intro 22912
dne 22913
intro 22914
mp 22773 3354 3354
intro 22916
intro 22917
mp 22775 3354 22918
intro 22919
dne 22920
mp 22773 22915 22921
intro 22922
mp 2192 3354 3354
intro 22924
intro 22925
mp 22775 3354 22926
intro 22927
dne 22928
mp 2192 22923 22929
intro 22930
imp 2186 16300
imp 485 22776
imp 22933 89
imp 22932 22934
mp 22933 3354 3354
intro 22936
intro 22937
mp 22935 3354 22938
intro 22939
dne 22940
= 0 127
imp 22942 89
= 2 142
imp 22944 89
all 22945
imp 22946 89
spec 5490 127 5491
spec 112 127 3354
mp 22947 22948 22949
subst 206 0 127 3354 5527
mp 2186 3354 22951
intro 22952
mp 22943 22950 22953
mp 485 22941 22954
mp 22776 22931 22955
intro 22956
mp 20558 3354 3354
mp 1418 22958 3354
intro 22959
mp 22769 22957 22960
mp 37 3354 22961
intro 22962
gen 22963
mp 1420 3354 22964
intro 22965
dne 22966
intro 22967
mp 1421 3354 3354
intro 22969
intro 22970
mp 1423 3354 22971
intro 22972
dne 22973
mp 1421 22968 22974
intro 22975
mp 854 3354 3354
intro 22977
intro 22978
mp 1423 3354 22979
intro 22980
dne 22981
mp 854 22976 22982
intro 22983
mp 1425 3354 3354
intro 22985
intro 22986
mp 1427 3354 22987
intro 22988
dne 22989
mp 611 22990 16251
mp 1424 22984 22991
mp 119 3354 22992
intro 22993
mp 1029 3354 3354
intro 22995
intro 22996
mp 1040 3354 22997
intro 22998
dne 22999
mp 994 23000 3354
subst 1068 1 127 23001 3391
mp 1416 3354 3354
intro 23003
intro 23004
mp 1427 3354 23005
intro 23006
dne 23007
mp 994 23008 3354
subst 1193 127 1 23002 23009
mp 119 3354 23010
intro 23011
mp 2237 22994 23012
intro 23013
dne 23014
intro 23015
intro 23016
gen 23017
gen 23018
gen 23019
gen 23020
mp 1434 22767 23021
intro 23022
+ 142 8293
= 23024 16667
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
= 779 292
imp 23032 89
all 23033
imp 23034 89
imp 12456 1193
imp 23035 23036
imp 23031 23037
imp 12550 119
imp 1965 23039
imp 16817 23040
all 23041
spec 1310 142 3354
spec 23042 5 23043
spec 23038 1 23044
= 22289 16450
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
= 23024 16834
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
imp 16832 23031
imp 23059 23060
= 22635 16481
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
= 22635 16810
imp 23069 89
all 23070
imp 23071 89
imp 23072 89
all 23073
imp 23074 89
imp 16817 23075
imp 23068 23076
all 23077
* 837 5
+ 142 23079
+ 127 8008
= 23080 23081
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
+ 127 23079
+ 17 8008
= 23089 23090
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
= 23080 23090
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
all 23102
imp 23103 89
imp 23097 23104
imp 23088 23105
all 23106
all 23107
spec 1332 142 3354
spec 23108 5 23109
spec 23078 127 23110
spec 23061 1 23111
imp 7525 2948
= 22581 490
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 12456 23118
imp 23119 89
imp 7532 23120
imp 23121 89
imp 23113 23122
imp 23123 89
imp 23124 16841
spec 22353 142 22354
spec 23125 5 23126
mp 1379 23127 3354
mp 23052 23112 23128
+ 490 7885
= 16825 23130
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 16802 16832
imp 23137 23138
+ 636 8249
= 23140 16481
imp 23141 89
all 23142
imp 23143 89
imp 23144 89
all 23145
imp 23146 89
= 23140 16810
imp 23148 89
all 23149
imp 23150 89
imp 23151 89
all 23152
imp 23153 89
imp 16817 23154
imp 23147 23155
all 23156
spec 23108 127 23109
spec 23157 17 23158
spec 23139 1 23159
mp 1403 23160 3354
= 16517 1396
imp 23162 89
all 23163
imp 23164 89
imp 23165 89
all 23166
imp 23167 89
= 16833 16461
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 16674 23175
spec 16852 1 16853
spec 23176 17 23177
imp 7525 1028
= 22581 142
imp 23180 89
all 23181
imp 23182 89
imp 23183 89
imp 12456 23184
imp 23185 89
imp 7532 23186
imp 23187 89
imp 23179 23188
imp 23189 89
= 16833 23130
imp 23191 89
all 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23190 23197
spec 16547 142 16548
spec 23198 1 23199
mp 1392 23200 3354
mp 23168 23178 23201
mp 22303 23161 23202
mp 16659 23129 23203
mp 22296 23045 23204
mp 1376 3354 3354
intro 23206
intro 23207
mp 1378 3354 23208
intro 23209
dne 23210
= 0 142
imp 23212 89
= 2 490
imp 23214 89
all 23215
imp 23216 89
spec 5490 142 5491
spec 112 142 3354
mp 23217 23218 23219
subst 206 0 142 3354 5527
mp 1361 3354 23221
intro 23222
mp 23213 23220 23223
mp 1367 23211 23224
mp 629 3354 3354
intro 23226
intro 23227
mp 1374 23225 23228
intro 23229
dne 23230
mp 629 23205 23231
mp 1389 3354 3354
intro 23233
intro 23234
mp 1391 3354 23235
intro 23236
dne 23237
mp 1367 23238 23224
mp 1186 3354 3354
intro 23240
intro 23241
mp 1387 23239 23242
intro 23243
dne 23244
mp 1186 23232 23245
mp 119 3354 23246
intro 23247
mp 1380 3354 3354
intro 23249
intro 23250
mp 1391 3354 23251
intro 23252
dne 23253
mp 1361 23254 3354
subst 1068 1 17 23255 3391
+ 490 1344
+ 142 48
= 23257 23258
imp 23259 89
all 23260
imp 23261 89
imp 23262 89
all 23263
imp 23264 89
imp 23265 17518
imp 17518 23265
imp 23267 89
imp 23266 23268
+ 292 1344
= 23270 1346
imp 23271 89
all 23272
imp 23273 89
imp 23274 89
all 23275
imp 23276 89
imp 23277 7308
imp 7308 23277
imp 23279 89
imp 23278 23280
imp 23281 89
spec 1359 127 3354
spec 23282 17 23283
mp 23266 3354 3354
intro 23285
intro 23286
mp 23269 23284 23287
intro 23288
dne 23289
+ 292 69
= 23291 16783
imp 23292 89
all 23293
imp 23294 89
imp 23295 89
all 23296
imp 23297 89
subst 23298 142 0 3354 3354
mp 23265 23290 23299
subst 7308 17 1 23256 23300
mp 1363 3354 3354
intro 23302
intro 23303
mp 1378 3354 23304
intro 23305
dne 23306
mp 1361 23307 3354
subst 1193 127 1 23301 23308
mp 119 3354 23309
intro 23310
mp 15814 23248 23311
intro 23312
dne 23313
intro 23314
mp 1404 3354 23315
= 22289 1396
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
= 1394 16880
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
= 16825 16888
imp 23331 89
all 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 23031 16832
imp 23337 23338
spec 23157 5 23158
spec 23339 17 23340
= 16833 16888
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 23031 23348
spec 16852 5 16853
spec 23349 127 23350
mp 23052 23351 23128
mp 23330 23341 23352
subst 1047 5 1 3354 3782
subst 23197 1 5 23354 23201
mp 23323 23353 23355
intro 23356
mp 1405 23316 23357
intro 23358
intro 23359
intro 23360
gen 23361
gen 23362
gen 23363
gen 23364
gen 23365
mp 1415 23023 23366
intro 23367
+ 142 9230
= 23369 1
= 1345 1
= 1345 128
refl 1346
law 23373
subst 23372 48 0 10598 23374
subst 23371 4370 17 4521 23375
subst 23370 1346 17 23376 3354
= 1 23369
= 23369 143
refl 1345
law 23380
subst 23379 1344 0 10593 23381
subst 23370 5003 127 20953 23382
subst 23378 1345 127 23383 23381
subst 7308 1345 17 23377 23384
mp 17518 3354 23385
intro 23386
gen 23387
mp 1349 3354 23388
intro 23389
dne 23390
mp 37 3354 23391
intro 23392
gen 23393
mp 1352 3354 23394
intro 23395
dne 23396
intro 23397
mp 1354 3354 23398
+ 142 1344
= 23400 1346
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
all 23405
imp 23406 89
+ 17 1344
= 23408 1346
imp 23409 89
all 23410
imp 23411 89
imp 23412 89
all 23413
imp 23414 89
spec 1342 0 3354
spec 23415 5 23416
subst 23407 5 1 3354 23417
intro 23418
mp 1355 23399 23419
intro 23420
gen 23421
gen 23422
mp 1360 23368 23423
intro 23424
+ 5 11947
+ 5 70
= 23426 23427
imp 23428 89
all 23429
imp 23430 89
spec 1339 0 3354
+ 1 11946
= 23433 23433
spec 23429 0 3354
refl 23433
law 23436
mp 23434 23435 23437
intro 23438
mp 23431 23432 23439
intro 23440
gen 23441
gen 23442
mp 1343 23425 23443
intro 23444
= 23140 16897
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
+ 804 23079
+ 292 8008
= 23453 23454
imp 23455 89
all 23456
imp 23457 89
imp 23458 89
all 23459
imp 23460 89
* 804 148
+ 636 23462
= 23463 16897
imp 23464 89
all 23465
imp 23466 89
spec 23459 150 3354
* 636 150
+ 292 23469
* 636 25
+ 142 23471
= 23470 23472
spec 23465 25 3354
= 23463 1
+ 292 16921
+ 23476 8293
* 804 142
+ 636 23478
* 804 17
+ 23479 23480
= 23481 1
+ 490 17078
+ 23483 8293
+ 292 8573
+ 23485 23480
= 23486 1
+ 16460 17078
+ 292 23480
+ 23489 8573
= 23490 1
+ 16888 17078
+ 22635 8573
= 23493 1
+ 17057 142
+ 8217 23495
* 804 150
+ 490 23497
= 1 23498
= 23498 1
+ 8217 17057
+ 142 23501
* 5 804
* 127 804
+ 23503 23504
+ 490 23505
= 23506 1
+ 142 17057
+ 8217 23508
+ 490 23504
+ 23503 23510
+ 23503 1
= 23511 23512
spec 4925 17057 4926
refl 23509
law 23515
subst 23513 23508 23495 23514 23516
+ 490 23512
+ 23503 4037
= 23518 23519
spec 4987 8217 4988
spec 23520 17057 23521
subst 23507 23509 23496 23517 23522
= 23498 4037
= 23497 1
* 636 42
* 804 1296
= 23527 1
+ 7885 17078
+ 8249 8573
= 23530 1
+ 8217 17078
+ 23503 8573
= 23533 23512
* 1 804
= 7913 23535
spec 66 636 3354
spec 23536 17 23537
refl 23532
law 23539
subst 23534 17078 17057 23538 23540
+ 1 8573
= 23530 23542
spec 23536 1 23537
refl 23529
law 23545
subst 23543 7885 8217 23544 23546
subst 23531 23532 23501 23541 23547
* 804 8
+ 8249 7913
= 23549 23550
* 837 8
+ 23079 8008
= 23552 23553
all 23554
spec 74 636 3354
spec 23555 1 23556
spec 23551 17 23557
subst 23528 23529 23501 23548 23558
= 23497 7913
spec 4996 1 4997
refl 23471
law 23562
subst 23560 25 42 23561 23563
subst 23525 23526 23501 23559 23564
refl 23472
law 23566
subst 23524 23471 23501 23565 23567
subst 23500 23502 23496 23523 23568
subst 23499 23472 23496 23569 23567
+ 8217 142
+ 23571 17057
+ 23503 490
+ 23573 23504
= 23574 1
+ 23573 1
= 23576 23519
* 17 837
+ 23578 5
+ 23579 1
+ 23578 8
= 23580 23581
all 23582
spec 23 8217 3354
spec 23583 142 23584
spec 23577 17057 23585
subst 23575 23509 23496 23517 23586
+ 23571 17078
+ 23573 8573
= 23589 23576
refl 23588
law 23591
subst 23590 17078 17057 23538 23592
= 23493 23542
= 22635 1
+ 142 8217
spec 4925 8217 4926
= 22635 4037
refl 16888
law 23599
subst 23598 7885 8217 23544 23600
subst 23595 23596 23571 23597 23601
refl 23492
law 23603
subst 23594 16888 23571 23602 23604
subst 23494 23588 23572 23593 23605
subst 23494 23572 23496 23587 23606
subst 23494 23496 23472 23570 23607
= 23490 23542
refl 23488
law 23610
subst 23609 16460 16888 3354 23611
subst 23491 23492 23472 23608 23612
+ 17057 490
+ 16954 23614
= 1 23490
+ 16954 490
+ 23617 17057
* 17 804
+ 23619 292
+ 23620 23504
= 23621 1
+ 490 17057
+ 16954 23623
+ 292 23504
+ 23619 23625
+ 23619 1
= 23626 23627
+ 1 292
= 4984 23629
spec 15 490 3354
spec 23630 17057 23631
refl 23624
law 23633
subst 23628 23623 23614 23632 23634
+ 23620 1
+ 23619 4984
= 23636 23637
* 127 837
+ 23639 5
+ 23640 1
+ 23639 8
= 23641 23642
all 23643
spec 23 16954 3354
spec 23644 490 23645
spec 23638 17057 23646
subst 23622 23624 23615 23635 23647
+ 23617 17078
+ 23620 8573
= 23650 23636
refl 23649
law 23652
subst 23651 17078 17057 23538 23653
= 23489 1
+ 490 16954
spec 23630 16954 23631
= 23489 4984
spec 23536 5 23537
refl 16460
law 23660
subst 23658 8293 16954 23659 23661
subst 23655 23656 23617 23657 23662
subst 23609 16460 23617 23663 23611
subst 23491 23649 23618 23654 23664
subst 23491 23618 23615 23648 23665
subst 23616 23488 23615 23666 23611
+ 23614 16954
+ 23504 292
+ 23669 23619
= 23670 1
+ 17057 23617
+ 23504 23627
+ 23504 1
+ 23619 23674
= 23673 23675
* 142 837
+ 23677 8
+ 23677 1
+ 5 23679
= 23678 23680
all 23681
spec 34 17057 3354
spec 23682 16954 23683
spec 23676 490 23684
+ 17057 23656
+ 292 23619
+ 23504 23687
= 23688 23674
refl 23686
law 23690
subst 23689 23656 23617 23657 23691
+ 23669 1
+ 23504 4984
= 23693 23694
+ 23677 5
+ 23696 1
= 23697 23678
all 23698
spec 23 17057 3354
spec 23699 490 23700
spec 23695 16954 23701
subst 23671 23686 23672 23692 23702
subst 23671 23672 23615 23685 23703
+ 23614 8293
+ 23669 23480
= 23706 23693
refl 23705
law 23708
subst 23707 8293 16954 23659 23709
+ 1 23480
= 23486 23711
= 23485 1
= 23485 4984
refl 23483
law 23715
subst 23714 17078 17057 23538 23716
subst 23713 23623 23614 23632 23717
refl 23484
law 23719
subst 23712 23483 23614 23718 23720
subst 23487 23705 23668 23710 23721
subst 23487 23668 23615 23704 23722
subst 23487 23615 23488 23667 23723
subst 23487 23488 23472 23613 23724
= 23481 23711
refl 23477
law 23727
subst 23726 23476 23483 3354 23728
subst 23482 23484 23472 23725 23729
+ 7087 292
+ 16954 23731
= 1 23481
+ 23731 16954
+ 7173 636
+ 23735 23619
= 23736 1
+ 16954 292
+ 7087 23738
+ 7173 23627
+ 7173 1
+ 23619 23741
= 23740 23742
+ 7065 8
+ 7065 1
+ 5 23745
= 23744 23746
all 23747
spec 34 7087 3354
spec 23748 16954 23749
spec 23743 292 23750
+ 292 16954
+ 7087 23752
+ 636 23619
+ 7173 23754
= 23755 23741
+ 1 636
= 5089 23757
spec 15 292 3354
spec 23758 16954 23759
refl 23753
law 23761
subst 23756 23752 23738 23760 23762
+ 23735 1
+ 7173 5089
= 23764 23765
+ 7065 5
+ 23767 1
= 23768 23744
all 23769
spec 23 7087 3354
spec 23770 292 23771
spec 23766 16954 23772
subst 23737 23753 23739 23763 23773
subst 23737 23739 23732 23751 23774
+ 23731 8293
+ 23735 23480
= 23777 23764
refl 23776
law 23779
subst 23778 8293 16954 23659 23780
= 23479 1
+ 292 7087
spec 23758 7087 23759
= 23479 5089
spec 23536 127 23537
refl 23476
law 23787
subst 23785 16921 7087 23786 23788
subst 23782 23783 23731 23784 23789
subst 23726 23476 23731 23790 23728
subst 23482 23776 23734 23781 23791
subst 23482 23734 23732 23775 23792
subst 23733 23477 23732 23793 23728
+ 16954 7087
+ 292 23795
+ 23619 7173
+ 636 23797
= 23798 1
+ 16954 23783
+ 636 7173
+ 23619 23801
= 23802 23627
refl 23800
law 23804
subst 23803 23783 23731 23784 23805
+ 636 23627
+ 23619 5089
= 23807 23808
+ 804 8
+ 5 17919
= 23810 23811
all 23812
spec 34 292 3354
spec 23813 16954 23814
spec 23809 7087 23815
subst 23799 23800 23732 23806 23816
= 23463 5089
= 23462 1
* 636 1296
* 804 1234
= 23821 1
+ 8293 16921
+ 23480 23478
= 23824 1
+ 16954 16921
+ 23619 23478
= 23827 23627
refl 23826
law 23829
subst 23828 16921 7087 23786 23830
+ 1 23478
= 23824 23832
refl 23823
law 23834
subst 23833 8293 16954 23659 23835
subst 23825 23826 23795 23831 23836
* 804 25
+ 23480 7913
= 23838 23839
spec 23555 5 23556
spec 23840 127 23841
subst 23822 23823 23795 23837 23842
= 23462 7913
spec 5233 5 5234
refl 23469
law 23846
subst 23844 150 1296 23845 23847
subst 23819 23820 23795 23843 23848
refl 23470
law 23850
subst 23818 23469 23795 23849 23851
subst 23475 23796 23732 23817 23852
subst 23475 23732 23477 23794 23853
subst 23475 23477 23472 23730 23854
mp 23473 23474 23855
intro 23856
mp 23467 23468 23857
intro 23858
mp 23461 3354 23859
intro 23860
gen 23861
mp 16891 3354 23862
intro 23863
dne 23864
mp 23452 3354 23865
intro 23866
gen 23867
mp 16894 3354 23868
intro 23869
dne 23870
mp 23337 3354 23871
intro 23872
gen 23873
mp 1251 3354 23874
intro 23875
dne 23876
mp 23330 3354 23877
intro 23878
gen 23879
mp 1254 3354 23880
intro 23881
dne 23882
intro 23883
intro 23884
gen 23885
gen 23886
gen 23887
gen 23888
mp 1333 23445 23889
intro 23890
= 779 11501
imp 23892 89
all 23893
imp 23894 89
imp 23895 136
imp 1327 23896
+ 5 490
= 184 23898
imp 23899 89
all 23900
imp 23901 89
imp 23902 123
imp 22296 23903
all 23904
spec 1304 17 3354
spec 23905 5 23906
spec 23897 1 23907
mp 1159 23908 3354
= 128 1296
imp 23910 89
all 23911
imp 23912 89
imp 749 5175
imp 20558 23914
spec 17936 17 17937
spec 23915 42 23916
mp 854 23917 3354
spec 23911 1 3354
mp 9962 23919 23561
intro 23920
mp 23913 23918 23921
mp 1300 23909 23922
mp 123 7014 23923
= 7 1237
imp 23925 89
all 23926
imp 23927 89
= 184 11501
imp 23929 89
all 23930
imp 23931 89
imp 23932 123
imp 1320 23933
spec 23905 1 23906
spec 23934 5 23935
= 22418 16441
imp 23937 89
all 23938
imp 23939 89
imp 23940 89
all 23941
imp 23942 89
imp 1327 23943
= 16517 16880
imp 23945 89
all 23946
imp 23947 89
imp 23948 89
all 23949
imp 23950 89
imp 22296 23951
all 23952
spec 1171 17 3354
spec 23953 5 23954
spec 23944 1 23955
mp 1159 23956 3354
mp 1168 23936 23957
= 128 1237
imp 23959 89
all 23960
imp 23961 89
spec 16231 10138 16232
mp 541 23963 3354
= 18 10138
spec 23960 5 3354
spec 4996 5 4997
mp 23965 23966 23967
intro 23968
mp 23962 23964 23969
mp 23928 23958 23970
mp 219 23924 23971
intro 23972
intro 23973
intro 23974
gen 23975
gen 23976
gen 23977
mp 1311 23891 23978
intro 23979
+ 1296 1
= 23981 17
imp 23982 89
all 23983
imp 23984 89
= 779 1234
imp 23986 89
all 23987
imp 23988 89
+ 1234 1
= 23990 5
imp 23991 89
all 23992
imp 23993 89
imp 23994 5175
imp 23989 23995
spec 17936 42 17937
spec 23996 5 23997
mp 1300 23998 3354
imp 201 23994
imp 1320 24000
+ 17 490
+ 24002 1
= 24003 5
imp 24004 89
all 24005
imp 24006 89
imp 201 24007
imp 22296 24008
all 24009
spec 1294 17 3354
spec 24010 1 24011
spec 24001 5 24012
mp 1168 24013 23957
mp 215 20611 3354
mp 249 24014 24015
mp 23985 23999 24016
mp 20615 20616 24017
intro 24018
dne 24019
intro 24020
intro 24021
gen 24022
gen 24023
gen 24024
mp 1305 23980 24025
intro 24026
imp 5175 136
imp 5060 24028
imp 123 749
imp 4605 24030
all 24031
spec 140 5 3354
spec 24032 6 24033
spec 24029 1 24034
mp 21182 24035 21196
mp 201 24036 3354
= 5269 17
imp 24038 89
all 24039
imp 24040 89
= 174 17
imp 24042 89
all 24043
imp 24044 89
= 5269 150
imp 24046 89
all 24047
imp 24048 89
+ 10100 1
= 24050 148
imp 24051 89
all 24052
imp 24053 89
= 149 5
imp 24055 89
all 24056
imp 24057 89
= 24050 5
imp 24059 89
all 24060
imp 24061 89
imp 24058 24062
imp 24054 24063
+ 490 292
+ 24065 1
= 24066 17
imp 24067 89
all 24068
imp 24069 89
= 24066 5
imp 24071 89
all 24072
imp 24073 89
imp 123 24074
imp 24070 24075
all 24076
spec 140 1237 3354
spec 24077 25 24078
spec 24064 5 24079
= 24050 4934
imp 24081 89
all 24082
imp 24083 89
imp 4041 24084
imp 5064 24085
+ 4042 1
= 24087 593
imp 24088 89
all 24089
imp 24090 89
imp 123 24091
imp 5068 24092
all 24093
= 5080 150
imp 24095 89
all 24096
imp 24097 89
imp 123 24098
imp 20417 24099
all 24100
all 24101
spec 159 17 3354
spec 24102 17 24103
spec 24094 127 24104
spec 24086 1 24105
mp 16112 24106 20431
imp 207 4041
imp 7565 24108
spec 1232 127 3354
spec 24109 1 24110
mp 1847 24111 19017
mp 207 24112 3354
mp 749 24107 24113
mp 24049 24080 24114
= 150 1
imp 24116 24058
spec 125 25 3354
spec 24117 5 24118
mp 120 24119 3354
mp 24045 24115 24120
intro 24121
imp 17653 89
imp 17933 24123
spec 204 17 3354
spec 24124 5 24125
mp 5171 24126 3354
= 5003 1
= 5003 128
subst 24129 0 1 5520 11065
subst 24128 25 5 3354 24130
subst 17653 4370 5 24131 11066
mp 37 24127 24132
intro 24133
mp 207 24122 24134
mp 24041 3354 24135
intro 24136
gen 24137
mp 122 24037 24138
intro 24139
dne 24140
intro 24141
intro 24142
gen 24143
gen 24144
gen 24145
mp 1295 24027 24146
intro 24147
imp 22673 1847
spec 1147 17 3354
spec 24149 1 24150
+ 1269 1149
+ 5003 1151
= 24152 24153
imp 24154 89
all 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
+ 1237 1235
+ 4370 1238
= 24161 24162
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
all 24167
imp 24168 89
= 1312 22510
imp 24170 89
all 24171
imp 24172 89
imp 24173 89
all 24174
imp 24175 89
imp 24169 24176
+ 1234 1393
+ 1237 1395
= 24178 24179
imp 24180 89
all 24181
imp 24182 89
imp 24183 89
all 24184
imp 24185 89
imp 24186 16887
all 24187
+ 1234 8293
+ 1237 7885
= 24189 24190
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
= 23024 16461
imp 24198 89
all 24199
imp 24200 89
imp 24201 89
all 24202
imp 24203 89
imp 24197 24204
all 24205
all 24206
spec 1259 17 3354
spec 24207 1 24208
spec 24188 0 24209
spec 24177 5 24210
+ 2413 1235
= 24212 1313
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
all 24217
imp 24218 89
spec 23944 8 23955
mp 1277 24220 3354
subst 23943 8 8 11989 24221
subst 24219 5 4526 4535 24222
mp 24160 24211 24223
mp 22414 24151 24224
intro 24225
mp 1278 3354 24226
= 24152 1161
imp 24228 89
all 24229
imp 24230 89
imp 24231 89
all 24232
imp 24233 89
+ 2413 1238
= 22418 24235
imp 24236 89
all 24237
imp 24238 89
imp 24239 89
all 24240
imp 24241 89
imp 24219 24242
spec 23953 8 23954
spec 24243 5 24244
+ 20949 1238
= 22418 24246
imp 24247 89
all 24248
imp 24249 89
imp 24250 89
all 24251
imp 24252 89
imp 24176 24169
imp 16887 24186
all 24255
imp 24204 24197
all 24257
all 24258
spec 1264 17 3354
spec 24259 1 24260
spec 24256 0 24261
spec 24254 5 24262
spec 22674 1 22675
mp 1122 24264 3354
mp 22414 24263 24265
subst 24253 8 8 11989 24266
subst 24219 4526 5 4532 24267
mp 24234 24245 24268
intro 24269
mp 1279 24227 24270
intro 24271
gen 24272
gen 24273
gen 24274
mp 1285 24148 24275
intro 24276
= 1150 22407
imp 24278 89
all 24279
imp 24280 89
imp 24281 89
all 24282
imp 24283 89
* 127 0
+ 17 24285
= 24286 1134
imp 24287 89
all 24288
imp 24289 89
spec 24282 0 3354
= 23426 16564
spec 24288 1 3354
= 24286 1
= 163 1
+ 0 163
= 1 24296
= 24296 1
+ 0 8325
spec 3 8325 3354
= 24296 2
refl 16564
law 24302
subst 24301 70 8325 12855 24303
subst 24298 24299 8325 24300 24304
subst 24297 16564 8325 24305 24303
subst 24295 8325 16564 24306 12855
subst 15561 70 5 3354 15563
subst 1193 70 16564 24307 24308
= 24286 25
mul0 17
law 24311
refl 23426
law 24313
subst 24310 11947 0 24312 24314
subst 24294 4526 5 4532 24315
subst 24294 5 16564 24309 24316
mp 24292 24293 24317
intro 24318
mp 24290 24291 24319
intro 24320
mp 24284 3354 24321
intro 24322
gen 24323
mp 1144 3354 24324
intro 24325
dne 24326
intro 24327
gen 24328
gen 24329
mp 1268 24277 24330
intro 24331
+ 4904 1393
+ 5257 1395
= 24333 24334
imp 24335 89
all 24336
imp 24337 89
imp 24338 89
all 24339
imp 24340 89
+ 142 292
+ 24342 8293
+ 10100 7885
= 24343 24344
imp 24345 89
all 24346
imp 24347 89
imp 24348 89
all 24349
imp 24350 89
+ 4904 15354
= 24352 24334
imp 24353 89
all 24354
imp 24355 89
spec 24349 5 3354
spec 24354 1 3354
= 24352 1
+ 17 1247
+ 127 16925
= 24361 1
+ 17 1248
+ 127 16449
= 24364 1
+ 7309 1237
+ 5257 1393
= 1 24367
= 24367 1
+ 1237 7309
+ 5257 17055
= 24371 1
+ 7309 127
+ 17 24373
+ 17055 1
+ 127 24375
+ 17055 128
= 24376 24377
spec 4915 7309 4916
spec 24378 127 24379
+ 127 7309
+ 17 24381
+ 142 17055
+ 127 24383
= 24384 128
spec 5233 7309 5234
refl 24382
law 24387
subst 24385 24381 24373 24386 24388
spec 5271 7309 5272
subst 24372 24382 24374 24389 24390
subst 24372 24374 24366 24380 24391
= 24367 5269
refl 1239
law 24394
subst 24393 1238 7309 8995 24395
subst 24369 24370 24366 24392 24396
subst 24368 1239 24366 24397 24395
= 24364 128
= 16449 143
subst 24400 1238 7309 8995 17035
subst 16927 24381 24373 24386 24401
refl 24363
law 24403
subst 24399 1248 24373 24402 24404
subst 24365 24374 24366 24380 24405
subst 24365 24366 1239 24398 24406
= 24361 128
refl 24360
law 24409
subst 24408 1247 1248 3354 24410
subst 24362 24363 1239 24407 24411
* 5 490
+ 24413 1234
= 1 24361
+ 24413 142
+ 17 24416
+ 16932 1
+ 127 24418
+ 16932 128
= 24419 24420
spec 4915 24413 4916
spec 24421 142 24422
+ 142 24413
spec 4925 24413 4926
= 16925 4037
spec 8262 5 8263
refl 1247
law 24428
subst 24426 1235 24413 24427 24429
subst 16926 24424 24416 24425 24430
subst 24408 1247 24416 24431 24410
subst 24362 24417 24414 24423 24432
subst 24415 24360 24414 24433 24410
+ 1234 24413
+ 4904 16932
= 24436 1
+ 17 24424
+ 490 16932
+ 127 24439
= 24440 128
refl 24438
law 24442
subst 24441 24424 24416 24425 24443
spec 4933 24413 4939
subst 24437 24438 24417 24444 24445
subst 24437 24417 24414 24423 24446
= 24352 4931
refl 1236
law 24449
subst 24448 1235 24413 24427 24450
subst 24359 24435 24414 24447 24451
subst 24359 24414 24360 24434 24452
subst 24359 24360 1239 24412 24453
mp 1240 24358 24454
intro 24455
mp 24356 24357 24456
intro 24457
mp 24351 3354 24458
intro 24459
gen 24460
mp 1251 3354 24461
intro 24462
dne 24463
mp 24341 3354 24464
intro 24465
gen 24466
mp 1254 3354 24467
intro 24468
dne 24469
intro 24470
gen 24471
gen 24472
gen 24473
gen 24474
mp 1265 24332 24475
intro 24476
= 16925 1396
imp 24478 89
all 24479
imp 24480 89
spec 23135 5 3354
spec 24479 1 3354
= 24360 24363
+ 1 16925
+ 1 16449
= 24485 24486
= 16925 16449
imp 24487 24488
+ 1 23476
= 24490 13
= 23476 5
imp 24491 24492
all 24493
spec 46 1247 3354
spec 24494 1248 24495
spec 24489 17 24496
= 1 24364
subst 24498 24363 24366 24406 24404
subst 24369 24366 24363 24499 24397
subst 24359 1239 24363 24500 3354
= 1 24352
subst 24502 1236 24414 24452 24450
subst 24362 24414 1236 24503 24433
subst 24362 1236 24363 24501 24504
mp 24484 24497 24505
mp 1249 24483 24506
intro 24507
mp 24481 24482 24508
intro 24509
mp 23137 3354 24510
intro 24511
gen 24512
mp 1242 3354 24513
intro 24514
dne 24515
mp 1403 3354 24516
intro 24517
gen 24518
mp 1245 3354 24519
intro 24520
dne 24521
intro 24522
gen 24523
gen 24524
gen 24525
gen 24526
mp 1260 24477 24527
intro 24528
+ 163 1
= 24530 17
imp 24531 89
all 24532
imp 24533 89
= 128 163
imp 24535 89
all 24536
imp 24537 89
= 143 161
imp 24539 89
all 24540
imp 24541 89
= 162 5
imp 24543 89
all 24544
imp 24545 89
imp 24546 749
imp 24542 24547
all 5139
spec 140 17 3354
spec 24549 70 24550
spec 24548 5 24551
= 143 1149
imp 24553 89
all 24554
imp 24555 89
imp 370 24556
spec 400 17 3354
spec 24557 1 24558
mp 370 24559 18456
mp 24538 24552 24560
imp 24295 24546
spec 125 70 3354
spec 24562 5 24563
mp 1142 24564 3354
mp 24534 24561 24565
intro 24566
= 163 379
subst 24568 1 0 3354 15563
subst 24295 11947 0 24312 24569
subst 1193 70 0 24570 24308
mp 995 3354 24571
intro 24572
mp 207 24567 24573
mp 132 3354 24574
intro 24575
gen 24576
mp 1144 3354 24577
intro 24578
dne 24579
intro 24580
intro 24581
gen 24582
gen 24583
mp 1233 24529 24584
intro 24585
= 24530 142
imp 24587 89
imp 1000 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 611 24593
imp 24594 89
imp 22448 24595
imp 24596 89
imp 24597 89
all 24598
imp 21673 89
imp 541 24600
imp 24601 89
imp 24602 89
all 24603
imp 24604 89
imp 366 24605
imp 24606 89
imp 1018 24607
imp 24608 89
imp 24609 89
all 24610
imp 24611 89
spec 1026 17 3354
spec 24612 5 24613
= 1150 22431
imp 24615 89
all 24616
imp 24617 89
imp 24618 89
all 24619
imp 24620 89
spec 24619 1 3354
+ 127 11947
= 23427 24623
spec 1220 0 3354
= 1133 1
+ 163 17
= 24627 1
+ 142 24285
= 1 24629
= 24629 1
= 24629 143
refl 24623
law 24633
subst 24632 11947 0 24312 24634
subst 24631 5003 127 20953 24635
subst 24630 24623 127 24636 24634
= 162 490
imp 24638 89
imp 1186 24639
imp 24640 89
imp 24641 89
all 24642
imp 24643 89
imp 485 24644
imp 24645 89
imp 22721 24646
imp 24647 89
imp 2186 2948
= 22468 490
imp 24650 89
all 24651
imp 24652 89
imp 24653 89
imp 1000 24654
imp 24655 89
imp 485 24656
imp 24657 89
imp 24649 24658
imp 24659 89
imp 24660 24587
imp 24648 24661
imp 1361 995
= 20323 292
imp 24664 89
imp 12456 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 1367 24670
imp 24671 89
imp 24663 24672
imp 24673 89
imp 1361 6325
= 1381 292
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
imp 1186 24680
imp 24681 89
imp 1367 24682
imp 24683 89
imp 24675 24684
imp 24685 89
imp 24686 1188
imp 24674 24687
all 24688
= 1001 636
imp 24690 89
imp 1000 24691
imp 24692 89
imp 24693 89
all 24694
imp 24695 89
imp 611 24696
imp 24697 89
imp 996 24698
imp 24699 89
imp 994 7542
= 1030 636
imp 24702 89
all 24703
imp 24704 89
imp 24705 89
imp 541 24706
imp 24707 89
imp 611 24708
imp 24709 89
imp 24701 24710
imp 24711 89
= 980 292
imp 24712 24713
imp 24700 24714
all 24715
all 24716
spec 1216 127 3354
spec 24717 17 24718
spec 24689 1 24719
spec 24662 5 24720
mp 24597 24721 3354
mp 1428 24722 3354
subst 24628 127 24623 24637 24723
+ 8325 5
= 1 24627
= 24627 42
refl 1049
law 24728
subst 24727 70 8325 12855 24729
subst 24726 1049 24725 24730 24729
+ 5 8325
spec 9962 8325 9963
= 1133 25
refl 23427
law 24735
subst 24734 70 8325 12855 24736
subst 24626 24732 24725 24733 24737
subst 24626 24725 1049 24731 24738
subst 24626 1049 24623 24724 24739
mp 24624 24625 24740
intro 24741
mp 1222 24622 24742
intro 24743
mp 24621 3354 24744
intro 24745
gen 24746
mp 24599 24614 24747
intro 24748
dne 24749
intro 24750
gen 24751
gen 24752
gen 24753
mp 1229 24586 24754
intro 24755
imp 2186 994
= 20275 490
imp 24758 89
imp 1186 24759
imp 24760 89
imp 24761 89
all 24762
imp 24763 89
imp 485 24764
imp 24765 89
imp 24757 24766
imp 24767 89
imp 24660 1005
imp 24768 24769
imp 485 24770
imp 24686 1191
imp 24674 24772
imp 1367 24773
all 24774
imp 24713 89
imp 541 24776
imp 24777 89
imp 24712 24778
imp 24700 24779
imp 611 24780
all 24781
all 24782
spec 1210 127 3354
spec 24783 17 24784
spec 24775 5 24785
spec 24771 1 24786
mp 611 24787 16251
mp 1012 24788 3354
mp 1041 24789 3354
mp 981 3354 3354
intro 24791
intro 24792
mp 983 24790 24793
intro 24794
dne 24795
mp 981 3354 24796
intro 24797
= 563 1
= 563 13
= 474 8325
subst 24801 17 0 3354 15305
subst 20346 1344 0 10593 24802
refl 980
law 24804
subst 24800 69 0 24803 24805
subst 24799 2 1 11986 24806
subst 24799 1 127 23001 24807
mp 981 3354 24808
intro 24809
mp 2237 24798 24810
intro 24811
dne 24812
intro 24813
intro 24814
gen 24815
gen 24816
gen 24817
gen 24818
mp 1217 24756 24819
intro 24820
mp 1009 3354 3354
intro 24822
intro 24823
mp 1011 3354 24824
intro 24825
dne 24826
mp 611 24827 3354
= 563 142
imp 24829 89
imp 2192 24830
imp 24831 89
+ 7516 1
= 24833 292
imp 24834 89
imp 12456 24835
imp 24836 89
imp 2187 89
imp 17653 24838
+ 1177 5
= 24840 490
imp 24841 89
imp 629 24842
imp 24843 89
+ 7516 17
= 24845 292
imp 24846 89
imp 23035 24847
imp 24848 89
imp 22803 22848
imp 24849 24850
= 676 636
imp 24852 89
all 24853
imp 24854 89
+ 2992 127
= 24856 636
imp 24857 89
imp 24855 24858
imp 24859 89
= 490 5
imp 24861 24123
imp 24862 89
imp 22823 24863
imp 24860 24864
all 24865
+ 7466 17
= 24867 804
imp 24868 89
imp 17918 24869
imp 24870 89
= 292 5
imp 24872 1194
imp 24873 89
imp 22845 24874
imp 24871 24875
all 24876
all 24877
spec 22875 127 22891
spec 24878 5 24879
spec 24866 1 24880
spec 24851 17 24881
mp 24844 24882 3354
mp 22778 24883 3354
mp 2187 3354 3354
intro 24885
intro 24886
mp 24839 24884 24887
intro 24888
dne 24889
subst 24837 5 17 24890 3354
intro 24891
mp 22778 24892 22907
mp 1182 3354 24893
intro 24894
gen 24895
mp 22772 3354 24896
intro 24897
dne 24898
intro 24899
mp 22773 24900 22921
intro 24901
mp 2192 24902 22929
intro 24903
mp 485 22941 3354
mp 22776 24904 24905
intro 24906
mp 1002 3354 3354
intro 24908
intro 24909
mp 1004 3354 24910
intro 24911
dne 24912
mp 1002 24907 24913
intro 24914
mp 1000 3354 3354
intro 24916
intro 24917
mp 1004 3354 24918
intro 24919
dne 24920
mp 1000 24915 24921
intro 24922
mp 1005 24923 3354
mp 24832 3354 24924
intro 24925
gen 24926
mp 1007 24828 24927
intro 24928
dne 24929
intro 24930
intro 24931
intro 24932
gen 24933
gen 24934
gen 24935
gen 24936
mp 1211 24821 24937
intro 24938
= 490 208
imp 24940 89
all 24941
spec 463 142 3354
spec 22376 142 22377
mp 22370 24944 22382
intro 22905
intro 24946
mp 1181 3354 24947
intro 24948
dne 24949
mp 1176 24945 24950
mp 1367 24943 24951
= 142 17
imp 1192 89
imp 24953 24954
imp 24955 89
= 676 6
imp 24957 89
all 24958
imp 24959 89
* 208 142
+ 24961 127
= 24962 292
imp 24963 89
imp 24960 24964
imp 24965 89
+ 10636 5
= 24967 292
imp 24968 89
imp 188 24969
imp 24970 89
= 128 490
imp 24972 89
all 24973
imp 24974 89
= 8 292
imp 24976 89
all 24977
imp 24978 89
imp 24979 22824
imp 5147 24980
spec 229 142 3354
spec 24981 17 24982
+ 10641 17
= 24984 636
+ 58 142
= 24986 636
imp 24987 489
imp 24985 24988
imp 20169 24989
= 676 424
imp 24991 89
all 24992
imp 24993 89
* 183 5
+ 24995 127
= 24996 804
* 183 1
+ 24998 490
= 24999 804
imp 25000 219
imp 24997 25001
imp 24994 25002
all 25003
= 4059 675
imp 25005 89
all 25006
imp 25007 89
+ 3842 142
= 25009 837
= 701 837
imp 25011 219
imp 25010 25012
imp 25008 25013
all 25014
all 25015
= 683 2363
= 686 2363
imp 25018 219
imp 25017 25019
imp 681 25020
all 25021
all 25022
all 25023
= 683 2523
= 686 2523
imp 25026 219
imp 25025 25027
imp 681 25028
all 25029
all 25030
all 25031
all 25032
spec 695 292 3354
spec 25033 1 25034
spec 25024 5 25035
spec 25016 127 25036
spec 25004 17 25037
spec 24990 142 25038
mp 188 25039 3354
mp 24968 25040 3354
mp 24963 25041 3354
mp 20322 24983 25042
= 4059 183
imp 25044 89
all 25045
imp 25046 89
* 6 490
+ 25048 142
= 25049 636
+ 58 17
= 25051 636
imp 25052 24979
imp 25050 25053
imp 25047 25054
= 7127 424
imp 25056 89
all 25057
imp 25058 89
+ 24995 490
= 25060 804
+ 24998 127
= 25062 804
imp 25063 219
imp 25061 25064
imp 25059 25065
all 25066
= 8375 675
imp 25068 89
all 25069
imp 25070 89
+ 3842 292
= 25072 837
imp 25073 25012
imp 25071 25074
all 25075
all 25076
spec 25024 127 25035
spec 25077 5 25078
spec 25067 142 25079
spec 25055 17 25080
mp 24960 25081 3354
mp 24963 25082 3354
mp 24968 25083 3354
mp 24975 25043 25084
mp 24953 3354 25085
+ 24961 5
= 24962 25087
= 5232 42
imp 25089 24953
= 4924 13
imp 25091 24861
all 25092
spec 46 127 3354
spec 25093 5 25094
spec 25090 24961 25095
= 25049 1
= 636 1
= 24984 25051
subst 6325 142 17 25085 9937
refl 24967
law 25101
subst 25099 17 142 25100 25102
= 1 24984
subst 25104 24967 292 3354 25102
subst 25098 24967 25087 25103 25105
subst 25097 292 25087 25106 3354
mp 25088 25096 25107
mp 1192 25086 25108
intro 25109
intro 25110
mp 24968 3354 3354
intro 25112
intro 25113
mp 24970 3354 25114
intro 25115
dne 25116
mp 24968 25111 25117
intro 25118
mp 188 3354 3354
intro 25120
intro 25121
mp 24970 3354 25122
intro 25123
dne 25124
mp 188 25119 25125
intro 25126
+ 9929 17
= 25128 636
imp 25129 89
imp 5175 25130
imp 25131 89
subst 25132 490 208 3354 3354
mp 24971 25127 25133
intro 25134
mp 24963 3354 3354
intro 25136
intro 25137
mp 24965 3354 25138
intro 25139
dne 25140
mp 24963 25135 25141
intro 25142
mp 24960 3354 3354
intro 25144
intro 25145
mp 24965 3354 25146
intro 25147
dne 25148
mp 24960 25143 25149
intro 25150
+ 7309 142
= 25152 636
imp 25153 89
imp 20005 25154
imp 25155 89
subst 25156 490 208 3354 3354
mp 24966 25151 25157
mp 24956 3354 25158
intro 25159
gen 25160
mp 24942 24952 25161
intro 25162
dne 25163
intro 25164
intro 25165
gen 25166
gen 25167
gen 25168
gen 25169
gen 25170
gen 25171
mp 1204 24939 25172
intro 25173
spec 16455 1 3354
= 1152 1150
spec 16443 5 3354
+ 142 11723
= 1 25178
refl 1150
law 25180
subst 25179 1150 1152 3354 25181
mp 25176 25177 25182
intro 25183
mp 16445 25175 25184
intro 25185
mp 16457 3354 25186
intro 25187
gen 25188
mp 1155 3354 25189
intro 25190
dne 25191
mp 16448 3354 25192
intro 25193
gen 25194
mp 1158 3354 25195
intro 25196
dne 25197
intro 25198
gen 25199
gen 25200
gen 25201
mp 1172 25174 25202
intro 25203
+ 127 161
= 1151 25205
imp 25206 89
all 25207
imp 25208 89
= 1151 161
imp 25210 89
all 25211
imp 25212 89
= 1238 4934
imp 25214 89
all 25215
imp 25216 89
imp 25217 9844
imp 7565 25218
= 1395 18
imp 25220 89
all 25221
imp 25222 89
imp 25223 8341
imp 13646 25224
all 25225
spec 1131 127 3354
spec 25226 17 25227
spec 25219 163 25228
= 163 163
spec 25211 5 3354
refl 163
law 25232
mp 25230 25231 25233
intro 25234
mp 25213 25229 25235
= 379 1133
spec 25207 1 3354
= 1149 1
= 1 25205
refl 1133
law 25241
subst 25240 1133 1134 3354 25242
+ 0 1149
= 1 25244
= 25244 1
+ 0 9929
spec 3 9929 3354
= 25244 2
refl 1134
law 25250
subst 25249 379 9929 16033 25251
subst 25246 25247 9929 25248 25252
subst 25245 1134 9929 25253 25251
subst 25239 9929 1134 25254 16033
subst 25239 1134 1133 25243 25255
mp 25237 25238 25256
intro 25257
mp 25209 25236 25258
mp 2156 3354 25259
intro 25260
gen 25261
mp 1137 3354 25262
intro 25263
dne 25264
mp 383 3354 25265
intro 25266
gen 25267
mp 1140 3354 25268
intro 25269
dne 25270
intro 25271
gen 25272
gen 25273
mp 1148 25204 25274
intro 25275
= 379 10138
imp 25277 89
all 25278
imp 25279 89
= 1151 18
imp 25281 89
all 25282
imp 25283 89
imp 25284 1847
imp 8332 25285
= 1238 18
imp 25287 89
all 25288
imp 25289 89
imp 25290 7565
imp 9007 25291
all 25292
spec 1126 17 3354
spec 25293 1 25294
spec 25286 5 25295
mp 1122 25296 3354
subst 1847 8 13 12277 3354
mp 25280 25297 25298
intro 25299
intro 25300
gen 25301
gen 25302
gen 25303
mp 1132 25276 25304
intro 25305
= 5036 142
imp 25307 89
all 25308
imp 25309 89
spec 102 142 3354
subst 13646 0 17 12016 25311
intro 25312
= 128 0
imp 25314 89
all 25315
imp 25316 89
spec 1113 17 3354
+ 0 142
= 5269 25319
imp 25320 89
all 25321
imp 25322 89
+ 0 5
= 4935 25324
imp 25325 89
all 25326
imp 25327 89
= 143 0
imp 25329 89
all 25330
imp 25331 89
imp 25328 25332
+ 593 1
= 25334 18
imp 25335 89
all 25336
imp 25337 89
imp 25338 5137
all 25339
spec 181 17 3354
spec 25340 0 25341
spec 25333 127 25342
= 5036 25319
imp 25344 89
all 25345
imp 25346 89
= 5269 2413
imp 25348 89
all 25349
imp 25350 89
= 24050 5041
imp 25352 89
all 25353
imp 25354 89
imp 5050 24062
imp 25355 25356
+ 0 127
spec 24077 1269 24078
spec 25357 25358 25359
= 1237 1269
= 5257 1
imp 25362 24062
spec 125 1237 3354
spec 25363 1269 25364
= 1 2413
refl 1269
law 25367
subst 25366 1269 1237 5235 25368
mp 25361 25365 25369
mp 25351 25360 25370
= 143 25319
imp 25372 89
all 25373
imp 25374 89
= 5046 490
imp 25376 89
all 25377
imp 25378 89
imp 4041 5050
imp 25379 25380
+ 14488 1
= 25382 17
imp 25383 89
all 25384
imp 25385 89
= 25382 5
imp 25387 89
all 25388
imp 25389 89
imp 123 25390
imp 25386 25391
all 25392
spec 140 1269 3354
spec 25393 127 25394
spec 25381 25358 25395
mp 25310 25396 3354
= 127 25358
imp 7308 4041
spec 125 127 3354
spec 25399 25358 25400
= 1 25319
spec 3 127 3354
refl 25358
law 25404
subst 25402 25358 127 25403 25405
mp 25398 25401 25406
mp 25375 25397 25407
mp 25347 25371 25408
mp 25323 25343 25409
mp 25317 25318 25410
mp 994 25313 25411
intro 25412
= 22799 142
imp 25414 89
all 25415
imp 25416 89
= 5036 1235
imp 25418 89
all 25419
imp 25420 89
= 5046 15354
imp 25422 89
all 25423
imp 25424 89
= 20418 5
imp 25426 89
all 25427
imp 25428 89
imp 25429 5050
imp 25425 25430
spec 25393 1151 25394
spec 25431 127 25432
= 1269 1151
= 2413 1
imp 25435 5050
spec 125 1269 3354
spec 25436 1151 25437
subst 7313 1151 1269 3354 7315
mp 25434 25438 25439
mp 25421 25433 25440
= 20323 142
imp 25442 89
all 25443
imp 25444 89
= 22799 11723
imp 25446 89
all 25447
imp 25448 89
= 20418 22813
imp 25450 89
all 25451
imp 25452 89
+ 22813 1
= 25454 5
imp 25455 89
all 25456
imp 25457 89
imp 25458 25429
imp 25453 25459
+ 16921 1
= 25461 17
imp 25462 89
all 25463
imp 25464 89
= 25461 5
imp 25466 89
all 25467
imp 25468 89
imp 123 25469
imp 25465 25470
all 25471
spec 140 1151 3354
spec 25472 1149 25473
spec 25460 127 25474
= 20418 1393
imp 25476 89
all 25477
imp 25478 89
imp 123 25479
imp 5078 25480
= 5089 636
imp 25482 89
all 25483
imp 25484 89
+ 17078 1
= 25486 8293
imp 25487 89
all 25488
imp 25489 89
imp 123 25490
imp 25485 25491
all 25492
= 17919 127
imp 25494 89
all 25495
imp 25496 89
+ 23480 1
= 25498 163
imp 25499 89
all 25500
imp 25501 89
imp 123 25502
imp 25497 25503
all 25504
all 25505
spec 172 142 3354
spec 25506 142 25507
spec 25493 1 25508
spec 25481 5 25509
spec 107 142 3354
mp 5068 25510 25511
mp 219 25512 19303
mp 25449 25475 25513
= 1149 127
= 11723 1
imp 25516 25458
spec 125 1149 3354
spec 25517 127 25518
mp 25515 25519 3354
mp 25445 25514 25520
mp 25417 25441 25521
mp 25310 25413 25522
mp 6335 3354 25523
intro 25524
= 1395 142
imp 25526 89
all 25527
imp 25528 89
spec 25527 1 3354
= 16441 2413
+ 1 1393
= 25532 5232
= 1393 142
imp 25533 25534
+ 1 17078
= 25536 13
= 17078 5
imp 25537 25538
all 25539
spec 46 1238 3354
spec 25540 127 25541
spec 25535 142 25542
= 1394 1
+ 22813 1393
= 25545 1
* 292 150
= 25547 1
= 25547 1395
refl 11736
law 25550
subst 25549 25 5 3354 25551
subst 25548 1235 2413 3354 25552
= 1 25547
* 292 128
+ 22813 1395
= 25555 25556
* 636 8
+ 8293 7885
= 25558 25559
all 25560
spec 74 490 3354
spec 25561 17 25562
spec 25557 1 25563
subst 25554 11736 11737 25564 25551
subst 25546 11736 2413 25553 25565
= 1394 25532
= 1 22813
refl 11723
law 25569
subst 25568 11723 142 3354 25570
refl 16441
law 25572
subst 25567 142 11723 25571 25573
subst 25544 11737 2413 25566 25574
mp 25531 25543 25575
mp 6332 25530 25576
intro 25577
mp 25529 3354 25578
intro 25579
gen 25580
mp 122 3354 25581
intro 25582
dne 25583
mp 6335 3354 25584
intro 25585
mp 215 25525 25586
intro 25587
dne 25588
mp 6335 3354 25589
intro 25590
gen 25591
mp 11711 3354 25592
intro 25593
dne 25594
mp 8332 3354 25595
intro 25596
gen 25597
mp 382 3354 25598
intro 25599
dne 25600
intro 25601
intro 25602
gen 25603
gen 25604
gen 25605
mp 1127 25306 25606
intro 25607
spec 228 0 3366
mp 1112 25609 3354
mp 112 25610 5493
intro 25611
gen 25612
mp 1114 25608 25613
intro 25614
spec 6056 1 3354
subst 1047 5 1095 3354 3782
subst 19642 1095 5 25617 19645
mp 1100 25616 25618
intro 25619
mp 6058 3354 25620
intro 25621
gen 25622
mp 1098 3354 25623
intro 25624
dne 25625
intro 25626
mp 1104 3354 25627
spec 1829 1 3354
subst 19414 1078 5 3354 19417
subst 1193 1078 1095 19645 25630
mp 1096 25629 25631
intro 25632
mp 1831 3354 25633
intro 25634
gen 25635
mp 1102 3354 25636
intro 25637
dne 25638
intro 25639
mp 1105 25628 25640
intro 25641
gen 25642
mp 1109 25615 25643
intro 25644
spec 392 51 16224
mp 1087 3354 3354
intro 25647
intro 25648
mp 1089 3354 25649
intro 25650
dne 25651
spec 361 51 3354
mp 1073 25652 25653
mp 1077 3354 3354
intro 25655
intro 25656
mp 1085 25654 25657
intro 25658
dne 25659
mp 1077 25646 25660
mp 3365 3367 25661
mp 370 25662 18456
intro 25663
intro 25664
gen 25665
gen 25666
mp 1094 25645 25667
intro 25668
= 980 142
imp 25670 89
imp 541 25671
imp 25672 89
imp 25673 89
all 25674
imp 25675 89
imp 25676 89
all 25677
imp 25678 89
imp 370 25679
spec 992 5 3354
spec 25680 1 25681
mp 370 25682 18456
imp 1041 89
all 25684
imp 25685 89
imp 24660 89
all 25687
imp 25688 89
spec 25687 1 3354
imp 1005 24660
imp 1191 24686
all 25692
imp 24778 24712
all 25694
all 25695
spec 1045 127 3354
spec 25696 17 25697
spec 25693 5 25698
spec 25691 1 25699
mp 984 25700 3354
mp 1041 25690 25701
intro 25702
mp 25689 3354 25703
intro 25704
gen 25705
mp 986 3354 25706
intro 25707
dne 25708
mp 25686 3354 25709
intro 25710
gen 25711
mp 989 25683 25712
intro 25713
dne 25714
mp 1063 3354 25715
intro 25716
= 5 5
imp 206 25718
+ 59 17
= 25720 17
imp 25721 89
all 25722
imp 25723 89
imp 25724 89
imp 201 25725
imp 25726 89
imp 370 25727
imp 25728 89
imp 25719 25729
imp 25730 89
spec 1061 5 3354
intro 3782
mp 25719 3354 25733
spec 7533 1 7534
mp 370 25735 3354
mp 5487 25736 5520
intro 25737
dne 25738
intro 25739
mp 25728 25734 25740
intro 25741
mp 25731 25732 25742
intro 25743
mp 1063 3354 25744
intro 25745
mp 207 25717 25746
intro 25747
dne 25748
gen 25749
gen 25750
mp 1065 25669 25751
intro 25752
= 257 183
imp 25754 89
all 25755
imp 25756 89
imp 201 370
imp 25757 25758
spec 6403 208 6404
spec 25759 17 25760
spec 22379 1 22380
mp 112 25762 5493
mp 361 25761 25763
mp 983 3354 16255
intro 25765
dne 25766
mp 541 25764 25767
mp 611 12003 25768
mp 12002 25769 12016
intro 25770
dne 25771
intro 25772
mp 1029 3354 25773
mp 541 3354 25767
spec 1032 5 3354
mp 983 3354 24793
intro 25777
dne 25778
mp 981 25776 25779
intro 25780
mp 1034 25775 25781
intro 25782
intro 25783
mp 1038 25774 25784
intro 25785
intro 25786
gen 25787
gen 25788
gen 25789
gen 25790
mp 1046 25753 25791
intro 25792
imp 24599 89
imp 1191 89
all 25795
imp 25796 89
imp 485 25797
imp 25798 89
imp 22467 25799
imp 25800 89
imp 25801 89
all 25802
imp 25803 89
spec 25802 5 3354
imp 1005 24768
imp 1191 24674
all 25807
imp 24778 24700
all 25809
all 25810
spec 1016 127 3354
spec 25811 17 25812
spec 25808 5 25813
spec 25806 1 25814
mp 984 25815 3354
mp 1012 25805 25816
intro 25817
mp 25804 3354 25818
intro 25819
gen 25820
mp 986 3354 25821
intro 25822
dne 25823
mp 25794 3354 25824
intro 25825
gen 25826
mp 989 25683 25827
intro 25828
dne 25829
mp 1025 3354 25830
intro 25831
imp 206 19325
+ 11946 1
= 25834 17
imp 25835 89
imp 249 25836
imp 25837 89
imp 25838 89
all 25839
imp 25840 89
imp 370 25841
imp 25842 89
imp 25833 25843
imp 25844 89
spec 1023 0 3354
mp 25833 3354 19338
mp 25842 25847 25740
intro 25848
mp 25845 25846 25849
intro 25850
mp 1025 3354 25851
intro 25852
mp 207 25832 25853
intro 25854
dne 25855
gen 25856
gen 25857
mp 1027 25793 25858
intro 25859
mp 996 3354 25773
spec 1006 1 3354
mp 984 25862 3354
intro 25863
intro 25864
mp 1009 25861 25865
intro 25866
intro 25867
gen 25868
gen 25869
gen 25870
gen 25871
mp 1017 25860 25872
intro 25873
spec 463 1 3354
mp 370 25875 3354
imp 24593 89
all 25877
imp 25878 89
imp 24605 89
all 25880
imp 25881 89
subst 1047 5 208 3354 3782
+ 24998 5
= 25884 142
imp 25885 89
all 25886
imp 25887 89
imp 25888 89
imp 7341 25889
imp 25890 89
imp 25891 89
all 25892
spec 441 1 3354
spec 440 17 25894
+ 3842 1
= 25896 490
imp 25897 89
imp 16223 25898
imp 25899 89
imp 25900 89
all 25901
imp 25902 89
imp 25903 89
all 25904
imp 25905 89
= 7 677
imp 25907 89
all 25908
imp 25909 89
+ 682 1
= 25911 292
imp 25912 89
imp 25910 25913
imp 25914 89
imp 25915 89
all 25916
imp 25917 89
imp 25918 89
all 25919
imp 25920 89
spec 25919 1 3354
imp 700 25886
imp 25923 89
spec 25901 5 3354
mp 700 3354 3354
mp 25885 25926 3354
intro 25927
mp 25924 25925 25928
intro 25929
mp 25903 25922 25930
intro 25931
mp 25921 3354 25932
intro 25933
gen 25934
mp 25887 3354 25935
intro 25936
dne 25937
intro 25938
mp 25888 3354 3354
intro 25940
intro 25941
mp 25890 3354 25942
intro 25943
dne 25944
mp 25888 25939 25945
intro 25946
mp 7341 3354 3354
intro 25948
intro 25949
mp 25890 3354 25950
intro 25951
dne 25952
mp 7341 25947 25953
intro 25954
mp 25891 25955 3354
mp 25906 3354 25956
intro 25957
gen 25958
mp 25893 25895 25959
intro 25960
dne 25961
subst 25882 208 5 25883 25962
mp 25879 3354 25963
intro 25964
gen 25965
mp 211 25876 25966
intro 25967
dne 25968
intro 25969
gen 25970
gen 25971
mp 993 25874 25972
intro 25973
imp 938 89
all 25975
imp 25976 89
imp 977 25977
all 25978
imp 1958 89
all 25980
imp 25981 89
ind 977
spec 25980 0 3354
spec 356 1 3354
mp 356 25984 25985
intro 25986
mp 25982 25983 25987
imp 2093 89
all 25989
imp 25990 89
spec 25989 1 3354
imp 2013 2093
imp 2008 25993
imp 907 2580
all 25995
all 25996
imp 25997 927
imp 25998 89
imp 25999 89
imp 272 26000
imp 26001 89
imp 26002 89
all 26003
imp 26004 89
imp 26005 89
all 26006
imp 26007 89
imp 324 26008
imp 9495 26009
all 26010
spec 942 17 3354
spec 26011 5 26012
spec 25994 1 26013
mp 899 26014 3354
mp 902 26015 3354
mp 938 25992 26016
intro 26017
mp 25991 3354 26018
intro 26019
spec 25989 208 3354
= 945 2068
imp 26022 89
all 26023
imp 26024 89
+ 2073 424
= 17 26026
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
imp 26025 26031
imp 26032 89
imp 26033 89
imp 2065 26034
imp 26035 89
imp 26036 89
imp 272 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
imp 2011 26045
imp 2008 26046
imp 25997 958
imp 26048 89
imp 26049 89
imp 272 26050
imp 26051 89
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
all 26056
imp 26057 89
imp 304 26058
imp 9495 26059
all 26060
spec 973 17 3354
spec 26061 5 26062
spec 26047 1 26063
mp 899 26064 3354
mp 901 26065 3354
mp 969 26021 26066
intro 26067
mp 25991 3354 26068
intro 26069
mp 902 26020 26070
intro 26071
dne 26072
mp 25991 3354 26073
intro 26074
gen 26075
mp 976 3354 26076
intro 26077
dne 26078
intro 26079
gen 26080
mp 25979 25988 26081
gen 26082
mp 979 25974 26083
intro 26084
+ 2066 1
= 26086 2636
imp 26087 89
all 26088
imp 26089 89
+ 2641 677
= 17 26091
imp 26092 89
all 26093
imp 26094 89
imp 26095 89
imp 26090 26096
imp 26097 89
imp 26098 89
imp 2664 26099
imp 26100 89
imp 26101 89
imp 272 26102
imp 26103 89
imp 26104 89
all 26105
imp 26106 89
imp 26107 89
all 26108
imp 26109 89
= 7 503
imp 26111 89
all 26112
imp 26113 89
* 1 503
+ 26115 5
= 292 26116
imp 26117 89
all 26118
imp 26119 89
imp 26120 89
imp 26114 26121
imp 26122 89
imp 26123 291
imp 2630 26124
all 26125
all 26126
imp 26127 89
imp 26098 26128
imp 26129 89
imp 26130 89
all 26131
imp 26132 89
imp 26133 89
all 26134
imp 645 291
imp 9578 26136
all 26137
all 26138
imp 26139 89
imp 9597 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
imp 26145 89
all 26146
imp 26147 89
= 837 806
imp 26149 89
all 26150
imp 26151 89
imp 26152 89
imp 803 26153
imp 26154 89
imp 26155 291
imp 797 26156
all 26157
all 26158
imp 26159 89
imp 793 26160
imp 26161 89
imp 26162 89
all 26163
imp 26164 89
imp 26165 89
all 26166
imp 26167 89
all 26168
all 26169
spec 829 5 3354
spec 26170 1 26171
spec 827 424 26172
spec 26148 183 26173
+ 2634 1
= 26175 9584
imp 26176 89
all 26177
imp 26178 89
+ 9589 903
= 17 26180
imp 26181 89
all 26182
imp 26183 89
imp 26184 89
imp 26179 26185
imp 26186 89
imp 26187 89
imp 9581 26188
imp 26189 89
imp 26190 89
imp 272 26191
imp 26192 89
imp 26193 89
all 26194
imp 26195 89
imp 26196 89
all 26197
imp 26198 89
+ 9582 1
= 26200 13836
imp 26201 89
all 26202
imp 26203 89
+ 13841 2058
= 17 26205
imp 26206 89
all 26207
imp 26208 89
imp 26209 89
imp 26204 26210
imp 26211 89
imp 26212 89
imp 13833 26213
imp 26214 89
imp 26215 89
imp 272 26216
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
imp 26221 89
all 26222
imp 26223 89
imp 14120 26098
= 4059 2636
imp 26226 89
all 26227
imp 26228 89
+ 2641 490
= 17 26230
imp 26231 89
all 26232
imp 26233 89
imp 26234 89
imp 26229 26235
imp 26236 89
imp 14121 26237
imp 26238 89
imp 26225 26239
imp 26240 89
= 127 265
imp 26242 89
all 26243
imp 26244 89
imp 26245 89
imp 263 26246
imp 26247 89
= 490 315
imp 26249 89
all 26250
imp 26251 89
imp 26252 89
imp 313 26253
imp 26254 89
imp 3581 26255
= 490 329
imp 26257 89
all 26258
imp 26259 89
imp 26260 89
imp 328 26261
imp 26262 89
imp 3583 26263
imp 26264 89
imp 26256 26265
imp 26266 89
imp 17687 26267
imp 9578 26268
all 26269
all 26270
= 127 26180
imp 26272 89
all 26273
imp 26274 89
imp 26275 89
imp 26179 26276
imp 26277 89
imp 26278 89
imp 26271 26279
imp 26280 89
imp 26281 89
imp 26248 26282
imp 26283 89
imp 26284 89
all 26285
imp 26286 89
spec 26222 5 3354
spec 26285 1 3354
= 257 18262
imp 26290 89
all 26291
imp 26292 89
+ 18267 0
= 142 26294
imp 26295 89
all 26296
imp 26297 89
imp 26298 89
imp 26293 26299
imp 26300 89
= 257 903
imp 26302 89
all 26303
imp 26304 89
= 257 2058
imp 26306 89
all 26307
imp 26308 89
* 51 142
s 26310
= 7 26311
imp 26312 89
all 26313
imp 26314 89
* 1 26311
+ 26316 5
= 490 26317
imp 26318 89
all 26319
imp 26320 89
imp 26321 89
imp 26315 26322
imp 26323 89
imp 26324 18259
imp 26309 26325
spec 26126 0 3354
spec 26326 0 26327
spec 361 490 3354
mp 26305 26328 26329
mp 26301 26330 3354
mp 272 3354 26331
= 5 636
imp 26333 89
* 307 490
s 26335
= 306 26336
imp 26337 89
all 26338
imp 26339 89
* 1 26336
+ 26341 6
= 292 26342
imp 26343 89
all 26344
imp 26345 89
imp 26346 89
imp 26340 26347
imp 26348 89
= 13597 2626
imp 26350 89
all 26351
imp 26352 89
= 945 7211
imp 26354 89
all 26355
imp 26356 89
* 944 292
s 26358
= 7 26359
imp 26360 89
all 26361
imp 26362 89
* 1 26359
+ 26364 5
= 636 26365
imp 26366 89
all 26367
imp 26368 89
imp 26369 89
imp 26363 26370
imp 26371 89
* 944 142
s 26373
= 7 26374
imp 26375 89
all 26376
imp 26377 89
* 1 26374
+ 26379 5
= 490 26380
imp 26381 89
all 26382
imp 26383 89
imp 26384 89
imp 26378 26385
imp 26386 89
imp 26372 26387
imp 26357 26388
imp 813 26123
imp 13830 26390
all 26391
spec 26392 6 3354
spec 26389 208 26393
= 945 6
imp 26395 89
all 26396
imp 26397 89
imp 5175 26398
spec 190 6 3354
spec 26399 636 26400
mp 2522 26401 3354
mp 26353 26394 26402
imp 2573 26349
= 7 26336
imp 26405 89
all 26406
imp 26407 89
+ 26341 5
= 292 26409
imp 26410 89
all 26411
imp 26412 89
imp 26413 89
imp 26408 26414
imp 26415 89
imp 2575 26416
imp 26417 89
imp 26404 26418
* 424 292
s 26420
= 7 26421
imp 26422 89
all 26423
imp 26424 89
* 1 26421
+ 26426 5
= 636 26427
imp 26428 89
all 26429
imp 26430 89
imp 26431 89
imp 26425 26432
imp 26433 89
imp 3579 2009
all 26435
= 306 26359
imp 26437 89
all 26438
imp 26439 89
+ 26364 6
= 636 26441
imp 26442 89
all 26443
imp 26444 89
imp 26445 89
imp 26440 26446
imp 26447 89
imp 26436 26448
imp 26436 89
imp 26450 26372
imp 26451 89
imp 26449 26452
imp 26453 89
imp 26434 26454
imp 22856 26455
* 307 636
s 26457
= 306 26458
imp 26459 89
all 26460
imp 26461 89
* 1 26458
+ 26463 6
= 804 26464
imp 26465 89
all 26466
imp 26467 89
imp 26468 89
imp 26462 26469
imp 26470 89
imp 3938 26471
= 7 26458
imp 26473 89
all 26474
imp 26475 89
+ 26463 5
= 804 26477
imp 26478 89
all 26479
imp 26480 89
imp 26481 89
imp 26476 26482
imp 26483 89
imp 3940 26484
imp 26485 89
imp 26472 26486
imp 26487 89
imp 813 26488
imp 4090 26489
all 26490
spec 26491 5 3354
spec 26456 1 26492
mp 2522 26493 3354
all 26392
imp 13968 847
all 26496
all 26497
= 779 7211
imp 26499 89
all 26500
imp 26501 89
imp 738 26434
imp 26502 26503
imp 26498 26504
s 3932
= 184 26506
imp 26507 89
all 26508
imp 26509 89
* 183 837
s 26511
= 7 26512
imp 26513 89
all 26514
imp 26515 89
* 1 26512
+ 26517 5
= 2363 26518
imp 26519 89
all 26520
imp 26521 89
imp 26522 89
imp 26516 26523
imp 26524 89
imp 26525 813
imp 26510 26526
all 26527
all 26528
imp 26123 813
imp 13830 26530
imp 26529 26531
all 26532
* 183 2363
s 26534
= 7 26535
imp 26536 89
all 26537
imp 26538 89
* 1 26535
+ 26540 5
= 2523 26541
imp 26542 89
all 26543
imp 26544 89
imp 26545 89
imp 26539 26546
imp 26547 89
imp 26548 846
imp 629 26549
all 26550
all 26551
imp 645 846
imp 854 26553
imp 26552 26554
all 26555
all 26556
* 183 2523
s 26558
= 7 26559
imp 26560 89
all 26561
imp 26562 89
* 1 26559
+ 26564 5
= 3932 26565
imp 26566 89
all 26567
imp 26568 89
imp 26569 89
imp 26563 26570
imp 26571 89
= 2363 638
imp 26573 89
all 26574
imp 26575 89
imp 26576 89
imp 635 26577
imp 26578 89
imp 26572 26579
imp 629 26580
all 26581
all 26582
= 804 757
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
imp 755 26588
imp 26589 89
imp 26590 26525
imp 854 26591
imp 26583 26592
all 26593
all 26594
all 26595
* 183 3932
s 26597
= 7 26598
imp 26599 89
all 26600
imp 26601 89
* 1 26598
+ 26603 5
= 3991 26604
imp 26605 89
all 26606
imp 26607 89
imp 26608 89
imp 26602 26609
imp 26610 89
imp 26611 645
imp 629 26612
all 26613
all 26614
imp 861 26548
imp 854 26616
imp 26615 26617
all 26618
all 26619
all 26620
all 26621
= 4126 839
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
imp 836 26627
imp 26628 89
imp 26629 645
imp 629 26630
all 26631
all 26632
= 3932 638
imp 26634 89
all 26635
imp 26636 89
imp 26637 89
imp 635 26638
imp 26639 89
imp 861 26640
imp 854 26641
imp 26633 26642
all 26643
all 26644
all 26645
all 26646
all 26647
spec 870 490 3354
spec 26648 142 26649
spec 26622 127 26650
spec 26596 17 26651
spec 26557 2058 26652
spec 26533 5 26653
spec 26505 1 26654
mp 26495 26655 3354
mp 2630 26656 3354
mp 291 26657 3354
mp 26123 26494 26658
mp 26404 3354 3354
intro 26660
intro 26661
mp 26419 26659 26662
intro 26663
dne 26664
mp 2573 26665 3354
mp 26349 26403 26666
intro 26667
mp 2574 3354 26668
spec 26389 1 26393
mp 26353 26670 26402
mp 26417 3354 3354
intro 26672
intro 26673
mp 26419 26659 26674
intro 26675
dne 26676
mp 2575 26677 3354
mp 26416 26671 26678
intro 26679
mp 2576 26669 26680
intro 26681
intro 26682
= 25 804
imp 26684 89
all 26685
imp 26686 89
imp 1194 5175
imp 136 26688
spec 225 5 3354
spec 26689 636 26690
spec 9257 636 9258
mp 2630 26692 3354
mp 26687 26691 26693
mp 26334 26694 3354
mp 2522 26683 26695
mp 2579 3354 26696
intro 26697
imp 3579 2106
all 26699
* 305 142
s 26701
= 13597 26702
imp 26703 89
all 26704
imp 26705 89
* 1 26702
+ 26707 183
= 490 26708
imp 26709 89
all 26710
imp 26711 89
imp 26712 89
imp 26706 26713
imp 26714 89
imp 26700 26715
imp 26700 89
= 184 26702
imp 26718 89
all 26719
imp 26720 89
+ 26707 17
= 490 26722
imp 26723 89
all 26724
imp 26725 89
imp 26726 89
imp 26721 26727
imp 26728 89
imp 26717 26729
imp 26730 89
imp 26716 26731
imp 26732 89
subst 1047 5 636 3354 3782
imp 2571 301
imp 3579 26735
all 26736
* 13972 142
s 26738
= 306 26739
imp 26740 89
all 26741
imp 26742 89
* 1 26739
+ 26744 6
= 490 26745
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
imp 26743 26750
imp 26751 89
imp 26737 26752
imp 26737 89
= 7 26739
imp 26755 89
all 26756
imp 26757 89
+ 26744 5
= 490 26759
imp 26760 89
all 26761
imp 26762 89
imp 26763 89
imp 26758 26764
imp 26765 89
imp 26754 26766
imp 26767 89
imp 26753 26768
imp 26769 89
* 2626 127
s 26771
= 7 26772
imp 26773 89
all 26774
imp 26775 89
* 1 26772
+ 26777 5
= 142 26778
imp 26779 89
all 26780
imp 26781 89
imp 26782 89
imp 26776 26783
imp 26784 89
= 8375 26772
imp 26786 89
all 26787
imp 26788 89
+ 26777 636
= 142 26790
imp 26791 89
all 26792
imp 26793 89
imp 26794 89
imp 26789 26795
imp 26796 89
+ 2626 1
* 7211 142
s 26799
= 26798 26800
imp 26801 89
all 26802
imp 26803 89
* 1 26800
+ 26805 804
= 490 26806
imp 26807 89
all 26808
imp 26809 89
imp 26810 89
imp 26804 26811
imp 26812 89
= 7 26800
imp 26814 89
all 26815
imp 26816 89
+ 26805 5
= 490 26818
imp 26819 89
all 26820
imp 26821 89
imp 26822 89
imp 26817 26823
imp 26824 89
imp 26825 25098
imp 26813 26826
* 13826 490
s 26828
= 184 26829
imp 26830 89
all 26831
imp 26832 89
* 1 26829
+ 26834 17
= 292 26835
imp 26836 89
all 26837
imp 26838 89
imp 26839 89
imp 26833 26840
imp 26841 89
= 7 26829
imp 26843 89
all 26844
imp 26845 89
+ 26834 5
= 292 26847
imp 26848 89
all 26849
imp 26850 89
imp 26851 89
imp 26846 26852
imp 26853 89
imp 26854 119
imp 26842 26855
all 26856
= 184 26421
imp 26858 89
all 26859
imp 26860 89
+ 26426 17
= 636 26862
imp 26863 89
all 26864
imp 26865 89
imp 26866 89
imp 26861 26867
imp 26868 89
imp 26434 119
imp 26869 26870
all 26871
all 26872
= 804 580
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
imp 578 26878
imp 26879 89
= 804 731
imp 26881 89
all 26882
imp 26883 89
imp 26884 89
imp 730 26885
imp 26886 89
imp 26887 119
imp 26880 26888
all 26889
all 26890
all 26891
spec 744 127 3354
spec 26892 17 26893
spec 26873 636 26894
spec 26857 292 26895
spec 26827 1 26896
* 2626 490
s 26898
= 8375 26899
imp 26900 89
all 26901
imp 26902 89
* 1 26899
+ 26904 636
= 292 26905
imp 26906 89
all 26907
imp 26908 89
imp 26909 89
imp 26903 26910
imp 26911 89
= 26798 2626
imp 26913 89
all 26914
imp 26915 89
+ 7211 1
= 26917 7211
imp 26918 89
all 26919
imp 26920 89
* 7211 292
s 26922
= 7 26923
imp 26924 89
all 26925
imp 26926 89
* 1 26923
+ 26928 5
= 636 26929
imp 26930 89
all 26931
imp 26932 89
imp 26933 89
imp 26927 26934
imp 26935 89
imp 26936 26825
imp 26921 26937
spec 26392 636 3354
spec 26938 292 26939
spec 107 2058 3354
mp 26916 26940 26941
mp 26912 26942 3354
mp 26797 26897 26943
= 184 543
imp 26945 89
all 26946
imp 26947 89
* 1 543
+ 26949 17
= 490 26950
imp 26951 89
all 26952
imp 26953 89
imp 26954 89
imp 26948 26955
imp 26956 89
subst 26957 5 636 3354 3354
mp 26785 26944 26958
subst 26770 292 1 26959 3354
subst 26733 636 5 26734 26960
mp 2579 3354 26961
intro 26962
mp 26334 26698 26963
intro 26964
dne 26965
intro 26966
intro 26967
gen 26968
gen 26969
mp 2664 3354 26970
mp 26098 26971 3354
intro 26972
mp 26101 26332 26973
intro 26974
mp 26104 26289 26975
intro 26976
mp 26287 26288 26977
intro 26978
intro 26979
mp 26225 3354 3814
mp 14120 3354 3354
intro 26982
dne 26983
intro 26984
mp 26238 26981 26985
intro 26986
mp 26241 26980 26987
intro 26988
mp 26127 3354 3354
intro 26990
intro 26991
mp 26129 3354 26992
intro 26993
dne 26994
mp 26127 26989 26995
intro 26996
mp 26098 3354 3354
intro 26998
intro 26999
mp 26129 3354 27000
intro 27001
dne 27002
mp 26098 26997 27003
intro 27004
mp 26130 27005 3354
mp 26224 3354 27006
intro 27007
gen 27008
mp 26132 3354 27009
intro 27010
dne 27011
mp 26199 3354 27012
intro 27013
gen 27014
mp 26135 26174 27015
intro 27016
dne 27017
intro 27018
mp 793 3354 3354
intro 27020
intro 27021
mp 889 3354 27022
intro 27023
dne 27024
mp 793 27019 27025
intro 27026
mp 887 3354 3354
intro 27028
intro 27029
mp 889 3354 27030
intro 27031
dne 27032
mp 887 27027 27033
intro 27034
mp 890 3354 3354
intro 27036
intro 27037
mp 892 3354 27038
intro 27039
dne 27040
mp 890 27035 27041
intro 27042
mp 892 3354 18211
intro 27044
dne 27045
mp 272 27043 27046
intro 27047
mp 893 27048 3354
mp 26110 3354 27049
intro 27050
gen 27051
mp 895 3354 27052
intro 27053
dne 27054
mp 17280 3354 27055
intro 27056
gen 27057
mp 898 3354 27058
intro 27059
dne 27060
intro 27061
intro 27062
gen 27063
gen 27064
gen 27065
mp 974 26085 27066
intro 27067
imp 26237 89
imp 2664 27069
imp 27070 89
imp 27071 89
imp 272 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
imp 27077 89
all 27078
imp 27079 89
imp 26237 26128
imp 27081 89
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
all 27086
spec 26148 17 26173
= 7127 9584
imp 27089 89
all 27090
imp 27091 89
+ 9589 292
= 17 27093
imp 27094 89
all 27095
imp 27096 89
imp 27097 89
imp 27092 27098
imp 27099 89
imp 27100 89
imp 9581 27101
imp 27102 89
imp 27103 89
imp 272 27104
imp 27105 89
imp 27106 89
all 27107
imp 27108 89
imp 27109 89
all 27110
imp 27111 89
= 8375 13836
imp 27113 89
all 27114
imp 27115 89
+ 13841 636
= 17 27117
imp 27118 89
all 27119
imp 27120 89
imp 27121 89
imp 27116 27122
imp 27123 89
imp 27124 89
imp 13833 27125
imp 27126 89
imp 27127 89
imp 272 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
= 127 27093
imp 27137 89
all 27138
imp 27139 89
imp 27140 89
imp 27092 27141
imp 27142 89
imp 27143 89
imp 26271 27144
imp 27145 89
imp 27146 89
imp 26248 27147
imp 27148 89
imp 27149 89
all 27150
imp 27151 89
spec 27134 5 3354
spec 27150 1 3354
mp 26237 26971 3354
intro 27155
mp 27071 26332 27156
intro 27157
mp 27074 27154 27158
intro 27159
mp 27152 27153 27160
intro 27161
intro 27162
mp 26225 3354 26985
mp 26238 27164 3814
intro 27165
mp 26241 27163 27166
intro 27167
mp 27081 3354 26992
intro 27169
dne 27170
mp 26127 27168 27171
intro 27172
mp 26237 3354 3354
intro 27174
intro 27175
mp 27081 3354 27176
intro 27177
dne 27178
mp 26237 27173 27179
intro 27180
mp 27082 27181 3354
mp 27136 3354 27182
intro 27183
gen 27184
mp 27084 3354 27185
intro 27186
dne 27187
mp 27112 3354 27188
intro 27189
gen 27190
mp 27087 27088 27191
intro 27192
dne 27193
intro 27194
mp 793 27195 27025
intro 27196
mp 887 27197 27033
intro 27198
mp 890 27199 27041
intro 27200
mp 272 27201 27046
intro 27202
mp 893 27203 3354
mp 27080 3354 27204
intro 27205
gen 27206
mp 895 3354 27207
intro 27208
dne 27209
mp 9563 3354 27210
intro 27211
gen 27212
mp 898 3354 27213
intro 27214
dne 27215
intro 27216
intro 27217
gen 27218
gen 27219
gen 27220
mp 943 27068 27221
intro 27222
* 424 636
s 27224
= 7 27225
imp 27226 89
all 27227
imp 27228 89
* 1 27225
+ 27230 5
= 804 27231
imp 27232 89
all 27233
imp 27234 89
imp 27235 89
imp 27229 27236
imp 27237 89
imp 27238 89
all 27239
imp 846 89
all 27241
imp 27242 89
= 2363 284
imp 27244 89
all 27245
imp 27246 89
imp 27247 89
imp 282 27248
imp 27249 89
imp 27250 89
all 27251
imp 27252 89
all 27253
spec 461 292 3354
spec 27254 490 27255
spec 27243 5 27256
= 184 27225
imp 27258 89
all 27259
imp 27260 89
+ 27230 17
= 804 27262
imp 27263 89
all 27264
imp 27265 89
imp 27266 89
imp 27261 27267
imp 27268 89
* 675 804
s 27270
= 7 27271
imp 27272 89
all 27273
imp 27274 89
* 1 27271
+ 27276 5
= 837 27277
imp 27278 89
all 27279
imp 27280 89
imp 27281 89
imp 27275 27282
imp 27283 89
* 675 292
s 27285
= 184 27286
imp 27287 89
all 27288
imp 27289 89
* 1 27286
+ 27291 17
= 636 27292
imp 27293 89
all 27294
imp 27295 89
imp 27296 89
imp 27290 27297
imp 27298 89
= 7 27286
imp 27300 89
all 27301
imp 27302 89
+ 27291 5
= 636 27304
imp 27305 89
all 27306
imp 27307 89
imp 27308 89
imp 27303 27309
imp 27310 89
imp 27311 119
imp 27299 27312
s 10485
= 184 27314
imp 27315 89
all 27316
imp 27317 89
* 1 27314
+ 27319 17
= 804 27320
imp 27321 89
all 27322
imp 27323 89
imp 27324 89
imp 27318 27325
imp 27326 89
= 7 27314
imp 27328 89
all 27329
imp 27330 89
+ 27319 5
= 804 27332
imp 27333 89
all 27334
imp 27335 89
imp 27336 89
imp 27331 27337
imp 27338 89
imp 27339 119
imp 27327 27340
all 27341
* 424 804
s 27343
= 184 27344
imp 27345 89
all 27346
imp 27347 89
* 1 27344
+ 27349 17
= 837 27350
imp 27351 89
all 27352
imp 27353 89
imp 27354 89
imp 27348 27355
imp 27356 89
= 7 27344
imp 27358 89
all 27359
imp 27360 89
+ 27349 5
= 837 27362
imp 27363 89
all 27364
imp 27365 89
imp 27366 89
imp 27361 27367
imp 27368 89
imp 27369 119
imp 27357 27370
all 27371
all 27372
= 2363 580
imp 27374 89
all 27375
imp 27376 89
imp 27377 89
imp 578 27378
imp 27379 89
= 2363 731
imp 27381 89
all 27382
imp 27383 89
imp 27384 89
imp 730 27385
imp 27386 89
imp 27387 119
imp 27380 27388
all 27389
all 27390
all 27391
spec 744 490 3354
spec 27392 142 27393
spec 27373 17 27394
spec 27342 1 27395
spec 27313 5 27396
imp 27284 27311
imp 22784 27398
imp 797 26526
all 27400
spec 27401 17 3354
spec 27399 1 27402
mp 20558 27403 3354
mp 27238 27404 3354
mp 17839 27397 27405
mp 18056 27406 3354
subst 27284 1 5 27407 3354
mp 27269 3354 27408
intro 27409
gen 27410
mp 27240 27257 27411
intro 27412
dne 27413
intro 27414
intro 27415
intro 27416
gen 27417
gen 27418
gen 27419
gen 27420
gen 27421
gen 27422
gen 27423
mp 871 27223 27424
intro 27425
imp 489 409
imp 370 27427
all 27428
= 24087 5
imp 27430 89
all 27431
imp 27432 89
imp 27433 89
imp 27429 27434
imp 27435 89
imp 27436 89
imp 370 27437
imp 27438 89
imp 27439 89
all 27440
+ 10798 1
= 27442 5
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
imp 412 27447
imp 27448 89
imp 27449 89
imp 370 27450
imp 27451 89
imp 27452 89
all 27453
imp 27454 89
spec 422 128 3354
spec 27455 5 27456
imp 846 291
imp 1965 27458
all 27459
all 27460
imp 27461 89
imp 2039 27462
imp 27463 89
imp 27464 89
all 27465
imp 27466 89
imp 27467 89
all 27468
imp 27469 89
imp 813 764
imp 797 27471
all 27472
all 27473
imp 27474 89
all 27475
= 8 490
imp 27477 89
all 27478
imp 27479 89
imp 27480 409
imp 370 27481
all 27482
imp 846 764
imp 1965 27484
all 27485
all 27486
imp 27487 89
all 27488
imp 27489 89
imp 5147 27490
imp 27483 27491
imp 370 27492
= 5089 5
imp 27494 89
all 27495
imp 27496 89
imp 26525 764
imp 629 27498
all 27499
all 27500
imp 27501 89
all 27502
imp 27503 89
imp 27497 27504
imp 412 27505
imp 370 27506
all 27507
= 2523 638
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
imp 635 27513
imp 27514 89
imp 27515 764
imp 629 27516
all 27517
all 27518
imp 27519 89
all 27520
imp 27521 89
imp 17923 27522
imp 412 27523
imp 370 27524
all 27525
all 27526
spec 777 142 3354
spec 27527 127 27528
spec 27508 17 27529
spec 27493 1 27530
mp 370 27531 3354
mp 27429 27532 3354
= 4037 4042
imp 27534 89
all 27535
imp 27536 89
= 4984 10798
imp 27538 89
all 27539
imp 27540 89
imp 27446 5147
imp 27541 27542
= 5089 17
imp 27544 89
all 27545
imp 27546 89
imp 123 27497
imp 27547 27548
all 27549
spec 140 142 3354
spec 27550 4934 27551
spec 27543 1 27552
= 4934 4934
spec 27535 5 3354
refl 4934
law 27556
mp 27554 27555 27557
intro 27558
mp 27537 27553 27559
mp 27433 27560 3354
mp 4041 27533 27561
imp 26525 291
imp 2522 27563
all 27564
all 27565
imp 27566 89
imp 4395 27567
imp 27568 89
imp 27569 89
all 27570
imp 27571 89
imp 27572 89
all 27573
imp 27574 89
s 20728
= 676 27576
imp 27577 89
all 27578
imp 27579 89
* 1 27576
+ 27581 142
= 5 27582
imp 27583 89
all 27584
imp 27585 89
imp 27586 89
imp 27580 27587
imp 27588 89
= 142 26116
imp 27590 89
all 27591
imp 27592 89
imp 27593 89
imp 26114 27594
imp 27595 89
= 127 26116
imp 27597 89
all 27598
imp 27599 89
imp 27600 89
imp 26114 27601
imp 27602 89
imp 27596 27603
imp 1965 27604
all 27605
all 27606
imp 27607 89
imp 27589 27608
imp 27609 89
imp 27610 89
all 27611
imp 27480 300
imp 370 27613
all 27614
imp 24979 615
imp 370 27616
all 27617
* 903 142
s 27619
= 184 27620
imp 27621 89
all 27622
imp 27623 89
* 1 27620
+ 27625 17
= 5 27626
imp 27627 89
all 27628
imp 27629 89
imp 27630 89
imp 27624 27631
imp 27632 89
= 490 638
imp 27634 89
all 27635
imp 27636 89
imp 27637 89
imp 635 27638
imp 27639 89
imp 27640 652
imp 2522 27641
all 27642
all 27643
imp 27644 89
imp 27633 27645
imp 27646 89
imp 27647 89
all 27648
imp 27649 89
imp 405 27650
imp 27618 27651
imp 611 27652
imp 405 494
imp 370 27654
all 27655
= 5 18049
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 18048 27661
imp 27662 89
= 292 806
imp 27664 89
all 27665
imp 27666 89
imp 27667 89
imp 803 27668
imp 27669 89
= 127 806
imp 27671 89
all 27672
imp 27673 89
imp 27674 89
imp 803 27675
imp 27676 89
imp 27670 27677
imp 629 27678
all 27679
all 27680
imp 27681 89
imp 27663 27682
imp 27683 89
imp 27684 89
all 27685
imp 27686 89
imp 489 27687
imp 27656 27688
imp 485 27689
all 27690
spec 668 1 3354
spec 667 5 27692
spec 27691 127 27693
spec 27653 17 27694
mp 366 27695 3354
mp 27615 27696 3354
= 27442 17
imp 27698 89
all 27699
imp 27700 89
= 128 10798
imp 27702 89
all 27703
imp 27704 89
= 143 10801
imp 27706 89
all 27707
imp 27708 89
+ 10801 1
= 27710 5
imp 27711 89
all 27712
imp 27713 89
imp 27714 749
imp 27709 27715
spec 24549 4042 24550
spec 27716 5 27717
= 24002 4042
spec 27703 490 3354
spec 4996 490 4997
mp 27719 27720 27721
intro 27722
mp 27705 27718 27723
mp 27701 27724 3354
mp 132 27697 27725
imp 26548 291
imp 4055 27727
all 27728
all 27729
imp 27730 89
imp 8362 27731
imp 27732 89
imp 27733 89
all 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
spec 27737 1 3354
imp 846 27603
imp 1965 27741
all 27742
all 27743
imp 27744 89
imp 27589 27745
imp 27746 89
spec 27570 17 3354
mp 27589 3354 3354
= 490 26427
imp 27750 89
all 27751
imp 27752 89
imp 27753 89
imp 26425 27754
imp 27755 89
= 142 26427
imp 27757 89
all 27758
imp 27759 89
imp 27760 89
imp 26425 27761
imp 27762 89
imp 27756 27763
imp 17918 27764
= 490 806
imp 27766 89
all 27767
imp 27768 89
imp 27769 89
imp 803 27770
imp 27771 89
imp 27670 27772
imp 4055 27773
all 27774
spec 27775 5 3354
spec 27765 1 27776
mp 1965 27777 3354
* 424 837
s 27779
= 7 27780
imp 27781 89
all 27782
imp 27783 89
* 1 27780
+ 27785 5
= 2363 27786
imp 27787 89
all 27788
imp 27789 89
imp 27790 89
imp 27784 27791
imp 27792 89
imp 27793 27756
imp 17918 27794
imp 26548 27670
imp 4055 27796
all 27797
spec 27798 5 3354
spec 27795 1 27799
mp 1965 27800 3354
mp 846 27801 3354
mp 27596 27778 27802
intro 27803
intro 27804
gen 27805
gen 27806
mp 27744 27749 27807
intro 27808
mp 27747 27748 27809
intro 27810
mp 27572 27740 27811
intro 27812
intro 27813
mp 27607 3354 3354
intro 27815
intro 27816
mp 27609 3354 27817
intro 27818
dne 27819
mp 27607 27814 27820
intro 27821
intro 27749
intro 27823
mp 27609 3354 27824
intro 27825
dne 27826
mp 27589 27822 27827
intro 27828
mp 27610 27829 3354
mp 27739 3354 27830
intro 27831
gen 27832
mp 27612 27726 27833
intro 27834
dne 27835
mp 27575 3354 27836
intro 27837
gen 27838
mp 27476 27562 27839
intro 27840
dne 27841
intro 27842
mp 27433 3354 3354
intro 27844
intro 27845
mp 27435 3354 27846
intro 27847
dne 27848
mp 27433 27843 27849
intro 27850
mp 27429 3354 3354
intro 27852
intro 27853
mp 27435 3354 27854
intro 27855
dne 27856
mp 27429 27851 27857
intro 27858
mp 27436 3354 3354
intro 27860
intro 27861
mp 27438 3354 27862
intro 27863
dne 27864
mp 27436 27859 27865
intro 27866
mp 370 3354 3354
intro 27868
intro 27869
mp 27438 3354 27870
intro 27871
dne 27872
mp 370 27867 27873
intro 27874
mp 27439 27875 3354
mp 27470 3354 27876
intro 27877
gen 27878
mp 27441 27457 27879
intro 27880
dne 27881
gen 27882
gen 27883
gen 27884
gen 27885
mp 830 27426 27886
intro 27887
imp 813 27603
imp 2192 27889
all 27890
all 27891
imp 27892 89
all 27893
imp 27894 89
imp 405 27895
all 27896
spec 27896 5 3354
mp 16108 27898 16134
intro 27899
= 184 675
imp 27901 89
all 27902
imp 27903 89
imp 27904 27889
all 27905
all 27906
imp 27907 89
all 27908
imp 27909 89
imp 541 27910
imp 27896 27911
all 27912
= 2 17
imp 27914 89
all 27915
imp 27916 89
imp 276 765
all 27918
all 27919
imp 27920 89
all 27921
imp 27922 89
imp 27917 27923
ind 27896
= 0 284
imp 27926 89
all 27927
imp 27928 89
imp 27929 89
imp 282 27930
imp 27931 89
imp 26123 27932
imp 276 27933
all 27934
all 27935
spec 27921 0 3354
= 779 0
imp 27938 89
all 27939
imp 27940 89
imp 112 5175
imp 27941 27942
spec 17936 0 17937
spec 27943 5 27944
mp 276 27945 3354
spec 112 5 3354
mp 27917 27946 27947
mp 20615 20616 27948
intro 27949
dne 27950
intro 27951
intro 27952
gen 27953
gen 27954
mp 27936 27937 27955
intro 27956
intro 27957
mp 27924 27925 27958
mp 405 3354 3354
= 184 677
imp 27961 89
all 27962
imp 27963 89
imp 846 652
imp 27964 27965
all 27966
all 27967
imp 27968 89
all 27969
imp 27970 89
imp 26434 89
all 27972
imp 813 89
all 27974
imp 27975 89
= 837 284
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
imp 282 27981
imp 27982 89
imp 27983 89
all 27984
imp 27985 89
all 27986
spec 461 490 3354
spec 27987 142 27988
spec 27976 5 27989
imp 26525 27677
imp 907 27991
all 27992
all 27993
imp 27994 89
all 27995
imp 27996 89
= 184 10609
imp 27998 89
all 27999
imp 28000 89
* 1 10609
+ 28002 17
= 5 28003
imp 28004 89
all 28005
imp 28006 89
imp 28007 89
imp 28001 28008
imp 28009 89
imp 27772 27677
imp 797 28011
all 28012
all 28013
imp 28014 89
imp 28010 28015
imp 28016 89
imp 28017 89
all 28018
imp 27480 296
imp 370 28020
all 28021
* 677 292
s 28023
= 184 28024
imp 28025 89
all 28026
imp 28027 89
* 1 28024
+ 28029 17
= 5 28030
imp 28031 89
all 28032
imp 28033 89
imp 28034 89
imp 28028 28035
imp 28036 89
= 292 839
imp 28038 89
all 28039
imp 28040 89
imp 28041 89
imp 836 28042
imp 28043 89
= 127 839
imp 28045 89
all 28046
imp 28047 89
imp 28048 89
imp 836 28049
imp 28050 89
imp 28044 28051
imp 1965 28052
all 28053
all 28054
imp 28055 89
imp 28037 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
imp 27480 28061
imp 28022 28062
imp 1367 28063
imp 405 1922
imp 370 28065
all 28066
= 5 27262
imp 28068 89
all 28069
imp 28070 89
imp 28071 89
imp 27261 28072
imp 28073 89
= 636 26518
imp 28075 89
all 28076
imp 28077 89
imp 28078 89
imp 26516 28079
imp 28080 89
= 127 26518
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
imp 26516 28086
imp 28087 89
imp 28081 28088
imp 629 28089
all 28090
all 28091
imp 28092 89
imp 28074 28093
imp 28094 89
imp 28095 89
all 28096
imp 28097 89
imp 24979 28098
imp 28067 28099
imp 7532 28100
all 28101
= 804 638
imp 28103 89
all 28104
imp 28105 89
imp 28106 89
imp 635 28107
imp 28108 89
imp 28109 652
imp 629 28110
all 28111
all 28112
imp 28113 89
imp 625 28114
imp 28115 89
imp 28116 89
all 28117
imp 28118 89
imp 405 28119
imp 618 28120
imp 611 28121
all 28122
all 28123
spec 668 5 3354
spec 28124 127 28125
spec 28102 17 28126
spec 28064 1 28127
mp 485 28128 3354
= 8 636
imp 28130 89
all 28131
imp 28132 89
imp 28133 296
imp 370 28134
spec 28135 1 3354
mp 370 28136 3354
= 143 292
imp 28138 89
all 28139
imp 28140 89
imp 4041 123
imp 16210 28142
spec 139 127 5053
spec 28143 490 28144
mp 489 28145 3354
mp 28141 28146 3354
mp 24979 28137 28147
intro 28148
intro 28149
gen 28150
mp 497 28129 28151
= 5089 142
imp 28153 89
all 28154
imp 28155 89
imp 17923 123
imp 26687 28157
spec 139 292 5053
spec 28158 127 28159
* 675 636
s 28161
= 7 28162
imp 28163 89
all 28164
imp 28165 89
* 1 28162
+ 28167 5
= 804 28168
imp 28169 89
all 28170
imp 28171 89
imp 28172 89
imp 28166 28173
imp 28174 89
= 8 804
imp 28176 89
all 28177
imp 28178 89
imp 28175 28179
= 8 837
imp 28181 89
all 28182
imp 28183 89
imp 846 28184
all 28185
= 8 2363
imp 28187 89
all 28188
imp 28189 89
imp 27250 28190
all 28191
all 28192
spec 673 292 3354
spec 28193 490 28194
spec 28186 17 28195
spec 28180 1 28196
mp 26434 28197 3354
mp 28133 28160 28198
mp 28156 28199 3354
mp 489 28152 28200
imp 26548 28051
imp 2062 28202
all 28203
all 28204
imp 28205 89
all 28206
imp 28207 89
spec 28206 1 3354
imp 22525 89
= 779 636
imp 28211 89
all 28212
imp 28213 89
= 292 27362
imp 28215 89
all 28216
imp 28217 89
imp 28218 89
imp 27361 28219
imp 28220 89
= 142 27362
imp 28222 89
all 28223
imp 28224 89
imp 28225 89
imp 27361 28226
imp 28227 89
imp 28221 28228
imp 28214 28229
= 490 26518
imp 28231 89
all 28232
imp 28233 89
imp 28234 89
imp 26516 28235
imp 28236 89
imp 28081 28237
imp 2522 28238
all 28239
spec 28240 5 3354
spec 28230 1 28241
mp 797 28242 3354
* 424 2363
s 28244
= 7 28245
imp 28246 89
all 28247
imp 28248 89
* 1 28245
+ 28250 5
= 2523 28251
imp 28252 89
all 28253
imp 28254 89
imp 28255 89
imp 28249 28256
imp 28257 89
imp 28258 28221
imp 28214 28259
imp 26572 28081
imp 2522 28261
all 28262
spec 28263 5 3354
spec 28260 1 28264
mp 797 28265 3354
mp 26525 28266 3354
mp 27772 28243 28267
intro 28268
spec 26689 490 26690
spec 9257 490 9258
mp 907 28271 3354
mp 16215 28270 28272
mp 28210 28273 3354
mp 797 28269 28274
mp 27677 3354 28275
intro 28276
* 6 804
s 28278
= 184 28279
imp 28280 89
all 28281
imp 28282 89
* 1 28279
+ 28284 17
= 142 28285
imp 28286 89
all 28287
imp 28288 89
imp 28289 89
imp 28283 28290
imp 28291 89
subst 1047 5 490 3354 3782
* 903 837
s 28294
= 7 28295
imp 28296 89
all 28297
imp 28298 89
* 1 28295
+ 28300 5
= 2363 28301
imp 28302 89
all 28303
imp 28304 89
imp 28305 89
imp 28299 28306
imp 28307 89
* 2058 804
s 28309
= 7 28310
imp 28311 89
all 28312
imp 28313 89
* 1 28310
+ 28315 5
= 142 28316
imp 28317 89
all 28318
imp 28319 89
imp 28320 89
imp 28314 28321
imp 28322 89
= 676 28295
imp 28324 89
all 28325
imp 28326 89
+ 28300 142
= 2363 28328
imp 28329 89
all 28330
imp 28331 89
imp 28332 89
imp 28327 28333
imp 28334 89
* 2058 2363
s 28336
= 4059 28337
imp 28338 89
all 28339
imp 28340 89
* 1 28337
+ 28342 490
= 2523 28343
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
imp 28341 28348
imp 28349 89
= 7 28337
imp 28351 89
all 28352
imp 28353 89
+ 28342 5
= 2523 28355
imp 28356 89
all 28357
imp 28358 89
imp 28359 89
imp 28354 28360
imp 28361 89
imp 28362 7308
imp 28350 28363
* 2626 2523
s 28365
= 184 28366
imp 28367 89
all 28368
imp 28369 89
* 1 28366
+ 28371 17
= 3932 28372
imp 28373 89
all 28374
imp 28375 89
imp 28376 89
imp 28370 28377
imp 28378 89
= 7 28366
imp 28380 89
all 28381
imp 28382 89
+ 28371 5
= 3932 28384
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
imp 28383 28389
imp 28390 89
imp 28391 119
imp 28379 28392
all 28393
* 424 3932
s 28395
= 184 28396
imp 28397 89
all 28398
imp 28399 89
* 1 28396
+ 28401 17
= 3991 28402
imp 28403 89
all 28404
imp 28405 89
imp 28406 89
imp 28400 28407
imp 28408 89
= 7 28396
imp 28410 89
all 28411
imp 28412 89
+ 28401 5
= 3991 28414
imp 28415 89
all 28416
imp 28417 89
imp 28418 89
imp 28413 28419
imp 28420 89
imp 28421 119
imp 28409 28422
all 28423
all 28424
= 4126 580
imp 28426 89
all 28427
imp 28428 89
imp 28429 89
imp 578 28430
imp 28431 89
= 4126 731
imp 28433 89
all 28434
imp 28435 89
imp 28436 89
imp 730 28437
imp 28438 89
imp 28439 119
imp 28432 28440
all 28441
all 28442
all 28443
spec 744 837 3354
spec 28444 804 28445
spec 28425 490 28446
spec 28394 127 28447
spec 28364 1 28448
mp 28335 28449 3354
mp 28308 28450 3354
subst 28323 127 1 28451 3354
intro 28452
* 6 2363
s 28454
= 184 28455
imp 28456 89
all 28457
imp 28458 89
* 1 28455
+ 28460 17
= 2523 28461
imp 28462 89
all 28463
imp 28464 89
imp 28465 89
imp 28459 28466
imp 28467 89
subst 7542 490 5 28293 7557
subst 28468 5 490 28469 3354
mp 28308 28453 28470
subst 28292 490 5 28293 28471
mp 27677 3354 28472
intro 28473
mp 28210 28277 28474
intro 28475
dne 28476
intro 28477
intro 28478
gen 28479
gen 28480
mp 27994 28209 28481
intro 28482
intro 28483
mp 28014 3354 3354
intro 28485
intro 28486
mp 28016 3354 28487
intro 28488
dne 28489
mp 28014 28484 28490
intro 28491
mp 28010 3354 3354
intro 28493
intro 28494
mp 28016 3354 28495
intro 28496
dne 28497
mp 28010 28492 28498
intro 28499
mp 28017 28500 3354
mp 28208 3354 28501
intro 28502
gen 28503
mp 28019 28201 28504
intro 28505
dne 28506
mp 27997 3354 28507
intro 28508
gen 28509
mp 27973 27990 28510
intro 28511
dne 28512
mp 27971 3354 28513
intro 28514
gen 28515
mp 27894 27960 28516
intro 28517
dne 28518
intro 28519
imp 201 123
imp 21182 28521
spec 139 208 5053
spec 28522 17 28523
mp 117 28524 5155
mp 541 28525 3354
mp 405 28520 28526
intro 28527
intro 28528
gen 28529
mp 27913 27959 28530
mp 27897 27900 28531
intro 28532
intro 28533
intro 28534
gen 28535
gen 28536
gen 28537
gen 28538
mp 778 27888 28539
intro 28540
+ 588 5
= 28542 490
imp 28543 89
all 28544
imp 28545 89
imp 28546 89
imp 730 28547
imp 28548 89
+ 588 17
= 28550 490
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
imp 578 28555
imp 28556 89
= 779 10609
imp 28558 89
all 28559
imp 28560 89
* 10609 1
+ 28562 127
= 28563 292
imp 28564 89
all 28565
imp 28566 89
imp 28567 89
imp 28561 28568
imp 28569 89
= 7 10609
imp 28571 89
all 28572
imp 28573 89
+ 28562 5
= 28575 292
imp 28576 89
all 28577
imp 28578 89
imp 28579 89
imp 28574 28580
imp 28581 89
imp 28582 1193
imp 28570 28583
* 28024 1
+ 28585 17
= 28586 636
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
imp 28028 28591
imp 28592 89
= 7 28024
imp 28594 89
all 28595
imp 28596 89
+ 28585 5
= 28598 636
imp 28599 89
all 28600
imp 28601 89
imp 28602 89
imp 28597 28603
imp 28604 89
imp 28605 119
imp 28593 28606
all 28607
= 701 804
imp 28609 89
all 28610
imp 28611 89
imp 28612 89
imp 700 28613
imp 28614 89
= 430 804
imp 28616 89
all 28617
imp 28618 89
imp 28619 89
imp 428 28620
imp 28621 89
imp 28622 119
imp 28615 28623
all 28624
all 28625
spec 720 142 3354
spec 28626 277 28627
spec 28608 5 28628
spec 28584 1 28629
+ 28002 5
= 292 28631
imp 28632 89
all 28633
imp 28634 89
imp 28635 89
imp 28574 28636
imp 28637 89
imp 28638 28582
* 631 1
+ 28640 5
= 28641 636
imp 28642 89
all 28643
imp 28644 89
imp 28645 89
imp 635 28646
imp 28647 89
imp 645 28648
all 28649
= 804 284
imp 28651 89
all 28652
imp 28653 89
imp 28654 89
imp 282 28655
imp 28656 89
= 444 804
imp 28658 89
all 28659
imp 28660 89
imp 28661 89
imp 282 28662
imp 28663 89
imp 28657 28664
all 28665
all 28666
spec 725 142 3354
spec 28667 127 28668
spec 28650 17 28669
spec 28639 5 28670
mp 587 28671 3354
mp 28557 28630 28672
spec 28639 1 28670
mp 738 28674 3354
mp 28549 28673 28675
intro 28676
intro 28677
gen 28678
gen 28679
gen 28680
gen 28681
gen 28682
mp 745 28541 28683
intro 28684
mp 282 3354 3354
intro 28686
intro 28687
mp 290 3354 28688
intro 28689
dne 28690
mp 282 3354 28691
mp 288 3354 3354
intro 28693
intro 28694
mp 290 3354 28695
intro 28696
dne 28697
spec 28552 1 3354
* 546 5
+ 28700 17
= 28701 1
subst 6325 142 284 3354 9937
= 28701 42
= 588 579
spec 66 278 3354
spec 28705 1 28706
refl 444
law 28708
subst 28704 443 283 28707 28709
subst 28702 284 142 28703 28710
mp 445 28699 28711
intro 28712
mp 28554 3354 28713
intro 28714
gen 28715
mp 287 28698 28716
intro 28717
dne 28718
mp 448 28692 28719
intro 28720
intro 28721
gen 28722
gen 28723
gen 28724
gen 28725
mp 726 28685 28726
intro 28727
imp 687 89
all 28729
+ 682 17
= 683 28731
= 5232 4995
= 142 127
imp 28733 28734
spec 25093 17 25094
spec 28735 682 28736
+ 17664 142
= 28738 1
= 292 1
* 677 1
+ 28741 127
+ 17664 127
= 28742 28743
= 779 677
imp 28745 89
all 28746
imp 28747 89
= 676 903
imp 28749 89
all 28750
imp 28751 89
+ 1982 127
= 28753 292
+ 28741 142
= 28755 292
imp 28756 219
imp 28754 28757
imp 28752 28758
= 4059 2058
imp 28760 89
all 28761
imp 28762 89
+ 2541 142
= 28764 636
* 903 1
+ 28766 490
= 28767 636
imp 28768 219
imp 28765 28769
imp 28763 28770
all 28771
= 7127 2626
imp 28773 89
all 28774
imp 28775 89
+ 4060 490
= 28777 804
* 2058 1
+ 28779 17
= 28780 804
imp 28781 219
imp 28778 28782
imp 28776 28783
all 28784
all 28785
= 676 7211
imp 28787 89
all 28788
imp 28789 89
+ 4094 127
= 28791 837
* 2626 1
+ 28793 17
= 28794 837
imp 28795 219
imp 28792 28796
imp 28790 28797
all 28798
all 28799
all 28800
all 25024
spec 695 490 3354
spec 28802 142 28803
spec 28801 17 28804
spec 28786 127 28805
spec 28772 1 28806
spec 28759 5 28807
mp 28748 28808 3354
mp 687 28809 3354
mp 684 28810 3354
mp 123 7014 28811
= 4059 903
imp 28813 89
all 28814
imp 28815 89
= 28738 292
= 28742 292
imp 28818 405
imp 28817 28819
imp 28816 28820
= 7127 2058
imp 28822 89
all 28823
imp 28824 89
+ 2541 490
= 28826 636
+ 28766 142
= 28828 636
imp 28829 219
imp 28827 28830
imp 28825 28831
all 28832
= 8375 2626
imp 28834 89
all 28835
imp 28836 89
+ 4060 292
= 28838 804
imp 28839 28782
imp 28837 28840
all 28841
all 28842
spec 28801 127 28804
spec 28843 17 28844
spec 28833 5 28845
spec 28821 1 28846
mp 681 28847 3354
mp 684 28848 3354
mp 687 28849 3354
mp 219 28812 28850
subst 1047 5 1 28851 3782
subst 1068 1 5 28852 3391
refl 28731
law 28854
subst 28744 5 1 28853 28855
= 1 28753
refl 686
law 28858
subst 28857 686 490 3354 28859
subst 28740 686 28731 28856 28860
subst 28739 490 28731 28861 3354
mp 28732 28737 28862
mp 17518 3354 28863
intro 28864
gen 28865
mp 28730 3354 28866
intro 28867
dne 28868
mp 37 3354 28869
intro 28870
gen 28871
mp 704 3354 28872
intro 28873
dne 28874
intro 28875
mp 712 3354 3354
intro 28877
intro 28878
mp 714 3354 28879
intro 28880
dne 28881
mp 712 28876 28882
intro 28883
mp 428 3354 3354
intro 28885
intro 28886
mp 714 3354 28887
intro 28888
dne 28889
mp 428 28884 28890
intro 28891
mp 715 28892 3354
intro 28893
mp 705 3354 3354
intro 28895
intro 28896
mp 707 3354 28897
intro 28898
dne 28899
mp 705 28894 28900
intro 28901
intro 25926
intro 28903
mp 707 3354 28904
intro 28905
dne 28906
mp 700 28902 28907
intro 28908
mp 708 28909 3354
intro 28910
intro 28911
gen 28912
gen 28913
gen 28914
gen 28915
mp 721 28728 28916
intro 28917
s 28738
+ 28919 1
= 28920 28738
imp 28921 89
all 28922
imp 28923 89
spec 196 683 3354
+ 28753 1
= 28926 28738
imp 28927 89
all 28928
imp 28929 89
= 28920 28753
imp 28931 89
all 28932
imp 28933 89
+ 18110 490
s 28935
+ 28936 1
+ 20077 142
= 28937 28938
imp 28939 89
all 28940
imp 28941 89
+ 28938 1
= 28943 5
imp 28944 89
all 28945
imp 28946 89
= 28937 5
imp 28948 89
all 28949
imp 28950 89
imp 28947 28951
imp 28942 28952
* 2058 142
+ 28954 292
s 28955
+ 28956 1
= 28957 17
imp 28958 89
all 28959
imp 28960 89
= 28957 5
imp 28962 89
all 28963
imp 28964 89
imp 123 28965
imp 28961 28966
all 28967
s 683
spec 140 28969 3354
spec 28968 686 28970
spec 28953 683 28971
+ 17664 677
+ 28973 1
= 28974 28753
imp 28975 89
all 28976
imp 28977 89
= 28920 28973
imp 28979 89
all 28980
imp 28981 89
+ 18110 903
= 28937 28983
imp 28984 89
all 28985
imp 28986 89
+ 28983 1
= 28988 5
imp 28989 89
all 28990
imp 28991 89
imp 28992 28951
imp 28987 28993
+ 682 675
spec 28968 28995 28970
spec 28994 686 28996
+ 17664 675
+ 28998 1
= 28999 28973
imp 29000 89
all 29001
imp 29002 89
= 28920 28998
imp 29004 89
all 29005
imp 29006 89
+ 18110 677
= 28937 29008
imp 29009 89
all 29010
imp 29011 89
+ 29008 1
= 29013 5
imp 29014 89
all 29015
imp 29016 89
imp 29017 28951
imp 29012 29018
+ 682 424
spec 28968 29020 28970
spec 29019 28995 29021
= 28969 29020
= 28919 1
imp 29024 28951
spec 125 28969 3354
spec 29025 29020 29026
= 1 28998
addS 682 127
law 29029
refl 29020
law 29031
subst 29028 29020 28969 29030 29032
mp 29023 29027 29033
mp 29007 29022 29034
= 20065 17664
imp 29036 89
all 29037
imp 29038 89
+ 18110 1
= 29040 18110
imp 29041 89
all 29042
imp 29043 89
+ 18110 5
= 29013 29045
imp 29046 89
all 29047
imp 29048 89
imp 20005 29049
imp 29044 29050
+ 28954 1
= 29052 28954
imp 29053 89
all 29054
imp 29055 89
+ 28954 17
+ 29057 1
+ 28954 5
= 29058 29059
imp 29060 89
all 29061
imp 29062 89
imp 123 29063
imp 29056 29064
all 29065
+ 26898 1
= 29067 127
imp 29068 89
all 29069
imp 29070 89
+ 26898 17
+ 29072 1
= 29073 150
imp 29074 89
all 29075
imp 29076 89
imp 123 29077
imp 29071 29078
all 29079
all 29080
spec 159 682 3354
spec 29081 682 29082
spec 29066 424 29083
spec 29051 675 29084
spec 107 682 3354
mp 29039 29085 29086
mp 681 29087 3354
mp 29003 29035 29088
mp 28982 28997 29089
+ 1982 1
= 29091 28753
imp 29092 89
all 29093
imp 29094 89
= 28974 1982
imp 29096 89
all 29097
imp 29098 89
= 28988 20077
imp 29100 89
all 29101
imp 29102 89
= 20078 5
imp 29104 89
all 29105
imp 29106 89
imp 29107 28992
imp 29103 29108
+ 28954 2058
+ 29110 1
= 29111 17
imp 29112 89
all 29113
imp 29114 89
= 29111 5
imp 29116 89
all 29117
imp 29118 89
imp 123 29119
imp 29115 29120
all 29121
spec 140 28995 3354
spec 29122 685 29123
spec 29109 686 29124
* 677 183
+ 29126 1
= 29127 1982
imp 29128 89
all 29129
imp 29130 89
= 28974 29126
imp 29132 89
all 29133
imp 29134 89
* 903 424
= 28988 29136
imp 29137 89
all 29138
imp 29139 89
+ 29136 1
= 29141 5
imp 29142 89
all 29143
imp 29144 89
imp 29145 28992
imp 29140 29146
* 675 6
spec 29122 29148 29123
spec 29147 685 29149
= 28995 29148
= 28973 1
imp 29152 28992
spec 125 28995 3354
spec 29153 29148 29154
= 1 29126
mulS 675 5
law 29157
refl 29148
law 29159
subst 29156 29148 28995 29158 29160
mp 29151 29155 29161
mp 29135 29150 29162
= 29141 2541
imp 29164 89
all 29165
imp 29166 89
imp 5175 29167
imp 18109 29168
= 8375 2058
imp 29170 89
all 29171
imp 29172 89
= 21007 4060
imp 29174 89
all 29175
imp 29176 89
imp 123 29177
imp 29173 29178
all 29179
= 26798 127
imp 29181 89
all 29182
imp 29183 89
* 2626 17
+ 29185 1
= 29186 163
imp 29187 89
all 29188
imp 29189 89
imp 123 29190
imp 29184 29191
all 29192
all 29193
spec 172 675 3354
spec 29194 675 29195
spec 29180 6 29196
spec 29169 1 29197
mp 18105 29198 18148
mp 201 29199 3354
mp 29131 29163 29200
mp 29099 29125 29201
= 686 686
spec 29093 17 3354
mp 29203 29204 28859
intro 29205
mp 29095 29202 29206
mp 28978 29090 29207
mp 28934 28972 29208
= 686 683
= 28753 1
imp 29211 28947
spec 125 686 3354
spec 29212 683 29213
= 1 28738
refl 683
law 29216
subst 29215 683 490 3354 29217
subst 29211 490 683 29218 3354
mp 29210 29214 29219
mp 28930 29209 29220
mp 28924 28925 29221
intro 29222
mp 201 29223 22015
intro 29224
dne 29225
intro 29226
intro 29227
intro 29228
gen 29229
gen 29230
gen 29231
gen 29232
gen 29233
gen 29234
mp 696 28918 29235
intro 29236
+ 5 283
= 29238 142
spec 16208 283 3354
* 5 546
+ 17 29241
= 29242 1
spec 9962 283 9963
subst 29243 284 142 28703 29244
mp 29239 29240 29245
intro 29246
mp 16210 3354 29247
intro 29248
gen 29249
mp 287 28698 29250
intro 29251
dne 29252
intro 29253
gen 29254
gen 29255
gen 29256
gen 29257
mp 674 29237 29258
intro 29259
s 25048
* 29261 1
* 10609 17
s 29263
= 29262 29264
imp 29265 89
all 29266
imp 29267 89
imp 1000 29268
all 29269
imp 29270 89
all 29271
imp 219 494
imp 370 29273
all 29274
* 6 292
s 29276
* 29277 1
* 26421 17
s 29279
= 29278 29280
imp 29281 89
all 29282
imp 29283 89
imp 541 29284
all 29285
imp 29286 89
all 29287
imp 29288 89
imp 29275 29289
imp 485 29290
spec 560 17 3354
spec 29291 5 29292
mp 611 29293 3354
mp 618 29294 3354
+ 28002 127
= 5 29296
imp 29297 89
all 29298
imp 29299 89
imp 29300 89
imp 28561 29301
imp 29302 89
imp 813 27677
imp 797 29304
all 29305
all 29306
imp 29307 89
imp 29303 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
s 28700
* 545 490
+ 29315 17
* 29314 29316
+ 490 29317
= 29318 580
imp 29319 89
all 29320
imp 29321 89
imp 29322 89
imp 578 29323
imp 29324 89
* 28024 127
s 29326
* 28023 636
+ 29328 142
* 29327 29329
+ 636 29330
= 29331 638
imp 29332 89
all 29333
imp 29334 89
imp 29335 89
imp 635 29336
imp 29337 89
imp 645 29338
imp 629 29339
all 29340
all 29341
imp 29342 89
imp 29325 29343
imp 29344 89
s 443
* 277 142
+ 29347 5
* 29346 29348
+ 142 29349
spec 29311 29350 3354
= 25 545
imp 29352 89
all 29353
imp 29354 89
spec 20174 277 20175
= 143 545
imp 29357 89
all 29358
imp 29359 89
imp 4041 136
imp 24975 29361
spec 24032 127 24033
spec 29362 277 29363
mp 16128 29364 3354
+ 26310 1
= 29366 545
imp 29367 89
all 29368
imp 29369 89
= 143 26310
imp 29371 89
all 29372
imp 29373 89
* 51 490
= 4037 29375
imp 29376 89
all 29377
imp 29378 89
+ 29375 1
= 29380 5
imp 29381 89
all 29382
imp 29383 89
imp 29384 4041
imp 29379 29385
spec 5150 9946 5151
spec 29386 277 29387
= 127 9946
spec 25399 9946 25400
= 1 26310
spec 56 127 3354
refl 9946
law 29393
subst 29391 9946 127 29392 29394
mp 29389 29390 29395
mp 29374 29388 29396
= 29380 682
imp 29398 89
all 29399
imp 29400 89
imp 4041 29401
imp 22374 29402
= 257 677
imp 29404 89
all 29405
imp 29406 89
+ 9211 1
= 29408 1982
imp 29409 89
all 29410
imp 29411 89
imp 123 29412
imp 29407 29413
all 29414
= 29408 163
imp 29416 89
all 29417
imp 29418 89
imp 123 29419
imp 611 29420
all 29421
all 29422
spec 172 51 3354
spec 29423 183 29424
spec 29415 127 29425
spec 29403 127 29426
spec 361 17 3354
mp 22370 29427 29428
mp 5064 29429 5108
mp 29370 29397 29430
mp 29360 29365 29431
mp 29355 29356 29432
mp 578 3354 29433
* 1 29348
+ 29435 142
* 29436 278
+ 29437 5
= 29350 29438
spec 29320 29436 3354
s 588
* 29441 29316
+ 490 29442
* 1 29316
+ 29444 490
* 29445 546
+ 29446 17
= 29443 29447
s 28562
* 10608 292
+ 29450 5
* 29449 29451
+ 292 29452
* 1 29451
+ 29454 292
* 29455 10609
+ 29456 5
= 29453 29457
all 29458
s 28585
* 28023 17
+ 29461 5
* 29460 29462
+ 17 29463
* 1 29462
+ 29465 17
* 29466 28024
+ 29467 5
= 29464 29468
all 29469
all 29470
spec 573 277 3354
spec 29471 142 29472
spec 29459 5 29473
spec 29448 1 29474
mp 29439 29440 29475
intro 29476
mp 29322 29434 29477
intro 29478
mp 29325 3354 29479
= 28640 29330
imp 29481 89
all 29482
imp 29483 89
* 27225 1
= 29485 5
imp 29486 89
all 29487
imp 29488 89
+ 804 5
= 29490 27262
imp 29491 89
all 29492
imp 29493 89
imp 29494 89
imp 27261 29495
imp 29496 89
imp 29489 29497
imp 27269 29498
+ 29450 127
* 29264 29500
= 184 27271
imp 29502 89
all 29503
imp 29504 89
+ 27276 17
= 837 29506
imp 29507 89
all 29508
imp 29509 89
imp 29510 89
imp 29505 29511
imp 29512 89
* 27271 1
= 29514 5
imp 29515 89
all 29516
imp 29517 89
+ 837 5
= 29519 29506
imp 29520 89
all 29521
imp 29522 89
imp 29523 89
imp 29505 29524
imp 29525 89
imp 29518 29526
imp 29513 29527
all 29528
= 184 27780
imp 29530 89
all 29531
imp 29532 89
+ 27785 17
= 2363 29534
imp 29535 89
all 29536
imp 29537 89
imp 29538 89
imp 29533 29539
imp 29540 89
* 27780 1
= 29542 5
imp 29543 89
all 29544
imp 29545 89
+ 2363 5
= 29547 29534
imp 29548 89
all 29549
imp 29550 89
imp 29551 89
imp 29533 29552
imp 29553 89
imp 29546 29554
imp 29541 29555
all 29556
all 29557
= 2523 580
imp 29559 89
all 29560
imp 29561 89
imp 29562 89
imp 578 29563
imp 29564 89
+ 2523 5
= 29566 580
imp 29567 89
all 29568
imp 29569 89
imp 29570 89
imp 578 29571
imp 29572 89
imp 592 29573
imp 29565 29574
all 29575
all 29576
all 29577
spec 606 292 3354
spec 29578 490 29579
spec 29558 5 29580
spec 29529 1 29581
spec 29499 29501 29582
mp 645 29583 3354
= 28640 29327
imp 29585 89
all 29586
imp 29587 89
* 903 636
s 29589
* 29590 142
s 29591
= 29485 29592
imp 29593 89
all 29594
imp 29595 89
* 29592 5
= 29485 29597
imp 29598 89
all 29599
imp 29600 89
imp 29596 29601
= 29514 17
imp 29603 89
all 29604
imp 29605 89
= 29514 69
imp 29607 89
all 29608
imp 29609 89
imp 29606 29610
all 29611
spec 390 29261 3354
spec 29612 29264 29613
spec 29602 29500 29614
* 6 636
s 29616
* 29617 1
= 29618 29592
imp 29619 89
all 29620
imp 29621 89
imp 12456 29622
spec 29623 5 3354
mp 629 29624 3354
mp 29588 29615 29625
mp 29484 29584 29626
intro 29627
intro 29628
gen 29629
gen 29630
mp 29342 29480 29631
intro 29632
mp 29345 29351 29633
intro 29634
mp 29313 3354 29635
intro 29636
gen 29637
mp 29272 29295 29638
intro 29639
dne 29640
intro 29641
intro 29642
intro 29643
gen 29644
gen 29645
gen 29646
gen 29647
mp 669 29260 29648
intro 29649
mp 578 3354 3354
intro 29651
intro 29652
mp 586 3354 29653
intro 29654
dne 29655
mp 578 3354 29656
mp 584 3354 3354
intro 29658
intro 29659
mp 586 3354 29660
intro 29661
dne 29662
= 5079 29296
imp 29664 89
all 29665
imp 29666 89
= 28562 17
imp 29668 89
all 29669
+ 28029 142
= 3898 29671
imp 29672 89
all 29673
imp 29674 89
* 8 10609
+ 29676 127
= 5079 29677
spec 29673 8 3354
* 18 28024
+ 29680 142
= 4995 29681
* 5 10609
+ 29683 127
subst 7895 292 29684 3354 8175
* 17 28024
+ 29686 142
+ 29687 1
= 29688 29681
* 28024 5
= 1 29690
refl 28562
law 29692
subst 29691 28562 17 3354 29693
subst 1028 17 28562 29694 12015
+ 29687 29690
= 29696 1
* 1 7663
* 5 7663
+ 24413 127
+ 29699 29700
+ 5 29701
+ 7309 29702
+ 29698 29703
+ 1 29704
= 1 29681
= 29681 1
+ 29699 24413
+ 5 29708
+ 7309 29709
+ 29698 29710
+ 1 29711
+ 29712 127
* 5 8206
* 17 8206
+ 29715 16932
+ 17 29716
+ 17055 29717
+ 29714 29718
+ 5 29719
+ 29720 142
= 29721 1
+ 29711 127
+ 1 29723
+ 29719 142
+ 5 29725
= 29726 8
= 29725 1
+ 29710 127
+ 29698 29729
+ 29718 142
+ 29714 29731
+ 29714 1
= 29732 29733
= 29731 1
+ 29709 127
+ 7309 29736
+ 29717 142
+ 17055 29738
= 29739 24375
= 29738 1
+ 29708 127
+ 5 29742
+ 29716 142
+ 17 29744
= 29745 25
+ 29716 1
+ 29715 24418
= 29747 29748
* 127 8271
+ 29750 5
+ 29751 1
+ 29750 8
= 29752 29753
all 29754
spec 23 29699 3354
spec 29755 24413 29756
spec 29749 127 29757
refl 29743
law 29759
subst 29746 29742 29701 29758 29760
+ 29717 1
+ 17 29747
= 29762 29763
spec 21908 29708 21909
spec 29764 127 29765
subst 29741 29743 29702 29761 29766
refl 29737
law 29768
subst 29740 29736 29702 29767 29769
+ 29718 1
+ 17055 29762
= 29771 29772
+ 17057 5
+ 29774 1
+ 17057 8
= 29775 29776
all 29777
spec 23 7309 3354
spec 29778 29709 29779
spec 29773 127 29780
subst 29735 29737 29703 29770 29781
refl 29730
law 29783
subst 29734 29729 29703 29782 29784
+ 29719 1
+ 29714 29771
= 29786 29787
* 17 8271
+ 29789 5
+ 29790 1
+ 29789 8
= 29791 29792
all 29793
spec 23 29698 3354
spec 29794 29710 29795
spec 29788 127 29796
subst 29728 29730 29704 29785 29797
refl 29724
law 29799
subst 29727 29723 29704 29798 29800
+ 29720 1
+ 5 29786
= 29802 29803
spec 22 29711 11518
spec 29804 127 29805
subst 29722 29724 29705 29801 29806
= 29681 5232
= 29680 1
+ 7663 490
+ 51 29810
* 13 29811
+ 8206 292
+ 51 29813
* 10138 29814
= 29815 1
+ 29698 7309
+ 1 29817
+ 29818 29709
+ 29714 17055
+ 5 29820
+ 29821 29717
= 29822 1
+ 29817 29709
+ 1 29824
+ 29820 29717
+ 5 29826
= 29827 8
+ 29820 1
+ 29714 24375
= 29829 29830
spec 29794 7309 29795
spec 29831 29709 29832
refl 29825
law 29834
subst 29828 29824 29711 29833 29835
+ 29821 1
+ 5 29829
= 29837 29838
spec 22 29817 11518
spec 29839 29709 29840
subst 29823 29825 29712 29836 29841
* 1 29811
* 5 29811
+ 29843 29844
* 5 29814
* 17 29814
+ 29846 29847
= 29848 1
+ 29818 29844
+ 29821 29847
= 29851 29837
= 29847 1
* 5 29810
+ 6164 29854
* 17 29813
+ 15479 29856
= 29857 1
+ 5 29854
+ 17 29856
= 29860 25
+ 8206 1
* 17 29862
+ 29715 70
= 29863 29864
spec 19495 7663 19496
spec 29865 490 29866
refl 29859
law 29868
subst 29861 29854 29708 29867 29869
+ 1 29856
= 29857 29871
refl 29855
law 29873
subst 29872 6164 5 6165 29874
subst 29858 29859 29709 29870 29875
spec 19491 29810 19497
subst 29853 29855 29709 29876 29877
refl 29850
law 29879
subst 29852 29844 29709 29878 29880
+ 1 29847
= 29848 29882
= 29846 1
* 1 29810
+ 52 29885
* 5 29813
+ 6164 29887
= 29888 1
+ 1 29885
+ 5 29887
= 29891 8
* 5 29862
+ 29714 59
= 29893 29894
spec 73 7663 12190
spec 29895 490 29896
refl 29890
law 29898
subst 29892 29885 29817 29897 29899
+ 1 29887
= 29888 29901
refl 29886
law 29903
subst 29902 52 1 6217 29904
subst 29889 29890 29818 29900 29905
spec 12189 29810 12191
subst 29884 29886 29818 29906 29907
refl 29845
law 29909
subst 29883 29843 29818 29908 29910
subst 29849 29850 29819 29881 29911
* 10138 1
+ 59 70
= 29913 29914
spec 80 1 3354
spec 79 5 29916
spec 29915 29811 29917
subst 29816 29845 29819 29912 29918
subst 29816 29819 29712 29842 29919
* 13 10609
* 10138 28024
= 29922 29913
= 28024 1
+ 29810 51
+ 29813 51
= 29926 1
+ 51 490
+ 7663 29928
+ 8206 257
+ 51 29862
= 29930 29931
+ 8271 8
+ 8271 1
+ 5 29934
= 29933 29935
all 29936
spec 34 7663 3354
spec 29937 51 29938
spec 29932 490 29939
+ 7663 4921
+ 292 51
+ 8206 29942
= 29943 29862
spec 23630 51 23631
refl 29941
law 29946
subst 29944 4921 29928 29945 29947
+ 29813 1
+ 8206 4984
= 29949 29950
+ 8271 5
+ 29952 1
= 29953 29933
all 29954
spec 23 7663 3354
spec 29955 490 29956
spec 29951 51 29957
subst 29927 29941 29929 29948 29958
subst 29927 29929 29811 29940 29959
s 29810
= 1 29926
+ 29810 0
s 29963
+ 29813 0
s 29965
= 29966 208
add0 29810
law 29968
refl 29964
law 29970
subst 29967 29963 29810 29969 29971
addS 29810 0
law 29973
subst 29927 29964 29961 29972 29974
refl 29925
law 29976
subst 29962 29925 29961 29975 29977
= 28024 208
= 28023 1
* 4907 490
* 29928 292
= 29982 1
+ 490 7663
spec 23630 7663 23631
+ 29375 7663
* 51 292
+ 29987 8206
+ 1 8206
= 29988 29989
spec 56 490 3354
refl 29986
law 29992
subst 29990 29375 490 29991 29993
* 29928 1
+ 55 1238
= 29995 29996
spec 6711 142 6712
spec 29997 490 29998
subst 29983 29986 29984 29994 29999
subst 29983 29984 29810 29985 30000
= 28023 8239
= 677 1
= 1 4921
= 4921 1
= 4342 208
add0 142
law 30007
refl 20950
law 30009
subst 30006 20949 142 30008 30010
addS 142 0
law 30012
subst 30005 20950 675 30011 30013
refl 4919
law 30015
subst 30004 4919 675 30014 30016
subst 30003 4919 4907 4927 30017
refl 10608
law 30019
subst 30002 675 4907 30018 30020
subst 29980 29981 29810 30001 30021
refl 10609
law 30023
subst 29979 10608 29810 30022 30024
subst 29924 29961 29925 29978 30025
subst 29924 29925 29811 29960 30026
refl 29921
law 30028
subst 29923 10609 29811 30027 30029
= 29680 28029
refl 29676
law 30032
subst 30031 8 13 12277 30033
subst 29809 29921 29812 30030 30034
subst 29809 29812 29712 29920 30035
refl 29677
law 30037
subst 29808 29676 29712 30036 30038
subst 29707 29713 29705 29807 30039
subst 29706 29677 29705 30040 30038
+ 29702 29818
+ 16932 142
+ 29715 30043
+ 17 30044
+ 30045 29821
= 30046 1
+ 7309 29701
+ 29698 30048
+ 1 30049
+ 5 30050
+ 17055 30044
+ 29714 30052
+ 5 30053
+ 17 30054
= 30055 1
+ 5 30049
+ 1 30057
+ 17 30053
+ 5 30059
= 30060 8
= 30059 1
+ 5 30048
+ 29698 30063
+ 17 30052
+ 29714 30065
= 30066 29733
+ 17 24375
+ 17055 25
= 30068 30069
spec 12156 7309 12157
spec 30070 29701 30071
refl 30064
law 30073
subst 30067 30063 29703 30072 30074
+ 17 29733
+ 29714 25
= 30076 30077
spec 12156 29698 12157
spec 30078 30048 30079
subst 30062 30064 29704 30075 30080
refl 30058
law 30082
subst 30061 30057 29704 30081 30083
spec 32 30049 12158
subst 30056 30058 29705 30084 30085
+ 29701 29818
+ 5 30087
+ 30044 29821
+ 17 30089
= 30090 25
= 30089 1
+ 7309 29700
+ 29698 30093
+ 1 30094
+ 29699 30095
+ 17055 30043
+ 29714 30097
+ 5 30098
+ 29715 30099
= 30100 1
+ 29699 30094
+ 1 30102
+ 29715 30098
+ 5 30104
= 30105 8
= 30104 1
+ 29699 30093
+ 29698 30108
+ 29715 30097
+ 29714 30110
= 30111 29733
+ 29715 24375
+ 29715 1
+ 17055 30114
= 30113 30115
+ 29750 1
+ 5 30117
= 29753 30118
all 30119
spec 34 29699 3354
spec 30120 7309 30121
spec 30116 29700 30122
refl 30109
law 30124
subst 30112 30108 30048 30123 30125
+ 29715 29733
+ 29714 30114
= 30127 30128
spec 30120 29698 30121
spec 30129 30093 30130
subst 30107 30109 30049 30126 30131
refl 30103
law 30133
subst 30106 30102 30049 30132 30134
+ 29715 8
+ 5 30114
= 30136 30137
spec 30120 1 30121
spec 30138 30094 30139
subst 30101 30103 30050 30135 30140
+ 29700 29818
+ 29699 30142
+ 30043 29821
+ 29715 30144
= 30145 30114
= 30144 1
+ 29698 24373
+ 1 30148
+ 24413 30149
+ 17055 142
+ 29714 30151
+ 5 30152
+ 16932 30153
= 30154 1
+ 24413 30148
+ 1 30156
+ 16932 30152
+ 5 30158
= 30159 8
= 30158 1
+ 24413 24373
+ 29698 30162
+ 16932 30151
+ 29714 30164
= 30165 29733
+ 16932 24375
+ 17055 24418
= 30167 30168
+ 7087 8
+ 7087 1
+ 5 30171
= 30170 30172
all 30173
spec 34 24413 3354
spec 30174 7309 30175
spec 30169 127 30176
refl 30163
law 30178
subst 30166 30162 30093 30177 30179
+ 16932 29733
+ 29714 24418
= 30181 30182
spec 30174 29698 30175
spec 30183 24373 30184
subst 30161 30163 30094 30180 30185
refl 30157
law 30187
subst 30160 30156 30094 30186 30188
+ 16932 8
+ 5 24418
= 30190 30191
spec 30174 1 30175
spec 30192 30148 30193
subst 30155 30157 30095 30189 30194
+ 127 29818
+ 24413 30196
+ 142 29821
+ 16932 30198
= 30199 24418
= 30198 1
+ 127 29817
+ 1 30202
+ 142 29820
+ 5 30204
= 30205 8
= 30204 1
+ 29698 24381
+ 29714 24383
= 30209 29733
refl 30208
law 30211
subst 30210 24381 24373 24386 30212
+ 142 29733
+ 29714 143
= 30214 30215
spec 5245 29698 5246
spec 30216 7309 30217
subst 30207 30208 30148 30213 30218
refl 30203
law 30220
subst 30206 30202 30148 30219 30221
spec 5245 1 5246
spec 4914 29817 30223
subst 30201 30203 30149 30222 30224
refl 30197
law 30226
subst 30200 30196 30149 30225 30227
+ 30043 1
+ 16932 143
= 30229 30230
+ 7087 5
+ 30232 1
= 30233 30170
all 30234
spec 23 24413 3354
spec 30235 127 30236
spec 30231 29818 30237
subst 30147 30197 30150 30228 30238
subst 30147 30150 30095 30195 30239
refl 30143
law 30241
subst 30146 30142 30095 30240 30242
+ 30044 1
+ 29715 30229
= 30244 30245
spec 29755 29700 29756
spec 30246 29818 30247
subst 30092 30143 30096 30243 30248
subst 30092 30096 30050 30141 30249
refl 30088
law 30251
subst 30091 30087 30050 30250 30252
+ 30045 1
+ 17 30244
= 30254 30255
spec 21908 29701 21909
spec 30256 29818 30257
subst 30047 30088 30051 30253 30258
subst 30047 30051 29705 30086 30259
+ 29702 28562
+ 30045 29690
= 30262 30254
= 29690 1
* 29811 1
* 29814 5
= 30266 1
* 29810 1
+ 55 30268
* 29813 5
+ 258 30270
= 30271 1
+ 1 30268
+ 5 30270
= 30274 8
= 30270 1
+ 8959 1238
* 8206 5
+ 30278 1393
= 30279 1
+ 29698 1238
+ 29714 1393
= 30282 29733
refl 30281
law 30284
subst 30283 1238 7309 8995 30285
= 30279 25532
= 30278 1
* 142 7309
* 490 17055
= 30290 1
* 7307 490
* 24413 1
* 5 1238
= 30293 30294
spec 85 142 16027
spec 30295 490 30296
* 1151 490
* 1235 292
= 30299 8239
refl 30298
law 30301
subst 30300 1151 7307 7312 30302
= 1 30299
spec 8232 1 8233
spec 8925 490 30305
subst 30304 30298 30289 30306 30302
subst 30291 30298 30292 30303 30307
subst 30291 30292 29698 30297 30308
* 490 1393
= 30310 1238
refl 8960
law 30312
subst 30311 1238 7309 8995 30313
spec 8280 1 8281
subst 30288 8960 30289 30314 30315
subst 30288 30289 29698 30309 30316
refl 30277
law 30318
subst 30287 8959 29698 30317 30319
subst 30280 30281 29817 30286 30320
* 29813 1
+ 8278 1395
= 30322 30323
* 29952 1
+ 8310 59
= 30325 30326
all 30327
spec 80 7663 3354
spec 30328 490 30329
spec 30324 1 30330
subst 30276 30277 29817 30321 30331
refl 30273
law 30333
subst 30275 30268 29817 30332 30334
+ 1 30270
= 30271 30336
refl 30269
law 30338
subst 30337 55 1 18393 30339
subst 30272 30273 29818 30335 30340
* 29814 1
+ 55 30322
= 30342 30343
spec 6711 29810 6712
spec 30344 1 30345
subst 30267 30269 29818 30341 30346
= 29690 64
subst 30348 10609 29811 30027 29693
subst 30264 30265 29818 30347 30349
refl 30261
law 30351
subst 30263 28562 29818 30350 30352
+ 1 29690
= 29696 30354
= 29687 1
= 29687 5232
= 29686 1
= 29686 70
refl 29683
law 30360
subst 30359 10609 29811 30027 30361
subst 30358 29844 29709 29878 30362
refl 29684
law 30364
subst 30357 29683 29709 30363 30365
subst 30356 29736 29702 29767 30366
+ 29684 28562
refl 30368
law 30369
subst 30355 29684 29702 30367 30370
subst 29697 30261 30042 30353 30371
subst 29697 30042 29705 30260 30372
subst 29697 29705 29677 30041 30373
subst 29689 28562 17 29695 30374
subst 29682 29684 292 29685 30375
mp 29678 29679 30376
intro 30377
mp 29675 3354 30378
intro 30379
gen 30380
mp 29670 3354 30381
intro 30382
dne 30383
mp 29667 3354 30384
intro 30385
gen 30386
mp 583 29663 30387
intro 30388
dne 30389
mp 597 29657 30390
intro 30391
intro 30392
intro 30393
gen 30394
gen 30395
gen 30396
gen 30397
gen 30398
mp 607 29650 30399
intro 30400
* 780 1178
+ 127 30402
= 30403 1
* 1 10637
* 17 20237
* 1 30406
+ 17 2270
+ 5 30408
+ 30407 30409
+ 16010 30410
+ 30405 30411
+ 64 30412
* 5 1178
+ 30414 127
* 30415 675
+ 30416 17
= 1 30417
= 30417 1
+ 30407 30408
+ 16010 30420
+ 30405 30421
+ 64 30422
+ 30423 5
* 5 2265
* 127 20286
* 5 30426
+ 127 2908
+ 30427 30428
+ 15923 30429
+ 30425 30430
+ 7719 30431
+ 30432 17
= 30433 1
+ 30422 5
+ 64 30435
+ 30431 17
+ 7719 30437
= 30438 12251
= 30437 1
+ 30421 5
+ 30405 30441
+ 30430 17
+ 30425 30443
+ 30425 1
= 30444 30445
= 30443 1
+ 30420 5
+ 16010 30448
+ 30429 17
+ 15923 30450
+ 15923 1
= 30451 30452
= 30450 1
+ 30408 5
+ 30407 30455
+ 30428 17
+ 30427 30457
+ 30427 1
= 30458 30459
= 30457 1
+ 5 2270
+ 17 30462
+ 127 25
+ 17 128
= 30464 30465
spec 4915 5 4916
spec 30466 2270 30467
+ 17 12292
+ 2908 17
+ 127 30470
= 30471 128
+ 2908 1
+ 1 2908
= 30473 30474
spec 15 2270 3354
spec 30475 5 30476
refl 30469
law 30478
subst 30472 12292 30462 30477 30479
+ 30428 1
+ 127 30473
= 30481 30482
spec 4937 2270 4938
spec 30483 5 30484
subst 30461 30469 30463 30480 30485
subst 30461 30463 30409 30468 30486
refl 30456
law 30488
subst 30460 30455 30409 30487 30489
+ 30429 1
+ 30427 30481
= 30491 30492
* 142 20385
* 17 30494
+ 30495 5
+ 30496 1
+ 30495 8
= 30497 30498
all 30499
spec 23 30407 3354
spec 30500 30408 30501
spec 30493 5 30502
subst 30454 30456 30410 30490 30503
refl 30449
law 30505
subst 30453 30448 30410 30504 30506
+ 30430 1
+ 15923 30491
= 30508 30509
* 17 7663
+ 30511 5
+ 30512 1
+ 30511 8
= 30513 30514
all 30515
spec 23 16010 3354
spec 30516 30420 30517
spec 30510 5 30518
subst 30447 30449 30411 30507 30519
refl 30442
law 30521
subst 30446 30441 30411 30520 30522
+ 30431 1
+ 30425 30508
= 30524 30525
* 17 2911
+ 30527 5
+ 30528 1
+ 30527 8
= 30529 30530
all 30531
spec 23 30405 3354
spec 30532 30421 30533
spec 30526 5 30534
subst 30440 30442 30412 30523 30535
refl 30436
law 30537
subst 30439 30435 30412 30536 30538
+ 30432 1
+ 7719 30524
= 30540 30541
spec 12295 30422 12296
spec 30542 5 30543
subst 30434 30436 30413 30539 30544
= 30417 42
= 30416 1
+ 16010 17
+ 64 30548
* 30549 4971
+ 15923 127
+ 7719 30551
* 30552 4907
= 30553 1
+ 64 30405
+ 30555 30421
+ 7719 30425
+ 30557 1
+ 7719 30445
= 30558 30559
spec 12295 30405 12296
spec 30560 30421 30561
* 64 4971
* 30548 4971
+ 30563 30564
* 7719 4907
* 30551 4907
+ 30566 30567
= 30568 1
+ 30555 30564
+ 30557 30567
= 30571 30558
= 30567 1
+ 16010 30407
+ 30574 30408
+ 15923 30427
+ 30576 1
+ 15923 30459
= 30577 30578
spec 30516 30407 30517
spec 30579 30408 30580
* 16010 4971
* 17 4971
+ 30582 30583
* 15923 4907
* 127 4907
+ 30585 30586
= 30587 1
+ 30574 30583
+ 30576 30586
= 30590 30577
= 30586 1
+ 15479 2270
+ 6230 2908
= 30594 30474
refl 30593
law 30596
subst 30595 15479 17 15480 30597
* 127 257
+ 6230 379
= 30599 30600
= 11717 11722
all 30602
spec 74 17 3354
spec 30603 51 30604
spec 30601 127 30605
subst 30592 30593 30408 30598 30606
refl 30589
law 30608
subst 30591 30583 30408 30607 30609
+ 1 30586
= 30587 30611
= 30585 1
* 16010 51
* 16010 127
+ 30614 30615
* 15923 51
* 15923 142
+ 30617 30618
= 30619 1
+ 16010 30615
+ 15923 30618
= 30622 30452
= 30618 1
* 2270 127
* 1 30625
* 2908 142
* 5 30627
= 30628 59
spec 16079 127 16080
refl 30626
law 30631
subst 30629 30625 30406 30630 30632
* 15923 1
* 5 16077
= 30634 30635
spec 85 2270 16027
spec 30636 127 30637
subst 30624 30626 30407 30633 30638
refl 30621
law 30640
subst 30623 30615 30407 30639 30641
+ 1 30618
= 30619 30643
spec 53 16010 3354
refl 30616
law 30646
subst 30644 30614 16010 30645 30647
subst 30620 30621 30574 30642 30648
* 15923 257
+ 30617 30634
= 30650 30651
* 30511 8
* 30511 5
* 30511 1
+ 30654 30655
= 30653 30656
all 30657
spec 74 16010 3354
spec 30658 51 30659
spec 30652 127 30660
subst 30613 30616 30574 30649 30661
refl 30584
law 30663
subst 30612 30582 30574 30662 30664
subst 30588 30589 30575 30610 30665
* 30551 1
+ 30634 379
= 30667 30668
* 30512 1
+ 30655 59
= 30670 30671
all 30672
spec 80 16010 3354
spec 30673 17 30674
spec 30669 4971 30675
subst 30573 30584 30575 30666 30676
subst 30573 30575 30421 30581 30677
refl 30570
law 30679
subst 30572 30564 30421 30678 30680
+ 1 30567
= 30568 30682
= 30566 1
* 64 51
* 64 127
+ 30685 30686
* 7719 51
* 7719 142
+ 30688 30689
= 30690 1
+ 64 30686
+ 7719 30689
= 30693 12251
* 7719 1
* 5 70
= 30695 30696
spec 85 5 16027
spec 30697 127 30698
refl 30692
law 30700
subst 30694 30686 30405 30699 30701
+ 1 30689
= 30690 30703
spec 53 64 3354
refl 30687
law 30706
subst 30704 30685 64 30705 30707
subst 30691 30692 30555 30702 30708
* 7719 257
+ 30688 30695
= 30710 30711
* 2270 8
* 2270 5
+ 30714 16049
= 30713 30715
all 30716
spec 74 64 3354
spec 30717 51 30718
spec 30712 127 30719
subst 30684 30687 30555 30709 30720
refl 30565
law 30722
subst 30683 30563 30555 30721 30723
subst 30569 30570 30556 30681 30724
* 30552 1
+ 30695 30667
= 30726 30727
* 12292 1
+ 16049 59
= 30729 30730
all 30731
spec 80 64 3354
spec 30732 30548 30733
spec 30728 4971 30734
subst 30554 30565 30556 30725 30735
subst 30554 30556 30423 30562 30736
* 30549 424
* 30552 675
= 30739 30726
refl 30738
law 30741
subst 30740 424 4971 20963 30742
* 1 675
= 30416 30744
= 30415 1
+ 64 16010
+ 30747 17
+ 7719 15923
+ 30749 1
+ 7719 30452
= 30750 30751
spec 12295 16010 12296
spec 30752 17 30753
= 30415 4995
= 30414 1
* 1 30462
* 5 25
+ 7719 59
= 30758 30759
spec 73 5 12190
spec 30760 2270 30761
= 30414 59
= 1178 1
= 1178 42
refl 563
law 30766
subst 30765 474 2270 16019 30767
subst 30764 12292 30462 30477 30768
refl 566
law 30770
subst 30763 563 30462 30769 30771
subst 30756 30757 30747 30762 30772
refl 567
law 30774
subst 30755 566 30747 30773 30775
subst 30746 30748 30549 30754 30776
refl 568
law 30778
subst 30745 567 30549 30777 30779
subst 30547 30738 30550 30743 30780
subst 30547 30550 30423 30737 30781
refl 569
law 30783
subst 30546 568 30423 30782 30784
subst 30419 30424 30413 30545 30785
subst 30418 569 30413 30786 30784
+ 30407 30462
+ 16010 30788
+ 30405 30789
+ 64 30790
+ 17 30791
+ 17 2908
+ 30427 30793
+ 15923 30794
+ 30425 30795
+ 7719 30796
+ 127 30797
= 30798 1
+ 17 30790
+ 64 30800
+ 127 30796
+ 7719 30802
= 30803 12251
= 30802 1
+ 17 30789
+ 30405 30806
+ 127 30795
+ 30425 30808
= 30809 30445
= 30808 1
+ 17 30788
+ 16010 30812
+ 127 30794
+ 15923 30814
= 30815 30452
= 30814 1
+ 30407 30463
+ 127 30793
+ 30427 30819
= 30820 30459
refl 30818
law 30822
subst 30821 30463 30409 30468 30823
+ 127 30459
+ 30427 128
= 30825 30826
spec 4915 30407 4916
spec 30827 30462 30828
subst 30817 30818 30410 30824 30829
refl 30813
law 30831
subst 30816 30812 30410 30830 30832
+ 127 30452
+ 15923 128
= 30834 30835
spec 4915 16010 4916
spec 30836 30788 30837
subst 30811 30813 30411 30833 30838
refl 30807
law 30840
subst 30810 30806 30411 30839 30841
+ 127 30445
+ 30425 128
= 30843 30844
spec 4915 30405 4916
spec 30845 30789 30846
subst 30805 30807 30412 30842 30847
refl 30801
law 30849
subst 30804 30800 30412 30848 30850
+ 127 12251
+ 7719 128
= 30852 30853
spec 4915 64 4916
spec 30854 30790 30855
subst 30799 30801 30413 30851 30856
= 30403 128
= 30402 1
+ 1 9929
+ 51 30860
* 30861 30462
+ 5 15657
+ 51 30863
* 30864 30793
= 30865 1
+ 30405 30574
+ 64 30867
+ 30462 30868
+ 30425 30576
+ 7719 30870
+ 30793 30871
= 30872 1
+ 30407 2270
+ 16010 30874
+ 30405 30875
+ 64 30876
+ 5 30877
+ 30427 2908
+ 15923 30879
+ 30425 30880
+ 7719 30881
+ 17 30882
= 30883 1
+ 5 30876
+ 64 30885
+ 17 30881
+ 7719 30887
= 30888 12251
= 30887 1
+ 5 30875
+ 30405 30891
+ 17 30880
+ 30425 30893
= 30894 30445
= 30893 1
+ 5 30874
+ 16010 30897
+ 17 30879
+ 15923 30899
= 30900 30452
+ 17 30459
+ 30427 25
= 30902 30903
spec 12156 30407 12157
spec 30904 2270 30905
refl 30898
law 30907
subst 30901 30897 30788 30906 30908
+ 17 30452
+ 15923 25
= 30910 30911
spec 12156 16010 12157
spec 30912 30874 30913
subst 30896 30898 30789 30909 30914
refl 30892
law 30916
subst 30895 30891 30789 30915 30917
+ 17 30445
+ 30425 25
= 30919 30920
spec 12156 30405 12157
spec 30921 30875 30922
subst 30890 30892 30790 30918 30923
refl 30886
law 30925
subst 30889 30885 30790 30924 30926
+ 17 12251
= 30928 12290
spec 12156 64 12157
spec 30929 30876 30930
subst 30884 30886 30791 30927 30931
+ 2270 30868
+ 5 30933
+ 2908 30871
+ 17 30935
= 30936 25
= 30935 1
+ 2270 30867
+ 64 30939
+ 2908 30870
+ 7719 30941
= 30942 12251
= 30941 1
+ 2270 30574
+ 30405 30945
+ 2908 30576
+ 30425 30947
= 30948 30445
= 30947 1
+ 2270 30407
+ 16010 30951
+ 2908 30427
+ 15923 30953
= 30954 30452
spec 30475 30407 30476
refl 30952
law 30957
subst 30955 30951 30874 30956 30958
+ 2908 30452
+ 15923 30473
= 30960 30961
+ 7663 8
+ 7663 1
+ 5 30964
= 30963 30965
all 30966
spec 34 2270 3354
spec 30967 16010 30968
spec 30962 30407 30969
subst 30950 30952 30875 30959 30970
refl 30946
law 30972
subst 30949 30945 30875 30971 30973
+ 2908 30445
+ 30425 30473
= 30975 30976
spec 30967 30405 30968
spec 30977 30574 30978
subst 30944 30946 30876 30974 30979
refl 30940
law 30981
subst 30943 30939 30876 30980 30982
+ 2908 12251
+ 7719 30473
= 30984 30985
spec 30967 64 30968
spec 30986 30867 30987
subst 30938 30940 30877 30983 30988
refl 30934
law 30990
subst 30937 30933 30877 30989 30991
+ 30793 1
+ 17 30473
= 30993 30994
spec 21908 2270 21909
spec 30995 30868 30996
subst 30873 30934 30878 30992 30997
subst 30873 30878 30791 30932 30998
* 51 30462
* 30860 30462
+ 31000 31001
* 51 30793
* 30863 30793
+ 31003 31004
= 31005 1
+ 30462 31001
+ 30793 31004
= 31008 30993
= 31004 1
+ 30405 30407
+ 30747 31011
+ 30425 30427
+ 30749 31013
= 31014 1
+ 16010 31011
+ 64 31016
+ 15923 31013
+ 7719 31018
= 31019 12251
+ 15923 30445
+ 30425 30452
= 31021 31022
+ 30511 1
+ 5 31024
= 30514 31025
all 31026
spec 34 16010 3354
spec 31027 30405 31028
spec 31023 30407 31029
refl 31017
law 31031
subst 31020 31016 30867 31030 31032
spec 30752 31011 30753
subst 31015 31017 30868 31033 31034
* 9929 30462
+ 30757 31036
* 5 30793
* 15657 30793
+ 31038 31039
= 31040 1
+ 30747 31036
+ 30749 31039
= 31043 30750
= 31039 1
* 9929 5
* 9929 2270
+ 31046 31047
* 15657 17
* 15657 2908
+ 31049 31050
= 31051 1
+ 30405 31047
+ 30425 31050
= 31054 30445
= 31050 1
* 127 2270
* 1 31057
* 142 2908
* 5 31059
= 31060 59
= 31059 1
* 474 127
* 1177 142
= 31064 7307
refl 31063
law 31066
subst 31065 474 2270 16019 31067
= 1 31064
* 142 379
= 15997 31070
spec 8926 17 8927
spec 31071 127 31072
subst 31069 31063 31057 31073 31067
subst 31062 31063 30625 31068 31074
subst 31062 30625 30406 30630 31075
refl 31058
law 31077
subst 31061 31057 30406 31076 31078
spec 16026 2270 16028
subst 31056 31058 30407 31079 31080
refl 31053
law 31082
subst 31055 31047 30407 31081 31083
+ 1 31050
= 31051 31085
= 31049 1
* 1 163
* 5 161
= 31089 59
refl 31088
law 31091
subst 31090 163 10637 13251 31092
spec 16026 5 16028
subst 31087 31088 30405 31093 31094
refl 31048
law 31096
subst 31086 31046 30405 31095 31097
subst 31052 31053 31011 31084 31098
* 15657 25
+ 31049 16024
= 31100 31101
* 2260 8
* 2260 5
* 2260 1
+ 31104 31105
= 31103 31106
all 31107
spec 74 9929 3354
spec 31108 5 31109
spec 31102 2270 31110
subst 31045 31048 31011 31099 31111
refl 31042
law 31113
subst 31044 31036 31011 31112 31114
+ 1 31039
= 31040 31116
refl 31037
law 31118
subst 31117 30757 30747 30762 31119
subst 31041 31042 31012 31115 31120
* 30863 1
+ 59 16024
= 31122 31123
spec 79 9929 29916
spec 31124 30462 31125
subst 31010 31037 31012 31121 31126
subst 31010 31012 30868 31035 31127
refl 31007
law 31129
subst 31009 31001 30868 31128 31130
+ 1 31004
= 31005 31132
= 31003 1
* 51 2270
+ 258 31135
* 51 2908
+ 9211 31137
= 31138 1
+ 5 31135
+ 17 31137
= 31141 25
spec 56 2270 3354
refl 31140
law 31144
subst 31142 31135 2270 31143 31145
+ 1 31137
= 31138 31147
refl 31136
law 31149
subst 31148 258 5 10716 31150
subst 31139 31140 30462 31146 31151
* 51 25
+ 9211 55
= 31153 31154
spec 3437 5 3438
spec 31155 2270 31156
subst 31134 31136 30462 31152 31157
refl 31002
law 31159
subst 31133 31000 30462 31158 31160
subst 31006 31007 30869 31131 31161
* 30864 1
+ 55 31122
= 31163 31164
spec 6711 30860 6712
spec 31165 30462 31166
subst 30866 31002 30869 31162 31167
subst 30866 30869 30791 30999 31168
* 30861 563
* 30864 1178
= 31171 31163
refl 31170
law 31173
subst 31172 563 30462 30769 31174
* 1 1178
= 30402 31176
= 780 1
+ 30860 51
+ 30863 51
= 31180 1
+ 51 9929
+ 1 31182
spec 11506 9929 11508
+ 9929 51
+ 1 31185
+ 15657 51
+ 5 31187
= 31188 8
+ 15657 1
+ 1 15657
= 31190 31191
spec 15 9929 3354
spec 31192 51 31193
refl 31186
law 31195
subst 31189 31185 31182 31194 31196
+ 30863 1
+ 5 31190
= 31198 31199
spec 22 9929 11518
spec 31200 51 31201
subst 31181 31186 31183 31197 31202
subst 31181 31183 30861 31184 31203
s 30860
= 1 31180
+ 30860 0
s 31207
+ 30863 0
s 31209
= 31210 208
add0 30860
law 31212
refl 31208
law 31214
subst 31211 31207 30860 31213 31215
addS 30860 0
law 31217
subst 31181 31208 31205 31216 31218
refl 31179
law 31220
subst 31206 31179 31205 31219 31221
= 780 208
= 682 1
* 4971 1
* 4907 5
= 31226 1
+ 55 379
+ 258 1149
= 31229 1
+ 1 379
+ 5 1149
= 31232 8
refl 31231
law 31234
subst 31233 379 9929 16033 31235
+ 1 1149
= 31229 31237
refl 31228
law 31239
subst 31238 55 1 18393 31240
subst 31230 31231 30860 31236 31241
spec 20941 1 20942
subst 31227 31228 30860 31242 31243
= 682 64
refl 429
law 31246
subst 31245 424 4971 20963 31247
subst 31224 31225 30860 31244 31248
refl 562
law 31250
subst 31223 429 30860 31249 31251
subst 31178 31205 31179 31222 31252
subst 31178 31179 30861 31204 31253
refl 564
law 31255
subst 31177 562 30861 31254 31256
subst 30859 31170 30862 31175 31257
subst 30859 30862 30791 31169 31258
refl 565
law 31260
subst 30858 564 30791 31259 31261
subst 30404 30792 30413 30857 31262
subst 30404 30413 569 30787 31263
gen 31264
gen 31265
gen 31266
gen 31267
mp 574 30401 31268
intro 31269
imp 541 29268
all 31271
imp 31272 89
all 31273
imp 31274 89
imp 219 31275
all 31276
spec 31276 1 3354
mp 107 31278 18458
intro 31279
imp 428 29268
all 31281
imp 31282 89
all 31283
imp 31284 89
imp 249 31285
imp 31276 31286
all 31287
imp 7355 552
all 31289
imp 31290 89
all 31291
imp 31292 89
imp 112 31293
ind 31276
s 10641
* 31296 1
* 278 0
s 31298
= 31297 31299
imp 31300 89
all 31301
imp 31302 89
imp 7355 31303
all 31304
spec 31291 0 3354
mp 31305 31306 7370
intro 31307
intro 31308
mp 31294 31295 31309
spec 28522 5 28523
mp 117 31311 5155
mp 249 31312 3354
mp 219 3354 31313
* 28024 17
s 31315
= 29278 31316
imp 31317 89
all 31318
imp 31319 89
imp 16223 31320
all 31321
imp 31322 89
all 31323
imp 31324 89
= 10494 29449
imp 31326 89
all 31327
imp 31328 89
imp 31329 89
all 31330
* 631 5
= 31332 29460
imp 31333 89
all 31334
imp 31335 89
imp 31336 89
all 31337
imp 31338 89
imp 1000 31339
imp 5064 31340
imp 28022 31341
imp 1367 31342
imp 24979 1922
imp 370 31344
all 31345
* 799 5
s 29485
= 31347 31348
imp 31349 89
all 31350
imp 31351 89
imp 31352 89
all 31353
imp 31354 89
imp 249 31355
imp 16210 31356
imp 31346 31357
imp 7532 31358
all 31359
imp 489 875
imp 370 31361
all 31362
* 832 5
* 27344 1
s 31365
= 31364 31366
imp 31367 89
all 31368
imp 31369 89
imp 31370 89
all 31371
imp 31372 89
imp 249 31373
imp 501 31374
imp 31363 31375
imp 16339 31376
all 31377
all 31378
spec 522 127 3354
spec 31379 17 31380
spec 31360 17 31381
spec 31343 5 31382
mp 485 31383 3354
mp 497 31384 3354
mp 16112 31385 20431
mp 854 31386 3354
* 29590 17
s 31388
= 29618 31389
imp 31390 89
all 31391
imp 31392 89
imp 25910 31393
all 31394
imp 31395 89
all 31396
imp 31397 89
= 7 903
imp 31399 89
all 31400
imp 31401 89
* 28279 1
* 28310 17
s 31404
= 31403 31405
imp 31406 89
all 31407
imp 31408 89
imp 31402 31409
all 31410
imp 31411 89
all 31412
imp 31413 89
* 142 31389
+ 31415 17
* 29590 31416
s 31417
= 29618 31418
imp 31419 89
all 31420
imp 31421 89
imp 25910 31422
all 31423
* 17 29449
+ 31425 1
spec 31412 31426 3354
* 832 1
= 31428 5
imp 31429 89
all 31430
imp 31431 89
s 29690
* 29327 31433
* 127 31433
+ 31435 5
* 28024 31436
s 31437
= 1 31418
* 29590 1
s 31440
* 142 31441
+ 31442 1
* 29590 31443
s 31444
* 29592 31441
= 31445 31446
* 28310 1
s 31448
* 5 31449
+ 31450 1
* 28310 31451
s 31452
* 28310 5
s 31454
* 31455 31449
= 31453 31456
all 31457
spec 533 28024 3354
spec 31458 127 31459
spec 31447 5 31460
refl 31438
law 31462
subst 31439 31438 31434 31461 31463
imp 2948 89
* 29592 31389
= 29618 31466
imp 31467 89
all 31468
imp 31469 89
* 28310 490
s 31471
= 31428 31472
imp 31473 89
all 31474
imp 31475 89
* 31472 5
= 31428 31477
imp 31478 89
all 31479
imp 31480 89
imp 31476 31481
= 29542 17
imp 31483 89
all 31484
imp 31485 89
= 29542 69
imp 31487 89
all 31488
imp 31489 89
imp 31486 31490
all 31491
* 208 292
s 31493
spec 390 31494 3354
spec 31492 29327 31495
spec 31482 31433 31496
= 31403 31472
imp 31498 89
all 31499
imp 31500 89
imp 12456 31501
spec 31502 1 3354
spec 224 142 21466
spec 392 142 16224
mp 25910 31505 3354
mp 27480 31504 31506
mp 31465 31507 3354
mp 1186 31503 31508
mp 29622 31497 31509
mp 31470 3354 31510
intro 31511
* 28310 127
s 31513
* 31472 31514
= 31403 31515
imp 31516 89
all 31517
imp 31518 89
subst 1068 1 142 3354 3391
* 903 804
s 31521
* 31522 1
= 31523 5
imp 31524 89
all 31525
imp 31526 89
* 31433 29327
= 1 31466
* 29592 1
* 1 29592
= 31530 31531
spec 66 29327 3354
spec 31532 31433 31533
refl 31434
law 31535
subst 31529 31434 31528 31534 31536
* 27314 1
= 31538 31389
imp 31539 89
all 31540
imp 31541 89
= 31523 31514
imp 31543 89
all 31544
imp 31545 89
* 31514 5
= 31523 31547
imp 31548 89
all 31549
imp 31550 89
imp 31546 31551
* 2058 837
s 31553
* 31554 1
= 31555 17
imp 31556 89
all 31557
imp 31558 89
= 31555 69
imp 31560 89
all 31561
imp 31562 89
imp 31559 31563
all 31564
spec 390 27286 3354
spec 31565 31433 31566
spec 31552 29327 31567
* 27286 17
= 31569 31433
spec 31540 17 3354
mp 31570 31571 3354
intro 31572
mp 31542 31568 31573
subst 31527 31528 31434 31537 31574
subst 31519 142 1 31520 31575
mp 31470 3354 31576
intro 31577
mp 31465 31512 31578
intro 31579
dne 31580
subst 31432 31434 31438 31464 31581
intro 31582
gen 31583
mp 31424 31427 31584
intro 31585
mp 31414 3354 31586
intro 31587
gen 31588
mp 31328 3354 31589
intro 31590
dne 31591
mp 31398 3354 31592
intro 31593
gen 31594
mp 31331 31387 31595
intro 31596
dne 31597
mp 31325 3354 31598
intro 31599
gen 31600
mp 31274 31314 31601
intro 31602
dne 31603
intro 31604
intro 31605
gen 31606
mp 31288 31310 31607
mp 31277 31280 31608
intro 31609
intro 31610
gen 31611
gen 31612
mp 561 31270 31613
intro 31614
* 17 12841
+ 31616 5
* 127 31617
s 31618
= 31619 1
* 5 1696
* 1 31621
+ 8325 7719
+ 31622 31623
+ 51 31624
s 474
* 31626 12841
= 1 31627
= 31627 1
+ 51 7719
* 31630 12843
+ 51 2270
* 31632 13269
= 31633 1
+ 31622 7719
+ 12843 31635
* 5 30406
+ 31637 2270
+ 13269 31638
= 31639 1
+ 8325 31635
+ 51 31641
+ 10637 31638
+ 51 31643
= 31644 257
+ 31637 1
+ 10637 31646
+ 31637 12848
= 31647 31648
+ 2265 8
= 31650 13281
all 31651
spec 34 8325 3354
spec 31652 31622 31653
spec 31649 7719 31654
refl 31642
law 31656
subst 31645 31641 31624 31655 31657
+ 13269 1
= 31659 13175
spec 6628 8325 6629
spec 31660 31635 31661
subst 31640 31642 31625 31658 31662
* 51 12843
* 7719 12843
+ 31664 31665
* 51 13269
* 2270 13269
+ 31667 31668
= 31669 1
+ 12843 31665
+ 13269 31668
= 31672 31659
= 31668 1
+ 7719 31622
= 9921 9948
spec 15 7719 3354
spec 31676 31622 31677
* 7719 8325
+ 30688 31679
* 2270 51
* 2270 10637
+ 31681 31682
= 31683 1
+ 7719 31679
+ 2270 31682
= 31686 9921
= 31682 1
* 1 1696
* 5 31689
* 5 20237
* 17 31691
= 31692 1
* 64 1696
spec 30697 1696 30698
* 59 1696
* 69 20237
* 1 20237
= 31697 31698
refl 31696
law 31700
subst 31699 59 64 8328 31701
= 1 31697
spec 15938 1 15939
spec 84 1696 31704
subst 31703 31696 31690 31705 31701
subst 31693 31696 31694 31702 31706
subst 31693 31694 31622 31695 31707
* 17 8325
* 5 31709
* 127 10637
* 17 31711
= 31712 70
= 31711 1
* 8325 17
spec 16056 17 16057
* 70 17
* 163 127
= 31718 9929
refl 31717
law 31720
subst 31719 70 8325 12855 31721
= 1 31718
spec 15937 17 16067
subst 31723 31717 31709 31724 31721
subst 31714 31717 31715 31722 31725
subst 31714 31715 31689 31716 31726
refl 31710
law 31728
subst 31713 31709 31689 31727 31729
spec 17061 8325 17062
subst 31688 31710 31690 31730 31731
subst 31688 31690 31622 31708 31732
refl 31685
law 31734
subst 31687 31679 31622 31733 31735
+ 1 31682
= 31683 31737
spec 53 7719 3354
refl 31680
law 31740
subst 31738 30688 7719 31739 31741
subst 31684 31685 31675 31736 31742
* 2270 257
+ 31681 16049
= 31744 31745
* 2908 8
+ 15925 16077
= 31747 31748
all 31749
spec 74 7719 3354
spec 31750 51 31751
spec 31746 8325 31752
subst 31674 31680 31675 31743 31753
subst 31674 31675 31635 31678 31754
refl 31671
law 31756
subst 31673 31665 31635 31755 31757
+ 1 31668
= 31669 31759
= 31667 1
* 51 8325
+ 1593 31762
* 51 10637
+ 1593 31764
= 31765 1
+ 51 31762
+ 51 31764
= 31768 257
spec 56 8325 3354
refl 31767
law 31771
subst 31769 31762 8325 31770 31772
+ 1 31764
= 31765 31774
refl 31763
law 31776
subst 31775 1593 51 3421 31777
subst 31766 31767 12843 31773 31778
spec 3433 8325 3439
subst 31761 31763 12843 31779 31780
refl 31666
law 31782
subst 31760 31664 12843 31781 31783
subst 31670 31671 31636 31758 31784
* 31632 1
+ 55 16049
= 31786 31787
spec 6711 7719 6712
spec 31788 12843 31789
subst 31634 31666 31636 31785 31790
subst 31634 31636 31625 31663 31791
* 31630 524
* 31632 12841
= 31794 31786
refl 31793
law 31796
subst 31795 524 12843 12886 31797
* 1 12841
= 31627 31799
= 31626 1
+ 7719 51
spec 31676 51 31677
s 7719
+ 2270 51
= 1 31805
= 31805 1
+ 7719 0
s 31808
+ 2270 0
s 31810
= 31811 208
add0 7719
law 31813
refl 31809
law 31815
subst 31812 31808 7719 31814 31816
addS 7719 0
law 31818
subst 31807 31809 31804 31817 31819
refl 31802
law 31821
subst 31806 31802 31804 31820 31822
= 31626 208
refl 529
law 31825
subst 31824 69 7719 15330 31826
subst 31801 31804 31802 31823 31827
subst 31801 31802 31630 31803 31828
refl 530
law 31830
subst 31800 529 31630 31829 31831
subst 31629 31793 31631 31798 31832
subst 31629 31631 31625 31792 31833
subst 31628 530 31625 31834 31831
+ 31624 51
+ 10637 2270
+ 31637 31837
+ 31838 51
= 31839 1
+ 51 31623
+ 31622 31841
+ 31637 257
+ 51 31646
= 31843 31844
* 17 30426
+ 31846 8
+ 31846 1
+ 5 31848
= 31847 31849
all 31850
spec 34 31622 3354
spec 31851 51 31852
spec 31845 31623 31853
+ 31623 51
+ 31622 31855
+ 31837 51
+ 31637 31857
= 31858 31646
= 31857 1
+ 8325 31630
= 13169 13175
spec 31652 51 31653
spec 31862 7719 31863
+ 8325 31802
+ 10637 31805
= 31866 12848
refl 31865
law 31868
subst 31867 31802 31630 31803 31869
+ 31837 1
+ 10637 9921
= 31871 31872
+ 13176 1
= 31874 31650
all 31875
spec 23 8325 3354
spec 31876 7719 31877
spec 31873 51 31878
subst 31860 31865 31861 31870 31879
subst 31860 31861 31841 31864 31880
refl 31856
law 31882
subst 31859 31855 31841 31881 31883
+ 31838 1
+ 31637 31871
= 31885 31886
+ 31846 5
+ 31888 1
= 31889 31847
all 31890
spec 23 31622 3354
spec 31891 31623 31892
spec 31887 51 31893
subst 31840 31856 31842 31884 31894
subst 31840 31842 31625 31854 31895
s 31624
= 1 31839
+ 31624 0
s 31899
+ 31838 0
s 31901
= 31902 208
add0 31624
law 31904
refl 31900
law 31906
subst 31903 31899 31624 31905 31907
addS 31624 0
law 31909
subst 31840 31900 31897 31908 31910
refl 31836
law 31912
subst 31898 31836 31897 31911 31913
= 31619 208
= 31618 1
* 1 7719
+ 31917 5
+ 1 31918
* 17 31919
* 5 2270
+ 31921 17
+ 5 31922
* 127 31923
= 31924 1
* 17 31918
+ 70 31926
* 127 31922
+ 163 31928
= 31929 1
+ 8325 31926
+ 10637 31928
= 31932 12848
= 31928 1
* 17 31917
+ 31935 69
* 127 31921
+ 31937 474
= 31938 1
+ 31622 69
+ 31637 474
= 31941 31646
refl 31940
law 31943
subst 31942 69 7719 15330 31944
+ 1 474
= 31938 31946
= 31937 1
* 17 7719
* 1 31949
* 5 31057
= 31951 59
= 31057 1
* 7719 17
spec 17061 17 17062
* 69 17
= 31063 9929
refl 31956
law 31958
subst 31957 69 7719 15330 31959
= 1 31063
spec 17071 17 17072
subst 31961 31956 31949 31962 31959
subst 31953 31956 31954 31960 31963
subst 31953 31954 31621 31955 31964
refl 31950
law 31966
subst 31952 31949 31621 31965 31967
* 8325 7719
spec 16056 7719 16057
* 70 7719
* 163 2270
= 31972 16010
refl 31971
law 31974
subst 31973 70 8325 12855 31975
= 1 31972
spec 15937 7719 16067
subst 31977 31971 31935 31978 31975
subst 31948 31971 31969 31976 31979
subst 31948 31969 31950 31970 31980
subst 31948 31950 31622 31968 31981
refl 31936
law 31983
subst 31947 31935 31622 31982 31984
subst 31939 31940 31635 31945 31985
+ 31921 1
* 127 31987
+ 31937 379
= 31988 31989
spec 30603 31917 30604
spec 31990 5 31991
subst 31934 31936 31635 31986 31992
refl 31931
law 31994
subst 31933 31926 31635 31993 31995
+ 1 31928
= 31929 31997
refl 31927
law 31999
subst 31998 70 8325 12855 32000
subst 31930 31931 31641 31996 32001
spec 30603 1 30604
spec 19494 31918 32003
subst 31925 31927 31641 32002 32004
subst 31925 31641 31624 31655 32005
= 31618 379
= 31617 1
+ 31918 1
+ 31922 5
= 32010 1
+ 31917 13
+ 31921 8
+ 5 31987
= 32013 32014
* 17 2908
+ 32016 8
+ 32016 1
+ 5 32018
= 32017 32019
all 32020
spec 34 31917 3354
spec 32021 1 32022
spec 32015 5 32023
+ 31917 8
+ 31921 18
= 32026 31987
refl 32025
law 32028
subst 32027 8 13 12277 32029
+ 31922 1
+ 31921 25
= 32031 32032
+ 32016 5
+ 32034 1
= 32035 32017
all 32036
spec 23 31917 3354
spec 32037 5 32038
spec 32033 1 32039
subst 32011 32025 32012 32030 32040
subst 32011 32012 31919 32024 32041
= 31617 13
= 31616 1
* 5 12843
* 17 13269
= 32046 1
+ 5 31917
spec 9962 31917 9963
* 5 8325
+ 6164 32050
* 17 10637
+ 15479 32052
= 32053 1
+ 5 32050
+ 17 32052
= 32056 25
= 32052 1
* 64 17
spec 30697 17 30698
* 59 17
* 69 127
= 32062 9929
refl 32061
law 32064
subst 32063 59 64 8328 32065
= 1 32062
spec 84 17 31704
subst 32067 32061 32050 32068 32065
subst 32058 32061 32059 32066 32069
subst 32058 32059 31917 32060 32070
refl 32055
law 32072
subst 32057 32050 31917 32071 32073
+ 1 32052
= 32053 32075
refl 32051
law 32077
subst 32076 6164 5 6165 32078
subst 32054 32055 32048 32074 32079
spec 19491 8325 19497
subst 32047 32051 32048 32080 32081
subst 32047 32048 31918 32049 32082
= 31616 70
refl 525
law 32085
subst 32084 524 12843 12886 32086
subst 32044 32045 31918 32083 32087
refl 526
law 32089
subst 32043 525 31918 32088 32090
subst 32008 32009 31919 32042 32091
refl 527
law 32093
subst 32007 526 31919 32092 32094
subst 31916 31920 31624 32006 32095
refl 528
law 32097
subst 31915 527 31624 32096 32098
subst 31620 31897 31836 31914 32099
subst 31620 31836 31625 31896 32100
subst 31620 31625 530 31835 32101
gen 32102
gen 32103
gen 32104
mp 534 31615 32105
intro 32106
* 26421 5
* 27286 1
s 32109
= 32108 32110
imp 32111 89
all 32112
imp 32113 89
imp 32114 89
all 32115
imp 32116 89
= 58 490
imp 32118 89
all 32119
spec 28021 208 3354
spec 361 1 3354
mp 361 32121 32122
spec 16231 127 16232
= 14205 17
spec 539 5 3354
+ 183 5
= 1 32127
= 32127 1
+ 4969 5
= 32130 1
spec 12166 1 12167
subst 32131 6626 12240 12280 32132
= 32127 13
refl 7
law 32135
subst 32134 6 6624 9977 32136
subst 32129 6625 12240 32133 32137
subst 32128 7 12240 32138 32136
subst 14208 12240 7 32139 14215
subst 14208 7 17 3354 32140
mp 32125 32126 32141
intro 32142
mp 541 32124 32143
mp 18546 32144 3354
mp 1000 32123 32145
* 28162 5
s 31538
= 32147 32148
imp 32149 89
all 32150
imp 32151 89
imp 32152 89
all 32153
imp 32154 89
* 26421 1
* 26420 26420
* 26420 32157
s 32158
= 32156 32159
imp 32160 89
all 32161
= 257 26420
imp 32163 89
all 32164
imp 32165 89
spec 472 502 3354
= 257 682
imp 32168 89
all 32169
imp 32170 89
imp 370 32171
imp 22374 32172
spec 377 183 3354
spec 32173 490 32174
mp 22370 32175 29428
mp 7532 32176 3354
mp 32166 32167 32177
* 677 804
s 32179
* 32180 5
s 31523
= 32181 32182
imp 32183 89
all 32184
imp 32185 89
imp 32186 89
all 32187
imp 32188 89
* 675 28161
* 20568 32190
+ 32191 5
* 28162 32192
= 32193 32148
imp 32194 89
all 32195
imp 32196 89
* 424 26420
* 3842 32198
+ 32199 1
spec 32187 32200 3354
* 26421 32200
* 27286 32199
s 32203
= 32202 32204
spec 32195 32199 3354
= 32193 1
* 26421 32199
+ 32208 32156
* 28162 32191
+ 32210 32147
= 32211 1
+ 32208 32159
* 28161 28161
* 28161 32214
s 32215
+ 32210 32216
= 32217 1
* 630 32199
s 32219
+ 32208 32220
* 27224 32191
s 32222
+ 32210 32223
= 32224 1
+ 26421 630
* 32226 32199
s 32227
+ 28162 27224
* 32229 32191
s 32230
* 1 32191
s 32232
= 32231 32233
= 1 27314
= 27314 1
+ 424 183
* 32237 292
s 32238
+ 675 424
* 32240 636
s 32241
= 32242 1
+ 26420 630
s 32244
= 1 32229
+ 28162 1
+ 28161 1
s 32248
= 32247 32249
spec 11 26420 3354
spec 32250 630 32251
refl 32226
law 32253
subst 32246 32226 32245 32252 32254
= 32242 208
* 32240 1
+ 685 429
= 32257 32258
+ 677 5
* 32260 1
+ 28741 59
= 32261 32262
all 32263
spec 80 424 3354
spec 32264 183 32265
spec 32259 292 32266
refl 32239
law 32268
subst 32256 32238 32244 32267 32269
subst 32243 32245 32226 32255 32270
s 8217
= 27314 32272
+ 424 17
s 32274
= 1 32240
addS 424 17
law 32277
refl 32237
law 32279
subst 32276 32237 32275 32278 32280
= 677 208
+ 675 127
= 1 32283
refl 32274
law 32285
subst 32284 32274 142 3354 32286
refl 675
law 32288
subst 32282 142 32274 32287 32289
subst 30003 32275 32237 32281 32290
refl 27286
law 32292
subst 32273 675 32237 32291 32293
subst 32236 32239 32226 32271 32294
subst 32235 27286 32226 32295 32293
refl 32228
law 32297
subst 32234 32226 27286 32296 32298
+ 32208 32219
s 32300
+ 32210 32222
s 32302
= 32303 208
= 1 32230
* 32229 1
* 28162 1
* 27224 1
+ 32307 32308
= 32306 32309
+ 32180 5
* 32311 1
* 32180 1
+ 32313 59
= 32312 32314
all 32315
spec 80 26421 3354
spec 32316 630 32317
spec 32310 32199 32318
refl 32227
law 32320
subst 32305 32227 32300 32319 32321
refl 32301
law 32323
subst 32304 32300 32227 32322 32324
addS 32208 32219
law 32326
subst 32225 32301 32228 32325 32327
subst 32225 32228 32204 32299 32328
+ 32210 208
= 32217 32330
= 1 32222
= 32222 1
* 183 3842
* 292 32198
* 32334 32335
* 636 32190
* 1 32337
= 32338 32215
* 424 20568
= 1 32340
= 32340 1
* 424 24995
* 675 20559
= 32344 685
refl 32343
law 32346
subst 32345 24995 292 3354 32347
+ 31921 10637
+ 7719 32349
+ 5 32350
= 1 32344
= 32344 1
* 4971 12138
* 4907 30408
= 32355 1
+ 12138 32349
+ 30408 1
+ 17 9921
= 32358 32359
spec 21908 7719 21909
spec 32360 32349 32361
* 51 12138
* 127 12138
+ 32363 32364
* 51 30408
* 142 30408
+ 32366 32367
= 32368 1
+ 12138 32364
+ 30408 32367
= 32371 32358
= 32367 1
+ 10637 31921
spec 13181 31921 13182
* 127 7719
+ 163 32376
* 142 2270
+ 161 32378
= 32379 1
+ 10637 32376
+ 2265 32378
= 32382 13179
= 32378 1
* 5 474
* 17 1177
= 32386 70
refl 32385
law 32388
subst 32387 474 2270 16019 32389
* 10637 17
spec 15934 17 15940
* 163 17
* 161 127
= 32394 9929
refl 32393
law 32396
subst 32395 163 10637 13251 32397
= 1 32394
spec 15949 17 15950
subst 32399 32393 32376 32400 32397
subst 32384 32393 32391 32398 32401
subst 32384 32391 32385 32392 32402
subst 32384 32385 31921 32390 32403
refl 32381
law 32405
subst 32383 32376 31921 32404 32406
+ 1 32378
= 32379 32408
refl 32377
law 32410
subst 32409 163 10637 13251 32411
subst 32380 32381 32374 32407 32412
* 142 25
+ 161 1151
= 32414 32415
* 490 8
+ 1235 1238
= 32417 32418
all 32419
spec 74 127 3354
spec 32420 5 32421
spec 32416 7719 32422
subst 32373 32377 32374 32413 32423
subst 32373 32374 32349 32375 32424
refl 32370
law 32426
subst 32372 32364 32349 32425 32427
+ 1 32367
= 32368 32429
= 32366 1
* 51 7719
+ 258 32432
+ 9211 31135
= 32434 1
+ 5 32432
+ 17 31135
= 32437 25
spec 56 7719 3354
refl 32436
law 32440
subst 32438 32432 7719 32439 32441
+ 1 31135
= 32434 32443
refl 32433
law 32445
subst 32444 258 5 10716 32446
subst 32435 32436 12138 32442 32447
spec 31155 7719 31156
subst 32431 32433 12138 32448 32449
refl 32365
law 32451
subst 32430 32363 12138 32450 32452
subst 32369 32370 32357 32428 32453
spec 20941 12138 20942
subst 32356 32365 32357 32454 32455
subst 32356 32357 32351 32362 32456
* 4971 24995
* 4907 20559
= 32459 20939
= 20559 1
* 4969 5
* 4971 17
= 32463 1
+ 258 69
+ 9211 474
= 32466 1
+ 5 69
+ 17 474
= 32469 25
refl 32468
law 32471
subst 32470 69 7719 15330 32472
= 32466 31946
refl 32465
law 32475
subst 32474 258 5 10716 32476
subst 32467 32468 12138 32473 32477
= 31225 31228
spec 6711 17 6712
spec 32479 5 32480
subst 32464 32465 12138 32478 32481
= 20559 8325
refl 24995
law 32484
subst 32483 183 4969 5015 32485
subst 32461 32462 12138 32482 32486
refl 32458
law 32488
subst 32460 24995 12138 32487 32489
* 1 20559
= 32344 32491
subst 32492 424 4971 20963 32347
subst 32353 32458 32354 32490 32493
subst 32353 32354 32351 32457 32494
subst 32352 32343 32351 32495 32347
* 4969 20918
+ 17 2265
* 4971 32498
= 32499 1
+ 7719 31921
+ 20918 32501
+ 2270 32016
+ 32498 32503
= 32504 1
+ 10637 32501
+ 5 32506
+ 2265 32503
+ 17 32508
= 32509 25
= 32508 1
+ 7719 32374
+ 2265 32016
+ 2270 32513
= 32514 9921
refl 32512
law 32516
subst 32515 32374 32349 32375 32517
+ 2265 9921
+ 2270 13179
= 32519 32520
spec 13194 7719 13195
spec 32521 31921 32522
subst 32511 32512 32350 32518 32523
refl 32507
law 32525
subst 32510 32506 32350 32524 32526
+ 32498 1
+ 17 13179
= 32528 32529
spec 21908 10637 21909
spec 32530 32501 32531
subst 32505 32507 32351 32527 32532
* 51 20918
* 17 20918
+ 32534 32535
* 51 32498
* 127 32498
+ 32537 32538
= 32539 1
+ 20918 32535
+ 32498 32538
= 32542 32528
= 32538 1
+ 69 32052
* 127 2265
+ 474 32546
= 32547 1
+ 7719 32052
+ 2270 32546
= 32550 9921
= 32546 1
* 7719 127
spec 17061 127 17062
* 474 142
= 32555 7307
refl 32062
law 32557
subst 32556 69 7719 15330 32558
= 1 32555
spec 17071 127 17072
subst 32560 32062 32052 32561 32558
subst 32552 32062 32553 32559 32562
subst 32552 32553 31921 32554 32563
refl 32549
law 32565
subst 32551 32052 31921 32564 32566
+ 1 32546
= 32547 32568
refl 32545
law 32570
subst 32569 69 7719 15330 32571
subst 32548 32549 32501 32567 32572
* 127 25
+ 474 379
= 32574 32575
spec 30603 5 30604
spec 32576 10637 32577
subst 32544 32545 32501 32573 32578
refl 32541
law 32580
subst 32543 32535 32501 32579 32581
+ 1 32538
= 32539 32583
= 32537 1
+ 258 31764
* 51 2265
+ 9211 32587
= 32588 1
+ 5 31764
+ 17 32587
= 32591 25
spec 56 10637 3354
refl 32590
law 32594
subst 32592 31764 10637 32593 32595
+ 1 32587
= 32588 32597
refl 32586
law 32599
subst 32598 258 5 10716 32600
subst 32589 32590 20918 32596 32601
spec 31155 10637 31156
subst 32585 32586 20918 32602 32603
refl 32536
law 32605
subst 32584 32534 20918 32604 32606
subst 32540 32541 32502 32582 32607
spec 32479 20918 32480
subst 32500 32536 32502 32608 32609
subst 32500 32502 32351 32533 32610
* 4969 3842
* 4971 20568
= 32613 31225
refl 32612
law 32615
subst 32614 3842 20918 20967 32616
* 1 20568
= 32340 32618
refl 32334
law 32620
subst 32619 183 4969 5015 32621
subst 32342 32612 32497 32617 32622
subst 32342 32497 32351 32611 32623
subst 32342 32351 32343 32496 32624
subst 32342 32343 26420 32348 32625
subst 32341 32334 26420 32626 32621
* 28161 1
= 32628 32215
= 1 32337
= 32337 1
* 292 424
* 32632 26420
* 636 675
* 32634 28161
* 1 28161
= 32635 32636
spec 8218 424 8219
refl 32633
law 32639
subst 32637 32632 26420 32638 32640
= 1 32635
* 32634 1
* 636 685
= 32643 32644
spec 8253 424 8254
spec 32645 26420 32646
subst 32642 32633 32335 32647 32640
subst 32631 32633 32157 32641 32648
refl 32335
law 32650
subst 32630 32335 32157 32649 32651
refl 32158
law 32653
subst 32629 32157 32335 32652 32654
subst 32339 26420 32334 32627 32655
* 20568 1
* 27224 32657
* 32340 7885
= 32658 32659
* 27270 59
* 682 7913
= 32661 32662
all 32663
* 17664 59
* 1982 70
= 32665 32666
all 32667
all 32668
spec 480 183 3354
spec 32669 292 32670
spec 32664 3842 32671
spec 32660 32198 32672
subst 32333 32336 32158 32656 32673
refl 32219
law 32675
subst 32332 32219 32158 32674 32676
refl 32213
law 32678
subst 32331 32158 32219 32677 32679
subst 32218 32221 32204 32329 32680
+ 32210 1
= 32211 32682
refl 32209
law 32684
subst 32683 32156 32159 3354 32685
subst 32212 32213 32204 32681 32686
+ 32191 1
* 28162 32688
+ 32210 32307
= 32689 32690
* 32180 8
+ 32181 32313
= 32692 32693
all 32694
spec 74 26421 3354
spec 32695 32199 32696
spec 32691 1 32697
subst 32207 32209 32204 32687 32698
mp 32205 32206 32699
intro 32700
mp 32197 32201 32701
intro 32702
mp 32189 3354 32703
intro 32704
gen 32705
mp 32162 32178 32706
intro 32707
dne 32708
mp 32155 3354 32709
intro 32710
gen 32711
mp 32120 32146 32712
intro 32713
dne 32714
mp 32117 3354 32715
intro 32716
gen 32717
mp 248 3354 32718
intro 32719
dne 32720
intro 32721
intro 32722
intro 32723
intro 32724
gen 32725
gen 32726
gen 32727
gen 32728
mp 523 32107 32729
intro 32730
* 1177 69
= 32732 1
* 127 83
* 127 69
* 142 32735
= 32736 1
* 127 30696
* 161 163
= 1 32739
spec 15949 70 15950
refl 476
law 32742
subst 32740 476 32738 32741 32743
= 32736 1151
= 32735 1
* 17 163
= 1 32747
= 32747 1
= 32747 70
refl 30696
law 32751
subst 32750 70 8325 12855 32752
subst 32749 32050 31917 32071 32753
subst 32748 30696 31917 32754 32752
* 17 64
= 32376 1
* 1 69
= 32385 59
refl 32758
law 32760
subst 32759 69 7719 15330 32761
* 8325 5
spec 16056 5 16057
* 70 5
= 32393 8325
refl 32765
law 32767
subst 32766 70 8325 12855 32768
= 1 32393
spec 15937 5 16067
subst 32770 32765 32756 32771 32768
subst 32757 32765 32763 32769 32772
subst 32757 32763 32758 32764 32773
subst 32757 32758 31917 32762 32774
= 32735 379
refl 83
law 32777
subst 32776 59 64 8328 32778
subst 32746 32756 31917 32775 32779
subst 32746 31917 30696 32755 32780
refl 32734
law 32782
subst 32745 83 30696 32781 32783
subst 32737 32738 476 32744 32784
spec 31071 59 31072
subst 32733 32734 476 32785 32786
gen 32787
gen 32788
gen 32789
gen 32790
mp 481 32731 32791
intro 32792
* 17 1696
s 32794
= 24998 32795
imp 32796 89
all 32797
imp 32798 89
s 59
* 6 32800
= 32801 467
spec 32797 32800 3354
s 64
* 208 32804
* 1 20051
s 32806
= 32805 32807
* 6 5
s 32809
* 305 32810
= 32811 1
+ 20051 32806
+ 20051 32813
+ 20051 32814
+ 1 32815
+ 1 32816
+ 1 32817
+ 51 32818
+ 51 32819
* 208 20515
s 32821
* 6 1603
s 32823
= 1 32824
= 32824 1
+ 32819 51
+ 465 466
+ 465 32828
+ 465 32829
+ 5 32830
+ 5 32831
+ 5 32832
+ 51 32833
+ 32834 51
= 32835 1
+ 32818 51
+ 51 32837
+ 32833 51
+ 51 32839
= 32840 257
= 32839 1
+ 51 32817
+ 1 32843
spec 11506 32817 11508
+ 32817 51
+ 1 32846
+ 32832 51
+ 5 32848
= 32849 8
= 32848 1
+ 51 32816
+ 1 32852
spec 11506 32816 11508
+ 32816 51
+ 1 32855
+ 32831 51
+ 5 32857
= 32858 8
= 32857 1
+ 51 32815
+ 1 32861
spec 11506 32815 11508
+ 32815 51
+ 1 32864
+ 32830 51
+ 5 32866
= 32867 8
= 32866 1
+ 51 32814
+ 20051 32870
+ 465 257
= 32872 21331
spec 21322 51 21323
spec 32873 32814 32874
+ 32814 51
+ 20051 32876
+ 32829 51
+ 465 32878
= 32879 1609
= 32878 1
+ 51 32813
+ 20051 32882
spec 32873 32813 32874
+ 32813 51
+ 20051 32885
+ 32828 51
+ 465 32887
= 32888 1609
= 32887 1
+ 51 32806
+ 20051 32891
spec 32873 32806 32874
+ 32806 51
+ 20051 32894
+ 466 51
+ 465 32896
= 32897 1609
+ 466 1
+ 1 466
= 32899 32900
spec 15 32806 3354
spec 32901 51 32902
refl 32895
law 32904
subst 32898 32894 32891 32903 32905
+ 32828 1
+ 465 32899
= 32907 32908
+ 1696 5
+ 32910 1
= 32911 21319
all 32912
spec 23 20051 3354
spec 32913 32806 32914
spec 32909 51 32915
subst 32890 32895 32892 32906 32916
subst 32890 32892 32882 32893 32917
refl 32886
law 32919
subst 32889 32885 32882 32918 32920
+ 32829 1
+ 465 32907
= 32922 32923
spec 32913 32813 32914
spec 32924 51 32925
subst 32881 32886 32883 32921 32926
subst 32881 32883 32870 32884 32927
refl 32877
law 32929
subst 32880 32876 32870 32928 32930
+ 32830 1
+ 465 32922
= 32932 32933
spec 32913 32814 32914
spec 32934 51 32935
subst 32869 32877 32871 32931 32936
subst 32869 32871 32861 32875 32937
refl 32865
law 32939
subst 32868 32864 32861 32938 32940
+ 32831 1
+ 5 32932
= 32942 32943
spec 22 32815 11518
spec 32944 51 32945
subst 32860 32865 32862 32941 32946
subst 32860 32862 32852 32863 32947
refl 32856
law 32949
subst 32859 32855 32852 32948 32950
+ 32832 1
+ 5 32942
= 32952 32953
spec 22 32816 11518
spec 32954 51 32955
subst 32851 32856 32853 32951 32956
subst 32851 32853 32843 32854 32957
refl 32847
law 32959
subst 32850 32846 32843 32958 32960
+ 32833 1
+ 5 32952
= 32962 32963
spec 22 32817 11518
spec 32964 51 32965
subst 32842 32847 32844 32961 32966
subst 32842 32844 32819 32845 32967
refl 32838
law 32969
subst 32841 32837 32819 32968 32970
+ 32834 1
+ 51 32962
= 32972 32973
spec 6628 32818 6629
spec 32974 51 32975
subst 32836 32838 32820 32971 32976
s 32819
= 1 32835
+ 32819 0
s 32980
+ 32834 0
s 32982
= 32983 208
add0 32819
law 32985
refl 32981
law 32987
subst 32984 32980 32819 32986 32988
addS 32819 0
law 32990
subst 32836 32981 32978 32989 32991
refl 32827
law 32993
subst 32979 32827 32978 32992 32994
= 32824 208
= 32823 1
* 257 21229
+ 5 465
+ 5 32999
+ 51 33000
* 6624 33001
= 33002 1
+ 1 32814
+ 21229 33004
+ 5 32829
+ 33001 33006
= 33007 1
+ 21228 33004
+ 51 33009
+ 33000 33006
+ 51 33011
= 33012 257
= 33011 1
+ 21227 33004
+ 1 33015
+ 32999 33006
+ 5 33017
= 33018 8
= 33017 1
+ 20051 33004
+ 1 33021
+ 465 33006
+ 5 33023
= 33024 8
spec 21318 32814 21324
refl 33022
law 33027
subst 33025 33021 32816 33026 33028
+ 32999 1
= 33030 21317
spec 22 20051 11518
spec 33031 33004 33032
subst 33020 33022 32817 33029 33033
refl 33016
law 33035
subst 33019 33015 32817 33034 33036
+ 33000 1
+ 5 33030
= 33038 33039
spec 22 21227 11518
spec 33040 33004 33041
subst 33014 33016 32818 33037 33042
refl 33010
law 33044
subst 33013 33009 32818 33043 33045
+ 33001 1
+ 51 33038
= 33047 33048
spec 6628 21228 6629
spec 33049 33004 33050
subst 33008 33010 32819 33046 33051
* 51 21229
* 1 21229
+ 33053 33054
* 51 33001
* 5 33001
+ 33056 33057
= 33058 1
+ 21229 33054
+ 33001 33057
= 33061 33047
= 33057 1
* 1 21228
+ 52 33064
* 5 33000
+ 6164 33066
= 33067 1
+ 1 33064
+ 5 33066
= 33070 8
= 33066 1
* 1 21227
+ 20051 33073
* 5 32999
+ 465 33075
= 33076 1609
* 5 8
+ 465 59
= 33078 33079
spec 73 1 12190
spec 33080 20051 33081
refl 33074
law 33083
subst 33077 33073 32813 33082 33084
spec 33080 21227 33081
subst 33072 33074 32814 33085 33086
refl 33069
law 33088
subst 33071 33064 32814 33087 33089
+ 1 33066
= 33067 33091
refl 33065
law 33093
subst 33092 52 1 6217 33094
subst 33068 33069 33004 33090 33095
spec 12189 21228 12191
subst 33063 33065 33004 33096 33097
refl 33060
law 33099
subst 33062 33054 33004 33098 33100
+ 1 33057
= 33058 33102
= 33056 1
* 51 21228
+ 1593 33105
* 51 33000
+ 1593 33107
= 33108 1
+ 51 33105
+ 51 33107
= 33111 257
= 33107 1
* 51 21227
+ 55 33114
* 51 32999
+ 258 33116
= 33117 1
+ 1 33114
+ 5 33116
= 33120 8
= 33116 1
* 51 20051
+ 55 33123
* 51 465
+ 258 33125
= 33126 1
+ 1 33123
+ 5 33125
= 33129 8
spec 56 20051 3354
refl 33128
law 33132
subst 33130 33123 20051 33131 33133
+ 1 33125
= 33126 33135
refl 33124
law 33137
subst 33136 55 1 18393 33138
subst 33127 33128 21227 33134 33139
spec 3436 20051 19624
subst 33122 33124 21227 33140 33141
refl 33119
law 33143
subst 33121 33114 21227 33142 33144
+ 1 33116
= 33117 33146
refl 33115
law 33148
subst 33147 55 1 18393 33149
subst 33118 33119 21228 33145 33150
spec 3436 21227 19624
subst 33113 33115 21228 33151 33152
refl 33110
law 33154
subst 33112 33105 21228 33153 33155
+ 1 33107
= 33108 33157
refl 33106
law 33159
subst 33158 1593 51 3421 33160
subst 33109 33110 21229 33156 33161
spec 3433 21228 3439
subst 33104 33106 21229 33162 33163
refl 33055
law 33165
subst 33103 33053 21229 33164 33166
subst 33059 33060 33005 33101 33167
spec 6710 21229 10655
subst 33003 33055 33005 33168 33169
subst 33003 33005 32819 33052 33170
* 257 20515
* 6624 1603
= 33173 6708
refl 33172
law 33175
subst 33174 20515 21229 21292 33176
* 1 1603
= 32823 33178
refl 32821
law 33180
subst 33179 208 257 6437 33181
subst 32997 33172 32998 33177 33182
subst 32997 32998 32819 33171 33183
refl 32822
law 33185
subst 32996 32821 32819 33184 33186
subst 32826 32978 32827 32995 33187
subst 32826 32827 32820 32977 33188
subst 32825 32822 32820 33189 33186
+ 51 21227
* 6622 33191
+ 51 32999
* 13166 33193
= 33194 1
+ 1 33004
+ 51 33196
+ 33191 33197
+ 5 33006
+ 51 33199
+ 33193 33200
= 33201 1
+ 21227 33197
+ 51 33203
+ 32999 33200
+ 51 33205
= 33206 257
= 33205 1
+ 20051 33197
+ 1 33209
+ 465 33200
+ 5 33211
= 33212 8
= 33211 1
+ 20051 33196
+ 51 33215
+ 465 33199
+ 51 33217
= 33218 257
= 33217 1
spec 21318 33004 21324
subst 33220 33022 32817 33029 33221
refl 33216
law 33223
subst 33219 33215 32817 33222 33224
spec 32873 33196 32874
subst 33214 33216 32843 33225 33226
refl 33210
law 33228
subst 33213 33209 32843 33227 33229
spec 33031 33197 33032
subst 33208 33210 32844 33230 33231
subst 33208 32844 32819 32845 33232
refl 33204
law 33234
subst 33207 33203 32819 33233 33235
+ 33193 1
+ 51 33030
= 33237 33238
spec 6628 21227 6629
spec 33239 33197 33240
subst 33202 33204 32820 33236 33241
* 51 33191
* 257 33191
+ 33243 33244
* 51 33193
* 6624 33193
+ 33246 33247
= 33248 1
+ 33191 33244
+ 33193 33247
= 33251 33237
= 33247 1
+ 1 32813
+ 33191 33254
+ 5 32828
+ 33193 33256
= 33257 1
+ 21227 33254
+ 51 33259
+ 32999 33256
+ 51 33261
= 33262 257
= 33261 1
+ 20051 33254
+ 1 33265
+ 465 33256
+ 5 33267
= 33268 8
spec 21318 32813 21324
refl 33266
law 33271
subst 33269 33265 33004 33270 33272
spec 33031 33254 33032
subst 33264 33266 33196 33273 33274
refl 33260
law 33276
subst 33263 33259 33196 33275 33277
spec 33239 33254 33240
subst 33258 33260 33197 33278 33279
* 1 33191
+ 33243 33281
* 5 33193
+ 33246 33283
= 33284 1
+ 33191 33281
+ 33193 33283
= 33287 33237
= 33283 1
+ 52 33073
+ 6164 33075
= 33291 1
+ 1 33073
+ 5 33075
= 33294 8
refl 33293
law 33296
subst 33295 33073 32813 33082 33297
+ 1 33075
= 33291 33299
refl 33290
law 33301
subst 33300 52 1 6217 33302
subst 33292 33293 33254 33298 33303
spec 12189 21227 12191
subst 33289 33290 33254 33304 33305
refl 33286
law 33307
subst 33288 33281 33254 33306 33308
+ 1 33283
= 33284 33310
= 33246 1
+ 1593 33114
+ 1593 33116
= 33314 1
+ 51 33114
+ 51 33116
= 33317 257
refl 33316
law 33319
subst 33318 33114 21227 33142 33320
= 33314 33146
refl 33313
law 33323
subst 33322 1593 51 3421 33324
subst 33315 33316 33191 33321 33325
spec 3433 21227 3439
subst 33312 33313 33191 33326 33327
refl 33282
law 33329
subst 33311 33243 33191 33328 33330
subst 33285 33286 33255 33309 33331
spec 6710 33191 10655
subst 33253 33282 33255 33332 33333
subst 33253 33255 33197 33280 33334
refl 33250
law 33336
subst 33252 33244 33197 33335 33337
+ 1 33247
= 33248 33339
refl 33245
law 33341
subst 33340 33243 33191 33328 33342
subst 33249 33250 33198 33338 33343
* 13166 1
+ 55 6708
= 33345 33346
spec 6711 257 6712
spec 33347 33191 33348
subst 33195 33245 33198 33344 33349
subst 33195 33198 32820 33242 33350
* 208 1
s 33352
* 6622 33353
* 13166 32810
= 33355 33345
= 32810 1
+ 21227 51
+ 32999 51
= 33359 1
+ 1 21294
spec 11506 20051 11508
+ 1 21339
+ 5 21341
= 33364 8
refl 33363
law 33366
subst 33365 21339 21294 21340 33367
spec 33031 51 33032
subst 33360 33363 33361 33368 33369
subst 33360 33361 33191 33362 33370
s 21227
= 1 33359
+ 21227 0
s 33374
+ 32999 0
s 33376
= 33377 208
add0 21227
law 33379
refl 33375
law 33381
subst 33378 33374 21227 33380 33382
addS 21227 0
law 33384
subst 33360 33375 33372 33383 33385
refl 33358
law 33387
subst 33373 33358 33372 33386 33388
= 32810 208
= 32809 1
* 257 1
* 6624 5
= 33393 1
+ 55 20051
+ 258 465
= 33396 21247
refl 33395
law 33398
subst 33397 55 1 18393 33399
spec 6710 1 10655
subst 33394 33395 21227 33400 33401
= 32809 64
refl 33352
law 33404
subst 33403 208 257 6437 33405
subst 33391 33392 21227 33402 33406
refl 33353
law 33408
subst 33390 33352 21227 33407 33409
subst 33357 33372 33358 33389 33410
subst 33357 33358 33191 33371 33411
refl 33354
law 33413
subst 33356 33353 33191 33412 33414
* 1 32810
= 32811 33416
* 13155 33353
refl 33418
law 33419
subst 33417 13155 6622 13243 33420
subst 32812 33354 33192 33415 33421
subst 32812 33192 32820 33351 33422
subst 32812 32820 32822 33190 33423
subst 32808 208 5 25883 33424
mp 32802 32803 33425
intro 33426
mp 32799 3354 33427
intro 33428
gen 33429
mp 211 25876 33430
intro 33431
dne 33432
intro 33433
gen 33434
mp 473 32793 33435
intro 33436
spec 213 1 3354
mp 207 33438 25738
intro 33439
gen 33440
mp 464 33437 33441
intro 33442
imp 451 89
all 33444
= 28542 17
imp 33446 89
all 33447
imp 33448 89
imp 33449 89
imp 730 33450
imp 33451 89
imp 33452 89
all 33453
imp 33454 89
spec 441 10705 3354
spec 33455 17 33456
imp 738 89
all 33458
imp 33459 89
spec 33458 1 3354
imp 28549 738
* 503 1
+ 33463 5
= 33464 292
imp 33465 89
all 33466
imp 33467 89
imp 33468 89
imp 26114 33469
imp 33470 89
imp 33471 26123
all 33472
= 444 636
imp 33474 89
all 33475
imp 33476 89
imp 33477 89
imp 282 33478
imp 33479 89
= 636 284
imp 33481 89
all 33482
imp 33483 89
imp 33484 89
imp 282 33485
imp 33486 89
imp 33480 33487
all 33488
all 33489
spec 455 127 3354
spec 33490 17 33491
spec 33473 5 33492
spec 33462 1 33493
mp 451 33494 3354
mp 291 33461 33495
intro 33496
mp 33460 3354 33497
intro 33498
gen 33499
mp 33445 33457 33500
intro 33501
dne 33502
gen 33503
gen 33504
gen 33505
mp 462 33443 33506
intro 33507
mp 450 3354 28688
intro 33509
dne 33510
mp 282 3354 33511
mp 448 3354 3354
intro 33513
intro 33514
mp 450 3354 33515
intro 33516
dne 33517
spec 582 1 3354
= 1 28701
subst 33520 444 142 3354 28709
subst 22824 444 284 28710 33521
mp 285 33519 33522
intro 33523
mp 584 3354 33524
intro 33525
gen 33526
mp 447 33518 33527
intro 33528
dne 33529
mp 288 33512 33530
intro 33531
intro 33532
gen 33533
gen 33534
gen 33535
gen 33536
mp 456 33508 33537
intro 33538
= 430 183
imp 33540 89
all 33541
imp 33542 89
imp 33543 89
imp 428 33544
imp 33545 89
imp 33546 89
all 33547
imp 33548 89
imp 440 33549
all 33550
= 25884 0
imp 33552 89
all 33553
imp 33554 89
imp 33555 89
imp 7341 33556
imp 33557 89
imp 33558 89
all 33559
imp 33560 89
ind 440
+ 58 0
= 33563 0
imp 33564 89
all 33565
imp 33566 89
imp 33567 89
imp 361 33568
imp 33569 89
spec 33559 0 3354
mp 361 3354 32122
* 208 0
+ 33573 0
= 33574 0
spec 33565 0 3354
* 6 0
+ 33577 0
= 33578 1
mul0 208
law 33580
add0 33573
law 33582
subst 33579 33573 0 33581 33583
mp 33575 33576 33584
intro 33585
mp 33567 33572 33586
intro 33587
mp 33570 33571 33588
intro 33589
mp 33561 33562 33590
+ 685 5
= 33592 424
imp 33593 89
all 33594
imp 33595 89
imp 33596 89
imp 16223 33597
imp 33598 89
imp 33599 89
all 33600
imp 33601 89
mp 434 3354 3354
intro 33603
intro 33604
mp 436 3354 33605
intro 33606
dne 33607
+ 28741 5
= 33609 675
imp 33610 89
all 33611
imp 33612 89
imp 33613 89
imp 25910 33614
imp 33615 89
imp 33616 89
all 33617
imp 33618 89
= 6 424
imp 33620 89
= 13597 675
imp 33622 89
all 33623
imp 33624 89
+ 685 183
= 33626 424
imp 33627 89
all 33628
imp 33629 89
imp 33630 89
imp 33625 33631
imp 33632 89
spec 33617 6 3354
imp 9961 89
imp 33635 13618
imp 5175 33636
spec 225 6 3354
spec 33637 424 33638
mp 27904 33639 3354
mp 33621 33640 3354
mp 33625 3354 33641
+ 429 6
= 33643 183
spec 33628 1 3354
+ 682 183
= 33646 1
s 430
s 28731
= 33649 208
refl 33648
law 33651
subst 33650 430 17 3354 33652
addS 429 5
law 33654
subst 33647 33648 183 33653 33655
mp 33644 33645 33656
intro 33657
mp 33630 33642 33658
intro 33659
mp 33633 33634 33660
intro 33661
mp 33619 3354 33662
intro 33663
+ 685 0
= 33665 424
imp 33666 89
all 33667
imp 33668 89
imp 33669 89
imp 22374 33670
imp 33671 89
spec 33617 0 3354
spec 361 127 3354
mp 22374 3354 33674
* 424 208
+ 33676 0
= 33677 183
spec 33667 208 3354
+ 29148 0
= 33680 1
+ 429 424
= 28995 1
+ 64 1
+ 64 183
= 33684 33685
= 1 675
subst 9932 6 424 3354 9934
refl 424
law 33689
subst 33687 424 6 33688 33690
+ 58 6
refl 33692
law 33693
subst 33686 6 424 33691 33694
subst 33683 33643 183 33656 33695
mulS 424 1
law 33697
add0 33676
law 33699
subst 33681 33676 33682 33698 33700
subst 33681 33682 183 33696 33701
mp 33678 33679 33702
intro 33703
mp 33669 33675 33704
intro 33705
mp 33672 33673 33706
intro 33707
mp 33619 3354 33708
intro 33709
mp 33621 33664 33710
intro 33711
dne 33712
mp 33619 3354 33713
intro 33714
gen 33715
mp 433 33608 33716
intro 33717
dne 33718
intro 33719
mp 436 3354 28887
intro 33721
dne 33722
mp 428 33720 33723
mp 33602 3354 33724
intro 33725
gen 33726
mp 439 3354 33727
intro 33728
dne 33729
intro 33730
gen 33731
mp 33551 33591 33732
gen 33733
mp 442 33539 33734
intro 33735
imp 21159 409
imp 370 33737
all 33738
imp 33739 413
imp 33740 89
imp 33741 89
imp 370 33742
imp 33743 89
imp 33744 89
all 33745
imp 33746 89
imp 421 33747
all 33748
imp 1112 409
imp 370 33750
all 33751
imp 33752 215
imp 33753 89
imp 33754 89
imp 370 33755
imp 33756 89
imp 33757 89
all 33758
imp 33759 89
ind 421
= 59 183
imp 33762 89
all 33763
imp 33764 89
imp 1112 33765
imp 370 33766
all 33767
imp 117 89
imp 33768 33769
imp 33770 89
imp 33771 89
imp 361 33772
imp 33773 89
spec 33758 208 3354
= 257 0
imp 33776 89
all 33777
imp 33778 89
spec 196 0 3354
spec 6403 1 6404
spec 6402 0 33781
mp 370 33782 3354
mp 1112 33783 3354
mp 33779 33780 33784
intro 33785
dne 33786
intro 33787
intro 33788
gen 33789
mp 33768 3354 33790
mp 117 33791 5155
intro 33792
mp 33771 33572 33793
intro 33794
mp 33774 33775 33795
intro 33796
mp 33760 33761 33797
= 8 675
imp 33799 89
all 33800
imp 33801 89
imp 33802 409
imp 370 33803
all 33804
imp 33805 20337
imp 33806 89
imp 33807 89
imp 370 33808
imp 33809 89
imp 33810 89
all 33811
imp 33812 89
* 5 183
= 257 33814
imp 33815 89
all 33816
imp 33817 89
* 17 424
= 59 33819
imp 33820 89
all 33821
imp 33822 89
imp 21159 33823
imp 370 33824
all 33825
= 128 33814
imp 33827 89
all 33828
imp 33829 89
imp 33830 89
imp 33826 33831
imp 33832 89
imp 33833 89
imp 33818 33834
imp 33835 89
spec 33811 21286 3354
spec 377 1 3354
spec 376 6 33838
mp 370 33839 3354
spec 361 5 3354
mp 25757 33840 33841
mp 33818 3354 33842
imp 9932 89
spec 15464 183 15466
imp 489 300
imp 370 33846
spec 33847 1 3354
mp 370 33848 3354
spec 392 17 16224
spec 224 183 21466
mp 21159 33851 3354
mp 33844 33852 3354
mp 428 33850 33853
mp 405 33849 33854
mp 409 33845 33855
mp 33823 3354 33856
intro 33857
= 64 33814
spec 33821 5 3354
= 8325 33819
subst 1068 1 183 3354 3391
* 1 424
= 429 33863
spec 66 183 3354
spec 33864 5 33865
subst 33861 183 1 33862 33866
mp 33859 33860 33867
intro 33868
mp 33823 3354 33869
intro 33870
mp 33844 33858 33871
intro 33872
dne 33873
intro 33874
intro 33875
gen 33876
mp 33826 3354 33877
= 8 33814
imp 33879 89
all 33880
imp 33881 89
spec 24549 1 24550
spec 24031 21286 33883
mp 136 33884 3354
spec 400 1 3354
spec 399 6 33886
mp 25757 33887 33841
mp 33882 33885 33888
mp 33830 33878 33889
intro 33890
mp 33833 33843 33891
intro 33892
mp 33836 33837 33893
intro 33894
intro 33895
mp 136 3354 3354
intro 33897
intro 33898
mp 414 3354 33899
intro 33900
dne 33901
mp 136 33896 33902
intro 33903
mp 412 3354 3354
intro 33905
intro 33906
mp 414 3354 33907
intro 33908
dne 33909
mp 412 33904 33910
intro 33911
mp 415 3354 3354
intro 33913
intro 33914
mp 417 3354 33915
intro 33916
dne 33917
mp 415 33912 33918
intro 33919
mp 417 3354 27870
intro 33921
dne 33922
mp 370 33920 33923
intro 33924
mp 418 33925 3354
mp 33813 3354 33926
intro 33927
gen 33928
mp 420 3354 33929
intro 33930
dne 33931
intro 33932
gen 33933
mp 33749 33798 33934
gen 33935
mp 423 33736 33936
intro 33937
+ 15479 1
= 33939 69
imp 33940 89
all 33941
imp 33942 89
= 25 15479
imp 33944 89
all 33945
imp 33946 89
= 128 6230
imp 33948 89
all 33949
imp 33950 89
+ 6230 1
= 33952 5
imp 33953 89
all 33954
imp 33955 89
imp 33956 136
imp 33951 33957
spec 24032 6164 24033
spec 33958 59 33959
= 5 6164
spec 4381 6164 4382
= 1 15479
refl 6164
law 33964
subst 33963 6164 5 6165 33965
mp 33961 33962 33966
mp 33947 33960 33967
= 33952 163
imp 33969 89
all 33970
imp 33971 89
imp 370 33972
imp 16112 33973
= 162 1149
imp 33975 89
all 33976
imp 33977 89
imp 123 33978
imp 5064 33979
all 33980
spec 20331 5 20332
spec 33981 51 33982
spec 33974 1 33983
mp 16108 33984 16134
mp 370 33985 3354
mp 33943 33968 33986
intro 33987
gen 33988
gen 33989
mp 401 33938 33990
intro 33991
+ 4994 1
= 33993 6419
imp 33994 89
all 33995
imp 33996 89
= 4935 18
imp 33998 89
all 33999
imp 34000 89
imp 34001 4605
all 34002
spec 181 5 3354
spec 34003 1 34004
spec 179 51 34005
= 184 6419
imp 34007 89
all 34008
imp 34009 89
= 33993 183
imp 34011 89
all 34012
imp 34013 89
+ 4999 1
= 34015 424
imp 34016 89
all 34017
imp 34018 89
= 34015 5
imp 34020 89
all 34021
imp 34022 89
imp 5175 34023
imp 34019 34024
+ 4919 1
= 34026 17
imp 34027 89
all 34028
imp 34029 89
= 34026 5
imp 34031 89
all 34032
imp 34033 89
imp 123 34034
imp 34030 34035
all 34036
spec 140 6419 3354
spec 34037 6 34038
spec 34025 5401 34039
= 6419 6
imp 9966 34023
spec 125 6419 3354
spec 34042 6 34043
subst 9932 6 6624 9977 9934
subst 9966 6624 6 34045 9964
mp 34041 34044 34046
mp 34014 34040 34047
= 7 6419
imp 34049 89
all 34050
imp 34051 89
spec 20171 5401 20172
mp 188 34053 3354
= 208 5401
spec 5184 5401 5185
subst 6420 5401 257 6418 6435
subst 5183 257 5401 34057 6437
mp 34055 34056 34058
mp 34052 34054 34059
mp 34010 34048 34060
mp 33997 34006 34061
intro 34062
gen 34063
gen 34064
mp 394 33992 34065
intro 34066
= 1151 474
imp 34068 89
all 34069
imp 34070 89
* 127 64
= 34072 69
spec 34069 64 3354
* 142 7719
= 34075 1
* 379 5
* 1149 17
= 34078 8325
refl 34077
law 34080
subst 34079 379 17 3354 34081
= 1 34078
spec 16039 5 16040
subst 34083 34077 34072 34084 34081
subst 34076 34077 69 34082 34085
mp 34073 34074 34086
intro 34087
mp 34071 3354 34088
intro 34089
gen 34090
mp 382 3354 34091
intro 34092
dne 34093
intro 34094
gen 34095
gen 34096
gen 34097
mp 391 34067 34098
intro 34099
+ 1593 1
= 34101 69
imp 34102 89
all 34103
imp 34104 89
= 34101 5
imp 34106 89
all 34107
imp 34108 89
imp 34109 370
imp 1597 34110
spec 6403 1593 6404
spec 34111 59 34112
= 51 1593
spec 3835 1593 3836
mp 34114 34115 21391
mp 1597 34113 34116
= 34101 163
imp 34118 89
all 34119
imp 34120 89
imp 370 34121
imp 611 34122
= 29408 1149
imp 34124 89
all 34125
imp 34126 89
imp 123 34127
imp 485 34128
all 34129
spec 29423 5 29424
spec 34130 51 34131
spec 34123 1 34132
mp 366 34133 3354
mp 370 34134 3354
mp 34105 34117 34135
intro 34136
intro 34137
gen 34138
gen 34139
mp 378 34100 34140
intro 34141
gen 25763
mp 362 34142 34143
intro 34144
= 0 265
imp 34146 89
all 34147
imp 34148 89
imp 34149 89
imp 263 34150
imp 34151 89
= 0 315
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
imp 313 34157
imp 34158 89
imp 2518 34159
= 0 329
imp 34161 89
all 34162
imp 34163 89
imp 34164 89
imp 328 34165
imp 34166 89
imp 3754 34167
imp 34168 89
imp 34160 34169
imp 34170 89
imp 27932 34171
imp 276 34172
all 34173
all 34174
imp 34152 89
imp 34175 34176
imp 34177 89
imp 34178 89
imp 34152 34179
imp 34180 89
imp 34181 89
all 34182
imp 34183 89
spec 354 0 3354
* 51 0
s 34186
= 257 34187
imp 34188 89
all 34189
imp 34190 89
* 1 34187
+ 34192 0
= 0 34193
imp 34194 89
all 34195
imp 34196 89
imp 34197 89
imp 34191 34198
imp 34199 89
* 183 0
s 34201
= 7 34202
imp 34203 89
all 34204
imp 34205 89
* 1 34202
+ 34207 5
= 0 34208
imp 34209 89
all 34210
imp 34211 89
imp 34212 89
imp 34206 34213
imp 34214 89
* 307 0
s 34216
= 306 34217
imp 34218 89
all 34219
imp 34220 89
* 1 34217
+ 34222 6
= 0 34223
imp 34224 89
all 34225
imp 34226 89
imp 34227 89
imp 34221 34228
imp 34229 89
imp 901 34230
= 7 34217
imp 34232 89
all 34233
imp 34234 89
+ 34222 5
= 0 34236
imp 34237 89
all 34238
imp 34239 89
imp 34240 89
imp 34235 34241
imp 34242 89
imp 902 34243
imp 34244 89
imp 34231 34245
imp 34246 89
imp 34215 34247
imp 276 34248
all 34249
all 34250
imp 34200 89
imp 34251 34252
imp 34253 89
imp 34254 89
imp 34200 34255
imp 34256 89
spec 34182 0 3354
= 3398 34187
spec 34189 0 3354
= 1 34187
= 34187 208
mul0 51
law 34263
refl 34187
law 34265
subst 34262 34186 0 34264 34266
subst 34261 34187 51 34267 34266
subst 21387 51 34187 34268 3402
mp 34259 34260 34269
intro 34270
mp 34191 3354 34271
* 0 34187
+ 34273 0
= 0 34274
spec 34195 0 3354
= 1 34274
= 34274 1
= 34274 6422
= 34273 1
* 0 51
spec 49 51 3354
= 34273 48
refl 34273
law 34284
subst 34283 34187 51 34267 34285
subst 34280 34281 0 34282 34286
refl 34274
law 34288
subst 34279 34273 0 34287 34289
subst 34278 6002 0 6007 34290
subst 34277 34274 0 34291 34289
mp 34275 34276 34292
intro 34293
mp 34197 34272 34294
intro 34295
mp 34200 3354 34296
mp 34251 3354 27955
mp 34200 34298 34296
intro 34299
mp 34254 34297 34300
intro 34301
mp 34257 34258 34302
intro 34303
mp 34184 34185 34304
intro 34305
gen 34306
mp 357 34145 34307
intro 34308
mp 201 3354 22015
intro 34310
dne 34311
intro 34312
gen 34313
gen 34314
mp 256 34309 34315
intro 34316
mp 219 21467 19303
subst 1068 1 5 3354 3391
mp 119 4383 34319
mp 123 3354 34320
intro 34321
mp 1546 34318 34322
intro 34323
gen 34324
gen 34325
mp 252 34317 34326
intro 34327
= 236 235
= 235 15902
imp 34330 16275
imp 18546 34331
= 15902 236
imp 34333 1192
imp 4605 34334
all 34335
spec 241 5 3354
spec 34336 17 34337
spec 34332 1 34338
mp 501 34339 20341
= 1 12118
refl 235
law 34342
subst 34341 235 236 3354 34343
mp 34329 34340 34344
subst 1047 5 17 34345 3782
mp 37 3354 34346
intro 34347
= 15902 235
imp 34349 17518
imp 147 34350
* 142 208
= 34352 236
imp 34353 22846
imp 5137 34354
all 34355
spec 241 17 3354
spec 34356 5 34357
spec 34351 1 34358
mp 132 34359 3354
mp 237 34360 3354
mp 37 3354 34361
intro 34362
mp 20336 34348 34363
intro 34364
dne 34365
intro 34366
gen 34367
gen 34368
gen 34369
mp 245 34328 34370
intro 34371
= 21286 0
= 142 143
= 1 20949
refl 5003
law 34376
subst 34375 5003 127 20953 34377
subst 34374 0 1 5520 34378
subst 7308 128 17 3354 34379
intro 34380
= 33684 0
= 12251 0
imp 34383 206
spec 233 64 3354
spec 34384 1 34385
+ 7719 5
= 34387 1
= 1 33814
mulS 1 5
law 34390
refl 21286
law 34392
subst 34389 21286 33684 34391 34393
subst 34388 21286 0 3354 34394
mp 34382 34386 34395
mp 206 34381 34396
intro 34397
+ 12118 21286
+ 12118 0
= 34399 34400
+ 1 33814
= 34402 6422
= 33814 0
imp 34403 34404
+ 1 33819
= 34406 13
= 33819 5
imp 34407 34408
all 34409
spec 46 21286 3354
spec 34410 0 34411
spec 34405 12118 34412
* 142 183
+ 34414 33814
= 34415 1
* 128 6
* 4934 183
= 34418 1
* 17 6
* 127 183
= 34421 1
+ 34414 0
= 1 34423
add0 12118
law 34425
refl 34400
law 34427
subst 34424 34400 12118 34426 34428
= 1 34414
refl 12118
law 34431
subst 34430 12118 34420 3354 34432
subst 34422 12118 34400 34429 34433
= 34418 12120
refl 34417
law 34436
subst 34435 128 17 3354 34437
subst 34419 34420 34400 34434 34438
+ 10637 127
+ 64 34440
+ 1 34441
= 1 34418
* 4995 6624
* 11501 4969
= 34445 1
+ 12136 34440
+ 12138 1
= 34448 12252
spec 22 64 11518
spec 34449 34440 34450
* 127 6624
+ 12171 34452
* 142 4969
+ 12174 34454
= 34455 1
+ 12136 34452
+ 12138 34454
= 34458 34448
= 34454 1
spec 5233 10637 5234
+ 6230 163
+ 15507 161
= 34463 1
+ 127 163
+ 142 161
= 34466 143
refl 34465
law 34468
subst 34467 163 10637 13251 34469
= 34463 20933
spec 53 127 3354
refl 34462
law 34473
subst 34471 6230 127 34472 34474
subst 34464 34465 10638 34470 34475
* 142 257
+ 15507 1151
= 34477 34478
spec 32420 51 32421
spec 34479 5 34480
subst 34460 34462 10638 34476 34481
subst 34460 10638 34440 34461 34482
refl 34457
law 34484
subst 34459 34452 34440 34483 34485
+ 1 34454
= 34455 34487
refl 34453
law 34489
subst 34488 12171 12136 12193 34490
subst 34456 34457 34447 34486 34491
* 11501 1
+ 59 1151
= 34493 34494
spec 79 127 29916
spec 34495 6624 34496
subst 34446 34453 34447 34492 34497
subst 34446 34447 34442 34451 34498
* 4995 6
* 11501 183
= 34501 34493
refl 34500
law 34503
subst 34502 6 6624 9977 34504
subst 34435 128 4995 11488 34437
subst 34419 34500 34444 34505 34506
subst 34419 34444 34442 34499 34507
subst 34443 34417 34442 34508 34437
+ 34440 12136
+ 2265 142
+ 34511 12138
= 34512 1
+ 64 127
+ 1 34514
+ 10637 34515
+ 7719 142
+ 5 34517
+ 2265 34518
= 34519 1
+ 10637 34514
+ 1 34521
+ 2265 34517
+ 5 34523
= 34524 8
+ 2265 12251
+ 7719 13179
= 34526 34527
spec 13194 64 13195
spec 34528 127 34529
refl 34522
law 34531
subst 34525 34521 34441 34530 34532
spec 13194 1 13195
spec 31651 34514 34534
subst 34520 34522 34442 34533 34535
+ 127 12136
+ 10637 34537
+ 142 12138
+ 2265 34539
= 34540 13179
= 34539 1
+ 127 64
+ 1 34543
+ 142 7719
+ 5 34545
= 34546 8
spec 5233 64 5234
refl 34544
law 34549
subst 34547 34543 34514 34548 34550
spec 4914 64 30223
subst 34542 34544 34515 34551 34552
refl 34538
law 34554
subst 34541 34537 34515 34553 34555
+ 34511 1
+ 2265 143
= 34557 34558
+ 2911 5
+ 34560 1
= 34561 13190
all 34562
spec 23 10637 3354
spec 34563 127 34564
spec 34559 12136 34565
subst 34513 34538 34516 34556 34566
subst 34513 34516 34442 34536 34567
+ 34440 21286
+ 34511 33814
= 34570 34557
= 33814 1
= 33814 59
subst 34573 6 6624 9977 34393
subst 34572 12171 12136 12193 34574
refl 34569
law 34576
subst 34571 21286 12136 34575 34577
= 34415 34402
= 34414 1
= 34414 1151
subst 34581 6 6624 9977 34432
subst 34580 34452 34440 34483 34582
refl 34399
law 34584
subst 34579 12118 34440 34583 34585
subst 34416 34569 34510 34578 34586
subst 34416 34510 34442 34568 34587
subst 34416 34442 34417 34509 34588
subst 34416 34417 34400 34439 34589
mp 34401 34413 34590
mp 34373 34398 34591
mp 17518 3354 34592
intro 34593
gen 34594
mp 131 3354 34595
intro 34596
dne 34597
intro 34598
intro 34599
gen 34600
gen 34601
gen 34602
mp 242 34372 34603
intro 34604
= 15058 0
= 208 0
imp 34606 34607
imp 232 34608
all 34609
= 6422 0
imp 34611 19325
ind 232
mp 34612 34613 19338
= 9 0
nz 8
law 34616
addS 5 1
law 34618
subst 15060 15058 9 34619 15064
subst 15057 15058 0 3354 34620
mp 34615 34617 34621
intro 34622
dne 34623
intro 34624
intro 34625
gen 34626
mp 34610 34614 34627
gen 34628
mp 234 34605 34629
intro 34630
spec 17936 1 17937
spec 5177 5 34632
spec 26689 1 26690
mp 123 34634 3354
mp 202 34635 3354
mp 201 34633 34636
mp 219 34637 3354
mp 20615 20616 34638
intro 34639
dne 34640
intro 34641
intro 34642
gen 34643
gen 34644
mp 230 34631 34645
intro 34646
mp 207 33438 3354
spec 1667 1 3354
+ 675 5
= 34650 1
= 1 148
refl 150
law 34653
subst 34652 150 17 3354 34654
subst 1028 17 150 34655 12015
= 34650 143
+ 4971 1
+ 4907 5
= 34659 1
+ 4907 1
= 34661 5240
spec 6628 127 6629
spec 34662 1 34663
subst 34660 4910 11480 11491 34664
= 34650 13
refl 779
law 34667
subst 34666 424 4971 20963 34668
subst 34651 34658 11480 34665 34669
subst 34651 11480 11477 11499 34670
subst 34657 208 5 25883 34671
subst 34651 150 17 34656 34672
mp 5168 34649 34673
intro 34674
mp 1669 3354 34675
intro 34676
gen 34677
mp 211 34648 34678
intro 34679
dne 34680
mp 5171 3354 34681
intro 34682
= 127 128
subst 34684 0 1 5520 11066
subst 17653 25 5 3354 34685
mp 37 3354 34686
intro 34687
dne 34688
mp 5171 3354 34689
intro 34690
mp 207 34683 34691
intro 34692
dne 34693
mp 5171 3354 34694
intro 34695
gen 34696
mp 122 3354 34697
intro 34698
dne 34699
intro 34700
intro 34701
gen 34702
gen 34703
mp 226 34647 34704
intro 34705
= 8 183
imp 34707 89
all 34708
imp 34709 89
imp 253 34710
all 34711
imp 221 34712
all 34713
imp 112 89
imp 34715 1112
all 34716
ind 221
mp 112 3354 5493
intro 34719
dne 34720
intro 34721
gen 34722
mp 34717 34718 34723
spec 189 17 5214
spec 20338 1 3354
imp 749 24960
spec 190 17 3354
spec 34727 1 34728
mp 136 34729 3354
subst 17933 208 5 25883 34730
mp 5171 3354 34731
intro 34732
mp 413 34726 34733
mp 405 34725 34734
subst 33802 208 5 25883 34735
mp 16143 3354 34736
intro 34737
gen 34738
mp 211 34648 34739
intro 34740
dne 34741
mp 34710 3354 34742
intro 34743
spec 112 6 3354
subst 21159 0 1 5520 34745
mp 34710 3354 34746
intro 34747
mp 207 34744 34748
intro 34749
dne 34750
intro 34751
gen 34752
intro 34753
gen 34754
mp 34714 34724 34755
mp 222 34706 34756
intro 34757
imp 34607 89
= 6 208
imp 34760 89
all 34761
imp 34762 89
imp 34759 34763
imp 213 34764
all 34765
imp 19325 89
= 0 208
imp 34768 89
all 34769
imp 34770 89
imp 34767 34771
ind 213
mp 19325 3354 5527
intro 34774
dne 34775
intro 34776
mp 34772 34773 34777
spec 34761 1 3354
mp 5182 34779 5188
intro 34780
intro 34781
intro 34782
gen 34783
mp 34766 34778 34784
mp 214 34758 34785
intro 34786
mp 201 34633 3354
spec 124 5 4528
mp 1068 34789 23354
mp 219 34788 34790
mp 20615 20616 34791
intro 34792
intro 34793
gen 34794
gen 34795
mp 205 34787 34796
intro 34797
nz 1
law 34799
= 15058 4526
= 12307 6422
imp 34802 13637
+ 1 183
= 34804 13
= 183 5
imp 34805 34806
all 34807
spec 46 208 3354
spec 34808 0 34809
spec 34803 5 34810
subst 32129 5 4526 4535 3354
subst 15061 12240 7 32139 15066
subst 15061 7 4526 34812 34813
mp 34801 34811 34814
mp 34607 34800 34815
mp 89 3354 34816
intro 34817
gen 34818
mp 194 3354 34819
intro 34820
dne 34821
intro 34822
gen 34823
mp 197 34798 34824
intro 34825
spec 20167 1 3354
+ 424 5
= 34828 208
subst 1047 5 25 19015 3782
= 34828 1
+ 51 42
s 25
s 150
= 1 34834
= 34834 1
+ 42 51
+ 1296 51
= 34838 1
+ 1 4969
spec 11506 17 11508
+ 1 4994
+ 5 4999
= 34843 8
refl 34842
law 34845
subst 34844 4994 4969 4998 34846
= 23981 12154
spec 22 17 11518
spec 34848 51 34849
subst 34839 34842 34840 34847 34850
subst 34839 34840 34832 34841 34851
s 42
= 1 34838
+ 42 0
s 34855
+ 1296 0
s 34857
= 34858 208
add0 42
law 34860
refl 34856
law 34862
subst 34859 34855 42 34861 34863
addS 42 0
law 34865
subst 34839 34856 34853 34864 34866
refl 34837
law 34868
subst 34854 34837 34853 34867 34869
= 34834 208
refl 34833
law 34872
subst 34871 25 42 23561 34873
subst 34836 34853 34837 34870 34874
subst 34836 34837 34832 34852 34875
subst 34835 34833 34832 34876 34873
+ 4971 5
= 34878 1
+ 51 150
= 34880 257
refl 12165
law 34882
subst 34881 25 42 23561 34883
= 34658 4910
spec 6628 17 6629
spec 34885 1 34886
subst 34879 12165 34832 34884 34887
= 34828 13
refl 184
law 34890
subst 34889 183 4969 5015 34891
subst 34831 12164 34832 34888 34892
subst 34831 34832 34833 34877 34893
subst 34829 25 5 34830 34894
mp 185 34827 34895
intro 34896
mp 20169 3354 34897
intro 34898
gen 34899
mp 122 3354 34900
intro 34901
dne 34902
intro 34903
gen 34904
gen 34905
mp 191 34826 34906
intro 34907
spec 145 1 3354
+ 128 5
= 34910 18
= 4935 128
= 4934 127
imp 34912 34913
= 24087 8
= 4042 5
imp 34915 34916
all 34917
spec 40 128 3354
spec 34918 17 34919
spec 34914 5 34920
+ 4934 17
= 34922 1
+ 1 1296
+ 148 5
= 1 34925
= 34925 1
+ 1234 5
= 34928 1
+ 5 4995
spec 32 127 12158
+ 17 4934
= 34932 25
refl 12154
law 34934
subst 34933 128 4995 11488 34935
+ 17 143
= 23990 34937
spec 21908 127 21909
spec 34938 1 34939
subst 34929 12154 34930 34936 34940
subst 34929 34930 34924 34931 34941
= 34925 13
refl 174
law 34944
subst 34943 150 1296 23845 34945
subst 34927 23981 34924 34942 34946
subst 34926 174 34924 34947 34945
+ 4995 5
+ 11501 17
= 34950 1
+ 1 150
+ 5 148
= 34953 8
refl 34952
law 34955
subst 34954 150 1296 23845 34956
spec 11517 5 11519
subst 34951 34952 34924 34957 34958
= 34922 42
refl 34910
law 34961
subst 34960 128 4995 11488 34962
subst 34923 34949 34924 34959 34963
subst 34923 34924 174 34948 34964
subst 34923 174 18 3354 34965
mp 34911 34921 34966
mp 129 34909 34967
intro 34968
mp 147 3354 34969
intro 34970
gen 34971
mp 177 3354 34972
intro 34973
dne 34974
intro 34975
gen 34976
gen 34977
gen 34978
mp 182 34908 34979
intro 34980
= 20864 161
imp 34982 89
all 34983
imp 34984 89
= 20876 8930
imp 34986 89
all 34987
imp 34988 89
+ 10637 1151
+ 8930 34990
= 34991 161
spec 34987 34990 3354
+ 2265 64
+ 8236 34994
= 34995 9929
= 1 5079
refl 593
law 34998
subst 34997 593 142 3354 34999
subst 6325 142 593 35000 9937
* 5079 5
+ 2265 35002
+ 8236 35003
* 5079 1
= 35004 35005
= 1 4934
subst 35007 128 17 3354 11364
subst 1028 17 128 35008 12015
= 35004 1
+ 10637 2911
+ 7309 35011
+ 64 35012
* 593 128
* 5079 4934
= 1 35015
= 35015 1
* 23898 4995
+ 17 292
* 35019 11501
= 35020 1
+ 64 10637
+ 7309 2911
+ 35022 35023
+ 7719 2265
+ 17055 8224
+ 35025 35026
= 35027 1
+ 10637 35023
+ 64 35029
+ 2265 35026
+ 7719 35031
= 35032 12251
+ 2265 24375
+ 17055 13179
= 35034 35035
spec 13194 7309 13195
spec 35036 2911 35037
refl 35030
law 35039
subst 35033 35029 35012 35038 35040
+ 35025 1
= 35042 34527
spec 12295 10637 12296
spec 35043 35023 35044
subst 35028 35030 35013 35041 35045
* 5 4995
* 490 4995
+ 35047 35048
* 17 11501
* 292 11501
+ 35050 35051
= 35052 1
+ 35022 35048
+ 35025 35051
= 35055 35042
= 35051 1
+ 1238 8930
+ 1393 8236
= 35059 1
+ 7309 8930
+ 17055 8236
= 35062 24375
refl 35061
law 35064
subst 35063 8930 2911 8933 35065
+ 1 8236
= 35059 35067
refl 35058
law 35069
subst 35068 1238 7309 8995 35070
subst 35060 35061 35023 35066 35071
spec 25561 1 25562
spec 11741 127 35073
subst 35057 35058 35023 35072 35074
refl 35054
law 35076
subst 35056 35048 35023 35075 35077
+ 1 35051
= 35052 35079
= 35050 1
+ 59 10637
+ 69 2265
= 35083 13180
refl 35082
law 35085
subst 35084 59 64 8328 35086
spec 19495 1 19496
spec 72 127 35088
subst 35081 35082 35022 35087 35089
refl 35049
law 35091
subst 35080 35047 35022 35090 35092
subst 35053 35054 35024 35078 35093
* 35019 1
+ 70 1395
= 35095 35096
* 150 1
+ 379 59
= 35098 35099
all 35100
spec 80 5 3354
spec 35101 490 35102
spec 35097 4995 35103
subst 35021 35049 35024 35094 35104
subst 35021 35024 35013 35046 35105
* 23898 128
* 35019 4934
= 35108 35095
refl 35107
law 35110
subst 35109 128 4995 11488 35111
* 1 4934
= 35015 35113
spec 23630 5 23631
refl 35014
law 35116
subst 35114 593 23898 35115 35117
subst 35017 35107 35018 35112 35118
subst 35017 35018 35013 35106 35119
subst 35016 35014 35013 35120 35117
+ 7309 10637
+ 64 35122
+ 2911 35123
+ 17055 2265
+ 7719 35125
+ 8224 35126
= 35127 1
+ 2911 35122
+ 64 35129
+ 8224 35125
+ 7719 35131
= 35132 12251
= 35131 1
+ 2911 10637
+ 7309 35135
+ 8224 2265
+ 17055 35137
= 35138 24375
+ 8224 1
+ 1 8224
= 35140 35141
spec 15 2911 3354
spec 35142 10637 35143
refl 35136
law 35145
subst 35139 35135 35011 35144 35146
+ 8224 24375
+ 17055 35140
= 35148 35149
+ 2900 8
+ 2900 1
+ 5 35152
= 35151 35153
all 35154
spec 34 2911 3354
spec 35155 7309 35156
spec 35150 10637 35157
subst 35134 35136 35012 35147 35158
refl 35130
law 35160
subst 35133 35129 35012 35159 35161
+ 8224 12251
+ 7719 35140
= 35163 35164
spec 35155 64 35156
spec 35165 35122 35166
subst 35128 35130 35013 35162 35167
* 593 1
+ 10637 35169
+ 2911 35170
+ 8224 35003
= 35172 35140
= 35003 1
+ 64 7309
+ 10637 35175
+ 7719 17055
+ 2265 35177
= 35178 1
+ 10637 7309
+ 64 35180
+ 2265 17055
+ 7719 35182
= 35183 12251
spec 13181 7309 13182
refl 35181
law 35186
subst 35184 35180 35122 35185 35187
spec 34528 7309 34529
subst 35179 35181 35123 35188 35189
= 35003 13179
= 35002 1
* 23898 1
* 35019 5
= 35194 1
+ 59 1238
+ 69 1393
= 35197 1
+ 64 1238
+ 7719 1393
= 35200 12251
refl 35199
law 35202
subst 35201 1238 7309 8995 35203
= 35197 25532
refl 35196
law 35206
subst 35205 59 64 8328 35207
subst 35198 35199 35175 35204 35208
spec 35097 1 35103
subst 35195 35196 35175 35209 35210
= 35002 64
refl 35169
law 35213
subst 35212 593 23898 35115 35214
subst 35192 35193 35175 35211 35215
refl 35170
law 35217
subst 35191 35169 35175 35216 35218
subst 35174 35176 35123 35190 35219
refl 35171
law 35221
subst 35173 35170 35123 35220 35222
+ 1 35003
= 35004 35224
+ 8930 35170
refl 35226
law 35227
subst 35225 8930 2911 8933 35228
subst 35010 35171 35124 35223 35229
subst 35010 35124 35013 35168 35230
subst 35010 35013 35014 35121 35231
subst 35006 128 17 35009 35232
subst 34996 593 142 35001 35233
mp 34992 34993 35234
intro 35235
mp 34989 3354 35236
intro 35237
gen 35238
mp 131 3354 35239
intro 35240
dne 35241
mp 34985 3354 35242
intro 35243
gen 35244
mp 146 3354 35245
intro 35246
dne 35247
intro 35248
intro 35249
gen 35250
gen 35251
gen 35252
gen 35253
mp 173 34981 35254
intro 35255
+ 2862 1
= 35257 148
imp 35258 89
all 35259
imp 35260 89
+ 2865 1
= 35262 2862
imp 35263 89
all 35264
imp 35265 89
+ 2862 8
= 35267 148
spec 35264 8 3354
+ 2865 18
= 35270 4995
= 35270 5080
= 35270 1
+ 5 4904
+ 1 35274
+ 593 128
+ 5079 4934
= 1 35277
= 35277 1
+ 23898 4995
+ 35019 11501
= 35281 1
+ 1 4904
+ 5 35283
spec 32 4904 12158
+ 490 4995
+ 5 35286
+ 292 11501
+ 17 35288
= 35289 25
= 35288 1
+ 1 2862
+ 5 2865
= 35293 8
spec 23630 127 23631
refl 35292
law 35296
subst 35294 2862 4904 35295 35297
+ 636 8
+ 5 5089
= 35299 35300
all 35301
spec 34 490 3354
spec 35302 1 35303
spec 4986 127 35304
subst 35291 35292 35283 35298 35305
refl 35287
law 35307
subst 35290 35286 35283 35306 35308
+ 35019 1
+ 17 4984
= 35310 35311
spec 21908 490 21909
spec 35312 4995 35313
subst 35282 35287 35284 35309 35314
subst 35282 35284 35275 35285 35315
+ 23898 128
+ 35019 4934
= 35318 35310
refl 35317
law 35320
subst 35319 128 4995 11488 35321
+ 1 4934
= 35277 35323
refl 35276
law 35325
subst 35324 593 23898 35115 35326
subst 35279 35317 35280 35322 35327
subst 35279 35280 35275 35316 35328
subst 35278 35276 35275 35329 35326
+ 4904 13
+ 24342 10138
= 35332 1
+ 1 23898
+ 127 35334
+ 5 35019
+ 142 35336
= 35337 1
+ 127 23898
+ 1 35339
+ 142 35019
+ 5 35341
= 35342 8
+ 142 25
= 35344 34937
spec 5245 5 5246
spec 35345 490 35346
refl 35340
law 35348
subst 35343 35339 35274 35347 35349
spec 4914 23898 30223
subst 35338 35340 35275 35350 35351
+ 490 13
+ 127 35353
+ 292 10138
+ 142 35355
= 35356 143
= 35355 1
+ 1 593
+ 5 5079
= 35360 8
refl 35359
law 35362
subst 35361 593 23898 35115 35363
spec 4986 5 35304
subst 35358 35359 35334 35364 35365
refl 35354
law 35367
subst 35357 35353 35334 35366 35368
+ 24342 1
+ 142 4984
= 35370 35371
= 25334 5242
all 35373
spec 23 127 3354
spec 35374 490 35375
spec 35372 13 35376
subst 35333 35354 35335 35369 35377
subst 35333 35335 35275 35352 35378
+ 4904 8
+ 24342 18
= 35381 35370
refl 35380
law 35383
subst 35382 8 13 12277 35384
+ 1 18
= 35270 35386
refl 35267
law 35388
subst 35387 2862 4904 35295 35389
subst 35273 35380 35331 35385 35390
subst 35273 35331 35275 35379 35391
subst 35273 35275 35276 35330 35392
subst 35272 128 17 35009 35393
subst 35271 593 142 35001 35394
mp 35268 35269 35395
intro 35396
mp 35266 3354 35397
intro 35398
gen 35399
mp 131 3354 35400
intro 35401
dne 35402
mp 35261 3354 35403
intro 35404
gen 35405
mp 146 3354 35406
intro 35407
dne 35408
intro 35409
intro 35410
gen 35411
gen 35412
gen 35413
gen 35414
mp 160 35256 35415
intro 35416
= 4912 17
spec 20320 8 3354
+ 490 18
= 35420 1
= 35420 13
= 1 4042
subst 35423 4934 127 3354 27557
subst 2948 127 4934 35424 12123
+ 1 11501
+ 4042 5
= 1 35427
= 35427 1
+ 24002 5
= 35430 1
+ 5 5232
spec 32 142 12158
+ 17 593
= 35434 25
spec 4925 1 4926
refl 4913
law 35437
subst 35435 143 5232 35436 35438
+ 17 4037
= 24003 35440
spec 21908 142 21909
spec 35441 1 35442
subst 35431 4913 35432 35439 35443
subst 35431 35432 35426 35433 35444
= 35427 13
spec 4925 5 4926
refl 4935
law 35448
subst 35446 4934 11501 35447 35449
subst 35429 11516 35426 35445 35450
subst 35428 4935 35426 35451 35449
+ 142 13
+ 490 10138
= 35454 1
+ 5 4042
= 35456 8
refl 35323
law 35458
subst 35457 4934 11501 35447 35459
spec 4987 1 4988
spec 5244 5 35461
subst 35455 35323 35426 35460 35462
= 35420 4037
refl 4912
law 35465
subst 35464 8 13 12277 35466
subst 35421 35453 35426 35463 35467
subst 35421 35426 4935 35452 35468
subst 35422 4934 127 35425 35469
subst 35421 128 17 35009 35470
mp 35418 35419 35471
intro 35472
mp 20322 3354 35473
intro 35474
gen 35475
mp 131 3354 35476
intro 35477
dne 35478
mp 4605 3354 35479
intro 35480
gen 35481
mp 131 3354 35482
intro 35483
dne 35484
intro 35485
intro 35486
gen 35487
gen 35488
gen 35489
mp 141 35417 35490
intro 35491
spec 121 0 3354
= 4370 1
subst 35494 5 1 3354 4532
mp 19331 35493 35495
intro 35496
intro 35497
gen 35498
gen 35499
mp 126 35492 35500
intro 35501
= 5401 208
spec 115 51 3354
subst 2094 208 257 6437 5188
subst 6421 257 208 35505 6418
mp 35503 35504 35506
intro 35507
gen 35508
mp 118 35502 35509
intro 35510
spec 110 1 3354
mp 3 35512 11986
intro 35513
gen 35514
mp 113 35511 35515
intro 35516
= 6422 1
spec 105 0 3354
mp 35518 35519 6427
intro 35520
gen 35521
mp 108 35517 35522
intro 35523
= 5407 0
spec 100 0 3354
mul0 1
law 35527
mp 35525 35526 35528
intro 35529
gen 35530
mp 103 35524 35531
intro 35532
spec 95 1 3354
mp 56 35534 18393
intro 35535
gen 35536
mp 98 35533 35537
intro 35538
spec 90 51 3354
mp 53 35540 6217
intro 35541
gen 35542
mp 93 35539 35543
intro 35544
* 69 208
* 17 236
= 35546 35547
imp 84 35548
all 35549
* 59 0
* 5 5407
= 35551 35552
ind 84
* 69 0
= 35555 1
= 11947 70
= 1 11946
refl 5407
law 35559
subst 35558 5407 0 35528 35560
subst 35557 0 5407 35561 11952
subst 5487 11946 35552 35562 11953
mul0 59
law 35564
subst 35556 0 35552 35563 35565
mp 35553 35554 35566
* 474 6
= 35568 1
+ 82 69
* 474 5
+ 35571 474
= 35572 1
+ 83 69
+ 32735 474
= 35575 1
+ 59 5
* 17 35577
+ 69 17
* 127 35579
= 35580 379
= 1 34420
mulS 5 1
law 35583
refl 236
law 35585
subst 35582 236 35577 35584 35586
refl 35578
law 35588
subst 35581 35577 236 35587 35589
= 1 35580
* 127 980
+ 32735 379
= 35592 35593
spec 30603 59 30604
spec 35594 5 35595
subst 35591 35578 35574 35596 35589
subst 35576 35578 35547 35590 35597
= 35572 31946
refl 35570
law 35600
subst 35599 82 83 3354 35601
subst 35573 35574 35547 35598 35602
mulS 69 1
law 35604
subst 35569 35570 35547 35603 35605
intro 35606
gen 35607
mp 35550 35567 35608
gen 35609
gen 35610
mp 87 35545 35611
intro 35612
* 1269 5
= 35614 1
* 1 18
* 5 1269
= 35617 1
+ 8325 64
+ 10637 7719
= 35620 1
+ 70 64
+ 163 7719
= 35623 24530
spec 66 1 3354
spec 65 5 35625
refl 35622
law 35627
subst 35624 64 59 35626 35628
= 35620 10714
spec 65 17 35625
refl 35619
law 35632
subst 35630 8325 70 35631 35633
subst 35621 35622 77 35629 35634
* 5 128
+ 10637 59
= 35636 35637
spec 73 17 12190
spec 35638 5 35639
subst 35618 35619 77 35635 35640
* 1269 1
* 1 1269
= 35642 35643
spec 66 18 3354
spec 35644 1 35645
subst 35615 35616 77 35641 35646
gen 35647
gen 35648
gen 35649
mp 81 35613 35650
intro 35651
* 17 15058
+ 69 235
= 35653 35654
imp 72 35655
all 35656
* 5 6422
+ 59 11946
= 35658 35659
ind 72
* 17 4526
= 35662 1
+ 59 0
+ 69 0
= 35665 980
refl 35664
law 35667
subst 35666 0 11946 11953 35668
= 1 35665
add0 59
law 35671
subst 35670 35664 59 35672 35668
subst 18462 35664 35659 35669 35673
= 35662 70
refl 35658
law 35676
subst 35675 6422 1 6427 35677
subst 35663 59 35659 35674 35678
mp 35660 35661 35679
* 127 15059
= 35681 1
* 17 9
* 127 15046
= 35684 1
+ 68 17
* 127 18
+ 35687 127
= 35688 1
+ 71 17
+ 474 163
+ 35691 127
= 35692 1
+ 70 17
+ 69 35694
+ 163 127
+ 474 35696
= 35697 1001
mulS 17 1
law 35699
subst 34341 235 35694 35700 34343
refl 35695
law 35702
subst 35698 35694 235 35701 35703
+ 35691 1
+ 474 24530
= 35705 35706
+ 24840 1
+ 1177 8
= 35708 35709
all 35710
spec 23 69 3354
spec 35711 70 35712
spec 35707 17 35713
subst 35693 35695 35654 35704 35714
= 35688 4995
refl 35686
law 35717
subst 35716 68 71 3354 35718
subst 35689 35690 35654 35715 35719
mulS 17 8
law 35721
subst 35685 35686 35654 35720 35722
= 35681 379
refl 35653
law 35725
subst 35724 15058 9 34619 35726
subst 35682 35683 35654 35723 35727
intro 35728
gen 35729
mp 35657 35680 35730
gen 35731
gen 35732
mp 75 35652 35733
intro 35734
= 236 10705
imp 65 35736
all 35737
= 5407 48
ind 65
= 11946 1
subst 35741 0 48 10601 35528
mp 35739 35740 35742
= 34420 1
= 35579 1
spec 62 1 3354
spec 61 5 35746
subst 10708 10705 10707 35747 10725
= 35579 42
refl 35577
law 35750
subst 35749 59 64 3354 35751
subst 35745 10707 10705 35748 35752
subst 35744 35577 10705 35753 35584
intro 35754
gen 35755
mp 35738 35743 35756
gen 35757
mp 67 35735 35758
intro 35759
* 6 208
+ 236 208
= 35761 35762
imp 61 35763
all 35764
+ 5407 0
= 33573 35766
ind 61
= 33577 1
= 1 22745
add0 5407
law 35771
refl 35766
law 35773
subst 35770 35766 5407 35772 35774
subst 5487 5407 35766 35775 35561
subst 35769 0 35766 35776 33581
mp 35767 35768 35777
* 183 6
= 35779 1
+ 24995 183
= 35781 1
+ 60 6
+ 69 5
+ 35784 183
= 35785 1
+ 60 5
s 35787
+ 35784 17
s 35789
= 35790 1
+ 35577 1
s 35792
+ 35579 5
s 35794
= 35795 1
+ 35577 208
+ 35579 6
= 35798 12307
refl 35797
law 35800
subst 35799 35577 236 35587 35801
= 1 35798
addS 35577 1
law 35804
subst 35803 35797 35793 35805 35801
subst 35796 35797 35762 35802 35806
= 35790 208
+ 35784 1
+ 980 5
= 35809 35810
+ 563 1
+ 1001 5
= 35812 35813
all 35814
spec 29 59 3354
spec 35815 1 35816
spec 35811 5 35817
refl 35788
law 35819
subst 35808 35787 35792 35818 35820
subst 35791 35793 35762 35807 35821
addS 60 5
law 35823
subst 35786 35788 35762 35822 35824
= 35781 34804
subst 35826 58 60 3354 33694
subst 35782 35783 35762 35825 35827
mulS 6 1
law 35829
subst 35780 33692 35762 35828 35830
intro 35831
gen 35832
mp 35765 35778 35833
gen 35834
mp 63 35760 35835
intro 35836
* 51 208
= 35838 208
imp 56 35839
all 35840
= 34186 0
ind 56
mp 35842 35843 34264
* 51 6
= 35845 1
+ 55 51
+ 258 51
= 35848 1
+ 55 0
s 35850
+ 258 0
s 35852
= 35853 1
subst 18392 55 1 3354 18395
= 35853 208
add0 55
law 35857
refl 35851
law 35859
subst 35856 35850 55 35858 35860
subst 35854 18385 208 35855 35861
addS 55 0
law 35863
subst 35849 35851 208 35862 35864
mulS 51 1
law 35866
subst 35846 35847 208 35865 35867
intro 35868
gen 35869
mp 35841 35844 35870
mp 57 35837 35871
intro 35872
= 6164 1
+ 5407 1
+ 11946 5
= 35876 1
= 35876 13
refl 35875
law 35879
subst 35878 5407 0 35528 35880
subst 35877 2 1 11986 35881
mulS 1 0
law 35883
subst 35874 35875 1 35882 35884
gen 35885
mp 54 35873 35886
intro 35887
* 0 208
= 35889 0
imp 49 35890
all 35891
= 1587 0
ind 49
mp 35893 35894 21377
* 0 6
= 35896 1
+ 48 0
+ 1344 0
= 35899 1
add0 48
law 35901
subst 35900 48 0 3354 35902
mulS 0 1
law 35904
subst 35897 35898 0 35903 35905
intro 35906
gen 35907
mp 35892 35895 35908
mp 50 35888 35909
intro 35910
= 128 25
imp 35912 17518
= 143 8
imp 35914 22846
all 35915
spec 40 17 3354
spec 35916 5 35917
spec 35913 1 35918
spec 14 5 6417
subst 9928 13 8 35920 3354
subst 24116 42 8 35921 23561
mp 36 35919 35922
intro 35923
gen 35924
gen 35925
gen 35926
mp 47 35911 35927
intro 35928
+ 17 208
= 35930 15058
imp 35931 37
imp 38 35932
all 35933
= 4526 6422
imp 35935 119
ind 38
subst 35494 6422 1 6427 3354
subst 1193 4526 1 35938 4535
intro 35939
mp 35936 35937 35940
= 34833 9
inj 25 8
law 35943
+ 127 6
= 35945 1
subst 35946 15058 9 34619 3354
= 1 35945
addS 17 1
law 35949
refl 35930
law 35951
subst 35948 35930 34833 35950 35952
subst 34836 35930 9 35947 35953
mp 35942 35944 35954
mp 36 3354 35955
intro 35956
intro 35957
gen 35958
mp 35934 35941 35959
gen 35960
gen 35961
mp 41 35929 35962
intro 35963
+ 127 18
= 35965 1
+ 1269 5
= 35967 1
= 1286 30465
spec 21908 17 21909
spec 35969 1 35970
= 35967 13
refl 19
law 35973
subst 35972 18 10138 23967 35974
subst 35968 14228 31 35971 35975
= 1 35967
+ 1269 1
= 35978 30464
spec 4937 5 4938
spec 35979 1 35980
subst 35977 19 20 35981 35974
subst 35966 19 31 35976 35982
gen 35983
gen 35984
gen 35985
mp 35 35964 35986
intro 35987
+ 17 13
+ 150 17
= 1 35990
spec 4937 1 4938
spec 21907 5 35992
refl 26
law 35994
subst 35991 26 35989 35993 35995
= 35965 128
refl 20
law 35998
subst 35997 8 13 12277 35999
subst 35966 35989 26 35996 36000
subst 35968 20 26 36001 35981
gen 36002
gen 36003
gen 36004
mp 30 35988 36005
intro 36006
+ 18 208
+ 17 15058
= 36008 36009
imp 21 36010
all 36011
+ 8 0
+ 5 6422
= 36013 36014
ind 21
+ 18 0
= 36017 1
refl 6422
law 36019
subst 4527 6422 1 6427 36020
subst 14879 1 6422 36021 11989
add0 8
law 36023
subst 36018 8 36014 36022 36024
mp 36015 36016 36025
+ 1269 6
= 36027 1
s 19
s 35967
= 36030 1
s 20
s 35965
= 36033 1
+ 17 9
+ 127 15046
= 36036 128
refl 36035
law 36038
subst 36037 9 15058 34620 36039
= 1 36036
addS 17 8
law 36042
subst 36041 36035 36032 36043 36039
subst 36034 36035 36009 36040 36044
= 36030 208
refl 36029
law 36047
subst 36046 19 20 3354 36048
subst 36031 36032 36009 36045 36049
addS 18 1
law 36051
subst 36028 36029 36009 36050 36052
intro 36053
gen 36054
mp 36012 36026 36055
gen 36056
gen 36057
mp 24 36007 36058
intro 36059
= 15058 14205
imp 14 36061
all 36062
= 6422 2
ind 14
= 1 25324
refl 2
law 36067
subst 36066 2 1 11986 36068
subst 19331 1 2 36069 6427
mp 36064 36065 36070
spec 11 1 3354
spec 10 5 36072
subst 14207 14205 14149 36073 14213
subst 15068 8 13 3354 15070
subst 15057 14149 14205 36074 36075
subst 15061 9 14205 36076 34619
intro 36077
gen 36078
mp 36063 36071 36079
gen 36080
mp 16 36060 36081
intro 36082
+ 6 208
s 15058
= 36084 36085
imp 10 36086
all 36087
+ 208 0
= 36089 6423
ind 10
+ 6 0
= 36092 1
subst 34760 1 6422 36021 5188
add0 208
law 36095
subst 36093 208 6423 36094 36096
mp 36090 36091 36097
+ 183 6
= 36099 1
s 7
s 32127
= 36102 1
s 9
s 15046
= 36105 208
refl 36104
law 36107
subst 36106 9 15058 34620 36108
= 36102 208
refl 36101
law 36111
subst 36110 7 9 3354 36112
subst 36103 36104 36085 36109 36113
addS 6 1
law 36115
subst 36100 36101 36085 36114 36116
intro 36117
gen 36118
mp 36088 36098 36119
gen 36120
mp 12 36083 36121
intro 36122
+ 0 208
= 36124 208
imp 3 36125
all 36126
= 6002 0
ind 3
mp 36128 36129 6007
+ 0 6
= 36131 1
s 2
s 25324
= 36134 208
refl 36133
law 36136
subst 36135 2 1 3354 36137
addS 0 1
law 36139
subst 36132 36133 208 36138 36140
intro 36141
gen 36142
mp 36127 36130 36143
mp 4 36123 36144"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 15
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 3
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 6
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 11
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 7
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 7
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 5
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 6
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 7
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 3
theorem result26 : part26.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part26.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 10 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 10 result13
    (link Peanis.Theory.pa target part13.rest 15 result14
    (link Peanis.Theory.pa target part14.rest 3 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 6 result18
    (link Peanis.Theory.pa target part18.rest 11 result19
    (link Peanis.Theory.pa target part19.rest 7 result20
    (link Peanis.Theory.pa target part20.rest 7 result21
    (link Peanis.Theory.pa target part21.rest 5 result22
    (link Peanis.Theory.pa target part22.rest 6 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 7 result25
    (link Peanis.Theory.pa target part25.rest 3 result26 bodyOk)))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = (Nat.succ 0)) → False)) → False))) → ((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, ((n1 + n2) = (Nat.succ 0))))) → (∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0))))))) :=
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
