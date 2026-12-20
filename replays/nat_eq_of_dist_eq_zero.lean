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
  peanis_table% "v n2
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
+ 3 1
= 7 0
imp 6 8
z
= 1 10
imp 9 11
all 12
= 3 1
imp 13 14
all 15
all 16"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
imp 85 77
= 8 17
imp 105 77
all 106
imp 107 77
imp 104 108
all 109
all 110
imp 83 105
imp 112 77
all 113
imp 114 77
all 115
all 116
+ 5 0
= 118 1
imp 119 77
+ 1 0
= 121 5
imp 120 122
= 5 1
imp 123 124
imp 124 123
imp 126 77
imp 125 127
imp 128 77
all 129
all 130
v n3
+ 132 1
= 133 5
imp 134 77
= 8 132
imp 135 136
imp 137 77
all 138
imp 139 77
hyp
spec 116 5 141
spec 140 1 142
= 17 5
+ 17 0
= 145 5
imp 146 77
= 118 17
imp 147 148
imp 149 144
imp 144 149
imp 151 77
imp 150 152
+ 132 0
= 154 1
imp 155 77
= 121 132
imp 156 157
= 132 1
imp 158 159
imp 159 158
imp 161 77
imp 160 162
imp 163 77
spec 130 17 141
spec 164 5 165
mp 150 141 141
intro 167
intro 168
mp 153 166 169
intro 170
dne 171
= 133 17
imp 173 77
= 25 132
imp 174 175
imp 176 95
spec 177 1 141
mp 112 178 141
subst 176 1 0 179 141
mp 149 172 180
mp 144 141 181
intro 182
gen 183
mp 114 143 184
intro 185
dne 186
intro 187
gen 188
gen 189
intro 190
= 17 1
add0 1
law 193
= 1 118
mp 120 141 141
refl 121
law 197
subst 195 121 5 196 198
subst 192 121 1 194 199
mp 124 141 200
intro 201
= 1 145
add0 5
law 204
refl 118
law 206
subst 203 118 5 205 207
subst 192 118 1 141 208
mp 124 141 209
intro 210
mp 120 202 211
intro 212
dne 213
intro 214
mp 125 141 215
= 1 17
refl 5
law 218
subst 217 5 1 141 219
subst 119 1 5 220 194
intro 221
intro 222
mp 126 216 223
intro 224
gen 225
gen 226
mp 131 191 227
intro 228
all 135
imp 230 77
imp 231 77
imp 136 77
all 233
imp 234 77
imp 232 235
spec 110 5 141
spec 236 1 237
mp 104 238 141
imp 176 77
all 240
imp 241 77
spec 240 1 141
intro 141
mp 112 243 244
intro 245
mp 242 141 246
intro 247
gen 248
mp 107 239 249
intro 250
dne 251
mp 115 141 252
intro 253
mp 82 141 141
intro 255
dne 256
intro 257
mp 112 243 258
intro 259
mp 242 141 260
intro 261
gen 262
mp 84 141 263
intro 264
dne 265
mp 115 141 266
intro 267
mp 104 254 268
intro 269
dne 270
gen 271
gen 272
mp 117 229 273
intro 274
= 87 5
imp 276 77
all 277
imp 278 77
imp 279 77
= 8 86
imp 281 77
all 282
imp 283 77
imp 280 284
all 285
imp 110 286
all 287
imp 80 77
= 8 0
imp 290 77
all 291
imp 292 77
imp 289 293
all 294
ind 110
spec 80 1 141
mp 80 141 297
intro 298
dne 299
intro 300
gen 301
mp 295 296 302
spec 102 1 141
mp 96 304 141
s 132
= 25 306
imp 307 77
all 308
imp 309 77
v n4
s 311
= 8 312
imp 313 77
all 314
imp 315 77
subst 217 5 97 141 219
spec 93 1 141
spec 92 17 318
+ 311 1
= 320 5
imp 321 77
all 322
imp 323 77
imp 324 77
= 8 311
imp 326 77
all 327
imp 328 77
imp 325 329
spec 330 1 141
+ 306 1
= 332 17
imp 333 77
all 334
imp 335 77
+ 312 1
= 337 5
imp 338 77
all 339
imp 340 77
= 337 6
imp 342 77
all 343
imp 344 77
imp 324 345
spec 93 17 141
spec 346 1 347
mp 231 348 141
subst 341 97 5 317 349
mp 336 141 350
intro 351
mp 232 331 352
mp 235 319 353
subst 316 97 5 317 354
mp 310 141 355
intro 356
gen 357
mp 100 305 358
intro 359
dne 360
mp 284 141 361
intro 362
= 8 306
imp 364 77
all 365
imp 366 77
= 1 5
refl 1
law 369
subst 368 1 0 141 370
spec 80 6 141
subst 367 0 1 371 372
mp 284 141 373
intro 374
mp 96 363 375
intro 376
dne 377
intro 378
gen 379
intro 380
gen 381
mp 288 303 382
mp 111 275 383
intro 384
= 97 0
imp 386 77
= 6 97
imp 388 77
all 389
imp 390 77
imp 387 391
imp 102 392
all 393
= 0 0
imp 395 77
= 0 97
imp 397 77
all 398
imp 399 77
imp 396 400
ind 102
refl 0
law 403
mp 395 141 404
intro 405
dne 406
intro 407
mp 401 402 408
= 97 97
spec 389 1 141
refl 97
law 412
mp 410 411 413
intro 414
intro 415
intro 416
gen 417
mp 394 409 418
mp 103 385 419
intro 420
= 332 86
imp 422 77
all 423
imp 424 77
spec 423 1 141
+ 306 5
= 427 97
+ 132 5
= 1 429
refl 25
law 431
subst 430 25 5 141 432
subst 217 5 25 433 219
= 427 1
+ 1 17
+ 39 436
s 25
s 429
= 1 439
= 439 1
+ 436 39
+ 5 132
+ 443 39
= 444 1
+ 39 17
+ 1 446
+ 39 1
+ 5 448
+ 39 8
= 449 450
spec 34 1 141
spec 33 39 452
spec 451 17 453
+ 17 39
+ 1 455
+ 132 39
+ 5 457
= 458 8
+ 1 132
= 133 460
spec 15 17 141
spec 461 39 462
refl 456
law 464
subst 459 455 446 463 465
+ 443 1
+ 5 133
= 467 468
spec 23 1 141
spec 22 17 470
spec 469 39 471
subst 445 456 447 466 472
subst 445 447 437 454 473
s 436
= 1 444
+ 436 0
s 477
+ 443 0
s 479
= 480 97
add0 436
law 482
refl 478
law 484
subst 481 477 436 483 485
addS 436 0
law 487
subst 445 478 475 486 488
refl 442
law 490
subst 476 442 475 489 491
= 439 97
spec 461 1 462
refl 438
law 495
subst 493 25 436 494 496
subst 441 475 442 492 497
subst 441 442 437 474 498
subst 440 438 437 499 496
+ 446 1
+ 39 132
+ 502 5
= 503 1
+ 39 25
+ 39 429
= 506 448
refl 505
law 508
subst 507 25 436 494 509
+ 502 1
+ 39 133
= 511 512
+ 39 5
+ 514 1
= 515 450
all 516
spec 23 39 141
spec 517 17 518
spec 513 1 519
subst 504 505 437 510 520
= 427 13
= 306 1
= 1 457
= 457 1
s 145
s 154
= 527 97
add0 17
law 529
refl 526
law 531
subst 528 145 17 530 532
addS 17 0
law 534
subst 525 526 86 533 535
refl 455
law 537
subst 524 455 86 536 538
subst 523 455 446 463 539
refl 87
law 541
subst 522 86 446 540 542
subst 435 501 437 521 543
subst 435 437 438 500 544
subst 428 25 5 434 545
mp 88 426 546
intro 547
mp 425 141 548
intro 549
gen 550
mp 84 141 551
intro 552
dne 553
intro 554
gen 555
gen 556
mp 94 421 557
intro 558
spec 78 1 141
spec 3 1 141
mp 3 560 561
intro 562
gen 563
mp 81 559 564
intro 565
* 57 97
* 5 97
* 17 568
= 567 569
imp 72 570
all 571
* 47 0
* 1 0
* 5 574
= 573 575
ind 72
* 57 0
= 578 1
= 0 1
* 5 0
* 17 0
= 582 58
= 1 581
mul0 1
law 585
refl 574
law 587
subst 584 574 0 586 588
refl 581
law 590
subst 583 0 574 589 591
= 1 582
mul0 5
law 594
subst 593 581 0 595 591
subst 580 581 575 592 596
mul0 47
law 598
subst 579 0 575 597 599
mp 576 577 600
* 132 17
* 602 6
= 603 1
+ 70 57
* 602 5
+ 606 602
= 607 1
+ 71 57
* 132 57
+ 610 602
= 611 1
+ 47 5
* 17 613
+ 57 17
* 132 615
* 132 1
= 616 617
* 17 6
= 1 619
mulS 5 1
law 621
refl 568
law 623
subst 620 568 613 622 624
refl 614
law 626
subst 618 613 568 625 627
= 1 616
+ 57 1
* 132 630
+ 610 617
= 631 632
* 311 8
* 311 5
* 311 1
+ 635 636
= 634 637
all 638
spec 62 17 141
spec 639 47 640
spec 633 5 641
subst 629 614 609 642 627
subst 612 614 569 628 643
+ 1 602
= 607 645
refl 605
law 647
subst 646 70 71 141 648
subst 608 609 569 644 649
mulS 57 1
law 651
subst 604 605 569 650 652
intro 653
gen 654
mp 572 601 655
gen 656
gen 657
mp 75 566 658
intro 659
+ 132 17
* 661 5
= 662 1
* 1 18
* 5 661
= 665 1
* 1 17
+ 667 52
* 5 132
* 5 17
+ 669 670
= 671 1
+ 58 52
* 132 5
+ 674 670
+ 674 1
= 675 676
spec 54 1 141
spec 53 5 678
refl 673
law 680
subst 677 52 47 679 681
+ 1 670
= 671 683
spec 53 17 678
refl 668
law 686
subst 684 667 58 685 687
subst 672 673 65 682 688
* 5 133
+ 669 47
= 690 691
spec 62 1 141
spec 61 17 693
spec 692 5 694
subst 666 668 65 689 695
* 661 1
* 1 661
= 697 698
spec 54 18 141
spec 699 1 700
subst 663 664 65 696 701
gen 702
gen 703
gen 704
mp 69 660 705
intro 706
+ 5 97
* 17 708
* 17 97
+ 57 710
= 709 711
imp 60 712
all 713
* 5 121
+ 47 581
= 715 716
ind 60
* 17 118
= 719 1
= 57 1
+ 47 0
+ 57 0
= 723 630
refl 722
law 725
subst 724 0 581 596 726
= 1 723
add0 47
law 729
subst 728 722 47 730 726
subst 721 722 716 727 731
= 719 58
refl 715
law 734
subst 733 121 1 194 735
subst 720 47 716 732 736
mp 717 718 737
+ 17 6
* 132 739
= 740 1
* 17 9
s 18
* 132 743
= 744 1
+ 56 17
* 132 18
+ 747 132
= 748 1
+ 59 17
+ 602 674
+ 751 132
= 752 1
+ 58 17
+ 57 754
+ 674 132
+ 602 756
+ 602 1
= 757 758
* 132 6
= 1 760
mulS 17 1
law 762
refl 710
law 764
subst 761 710 754 763 765
refl 755
law 767
subst 759 754 710 766 768
+ 751 1
+ 602 676
= 770 771
* 311 132
+ 773 5
+ 774 1
+ 773 8
= 775 776
all 777
spec 23 57 141
spec 778 58 779
spec 772 17 780
subst 753 755 711 769 781
= 748 460
refl 746
law 784
subst 783 56 59 141 785
subst 749 750 711 782 786
mulS 17 8
law 788
subst 745 746 711 787 789
= 740 617
addS 5 1
law 792
refl 709
law 794
subst 791 708 9 793 795
subst 741 742 711 790 796
intro 797
gen 798
mp 714 738 799
gen 800
gen 801
mp 63 707 802
intro 803
* 97 5
= 568 805
imp 53 806
all 807
= 574 36
ind 53
= 581 1
* 0 5
= 1 812
spec 37 1 141
refl 36
law 815
subst 813 36 0 814 816
subst 811 0 36 817 586
mp 809 810 818
= 619 1
= 615 1
+ 52 5
* 6 17
= 1 823
spec 50 1 141
spec 49 5 825
refl 805
law 827
subst 824 805 822 826 828
= 615 436
refl 613
law 831
subst 830 47 52 141 832
subst 821 822 805 829 833
subst 820 613 805 834 622
intro 835
gen 836
mp 808 819 837
gen 838
mp 55 804 839
intro 840
* 6 97
+ 568 97
= 842 843
imp 49 844
all 845
* 97 0
+ 574 0
= 847 848
ind 49
* 6 0
= 851 1
+ 581 0
= 1 853
add0 574
law 855
refl 848
law 857
subst 854 848 574 856 858
subst 580 574 848 859 589
mul0 97
law 861
subst 852 0 848 860 862
mp 849 850 863
* 86 6
= 865 1
+ 46 6
* 86 5
+ 868 86
= 869 1
+ 48 6
+ 57 5
+ 872 86
= 873 1
+ 48 5
s 875
+ 872 17
s 877
= 878 1
+ 613 1
s 880
+ 615 5
s 882
= 883 1
+ 613 97
+ 615 6
+ 1 6
= 886 887
refl 885
law 889
subst 888 613 568 625 890
= 1 886
addS 613 1
law 893
subst 892 885 881 894 890
subst 884 885 843 891 895
= 878 97
+ 872 1
+ 630 5
= 898 899
+ 602 5
+ 901 1
+ 758 5
= 902 903
all 904
spec 29 47 141
spec 905 1 906
spec 900 5 907
refl 876
law 909
subst 897 875 880 908 910
subst 879 881 843 896 911
addS 48 5
law 913
subst 874 876 843 912 914
+ 1 86
= 869 916
refl 867
law 918
subst 917 46 48 141 919
subst 870 871 843 915 920
mulS 6 1
law 922
subst 866 867 843 921 923
intro 924
gen 925
mp 846 864 926
gen 927
mp 51 841 928
intro 929
* 39 97
= 931 97
imp 44 932
all 933
* 39 0
= 935 0
ind 44
mul0 39
law 938
mp 936 937 939
* 39 6
= 941 1
+ 43 39
* 39 5
+ 944 39
= 945 1
+ 43 0
s 947
+ 944 0
s 949
= 950 1
s 43
s 944
= 953 97
refl 952
law 955
subst 954 43 1 141 956
= 950 97
add0 43
law 959
refl 948
law 961
subst 958 947 43 960 962
subst 951 952 97 957 963
addS 43 0
law 965
subst 946 948 97 964 966
mulS 39 1
law 968
subst 942 943 97 967 969
intro 970
gen 971
mp 934 940 972
mp 45 930 973
intro 974
* 5 39
= 976 1
+ 574 1
+ 581 5
= 979 1
= 979 13
refl 978
law 982
subst 981 574 0 586 983
subst 980 2 1 561 984
mulS 1 0
law 986
subst 977 978 1 985 987
gen 988
mp 42 975 989
intro 990
* 0 97
= 992 0
imp 37 993
all 994
* 0 0
= 996 0
ind 37
mul0 0
law 999
mp 997 998 1000
* 0 6
= 1002 1
+ 36 0
+ 812 0
= 1005 1
add0 36
law 1007
subst 1006 36 0 141 1008
mulS 0 1
law 1010
subst 1003 1004 0 1009 1011
intro 1012
gen 1013
mp 995 1001 1014
mp 38 991 1015
intro 1016
+ 132 18
= 1018 1
+ 661 5
= 1020 1
+ 5 17
+ 1022 1
+ 17 132
+ 1024 1
+ 17 133
= 1025 1026
+ 429 1
+ 132 8
= 1028 1029
all 1030
spec 23 5 141
spec 1031 17 1032
spec 1027 1 1033
= 1020 13
spec 461 5 462
refl 19
law 1037
subst 1035 18 1022 1036 1038
subst 1021 1023 31 1034 1039
= 1 1020
+ 661 1
+ 132 25
= 1042 1043
+ 311 5
+ 1045 1
+ 311 8
= 1046 1047
all 1048
spec 23 17 141
spec 1049 5 1050
spec 1044 1 1051
subst 1041 19 20 1052 1038
subst 1019 19 31 1040 1053
gen 1054
gen 1055
gen 1056
mp 35 1017 1057
intro 1058
+ 17 13
+ 429 17
= 1 1061
spec 1049 1 1050
spec 1030 5 1063
refl 26
law 1065
subst 1062 26 1060 1064 1066
= 1018 133
= 25 436
spec 15 5 141
spec 1069 1 1070
refl 20
law 1072
subst 1068 8 13 1071 1073
subst 1019 1060 26 1067 1074
subst 1021 20 26 1075 1052
gen 1076
gen 1077
gen 1078
mp 30 1059 1079
intro 1080
+ 18 97
+ 17 708
= 1082 1083
imp 21 1084
all 1085
+ 8 0
+ 5 121
= 1087 1088
ind 21
+ 18 0
= 1091 1
= 18 25
subst 195 121 1 194 198
refl 8
law 1095
subst 1093 1 121 1094 1096
add0 8
law 1098
subst 1092 8 1088 1097 1099
mp 1089 1090 1100
+ 661 6
= 1102 1
s 19
s 1020
= 1105 1
s 20
s 1018
= 1108 1
+ 17 9
+ 132 743
= 1111 133
= 1 739
refl 708
law 1114
subst 1113 708 9 793 1115
refl 1110
law 1117
subst 1112 9 708 1116 1118
= 1 1111
addS 17 8
law 1121
subst 1120 1110 1107 1122 1118
subst 1109 1110 1083 1119 1123
= 1105 97
refl 1104
law 1126
subst 1125 19 20 141 1127
subst 1106 1107 1083 1124 1128
addS 18 1
law 1130
subst 1103 1104 1083 1129 1131
intro 1132
gen 1133
mp 1086 1101 1134
gen 1135
gen 1136
mp 24 1081 1137
intro 1138
+ 97 5
= 708 1140
imp 14 1141
all 1142
= 121 2
ind 14
+ 0 5
= 1 1146
refl 2
law 1148
subst 1147 2 1 561 1149
subst 119 1 2 1150 194
mp 1144 1145 1151
= 739 1
= 743 1
s 13
+ 6 17
= 1 1156
spec 11 1 141
spec 10 5 1158
refl 1140
law 1160
subst 1157 1140 1155 1159 1161
= 743 97
refl 9
law 1164
subst 1163 8 13 141 1165
subst 1154 1155 1140 1162 1166
subst 1153 9 1140 1167 793
intro 1168
gen 1169
mp 1143 1152 1170
gen 1171
mp 16 1139 1172
intro 1173
+ 6 97
s 708
= 1175 1176
imp 10 1177
all 1178
+ 97 0
s 121
= 1180 1181
ind 10
+ 6 0
= 1184 1
subst 388 1 121 1094 413
add0 97
law 1187
subst 1185 97 1181 1186 1188
mp 1182 1183 1189
+ 86 6
= 1191 1
s 7
+ 86 5
s 1194
= 1195 1
s 9
s 743
= 1198 97
refl 1197
law 1200
subst 1199 9 708 1116 1201
= 1195 97
refl 1193
law 1204
subst 1203 7 9 141 1205
subst 1196 1197 1176 1202 1206
addS 6 1
law 1208
subst 1192 1193 1176 1207 1209
intro 1210
gen 1211
mp 1179 1190 1212
gen 1213
mp 12 1174 1214
intro 1215
+ 0 97
= 1217 97
imp 3 1218
all 1219
+ 0 0
= 1221 0
ind 3
add0 0
law 1224
mp 1222 1223 1225
+ 0 6
= 1227 1
s 2
s 1146
= 1230 97
refl 1229
law 1232
subst 1231 2 1 141 1233
addS 0 1
law 1235
subst 1228 1229 97 1234 1236
intro 1237
gen 1238
mp 1220 1226 1239
mp 4 1216 1240"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (n2 = 0))) → (n0 = n1)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((n0 + n2) = n1) → False) → ((n1 + n2) = n0)) → (n2 = 0))) → (n0 = n1)))) :=
  exportedNegative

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
