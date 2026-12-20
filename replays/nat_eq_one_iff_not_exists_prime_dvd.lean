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
  peanis_table% "v n0
z
s 1
= 0 2
s 2
+ 4 0
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
* 6 0
v n2
= 12 13
imp 14 8
all 15
imp 16 8
imp 3 8
= 0 6
imp 18 19
imp 17 20
all 21
imp 22 8
imp 11 23
imp 24 8
imp 17 8
imp 25 26
all 27
imp 3 28
imp 28 3
imp 30 8
imp 29 31
imp 32 8
all 33"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
= 25 69
imp 236 89
all 237
imp 238 89
imp 235 239
all 240
all 241
= 70 5
imp 243 89
all 244
imp 245 89
imp 207 123
imp 246 247
all 248
all 249
= 48 5
imp 251 89
all 252
imp 253 89
imp 254 206
all 255
= 59 17
imp 257 89
all 258
imp 259 89
imp 260 119
imp 246 261
all 262
all 263
= 59 51
imp 265 89
all 266
imp 267 89
= 1 51
imp 268 269
all 270
s 51
+ 272 1
= 273 5
imp 274 89
all 275
imp 276 89
imp 269 89
= 1 5
imp 278 279
imp 260 280
all 281
imp 282 89
imp 277 283
imp 284 89
imp 268 89
imp 285 286
all 287
imp 188 123
all 289
all 290
imp 285 89
imp 279 89
imp 293 89
imp 278 294
imp 295 89
imp 296 89
imp 260 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 292 302
imp 277 303
all 304
= 5 0
imp 306 89
imp 207 307
imp 246 308
all 309
all 310
= 7 17
imp 312 89
all 313
imp 314 89
imp 315 89
imp 277 316
imp 317 89
imp 318 89
imp 260 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 292 324
imp 277 325
all 326
* 127 1
= 328 17
imp 329 89
all 330
imp 331 89
= 328 5
imp 333 89
all 334
imp 335 89
imp 246 336
imp 332 337
all 338
all 339
all 340
* 0 0
+ 342 1
= 343 0
imp 344 89
all 345
imp 346 89
* 51 51
= 231 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 215 315
all 356
all 357
imp 201 89
imp 359 219
all 360
all 361
* 5 5
s 363
+ 364 1
* 6 6
= 365 366
imp 367 89
all 368
imp 369 89
all 370
+ 363 1
= 372 363
imp 373 89
all 374
imp 375 89
imp 370 89
imp 376 377
imp 378 89
all 379
= 372 17
imp 381 89
all 382
imp 383 89
= 184 366
imp 385 89
all 386
imp 387 89
imp 388 89
imp 384 389
imp 390 89
s 127
= 372 392
imp 393 89
all 394
imp 395 89
s 392
+ 397 1
= 398 366
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 391 408
all 409
all 410
imp 391 89
all 412
imp 413 89
all 414
= 5 51
imp 416 89
imp 202 292
imp 417 418
imp 246 419
all 420
all 421
= 273 17
imp 423 89
all 424
imp 425 89
imp 201 292
imp 426 427
imp 246 428
all 429
all 430
s 142
+ 432 1
= 433 127
imp 434 89
all 435
imp 436 89
= 231 17
imp 438 89
all 439
imp 440 89
s 161
+ 442 1
= 443 163
imp 444 89
all 445
imp 446 89
imp 123 447
imp 441 448
imp 437 449
all 450
all 451
all 452
all 453
= 7 363
imp 455 89
all 456
imp 457 89
imp 277 458
all 459
imp 391 315
imp 426 461
all 462
all 463
all 461
imp 277 465
all 466
* 17 17
+ 468 1
= 469 127
imp 470 89
all 471
imp 472 89
= 372 127
imp 474 89
all 475
imp 476 89
+ 392 1
= 478 366
imp 479 89
all 480
imp 481 89
imp 482 89
imp 477 483
imp 484 89
imp 485 123
imp 473 486
all 487
all 488
all 489
all 486
imp 260 89
imp 491 492
imp 277 493
all 494
imp 495 89
imp 277 496
imp 497 89
imp 285 498
imp 498 285
imp 500 89
imp 499 501
imp 502 89
all 503
= 59 127
imp 505 89
all 506
imp 507 89
imp 508 89
imp 219 509
imp 277 510
all 511
= 1 17
imp 278 513
imp 508 514
all 515
imp 516 89
imp 426 517
imp 518 89
imp 512 519
imp 388 520
imp 426 521
all 522
all 523
= 273 272
imp 525 89
all 526
imp 527 89
= 59 272
imp 529 89
all 530
imp 531 89
= 1 272
imp 278 533
imp 532 534
all 535
imp 536 89
imp 528 537
imp 538 89
imp 285 492
imp 540 89
imp 541 89
all 542
imp 543 89
imp 278 544
all 545
all 540
imp 547 269
imp 269 547
hyp
spec 287 1 550
mp 285 551 550
subst 246 5 51 550 550
mp 268 552 553
intro 554
intro 555
gen 556
intro 557
mp 549 550 558
spec 545 1 550
mp 278 560 550
imp 285 509
spec 562 1 550
mp 285 563 550
mp 260 564 550
intro 565
mp 260 550 550
intro 567
intro 568
mp 540 550 569
intro 570
dne 571
mp 260 566 572
intro 573
mp 285 550 550
intro 575
intro 576
mp 540 550 577
intro 578
dne 579
mp 285 574 580
intro 581
mp 541 582 550
mp 89 550 583
intro 584
gen 585
mp 543 561 586
intro 587
dne 588
intro 589
dne 590
intro 591
mp 548 559 592
intro 593
gen 594
intro 595
imp 315 545
all 597
all 598
= 7 6
imp 600 89
all 601
imp 602 89
= 7 183
imp 604 89
all 605
imp 606 89
imp 607 545
spec 598 208 550
spec 608 1 609
spec 107 208 550
mp 603 610 611
gen 612
intro 613
all 608
imp 598 615
all 616
= 7 0
imp 618 89
all 619
imp 620 89
imp 621 545
all 622
ind 598
spec 196 1 550
= 184 0
imp 626 89
all 627
imp 628 89
imp 112 201
imp 629 630
= 478 17
imp 632 89
all 633
imp 634 89
= 478 5
imp 636 89
all 637
imp 638 89
imp 123 639
imp 635 640
all 641
spec 140 208 550
spec 642 0 643
spec 631 1 644
mp 621 645 550
spec 112 1 550
mp 112 646 647
mp 195 625 648
intro 649
dne 650
intro 651
gen 652
mp 623 624 653
spec 326 1 550
= 51 1
imp 656 89
imp 657 277
imp 235 658
spec 225 51 550
spec 659 1 660
= 0 1
imp 662 89
imp 663 235
imp 112 664
spec 225 0 550
spec 665 1 666
mp 112 667 647
refl 0
law 669
subst 206 0 1 550 670
mp 206 550 671
intro 672
mp 663 668 673
mp 235 661 674
refl 51
law 676
subst 269 51 1 550 677
mp 269 550 678
intro 679
mp 657 675 680
mp 277 655 681
mp 292 682 550
imp 562 89
imp 684 89
all 685
imp 686 89
= 7 127
imp 688 89
all 689
imp 690 89
imp 691 545
spec 692 1 550
mp 315 693 550
imp 277 657
spec 204 51 550
spec 695 1 696
mp 277 697 550
refl 1
law 699
subst 279 1 51 550 700
mp 656 698 701
intro 702
mp 278 694 703
= 59 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 285 709
imp 710 89
imp 711 89
all 712
imp 713 89
spec 712 1 550
= 70 127
imp 716 89
all 717
imp 718 89
imp 336 246
imp 719 720
spec 340 1 550
spec 339 5 722
spec 721 17 723
mp 260 724 550
mp 719 725 550
mp 508 575 726
intro 727
mp 684 715 728
intro 729
intro 730
mp 260 731 572
intro 732
mp 285 733 580
intro 734
mp 541 735 550
mp 714 550 736
intro 737
gen 738
mp 543 704 739
intro 740
dne 741
intro 742
mp 315 550 550
intro 744
intro 745
mp 317 550 746
intro 747
dne 748
mp 315 743 749
intro 750
mp 277 550 550
intro 752
intro 753
mp 317 550 754
intro 755
dne 756
mp 277 751 757
intro 758
mp 318 550 550
intro 760
intro 761
mp 320 550 762
intro 763
dne 764
mp 318 759 765
intro 766
mp 320 550 569
intro 768
dne 769
mp 260 767 770
intro 771
mp 321 772 550
mp 687 550 773
intro 774
gen 775
mp 323 683 776
intro 777
dne 778
mp 544 550 779
intro 780
imp 92 89
imp 285 782
imp 783 89
spec 542 1 550
spec 92 1 550
mp 92 575 786
intro 787
mp 784 785 788
intro 789
mp 544 550 790
intro 791
mp 292 781 792
intro 793
dne 794
mp 544 550 795
intro 796
* 272 1
= 798 5
imp 799 89
all 800
imp 801 89
imp 802 89
imp 539 803
imp 804 89
spec 542 272 550
mp 539 550 550
subst 279 1 0 550 700
spec 102 272 550
subst 802 0 1 808 809
mp 802 807 810
intro 811
mp 805 806 812
intro 813
mp 544 550 814
intro 815
mp 207 797 816
intro 817
dne 818
intro 819
intro 820
= 7 142
imp 822 89
all 823
imp 824 89
imp 825 545
spec 826 1 550
= 25 127
imp 828 89
all 829
imp 830 89
= 184 127
imp 832 89
all 833
imp 834 89
imp 136 201
imp 835 836
spec 642 5 643
spec 837 17 838
mp 315 839 550
= 184 392
imp 841 89
all 842
imp 843 89
= 478 6
imp 845 89
all 846
imp 847 89
imp 848 136
spec 290 5 550
spec 849 17 850
mp 844 851 550
mp 831 840 852
mp 691 827 853
intro 854
gen 855
mp 598 821 856
intro 857
gen 858
intro 859
gen 860
mp 617 654 861
mp 599 614 862
mp 546 596 863
intro 864
= 8 51
imp 866 89
all 867
imp 868 89
imp 532 89
imp 869 870
imp 277 871
all 872
s 272
+ 874 1
* 272 272
= 875 876
imp 877 89
all 878
imp 879 89
= 875 366
imp 881 89
all 882
imp 883 89
imp 219 870
imp 277 885
all 886
imp 887 539
imp 884 888
imp 528 889
spec 523 272 550
spec 890 51 891
+ 272 0
= 893 272
spec 526 0 550
= 893 1
+ 51 51
= 1 897
= 897 1
+ 51 0
s 900
= 901 208
add0 51
law 903
refl 901
law 905
subst 902 900 51 904 906
addS 51 0
law 908
subst 899 901 272 907 909
refl 897
law 911
subst 898 897 272 910 912
refl 272
law 914
subst 533 272 897 913 915
+ 897 0
add0 897
law 918
+ 1 0
= 893 920
refl 893
law 922
subst 921 272 897 913 923
subst 896 917 897 919 924
subst 896 897 272 916 925
mp 894 895 926
intro 927
mp 528 892 928
+ 874 51
= 930 876
spec 878 51 550
= 930 1
+ 51 897
+ 51 934
= 1 876
= 876 1
* 897 897
= 938 1
+ 897 897
+ 897 1
+ 51 231
= 941 942
+ 51 5
+ 944 1
+ 51 8
= 945 946
all 947
spec 23 51 550
spec 948 51 949
spec 943 897 950
* 51 897
+ 952 952
= 953 1
+ 897 952
= 955 941
= 952 1
+ 348 348
= 958 1
+ 51 348
= 960 231
spec 56 51 550
refl 960
law 963
subst 961 348 51 962 964
+ 1 348
= 958 966
refl 958
law 968
subst 967 348 51 962 969
subst 959 960 897 965 970
* 51 231
+ 348 55
= 972 973
* 51 8
* 51 5
+ 976 55
= 975 977
all 978
spec 74 51 550
spec 979 51 980
spec 974 51 981
subst 957 958 897 971 982
refl 955
law 984
subst 956 952 897 983 985
+ 1 952
= 953 987
refl 953
law 989
subst 988 952 897 983 990
subst 954 955 940 986 991
* 897 1
+ 55 55
= 993 994
* 944 1
+ 55 59
= 996 997
all 998
spec 80 51 550
spec 999 51 1000
spec 995 897 1001
subst 939 953 940 992 1002
subst 939 940 935 951 1003
* 897 272
= 1005 993
refl 1005
law 1007
subst 1006 272 897 913 1008
* 1 272
= 876 1010
refl 876
law 1012
subst 1011 272 897 913 1013
subst 937 1005 938 1009 1014
subst 937 938 935 1004 1015
subst 936 876 935 1016 1013
+ 934 51
= 1018 1
+ 897 51
+ 51 1020
= 1021 231
spec 943 51 950
refl 1021
law 1024
subst 1022 1020 934 1023 1025
+ 934 1
+ 51 941
= 1027 1028
spec 948 897 949
spec 1029 51 1030
subst 1019 1021 935 1026 1031
+ 1 51
= 930 1033
= 874 1
s 897
= 1 1020
= 1020 1
s 917
= 1039 208
refl 1039
law 1041
subst 1040 917 897 919 1042
addS 897 0
law 1044
subst 1038 1039 1036 1043 1045
refl 1020
law 1047
subst 1037 1020 1036 1046 1048
= 874 208
refl 874
law 1051
subst 1050 272 897 913 1052
subst 1035 1036 1020 1049 1053
subst 1035 1020 934 1023 1054
refl 930
law 1056
subst 1034 874 934 1055 1057
subst 933 1018 935 1032 1058
subst 933 935 876 1017 1059
mp 931 932 1060
intro 1061
mp 880 929 1062
= 273 51
imp 1064 89
all 1065
imp 1066 89
spec 196 51 550
imp 123 277
imp 426 1069
all 1070
spec 140 272 550
spec 1071 1 1072
spec 1070 51 1073
mp 277 1074 550
mp 869 1075 550
mp 1067 1068 1076
intro 1077
intro 1078
intro 1079
gen 1080
mp 873 1063 1081
mp 539 865 1082
intro 1083
= 372 142
imp 1085 89
all 1086
imp 1087 89
= 433 366
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1088 1093
imp 1094 89
imp 1095 123
all 1096
imp 1097 509
imp 277 1098
all 1099
imp 1100 89
imp 426 1101
imp 1102 89
imp 519 1103
imp 1103 519
imp 1105 89
imp 1104 1106
spec 503 5 550
mp 1105 550 550
intro 1109
intro 1110
mp 1107 1108 1111
intro 1112
dne 1113
mp 426 550 550
= 8 127
imp 1116 89
all 1117
imp 1118 89
imp 1119 709
imp 277 1120
spec 1121 1 550
mp 277 1122 550
imp 639 89
imp 1124 1119
spec 361 5 550
spec 1125 1 1126
imp 1095 89
all 1128
spec 414 17 550
= 433 142
imp 1131 89
all 1132
imp 1133 89
spec 196 127 550
* 392 392
+ 1136 1
= 1137 142
imp 1138 89
all 1139
imp 1140 89
= 433 1136
imp 1142 89
all 1143
imp 1144 89
v n5
s 1146
+ 1147 1
* 432 432
= 1148 1149
imp 1150 89
all 1151
imp 1152 89
+ 1149 1
= 1154 5
imp 1155 89
all 1156
imp 1157 89
= 1148 5
imp 1159 89
all 1160
imp 1161 89
imp 1158 1162
imp 1153 1163
v n6
s 1165
+ 1166 1
= 1167 17
imp 1168 89
all 1169
imp 1170 89
= 1167 5
imp 1172 89
all 1173
imp 1174 89
imp 123 1175
imp 1171 1176
all 1177
* 183 183
spec 140 392 550
spec 1178 1179 1180
spec 1164 127 1181
mp 1145 1182 550
= 1137 363
imp 1184 89
all 1185
imp 1186 89
= 1154 468
imp 1188 89
all 1189
imp 1190 89
= 469 5
imp 1192 89
all 1193
imp 1194 89
imp 1195 1158
imp 1191 1196
* 1147 1147
+ 1198 1
= 1199 17
imp 1200 89
all 1201
imp 1202 89
= 1199 5
imp 1204 89
all 1205
imp 1206 89
imp 123 1207
imp 1203 1208
all 1209
* 1 1
spec 140 1179 550
spec 1210 1211 1212
spec 1197 127 1213
= 433 17
imp 1215 89
all 1216
imp 1217 89
= 433 5
imp 1219 89
all 1220
imp 1221 89
= 1154 69
imp 1223 89
all 1224
imp 1225 89
imp 1222 1226
imp 1218 1227
= 1148 127
imp 1229 89
all 1230
imp 1231 89
* 1147 17
+ 1233 1
= 1234 163
imp 1235 89
all 1236
imp 1237 89
imp 123 1238
imp 1232 1239
all 1240
= 1167 127
imp 1242 89
all 1243
imp 1244 89
* 1166 17
+ 1246 1
= 1247 163
imp 1248 89
all 1249
imp 1250 89
imp 123 1251
imp 1245 1252
all 1253
all 1254
spec 172 183 550
spec 1255 1 1256
spec 1241 183 1257
spec 1228 1 1258
imp 136 1222
imp 437 1260
= 1148 17
imp 1262 89
all 1263
imp 1264 89
imp 123 1162
imp 1265 1266
all 1267
spec 140 183 550
spec 1268 5 1269
spec 1261 1 1270
mp 635 1271 550
= 372 1146
imp 1273 89
all 1274
imp 1275 89
= 1148 366
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1276 1281
imp 1282 89
imp 1283 136
spec 1284 1 550
mp 1095 1285 550
mp 123 1272 1286
mp 639 1259 1287
mp 639 1288 1287
mp 1187 1214 1289
mp 1088 550 550
intro 1291
intro 1292
mp 1094 550 1293
intro 1294
dne 1295
mp 1088 1290 1296
mp 1141 1183 1297
mp 1134 1135 1298
mp 89 550 1299
intro 1300
gen 1301
mp 1129 1130 1302
intro 1303
dne 1304
intro 1305
mp 359 1127 1306
mp 219 1123 1307
mp 508 1308 550
intro 1309
intro 1310
intro 1311
gen 1312
mp 1100 1115 1313
intro 1314
mp 1103 1114 1315
intro 1316
intro 1317
intro 1318
gen 1319
gen 1320
mp 524 1084 1321
intro 1322
mp 284 550 754
intro 1324
dne 1325
mp 277 550 1326
imp 485 89
all 1328
spec 414 5 550
= 273 127
imp 1331 89
all 1332
imp 1333 89
= 1 127
imp 278 1335
imp 708 1336
all 1337
imp 1338 89
imp 1334 1339
imp 1340 89
imp 639 292
imp 1334 1342
imp 336 1343
spec 430 5 550
spec 1344 17 1345
mp 719 1346 550
mp 426 1347 550
= 478 183
imp 1349 89
all 1350
imp 1351 89
imp 201 639
imp 1352 1353
imp 123 1222
imp 1218 1355
all 1356
spec 140 6 550
spec 1357 208 1358
spec 1354 17 1359
imp 136 848
spec 190 5 550
spec 1361 1 1362
imp 1095 136
spec 1364 1 550
mp 485 1365 550
mp 123 1363 1366
mp 188 1360 1367
imp 1095 825
spec 466 17 550
mp 1334 550 550
intro 1371
intro 1372
mp 1340 550 1373
intro 1374
dne 1375
mp 1334 1370 1376
spec 1369 1 1377
mp 485 1378 550
mp 691 1368 1379
mp 835 1348 1380
mp 1341 1381 550
mp 89 550 1382
intro 1383
gen 1384
mp 1329 1330 1385
intro 1386
dne 1387
intro 1388
intro 1389
intro 1390
gen 1391
mp 495 1327 1392
intro 1393
intro 1394
mp 499 550 1395
mp 277 655 550
mp 292 1397 550
imp 1283 123
all 1399
imp 1400 709
imp 277 1401
spec 1402 1 550
= 17 0
imp 1404 89
spec 310 1 550
spec 309 17 1406
= 64 17
spec 506 5 550
* 5 17
= 1410 1
= 1 69
* 1 17
= 70 1413
spec 66 5 550
spec 1414 1 1415
refl 59
law 1417
subst 1412 59 64 1416 1418
subst 1411 59 17 550 1419
mp 1408 1409 1420
intro 1421
mp 508 1407 1422
= 0 17
= 231 127
imp 1425 89
all 1426
imp 1427 89
imp 235 663
spec 204 0 550
spec 1429 17 1430
= 231 272
imp 1432 89
all 1433
imp 1434 89
imp 277 235
imp 1435 1436
imp 123 235
imp 441 1438
all 1439
spec 140 51 550
spec 1440 272 1441
spec 1437 17 1442
spec 117 51 550
mp 1435 1443 1444
mp 1334 1445 550
mp 1428 1431 1446
refl 17
law 1448
subst 1335 17 0 550 1449
mp 1424 1447 1450
intro 1451
mp 1405 1423 1452
mp 206 1453 671
intro 1454
mp 663 668 1455
mp 235 661 1456
= 5 17
= 17 1
imp 1459 89
imp 639 1460
spec 204 5 550
spec 1461 17 1462
mp 835 1463 550
= 70 17
spec 53 5 550
subst 1465 51 1 701 1466
subst 1412 59 5 1467 1418
subst 1459 59 17 550 1468
mp 1458 1464 1469
intro 1470
mp 269 1471 678
intro 1472
mp 657 1457 1473
mp 277 1403 1474
= 469 142
imp 1476 89
all 1477
imp 1478 89
* 127 127
+ 1480 1
= 1481 1146
imp 1482 89
all 1483
imp 1484 89
imp 1485 1284
= 469 1165
imp 1487 89
all 1488
imp 1489 89
= 372 1165
imp 1491 89
all 1492
imp 1493 89
= 1167 366
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1494 1499
imp 1500 89
imp 1501 123
imp 1490 1502
all 1503
spec 489 127 550
spec 1504 5 1505
spec 1486 1 1506
* 127 17
+ 1508 1
= 1509 142
imp 1510 89
all 1511
imp 1512 89
= 469 1508
imp 1514 89
all 1515
imp 1516 89
* 142 127
= 1481 1518
imp 1519 89
all 1520
imp 1521 89
+ 1518 1
= 1523 5
imp 1524 89
all 1525
imp 1526 89
= 1481 5
imp 1528 89
all 1529
imp 1530 89
imp 1527 1531
imp 1522 1532
* 142 142
+ 1534 1
= 1535 17
imp 1536 89
all 1537
imp 1538 89
= 1535 5
imp 1540 89
all 1541
imp 1542 89
imp 123 1543
imp 1539 1544
all 1545
spec 140 363 550
spec 1546 69 1547
spec 1533 127 1548
= 25 17
imp 1550 89
all 1551
imp 1552 89
= 128 142
imp 1554 89
all 1555
imp 1556 89
* 142 5
= 1481 1558
imp 1559 89
all 1560
imp 1561 89
imp 136 1562
imp 1557 1563
= 143 1146
imp 1565 89
all 1566
imp 1567 89
* 1146 5
= 162 1569
imp 1570 89
all 1571
imp 1572 89
imp 123 1573
imp 1568 1574
all 1575
+ 1146 1
= 1577 127
imp 1578 89
all 1579
imp 1580 89
* 1146 17
+ 1582 1
= 1583 163
imp 1584 89
all 1585
imp 1586 89
imp 123 1587
imp 1581 1588
all 1589
all 1590
spec 172 5 550
spec 1591 17 1592
spec 1576 5 1593
spec 1564 5 1594
imp 132 89
= 143 5
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
= 8 142
imp 1602 89
all 1603
imp 1604 89
imp 1601 1605
spec 221 17 550
spec 1606 5 1607
mp 1596 1608 550
mp 831 1595 1609
spec 107 5 550
mp 1553 1610 1611
mp 1517 1549 1612
= 69 127
= 1508 1
imp 1615 1527
spec 125 69 550
spec 1616 127 1617
mp 1614 1618 550
mp 1513 1613 1619
mp 1479 1507 1620
mp 1095 1621 550
intro 1622
gen 1623
mp 1097 1475 1624
mp 508 1625 1422
mp 89 550 1626
intro 1627
all 1364
spec 1402 5 550
mp 426 1630 550
= 1481 142
imp 1632 89
all 1633
imp 1634 89
= 1535 1146
imp 1636 89
all 1637
imp 1638 89
imp 1283 1600
imp 1639 1640
spec 1504 17 1505
spec 1641 1 1642
= 1481 1508
imp 1644 89
all 1645
imp 1646 89
= 1535 1518
imp 1648 89
all 1649
imp 1650 89
imp 1527 1543
imp 1651 1652
* 1146 1146
+ 1654 1
= 1655 17
imp 1656 89
all 1657
imp 1658 89
= 1655 5
imp 1660 89
all 1661
imp 1662 89
imp 123 1663
imp 1659 1664
all 1665
spec 140 468 550
spec 1666 69 1667
spec 1653 127 1668
= 128 127
imp 1670 89
all 1671
imp 1672 89
= 143 142
imp 1674 89
all 1675
imp 1676 89
= 1535 1558
imp 1678 89
all 1679
imp 1680 89
imp 1600 1681
imp 1677 1682
= 1577 1146
imp 1684 89
all 1685
imp 1686 89
= 1583 1569
imp 1688 89
all 1689
imp 1690 89
imp 123 1691
imp 1687 1692
all 1693
+ 1165 1
= 1695 127
imp 1696 89
all 1697
imp 1698 89
* 1165 17
+ 1700 1
= 1701 163
imp 1702 89
all 1703
imp 1704 89
imp 123 1705
imp 1699 1706
all 1707
all 1708
spec 172 17 550
spec 1709 17 1710
spec 1694 17 1711
spec 1683 5 1712
spec 107 17 550
mp 1673 1713 1714
mp 132 1715 550
mp 1647 1669 1716
mp 1513 1717 1619
mp 1635 1643 1718
mp 1095 1719 550
intro 1720
gen 1721
mp 1629 1631 1722
mp 719 1723 550
mp 89 550 1724
intro 1725
mp 215 1628 1726
intro 1727
dne 1728
mp 89 550 1729
intro 1730
gen 1731
mp 259 550 1732
intro 1733
dne 1734
intro 1735
mp 315 1736 749
intro 1737
mp 277 1738 757
intro 1739
mp 318 1740 765
intro 1741
mp 260 1742 770
intro 1743
mp 321 1744 550
mp 89 550 1745
intro 1746
gen 1747
mp 323 1398 1748
intro 1749
dne 1750
intro 1751
dne 1752
intro 1753
mp 495 550 550
intro 1755
intro 1756
mp 497 550 1757
intro 1758
dne 1759
mp 495 1754 1760
intro 1761
mp 497 550 754
intro 1763
dne 1764
mp 277 1762 1765
intro 1766
mp 498 1767 550
intro 1768
mp 500 1396 1769
intro 1770
gen 1771
mp 504 1323 1772
intro 1773
spec 361 1 550
spec 360 5 1775
= 478 127
imp 1777 89
all 1778
imp 1779 89
spec 196 17 550
+ 366 1
= 1782 127
imp 1783 89
all 1784
imp 1785 89
= 433 1179
imp 1787 89
all 1788
imp 1789 89
+ 1179 1
= 1791 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 1222
imp 1790 1796
* 208 208
spec 1268 1798 1269
spec 1797 17 1799
mp 482 550 550
intro 1801
intro 1802
mp 484 550 1803
intro 1804
dne 1805
mp 482 1800 1806
= 1782 468
imp 1808 89
all 1809
imp 1810 89
= 1791 1480
imp 1812 89
all 1813
imp 1814 89
imp 1531 1795
imp 1815 1816
= 1137 17
imp 1818 89
all 1819
imp 1820 89
= 1137 5
imp 1822 89
all 1823
imp 1824 89
imp 123 1825
imp 1821 1826
all 1827
spec 140 1798 550
spec 1828 363 1829
spec 1817 17 1830
= 1791 163
imp 1832 89
all 1833
imp 1834 89
imp 201 1835
imp 835 1836
= 478 142
imp 1838 89
all 1839
imp 1840 89
* 392 17
+ 1842 1
= 1843 1558
imp 1844 89
all 1845
imp 1846 89
imp 123 1847
imp 1841 1848
all 1849
* 432 17
+ 1851 1
= 1852 163
imp 1853 89
all 1854
imp 1855 89
imp 123 1856
imp 437 1857
all 1858
all 1859
spec 172 208 550
spec 1860 5 1861
spec 1850 208 1862
spec 1837 5 1863
mp 315 1864 550
mp 315 1865 550
mp 1811 1831 1866
mp 473 1867 550
mp 1786 1807 1868
mp 1780 1781 1869
intro 1870
mp 316 1776 1871
intro 1872
intro 1873
gen 1874
gen 1875
gen 1876
mp 490 1774 1877
intro 1878
imp 485 691
imp 1334 1880
spec 463 5 550
spec 1881 1 1882
mp 426 1883 550
mp 391 1884 550
intro 1885
gen 1886
intro 1887
gen 1888
mp 467 1879 1889
intro 1890
imp 136 89
imp 1892 691
spec 357 5 550
spec 1893 1 1894
= 184 17
imp 1896 89
all 1897
imp 1898 89
spec 196 5 550
= 469 17
imp 1901 89
all 1902
imp 1903 89
= 184 468
imp 1905 89
all 1906
imp 1907 89
= 478 1480
imp 1909 89
all 1910
imp 1911 89
imp 1531 639
imp 1912 1913
spec 1357 363 1358
spec 1914 5 1915
spec 459 5 550
mp 426 1917 550
mp 1908 1916 1918
= 469 363
imp 1920 89
all 1921
imp 1922 89
= 1481 468
imp 1924 89
all 1925
imp 1926 89
imp 1195 1531
imp 1927 1928
spec 1546 1211 1547
spec 1929 5 1930
= 1481 69
imp 1932 89
all 1933
imp 1934 89
imp 136 1935
imp 132 1936
spec 1591 1 1592
spec 170 5 1938
spec 1937 1 1939
mp 123 1940 550
mp 123 1941 550
mp 1923 1931 1942
mp 384 550 550
intro 1944
intro 1945
mp 390 550 1946
intro 1947
dne 1948
mp 384 1943 1949
mp 1904 1919 1950
mp 1899 1900 1951
intro 1952
mp 215 1895 1953
intro 1954
intro 1955
gen 1956
gen 1957
mp 464 1891 1958
intro 1959
s 976
+ 1961 1
= 1962 363
imp 1963 89
all 1964
imp 1965 89
= 7 1961
imp 1967 89
all 1968
imp 1969 89
* 51 17
s 1971
= 184 1972
imp 1973 89
all 1974
imp 1975 89
+ 1972 1
= 1977 5
imp 1978 89
all 1979
imp 1980 89
imp 1981 201
imp 1976 1982
s 55
spec 642 1984 643
spec 1983 1211 1985
= 208 1984
= 6 1
imp 1988 201
spec 125 208 550
spec 1989 1984 1990
= 1 1961
= 1961 1
spec 15 1 550
spec 14 51 1994
+ 5 51
= 1 1996
= 1996 1
s 920
+ 5 0
s 2000
= 2001 208
add0 1
law 2003
refl 1999
law 2005
subst 2002 920 1 2004 2006
addS 1 0
law 2008
subst 1998 1999 208 2007 2009
refl 1033
law 2011
subst 1997 1033 208 2010 2012
= 1961 208
spec 56 1 550
refl 1984
law 2016
subst 2014 55 1 2015 2017
subst 1993 208 1033 2013 2018
subst 1993 1033 231 1995 2019
subst 1992 1984 231 2020 2017
subst 1988 1033 231 1995 2013
subst 1988 231 1984 2021 2022
mp 1987 1991 2023
mp 1970 1986 2024
= 1977 468
imp 2026 89
all 2027
imp 2028 89
imp 1195 1981
imp 2029 2030
* 51 127
s 2032
+ 2033 1
= 2034 17
imp 2035 89
all 2036
imp 2037 89
= 2034 5
imp 2039 89
all 2040
imp 2041 89
imp 123 2042
imp 2038 2043
all 2044
spec 140 1984 550
spec 2045 1211 2046
spec 2031 1211 2047
= 1977 69
imp 2049 89
all 2050
imp 2051 89
imp 123 2052
imp 441 2053
imp 426 2054
= 1977 163
imp 2056 89
all 2057
imp 2058 89
imp 123 2059
imp 441 2060
imp 1334 2061
all 2062
all 2063
spec 453 51 550
spec 2064 1 2065
spec 2063 1 2066
spec 2055 1 2067
mp 277 2068 550
spec 1437 1 1442
mp 1435 2070 1444
mp 277 2071 550
mp 235 2069 2072
spec 107 1 550
mp 107 2073 2074
mp 1966 2048 2075
= 1211 1211
= 363 1
imp 2078 1195
spec 125 1211 550
spec 2079 1211 2080
refl 1211
law 2082
mp 2077 2081 2083
mp 376 2076 2084
mp 1966 2025 2085
intro 2086
gen 2087
mp 460 1960 2088
intro 2089
= 443 1851
imp 2091 89
all 2092
imp 2093 89
* 1146 127
s 2095
+ 2096 1
* 1147 127
= 2097 2098
imp 2099 89
all 2100
imp 2101 89
+ 2098 1
= 2103 5
imp 2104 89
all 2105
imp 2106 89
= 2097 5
imp 2108 89
all 2109
imp 2110 89
imp 2107 2111
imp 2102 2112
* 1165 142
s 2114
+ 2115 1
= 2116 17
imp 2117 89
all 2118
imp 2119 89
= 2116 5
imp 2121 89
all 2122
imp 2123 89
imp 123 2124
imp 2120 2125
all 2126
* 392 5
s 163
spec 140 2129 550
spec 2127 2128 2130
spec 2113 70 2131
+ 161 51
+ 2133 1
= 2134 1851
imp 2135 89
all 2136
imp 2137 89
= 443 2133
imp 2139 89
all 2140
imp 2141 89
+ 2095 51
= 2097 2143
imp 2144 89
all 2145
imp 2146 89
+ 2143 1
= 2148 5
imp 2149 89
all 2150
imp 2151 89
imp 2152 2111
imp 2147 2153
+ 163 51
spec 2127 2155 2130
spec 2154 2128 2156
= 2129 2155
= 442 1
imp 2159 2111
spec 125 2129 550
spec 2160 2155 2161
* 5 127
+ 51 2163
= 1 2133
= 2133 1
+ 2163 51
* 17 142
+ 2168 1
+ 1 2168
= 2169 2170
spec 15 2163 550
spec 2171 51 2172
= 2133 1033
* 142 1
* 1 142
= 2175 2176
spec 66 127 550
spec 2177 5 2178
refl 2155
law 2180
subst 2174 163 2163 2179 2181
subst 2166 2167 2164 2173 2182
subst 2165 2155 2164 2183 2181
s 2163
+ 2168 51
= 1 2186
= 2186 1
+ 2163 0
s 2189
+ 2168 0
s 2191
= 2192 208
add0 2163
law 2194
refl 2190
law 2196
subst 2193 2189 2163 2195 2197
addS 2163 0
law 2199
subst 2188 2190 2185 2198 2200
refl 2167
law 2202
subst 2187 2167 2185 2201 2203
= 442 208
refl 2129
law 2206
subst 2205 163 2163 2179 2207
subst 2159 2185 2167 2204 2208
subst 2159 2167 2164 2173 2209
subst 2159 2164 2155 2184 2210
mp 2158 2162 2211
mp 2142 2157 2212
+ 161 17
+ 2214 1
= 2215 1851
imp 2216 89
all 2217
imp 2218 89
= 2134 2214
imp 2220 89
all 2221
imp 2222 89
+ 2095 127
= 2148 2224
imp 2225 89
all 2226
imp 2227 89
+ 2224 1
= 2229 5
imp 2230 89
all 2231
imp 2232 89
imp 2233 2152
imp 2228 2234
+ 2114 51
+ 2236 1
= 2237 17
imp 2238 89
all 2239
imp 2240 89
= 2237 5
imp 2242 89
all 2243
imp 2244 89
imp 123 2245
imp 2241 2246
all 2247
+ 163 5
spec 140 2155 550
spec 2248 2249 2250
spec 2235 2128 2251
= 162 161
imp 2253 89
all 2254
imp 2255 89
+ 2095 1
= 2257 2095
imp 2258 89
all 2259
imp 2260 89
+ 2095 5
= 2148 2262
imp 2263 89
all 2264
imp 2265 89
imp 235 2266
imp 2261 2267
+ 2114 1
= 2269 2114
imp 2270 89
all 2271
imp 2272 89
+ 2114 17
+ 2274 1
+ 2114 5
= 2275 2276
imp 2277 89
all 2278
imp 2279 89
imp 123 2280
imp 2273 2281
all 2282
v n7
* 2284 1146
+ 2285 1
= 2286 127
imp 2287 89
all 2288
imp 2289 89
+ 2285 17
+ 2291 1
= 2292 150
imp 2293 89
all 2294
imp 2295 89
imp 123 2296
imp 2290 2297
all 2298
all 2299
spec 159 163 550
spec 2300 163 2301
spec 2283 51 2302
spec 2268 5 2303
spec 107 163 550
mp 2256 2304 2305
mp 441 2306 550
mp 2223 2252 2307
= 2249 2128
= 2214 1
imp 2310 2233
spec 125 2249 550
spec 2311 2128 2312
+ 5 2163
= 1 1851
= 1851 1
+ 51 127
* 2317 5
+ 51 142
* 2319 17
= 2320 1
+ 976 163
+ 1971 161
= 2323 1
+ 5 163
+ 17 161
= 2326 25
refl 2325
law 2328
subst 2327 163 2163 2179 2329
+ 1 161
= 2323 2331
spec 56 5 550
refl 2322
law 2334
subst 2332 976 5 2333 2335
subst 2324 2325 2314 2330 2336
* 2319 1
+ 55 2175
= 2338 2339
spec 999 127 1000
spec 2340 5 2341
subst 2321 2322 2314 2337 2342
= 1851 1413
= 432 1
+ 127 51
+ 1 142
= 143 2347
spec 15 127 550
spec 2348 51 2349
+ 142 51
= 1 2351
= 2351 1
+ 127 0
s 2354
+ 142 0
s 2356
= 2357 208
add0 127
law 2359
refl 2355
law 2361
subst 2358 2354 127 2360 2362
addS 127 0
law 2364
subst 2353 2355 392 2363 2365
refl 2346
law 2367
subst 2352 2346 392 2366 2368
subst 2345 2346 2317 2350 2369
refl 2128
law 2371
subst 2344 392 2317 2370 2372
subst 2316 2318 2314 2343 2373
subst 2315 2128 2314 2374 2372
+ 2163 5
spec 2171 5 2172
= 2214 42
refl 2249
law 2379
subst 2378 163 2163 2179 2380
subst 2310 2376 2314 2377 2381
subst 2310 2314 2128 2375 2382
mp 2309 2313 2383
mp 2219 2308 2384
mp 2138 2213 2385
mp 2094 2132 2386
= 1148 142
imp 2388 89
all 2389
imp 2390 89
= 2103 1558
imp 2392 89
all 2393
imp 2394 89
imp 136 2395
imp 2391 2396
= 1167 1146
imp 2398 89
all 2399
imp 2400 89
= 1247 1569
imp 2402 89
all 2403
imp 2404 89
imp 123 2405
imp 2401 2406
all 2407
s 2284
+ 2409 1
= 2410 127
imp 2411 89
all 2412
imp 2413 89
* 2409 17
+ 2415 1
= 2416 163
imp 2417 89
all 2418
imp 2419 89
imp 123 2420
imp 2414 2421
all 2422
all 2423
spec 172 392 550
spec 2424 17 2425
spec 2408 5 2426
spec 2397 1 2427
mp 437 2428 550
mp 123 2429 550
mp 1856 2387 2430
intro 2431
intro 2432
intro 2433
gen 2434
gen 2435
gen 2436
gen 2437
mp 454 2090 2438
intro 2439
= 17 51
imp 2441 89
imp 1460 292
imp 2442 2443
imp 336 2444
spec 421 5 550
spec 2445 1 2446
mp 246 2447 550
= 51 5
spec 695 5 696
mp 426 2450 550
refl 5
law 2452
subst 513 5 51 550 2453
mp 2449 2451 2454
intro 2455
mp 417 2448 2456
spec 1461 1 1462
mp 201 2458 550
mp 202 2457 2459
intro 2460
intro 2461
intro 2462
gen 2463
gen 2464
mp 431 2440 2465
intro 2466
mp 282 550 550
intro 2468
intro 2469
mp 284 550 2470
intro 2471
dne 2472
spec 281 5 2473
mp 246 2474 550
mp 417 2475 550
mp 119 550 2476
intro 2477
intro 2478
intro 2479
intro 2480
gen 2481
gen 2482
mp 422 2467 2483
intro 2484
= 372 183
imp 2486 89
all 2487
imp 2488 89
s 183
+ 2490 1
= 2491 366
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 414 2501
all 2502
= 372 0
imp 2504 89
all 2505
imp 2506 89
= 231 366
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2507 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
ind 414
spec 2515 0 550
mp 355 2519 550
intro 2520
mp 2517 2518 2521
= 372 432
imp 2523 89
all 2524
imp 2525 89
s 432
+ 2527 1
= 2528 366
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2526 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 485 2538
spec 410 5 550
spec 2539 1 2540
mp 391 2541 550
mp 408 550 2542
intro 2543
gen 2544
mp 413 550 2545
intro 2546
dne 2547
intro 2548
gen 2549
mp 2503 2522 2550
mp 415 2485 2551
intro 2552
= 1782 183
imp 2554 89
all 2555
imp 2556 89
s 6
* 2558 2558
= 2491 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2557 2564
imp 2565 89
spec 406 208 550
* 2490 2490
= 7 2568
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
imp 1795 2573
imp 2574 89
= 8 1179
imp 2576 89
all 2577
imp 2578 89
= 366 1
imp 2579 2580
imp 1795 2581
spec 229 1798 550
spec 2582 6 2583
= 398 5
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
= 8 392
imp 2590 89
all 2591
imp 2592 89
imp 2589 2593
spec 361 6 550
spec 2594 1798 2595
mp 2496 2596 550
mp 2557 2584 2597
mp 388 550 550
intro 2599
intro 2600
mp 390 550 2601
intro 2602
dne 2603
mp 388 2598 2604
spec 379 208 550
subst 2575 1798 6 2605 2606
mp 2566 2567 2607
intro 2608
mp 408 550 2609
intro 2610
spec 406 1 550
= 25 183
imp 2613 89
all 2614
imp 2615 89
imp 136 1195
imp 473 2617
= 1481 17
imp 2619 89
all 2620
imp 2621 89
imp 123 1531
imp 2622 2623
all 2624
spec 140 1211 550
spec 2625 5 2626
spec 2618 6 2627
mp 384 2628 1949
spec 117 5 550
mp 2616 2629 2630
mp 2489 550 2631
mp 2495 2632 550
intro 2633
mp 2498 2612 2634
intro 2635
mp 408 550 2636
intro 2637
mp 2496 2611 2638
intro 2639
dne 2640
intro 2641
gen 2642
gen 2643
mp 411 2553 2644
intro 2645
spec 107 1211 550
mp 376 550 2647
spec 370 1 550
mp 370 2648 2649
intro 2650
gen 2651
mp 380 2646 2652
intro 2653
s 1211
+ 1 1
+ 2655 2656
= 2657 1798
spec 368 2656 550
+ 5 5
+ 364 2660
= 2661 1
+ 1 1211
+ 1 2663
+ 51 2664
= 1 366
* 231 231
* 944 944
= 2668 1
+ 231 2663
spec 948 1 949
spec 947 2663 2671
* 1 231
+ 972 2673
* 51 944
* 5 944
+ 2675 2676
= 2677 1
+ 231 2673
+ 944 2676
= 2680 945
= 2676 1
+ 52 1211
* 5 51
+ 2684 363
+ 1 363
= 2685 2686
spec 53 1 550
refl 2683
law 2689
subst 2687 52 1 2688 2690
* 5 231
+ 2684 59
= 2692 2693
spec 74 1 550
spec 73 51 2695
spec 2694 1 2696
subst 2682 2683 2663 2691 2697
refl 2679
law 2699
subst 2681 2673 2663 2698 2700
+ 1 2676
= 2677 2702
= 2675 1
+ 348 976
= 2705 1
+ 51 55
+ 51 976
= 2708 231
refl 2707
law 2710
subst 2709 55 1 2015 2711
+ 1 976
= 2705 2713
refl 973
law 2715
subst 2714 348 51 962 2716
subst 2706 2707 231 2712 2717
spec 974 1 981
subst 2704 973 231 2718 2719
refl 2674
law 2721
subst 2703 972 231 2720 2722
subst 2678 2679 2670 2701 2723
spec 999 1 1000
spec 998 231 2725
subst 2669 2674 2670 2724 2726
subst 2669 2670 2665 2672 2727
* 231 208
* 944 6
= 2730 996
refl 2729
law 2732
subst 2731 208 231 2022 2733
* 1 6
= 366 2735
refl 1798
law 2737
subst 2736 208 231 2022 2738
subst 2580 2729 2667 2734 2739
subst 2580 2667 2665 2728 2740
subst 2666 1798 2665 2741 2738
+ 51 1211
+ 2743 2656
+ 51 363
+ 2745 2660
= 2746 1
+ 1211 2656
+ 51 2748
+ 363 2660
+ 51 2750
= 2751 231
= 2750 1
+ 1211 1
+ 1 2754
+ 363 5
+ 5 2756
= 2757 8
= 372 2686
spec 15 1211 550
spec 2759 1 2760
refl 2755
law 2762
subst 2758 2754 2663 2761 2763
+ 363 8
+ 5 372
= 2765 2766
+ 468 8
+ 5 469
= 2768 2769
all 2770
spec 34 1211 550
spec 2771 1 2772
spec 2767 1 2773
subst 2753 2755 2664 2764 2774
refl 2749
law 2776
subst 2752 2748 2664 2775 2777
+ 2745 1
+ 51 372
= 2779 2780
spec 948 1211 949
spec 2781 2656 2782
subst 2747 2749 2665 2778 2783
+ 1 2660
= 2661 2785
= 364 1
+ 1211 51
spec 2759 51 2760
+ 363 51
= 1 2790
= 2790 1
+ 1211 0
s 2793
+ 363 0
s 2795
= 2796 208
add0 1211
law 2798
refl 2794
law 2800
subst 2797 2793 1211 2799 2801
addS 1211 0
law 2803
subst 2792 2794 2655 2802 2804
refl 2788
law 2806
subst 2791 2788 2655 2805 2807
subst 2787 2788 2743 2789 2808
refl 2657
law 2810
subst 2786 2655 2743 2809 2811
subst 2662 2744 2665 2784 2812
subst 2662 2665 1798 2742 2813
mp 2658 2659 2814
intro 2815
gen 2816
mp 371 2654 2817
intro 2818
imp 219 89
spec 357 1 550
spec 356 5 2821
mp 2820 2822 550
mp 201 550 2823
intro 2824
dne 2825
intro 2826
gen 2827
gen 2828
mp 362 2819 2829
intro 2830
spec 225 1 550
spec 224 5 2832
imp 1892 1119
spec 221 5 550
spec 2834 1 2835
mp 215 2836 550
mp 219 2833 2837
imp 1459 136
spec 125 5 550
spec 2839 1 2840
subst 279 1 5 550 700
mp 119 2841 2842
mp 123 550 2843
intro 2844
mp 293 2838 2845
intro 2846
gen 2847
gen 2848
mp 358 2831 2849
intro 2850
+ 342 0
= 2852 0
spec 345 0 550
= 2852 1
+ 0 0
add0 0
law 2857
= 2852 920
mul0 0
law 2860
refl 2852
law 2862
subst 2859 342 0 2861 2863
subst 2855 2856 0 2858 2864
mp 2853 2854 2865
intro 2866
mp 347 550 2867
= 900 348
spec 350 0 550
= 900 1
= 1 348
refl 348
law 2873
subst 2872 348 51 962 2874
subst 2871 51 348 2875 904
mp 2869 2870 2876
intro 2877
mp 352 2868 2878
intro 2879
mp 355 2851 2880
intro 2881
= 2175 17
imp 2883 89
all 2884
imp 2885 89
* 1146 1
= 2887 127
imp 2888 89
all 2889
imp 2890 89
* 142 59
= 2892 17
spec 2889 59 550
* 1146 69
= 2895 1
* 1558 1
* 1582 5
= 2898 1
= 2898 64
refl 2897
law 2901
subst 2900 1558 127 550 2902
subst 2899 328 17 550 2903
= 1 2898
* 1582 1
* 1146 70
= 2906 2907
* 1165 5
* 2909 1
* 1165 59
= 2910 2911
all 2912
spec 86 142 550
spec 2913 5 2914
spec 2908 1 2915
subst 2905 2897 2892 2916 2902
subst 2896 2897 17 2904 2917
mp 2893 2894 2918
intro 2919
mp 2891 550 2920
intro 2921
gen 2922
mp 331 550 2923
intro 2924
dne 2925
mp 2886 550 2926
intro 2927
gen 2928
mp 331 550 2929
intro 2930
dne 2931
intro 2932
intro 2933
gen 2934
gen 2935
gen 2936
mp 341 2882 2937
intro 2938
spec 304 1 550
mp 277 2940 550
mp 292 2941 550
imp 691 89
imp 277 2943
imp 2944 89
imp 2945 89
imp 508 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
spec 2949 1 550
spec 309 5 1406
mp 260 2953 550
= 0 5
spec 1429 5 1430
spec 1437 5 1442
mp 1435 2957 1444
mp 426 2958 550
mp 441 2956 2959
subst 513 5 0 550 2453
mp 2955 2960 2961
intro 2962
mp 307 2954 2963
mp 206 2964 671
intro 2965
mp 663 668 2966
mp 235 661 2967
mp 657 2968 680
mp 277 550 2969
spec 249 1 550
spec 248 5 2971
mp 260 2972 550
mp 307 2973 2963
mp 219 2833 2974
mp 293 2975 550
mp 315 2970 2976
intro 2977
mp 318 567 2978
intro 2979
mp 321 2952 2980
intro 2981
intro 2982
mp 293 550 550
intro 2984
intro 2985
mp 295 550 2986
intro 2987
dne 2988
mp 293 2983 2989
intro 2990
mp 278 550 550
intro 2992
intro 2993
mp 295 550 2994
intro 2995
dne 2996
mp 278 2991 2997
intro 2998
mp 296 550 550
intro 3000
intro 3001
mp 298 550 3002
intro 3003
dne 3004
mp 296 2999 3005
intro 3006
mp 298 550 569
intro 3008
dne 3009
mp 260 3007 3010
intro 3011
mp 299 3012 550
mp 2951 550 3013
intro 3014
gen 3015
mp 301 2942 3016
intro 3017
dne 3018
intro 3019
intro 3020
gen 3021
mp 327 2939 3022
intro 3023
spec 255 1 550
subst 260 5 0 550 550
mp 254 3025 3026
mp 206 550 3027
intro 3028
intro 3029
intro 3030
gen 3031
gen 3032
mp 311 3024 3033
intro 3034
imp 513 89
imp 3036 89
imp 278 3037
imp 3038 89
imp 3039 89
imp 508 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
spec 3043 1 550
mp 293 2992 550
intro 3047
mp 296 567 3048
intro 3049
mp 299 3046 3050
intro 3051
mp 3045 550 3052
intro 3053
dne 3054
intro 3055
intro 3056
gen 3057
mp 282 752 3058
intro 3059
mp 285 550 3060
intro 3061
dne 3062
intro 3063
intro 3064
gen 3065
mp 305 3035 3066
intro 3067
+ 17 51
+ 3069 1
= 3070 1996
imp 3071 89
all 3072
imp 3073 89
+ 142 5
+ 3075 1
= 3076 18
imp 3077 89
all 3078
imp 3079 89
= 143 17
imp 3081 89
all 3082
imp 3083 89
imp 3080 3084
all 3085
spec 181 5 550
spec 3086 1 3087
spec 179 51 3088
= 184 1996
imp 3090 89
all 3091
imp 3092 89
= 3070 183
imp 3094 89
all 3095
imp 3096 89
+ 2346 1
= 3098 392
imp 3099 89
all 3100
imp 3101 89
= 3098 5
imp 3103 89
all 3104
imp 3105 89
imp 639 3106
imp 3102 3107
+ 2351 1
= 3109 17
imp 3110 89
all 3111
imp 3112 89
= 3109 5
imp 3114 89
all 3115
imp 3116 89
imp 123 3117
imp 3113 3118
all 3119
spec 140 1996 550
spec 3120 6 3121
spec 3108 1033 3122
= 1996 6
= 3069 1
imp 3125 3106
spec 125 1996 550
spec 3126 6 3127
= 1 183
= 183 1
= 25 42
spec 15 5 550
spec 3131 51 3132
= 1 3069
+ 17 0
s 3135
= 3136 208
add0 5
law 3138
refl 2001
law 3140
subst 3137 2000 5 3139 3141
addS 5 0
law 3143
subst 3125 2001 6 3142 3144
refl 1996
law 3146
subst 3134 1996 6 3145 3147
subst 3130 1996 944 3133 3148
refl 6
law 3150
subst 3129 6 944 3149 3151
subst 3125 944 6 3152 3133
mp 3124 3128 3153
mp 3097 3123 3154
= 7 1996
imp 3156 89
all 3157
imp 3158 89
spec 1354 1033 1359
mp 188 3160 550
= 208 1033
spec 1989 1033 1990
subst 1997 1033 231 1995 2012
subst 1988 231 1033 3164 2022
mp 3162 3163 3165
mp 3159 3161 3166
mp 3093 3155 3167
mp 3074 3089 3168
intro 3169
gen 3170
gen 3171
mp 291 3068 3172
intro 3173
mp 277 697 1326
mp 656 3175 701
intro 3176
spec 270 1 550
mp 268 3178 550
mp 269 3177 3179
intro 3180
intro 3181
gen 3182
mp 288 3174 3183
intro 3184
spec 263 1 550
spec 262 51 3186
mp 268 3187 550
spec 97 1 550
mp 97 3188 3189
intro 3190
gen 3191
mp 271 3185 3192
intro 3193
imp 1119 1459
imp 136 3195
spec 229 5 550
spec 3196 1 3197
imp 207 136
imp 336 3199
spec 249 5 550
spec 3200 1 3201
mp 246 3202 550
mp 207 3203 550
mp 123 3198 3204
mp 307 2973 550
mp 219 3205 3206
mp 119 550 3207
intro 3208
subst 119 0 5 2961 550
intro 3210
= 48 17
imp 3212 89
all 3213
imp 3214 89
spec 255 5 550
subst 508 1 0 550 550
mp 3215 3216 3217
mp 306 3211 3218
subst 279 1 5 3219 700
mp 119 550 3220
intro 3221
mp 207 3209 3222
intro 3223
dne 3224
mp 119 550 3225
intro 3226
subst 1459 0 1 808 550
intro 3228
mp 206 3229 3027
mp 119 550 3230
intro 3231
mp 307 3227 3232
intro 3233
dne 3234
intro 3235
intro 3236
gen 3237
gen 3238
mp 264 3194 3239
intro 3240
spec 49 1 550
* 0 5
= 1 3243
refl 48
law 3245
subst 3244 48 5 550 3246
subst 1459 48 0 3242 3247
mp 306 550 3248
intro 3249
gen 3250
mp 253 550 3251
intro 3252
dne 3253
intro 3254
gen 3255
mp 256 3241 3256
intro 3257
+ 163 1
= 3259 17
imp 3260 89
all 3261
imp 3262 89
= 128 163
imp 3264 89
all 3265
imp 3266 89
= 143 161
imp 3268 89
all 3269
imp 3270 89
= 162 5
imp 3272 89
all 3273
imp 3274 89
imp 3275 1600
imp 3271 3276
= 1577 17
imp 3278 89
all 3279
imp 3280 89
= 1577 5
imp 3282 89
all 3283
imp 3284 89
imp 123 3285
imp 3281 3286
all 3287
spec 140 17 550
spec 3288 70 3289
spec 3277 5 3290
= 143 1558
imp 3292 89
all 3293
imp 3294 89
imp 235 3295
spec 241 17 550
spec 3296 1 3297
mp 235 3298 674
mp 3267 3291 3299
= 163 1
imp 3301 3275
spec 125 70 550
spec 3302 5 3303
mp 243 3304 550
mp 3263 3300 3305
intro 3306
* 17 0
mul0 17
law 3309
= 163 328
refl 70
law 3312
subst 3311 1 0 550 3313
subst 3301 3308 0 3310 3314
= 1 163
subst 3316 70 5 550 3313
subst 1459 70 0 3315 3317
mp 306 550 3318
intro 3319
mp 207 3307 3320
mp 132 550 3321
intro 3322
gen 3323
mp 245 550 3324
intro 3325
dne 3326
intro 3327
intro 3328
gen 3329
gen 3330
mp 250 3258 3331
intro 3332
* 17 51
+ 3334 1
= 3335 69
imp 3336 89
all 3337
imp 3338 89
= 25 3334
imp 3340 89
all 3341
imp 3342 89
* 127 51
= 128 3344
imp 3345 89
all 3346
imp 3347 89
+ 3344 1
= 3349 5
imp 3350 89
all 3351
imp 3352 89
imp 3353 136
imp 3348 3354
imp 123 1600
imp 3084 3356
all 3357
spec 140 5 550
spec 3358 2684 3359
spec 3355 59 3360
= 5 2684
spec 2839 2684 2840
= 1 3334
refl 2684
law 3365
subst 3364 2684 5 1466 3366
mp 3362 3363 3367
mp 3343 3361 3368
= 3349 163
imp 3370 89
all 3371
imp 3372 89
imp 235 3373
imp 1673 3374
= 162 1558
imp 3376 89
all 3377
imp 3378 89
imp 123 3379
imp 1677 3380
all 3381
spec 1591 5 1592
spec 3382 51 3383
spec 3375 1 3384
mp 1553 3385 1611
mp 235 3386 550
mp 3339 3369 3387
intro 3388
gen 3389
gen 3390
mp 242 3333 3391
intro 3392
spec 1357 1 1358
spec 641 5 3394
imp 1460 639
imp 136 3396
spec 225 5 550
spec 3397 1 3398
mp 123 3399 550
mp 202 3400 550
mp 201 3395 3401
mp 219 3402 550
mp 1899 1900 3403
intro 3404
dne 3405
intro 3406
intro 3407
gen 3408
gen 3409
mp 230 3393 3410
intro 3411
spec 213 1 550
mp 207 3413 550
spec 435 1 550
+ 432 5
= 3416 1
= 1 148
refl 150
law 3419
subst 3418 150 17 550 3420
subst 1335 17 150 3421 1449
= 3416 143
subst 513 5 208 550 2453
+ 1 127
+ 51 3425
+ 127 208
+ 142 6
= 1 3428
= 3428 1
+ 127 231
+ 142 944
= 3432 1
+ 51 128
+ 51 3075
= 3435 231
spec 2348 1 2349
refl 3434
law 3438
subst 3436 128 3425 3437 3439
+ 142 231
+ 51 143
= 3441 3442
+ 1146 8
+ 5 1577
= 3444 3445
all 3446
spec 34 127 550
spec 3447 51 3448
spec 3443 1 3449
subst 3433 3434 3426 3440 3450
= 3428 143
refl 3427
law 3453
subst 3452 208 231 2022 3454
subst 3430 3431 3426 3451 3455
subst 3429 3427 3426 3456 3454
+ 2317 1
+ 2319 5
= 3459 1
+ 2319 1
= 3461 3442
spec 948 127 949
spec 3462 1 3463
subst 3460 3434 3426 3440 3464
= 3416 13
refl 478
law 3467
subst 3466 392 2317 2370 3468
subst 3417 3458 3426 3465 3469
subst 3417 3426 3427 3457 3470
subst 3423 208 5 3424 3471
subst 3417 150 17 3422 3472
mp 632 3415 3473
intro 3474
mp 437 550 3475
intro 3476
gen 3477
mp 211 3414 3478
intro 3479
dne 3480
mp 635 550 3481
intro 3482
= 127 1
= 127 128
= 1 2354
add0 17
law 3487
refl 3135
law 3489
subst 3486 3135 17 3488 3490
subst 3485 0 1 808 3491
subst 3484 25 5 550 3492
mp 37 550 3493
intro 3494
dne 3495
mp 635 550 3496
intro 3497
mp 207 3483 3498
intro 3499
dne 3500
mp 635 550 3501
intro 3502
gen 3503
mp 122 550 3504
intro 3505
dne 3506
intro 3507
intro 3508
gen 3509
gen 3510
mp 226 3412 3511
intro 3512
= 8 183
imp 3514 89
all 3515
imp 3516 89
imp 359 3517
all 3518
imp 221 3519
all 3520
imp 112 89
= 8 0
imp 3523 89
all 3524
imp 3525 89
imp 3522 3526
all 3527
ind 221
mp 112 550 647
intro 3530
dne 3531
intro 3532
gen 3533
mp 3528 3529 3534
= 25 392
imp 3536 89
all 3537
imp 3538 89
= 8 432
imp 3540 89
all 3541
imp 3542 89
spec 190 1 550
spec 189 17 3544
spec 1606 1 550
= 433 6
imp 3547 89
all 3548
imp 3549 89
imp 1600 3550
spec 190 17 550
spec 3551 1 3552
mp 136 3553 550
subst 1222 208 5 3424 3554
mp 635 550 3555
intro 3556
mp 1892 3546 3557
mp 1119 3545 3558
subst 3543 208 5 3424 3559
mp 3539 550 3560
intro 3561
gen 3562
mp 211 3414 3563
intro 3564
dne 3565
mp 3517 550 3566
intro 3567
spec 112 6 550
subst 2593 0 1 808 3569
mp 3517 550 3570
intro 3571
mp 207 3568 3572
intro 3573
dne 3574
intro 3575
gen 3576
intro 3577
gen 3578
mp 3521 3535 3579
mp 222 3513 3580
intro 3581
= 208 0
imp 3583 89
= 6 208
imp 3585 89
all 3586
imp 3587 89
imp 3584 3588
imp 213 3589
all 3590
= 0 0
imp 3592 89
= 0 208
imp 3594 89
all 3595
imp 3596 89
imp 3593 3597
ind 213
mp 3592 550 670
intro 3600
dne 3601
intro 3602
mp 3598 3599 3603
= 208 208
spec 3586 1 550
refl 208
law 3607
mp 3605 3606 3608
intro 3609
intro 3610
intro 3611
gen 3612
mp 3591 3604 3613
mp 214 3582 3614
intro 3615
mp 201 3395 550
spec 125 1 550
spec 124 5 3618
subst 513 5 1 550 2453
mp 279 3619 3620
mp 219 3617 3621
mp 1899 1900 3622
intro 3623
intro 3624
gen 3625
gen 3626
mp 205 3616 3627
intro 3628
nz 1
law 3630
+ 5 208
= 3632 2000
+ 1 6
= 3634 920
= 6 0
imp 3635 3636
+ 1 183
= 3638 13
= 183 5
imp 3639 3640
all 3641
spec 46 208 550
spec 3642 0 3643
spec 3637 5 3644
+ 17 6
= 3646 1
+ 183 5
= 3648 1
= 1 3135
refl 2000
law 3651
subst 3650 2000 5 3139 3652
subst 3649 5 2000 3653 550
+ 51 13
= 1 3648
+ 51 17
+ 3657 5
= 3658 1
+ 51 18
= 3660 231
spec 3131 1 3132
refl 946
law 3663
subst 3661 8 13 3662 3664
+ 3657 1
+ 51 25
= 3666 3667
spec 948 5 949
spec 3668 1 3669
subst 3659 946 3655 3665 3670
= 3648 13
refl 7
law 3673
subst 3672 6 944 3149 3674
subst 3649 945 3655 3671 3675
subst 3656 7 3655 3676 3674
+ 5 231
+ 17 944
= 3679 1
+ 17 231
= 3681 3667
+ 127 8
+ 5 128
= 3683 3684
all 3685
spec 34 5 550
spec 3686 51 3687
spec 3682 1 3688
subst 3680 946 3655 3665 3689
= 3646 25
refl 3632
law 3692
subst 3691 208 231 2022 3693
subst 3647 3678 3655 3690 3694
subst 3647 3655 7 3677 3695
subst 3647 7 2000 3654 3696
mp 3633 3645 3697
mp 3583 3631 3698
mp 89 550 3699
intro 3700
gen 3701
mp 194 550 3702
intro 3703
dne 3704
intro 3705
gen 3706
mp 197 3629 3707
intro 3708
spec 1350 1 550
+ 392 5
= 3711 208
= 1 150
refl 25
law 3714
subst 3713 25 5 550 3715
subst 513 5 25 3716 2453
= 3711 1
+ 51 42
s 25
s 150
= 1 3721
= 3721 1
+ 42 51
+ 5 127
+ 3725 51
= 3726 1
+ 1 3657
= 3678 946
spec 34 1 550
spec 33 51 3730
spec 3729 17 3731
+ 1 3069
+ 5 2346
= 3734 8
= 128 3425
spec 15 17 550
spec 3736 51 3737
refl 3733
law 3739
subst 3735 3069 3657 3738 3740
+ 3725 1
= 3742 3684
spec 23 1 550
spec 22 17 3744
spec 3743 51 3745
subst 3727 3733 3728 3741 3746
subst 3727 3728 3719 3732 3747
s 42
= 1 3726
+ 42 0
s 3751
+ 3725 0
s 3753
= 3754 208
add0 42
law 3756
refl 3752
law 3758
subst 3755 3751 42 3757 3759
addS 42 0
law 3761
subst 3727 3752 3749 3760 3762
refl 3724
law 3764
subst 3750 3724 3749 3763 3765
= 3721 208
spec 3736 1 3737
refl 3720
law 3769
subst 3767 25 42 3768 3770
subst 3723 3749 3724 3766 3771
subst 3723 3724 3719 3748 3772
subst 3722 3720 3719 3773 3770
+ 2317 5
= 3775 1
+ 51 150
= 3777 231
refl 3667
law 3779
subst 3778 25 42 3768 3780
= 3458 3434
spec 948 17 949
spec 3782 1 3783
subst 3776 3667 3719 3781 3784
= 3711 13
= 392 1
= 1 2346
= 2346 1
= 2355 208
refl 3136
law 3791
subst 3790 3135 17 3488 3792
addS 17 0
law 3794
subst 3789 3136 183 3793 3795
refl 3069
law 3797
subst 3788 3069 183 3796 3798
subst 3787 3069 3657 3738 3799
refl 184
law 3801
subst 3786 183 3657 3800 3802
subst 3718 3666 3719 3785 3803
subst 3718 3719 3720 3774 3804
subst 3712 25 5 3717 3805
mp 185 3710 3806
intro 3807
mp 1352 550 3808
intro 3809
gen 3810
mp 122 550 3811
intro 3812
dne 3813
intro 3814
gen 3815
gen 3816
mp 191 3709 3817
intro 3818
spec 145 1 550
+ 128 5
= 3821 18
= 3076 128
= 3075 127
imp 3823 3824
+ 1146 17
+ 3826 1
= 3827 8
= 3826 5
imp 3828 3829
all 3830
spec 40 128 550
spec 3831 17 3832
spec 3825 5 3833
+ 3075 17
= 3835 1
+ 1 3725
+ 148 5
= 1 3838
= 3838 1
+ 17 142
+ 3841 5
= 3842 1
+ 5 3425
spec 3686 1 3687
spec 32 127 3845
+ 17 3075
= 3847 25
refl 3684
law 3849
subst 3848 128 3425 3437 3850
+ 3841 1
+ 17 143
= 3852 3853
= 174 3683
all 3855
spec 23 5 550
spec 3856 127 3857
spec 3854 1 3858
subst 3843 3684 3844 3851 3859
subst 3843 3844 3837 3846 3860
= 3838 13
spec 2348 5 2349
refl 174
law 3864
subst 3862 150 3725 3863 3865
subst 3840 3742 3837 3861 3866
subst 3839 174 3837 3867 3865
+ 3425 5
+ 5 142
+ 3870 17
= 3871 1
+ 1 150
+ 5 148
= 3874 8
refl 3873
law 3876
subst 3875 150 3725 3863 3877
+ 3870 1
+ 5 143
= 3879 3880
spec 22 127 3744
spec 3881 5 3882
subst 3872 3873 3837 3878 3883
= 3835 42
refl 3821
law 3886
subst 3885 128 3425 3437 3887
subst 3836 3869 3837 3884 3888
subst 3836 3837 174 3868 3889
subst 3836 174 18 550 3890
mp 3822 3834 3891
mp 129 3820 3892
intro 3893
mp 147 550 3894
intro 3895
gen 3896
mp 177 550 3897
intro 3898
dne 3899
intro 3900
gen 3901
gen 3902
gen 3903
mp 182 3819 3904
intro 3905
= 2257 161
imp 3907 89
all 3908
imp 3909 89
= 2269 2095
imp 3911 89
all 3912
imp 3913 89
+ 2163 2175
+ 2095 3915
= 3916 161
spec 3912 3915 550
+ 2168 64
+ 2114 3919
* 1 127
= 3920 3921
+ 1146 5
= 1 1146
+ 1165 17
= 1 3925
refl 3923
law 3927
subst 3926 3923 142 550 3928
refl 142
law 3930
subst 3924 142 3923 3929 3931
* 3925 5
+ 2168 3933
+ 2114 3934
* 3925 1
= 3935 3936
= 1 3075
refl 128
law 3939
subst 3938 128 17 550 3940
subst 1335 17 128 3941 1449
= 3935 1
* 1 1146
* 127 1146
+ 2163 3945
+ 3944 3946
+ 64 3947
* 3923 128
* 3925 3075
= 1 3950
= 3950 1
+ 5 1146
* 3953 3425
+ 17 1165
* 3955 3870
= 3956 1
+ 64 2163
+ 3944 3945
+ 3958 3959
+ 1410 2168
* 5 1165
* 142 1165
+ 3962 3963
+ 3961 3964
= 3965 1
+ 2163 3959
+ 64 3967
+ 2168 3964
+ 1410 3969
+ 1410 1
= 3970 3971
+ 3962 1
+ 2168 3973
+ 3962 2169
= 3974 3975
+ 3945 8
+ 3945 1
+ 5 3978
= 3977 3979
all 3980
spec 34 2163 550
spec 3981 3944 3982
spec 3976 3945 3983
refl 3968
law 3985
subst 3972 3967 3947 3984 3986
+ 3961 1
+ 1410 2169
= 3988 3989
* 17 127
+ 3991 5
+ 3992 1
+ 3991 8
= 3993 3994
all 3995
spec 23 64 550
spec 3996 2163 3997
spec 3990 3959 3998
subst 3966 3968 3948 3987 3999
* 5 3425
* 1146 3425
+ 4001 4002
* 17 3870
* 1165 3870
+ 4004 4005
= 4006 1
+ 3958 4002
+ 3961 4005
= 4009 3988
= 4005 1
+ 2887 2095
+ 2909 2114
= 4013 1
+ 3944 2095
+ 3962 2114
= 4016 3973
* 1165 1
* 1 1165
= 4018 4019
spec 66 1146 550
spec 4020 127 4021
refl 4015
law 4023
subst 4017 2095 3945 4022 4024
+ 1 2114
= 4013 4026
spec 4020 1 4021
refl 4012
law 4029
subst 4027 2887 3944 4028 4030
subst 4014 4015 3959 4025 4031
* 1165 8
+ 2909 4018
= 4033 4034
* 2284 8
* 2284 5
* 2284 1
+ 4037 4038
= 4036 4039
all 4040
spec 74 1146 550
spec 4041 1 4042
spec 4035 127 4043
subst 4011 4012 3959 4032 4044
refl 4008
law 4046
subst 4010 4002 3959 4045 4047
+ 1 4005
= 4006 4049
= 4004 1
+ 59 2163
+ 69 2168
= 4053 2170
refl 4052
law 4055
subst 4054 59 64 1416 4056
* 127 8
+ 163 328
= 4058 4059
all 4060
spec 74 5 550
spec 4061 1 4062
spec 72 127 4063
subst 4051 4052 3958 4057 4064
refl 4003
law 4066
subst 4050 4001 3958 4065 4067
subst 4007 4008 3960 4048 4068
* 3955 1
+ 70 4018
= 4070 4071
* 150 1
+ 328 59
= 4073 4074
all 4075
spec 80 5 550
spec 4076 1146 4077
spec 4072 3425 4078
subst 3957 4003 3960 4069 4079
subst 3957 3960 3948 4000 4080
* 3953 128
* 3955 3075
= 4083 4070
refl 4082
law 4085
subst 4084 128 3425 3437 4086
* 1 3075
= 3950 4088
+ 1 1165
= 1695 4090
spec 15 1146 550
spec 4091 5 4092
refl 3949
law 4094
subst 4089 3923 3953 4093 4095
subst 3952 4082 3954 4087 4096
subst 3952 3954 3948 4081 4097
subst 3951 3949 3948 4098 4095
+ 3944 2163
+ 64 4100
+ 3945 4101
+ 3962 2168
+ 1410 4103
+ 3963 4104
= 4105 1
+ 3945 4100
+ 64 4107
+ 3963 4103
+ 1410 4109
= 4110 3971
= 4109 1
+ 3945 2163
+ 3944 4113
+ 3963 2168
+ 3962 4115
= 4116 3973
+ 3963 1
+ 1 3963
= 4118 4119
spec 15 3945 550
spec 4120 2163 4121
refl 4114
law 4123
subst 4117 4113 3946 4122 4124
+ 3963 3973
+ 3962 4118
= 4126 4127
* 1146 2284
+ 4129 8
+ 4129 1
+ 5 4131
= 4130 4132
all 4133
spec 34 3945 550
spec 4134 3944 4135
spec 4128 2163 4136
subst 4112 4114 3947 4125 4137
refl 4108
law 4139
subst 4111 4107 3947 4138 4140
+ 3963 3971
+ 1410 4118
= 4142 4143
spec 4134 64 4135
spec 4144 4100 4145
subst 4106 4108 3948 4141 4146
* 3923 1
+ 2163 4148
+ 3945 4149
+ 3963 3934
= 4151 4118
= 3934 1
+ 64 3944
+ 2163 4154
+ 1410 3962
+ 2168 4156
= 4157 1
+ 2163 3944
+ 64 4159
+ 2168 3962
+ 1410 4161
= 4162 3971
spec 2171 3944 2172
refl 4160
law 4165
subst 4163 4159 4100 4164 4166
+ 2168 3971
= 4168 3989
spec 3981 64 3982
spec 4169 3944 4170
subst 4158 4160 4101 4167 4171
= 3934 2169
= 3933 1
* 3953 1
* 3955 5
= 4176 1
+ 59 2887
+ 69 2909
= 4179 1
+ 64 2887
+ 1410 2909
= 4182 3971
refl 4181
law 4184
subst 4183 2887 3944 4028 4185
+ 1 2909
= 4179 4187
refl 4178
law 4189
subst 4188 59 64 1416 4190
subst 4180 4181 4154 4186 4191
spec 4072 1 4078
subst 4177 4178 4154 4192 4193
= 3933 64
refl 4148
law 4196
subst 4195 3923 3953 4093 4197
subst 4174 4175 4154 4194 4198
refl 4149
law 4200
subst 4173 4148 4154 4199 4201
subst 4153 4155 4101 4172 4202
refl 4150
law 4204
subst 4152 4149 4101 4203 4205
+ 1 3934
= 3935 4207
+ 2095 4149
refl 4209
law 4210
subst 4208 2095 3945 4022 4211
subst 3943 4150 4102 4206 4212
subst 3943 4102 3948 4147 4213
subst 3943 3948 3949 4099 4214
subst 3937 128 17 3942 4215
subst 3922 3923 142 3932 4216
mp 3917 3918 4217
intro 4218
mp 3914 550 4219
intro 4220
gen 4221
mp 131 550 4222
intro 4223
dne 4224
mp 3910 550 4225
intro 4226
gen 4227
mp 146 550 4228
intro 4229
dne 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
gen 4236
mp 173 3906 4237
intro 4238
+ 1146 127
+ 4240 1
= 4241 148
imp 4242 89
all 4243
imp 4244 89
+ 1165 142
+ 4246 1
= 4247 4240
imp 4248 89
all 4249
imp 4250 89
+ 4240 8
= 4252 148
spec 4249 8 550
+ 4246 18
= 4255 3425
+ 3925 1
= 4255 4257
= 4255 1
+ 127 1146
+ 5 4260
+ 1 4261
+ 3923 128
+ 3925 3075
= 1 4264
= 4264 1
+ 3953 3425
+ 3955 3870
= 4268 1
+ 1 4260
+ 5 4270
spec 32 4260 3845
+ 1146 3425
+ 5 4273
+ 1165 3870
+ 17 4275
= 4276 25
= 4275 1
+ 1 4240
+ 5 4246
= 4280 8
spec 4091 127 4092
refl 4279
law 4283
subst 4281 4240 4260 4282 4284
+ 1165 8
+ 5 1695
= 4286 4287
+ 2284 8
+ 2284 1
+ 5 4290
= 4289 4291
all 4292
spec 34 1146 550
spec 4293 1 4294
spec 4288 127 4295
subst 4278 4279 4270 4285 4296
refl 4274
law 4298
subst 4277 4273 4270 4297 4299
+ 3955 1
+ 17 1695
= 4301 4302
spec 3856 1146 3857
spec 4303 3425 4304
subst 4269 4274 4271 4300 4305
subst 4269 4271 4262 4272 4306
+ 3953 128
+ 3955 3075
= 4309 4301
refl 4308
law 4311
subst 4310 128 3425 3437 4312
+ 1 3075
= 4264 4314
refl 4263
law 4316
subst 4315 3923 3953 4093 4317
subst 4266 4308 4267 4313 4318
subst 4266 4267 4262 4307 4319
subst 4265 4263 4262 4320 4317
+ 4260 13
+ 142 1165
+ 5 17
+ 4323 4324
= 4325 1
+ 1 3953
+ 127 4327
+ 5 3955
+ 142 4329
= 4330 1
+ 127 3953
+ 1 4332
+ 142 3955
+ 5 4334
= 4335 8
+ 142 25
= 4337 3853
spec 3447 5 3448
spec 4338 1146 4339
refl 4333
law 4341
subst 4336 4332 4261 4340 4342
+ 142 8
= 4344 3880
spec 3447 1 3448
spec 4345 3953 4346
subst 4331 4333 4262 4343 4347
+ 1146 13
+ 127 4349
+ 1165 4324
+ 142 4351
= 4352 143
= 4351 1
+ 1 3923
+ 5 3925
= 4356 8
refl 4355
law 4358
subst 4357 3923 3953 4093 4359
spec 4288 5 4295
subst 4354 4355 4327 4360 4361
refl 4350
law 4363
subst 4353 4349 4327 4362 4364
+ 4323 1
+ 142 1695
= 4366 4367
+ 3923 1
= 4369 3444
all 4370
spec 23 127 550
spec 4371 1146 4372
spec 4368 13 4373
subst 4326 4350 4328 4365 4374
subst 4326 4328 4262 4348 4375
+ 4260 8
+ 4323 18
= 4378 4366
refl 4377
law 4380
subst 4379 8 13 3662 4381
+ 1 18
= 4255 4383
refl 4252
law 4385
subst 4384 4240 4260 4282 4386
subst 4259 4377 4322 4382 4387
subst 4259 4322 4262 4376 4388
subst 4259 4262 4263 4321 4389
subst 4258 128 17 3942 4390
subst 4256 3923 142 3932 4391
mp 4253 4254 4392
intro 4393
mp 4251 550 4394
intro 4395
gen 4396
mp 131 550 4397
intro 4398
dne 4399
mp 4245 550 4400
intro 4401
gen 4402
mp 146 550 4403
intro 4404
dne 4405
intro 4406
intro 4407
gen 4408
gen 4409
gen 4410
gen 4411
mp 160 4239 4412
intro 4413
= 4344 17
spec 1579 8 550
+ 1146 18
= 4417 1
= 4417 13
= 1 142
= 1 3826
refl 3075
law 4422
subst 4421 3075 127 550 4423
refl 127
law 4425
subst 4420 127 3075 4424 4426
+ 1 3870
+ 3826 5
= 1 4429
= 4429 1
+ 17 1146
+ 4432 5
= 4433 1
+ 5 2347
spec 32 142 3845
+ 17 3923
= 4437 25
+ 1 1146
= 1577 4439
spec 15 142 550
spec 4440 1 4441
refl 3880
law 4443
subst 4438 143 2347 4442 4444
+ 4432 1
+ 17 1577
= 4446 4447
spec 3856 142 3857
spec 4448 1 4449
subst 4434 3880 4435 4445 4450
subst 4434 4435 4428 4436 4451
= 4429 13
spec 4440 5 4441
refl 3076
law 4455
subst 4453 3075 3870 4454 4456
subst 4431 3879 4428 4452 4457
subst 4430 3076 4428 4458 4456
+ 142 13
+ 1146 4324
= 4461 1
+ 5 3826
= 4463 8
refl 4314
law 4465
subst 4464 3075 3870 4454 4466
all 4288
spec 34 142 550
spec 4468 1 4469
spec 3446 5 4470
subst 4462 4314 4428 4467 4471
= 4417 1577
refl 4344
law 4474
subst 4473 8 13 3662 4475
subst 4418 4460 4428 4472 4476
subst 4418 4428 3076 4459 4477
subst 4419 3075 127 4427 4478
subst 4418 128 17 3942 4479
mp 4415 4416 4480
intro 4481
mp 1581 550 4482
intro 4483
gen 4484
mp 131 550 4485
intro 4486
dne 4487
mp 3084 550 4488
intro 4489
gen 4490
mp 131 550 4491
intro 4492
dne 4493
intro 4494
intro 4495
gen 4496
gen 4497
gen 4498
mp 141 4414 4499
intro 4500
= 2000 1
spec 121 0 550
= 3135 1
subst 4504 5 1 550 3139
mp 4502 4503 4505
intro 4506
intro 4507
gen 4508
gen 4509
mp 126 4501 4510
intro 4511
= 1033 208
spec 115 51 550
= 1 6
subst 4515 208 231 2022 3608
subst 1998 231 208 4516 1995
mp 4513 4514 4517
intro 4518
gen 4519
mp 118 4512 4520
intro 4521
spec 110 1 550
spec 3 1 550
mp 3 4523 4524
intro 4525
gen 4526
mp 113 4522 4527
intro 4528
= 920 1
spec 105 0 550
mp 4530 4531 2004
intro 4532
gen 4533
mp 108 4529 4534
intro 4535
* 1 0
= 4537 0
spec 100 0 550
mul0 1
law 4540
mp 4538 4539 4541
intro 4542
gen 4543
mp 103 4536 4544
intro 4545
spec 95 1 550
mp 56 4547 2015
intro 4548
gen 4549
mp 98 4546 4550
intro 4551
spec 90 51 550
mp 53 4553 2688
intro 4554
gen 4555
mp 93 4552 4556
intro 4557
* 69 208
* 5 208
* 17 4560
= 4559 4561
imp 84 4562
all 4563
* 59 0
* 5 4537
= 4565 4566
ind 84
* 69 0
= 4569 1
* 5 0
= 3308 70
= 1 4571
refl 4537
law 4574
subst 4573 4537 0 4541 4575
refl 4571
law 4577
subst 4572 0 4537 4576 4578
= 1 3308
mul0 5
law 4581
subst 4580 4571 0 4582 4578
subst 662 4571 4566 4579 4583
mul0 59
law 4585
subst 4570 0 4566 4584 4586
mp 4567 4568 4587
* 1508 6
= 4589 1
+ 82 69
* 1508 5
+ 4592 1508
= 4593 1
+ 83 69
* 127 69
+ 4596 1508
= 4597 1
+ 59 5
* 17 4599
+ 69 17
* 127 4601
= 4602 328
* 17 6
= 1 4604
mulS 5 1
law 4606
refl 4560
law 4608
subst 4605 4560 4599 4607 4609
refl 4600
law 4611
subst 4603 4599 4560 4610 4612
= 1 4602
+ 69 1
* 127 4615
+ 4596 328
= 4616 4617
* 142 8
+ 1558 2175
= 4619 4620
all 4621
spec 74 17 550
spec 4622 59 4623
spec 4618 5 4624
subst 4614 4600 4595 4625 4612
subst 4598 4600 4561 4613 4626
+ 1 1508
= 4593 4628
refl 4591
law 4630
subst 4629 82 83 550 4631
subst 4594 4595 4561 4627 4632
mulS 69 1
law 4634
subst 4590 4591 4561 4633 4635
intro 4636
gen 4637
mp 4564 4588 4638
gen 4639
gen 4640
mp 87 4558 4641
intro 4642
+ 127 17
* 4644 5
= 4645 1
* 1 18
* 5 4644
= 4648 1
+ 1413 64
+ 2163 1410
= 4651 1
+ 70 64
+ 163 1410
= 4654 3259
spec 66 1 550
spec 65 5 4656
refl 4653
law 4658
subst 4655 64 59 4657 4659
+ 1 1410
= 4651 4661
spec 65 17 4656
refl 4650
law 4664
subst 4662 1413 70 4663 4665
subst 4652 4653 77 4660 4666
* 5 128
+ 2163 59
= 4668 4669
spec 73 17 2695
spec 4670 5 4671
subst 4649 4650 77 4667 4672
* 4644 1
* 1 4644
= 4674 4675
spec 66 18 550
spec 4676 1 4677
subst 4646 4647 77 4673 4678
gen 4679
gen 4680
gen 4681
mp 81 4643 4682
intro 4683
* 17 3632
* 17 208
+ 69 4686
= 4685 4687
imp 72 4688
all 4689
* 5 920
+ 59 4571
= 4691 4692
ind 72
* 17 2000
= 4695 1
= 69 1
+ 59 0
+ 69 0
= 4699 4615
refl 4698
law 4701
subst 4700 0 4571 4583 4702
= 1 4699
add0 59
law 4705
subst 4704 4698 59 4706 4702
subst 4697 4698 4692 4703 4707
= 4695 70
refl 4691
law 4710
subst 4709 920 1 2004 4711
subst 4696 59 4692 4708 4712
mp 4693 4694 4713
* 127 3646
= 4715 1
* 17 9
s 18
* 127 4718
= 4719 1
+ 68 17
* 127 18
+ 4722 127
= 4723 1
+ 71 17
+ 1508 163
+ 4726 127
= 4727 1
+ 70 17
+ 69 4729
+ 163 127
+ 1508 4731
= 4732 1509
* 127 6
= 1 4734
mulS 17 1
law 4736
refl 4686
law 4738
subst 4735 4686 4729 4737 4739
refl 4730
law 4741
subst 4733 4729 4686 4740 4742
+ 4726 1
+ 1508 3259
= 4744 4745
+ 1518 5
+ 4747 1
+ 1518 8
= 4748 4749
all 4750
spec 23 69 550
spec 4751 70 4752
spec 4746 17 4753
subst 4728 4730 4687 4743 4754
= 4723 3425
refl 4721
law 4757
subst 4756 68 71 550 4758
subst 4724 4725 4687 4755 4759
mulS 17 8
law 4761
subst 4720 4721 4687 4760 4762
= 4715 328
addS 5 1
law 4765
refl 4685
law 4767
subst 4764 3632 9 4766 4768
subst 4716 4717 4687 4763 4769
intro 4770
gen 4771
mp 4690 4714 4772
gen 4773
gen 4774
mp 75 4684 4775
intro 4776
* 208 5
= 4560 4778
imp 65 4779
all 4780
= 4537 48
ind 65
= 4571 1
subst 3244 48 0 3242 3246
subst 4784 0 48 4785 4541
mp 4782 4783 4786
= 4604 1
= 4601 1
+ 64 5
* 6 17
= 1 4791
spec 62 1 550
spec 61 5 4793
refl 4778
law 4795
subst 4792 4778 4790 4794 4796
= 4601 42
refl 4599
law 4799
subst 4798 59 64 550 4800
subst 4789 4790 4778 4797 4801
subst 4788 4599 4778 4802 4607
intro 4803
gen 4804
mp 4781 4787 4805
gen 4806
mp 67 4777 4807
intro 4808
* 6 208
+ 4560 208
= 4810 4811
imp 61 4812
all 4813
* 208 0
+ 4537 0
= 4815 4816
ind 61
* 6 0
= 4819 1
+ 4571 0
= 1 4821
add0 4537
law 4823
refl 4816
law 4825
subst 4822 4816 4537 4824 4826
subst 662 4537 4816 4827 4576
mul0 208
law 4829
subst 4820 0 4816 4828 4830
mp 4817 4818 4831
* 183 6
= 4833 1
+ 58 6
* 183 5
+ 4836 183
= 4837 1
+ 60 6
+ 69 5
+ 4840 183
= 4841 1
+ 60 5
s 4843
+ 4840 17
s 4845
= 4846 1
+ 4599 1
s 4848
+ 4601 5
s 4850
= 4851 1
+ 4599 208
+ 4601 6
= 4854 3634
refl 4853
law 4856
subst 4855 4599 4560 4610 4857
= 1 4854
addS 4599 1
law 4860
subst 4859 4853 4849 4861 4857
subst 4852 4853 4811 4858 4862
= 4846 208
+ 4840 1
+ 4615 5
= 4865 4866
+ 1508 5
+ 4868 1
+ 1509 5
= 4869 4870
all 4871
spec 29 59 550
spec 4872 1 4873
spec 4867 5 4874
refl 4844
law 4876
subst 4864 4843 4848 4875 4877
subst 4847 4849 4811 4863 4878
addS 60 5
law 4880
subst 4842 4844 4811 4879 4881
= 4837 3638
refl 4835
law 4884
subst 4883 58 60 550 4885
subst 4838 4839 4811 4882 4886
mulS 6 1
law 4888
subst 4834 4835 4811 4887 4889
intro 4890
gen 4891
mp 4814 4832 4892
gen 4893
mp 63 4809 4894
intro 4895
* 51 208
= 4897 208
imp 56 4898
all 4899
* 51 0
= 4901 0
ind 56
mul0 51
law 4904
mp 4902 4903 4905
* 51 6
= 4907 1
+ 55 51
+ 976 51
= 4910 1
+ 55 0
s 4912
+ 976 0
s 4914
= 4915 1
subst 2014 55 1 550 2017
= 4915 208
add0 55
law 4919
refl 4913
law 4921
subst 4918 4912 55 4920 4922
subst 4916 1984 208 4917 4923
addS 55 0
law 4925
subst 4911 4913 208 4924 4926
mulS 51 1
law 4928
subst 4908 4909 208 4927 4929
intro 4930
gen 4931
mp 4900 4906 4932
mp 57 4896 4933
intro 4934
= 2684 1
+ 4537 1
+ 4571 5
= 4938 1
= 4938 13
refl 4937
law 4941
subst 4940 4537 0 4541 4942
subst 4939 2 1 4524 4943
mulS 1 0
law 4945
subst 4936 4937 1 4944 4946
gen 4947
mp 54 4935 4948
intro 4949
* 0 208
= 4951 0
imp 49 4952
all 4953
= 342 0
ind 49
mp 4955 4956 2861
* 0 6
= 4958 1
+ 48 0
+ 3243 0
= 4961 1
add0 48
law 4963
subst 4962 48 0 550 4964
mulS 0 1
law 4966
subst 4959 4960 0 4965 4967
intro 4968
gen 4969
mp 4954 4957 4970
mp 50 4950 4971
intro 4972
= 128 25
= 127 17
imp 4974 4975
= 143 8
= 142 5
imp 4977 4978
all 4979
spec 40 17 550
spec 4980 5 4981
spec 4976 1 4982
= 150 1
= 3725 1
spec 14 5 1994
subst 4985 13 8 4986 550
subst 4984 42 8 4987 3768
mp 36 4983 4988
intro 4989
gen 4990
gen 4991
gen 4992
mp 47 4973 4993
intro 4994
+ 17 208
= 4996 3632
imp 4997 37
imp 38 4998
all 4999
= 2000 920
imp 5001 119
ind 38
subst 4504 920 1 2004 550
subst 1459 2000 1 5004 3653
intro 5005
mp 5002 5003 5006
= 3720 9
inj 25 8
law 5009
+ 127 6
= 5011 1
subst 5012 3632 9 4766 550
= 1 5011
addS 17 1
law 5015
refl 4996
law 5017
subst 5014 4996 3720 5016 5018
subst 3723 4996 9 5013 5019
mp 5008 5010 5020
mp 36 550 5021
intro 5022
intro 5023
gen 5024
mp 5000 5007 5025
gen 5026
gen 5027
mp 41 4995 5028
intro 5029
+ 127 18
= 5031 1
+ 4644 5
= 5033 1
+ 4324 1
+ 17 127
+ 5036 1
+ 17 128
= 5037 5038
spec 3856 17 3857
spec 5039 1 5040
= 5033 13
spec 3736 5 3737
refl 19
law 5044
subst 5042 18 4324 5043 5045
subst 5034 5035 31 5041 5046
= 1 5033
+ 4644 1
+ 127 25
= 5049 5050
= 3076 4344
all 5052
spec 23 17 550
spec 5053 5 5054
spec 5051 1 5055
subst 5048 19 20 5056 5045
subst 5032 19 31 5047 5057
gen 5058
gen 5059
gen 5060
mp 35 5030 5061
intro 5062
+ 17 13
+ 150 17
= 1 5065
spec 5053 1 5054
spec 3855 5 5067
refl 26
law 5069
subst 5066 26 5064 5068 5070
= 5031 128
refl 20
law 5073
subst 5072 8 13 3662 5074
subst 5032 5064 26 5071 5075
subst 5034 20 26 5076 5056
gen 5077
gen 5078
gen 5079
mp 30 5063 5080
intro 5081
+ 18 208
+ 17 3632
= 5083 5084
imp 21 5085
all 5086
+ 8 0
+ 5 920
= 5088 5089
ind 21
+ 18 0
= 5092 1
= 18 25
= 1 2000
refl 920
law 5096
subst 5095 920 1 2004 5097
refl 8
law 5099
subst 5094 1 920 5098 5100
add0 8
law 5102
subst 5093 8 5089 5101 5103
mp 5090 5091 5104
+ 4644 6
= 5106 1
s 19
s 5033
= 5109 1
s 20
s 5031
= 5112 1
+ 17 9
+ 127 4718
= 5115 128
= 1 3646
subst 5117 3632 9 4766 3693
refl 5114
law 5119
subst 5116 9 3632 5118 5120
= 1 5115
addS 17 8
law 5123
subst 5122 5114 5111 5124 5120
subst 5113 5114 5084 5121 5125
= 5109 208
refl 5108
law 5128
subst 5127 19 20 550 5129
subst 5110 5111 5084 5126 5130
addS 18 1
law 5132
subst 5107 5108 5084 5131 5133
intro 5134
gen 5135
mp 5087 5105 5136
gen 5137
gen 5138
mp 24 5082 5139
intro 5140
+ 208 5
= 3632 5142
imp 14 5143
all 5144
= 920 2
ind 14
+ 0 5
= 1 5148
refl 2
law 5150
subst 5149 2 1 4524 5151
subst 4502 1 2 5152 2004
mp 5146 5147 5153
= 4718 1
s 13
+ 6 17
= 1 5157
spec 11 1 550
spec 10 5 5159
refl 5142
law 5161
subst 5158 5142 5156 5160 5162
= 4718 208
refl 9
law 5165
subst 5164 8 13 550 5166
subst 5155 5156 5142 5163 5167
subst 3647 9 5142 5168 4766
intro 5169
gen 5170
mp 5145 5154 5171
gen 5172
mp 16 5141 5173
intro 5174
+ 6 208
s 3632
= 5176 5177
imp 10 5178
all 5179
+ 208 0
= 5181 1999
ind 10
+ 6 0
= 5184 1
subst 3585 1 920 5098 3608
add0 208
law 5187
subst 5185 208 1999 5186 5188
mp 5182 5183 5189
+ 183 6
= 5191 1
s 7
s 3648
= 5194 1
s 9
s 4718
= 5197 208
refl 5196
law 5199
subst 5198 9 3632 5118 5200
= 5194 208
refl 5193
law 5203
subst 5202 7 9 550 5204
subst 5195 5196 5177 5201 5205
addS 6 1
law 5207
subst 5192 5193 5177 5206 5208
intro 5209
gen 5210
mp 5180 5190 5211
gen 5212
mp 12 5175 5213
intro 5214
+ 0 208
= 5216 208
imp 3 5217
all 5218
= 2856 0
ind 3
mp 5220 5221 2858
+ 0 6
= 5223 1
s 2
s 5148
= 5226 208
refl 5225
law 5228
subst 5227 2 1 550 5229
addS 0 1
law 5231
subst 5224 5225 208 5230 5232
intro 5233
gen 5234
mp 5219 5222 5235
mp 4 5215 5236"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 19
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 19 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((n0 = (Nat.succ 0)) → (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → (((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False))) → (n0 = (Nat.succ 0))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = (Nat.succ 0)) → (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))) ∧ ((∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False))) → (n0 = (Nat.succ 0))))) :=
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
