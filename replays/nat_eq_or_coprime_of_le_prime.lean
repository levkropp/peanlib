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
  peanis_table% "v n1
z
= 0 1
bot
imp 2 3
v n2
v n0
+ 5 6
= 7 0
imp 8 3
all 9
imp 10 3
s 1
s 12
+ 13 6
= 14 0
imp 15 3
all 16
imp 17 3
* 0 6
= 19 5
imp 20 3
all 21
imp 22 3
= 6 12
imp 24 3
= 6 0
imp 25 26
imp 23 27
all 28
imp 29 3
imp 18 30
imp 31 3
imp 26 3
v n3
= 19 34
imp 35 3
all 36
imp 37 3
imp 38 24
imp 23 39
all 40
imp 33 41
imp 32 42
imp 11 43
imp 4 44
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
* 122 17
+ 128 1
* 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
= 7 5
imp 141 89
all 142
imp 143 89
imp 144 89
all 145
= 1 0
imp 147 89
s 1
= 5 149
imp 150 89
all 151
imp 152 89
imp 148 153
all 154
imp 99 89
s 17
+ 157 1
= 158 5
imp 159 89
all 160
imp 161 89
imp 156 162
imp 103 163
all 164
all 165
+ 51 1
= 167 5
imp 168 89
all 169
imp 170 89
= 25 69
imp 172 89
all 173
imp 174 89
imp 171 175
all 176
all 177
= 70 5
imp 179 89
all 180
imp 181 89
imp 148 103
imp 182 183
all 184
all 185
= 5 0
imp 187 89
s 51
+ 189 1
= 190 5
imp 191 89
all 192
imp 193 89
= 59 17
imp 195 89
all 196
imp 197 89
= 1 51
imp 199 89
= 1 5
imp 200 201
imp 198 202
all 203
imp 204 89
imp 194 205
imp 206 89
= 59 107
imp 208 89
all 209
imp 210 89
imp 211 199
imp 198 212
all 213
imp 207 214
imp 162 215
imp 188 216
all 217
all 218
= 17 0
imp 220 89
s 107
+ 222 1
= 223 5
imp 224 89
all 225
imp 226 89
= 59 122
imp 228 89
all 229
imp 230 89
imp 231 199
imp 198 232
all 233
imp 207 234
imp 227 235
imp 221 236
hyp
spec 218 5 238
spec 237 1 239
mp 188 240 238
= 17 1
imp 242 89
imp 243 227
imp 116 244
spec 165 5 238
spec 245 1 246
mp 103 247 238
= 1 17
refl 5
law 250
subst 249 5 1 238 251
mp 201 238 252
intro 253
mp 156 248 254
mp 162 241 255
mp 207 256 238
intro 257
intro 258
intro 259
intro 260
gen 261
gen 262
intro 263
= 70 107
imp 265 89
all 266
imp 267 89
= 223 107
imp 269 89
all 270
imp 271 89
spec 145 17 238
= 25 107
imp 274 89
all 275
imp 276 89
= 223 17
imp 278 89
all 279
imp 280 89
s 122
+ 282 1
= 283 107
imp 284 89
all 285
imp 286 89
= 283 5
imp 288 89
all 289
imp 290 89
imp 116 291
imp 287 292
v n5
s 294
+ 295 1
= 296 17
imp 297 89
all 298
imp 299 89
= 296 5
imp 301 89
all 302
imp 303 89
imp 103 304
imp 300 305
all 306
spec 120 157 238
spec 307 5 308
spec 293 17 309
mp 281 310 238
* 107 1
= 312 5
imp 313 89
all 314
imp 315 89
imp 148 116
imp 316 317
spec 185 5 238
spec 318 17 319
mp 268 320 238
mp 221 321 238
mp 277 311 322
mp 272 273 323
intro 324
imp 200 249
imp 211 326
= 190 17
imp 328 89
all 329
imp 330 89
all 327
imp 332 89
imp 331 333
mp 332 238 238
intro 335
intro 336
mp 334 238 337
intro 338
dne 339
spec 327 1 340
mp 198 341 238
mp 200 342 238
subst 231 1 5 343 238
mp 268 325 344
intro 345
dne 346
intro 347
intro 348
gen 349
intro 350
intro 351
intro 352
gen 353
gen 354
mp 219 264 355
intro 356
+ 130 1
= 358 17
imp 359 89
all 360
imp 361 89
= 108 130
imp 363 89
all 364
imp 365 89
= 123 128
imp 367 89
all 368
imp 369 89
= 129 5
imp 371 89
all 372
imp 373 89
= 123 5
imp 375 89
all 376
imp 377 89
imp 374 378
imp 370 379
+ 294 1
= 381 17
imp 382 89
all 383
imp 384 89
= 381 5
imp 386 89
all 387
imp 388 89
imp 103 389
imp 385 390
all 391
spec 120 17 238
spec 392 70 393
spec 380 5 394
* 122 5
= 123 396
imp 397 89
all 398
imp 399 89
imp 171 400
spec 177 17 238
spec 401 1 402
= 0 1
imp 404 89
imp 405 171
imp 97 406
spec 165 0 238
spec 407 1 408
spec 97 1 238
mp 97 409 410
refl 0
law 412
subst 147 0 1 238 413
mp 147 238 414
intro 415
mp 405 411 416
mp 171 403 417
mp 366 395 418
= 130 1
imp 420 374
spec 105 70 238
spec 421 5 422
mp 179 423 238
mp 362 419 424
intro 425
* 17 0
mul0 17
law 428
= 130 312
refl 70
law 431
subst 430 1 0 238 432
subst 420 427 0 429 433
= 1 130
subst 435 70 5 238 432
subst 242 70 0 434 436
mp 187 238 437
intro 438
mp 148 426 439
mp 112 238 440
intro 441
gen 442
mp 181 238 443
intro 444
dne 445
intro 446
intro 447
gen 448
gen 449
mp 186 357 450
intro 451
* 17 51
+ 453 1
= 454 69
imp 455 89
all 456
imp 457 89
= 25 453
imp 459 89
all 460
imp 461 89
* 107 51
= 108 463
imp 464 89
all 465
imp 466 89
+ 463 1
= 468 5
imp 469 89
all 470
imp 471 89
imp 472 116
imp 467 473
= 123 17
imp 475 89
all 476
imp 477 89
imp 103 378
imp 478 479
all 480
* 5 51
spec 120 5 238
spec 481 482 483
spec 474 59 484
= 5 482
imp 242 116
spec 105 5 238
spec 487 482 488
= 1 453
spec 53 5 238
refl 482
law 492
subst 490 482 5 491 493
mp 486 489 494
mp 462 485 495
= 25 17
imp 497 89
all 498
imp 499 89
= 108 107
imp 501 89
all 502
imp 503 89
= 468 130
imp 505 89
all 506
imp 507 89
imp 171 508
imp 504 509
= 123 122
imp 511 89
all 512
imp 513 89
= 129 396
imp 515 89
all 516
imp 517 89
imp 103 518
imp 514 519
all 520
= 381 107
imp 522 89
all 523
imp 524 89
* 294 17
+ 526 1
= 527 130
imp 528 89
all 529
imp 530 89
imp 103 531
imp 525 532
all 533
all 534
spec 139 5 238
spec 535 5 536
spec 521 51 537
spec 510 1 538
spec 92 5 238
mp 500 539 540
mp 171 541 238
mp 458 496 542
intro 543
gen 544
gen 545
mp 178 452 546
intro 547
spec 154 1 238
mp 148 549 238
spec 285 1 238
+ 282 5
= 552 1
+ 107 5
= 1 107
+ 122 17
= 1 556
refl 554
law 558
subst 557 554 17 238 559
refl 17
law 561
subst 555 17 554 560 562
= 552 123
subst 249 5 149 238 251
+ 1 107
+ 51 566
+ 107 149
+ 122 6
= 1 569
= 569 1
+ 107 167
+ 51 5
+ 122 573
= 574 1
+ 51 108
+ 122 5
+ 51 577
= 578 167
+ 1 122
= 123 580
spec 15 107 238
spec 581 1 582
refl 576
law 584
subst 579 108 566 583 585
+ 122 167
+ 51 123
= 587 588
+ 294 8
+ 5 381
= 590 591
all 592
spec 34 107 238
spec 593 51 594
spec 589 1 595
subst 575 576 567 586 596
= 569 123
= 6 1
+ 1 51
spec 15 1 238
spec 14 51 601
+ 5 51
= 1 603
= 603 1
+ 1 0
s 606
+ 5 0
s 608
= 609 149
add0 1
law 611
refl 607
law 613
subst 610 606 1 612 614
addS 1 0
law 616
subst 605 607 149 615 617
refl 600
law 619
subst 604 600 149 618 620
subst 599 600 167 602 621
refl 568
law 623
subst 598 149 167 622 624
subst 571 572 567 597 625
subst 570 568 567 626 624
+ 51 107
+ 628 1
+ 51 122
+ 630 5
= 631 1
+ 630 1
= 633 588
+ 573 1
+ 51 8
= 635 636
all 637
spec 23 51 238
spec 638 107 639
spec 634 1 640
subst 632 576 567 586 641
= 552 13
= 282 1
+ 107 51
spec 581 51 582
+ 122 51
= 1 647
= 647 1
+ 107 0
s 650
+ 122 0
s 652
= 653 149
add0 107
law 655
refl 651
law 657
subst 654 650 107 656 658
addS 107 0
law 660
subst 649 651 222 659 661
refl 645
law 663
subst 648 645 222 662 664
subst 644 645 628 646 665
refl 223
law 667
subst 643 222 628 666 668
subst 553 629 567 642 669
subst 553 567 568 627 670
subst 564 149 5 565 671
subst 553 554 17 563 672
mp 278 551 673
intro 674
mp 287 238 675
intro 676
gen 677
mp 152 550 678
intro 679
dne 680
mp 281 238 681
intro 682
= 107 1
= 107 108
refl 1
law 686
subst 201 1 0 238 687
= 1 650
+ 17 0
add0 17
law 691
refl 690
law 693
subst 689 690 17 692 694
subst 685 0 1 688 695
subst 684 25 5 238 696
mp 37 238 697
intro 698
dne 699
mp 281 238 700
intro 701
mp 148 683 702
intro 703
dne 704
mp 281 238 705
intro 706
gen 707
mp 102 238 708
intro 709
dne 710
intro 711
intro 712
gen 713
gen 714
mp 166 548 715
intro 716
= 149 0
imp 718 89
= 6 149
imp 720 89
all 721
imp 722 89
imp 719 723
imp 154 724
all 725
= 0 0
imp 727 89
= 0 149
imp 729 89
all 730
imp 731 89
imp 728 732
ind 154
mp 727 238 413
intro 735
dne 736
intro 737
mp 733 734 738
= 149 149
spec 721 1 238
refl 149
law 742
mp 740 741 743
intro 744
intro 745
intro 746
gen 747
mp 726 739 748
mp 155 717 749
intro 750
nz 1
law 752
+ 5 149
= 754 608
+ 1 6
= 756 606
= 6 0
imp 757 758
+ 1 157
= 760 13
= 157 5
imp 761 762
all 763
spec 46 149 238
spec 764 0 765
spec 759 5 766
+ 17 6
= 768 1
+ 157 5
= 770 1
= 1 690
add0 5
law 773
refl 608
law 775
subst 772 608 5 774 776
subst 771 5 608 777 238
+ 51 13
= 1 770
+ 51 17
+ 781 5
= 782 1
+ 51 18
= 784 167
= 25 42
spec 15 5 238
spec 786 1 787
refl 636
law 789
subst 785 8 13 788 790
+ 781 1
+ 51 25
= 792 793
spec 638 5 639
spec 794 1 795
subst 783 636 779 791 796
= 770 13
= 157 1
spec 786 51 787
+ 17 51
= 1 801
= 801 1
s 690
= 804 149
refl 609
law 806
subst 805 608 5 774 807
addS 5 0
law 809
subst 803 609 6 808 810
refl 603
law 812
subst 802 603 6 811 813
subst 799 603 573 800 814
refl 7
law 816
subst 798 6 573 815 817
subst 771 635 779 797 818
subst 780 7 779 819 817
+ 5 167
+ 17 573
= 822 1
+ 17 167
= 824 793
+ 107 8
+ 5 108
= 826 827
all 828
spec 34 5 238
spec 829 51 830
spec 825 1 831
subst 823 636 779 791 832
= 768 25
refl 754
law 835
subst 834 149 167 622 836
subst 769 821 779 833 837
subst 769 779 7 820 838
subst 769 7 608 778 839
mp 755 767 840
mp 718 753 841
mp 89 238 842
intro 843
gen 844
mp 143 238 845
intro 846
dne 847
intro 848
gen 849
mp 146 751 850
intro 851
* 294 107
+ 853 1
= 854 128
imp 855 89
all 856
imp 857 89
v n6
* 859 122
+ 860 1
= 861 853
imp 862 89
all 863
imp 864 89
* 5 107
* 122 1
+ 866 867
+ 853 868
= 869 128
spec 863 868 238
* 17 122
+ 872 64
+ 860 873
* 1 107
= 874 875
+ 294 5
= 1 294
+ 859 17
= 1 879
refl 877
law 881
subst 880 877 122 238 882
refl 122
law 884
subst 878 122 877 883 885
* 879 5
+ 872 887
+ 860 888
* 879 1
= 889 890
= 1 577
refl 108
law 893
subst 892 108 17 238 894
subst 555 17 108 895 562
= 889 1
* 1 294
* 107 294
+ 866 899
+ 898 900
+ 64 901
* 877 108
* 879 577
= 1 904
= 904 1
+ 5 294
* 907 566
+ 17 859
+ 5 122
* 909 910
= 911 1
+ 64 866
+ 898 899
+ 913 914
* 5 17
+ 916 872
* 5 859
* 122 859
+ 918 919
+ 917 920
= 921 1
+ 866 914
+ 64 923
+ 872 920
+ 916 925
+ 916 1
= 926 927
+ 918 1
+ 872 929
+ 872 1
+ 918 931
= 930 932
+ 899 8
+ 899 1
+ 5 935
= 934 936
all 937
spec 34 866 238
spec 938 898 939
spec 933 899 940
refl 924
law 942
subst 928 923 901 941 943
+ 917 1
+ 916 931
= 945 946
* 17 107
+ 948 5
+ 949 1
+ 948 8
= 950 951
all 952
spec 23 64 238
spec 953 866 954
spec 947 914 955
subst 922 924 902 944 956
* 5 566
* 294 566
+ 958 959
* 17 910
* 859 910
+ 961 962
= 963 1
+ 913 959
+ 917 962
= 966 945
= 962 1
* 294 1
+ 969 853
* 859 5
+ 971 860
= 972 1
+ 898 853
+ 918 860
= 975 929
* 859 1
* 1 859
= 977 978
spec 66 294 238
spec 979 107 980
refl 974
law 982
subst 976 853 899 981 983
+ 1 860
= 972 985
spec 979 1 980
refl 970
law 988
subst 986 969 898 987 989
subst 973 974 914 984 990
* 859 8
+ 971 977
= 992 993
v n7
* 995 8
* 995 5
* 995 1
+ 997 998
= 996 999
all 1000
spec 74 294 238
spec 1001 1 1002
spec 994 107 1003
subst 968 970 914 991 1004
refl 965
law 1006
subst 967 959 914 1005 1007
+ 1 962
= 963 1009
= 961 1
+ 59 866
+ 69 872
+ 1 872
= 1013 1014
* 1 17
= 70 1016
spec 66 5 238
spec 1017 1 1018
refl 1012
law 1020
subst 1015 59 64 1019 1021
* 107 8
+ 130 312
= 1023 1024
all 1025
spec 74 5 238
spec 1026 1 1027
spec 72 107 1028
subst 1011 1012 913 1022 1029
refl 960
law 1031
subst 1010 958 913 1030 1032
subst 964 965 915 1008 1033
* 909 1
+ 70 977
= 1035 1036
* 554 1
+ 312 59
= 1038 1039
all 1040
spec 80 5 238
spec 1041 294 1042
spec 1037 566 1043
subst 912 960 915 1034 1044
subst 912 915 902 957 1045
* 907 108
* 909 577
= 1048 1035
refl 1047
law 1050
subst 1049 108 566 583 1051
* 1 577
= 904 1053
+ 859 1
+ 1 859
= 1055 1056
spec 15 294 238
spec 1057 5 1058
refl 903
law 1060
subst 1054 877 907 1059 1061
subst 906 1047 908 1052 1062
subst 906 908 902 1046 1063
subst 905 903 902 1064 1061
+ 898 866
+ 64 1066
+ 899 1067
+ 918 872
+ 916 1069
+ 919 1070
= 1071 1
+ 899 1066
+ 64 1073
+ 919 1069
+ 916 1075
= 1076 927
= 1075 1
+ 899 866
+ 898 1079
+ 919 872
+ 918 1081
= 1082 929
+ 919 1
+ 1 919
= 1084 1085
spec 15 899 238
spec 1086 866 1087
refl 1080
law 1089
subst 1083 1079 900 1088 1090
+ 919 929
+ 918 1084
= 1092 1093
* 294 995
+ 1095 8
+ 1095 1
+ 5 1097
= 1096 1098
all 1099
spec 34 899 238
spec 1100 898 1101
spec 1094 866 1102
subst 1078 1080 901 1091 1103
refl 1074
law 1105
subst 1077 1073 901 1104 1106
+ 919 927
+ 916 1084
= 1108 1109
spec 1100 64 1101
spec 1110 1066 1111
subst 1072 1074 902 1107 1112
* 877 1
+ 866 1114
+ 899 1115
+ 919 888
= 1117 1084
= 888 1
+ 64 898
+ 866 1120
+ 916 918
+ 872 1122
= 1123 1
+ 866 898
+ 64 1125
+ 872 918
+ 916 1127
= 1128 927
= 931 1014
spec 15 866 238
spec 1130 898 1131
refl 1126
law 1133
subst 1129 1125 1066 1132 1134
+ 872 927
= 1136 946
spec 938 64 939
spec 1137 898 1138
subst 1124 1126 1067 1135 1139
= 888 931
= 887 1
* 907 1
* 909 5
= 1144 1
+ 59 969
+ 69 971
= 1147 1
+ 64 969
+ 916 971
= 1150 927
refl 1149
law 1152
subst 1151 969 898 987 1153
+ 1 971
= 1147 1155
refl 1146
law 1157
subst 1156 59 64 1019 1158
subst 1148 1149 1120 1154 1159
spec 1037 1 1043
subst 1145 1146 1120 1160 1161
= 887 64
refl 1114
law 1164
subst 1163 877 907 1059 1165
subst 1142 1143 1120 1162 1166
refl 1115
law 1168
subst 1141 1114 1120 1167 1169
subst 1119 1121 1067 1140 1170
refl 1116
law 1172
subst 1118 1115 1067 1171 1173
+ 1 888
= 889 1175
+ 853 1115
refl 1177
law 1178
subst 1176 853 899 981 1179
subst 897 1116 1068 1174 1180
subst 897 1068 902 1113 1181
subst 897 902 903 1065 1182
subst 891 108 17 896 1183
subst 876 877 122 886 1184
mp 870 871 1185
intro 1186
mp 865 238 1187
intro 1188
gen 1189
mp 111 238 1190
intro 1191
dne 1192
mp 858 238 1193
intro 1194
gen 1195
mp 126 238 1196
intro 1197
dne 1198
intro 1199
intro 1200
gen 1201
gen 1202
gen 1203
gen 1204
mp 140 852 1205
intro 1206
+ 122 8
= 1208 17
spec 523 8 238
+ 294 18
= 1211 1
= 1211 13
= 1 122
+ 294 17
= 1 1215
refl 577
law 1217
subst 1216 577 107 238 1218
refl 107
law 1220
subst 1214 107 577 1219 1221
+ 1 910
+ 577 1
+ 1215 5
= 1 1225
= 1225 1
+ 910 1
+ 17 294
+ 1229 5
= 1230 1
+ 5 580
spec 829 1 830
spec 32 122 1233
+ 5 123
+ 17 877
= 1236 25
+ 1 294
= 381 1238
spec 15 122 238
spec 1239 1 1240
refl 1235
law 1242
subst 1237 123 580 1241 1243
+ 1229 1
+ 17 381
= 1245 1246
+ 554 1
= 1248 826
all 1249
spec 23 5 238
spec 1250 122 1251
spec 1247 1 1252
subst 1231 1235 1232 1244 1253
subst 1231 1232 1223 1234 1254
= 1225 13
spec 1239 5 1240
refl 1224
law 1258
subst 1256 577 910 1257 1259
subst 1227 1228 1223 1255 1260
subst 1226 1224 1223 1261 1259
+ 122 13
+ 5 17
+ 294 1264
= 1265 1
+ 1 577
+ 5 1215
= 1268 8
refl 1267
law 1270
subst 1269 577 910 1257 1271
+ 859 8
+ 5 1055
= 1273 1274
all 1275
spec 34 122 238
spec 1276 1 1277
spec 592 5 1278
subst 1266 1267 1223 1272 1279
= 1211 381
refl 1208
law 1282
subst 1281 8 13 788 1283
subst 1212 1263 1223 1280 1284
subst 1212 1223 1224 1262 1285
subst 1213 577 107 1222 1286
subst 1212 108 17 896 1287
mp 1209 1210 1288
intro 1289
mp 525 238 1290
intro 1291
gen 1292
mp 111 238 1293
intro 1294
dne 1295
mp 478 238 1296
intro 1297
gen 1298
mp 111 238 1299
intro 1300
dne 1301
intro 1302
intro 1303
gen 1304
gen 1305
gen 1306
mp 121 1207 1307
intro 1308
= 608 1
spec 101 0 238
= 690 1
subst 1312 5 1 238 774
mp 1310 1311 1313
intro 1314
intro 1315
gen 1316
gen 1317
mp 106 1309 1318
intro 1319
spec 95 1 238
spec 3 1 238
mp 3 1321 1322
intro 1323
gen 1324
mp 98 1320 1325
intro 1326
= 606 1
spec 90 0 238
mp 1328 1329 612
intro 1330
gen 1331
mp 93 1327 1332
intro 1333
* 69 149
* 5 149
* 17 1336
= 1335 1337
imp 84 1338
all 1339
* 59 0
* 1 0
* 5 1342
= 1341 1343
ind 84
* 69 0
= 1346 1
* 5 0
= 427 70
= 1 1348
mul0 1
law 1351
refl 1342
law 1353
subst 1350 1342 0 1352 1354
refl 1348
law 1356
subst 1349 0 1342 1355 1357
= 1 427
mul0 5
law 1360
subst 1359 1348 0 1361 1357
subst 404 1348 1343 1358 1362
mul0 59
law 1364
subst 1347 0 1343 1363 1365
mp 1344 1345 1366
* 107 17
* 1368 6
= 1369 1
+ 82 69
* 1368 5
+ 1372 1368
= 1373 1
+ 83 69
* 107 69
+ 1376 1368
= 1377 1
+ 59 5
* 17 1379
+ 69 17
* 107 1381
= 1382 312
* 17 6
= 1 1384
mulS 5 1
law 1386
refl 1336
law 1388
subst 1385 1336 1379 1387 1389
refl 1380
law 1391
subst 1383 1379 1336 1390 1392
= 1 1382
+ 69 1
* 107 1395
+ 1376 312
= 1396 1397
* 122 8
+ 396 867
= 1399 1400
all 1401
spec 74 17 238
spec 1402 59 1403
spec 1398 5 1404
subst 1394 1380 1375 1405 1392
subst 1378 1380 1337 1393 1406
+ 1 1368
= 1373 1408
refl 1371
law 1410
subst 1409 82 83 238 1411
subst 1374 1375 1337 1407 1412
mulS 69 1
law 1414
subst 1370 1371 1337 1413 1415
intro 1416
gen 1417
mp 1340 1367 1418
gen 1419
gen 1420
mp 87 1334 1421
intro 1422
+ 107 17
* 1424 5
= 1425 1
* 1 18
* 5 1424
= 1428 1
+ 1016 64
+ 866 916
= 1431 1
+ 70 64
+ 130 916
= 1434 358
spec 66 1 238
spec 65 5 1436
refl 1433
law 1438
subst 1435 64 59 1437 1439
+ 1 916
= 1431 1441
spec 65 17 1436
refl 1430
law 1444
subst 1442 1016 70 1443 1445
subst 1432 1433 77 1440 1446
* 5 108
+ 866 59
= 1448 1449
spec 74 1 238
spec 73 17 1451
spec 1450 5 1452
subst 1429 1430 77 1447 1453
* 1424 1
* 1 1424
= 1455 1456
spec 66 18 238
spec 1457 1 1458
subst 1426 1427 77 1454 1459
gen 1460
gen 1461
gen 1462
mp 81 1423 1463
intro 1464
* 17 754
* 17 149
+ 69 1467
= 1466 1468
imp 72 1469
all 1470
* 5 606
+ 59 1348
= 1472 1473
ind 72
* 17 608
= 1476 1
= 69 1
+ 59 0
+ 69 0
= 1480 1395
refl 1479
law 1482
subst 1481 0 1348 1362 1483
= 1 1480
add0 59
law 1486
subst 1485 1479 59 1487 1483
subst 1478 1479 1473 1484 1488
= 1476 70
refl 1472
law 1491
subst 1490 606 1 612 1492
subst 1477 59 1473 1489 1493
mp 1474 1475 1494
* 107 768
= 1496 1
* 17 9
s 18
* 107 1499
= 1500 1
+ 68 17
* 107 18
+ 1503 107
= 1504 1
+ 71 17
+ 1368 130
+ 1507 107
= 1508 1
+ 70 17
+ 69 1510
+ 130 107
+ 1368 1512
+ 1368 1
= 1513 1514
* 107 6
= 1 1516
mulS 17 1
law 1518
refl 1467
law 1520
subst 1517 1467 1510 1519 1521
refl 1511
law 1523
subst 1515 1510 1467 1522 1524
+ 1507 1
+ 1368 358
= 1526 1527
* 122 107
+ 1529 5
+ 1530 1
+ 1529 8
= 1531 1532
all 1533
spec 23 69 238
spec 1534 70 1535
spec 1528 17 1536
subst 1509 1511 1468 1525 1537
= 1504 566
refl 1502
law 1540
subst 1539 68 71 238 1541
subst 1505 1506 1468 1538 1542
mulS 17 8
law 1544
subst 1501 1502 1468 1543 1545
= 1496 312
addS 5 1
law 1548
refl 1466
law 1550
subst 1547 754 9 1549 1551
subst 1497 1498 1468 1546 1552
intro 1553
gen 1554
mp 1471 1495 1555
gen 1556
gen 1557
mp 75 1465 1558
intro 1559
* 149 5
= 1336 1561
imp 65 1562
all 1563
= 1342 48
ind 65
= 1348 1
* 0 5
= 1 1568
spec 49 1 238
refl 48
law 1571
subst 1569 48 0 1570 1572
subst 1567 0 48 1573 1352
mp 1565 1566 1574
= 1384 1
= 1381 1
+ 64 5
* 6 17
= 1 1579
spec 62 1 238
spec 61 5 1581
refl 1561
law 1583
subst 1580 1561 1578 1582 1584
= 1381 42
refl 1379
law 1587
subst 1586 59 64 238 1588
subst 1577 1578 1561 1585 1589
subst 1576 1379 1561 1590 1387
intro 1591
gen 1592
mp 1564 1575 1593
gen 1594
mp 67 1560 1595
intro 1596
* 6 149
+ 1336 149
= 1598 1599
imp 61 1600
all 1601
* 149 0
+ 1342 0
= 1603 1604
ind 61
* 6 0
= 1607 1
+ 1348 0
= 1 1609
add0 1342
law 1611
refl 1604
law 1613
subst 1610 1604 1342 1612 1614
subst 404 1342 1604 1615 1355
mul0 149
law 1617
subst 1608 0 1604 1616 1618
mp 1605 1606 1619
* 157 6
= 1621 1
+ 58 6
* 157 5
+ 1624 157
= 1625 1
+ 60 6
+ 69 5
+ 1628 157
= 1629 1
+ 60 5
s 1631
+ 1628 17
s 1633
= 1634 1
+ 1379 1
s 1636
+ 1381 5
s 1638
= 1639 1
+ 1379 149
+ 1381 6
= 1642 756
refl 1641
law 1644
subst 1643 1379 1336 1390 1645
= 1 1642
addS 1379 1
law 1648
subst 1647 1641 1637 1649 1645
subst 1640 1641 1599 1646 1650
= 1634 149
+ 1628 1
+ 1395 5
= 1653 1654
+ 1368 5
+ 1656 1
+ 1514 5
= 1657 1658
all 1659
spec 29 59 238
spec 1660 1 1661
spec 1655 5 1662
refl 1632
law 1664
subst 1652 1631 1636 1663 1665
subst 1635 1637 1599 1651 1666
addS 60 5
law 1668
subst 1630 1632 1599 1667 1669
= 1625 760
refl 1623
law 1672
subst 1671 58 60 238 1673
subst 1626 1627 1599 1670 1674
mulS 6 1
law 1676
subst 1622 1623 1599 1675 1677
intro 1678
gen 1679
mp 1602 1620 1680
gen 1681
mp 63 1597 1682
intro 1683
* 51 149
= 1685 149
imp 56 1686
all 1687
* 51 0
= 1689 0
ind 56
mul0 51
law 1692
mp 1690 1691 1693
* 51 6
= 1695 1
+ 55 51
* 51 5
+ 1698 51
= 1699 1
+ 55 0
s 1701
+ 1698 0
s 1703
= 1704 1
s 55
s 1698
= 1707 149
refl 1706
law 1709
subst 1708 55 1 238 1710
= 1704 149
add0 55
law 1713
refl 1702
law 1715
subst 1712 1701 55 1714 1716
subst 1705 1706 149 1711 1717
addS 55 0
law 1719
subst 1700 1702 149 1718 1720
mulS 51 1
law 1722
subst 1696 1697 149 1721 1723
intro 1724
gen 1725
mp 1688 1694 1726
mp 57 1684 1727
intro 1728
= 482 1
+ 1342 1
+ 1348 5
= 1732 1
= 1732 13
refl 1731
law 1735
subst 1734 1342 0 1352 1736
subst 1733 2 1 1322 1737
mulS 1 0
law 1739
subst 1730 1731 1 1738 1740
gen 1741
mp 54 1729 1742
intro 1743
* 0 149
= 1745 0
imp 49 1746
all 1747
* 0 0
= 1749 0
ind 49
mul0 0
law 1752
mp 1750 1751 1753
* 0 6
= 1755 1
+ 48 0
+ 1568 0
= 1758 1
add0 48
law 1760
subst 1759 48 0 238 1761
mulS 0 1
law 1763
subst 1756 1757 0 1762 1764
intro 1765
gen 1766
mp 1748 1754 1767
mp 50 1744 1768
intro 1769
= 108 25
= 107 17
imp 1771 1772
= 123 8
= 122 5
imp 1774 1775
all 1776
spec 40 17 238
spec 1777 5 1778
spec 1773 1 1779
= 554 1
+ 5 107
= 1782 1
spec 14 5 601
subst 1783 13 8 1784 238
= 108 566
spec 15 17 238
spec 1786 1 1787
subst 1781 42 8 1785 1788
mp 36 1780 1789
intro 1790
gen 1791
gen 1792
gen 1793
mp 47 1770 1794
intro 1795
+ 17 149
= 1797 754
imp 1798 37
imp 38 1799
all 1800
= 608 606
imp 1802 99
ind 38
subst 1312 606 1 612 238
subst 242 608 1 1805 777
intro 1806
mp 1803 1804 1807
s 25
= 1809 9
inj 25 8
law 1811
s 554
= 1813 1
+ 107 6
= 1815 1
subst 1816 754 9 1549 238
= 1 1815
addS 17 1
law 1819
refl 1797
law 1821
subst 1818 1797 1809 1820 1822
subst 1814 1797 9 1817 1823
mp 1810 1812 1824
mp 36 238 1825
intro 1826
intro 1827
gen 1828
mp 1801 1808 1829
gen 1830
gen 1831
mp 41 1796 1832
intro 1833
+ 107 18
= 1835 1
+ 1424 5
= 1837 1
+ 1264 1
+ 17 107
+ 1840 1
+ 17 108
= 1841 1842
spec 1250 17 1251
spec 1843 1 1844
= 1837 13
spec 1786 5 1787
refl 19
law 1848
subst 1846 18 1264 1847 1849
subst 1838 1839 31 1845 1850
= 1 1837
+ 1424 1
+ 107 25
= 1853 1854
= 1224 1208
all 1856
spec 23 17 238
spec 1857 5 1858
spec 1855 1 1859
subst 1852 19 20 1860 1849
subst 1836 19 31 1851 1861
gen 1862
gen 1863
gen 1864
mp 35 1834 1865
intro 1866
+ 17 13
+ 554 17
= 1 1869
spec 1857 1 1858
spec 1249 5 1871
refl 26
law 1873
subst 1870 26 1868 1872 1874
= 1835 108
refl 20
law 1877
subst 1876 8 13 788 1878
subst 1836 1868 26 1875 1879
subst 1838 20 26 1880 1860
gen 1881
gen 1882
gen 1883
mp 30 1867 1884
intro 1885
+ 18 149
+ 17 754
= 1887 1888
imp 21 1889
all 1890
+ 8 0
+ 5 606
= 1892 1893
ind 21
+ 18 0
= 1896 1
= 18 25
= 1 608
refl 606
law 1900
subst 1899 606 1 612 1901
refl 8
law 1903
subst 1898 1 606 1902 1904
add0 8
law 1906
subst 1897 8 1893 1905 1907
mp 1894 1895 1908
+ 1424 6
= 1910 1
s 19
s 1837
= 1913 1
s 20
s 1835
= 1916 1
+ 17 9
+ 107 1499
= 1919 108
= 1 768
subst 1921 754 9 1549 836
refl 1918
law 1923
subst 1920 9 754 1922 1924
= 1 1919
addS 17 8
law 1927
subst 1926 1918 1915 1928 1924
subst 1917 1918 1888 1925 1929
= 1913 149
refl 1912
law 1932
subst 1931 19 20 238 1933
subst 1914 1915 1888 1930 1934
addS 18 1
law 1936
subst 1911 1912 1888 1935 1937
intro 1938
gen 1939
mp 1891 1909 1940
gen 1941
gen 1942
mp 24 1886 1943
intro 1944
+ 149 5
= 754 1946
imp 14 1947
all 1948
= 606 2
ind 14
+ 0 5
= 1 1952
refl 2
law 1954
subst 1953 2 1 1322 1955
subst 1310 1 2 1956 612
mp 1950 1951 1957
= 1499 1
s 13
+ 6 17
= 1 1961
spec 11 1 238
spec 10 5 1963
refl 1946
law 1965
subst 1962 1946 1960 1964 1966
= 1499 149
refl 9
law 1969
subst 1968 8 13 238 1970
subst 1959 1960 1946 1967 1971
subst 769 9 1946 1972 1549
intro 1973
gen 1974
mp 1949 1958 1975
gen 1976
mp 16 1945 1977
intro 1978
+ 6 149
s 754
= 1980 1981
imp 10 1982
all 1983
+ 149 0
= 1985 607
ind 10
+ 6 0
= 1988 1
subst 720 1 606 1902 743
add0 149
law 1991
subst 1989 149 607 1990 1992
mp 1986 1987 1993
+ 157 6
= 1995 1
s 7
s 770
= 1998 1
s 9
s 1499
= 2001 149
refl 2000
law 2003
subst 2002 9 754 1922 2004
= 1998 149
refl 1997
law 2007
subst 2006 7 9 238 2008
subst 1999 2000 1981 2005 2009
addS 6 1
law 2011
subst 1996 1997 1981 2010 2012
intro 2013
gen 2014
mp 1984 1994 2015
gen 2016
mp 12 1979 2017
intro 2018
+ 0 149
= 2020 149
imp 3 2021
all 2022
+ 0 0
= 2024 0
ind 3
add0 0
law 2027
mp 2025 2026 2028
+ 0 6
= 2030 1
s 2
s 1952
= 2033 149
refl 2032
law 2035
subst 2034 2 1 238 2036
addS 0 1
law 2038
subst 2031 2032 149 2037 2039
intro 2040
gen 2041
mp 2023 2029 2042
mp 4 2019 2043"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 4
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 4 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((n1 = n0) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n0 = 0) → False) → ((∃ n2 : Nat, ((n0 + n2) = n1)) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (((n1 = n0) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0))))))))))) :=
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
